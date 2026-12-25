import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Continuum.PureBradyCore
import NoThreeInLine.Continuum.PureGmpSimd
import NoThreeInLine.Continuum.QuadtreeBridge
import NoThreeInLine.Continuum.CanonicalPhase2Grid

/-!
# Pure-Kernel GMP-SIMD Brady Radon Soundness Bridge (`PureBradyRadon`)

**ZERO `sorry`, ZERO `native_decide`, ZERO `Lean.ofReduceBool`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`!**

Proves complete real-analytic soundness for `PureBradyCore`'s pure-`Nat` GMP-SIMD forward &
adjoint Brady Radon verifier:
1. Exact equivalence of `PureBradyCore` arithmetic helpers (`powBin`, `powBase2`, `repLanes`,
   `simdSqFast`) with `PureGmpSimd` (`lane`, `packLanes`, `simd_le_of_land`, `lane_simdSq`);
2. Exact lane identities for `runBrady` (forward Brady Radon transform) and `runAdjointBrady`
   (transpose adjoint Brady back-projection) by induction on depth `d`, plus SWAR window check
   soundness (`checkSlideWindow_sound`, `checkSinoTreeAux_sound`);
3. Exact 512-slope Brady deviation bound `|511 * bradyOff 9 r u - r * u| ≤ 738` for all
   `r < 512, u < 512` via bit-sum decomposition + 512-entry `decide`;
4. Exact real-analytic column integral bound `col_integral_le_colDilatedVal` bridging
   `colDilatedVal` to `∫_{u/M}^{(u+1)/M} extendZero (gridDensity M B grid) (x', y + s*(x' - x)) dx'`;
5. `y ↦ 1 - y` mirror symmetry (`pH_mirrorY_eq`, `alphaRho_mirrorY`) and exact stage monotonicity
   (`alphaRho_stageGrid_mono`);
6. Master pure-kernel soundness theorem `alphaRho_scaled_stage_lt_one_sub_certEps0_of_bradyQuad`,
   upgrading any verified 4-orientation GMP-SIMD Brady bound on a checkpoint stage `s_hi` directly
   to `alphaRho (rhoTildeStageActual s) x y < 1 - certEps0` for all `s ≤ s_hi`!
-/

namespace NoThreeInLine.Continuum.PureBradyRadon

open scoped BigOperators
open MeasureTheory intervalIntegral NoThreeInLine NoThreeInLineCert
open NoThreeInLine.Continuum NoThreeInLine.Continuum.PureBradyCore NoThreeInLine.Continuum.PureGmpSimd

/-! ### 1. Exact Bridges from `PureBradyCore` to `PureGmpSimd` -/

theorem core_powBin_eq_pow (b : ℕ) : ∀ (f e : ℕ), e < 2 ^ f →
    PureBradyCore.powBin b f e = b ^ e
  | 0, e, he => by
    have h0 : e = 0 := by omega
    subst e
    rfl
  | f + 1, e, he => by
    have hPow : 2 ^ (f + 1) = 2 ^ f * 2 := pow_succ 2 f
    have hlt : e / 2 < 2 ^ f := by omega
    simp only [PureBradyCore.powBin]
    split_ifs with h0 h1
    · simp [h0]
    · rw [core_powBin_eq_pow b f (e / 2) hlt]
      have hEq : e = (e / 2) * 2 + 1 := by omega
      conv_rhs => rw [hEq]
      rw [pow_succ, pow_mul, sq]
    · rw [core_powBin_eq_pow b f (e / 2) hlt]
      have hEq : e = (e / 2) * 2 := by omega
      conv_rhs => rw [hEq]
      rw [pow_mul, sq]

theorem core_powBase2_eq (base : ℕ) : ∀ k : ℕ, PureBradyCore.powBase2 base k = base ^ (2 ^ k)
  | 0 => by simp [PureBradyCore.powBase2]
  | k + 1 => by
    simp only [PureBradyCore.powBase2, core_powBase2_eq base k]
    rw [← pow_add, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring]

theorem core_repLanes_eq (val base : ℕ) : ∀ k : ℕ,
    PureBradyCore.repLanes val base k = ∑ i ∈ Finset.range (2 ^ k), val * base ^ i
  | 0 => by simp [PureBradyCore.repLanes]
  | k + 1 => by
    simp only [PureBradyCore.repLanes, core_repLanes_eq val base k, core_powBase2_eq]
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring, Finset.sum_range_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add]; ring

theorem core_repLanesGen_eq (val base : ℕ) : ∀ (f n : ℕ), n < 2 ^ f →
    PureBradyCore.repLanesGen val base f n = ∑ i ∈ Finset.range n, val * base ^ i
  | 0, n, hn => by
    have h0 : n = 0 := by omega
    subst n
    simp [PureBradyCore.repLanesGen]
  | f + 1, n, hn => by
    have hPow : 2 ^ (f + 1) = 2 ^ f * 2 := pow_succ 2 f
    have hlt : n / 2 < 2 ^ f := by omega
    have hlt' : n / 2 < 2 ^ (f + 1) := by omega
    have hPair : (∑ i ∈ Finset.range (n / 2), val * base ^ i) +
        (∑ i ∈ Finset.range (n / 2), val * base ^ i) * base ^ (n / 2) =
        ∑ i ∈ Finset.range (n / 2 + n / 2), val * base ^ i := by
      rw [Finset.sum_range_add]
      congr 1
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
    simp only [PureBradyCore.repLanesGen]
    split_ifs with h0 hodd
    · simp [h0]
    · rw [core_repLanesGen_eq val base f (n / 2) hlt,
        core_powBin_eq_pow base (f + 1) (n / 2) hlt', hPair]
      conv_rhs => rw [show n = n / 2 + n / 2 + 1 by omega]
      rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.sum_mul]
      apply congrArg (fun x => x + val)
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
    · rw [core_repLanesGen_eq val base f (n / 2) hlt,
        core_powBin_eq_pow base (f + 1) (n / 2) hlt', hPair]
      conv_rhs => rw [show n = n / 2 + n / 2 by omega]

private lemma simdSqAux_eq (maskK M_one X : ℕ) :
    ∀ (k b acc : ℕ),
      simdSqAux maskK M_one X k (2 ^ b) acc =
        acc + ∑ j ∈ Finset.range k,
          2 ^ (b + j) * Nat.land X ((Nat.land (X / 2 ^ (b + j)) M_one) * maskK)
  | 0, _, acc => by simp [simdSqAux]
  | k + 1, b, acc => by
    unfold simdSqAux
    dsimp only
    rw [show 2 ^ b * 2 = 2 ^ (b + 1) by rw [pow_succ], simdSqAux_eq maskK M_one X k (b + 1)]
    rw [Finset.sum_range_succ', Nat.add_zero]
    have hShift : ∑ x ∈ Finset.range k,
          2 ^ (b + (x + 1)) * Nat.land X ((Nat.land (X / 2 ^ (b + (x + 1))) M_one) * maskK) =
        ∑ j ∈ Finset.range k,
          2 ^ (b + 1 + j) * Nat.land X ((Nat.land (X / 2 ^ (b + 1 + j)) M_one) * maskK) :=
      Finset.sum_congr rfl fun j _ => by rw [show b + (j + 1) = b + 1 + j by omega]
    rw [hShift, Nat.add_assoc, Nat.add_zero b, Nat.add_comm (2 ^ b * _)]

theorem simdSqFast_eq_simdSq (W K M_one X : ℕ) :
    simdSqFast K (2 ^ K - 1) M_one X = simdSq W K M_one X := by
  unfold simdSqFast simdSq
  have h := simdSqAux_eq (2 ^ K - 1) M_one X K 0 0
  simpa using h

/-! ### 2. Lane Arithmetic Under Shift (`div`, `mul`) & Carry-Free Addition -/

lemma lane_div_pow (W X sh j : ℕ) :
    lane W (X / (2 ^ W) ^ sh) j = lane W X (j + sh) := by
  unfold lane
  rw [← pow_mul, Nat.div_div_eq_div_mul, ← pow_add, show W * sh + W * j = W * (j + sh) by ring]

lemma lane_mul_pow (W X sh j : ℕ) :
    lane W (X * (2 ^ W) ^ sh) j = if sh ≤ j then lane W X (j - sh) else 0 := by
  unfold lane
  rw [← pow_mul]
  split_ifs with hle
  · have hEq : W * j = W * sh + W * (j - sh) := by
      have : sh + (j - sh) = j := Nat.add_sub_of_le hle
      calc W * j = W * (sh + (j - sh)) := by rw [this]
        _ = W * sh + W * (j - sh) := by ring
    rw [hEq, pow_add, ← Nat.div_div_eq_div_mul]
    rw [Nat.mul_div_cancel _ (Nat.two_pow_pos (W * sh))]
  · have hlt : j < sh := Nat.lt_of_not_ge hle
    have hEq : W * sh = W * j + W * (sh - j) := by
      have : j + (sh - j) = sh := Nat.add_sub_of_le hlt.le
      calc W * sh = W * (j + (sh - j)) := by rw [this]
        _ = W * j + W * (sh - j) := by ring
    rw [hEq, pow_add, ← mul_assoc, mul_comm X (2 ^ (W * j)), mul_assoc,
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos (W * j))]
    have hPos : 1 ≤ sh - j := by omega
    have hDvd : 2 ^ W ∣ 2 ^ (W * (sh - j)) :=
      Nat.pow_dvd_pow 2 (by calc W = W * 1 := (mul_one W).symm
        _ ≤ W * (sh - j) := Nat.mul_le_mul_left W hPos)
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right hDvd X)

lemma lane_add_of_noCarry {W n A B : ℕ} (hA : A < (2 ^ W) ^ n) (hB : B < (2 ^ W) ^ n)
    (hNo : ∀ i < n, lane W A i + lane W B i < 2 ^ W) :
    A + B < (2 ^ W) ^ n ∧ ∀ i, lane W (A + B) i = lane W A i + lane W B i := by
  have hPack : A + B = packLanes W n (fun i => lane W A i + lane W B i) := by
    conv_lhs => rw [← packLanes_lane_eq n A hA, ← packLanes_lane_eq n B hB]
    unfold packLanes; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hLt : A + B < (2 ^ W) ^ n := by rw [hPack]; exact packLanes_lt _ n hNo
  refine ⟨hLt, fun i => ?_⟩
  by_cases hi : i < n
  · rw [hPack, lane_packLanes hNo hi]
  · have h1 : lane W A i = 0 := by
      rw [← packLanes_lane_eq n A hA]
      exact lane_packLanes_ge (fun j _ => lane_lt W A j) (Nat.le_of_not_lt hi)
    have h2 : lane W B i = 0 := by
      rw [← packLanes_lane_eq n B hB]
      exact lane_packLanes_ge (fun j _ => lane_lt W B j) (Nat.le_of_not_lt hi)
    rw [hPack, lane_packLanes_ge hNo (Nat.le_of_not_lt hi), h1, h2, zero_add]

lemma lane_mul_const_of_noCarry {W n c X : ℕ} (hX : X < (2 ^ W) ^ n)
    (hNo : ∀ i < n, lane W X i * c < 2 ^ W) :
    X * c < (2 ^ W) ^ n ∧ ∀ i, lane W (X * c) i = lane W X i * c := by
  have hPack : X * c = packLanes W n (fun i => lane W X i * c) := by
    conv_lhs => rw [← packLanes_lane_eq n X hX]
    unfold packLanes; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hLt : X * c < (2 ^ W) ^ n := by rw [hPack]; exact packLanes_lt _ n hNo
  refine ⟨hLt, fun i => ?_⟩
  by_cases hi : i < n
  · rw [hPack, lane_packLanes hNo hi]
  · have h1 : lane W X i = 0 := by
      rw [← packLanes_lane_eq n X hX]
      exact lane_packLanes_ge (fun j _ => lane_lt W X j) (Nat.le_of_not_lt hi)
    rw [hPack, lane_packLanes_ge hNo (Nat.le_of_not_lt hi), h1, zero_mul]

/-! ### 3. Exact Forward & Adjoint GMP-SIMD Brady Soundness Theorems -/

lemma BTree.ofFn_hasDepth (f : ℕ → ℕ) : ∀ (d base : ℕ), (BTree.ofFn f d base).HasDepth d
  | 0, _ => trivial
  | d + 1, base => ⟨BTree.ofFn_hasDepth f d base, BTree.ofFn_hasDepth f d (base + 2 ^ d)⟩

lemma BTree.get_ofFn (f : ℕ → ℕ) : ∀ (d base i : ℕ), i < 2 ^ d →
    (BTree.ofFn f d base).get d i = f (base + i)
  | 0, base, i, hi => by
    have h0 : i = 0 := by omega
    subst i
    simp [BTree.ofFn, BTree.get]
  | d + 1, base, i, hi => by
    unfold BTree.ofFn BTree.get; dsimp only
    split_ifs with hlt
    · exact BTree.get_ofFn f d base i hlt
    · have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      rw [BTree.get_ofFn f d (base + 2 ^ d) (i - 2 ^ d) (by omega)]
      congr 1; omega

lemma BTree.map_hasDepth (f : ℕ → ℕ) : ∀ (d : ℕ) (t : BTree), t.HasDepth d → (t.map f).HasDepth d
  | 0, .leaf _, _ => trivial
  | d + 1, .node l r, ⟨hl, hr⟩ => ⟨BTree.map_hasDepth f d l hl, BTree.map_hasDepth f d r hr⟩

lemma BTree.get_map (f : ℕ → ℕ) : ∀ (d : ℕ) (t : BTree), t.HasDepth d →
    ∀ i < 2 ^ d, (t.map f).get d i = f (t.get d i)
  | 0, .leaf _, _, _, _ => rfl
  | d + 1, .node l r, ⟨hl, hr⟩, i, hi => by
    unfold BTree.map BTree.get; dsimp only
    have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    split_ifs with hlt
    · exact BTree.get_map f d l hl i hlt
    · exact BTree.get_map f d r hr (i - 2 ^ d) (by omega)

lemma BTree.add_hasDepth : ∀ (d : ℕ) (a b : BTree), a.HasDepth d → b.HasDepth d → (a.add b).HasDepth d
  | 0, .leaf _, .leaf _, _, _ => trivial
  | d + 1, .node al ar, .node bl br, ⟨hal, har⟩, ⟨hbl, hbr⟩ =>
    ⟨BTree.add_hasDepth d al bl hal hbl, BTree.add_hasDepth d ar br har hbr⟩

lemma BTree.get_add : ∀ (d : ℕ) (a b : BTree), a.HasDepth d → b.HasDepth d →
    ∀ i < 2 ^ d, (a.add b).get d i = a.get d i + b.get d i
  | 0, .leaf _, .leaf _, _, _, _, _ => rfl
  | d + 1, .node al ar, .node bl br, ⟨hal, har⟩, ⟨hbl, hbr⟩, i, hi => by
    unfold BTree.add BTree.get; dsimp only
    have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    split_ifs with hlt
    · exact BTree.get_add d al bl hal hbl i hlt
    · exact BTree.get_add d ar br har hbr (i - 2 ^ d) (by omega)

private lemma mergeBrady_spec (bW : ℕ) :
    ∀ (d base : ℕ) (L R : BTree), L.HasDepth d → R.HasDepth d →
      (mergeBrady bW d (bW ^ base) L R).HasDepth (d + 1) ∧
      ∀ r < 2 ^ (d + 1),
        (mergeBrady bW d (bW ^ base) L R).get (d + 1) r =
          L.get d (r / 2) + R.get d (r / 2) / bW ^ (base + r / 2 + r % 2)
  | 0, base, .leaf l, .leaf r, _, _ => by
    refine ⟨⟨trivial, trivial⟩, fun idx hidx => ?_⟩
    have h01 : idx = 0 ∨ idx = 1 := by omega
    rcases h01 with rfl | rfl
    · simp [mergeBrady, BTree.get]
    · simp [mergeBrady, BTree.get, pow_succ]
  | d + 1, base, .node ll lr, .node rl rr, ⟨hll, hlr⟩, ⟨hrl, hrr⟩ => by
    have hPowHalf : bW ^ base * PureBradyCore.powBase2 bW d = bW ^ (base + 2 ^ d) := by
      rw [core_powBase2_eq, ← pow_add]
    have ihL := mergeBrady_spec bW d base ll rl hll hrl
    have ihR := mergeBrady_spec bW d (base + 2 ^ d) lr rr hlr hrr
    refine ⟨?_, ?_⟩
    · unfold mergeBrady; dsimp only; rw [hPowHalf]; exact ⟨ihL.1, ihR.1⟩
    · intro r hr
      unfold mergeBrady BTree.get; dsimp only; rw [hPowHalf]
      have hPow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      have hPow3 : 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) := by rw [pow_succ]; omega
      by_cases hlt : r < 2 ^ (d + 1)
      · rw [if_pos hlt, ihL.2 r hlt]
        have hDivLt : r / 2 < 2 ^ d := by omega
        simp only [BTree.get, hDivLt, ↓reduceIte]
      · have hrSub : r - 2 ^ (d + 1) < 2 ^ (d + 1) := by omega
        rw [if_neg hlt, ihR.2 (r - 2 ^ (d + 1)) hrSub]
        have hDivGe : ¬ (r / 2 < 2 ^ d) := by omega
        have hDivSub : (r - 2 ^ (d + 1)) / 2 = r / 2 - 2 ^ d := by omega
        have hModSub : (r - 2 ^ (d + 1)) % 2 = r % 2 := by omega
        have hExpEq : base + 2 ^ d + (r / 2 - 2 ^ d) + r % 2 = base + r / 2 + r % 2 := by omega
        simp only [BTree.get, hDivGe, ↓reduceIte, hDivSub, hModSub, hExpEq]

/-- **EXACT FORWARD GMP-SIMD BRADY THEOREM (`lane_runBrady`)**:
    Given per-column caps `colCap u` summing to `< 2^W`, every output leaf `r < 2^d` of
    `runBrady (2^W) d t` satisfies `< (2^W)^NB` and holds in lane `j` the EXACT column sum
    `∑_{u < 2^d} lane W (t.get d u) (j + bradyOff d r u)`! -/
theorem lane_runBrady {W NB : ℕ} :
    ∀ (d : ℕ) (t : BTree) (colCap : ℕ → ℕ), t.HasDepth d →
      (∀ u < 2 ^ d, t.get d u < (2 ^ W) ^ NB) →
      (∀ u < 2 ^ d, ∀ j, lane W (t.get d u) j ≤ colCap u) →
      (∑ u ∈ Finset.range (2 ^ d), colCap u) < 2 ^ W →
      (runBrady (2 ^ W) d t).HasDepth d ∧
      (∀ r < 2 ^ d, (runBrady (2 ^ W) d t).get d r < (2 ^ W) ^ NB) ∧
      ∀ r < 2 ^ d, ∀ j,
        lane W ((runBrady (2 ^ W) d t).get d r) j =
          ∑ u ∈ Finset.range (2 ^ d), lane W (t.get d u) (j + bradyOff d r u)
  | 0, .leaf v, colCap, _, hBnd, _, _ => by
    refine ⟨trivial, fun r hr => ?_, fun r hr j => ?_⟩
    · simpa [runBrady, BTree.get] using hBnd r hr
    · simp [runBrady, BTree.get, bradyOff]
  | d + 1, .node l r, colCap, ⟨hlD, hrD⟩, hBnd, hCap, hSumLt => by
    have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    have hGetL : ∀ u < 2 ^ d, (BTree.node l r).get (d + 1) u = l.get d u := fun u hu => by
      simp [BTree.get, hu]
    have hGetR : ∀ u < 2 ^ d, (BTree.node l r).get (d + 1) (2 ^ d + u) = r.get d u := fun u hu => by
      have hNot : ¬ (2 ^ d + u < 2 ^ d) := by omega
      simp [BTree.get, hNot]
    have hSumSplit : ∑ u ∈ Finset.range (2 ^ (d + 1)), colCap u =
        (∑ u ∈ Finset.range (2 ^ d), colCap u) + (∑ u ∈ Finset.range (2 ^ d), colCap (2 ^ d + u)) := by
      rw [hPow, Finset.sum_range_add]
    have ihL := lane_runBrady (W := W) (NB := NB) d l colCap hlD
      (fun u hu => by rw [← hGetL u hu]; exact hBnd u (by omega))
      (fun u hu j => by rw [← hGetL u hu]; exact hCap u (by omega) j)
      (by omega)
    have ihR := lane_runBrady (W := W) (NB := NB) d r (fun u => colCap (2 ^ d + u)) hrD
      (fun u hu => by rw [← hGetR u hu]; exact hBnd (2 ^ d + u) (by omega))
      (fun u hu j => by rw [← hGetR u hu]; exact hCap (2 ^ d + u) (by omega) j)
      (by omega)
    have hMerge := mergeBrady_spec (2 ^ W) d 0 (runBrady (2 ^ W) d l) (runBrady (2 ^ W) d r) ihL.1 ihR.1
    rw [pow_zero] at hMerge
    have hRunEq : runBrady (2 ^ W) (d + 1) (BTree.node l r) =
        mergeBrady (2 ^ W) d 1 (runBrady (2 ^ W) d l) (runBrady (2 ^ W) d r) := rfl
    rw [hRunEq]
    refine ⟨hMerge.1, ?_, ?_⟩
    · intro rIdx hrIdx
      rw [hMerge.2 rIdx hrIdx, Nat.zero_add]
      set dp := rIdx / 2; set b := rIdx % 2
      have hdp : dp < 2 ^ d := by omega
      have hA : (runBrady (2 ^ W) d l).get d dp < (2 ^ W) ^ NB := ihL.2.1 dp hdp
      have hB : (runBrady (2 ^ W) d r).get d dp / (2 ^ W) ^ (dp + b) < (2 ^ W) ^ NB :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (ihR.2.1 dp hdp)
      refine (lane_add_of_noCarry hA hB fun j _ => ?_).1
      rw [ihL.2.2 dp hdp j, lane_div_pow, ihR.2.2 dp hdp (j + (dp + b))]
      have hLeL : ∑ u ∈ Finset.range (2 ^ d), lane W (l.get d u) (j + bradyOff d dp u) ≤
          ∑ u ∈ Finset.range (2 ^ d), colCap u :=
        Finset.sum_le_sum fun u hu => by
          rw [← hGetL u (Finset.mem_range.mp hu)]; exact hCap u (by have := Finset.mem_range.mp hu; omega) _
      have hLeR : ∑ u ∈ Finset.range (2 ^ d), lane W (r.get d u) (j + (dp + b) + bradyOff d dp u) ≤
          ∑ u ∈ Finset.range (2 ^ d), colCap (2 ^ d + u) :=
        Finset.sum_le_sum fun u hu => by
          rw [← hGetR u (Finset.mem_range.mp hu)]; exact hCap (2 ^ d + u) (by have := Finset.mem_range.mp hu; omega) _
      omega
    · intro rIdx hrIdx j
      rw [hMerge.2 rIdx hrIdx, Nat.zero_add]
      set dp := rIdx / 2; set b := rIdx % 2
      have hdp : dp < 2 ^ d := by omega
      have hA : (runBrady (2 ^ W) d l).get d dp < (2 ^ W) ^ NB := ihL.2.1 dp hdp
      have hB : (runBrady (2 ^ W) d r).get d dp / (2 ^ W) ^ (dp + b) < (2 ^ W) ^ NB :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (ihR.2.1 dp hdp)
      have hNo : ∀ i < NB, lane W ((runBrady (2 ^ W) d l).get d dp) i +
          lane W ((runBrady (2 ^ W) d r).get d dp / (2 ^ W) ^ (dp + b)) i < 2 ^ W := fun i _ => by
        rw [ihL.2.2 dp hdp i, lane_div_pow, ihR.2.2 dp hdp (i + (dp + b))]
        have hLeL : ∑ u ∈ Finset.range (2 ^ d), lane W (l.get d u) (i + bradyOff d dp u) ≤
            ∑ u ∈ Finset.range (2 ^ d), colCap u :=
          Finset.sum_le_sum fun u hu => by
            rw [← hGetL u (Finset.mem_range.mp hu)]; exact hCap u (by have := Finset.mem_range.mp hu; omega) _
        have hLeR : ∑ u ∈ Finset.range (2 ^ d), lane W (r.get d u) (i + (dp + b) + bradyOff d dp u) ≤
            ∑ u ∈ Finset.range (2 ^ d), colCap (2 ^ d + u) :=
          Finset.sum_le_sum fun u hu => by
            rw [← hGetR u (Finset.mem_range.mp hu)]; exact hCap (2 ^ d + u) (by have := Finset.mem_range.mp hu; omega) _
        omega
      rw [(lane_add_of_noCarry hA hB hNo).2 j, ihL.2.2 dp hdp j, lane_div_pow, ihR.2.2 dp hdp (j + (dp + b))]
      rw [hPow, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun u hu => ?_
        have huLt : u < 2 ^ d := Finset.mem_range.mp hu
        rw [hGetL u huLt]
        simp only [bradyOff, huLt, ↓reduceIte, dp]
      · refine Finset.sum_congr rfl fun u hu => ?_
        have huLt : u < 2 ^ d := Finset.mem_range.mp hu
        rw [hGetR u huLt]
        have hNot : ¬ (2 ^ d + u < 2 ^ d) := by omega
        simp only [bradyOff, hNot, ↓reduceIte, Nat.add_sub_cancel_left]
        congr 1
        dsimp only [dp, b]
        ring

private lemma splitAdjoint_spec (bW : ℕ) :
    ∀ (d base : ℕ) (S : BTree), S.HasDepth (d + 1) →
      let res := splitAdjoint bW d (bW ^ base) S
      res.1.HasDepth d ∧ res.2.HasDepth d ∧
      (∀ dp < 2 ^ d,
        res.1.get d dp = S.get (d + 1) (2 * dp) + S.get (d + 1) (2 * dp + 1) ∧
        res.2.get d dp = S.get (d + 1) (2 * dp) * bW ^ (base + dp) +
                         S.get (d + 1) (2 * dp + 1) * bW ^ (base + dp + 1))
  | 0, base, .node (.leaf s0) (.leaf s1), _ => by
    refine ⟨trivial, trivial, fun dp hdp => ?_⟩
    have h0 : dp = 0 := by omega
    subst dp
    simp [splitAdjoint, BTree.get, pow_succ]
  | d + 1, base, .node l r, ⟨hl, hr⟩ => by
    have hPowHalf : bW ^ base * PureBradyCore.powBase2 bW d = bW ^ (base + 2 ^ d) := by
      rw [core_powBase2_eq, ← pow_add]
    have ihL := splitAdjoint_spec bW d base l hl
    have ihR := splitAdjoint_spec bW d (base + 2 ^ d) r hr
    unfold splitAdjoint; dsimp only; rw [hPowHalf]
    refine ⟨⟨ihL.1, ihR.1⟩, ⟨ihL.2.1, ihR.2.1⟩, fun dp hdp => ?_⟩
    have hPow1 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    have hPow2 : 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) := by rw [pow_succ]; omega
    by_cases hlt : dp < 2 ^ d
    · have h2lt : 2 * dp < 2 ^ (d + 1) := by omega
      have h21lt : 2 * dp + 1 < 2 ^ (d + 1) := by omega
      have hS := ihL.2.2 dp hlt
      simp only [BTree.get, hlt, h2lt, h21lt, ↓reduceIte]
      exact hS
    · have hSub : dp - 2 ^ d < 2 ^ d := by omega
      have h2ge : ¬ (2 * dp < 2 ^ (d + 1)) := by omega
      have h21ge : ¬ (2 * dp + 1 < 2 ^ (d + 1)) := by omega
      have hS := ihR.2.2 (dp - 2 ^ d) hSub
      have hEq0 : 2 * dp - 2 ^ (d + 1) = 2 * (dp - 2 ^ d) := by omega
      have hEq1 : 2 * dp + 1 - 2 ^ (d + 1) = 2 * (dp - 2 ^ d) + 1 := by omega
      have hExp0 : base + 2 ^ d + (dp - 2 ^ d) = base + dp := by omega
      simp only [BTree.get, hlt, h2ge, h21ge, ↓reduceIte, hEq0, hEq1]
      rw [hExp0] at hS
      exact hS

/-- **EXACT ADJOINT GMP-SIMD BRADY THEOREM (`lane_runAdjointBrady`)**:
    Given per-slope caps `sinoCap r` summing to `< 2^W`, every output column `u < 2^d` of
    `runAdjointBrady (2^W) d S` satisfies `< (2^W)^(NB + 2^d - 1)` and holds in lane `y` the EXACT
    back-projection sum `∑_{r < 2^d} if bradyOff d r u ≤ y then lane W (S.get d r) (y - bradyOff d r u) else 0`! -/
theorem lane_runAdjointBrady {W : ℕ} :
    ∀ (d NB : ℕ) (S : BTree) (sinoCap : ℕ → ℕ), S.HasDepth d →
      (∀ r < 2 ^ d, S.get d r < (2 ^ W) ^ NB) →
      (∀ r < 2 ^ d, ∀ j, lane W (S.get d r) j ≤ sinoCap r) →
      (∑ r ∈ Finset.range (2 ^ d), sinoCap r) < 2 ^ W →
      (runAdjointBrady (2 ^ W) d S).HasDepth d ∧
      (∀ u < 2 ^ d, (runAdjointBrady (2 ^ W) d S).get d u < (2 ^ W) ^ (NB + 2 ^ d - 1)) ∧
      ∀ u < 2 ^ d, ∀ y,
        lane W ((runAdjointBrady (2 ^ W) d S).get d u) y =
          ∑ r ∈ Finset.range (2 ^ d),
            if bradyOff d r u ≤ y then lane W (S.get d r) (y - bradyOff d r u) else 0
  | 0, NB, .leaf s0, _, _, hBnd, _, _ => by
    refine ⟨trivial, fun u hu => ?_, fun u hu y => ?_⟩
    · simpa [runAdjointBrady, BTree.get] using hBnd u hu
    · simp [runAdjointBrady, BTree.get, bradyOff]
  | d + 1, NB, S, sinoCap, hSD, hBnd, hCap, hSumLt => by
    have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    have hPairSum : ∑ r ∈ Finset.range (2 ^ (d + 1)), sinoCap r =
        ∑ dp ∈ Finset.range (2 ^ d), (sinoCap (2 * dp) + sinoCap (2 * dp + 1)) := by
      rw [show 2 ^ (d + 1) = 2 * 2 ^ d by rw [pow_succ]; ring]
      clear hSumLt hBnd hCap hSD hPow
      induction (2 ^ d) with
      | zero => simp
      | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, ih]; ring
    have hSp := splitAdjoint_spec (2 ^ W) d 0 S hSD
    rw [pow_zero] at hSp
    set tL := (splitAdjoint (2 ^ W) d 1 S).1
    set tR := (splitAdjoint (2 ^ W) d 1 S).2
    let pairCap : ℕ → ℕ := fun dp => sinoCap (2 * dp) + sinoCap (2 * dp + 1)
    have hPairLt : ∑ dp ∈ Finset.range (2 ^ d), pairCap dp < 2 ^ W := by
      dsimp only [pairCap]; omega
    have hPairSingle : ∀ dp < 2 ^ d, sinoCap (2 * dp) + sinoCap (2 * dp + 1) < 2 ^ W := by
      intro dp hdp
      have hle : pairCap dp ≤ ∑ i ∈ Finset.range (2 ^ d), pairCap i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le (pairCap i)) (Finset.mem_range.mpr hdp)
      exact lt_of_le_of_lt hle hPairLt
    -- Check `tL` bounds (`< (2^W)^NB`):
    have hTLProps : ∀ dp < 2 ^ d, tL.get d dp < (2 ^ W) ^ NB ∧
        ∀ j, lane W (tL.get d dp) j = lane W (S.get (d + 1) (2 * dp)) j + lane W (S.get (d + 1) (2 * dp + 1)) j := by
      intro dp hdp
      rw [(hSp.2.2 dp hdp).1]
      exact lane_add_of_noCarry (hBnd (2 * dp) (by omega)) (hBnd (2 * dp + 1) (by omega)) fun j _ =>
        lt_of_le_of_lt (Nat.add_le_add (hCap (2 * dp) (by omega) j) (hCap (2 * dp + 1) (by omega) j))
          (hPairSingle dp hdp)
    -- Check `tR` bounds (`< (2^W)^(NB + 2^d)`):
    have hTRProps : ∀ dp < 2 ^ d, tR.get d dp < (2 ^ W) ^ (NB + 2 ^ d) ∧
        ∀ j, lane W (tR.get d dp) j =
          (if dp ≤ j then lane W (S.get (d + 1) (2 * dp)) (j - dp) else 0) +
          (if dp + 1 ≤ j then lane W (S.get (d + 1) (2 * dp + 1)) (j - (dp + 1)) else 0) := by
      intro dp hdp
      rw [(hSp.2.2 dp hdp).2, Nat.zero_add]
      have hA : S.get (d + 1) (2 * dp) * (2 ^ W) ^ dp < (2 ^ W) ^ (NB + 2 ^ d) := by
        calc S.get (d + 1) (2 * dp) * (2 ^ W) ^ dp
            < (2 ^ W) ^ NB * (2 ^ W) ^ dp :=
              Nat.mul_lt_mul_of_pos_right (hBnd (2 * dp) (by omega)) (pow_pos (Nat.two_pow_pos W) _)
          _ = (2 ^ W) ^ (NB + dp) := (pow_add _ _ _).symm
          _ ≤ (2 ^ W) ^ (NB + 2 ^ d) := Nat.pow_le_pow_right (Nat.two_pow_pos W) (by omega)
      have hB : S.get (d + 1) (2 * dp + 1) * (2 ^ W) ^ (dp + 1) < (2 ^ W) ^ (NB + 2 ^ d) := by
        calc S.get (d + 1) (2 * dp + 1) * (2 ^ W) ^ (dp + 1)
            < (2 ^ W) ^ NB * (2 ^ W) ^ (dp + 1) :=
              Nat.mul_lt_mul_of_pos_right (hBnd (2 * dp + 1) (by omega)) (pow_pos (Nat.two_pow_pos W) _)
          _ = (2 ^ W) ^ (NB + (dp + 1)) := (pow_add _ _ _).symm
          _ ≤ (2 ^ W) ^ (NB + 2 ^ d) := Nat.pow_le_pow_right (Nat.two_pow_pos W) (by omega)
      have hAdd := lane_add_of_noCarry hA hB fun j _ => by
        rw [lane_mul_pow, lane_mul_pow]
        have h1 : (if dp ≤ j then lane W (S.get (d + 1) (2 * dp)) (j - dp) else 0) ≤ sinoCap (2 * dp) := by
          split_ifs; exact hCap (2 * dp) (by omega) _; exact Nat.zero_le _
        have h2 : (if dp + 1 ≤ j then lane W (S.get (d + 1) (2 * dp + 1)) (j - (dp + 1)) else 0) ≤ sinoCap (2 * dp + 1) := by
          split_ifs; exact hCap (2 * dp + 1) (by omega) _; exact Nat.zero_le _
        have h3 := hPairSingle dp hdp
        omega
      refine ⟨hAdd.1, fun j => ?_⟩
      rw [hAdd.2 j, lane_mul_pow, lane_mul_pow]
    have ihL := lane_runAdjointBrady d NB tL pairCap hSp.1
      (fun dp hdp => (hTLProps dp hdp).1)
      (fun dp hdp j => by
        rw [(hTLProps dp hdp).2 j]; dsimp only [pairCap]
        exact Nat.add_le_add (hCap (2 * dp) (by omega) j) (hCap (2 * dp + 1) (by omega) j))
      hPairLt
    have ihR := lane_runAdjointBrady d (NB + 2 ^ d) tR pairCap hSp.2.1
      (fun dp hdp => (hTRProps dp hdp).1)
      (fun dp hdp j => by
        rw [(hTRProps dp hdp).2 j]; dsimp only [pairCap]
        have h1 : (if dp ≤ j then lane W (S.get (d + 1) (2 * dp)) (j - dp) else 0) ≤ sinoCap (2 * dp) := by
          split_ifs; exact hCap (2 * dp) (by omega) _; exact Nat.zero_le _
        have h2 : (if dp + 1 ≤ j then lane W (S.get (d + 1) (2 * dp + 1)) (j - (dp + 1)) else 0) ≤ sinoCap (2 * dp + 1) := by
          split_ifs; exact hCap (2 * dp + 1) (by omega) _; exact Nat.zero_le _
        omega)
      hPairLt
    unfold runAdjointBrady; dsimp only
    refine ⟨⟨ihL.1, ihR.1⟩, ?_, ?_⟩
    · intro u hu
      unfold BTree.get; dsimp only
      split_ifs with hlt
      · exact lt_of_lt_of_le (ihL.2.1 u hlt)
          (Nat.pow_le_pow_right (Nat.two_pow_pos W) (by omega))
      · have hEqE : NB + 2 ^ d + 2 ^ d - 1 = NB + 2 ^ (d + 1) - 1 := by omega
        rw [← hEqE]; exact ihR.2.1 (u - 2 ^ d) (by omega)
    · intro u hu y
      have hPairSumR : ∀ g : ℕ → ℕ, ∑ r ∈ Finset.range (2 ^ (d + 1)), g r =
          ∑ dp ∈ Finset.range (2 ^ d), (g (2 * dp) + g (2 * dp + 1)) := fun g => by
        rw [show 2 ^ (d + 1) = 2 * 2 ^ d by rw [pow_succ]; ring]
        induction (2 ^ d) with
        | zero => simp
        | succ m ih =>
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, ih]; ring
      rw [hPairSumR]
      conv_lhs => unfold BTree.get
      dsimp only
      split_ifs with hlt
      · rw [ihL.2.2 u hlt y]
        refine Finset.sum_congr rfl fun dp hdp => ?_
        have hdpLt : dp < 2 ^ d := Finset.mem_range.mp hdp
        have hB0 : bradyOff (d + 1) (2 * dp) u = bradyOff d dp u := by
          simp only [bradyOff, hlt, ↓reduceIte, show (2 * dp) / 2 = dp by omega]
        have hB1 : bradyOff (d + 1) (2 * dp + 1) u = bradyOff d dp u := by
          simp only [bradyOff, hlt, ↓reduceIte, show (2 * dp + 1) / 2 = dp by omega]
        rw [hB0, hB1]
        split_ifs
        · exact (hTLProps dp hdpLt).2 _
        · rfl
      · rw [ihR.2.2 (u - 2 ^ d) (by omega) y]
        refine Finset.sum_congr rfl fun dp hdp => ?_
        have hdpLt : dp < 2 ^ d := Finset.mem_range.mp hdp
        have hB0 : bradyOff (d + 1) (2 * dp) u = dp + bradyOff d dp (u - 2 ^ d) := by
          simp only [bradyOff, hlt, ↓reduceIte, show (2 * dp) / 2 = dp by omega,
            show (2 * dp) % 2 = 0 by omega, add_zero]
        have hB1 : bradyOff (d + 1) (2 * dp + 1) u = (dp + 1) + bradyOff d dp (u - 2 ^ d) := by
          simp only [bradyOff, hlt, ↓reduceIte, show (2 * dp + 1) / 2 = dp by omega,
            show (2 * dp + 1) % 2 = 1 by omega]
        rw [hB0, hB1]
        by_cases h1 : bradyOff d dp (u - 2 ^ d) ≤ y
        · rw [if_pos h1, (hTRProps dp hdpLt).2 (y - bradyOff d dp (u - 2 ^ d))]
          congr 1
          · by_cases h2 : dp ≤ y - bradyOff d dp (u - 2 ^ d)
            · rw [if_pos h2, if_pos (by omega), show y - bradyOff d dp (u - 2 ^ d) - dp = y - (dp + bradyOff d dp (u - 2 ^ d)) by omega]
            · rw [if_neg h2, if_neg (by omega)]
          · by_cases h2 : dp + 1 ≤ y - bradyOff d dp (u - 2 ^ d)
            · rw [if_pos h2, if_pos (by omega), show y - bradyOff d dp (u - 2 ^ d) - (dp + 1) = y - (dp + 1 + bradyOff d dp (u - 2 ^ d)) by omega]
            · rw [if_neg h2, if_neg (by omega)]
        · rw [if_neg h1, if_neg (by omega), if_neg (by omega)]

/-! ### 4. Soundness of SWAR Sliding-Max Window & Tree Verification -/

private lemma checkSlideWindowAux_sound {W NB sino boundScaled : ℕ} (hW : 1 ≤ W)
    (hSino : sino < (2 ^ W) ^ NB) (hBound : boundScaled < (2 ^ W) ^ NB)
    (hSHalf : ∀ i < NB, lane W sino i < 2 ^ (W - 1))
    (hBHalf : ∀ i < NB, lane W boundScaled i < 2 ^ (W - 1)) :
    ∀ (span lo : ℕ),
      checkSlideWindowAux (2 ^ W) (simdMaskHi W NB) sino boundScaled span ((2 ^ W) ^ lo) = true →
      ∀ δ < span, ∀ j < NB, lane W sino (j + lo + δ) ≤ lane W boundScaled j
  | 0, _, _, _, hδ, _, _ => absurd hδ (Nat.not_lt_zero _)
  | span + 1, lo, hOk, δ, hδ, j, hj => by
    unfold checkSlideWindowAux at hOk
    simp only [Bool.and_eq_true] at hOk
    rcases Nat.eq_zero_or_pos δ with rfl | hPos
    · have hLe := simd_le_of_land hW
        (lt_of_le_of_lt (Nat.div_le_self _ _) hSino) hBound
        (fun i hi => by
          rw [lane_div_pow]
          by_cases hIn : i + lo < NB
          · exact hSHalf (i + lo) hIn
          · rw [← packLanes_lane_eq NB sino hSino, lane_packLanes_ge (fun k _ => lane_lt W sino k) (Nat.le_of_not_lt hIn)]
            exact Nat.two_pow_pos (W - 1))
        hBHalf (of_decide_eq_true hOk.1) j hj
      simpa [lane_div_pow, Nat.add_zero] using hLe
    · have hRec := checkSlideWindowAux_sound hW hSino hBound hSHalf hBHalf span (lo + 1)
        (by rw [pow_succ]; exact hOk.2) (δ - 1) (by omega) j hj
      have hEq : j + (lo + 1) + (δ - 1) = j + lo + δ := by omega
      rwa [hEq] at hRec

theorem checkSlideWindow_sound {W NB sino boundScaled lo span : ℕ} (hW : 1 ≤ W)
    (hLo : lo < 2 ^ 16)
    (hSino : sino < (2 ^ W) ^ NB) (hBound : boundScaled < (2 ^ W) ^ NB)
    (hSHalf : ∀ i < NB, lane W sino i < 2 ^ (W - 1))
    (hBHalf : ∀ i < NB, lane W boundScaled i < 2 ^ (W - 1))
    (hOk : checkSlideWindow (2 ^ W) (simdMaskHi W NB) sino boundScaled lo span = true) :
    ∀ δ < span, ∀ j < NB, lane W sino (j + lo + δ) ≤ lane W boundScaled j := by
  unfold checkSlideWindow at hOk
  rw [core_powBin_eq_pow (2 ^ W) 16 lo hLo] at hOk
  exact checkSlideWindowAux_sound hW hSino hBound hSHalf hBHalf span lo hOk

theorem checkSinoTreeAux_sound {W NB scale : ℕ} (hW : 1 ≤ W) (loFn spanFn : ℕ → ℕ)
    (hLo : ∀ r, loFn r < 2 ^ 16) :
    ∀ (d base : ℕ) (sinoTree witTree : BTree),
      sinoTree.HasDepth d → witTree.HasDepth d →
      checkSinoTreeAux (2 ^ W) (simdMaskHi W NB) ((2 ^ W) ^ NB) scale loFn spanFn d base sinoTree witTree = true →
      ∀ i < 2 ^ d,
        (witTree.get d i * scale) < (2 ^ W) ^ NB ∧
        ∀ δ < spanFn (base + i), ∀ j < NB,
          lane W (sinoTree.get d i) (j + loFn (base + i) + δ) ≤ lane W (witTree.get d i * scale) j
  | 0, base, .leaf sino, .leaf wit, _, _, hOk, i, hi => by
    have h0 : i = 0 := by omega
    subst i
    unfold checkSinoTreeAux simdHalfCheck at hOk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
    rcases hOk with ⟨⟨⟨⟨hSLt, hWLt⟩, hSH⟩, hWH⟩, hWin⟩
    refine ⟨hWLt, ?_⟩
    simpa [BTree.get, Nat.add_zero] using
      checkSlideWindow_sound hW (hLo base) hSLt hWLt
        (simd_lt_half_of_land_eq_zero hW hSH) (simd_lt_half_of_land_eq_zero hW hWH) hWin
  | d + 1, base, .node sL sR, .node wL wR, ⟨hsL, hsR⟩, ⟨hwL, hwR⟩, hOk, i, hi => by
    unfold checkSinoTreeAux at hOk
    simp only [Bool.and_eq_true] at hOk
    have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    unfold BTree.get; dsimp only
    split_ifs with hlt
    · exact checkSinoTreeAux_sound hW loFn spanFn hLo d base sL wL hsL hwL hOk.1 i hlt
    · have h := checkSinoTreeAux_sound hW loFn spanFn hLo d (base + 2 ^ d) sR wR hsR hwR hOk.2 (i - 2 ^ d) (by omega)
      have hEq : base + 2 ^ d + (i - 2 ^ d) = base + i := by omega
      rwa [hEq] at h

/-! ### 5. Exact 512-Slope Brady Offset Deviation Theorem (`|511 * bradyOff 9 r u - r * u| ≤ 738`) -/

private lemma testBit_add_two_pow (u : ℕ) {d j : ℕ} (hj : j < d) :
    (u + 2 ^ d).testBit j = u.testBit j := by
  have h := congrArg (fun x : ℕ => x.testBit j) (Nat.add_mod_right u (2 ^ d))
  simpa only [Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and] using h

private lemma bradyOff_eq_bitSum : ∀ (d r u : ℕ), u < 2 ^ d →
    (bradyOff d r u : ℤ) =
      ∑ j ∈ Finset.range d,
        if Nat.testBit u (d - 1 - j) then ((r / 2 ^ (j + 1) + (r / 2 ^ j) % 2 : ℕ) : ℤ) else 0
  | 0, _, _, _ => by simp [bradyOff]
  | d + 1, r, u, hu => by
    unfold bradyOff
    dsimp only
    rw [Finset.sum_range_succ']
    have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    have hTopBit : Nat.testBit u d = decide (2 ^ d ≤ u) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      by_cases hlt : u < 2 ^ d
      · rw [Nat.div_eq_of_lt hlt]; simp [show ¬ (2 ^ d ≤ u) by omega]
      · have hDiv1 : u / 2 ^ d = 1 := by
          have : 1 * 2 ^ d ≤ u := by omega
          have : u < 2 * 2 ^ d := by omega
          exact Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hDiv1]; simp [show 2 ^ d ≤ u by omega]
    have hSub : ∀ j < d, d + 1 - 1 - (j + 1) = d - 1 - j := fun j _ => by omega
    have hPowDiv : ∀ j : ℕ, (r / 2) / 2 ^ j = r / 2 ^ (j + 1) := fun j => by
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    by_cases hlt : u < 2 ^ d
    · rw [if_pos hlt, bradyOff_eq_bitSum d (r / 2) u hlt]
      have hTopF : Nat.testBit u (d + 1 - 1 - 0) = false := by
        simpa [show d + 1 - 1 - 0 = d by omega, hTopBit] using show ¬ (2 ^ d ≤ u) by omega
      rw [if_neg (by rw [hTopF]; exact Bool.false_ne_true), add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hSub j (Finset.mem_range.mp hj), hPowDiv (j + 1), hPowDiv j]
    · have hGe : 2 ^ d ≤ u := by omega
      have hTopT : Nat.testBit u (d + 1 - 1 - 0) = true := by
        simpa [show d + 1 - 1 - 0 = d by omega, hTopBit] using hGe
      have hBitsSub : ∀ j < d, Nat.testBit (u - 2 ^ d) (d - 1 - j) = Nat.testBit u (d - 1 - j) := fun j hj => by
        have hEq : u = (u - 2 ^ d) + 2 ^ d := (Nat.sub_add_cancel hGe).symm
        have hkLt : d - 1 - j < d := by omega
        conv_rhs => rw [hEq]
        rw [testBit_add_two_pow _ hkLt]
      rw [if_neg hlt, Nat.cast_add, bradyOff_eq_bitSum d (r / 2) (u - 2 ^ d) (by omega)]
      rw [if_pos hTopT, pow_zero, Nat.div_one, pow_one, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjLt := Finset.mem_range.mp hj
      rw [hSub j hjLt, hBitsSub j hjLt, hPowDiv (j + 1), hPowDiv j]

private lemma nat_eq_bitSum_rev : ∀ (d u : ℕ), u < 2 ^ d →
    (u : ℤ) = ∑ j ∈ Finset.range d, if Nat.testBit u (d - 1 - j) then (2 ^ (d - 1 - j) : ℤ) else 0
  | 0, u, hu => by
    have h0 : u = 0 := by omega
    subst u
    simp
  | d + 1, u, hu => by
    rw [Finset.sum_range_succ']
    have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    have hTopBit : Nat.testBit u d = decide (2 ^ d ≤ u) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      by_cases hlt : u < 2 ^ d
      · rw [Nat.div_eq_of_lt hlt]; simp [show ¬ (2 ^ d ≤ u) by omega]
      · have hDiv1 : u / 2 ^ d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hDiv1]; simp [show 2 ^ d ≤ u by omega]
    by_cases hlt : u < 2 ^ d
    · have hTopF : Nat.testBit u (d + 1 - 1 - 0) = false := by
        simpa [show d + 1 - 1 - 0 = d by omega, hTopBit] using show ¬ (2 ^ d ≤ u) by omega
      rw [if_neg (by rw [hTopF]; exact Bool.false_ne_true), add_zero, nat_eq_bitSum_rev d u hlt]
      exact Finset.sum_congr rfl fun j hj => by rw [show d + 1 - 1 - (j + 1) = d - 1 - j by omega]
    · have hGe : 2 ^ d ≤ u := by omega
      have hTopT : Nat.testBit u (d + 1 - 1 - 0) = true := by
        simpa [show d + 1 - 1 - 0 = d by omega, hTopBit] using hGe
      rw [if_pos hTopT, show d + 1 - 1 - 0 = d by omega]
      have hSub := nat_eq_bitSum_rev d (u - 2 ^ d) (by omega)
      have hSumEq : (∑ j ∈ Finset.range d, if Nat.testBit u (d + 1 - 1 - (j + 1)) then (2 ^ (d + 1 - 1 - (j + 1)) : ℤ) else 0) =
          (u - 2 ^ d : ℕ) := by
        rw [hSub]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjLt := Finset.mem_range.mp hj
        rw [show d + 1 - 1 - (j + 1) = d - 1 - j by omega]
        have hEq : u = (u - 2 ^ d) + 2 ^ d := (Nat.sub_add_cancel hGe).symm
        conv_lhs => rw [hEq]
        rw [testBit_add_two_pow _ (by omega : d - 1 - j < d)]
      rw [hSumEq]
      have hCast : ((u - 2 ^ d : ℕ) : ℤ) + (2 ^ d : ℤ) = (u : ℤ) := by
        exact_mod_cast Nat.sub_add_cancel hGe
      exact hCast.symm

private def bradyTerm9 (r j : ℕ) : ℤ :=
  511 * ((r / 2 ^ (j + 1) + (r / 2 ^ j) % 2 : ℕ) : ℤ) - (r : ℤ) * (2 ^ (8 - j) : ℤ)

private def bradyPosSum9 (r : ℕ) : ℤ :=
  ∑ j ∈ Finset.range 9, max 0 (bradyTerm9 r j)

private def bradyNegSum9 (r : ℕ) : ℤ :=
  ∑ j ∈ Finset.range 9, max 0 (-(bradyTerm9 r j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem bradyPosNeg9_le_738 :
    ∀ r : Fin 512, bradyPosSum9 r.1 ≤ 738 ∧ bradyNegSum9 r.1 ≤ 738 := by
  decide

/-- **EXACT 9-LEVEL BRADY DEVIATION THEOREM (`bradyOff9_dev_exact`)**:
    For EVERY `r < 512` and EVERY `u < 512`, `|511 * bradyOff 9 r u - r * u| ≤ 738`
    (verified purely in the kernel via 512-entry `decide` with ZERO `u`-loop)! -/
theorem bradyOff9_dev_exact {r u : ℕ} (hr : r < 512) (hu : u < 512) :
    -(738 : ℤ) ≤ 511 * (bradyOff 9 r u : ℤ) - (r : ℤ) * (u : ℤ) ∧
    511 * (bradyOff 9 r u : ℤ) - (r : ℤ) * (u : ℤ) ≤ 738 := by
  have h1 := bradyOff_eq_bitSum 9 r u hu
  have h2 := nat_eq_bitSum_rev 9 u hu
  have hDiff : 511 * (bradyOff 9 r u : ℤ) - (r : ℤ) * (u : ℤ) =
      ∑ j ∈ Finset.range 9, if Nat.testBit u (8 - j) then bradyTerm9 r j else 0 := by
    rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold bradyTerm9; split_ifs <;> ring
  have hB := bradyPosNeg9_le_738 ⟨r, hr⟩
  rw [hDiff]
  constructor
  · have hLo : -bradyNegSum9 r ≤ ∑ j ∈ Finset.range 9, if Nat.testBit u (8 - j) then bradyTerm9 r j else 0 := by
      unfold bradyNegSum9; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · linarith [le_max_right (0 : ℤ) (-(bradyTerm9 r j))]
      · linarith [le_max_left (0 : ℤ) (-(bradyTerm9 r j))]
    linarith [hB.2]
  · have hHi : (∑ j ∈ Finset.range 9, if Nat.testBit u (8 - j) then bradyTerm9 r j else 0) ≤ bradyPosSum9 r := by
      unfold bradyPosSum9
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact le_max_right 0 _
      · exact le_max_left 0 _
    linarith [hB.1]

/-! ### 6. Exact Real-Analytic Column Integral Bound (`col_integral_le_colDilatedVal`) -/


private lemma integral_affine_Ico_le {a b Y0 lenY p q c : ℝ}
    (hab : a < b) (hlen : 0 < lenY) (hc : 0 ≤ c) :
    ∫ t in a..b, (if p ≤ Y0 + lenY * ((t - a) / (b - a)) ∧ Y0 + lenY * ((t - a) / (b - a)) < q then c else 0) ≤
      c * (b - a) * (max 0 (min (Y0 + lenY) q - max Y0 p) / lenY) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let α : ℝ := a + (b - a) * ((max Y0 p - Y0) / lenY)
  let β : ℝ := a + (b - a) * ((min (Y0 + lenY) q - Y0) / lenY)
  by_cases hEmpty : min (Y0 + lenY) q ≤ max Y0 p
  · have hZero : ∀ t ∈ Set.Ioo a b,
        (if p ≤ Y0 + lenY * ((t - a) / (b - a)) ∧ Y0 + lenY * ((t - a) / (b - a)) < q then c else 0) = 0 := by
      intro t ht
      have h0 : 0 < (t - a) / (b - a) := div_pos (sub_pos.mpr ht.1) hba
      have h1 : (t - a) / (b - a) < 1 := (div_lt_one hba).mpr (by linarith [ht.2])
      have hYLo : Y0 < Y0 + lenY * ((t - a) / (b - a)) := by nlinarith
      have hYHi : Y0 + lenY * ((t - a) / (b - a)) < Y0 + lenY := by nlinarith
      rw [if_neg]
      rintro ⟨hp, hq⟩
      have hMax : max Y0 p ≤ Y0 + lenY * ((t - a) / (b - a)) := max_le hYLo.le hp
      exact (not_lt_of_ge hEmpty) (lt_min (hMax.trans_lt hYHi) (hMax.trans_lt hq))
    have hEq0 : ∫ t in a..b, (if p ≤ Y0 + lenY * ((t - a) / (b - a)) ∧ Y0 + lenY * ((t - a) / (b - a)) < q then c else 0) =
        ∫ _t in a..b, (0 : ℝ) :=
      intervalIntegral.integral_congr_ae (by
        filter_upwards [ae_ne_point a, ae_ne_point b] with t hta htb htMem
        rw [Set.uIoc_of_le hab.le] at htMem
        exact hZero t ⟨lt_of_le_of_ne htMem.1.le (Ne.symm hta), lt_of_le_of_ne htMem.2 htb⟩)
    rw [hEq0, intervalIntegral.integral_zero]
    positivity
  · push Not at hEmpty
    have hαGe : a ≤ α := by
      dsimp only [α]
      have : 0 ≤ (max Y0 p - Y0) / lenY := div_nonneg (sub_nonneg.mpr (le_max_left _ _)) hlen.le
      nlinarith
    have hβLe : β ≤ b := by
      dsimp only [β]
      have : (min (Y0 + lenY) q - Y0) / lenY ≤ 1 := (div_le_one hlen).mpr (by linarith [min_le_left (Y0 + lenY) q])
      nlinarith
    have hαβ : α ≤ β := by
      dsimp only [α, β]
      have : (max Y0 p - Y0) / lenY ≤ (min (Y0 + lenY) q - Y0) / lenY :=
        div_le_div_of_nonneg_right (by linarith) hlen.le
      nlinarith
    have hStepEq : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc a b →
        (if p ≤ Y0 + lenY * ((t - a) / (b - a)) ∧ Y0 + lenY * ((t - a) / (b - a)) < q then c else 0) =
        (if α ≤ t ∧ t ≤ β then c else 0) := by
      filter_upwards [ae_ne_point a, ae_ne_point b, ae_ne_point α, ae_ne_point β] with t hta htb htα htβ htMem
      rw [Set.uIoc_of_le hab.le] at htMem
      have hta' : a < t := lt_of_le_of_ne htMem.1.le (Ne.symm hta)
      have htb' : t < b := lt_of_le_of_ne htMem.2 htb
      have hYLo : Y0 < Y0 + lenY * ((t - a) / (b - a)) := by
        have := div_pos (sub_pos.mpr hta') hba; nlinarith
      have hYHi : Y0 + lenY * ((t - a) / (b - a)) < Y0 + lenY := by
        have := (div_lt_one hba).mpr (by linarith : t - a < b - a); nlinarith
      have hIff1 : p ≤ Y0 + lenY * ((t - a) / (b - a)) ↔ α ≤ t := by
        dsimp only [α]
        constructor
        · intro hp
          have hMax : max Y0 p ≤ Y0 + lenY * ((t - a) / (b - a)) := max_le hYLo.le hp
          have h1 : (max Y0 p - Y0) / lenY ≤ (t - a) / (b - a) := (div_le_iff₀ hlen).mpr (by linarith)
          have h2 : (b - a) * ((max Y0 p - Y0) / lenY) ≤ t - a := by
            have := mul_le_mul_of_nonneg_left h1 hba.le
            rwa [mul_div_cancel₀ _ hba.ne'] at this
          linarith
        · intro hαt
          have h1 : (max Y0 p - Y0) / lenY ≤ (t - a) / (b - a) := by
            rw [le_div_iff₀ hba]
            have : (b - a) * ((max Y0 p - Y0) / lenY) ≤ t - a := by linarith
            linarith
          have h2 := (div_le_iff₀ hlen).mp h1
          exact le_trans (le_max_right Y0 p) (by linarith)
      have hIff2 : Y0 + lenY * ((t - a) / (b - a)) < q ↔ t ≤ β := by
        dsimp only [β]
        constructor
        · intro hq
          have hMin : Y0 + lenY * ((t - a) / (b - a)) ≤ min (Y0 + lenY) q := le_min hYHi.le hq.le
          have h1 : (t - a) / (b - a) ≤ (min (Y0 + lenY) q - Y0) / lenY := (le_div_iff₀ hlen).mpr (by linarith)
          have h2 := mul_le_mul_of_nonneg_left h1 hba.le
          rw [mul_div_cancel₀ _ hba.ne'] at h2
          linarith
        · intro htβ'
          have htLt : t < β := lt_of_le_of_ne htβ' htβ
          have h1 : (t - a) / (b - a) < (min (Y0 + lenY) q - Y0) / lenY := by
            rw [div_lt_iff₀ hba]
            have : t - a < (b - a) * ((min (Y0 + lenY) q - Y0) / lenY) := by linarith
            linarith
          have h2 := (lt_div_iff₀ hlen).mp h1
          exact lt_of_lt_of_le (by linarith) (min_le_right (Y0 + lenY) q)
      by_cases hA : α ≤ t ∧ t ≤ β
      · rw [if_pos hA, if_pos ⟨hIff1.mpr hA.1, hIff2.mpr hA.2⟩]
      · rw [if_neg hA, if_neg (fun h => hA ⟨hIff1.mp h.1, hIff2.mp h.2⟩)]
    rw [intervalIntegral.integral_congr_ae hStepEq]
    -- Split `a..b` as `a..α`, `α..β`, `β..b`!
    have hInside : ∀ t, α < t → t < β → (if α ≤ t ∧ t ≤ β then c else 0) = c := by
      intro t hlo hhi
      simp [hlo.le, hhi.le]
    have hLeft : ∀ t, t < α → (if α ≤ t ∧ t ≤ β then c else 0) = 0 := by
      intro t ht
      simp [not_le_of_gt ht]
    have hRight : ∀ t, β < t → (if α ≤ t ∧ t ≤ β then c else 0) = 0 := by
      intro t ht
      simp [not_le_of_gt ht]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_step_interval hαGe hInside hLeft hRight)
      (intervalIntegrable_step_interval (le_trans hαβ hβLe) hInside hLeft hRight)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_step_interval hαβ hInside hLeft hRight)
      (intervalIntegrable_step_interval hβLe hInside hLeft hRight)
    have hI0 : ∫ t in a..α, (if α ≤ t ∧ t ≤ β then c else 0) = 0 := by
      have := integral_eq_const_of_Ioo hαGe (f := fun t => if α ≤ t ∧ t ≤ β then c else 0) (c := 0)
        (fun t ht => by rw [if_neg]; rintro ⟨h, _⟩; linarith [ht.2])
      simpa using this
    have hI2 : ∫ t in β..b, (if α ≤ t ∧ t ≤ β then c else 0) = 0 := by
      have := integral_eq_const_of_Ioo hβLe (f := fun t => if α ≤ t ∧ t ≤ β then c else 0) (c := 0)
        (fun t ht => by rw [if_neg]; rintro ⟨_, h⟩; linarith [ht.1])
      simpa using this
    have hI1 : ∫ t in α..β, (if α ≤ t ∧ t ≤ β then c else 0) = c * (β - α) := by
      have := integral_eq_const_of_Ioo hαβ (f := fun t => if α ≤ t ∧ t ≤ β then c else 0) (c := c)
        (fun t ht => by rw [if_pos ⟨ht.1.le, ht.2.le⟩])
      linarith
    have hTotal : ∫ t in a..b, (if α ≤ t ∧ t ≤ β then c else 0) = c * (β - α) := by linarith
    rw [hTotal, max_eq_right (sub_nonneg.mpr hEmpty.le)]
    have hSub : β - α = (b - a) * ((min (Y0 + lenY) q - max Y0 p) / lenY) := by
      dsimp only [α, β]; ring
    rw [hSub]; linarith

private lemma natInterLen_cast (a b c d : ℕ) :
    (natInterLen a b c d : ℝ) = max 0 (min (b : ℝ) (d : ℝ) - max (a : ℝ) (c : ℝ)) := by
  have hLo : (if c ≤ a then a else c) = max a c := by
    split_ifs with h
    · exact (max_eq_left h).symm
    · exact (max_eq_right (le_of_not_ge h)).symm
  have hHi : (if b ≤ d then b else d) = min b d := by
    split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (le_of_not_ge h)).symm
  simp only [natInterLen, hLo, hHi, ← Nat.cast_min, ← Nat.cast_max]
  by_cases h : max a c < min b d
  · have hle : ((max a c : ℕ) : ℝ) ≤ ((min b d : ℕ) : ℝ) := by exact_mod_cast h.le
    rw [if_pos h, Nat.cast_sub h.le, max_eq_right (sub_nonneg.mpr hle)]
  · have hle : ((min b d : ℕ) : ℝ) ≤ ((max a c : ℕ) : ℝ) := by exact_mod_cast le_of_not_gt h
    rw [if_neg h, Nat.cast_zero, max_eq_left (sub_nonpos.mpr hle)]

private lemma colDilatedVal_loop_eq (rowVal : ℕ → ℕ) (M D_y shift Y0 Y1 d_rad : ℕ) :
    let term : ℕ → ℕ := fun vv =>
      let g := rowVal vv
      let gm1 := if vv > 0 then rowVal (vv - 1) else 0
      let gp1 := if vv + 1 < M then rowVal (vv + 1) else 0
      let e1m := if gm1 > g then gm1 - g else 0
      let e1p := if gp1 > g then gp1 - g else 0
      let pLo := shift + vv * D_y
      let pHi := pLo + D_y
      let ov0 := natInterLen Y0 Y1 pLo pHi
      let ov1m := natInterLen Y0 Y1 pLo (pLo + d_rad)
      let ov1p := natInterLen Y0 Y1 (pHi - d_rad) pHi
      let extraL := if vv = 0 then g * natInterLen Y0 Y1 (pLo - d_rad) pLo else 0
      let extraR := if vv + 1 = M then g * natInterLen Y0 Y1 pHi (pHi + d_rad) else 0
      g * ov0 + e1m * ov1m + e1p * ov1p + extraL + extraR
    ∀ (rem vv acc : ℕ),
      colDilatedVal.loop rowVal M D_y shift Y0 Y1 d_rad vv rem acc =
        acc + ∑ k ∈ Finset.range rem, term (vv + k) := by
  intro term rem
  induction rem with
  | zero => intro vv acc; simp [colDilatedVal.loop]
  | succ k ih =>
    intro vv acc
    unfold colDilatedVal.loop
    dsimp only
    rw [ih (vv + 1), Finset.sum_range_succ', Nat.add_zero]
    have hShift : ∑ i ∈ Finset.range k, term (vv + 1 + i) = ∑ i ∈ Finset.range k, term (vv + (i + 1)) :=
      Finset.sum_congr rfl fun i _ => by rw [show vv + 1 + i = vv + (i + 1) by omega]
    rw [hShift, Nat.add_zero vv, Nat.add_assoc, Nat.add_comm (term vv)]

/-- Exact unnormalized integer column overlap sum `colRawSum` (`= ∑ vv < M, natTerm vv`, ZERO `ceilDiv` loss!). -/
def colRawSum (rowVal : ℕ → ℕ) (M Bsub q_idx B_off j : ℕ) : ℕ :=
  let D_y : ℕ := 5110 * Bsub
  let shift : ℕ := 100000000
  let y_base_sh : ℕ := shift + 5110 * j - 5110 * B_off
  let Y0 : ℕ := y_base_sh + 4599
  let lenY : ℕ := 2555 * (2 * q_idx + 1)
  let Y1 : ℕ := Y0 + lenY
  let d_rad : ℕ := 14540
  ∑ vv ∈ Finset.range M,
    let g := rowVal vv
    let gm1 := if vv > 0 then rowVal (vv - 1) else 0
    let gp1 := if vv + 1 < M then rowVal (vv + 1) else 0
    let e1m := if gm1 > g then gm1 - g else 0
    let e1p := if gp1 > g then gp1 - g else 0
    let pLo := shift + vv * D_y
    let pHi := pLo + D_y
    g * natInterLen Y0 Y1 pLo pHi + e1m * natInterLen Y0 Y1 pLo (pLo + d_rad) +
      e1p * natInterLen Y0 Y1 (pHi - d_rad) pHi +
      (if vv = 0 then g * natInterLen Y0 Y1 (pLo - d_rad) pLo else 0) +
      (if vv + 1 = M then g * natInterLen Y0 Y1 pHi (pHi + d_rad) else 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- **EXACT UNNORMALIZED COLUMN INTEGRAL BOUND (`col_integral_le_colRawSum`)**:
    ZERO per-column `ceilDiv` rounding loss! -/
theorem col_integral_le_colRawSum
    {M B Bsub q_idx r u B_off : ℕ} (hM : 0 < M) (hM400 : M ≤ 400) (hB : 0 < B)
    (hBsub4 : 4 ≤ Bsub) (hqIdx : q_idx < Bsub) (hr : r < 511) (hu : u < M)
    (hBoffSafe : 5110 * B_off + 14540 ≤ 100000000)
    (grid : Array ℕ) (rowVal : ℕ → ℕ) (hRow : ∀ v < M, grid[u * M + v]! = rowVal v)
    {x y s : ℝ} {j₀ : ℤ}
    (hsL : ((q_idx * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) ≤ s)
    (hsR : s ≤ ((q_idx * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ))
    (hjLo : (j₀ : ℝ) ≤ (y - s * x) * ((M * Bsub : ℕ) : ℝ))
    (hjHi : (y - s * x) * ((M * Bsub : ℕ) : ℝ) < (j₀ : ℝ) + 1)
    {j : ℕ} (hjEq : (j : ℤ) = j₀ + (q_idx * u : ℕ) + (bradyOff 9 r u : ℕ) + (B_off : ℤ)) :
    ∫ x' in ((u : ℝ) / (M : ℝ))..(((u + 1 : ℕ) : ℝ) / (M : ℝ)),
      extendZero (gridDensity M B grid) (x', y + s * (x' - x)) ≤
      (colRawSum rowVal M Bsub q_idx B_off j : ℝ) / ((M * B * (2555 * (2 * q_idx + 1)) : ℕ) : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hBsubPos : (0 : ℝ) < (Bsub : ℝ) := Nat.cast_pos.mpr (by omega)
  let D_y : ℕ := 5110 * Bsub
  let shift : ℕ := 100000000
  let y_base_sh : ℕ := shift + 5110 * j - 5110 * B_off
  let Y0 : ℕ := y_base_sh + 4599
  let lenY : ℕ := 2555 * (2 * q_idx + 1)
  let Y1 : ℕ := Y0 + lenY
  let d_rad : ℕ := 14540
  have hDyPos : 0 < D_y := by dsimp only [D_y]; omega
  have hLenPos : 0 < lenY := by dsimp only [lenY]; positivity
  have hLenPosR : (0 : ℝ) < (lenY : ℝ) := Nat.cast_pos.mpr hLenPos
  have hdRadLtDy : d_rad < D_y := by dsimp only [d_rad, D_y]; omega
  have haLt : (u : ℝ) / (M : ℝ) < ((u + 1 : ℕ) : ℝ) / (M : ℝ) := by
    apply div_lt_div_of_pos_right _ hMpos; push_cast; linarith
  have hSubAb : ((u + 1 : ℕ) : ℝ) / (M : ℝ) - (u : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
    push_cast; field_simp [hMpos.ne'] <;> ring
  -- Define `Y_aff(x') = Y0 + lenY * (M * x' - u)` and prove `|shift + D_y * M * (y + s*(x' - x)) - Y_aff(x')| ≤ d_rad`!
  let Y_aff : ℝ → ℝ := fun x' => (Y0 : ℝ) + (lenY : ℝ) * ((x' - (u : ℝ) / (M : ℝ)) / (((u + 1 : ℕ) : ℝ) / (M : ℝ) - (u : ℝ) / (M : ℝ)))
  have hBrady := bradyOff9_dev_exact (by omega : r < 512) (by omega : u < 512)
  have hYBaseCast : (y_base_sh : ℝ) = (shift : ℝ) + 5110 * ((j₀ : ℝ) + (q_idx : ℝ) * (u : ℝ) + (bradyOff 9 r u : ℝ)) := by
    have hGe : 5110 * B_off ≤ shift + 5110 * j := by dsimp only [shift]; omega
    have hInt : ((y_base_sh : ℕ) : ℤ) = (shift : ℤ) + 5110 * (j : ℤ) - 5110 * (B_off : ℤ) := by
      dsimp only [y_base_sh]
      rw [Nat.cast_sub hGe]
      norm_num [Nat.cast_add, Nat.cast_mul]
    have hReal : (y_base_sh : ℝ) = (shift : ℝ) + 5110 * (j : ℝ) - 5110 * (B_off : ℝ) := by
      exact_mod_cast hInt
    have hjR : (j : ℝ) = (j₀ : ℝ) + (q_idx : ℝ) * (u : ℝ) + (bradyOff 9 r u : ℝ) + (B_off : ℝ) := by
      have : (j : ℤ) = j₀ + (q_idx : ℤ) * (u : ℤ) + (bradyOff 9 r u : ℤ) + (B_off : ℤ) := by
        simpa [Nat.cast_mul] using hjEq
      exact_mod_cast this
    rw [hReal, hjR]; ring
  have hDev : ∀ x' ∈ Set.Ioo ((u : ℝ) / (M : ℝ)) (((u + 1 : ℕ) : ℝ) / (M : ℝ)),
      |((shift : ℝ) + (D_y : ℝ) * ((M : ℝ) * (y + s * (x' - x)))) - Y_aff x'| ≤ (d_rad : ℝ) := by
    intro x' hx'
    set θ : ℝ := (M : ℝ) * x' - (u : ℝ)
    have hθ0 : 0 < θ := by
      have := mul_lt_mul_of_pos_left hx'.1 hMpos; rw [mul_div_cancel₀ _ hMpos.ne'] at this; linarith
    have hθ1 : θ < 1 := by
      have := mul_lt_mul_of_pos_left hx'.2 hMpos; rw [mul_div_cancel₀ _ hMpos.ne'] at this; push_cast at this; linarith
    have hYaffEq : Y_aff x' = (shift : ℝ) + 5110 * ((j₀ : ℝ) + (q_idx : ℝ) * (u : ℝ) + (bradyOff 9 r u : ℝ)) +
        4599 + 2555 * (2 * (q_idx : ℝ) + 1) * θ := by
      dsimp only [Y_aff, Y0, lenY]
      rw [hSubAb, show (x' - (u : ℝ) / (M : ℝ)) / (1 / (M : ℝ)) = θ by dsimp only [θ]; field_simp [hMpos.ne']]
      push_cast
      rw [hYBaseCast] <;> ring
    have hActualEq : (shift : ℝ) + (D_y : ℝ) * ((M : ℝ) * (y + s * (x' - x))) =
        (shift : ℝ) + 5110 * ((y - s * x) * ((M * Bsub : ℕ) : ℝ) + (s * (Bsub : ℝ)) * (u : ℝ) + (s * (Bsub : ℝ)) * θ) := by
      dsimp only [D_y, θ]; push_cast <;> ring
    have hsLo' : (q_idx : ℝ) + (r : ℝ) / 511 ≤ s * (Bsub : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hsL hBsubPos.le
      have hEq : ((q_idx * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) * (Bsub : ℝ) = (q_idx : ℝ) + (r : ℝ) / 511 := by
        push_cast; field_simp [hBsubPos.ne'] <;> ring
      linarith
    have hsHi' : s * (Bsub : ℝ) ≤ (q_idx : ℝ) + ((r : ℝ) + 1) / 511 := by
      have h := mul_le_mul_of_nonneg_right hsR hBsubPos.le
      have hEq : ((q_idx * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) * (Bsub : ℝ) = (q_idx : ℝ) + ((r : ℝ) + 1) / 511 := by
        push_cast; field_simp [hBsubPos.ne'] <;> ring
      linarith
    have hBradyLo : -(738 : ℝ) ≤ 511 * (bradyOff 9 r u : ℝ) - (r : ℝ) * (u : ℝ) := by exact_mod_cast hBrady.1
    have hBradyHi : 511 * (bradyOff 9 r u : ℝ) - (r : ℝ) * (u : ℝ) ≤ 738 := by exact_mod_cast hBrady.2
    have hu400 : (u : ℝ) ≤ 400 := by exact_mod_cast (by omega : u ≤ 400)
    have hr510 : (r : ℝ) + 1 ≤ 511 := by exact_mod_cast (by omega : r + 1 ≤ 511)
    have hDiffEq : ((shift : ℝ) + (D_y : ℝ) * ((M : ℝ) * (y + s * (x' - x)))) - Y_aff x' =
        5110 * ((y - s * x) * ((M * Bsub : ℕ) : ℝ) - (j₀ : ℝ)) - 4599 +
        5110 * ((s * (Bsub : ℝ) - (q_idx : ℝ)) * (u : ℝ) - (bradyOff 9 r u : ℝ)) +
        5110 * (s * (Bsub : ℝ) - (q_idx : ℝ) - (1 / 2 : ℝ)) * θ := by
      rw [hActualEq, hYaffEq]; ring
    rw [hDiffEq, abs_le]
    have hMidLo : -(7380 : ℝ) ≤ 5110 * ((s * (Bsub : ℝ) - (q_idx : ℝ)) * (u : ℝ) - (bradyOff 9 r u : ℝ)) := by
      have h1 : (r : ℝ) / 511 * (u : ℝ) ≤ (s * (Bsub : ℝ) - (q_idx : ℝ)) * (u : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg u)
      nlinarith only [h1, hBradyHi]
    have hMidHi : 5110 * ((s * (Bsub : ℝ) - (q_idx : ℝ)) * (u : ℝ) - (bradyOff 9 r u : ℝ)) ≤ 11380 := by
      have h1 : (s * (Bsub : ℝ) - (q_idx : ℝ)) * (u : ℝ) ≤ ((r : ℝ) + 1) / 511 * (u : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg u)
      nlinarith only [h1, hBradyLo, hu400]
    have hThetaLo : -(2555 : ℝ) ≤ 5110 * (s * (Bsub : ℝ) - (q_idx : ℝ) - (1 / 2 : ℝ)) * θ := by
      have h1 : -(1 / 2 : ℝ) ≤ s * (Bsub : ℝ) - (q_idx : ℝ) - (1 / 2 : ℝ) := by
        have : (0 : ℝ) ≤ (r : ℝ) / 511 := by positivity
        linarith
      have hMul := mul_le_mul_of_nonneg_right h1 hθ0.le
      linarith only [hMul, hθ1]
    have hThetaHi : 5110 * (s * (Bsub : ℝ) - (q_idx : ℝ) - (1 / 2 : ℝ)) * θ ≤ 2555 := by
      have h1 : s * (Bsub : ℝ) - (q_idx : ℝ) - (1 / 2 : ℝ) ≤ 1 / 2 := by
        have : ((r : ℝ) + 1) / 511 ≤ 1 := (div_le_one (by norm_num)).mpr hr510
        linarith
      have hMul := mul_le_mul_of_nonneg_right h1 hθ0.le
      linarith only [hMul, hθ1]
    dsimp only [d_rad]; push_cast
    push_cast at hjLo hjHi
    constructor <;> linarith only [hMidLo, hMidHi, hThetaLo, hThetaHi, hjLo, hjHi]
  let ind : ℕ → ℕ → ℝ → ℝ := fun p q t =>
    if (p : ℝ) ≤ Y_aff t ∧ Y_aff t < (q : ℝ) then 1 else 0
  let lo (v : ℕ) := shift + v * D_y
  let hi (v : ℕ) := lo v + D_y
  let weights (v : ℕ) : Fin 5 → ℕ := ![
    rowVal v,
    (if 0 < v then rowVal (v - 1) else 0) - rowVal v,
    (if v + 1 < M then rowVal (v + 1) else 0) - rowVal v,
    if v = 0 then rowVal v else 0,
    if v + 1 = M then rowVal v else 0]
  let lefts (v : ℕ) : Fin 5 → ℕ := ![lo v, lo v, hi v - d_rad, lo v - d_rad, hi v]
  let rights (v : ℕ) : Fin 5 → ℕ := ![hi v, lo v + d_rad, hi v, lo v, hi v + d_rad]
  let piece (v : ℕ) (t : ℝ) (i : Fin 5) : ℝ :=
    (weights v i : ℝ) * ind (lefts v i) (rights v i) t
  let rowTermFn (v : ℕ) (t : ℝ) : ℝ := (∑ i, piece v t i) / B
  have hPieceNN (v : ℕ) (t : ℝ) (i : Fin 5) : 0 ≤ piece v t i := by
    apply mul_nonneg (Nat.cast_nonneg _)
    dsimp only [ind]
    split_ifs <;> norm_num
  have hTermNN (v : ℕ) (t : ℝ) : 0 ≤ rowTermFn v t :=
    div_nonneg (Finset.sum_nonneg fun i _ => hPieceNN v t i) hBpos.le
  have hDomSum (v : ℕ) (hv : v < M) (t : ℝ) (I : Finset (Fin 5)) :
      (∑ i ∈ I, piece v t i) / (B : ℝ) ≤ ∑ k ∈ Finset.range M, rowTermFn k t := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => rowTermFn k t)
      (fun k _ => hTermNN k t) (Finset.mem_range.mpr hv))
    apply div_le_div_of_nonneg_right _ hBpos.le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun i _ _ => hPieceNN v t i)
  have hIndOne {p q : ℕ} {t : ℝ} (h : (p : ℝ) ≤ Y_aff t ∧ Y_aff t < (q : ℝ)) :
      ind p q t = 1 := if_pos h
  have hLoCast (v : ℕ) : (lo v : ℝ) = (shift : ℝ) + (v : ℝ) * (D_y : ℝ) := by
    simp only [lo, Nat.cast_add, Nat.cast_mul]
  have hHiCast (v : ℕ) : (hi v : ℝ) = (shift : ℝ) + ((v : ℝ) + 1) * (D_y : ℝ) := by
    rw [show hi v = lo v + D_y by rfl, Nat.cast_add, hLoCast]
    ring
  have hDyPosR : (0 : ℝ) < (D_y : ℝ) := Nat.cast_pos.mpr hDyPos
  have hRadLtR : (d_rad : ℝ) < (D_y : ℝ) := by exact_mod_cast hdRadLtDy
  have hRadLeLo (v : ℕ) : d_rad ≤ lo v := by
    have hs : d_rad ≤ shift := by decide
    exact hs.trans (Nat.le_add_right _ _)
  have hRadLeHi (v : ℕ) : d_rad ≤ hi v :=
    (hRadLeLo v).trans (Nat.le_add_right _ _)
  have hPtDom : ∀ t ∈ Set.Ioo ((u : ℝ) / (M : ℝ)) (((u + 1 : ℕ) : ℝ) / (M : ℝ)),
      extendZero (gridDensity M B grid) (t, y + s * (t - x)) ≤ ∑ v ∈ Finset.range M, rowTermFn v t := by
    intro t ht
    have ht0 : 0 ≤ t := (div_nonneg (Nat.cast_nonneg u) hMpos.le).trans ht.1.le
    have ht1 : t < 1 := lt_of_lt_of_le ht.2 ((div_le_one hMpos).mpr (by exact_mod_cast Nat.succ_le_of_lt hu))
    let z := y + s * (t - x)
    change extendZero (gridDensity M B grid) (t, z) ≤ _
    by_cases hz : 0 ≤ z ∧ z < 1
    · have huFl : Nat.floor (t * (M : ℝ)) = u := by
        rw [Nat.floor_eq_iff (mul_nonneg ht0 hMpos.le)]
        refine ⟨(div_le_iff₀ hMpos).mp ht.1.le, ?_⟩
        simpa only [Nat.cast_add, Nat.cast_one] using (lt_div_iff₀ hMpos).mp ht.2
      let v := Nat.floor (z * (M : ℝ))
      have hz0 : 0 ≤ z * (M : ℝ) := mul_nonneg hz.1 hMpos.le
      have hv : v < M := (Nat.floor_lt hz0).mpr (by simpa using mul_lt_mul_of_pos_right hz.2 hMpos)
      have hGrid : extendZero (gridDensity M B grid) (t, z) = (rowVal v : ℝ) / (B : ℝ) := by
        unfold extendZero gridDensity
        rw [if_pos ⟨ht0, ht1.le, hz.1, hz.2.le⟩, if_pos ⟨ht0, ht1, hz.1, hz.2⟩, huFl, hRow v hv]
      rw [hGrid]
      have hVLo : (v : ℝ) ≤ z * (M : ℝ) := Nat.floor_le hz0
      have hVHi : z * (M : ℝ) < (v : ℝ) + 1 := Nat.lt_floor_add_one _
      have hDeviation : |(shift : ℝ) + (z * (M : ℝ)) * (D_y : ℝ) - Y_aff t| ≤ (d_rad : ℝ) := by
        convert hDev t ht using 2 <;> dsimp only [z] <;> ring
      have hLower : (lo v : ℝ) - (d_rad : ℝ) ≤ Y_aff t := by
        rw [hLoCast]
        have hmul := mul_le_mul_of_nonneg_right hVLo hDyPosR.le
        linarith only [hmul, (abs_le.mp hDeviation).2]
      have hUpper : Y_aff t < (hi v : ℝ) + (d_rad : ℝ) := by
        rw [hHiCast]
        have hmul := mul_lt_mul_of_pos_right hVHi hDyPosR
        linarith only [hmul, (abs_le.mp hDeviation).1]
      by_cases hLeft : Y_aff t < (shift : ℝ)
      · have hv0 : v = 0 := by
          by_contra h
          have hvOne : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
          have hmul := mul_le_mul_of_nonneg_right hvOne hDyPosR.le
          rw [hLoCast] at hLower
          linarith only [hLower, hLeft, hmul, hRadLtR]
        have hBand : ((lo 0 - d_rad : ℕ) : ℝ) ≤ Y_aff t ∧ Y_aff t < (lo 0 : ℝ) := by
          rw [Nat.cast_sub (hRadLeLo 0), ← hv0]
          refine ⟨hLower, ?_⟩
          simpa only [hv0, hLoCast, Nat.cast_zero, zero_mul, add_zero] using hLeft
        rw [hv0]
        refine le_trans ?_ (hDomSum 0 hM t {3})
        rw [Finset.sum_singleton]
        change _ ≤ (rowVal 0 : ℝ) * ind (lo 0 - d_rad) (lo 0) t / (B : ℝ)
        rw [hIndOne hBand, mul_one]
      · by_cases hRight : (shift : ℝ) + (M : ℝ) * (D_y : ℝ) ≤ Y_aff t
        · have hLast : v + 1 = M := by
            by_contra h
            have hvGap : (v : ℝ) + 1 + 1 ≤ (M : ℝ) := by exact_mod_cast (by omega : v + 1 + 1 ≤ M)
            have hmul := mul_le_mul_of_nonneg_right hvGap hDyPosR.le
            rw [hHiCast] at hUpper
            linarith only [hUpper, hRight, hmul, hRadLtR]
          have hHiM : (hi v : ℝ) = (shift : ℝ) + (M : ℝ) * (D_y : ℝ) := by
            rw [hHiCast, show (v : ℝ) + 1 = (M : ℝ) by exact_mod_cast hLast]
          have hBand : (hi v : ℝ) ≤ Y_aff t ∧ Y_aff t < ((hi v + d_rad : ℕ) : ℝ) :=
            ⟨by rwa [hHiM], by rw [Nat.cast_add]; exact hUpper⟩
          refine le_trans ?_ (hDomSum v hv t {4})
          rw [Finset.sum_singleton]
          change _ ≤ ((if v + 1 = M then rowVal v else 0 : ℕ) : ℝ) * ind (hi v) (hi v + d_rad) t / (B : ℝ)
          rw [if_pos hLast, hIndOne hBand, mul_one]
        · let zz := (Y_aff t - (shift : ℝ)) / (D_y : ℝ)
          have hzz0 : 0 ≤ zz := div_nonneg (sub_nonneg.mpr (le_of_not_gt hLeft)) hDyPosR.le
          let w := Nat.floor zz
          have hw : w < M := by
            apply (Nat.floor_lt hzz0).mpr
            dsimp only [zz]
            rw [div_lt_iff₀ hDyPosR]
            linarith only [lt_of_not_ge hRight]
          have hwLo : (lo w : ℝ) ≤ Y_aff t := by
            rw [hLoCast]
            have h := Nat.floor_le hzz0
            change (w : ℝ) ≤ (Y_aff t - (shift : ℝ)) / (D_y : ℝ) at h
            linarith only [(le_div_iff₀ hDyPosR).mp h]
          have hwHi : Y_aff t < (hi w : ℝ) := by
            rw [hHiCast]
            have h := Nat.lt_floor_add_one zz
            change (Y_aff t - (shift : ℝ)) / (D_y : ℝ) < (w : ℝ) + 1 at h
            linarith only [(div_lt_iff₀ hDyPosR).mp h]
          have hMain : ind (lo w) (hi w) t = 1 := hIndOne ⟨hwLo, hwHi⟩
          rcases lt_trichotomy v w with hLess | hEq | hMore
          · have hStep : v + 1 = w := by
              by_contra h
              have hGap : (v : ℝ) + 1 + 1 ≤ (w : ℝ) := by exact_mod_cast (by omega : v + 1 + 1 ≤ w)
              have hmul := mul_le_mul_of_nonneg_right hGap hDyPosR.le
              rw [hHiCast] at hUpper
              rw [hLoCast] at hwLo
              linarith only [hUpper, hwLo, hmul, hRadLtR]
            have hWPos : 0 < w := by omega
            have hWV : w - 1 = v := by omega
            have hEqual : hi v = lo w := by unfold hi lo; rw [← hStep]; ring
            have hExtra : ind (lo w) (lo w + d_rad) t = 1 := by
              apply hIndOne ⟨hwLo, ?_⟩
              rw [← hEqual, Nat.cast_add]
              exact hUpper
            refine le_trans ?_ (hDomSum w hw t {0, 1})
            apply div_le_div_of_nonneg_right _ hBpos.le
            rw [Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1} : Finset (Fin 5))), Finset.sum_singleton]
            change _ ≤ (rowVal w : ℝ) * ind (lo w) (hi w) t +
              (((if 0 < w then rowVal (w - 1) else 0) - rowVal w : ℕ) : ℝ) * ind (lo w) (lo w + d_rad) t
            rw [if_pos hWPos, hWV, hMain, hExtra, mul_one, mul_one]
            exact_mod_cast (show rowVal v ≤ rowVal w + (rowVal v - rowVal w) by omega)
          · rw [hEq]
            refine le_trans ?_ (hDomSum w hw t {0})
            simp only [Finset.sum_singleton, piece, weights, lefts, rights,
              Matrix.cons_val_zero, hMain, mul_one, le_refl]
          · have hStep : w + 1 = v := by
              by_contra h
              have hGap : (w : ℝ) + 1 + 1 ≤ (v : ℝ) := by exact_mod_cast (by omega : w + 1 + 1 ≤ v)
              have hmul := mul_le_mul_of_nonneg_right hGap hDyPosR.le
              rw [hLoCast] at hLower
              rw [hHiCast] at hwHi
              linarith only [hLower, hwHi, hmul, hRadLtR]
            have hWNext : w + 1 < M := by rwa [hStep]
            have hEqual : hi w = lo v := by unfold hi lo; rw [← hStep]; ring
            have hExtra : ind (hi w - d_rad) (hi w) t = 1 := by
              apply hIndOne ⟨?_, hwHi⟩
              rw [Nat.cast_sub (hRadLeHi w), hEqual]
              exact hLower
            refine le_trans ?_ (hDomSum w hw t {0, 2})
            apply div_le_div_of_nonneg_right _ hBpos.le
            rw [Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({2} : Finset (Fin 5))), Finset.sum_singleton]
            change _ ≤ (rowVal w : ℝ) * ind (lo w) (hi w) t +
              (((if w + 1 < M then rowVal (w + 1) else 0) - rowVal w : ℕ) : ℝ) * ind (hi w - d_rad) (hi w) t
            rw [if_pos hWNext, hStep, hMain, hExtra, mul_one, mul_one]
            exact_mod_cast (show rowVal v ≤ rowVal w + (rowVal v - rowVal w) by omega)
    · have hZero : extendZero (gridDensity M B grid) (t, z) = 0 := by
        unfold extendZero gridDensity
        by_cases hSquare : 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1
        · rw [if_pos hSquare, if_neg (fun h => hz ⟨h.2.2.1, h.2.2.2⟩)]
        · rw [if_neg hSquare]
      rw [hZero]
      exact Finset.sum_nonneg fun v _ => hTermNN v t
  let a := (u : ℝ) / (M : ℝ)
  let b := (((u + 1 : ℕ) : ℝ) / (M : ℝ))
  have hIntInd (p q : ℕ) : IntervalIntegrable (ind p q) volume a b := by
    have hContinuous : Continuous Y_aff := by dsimp only [Y_aff]; fun_prop
    let J := Y_aff ⁻¹' Set.Ico (p : ℝ) (q : ℝ)
    have hEq : ind p q = J.indicator (fun _ => (1 : ℝ)) := by
      funext t
      by_cases ht : t ∈ J
      · rw [Set.indicator_of_mem ht]
        exact if_pos ht
      · rw [Set.indicator_of_notMem ht]
        exact if_neg ht
    rw [hEq, intervalIntegrable_iff]
    have hConst := intervalIntegrable_iff.mp
      (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume) (a := a) (b := b))
    exact hConst.indicator (measurableSet_Ico.preimage hContinuous.measurable)
  have hIntPiece (v : ℕ) (i : Fin 5) : IntervalIntegrable (fun t => piece v t i) volume a b :=
    (hIntInd (lefts v i) (rights v i)).const_mul (weights v i : ℝ)
  have hIntRow (v : ℕ) (_ : v ∈ Finset.range M) : IntervalIntegrable (rowTermFn v) volume a b :=
    (intervalIntegrable_finset_sum Finset.univ fun i _ => hIntPiece v i).div_const B
  let natTerm (v : ℕ) := ∑ i, weights v i * natInterLen Y0 Y1 (lefts v i) (rights v i)
  have hIntRowLe (v : ℕ) (_ : v ∈ Finset.range M) :
      ∫ t in a..b, rowTermFn v t ≤ (natTerm v : ℝ) / ((M * B * lenY : ℕ) : ℝ) := by
    have hOne (i : Fin 5) :
        ∫ t in a..b, piece v t i ≤
          ((weights v i * natInterLen Y0 Y1 (lefts v i) (rights v i) : ℕ) : ℝ) / ((M : ℝ) * (lenY : ℝ)) := by
      have hCon : (fun t => piece v t i) =
          fun t => if (lefts v i : ℝ) ≤ Y_aff t ∧ Y_aff t < (rights v i : ℝ) then (weights v i : ℝ) else 0 := by
        funext t
        dsimp only [piece, ind]
        split_ifs <;> ring
      rw [hCon]
      refine le_trans (integral_affine_Ico_le haLt hLenPosR (Nat.cast_nonneg _)) ?_
      change _ * (b - a) * (_ / (lenY : ℝ)) ≤ _
      rw [show b - a = 1 / (M : ℝ) from hSubAb]
      simp only [Nat.cast_mul, natInterLen_cast, Y1, Nat.cast_add]
      apply le_of_eq
      field_simp [hMpos.ne', hLenPosR.ne'] <;> ring
    simp only [rowTermFn, intervalIntegral.integral_div]
    rw [intervalIntegral_finset_sum Finset.univ fun i _ => hIntPiece v i]
    refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hOne i) hBpos.le) ?_
    rw [← Finset.sum_div, ← Nat.cast_sum]
    change (natTerm v : ℝ) / ((M : ℝ) * (lenY : ℝ)) / (B : ℝ) ≤ _
    push_cast
    rw [div_div, mul_right_comm]
  have hNatTerm (v : ℕ) : natTerm v =
      let g := rowVal v
      let gm1 := if v > 0 then rowVal (v - 1) else 0
      let gp1 := if v + 1 < M then rowVal (v + 1) else 0
      let pLo := lo v
      let pHi := hi v
      g * natInterLen Y0 Y1 pLo pHi +
        (if gm1 > g then gm1 - g else 0) * natInterLen Y0 Y1 pLo (pLo + d_rad) +
        (if gp1 > g then gp1 - g else 0) * natInterLen Y0 Y1 (pHi - d_rad) pHi +
        (if v = 0 then g * natInterLen Y0 Y1 (pLo - d_rad) pLo else 0) +
        (if v + 1 = M then g * natInterLen Y0 Y1 pHi (pHi + d_rad) else 0) := by
    have hSub (a b : ℕ) : a - b = if b < a then a - b else 0 := by
      by_cases h : b < a
      · rw [if_pos h]
      · rw [if_neg h, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)]
    simp only [natTerm, Fin.sum_univ_succ, Fin.sum_univ_zero, weights, lefts, rights,
      Matrix.cons_val_zero, Matrix.cons_val_succ, ← hSub, ite_mul, zero_mul]
    ac_rfl
  -- Combine `hPtDom` + `hIntRowLe`:
  have hMainInt : ∫ x' in ((u : ℝ) / (M : ℝ))..(((u + 1 : ℕ) : ℝ) / (M : ℝ)),
      extendZero (gridDensity M B grid) (x', y + s * (x' - x)) ≤
      ((∑ vv ∈ Finset.range M, natTerm vv : ℕ) : ℝ) / ((M * B * lenY : ℕ) : ℝ) := by
    have hMono : ∫ x' in ((u : ℝ) / (M : ℝ))..(((u + 1 : ℕ) : ℝ) / (M : ℝ)),
        extendZero (gridDensity M B grid) (x', y + s * (x' - x)) ≤
        ∫ x' in ((u : ℝ) / (M : ℝ))..(((u + 1 : ℕ) : ℝ) / (M : ℝ)), ∑ vv ∈ Finset.range M, rowTermFn vv x' := by
      refine intervalIntegral.integral_mono_ae_restrict haLt.le
        (intervalIntegrable_gridDensity_lineH hM B grid x y s _ _)
        (intervalIntegrable_finset_sum (Finset.range M) hIntRow) ?_
      change ∀ᵐ t ∂volume.restrict (Set.Icc a b),
        extendZero (gridDensity M B grid) (t, y + s * (t - x)) ≤ ∑ v ∈ Finset.range M, rowTermFn v t
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_ne_point ((u : ℝ) / (M : ℝ)), ae_ne_point (((u + 1 : ℕ) : ℝ) / (M : ℝ))] with t h1 h2
      intro ht
      exact hPtDom t ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩
    refine le_trans hMono ?_
    rw [intervalIntegral_finset_sum (Finset.range M) hIntRow, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum hIntRowLe
  simpa only [colRawSum, hNatTerm, lo, hi] using hMainInt

/-- **EXACT REAL-ANALYTIC COLUMN INTEGRAL BOUND FOR `colDilatedVal` (`col_integral_le_colDilatedVal`)**:
    Corollary of `col_integral_le_colRawSum` via `ceilDiv_sound`! -/
theorem col_integral_le_colDilatedVal
    {M B Bsub q_idx r u B_off : ℕ} (hM : 0 < M) (hM400 : M ≤ 400) (hB : 0 < B)
    (hBsub4 : 4 ≤ Bsub) (hqIdx : q_idx < Bsub) (hr : r < 511) (hu : u < M)
    (hBoffSafe : 5110 * B_off + 14540 ≤ 100000000)
    (grid : Array ℕ) (rowVal : ℕ → ℕ) (hRow : ∀ v < M, grid[u * M + v]! = rowVal v)
    {x y s : ℝ} {j₀ : ℤ}
    (hsL : ((q_idx * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) ≤ s)
    (hsR : s ≤ ((q_idx * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ))
    (hjLo : (j₀ : ℝ) ≤ (y - s * x) * ((M * Bsub : ℕ) : ℝ))
    (hjHi : (y - s * x) * ((M * Bsub : ℕ) : ℝ) < (j₀ : ℝ) + 1)
    {j : ℕ} (hjEq : (j : ℤ) = j₀ + (q_idx * u : ℕ) + (bradyOff 9 r u : ℕ) + (B_off : ℤ)) :
    ∫ x' in ((u : ℝ) / (M : ℝ))..(((u + 1 : ℕ) : ℝ) / (M : ℝ)),
      extendZero (gridDensity M B grid) (x', y + s * (x' - x)) ≤
      (colDilatedVal rowVal M Bsub q_idx B_off j : ℝ) / ((M * B : ℕ) : ℝ) := by
  have hMainInt := col_integral_le_colRawSum hM hM400 hB hBsub4 hqIdx hr hu hBoffSafe grid rowVal hRow
    hsL hsR hjLo hjHi hjEq
  let D_y : ℕ := 5110 * Bsub
  let shift : ℕ := 100000000
  let y_base_sh : ℕ := shift + 5110 * j - 5110 * B_off
  let Y0 : ℕ := y_base_sh + 4599
  let lenY : ℕ := 2555 * (2 * q_idx + 1)
  let Y1 : ℕ := Y0 + lenY
  let d_rad : ℕ := 14540
  have hDyPos : 0 < D_y := by dsimp only [D_y]; omega
  have hLenPos : 0 < lenY := by dsimp only [lenY]; positivity
  let natTerm : ℕ → ℕ := fun vv =>
    let g := rowVal vv
    let gm1 := if vv > 0 then rowVal (vv - 1) else 0
    let gp1 := if vv + 1 < M then rowVal (vv + 1) else 0
    let e1m := if gm1 > g then gm1 - g else 0
    let e1p := if gp1 > g then gp1 - g else 0
    let pLo := shift + vv * D_y
    let pHi := pLo + D_y
    g * natInterLen Y0 Y1 pLo pHi + e1m * natInterLen Y0 Y1 pLo (pLo + d_rad) +
      e1p * natInterLen Y0 Y1 (pHi - d_rad) pHi +
      (if vv = 0 then g * natInterLen Y0 Y1 (pLo - d_rad) pLo else 0) +
      (if vv + 1 = M then g * natInterLen Y0 Y1 pHi (pHi + d_rad) else 0)
  -- Show `∑ vv ∈ Finset.range M, natTerm vv ≤ rawSum` in `colDilatedVal`, and apply `ceilDiv_sound`!
  have hSumLeCol : ∑ vv ∈ Finset.range M, natTerm vv ≤ colDilatedVal rowVal M Bsub q_idx B_off j * lenY := by
    unfold colDilatedVal
    dsimp only
    change ∑ vv ∈ Finset.range M, natTerm vv ≤
      (if Y1 ≤ shift - d_rad ∨ Y0 ≥ shift + M * D_y + d_rad then 0
       else
         let lo_v := if Y0 ≤ shift + d_rad then 0 else (Y0 - shift - d_rad) / D_y
         let hi_v_raw := (Y1 + d_rad - shift) / D_y
         let hi_v := if hi_v_raw < M then hi_v_raw else M - 1
         let rawSum := if lo_v ≤ hi_v then
           colDilatedVal.loop rowVal M D_y shift Y0 Y1 d_rad lo_v (hi_v - lo_v + 1) 0 else 0
         (rawSum + lenY - 1) / lenY) * lenY
    clear hMainInt
    clear_value Y1 Y0 lenY D_y shift d_rad
    have hNatZeroOut : ∀ vv < M,
        (Y1 ≤ shift + vv * D_y - d_rad ∨ shift + vv * D_y + D_y + d_rad ≤ Y0) → natTerm vv = 0 := by
      intro vv _ hOut
      dsimp only [natTerm]
      have hIL0 : ∀ a b c d, b ≤ c ∨ d ≤ a → natInterLen a b c d = 0 := fun a b c d h => by
        unfold natInterLen; dsimp only; split_ifs <;> omega
      have h1 : natInterLen Y0 Y1 (shift + vv * D_y) (shift + vv * D_y + D_y) = 0 := hIL0 _ _ _ _ (by omega)
      have h2 : natInterLen Y0 Y1 (shift + vv * D_y) (shift + vv * D_y + d_rad) = 0 := hIL0 _ _ _ _ (by omega)
      have h3 : natInterLen Y0 Y1 (shift + vv * D_y + D_y - d_rad) (shift + vv * D_y + D_y) = 0 := hIL0 _ _ _ _ (by omega)
      have h4 : natInterLen Y0 Y1 (shift + vv * D_y - d_rad) (shift + vv * D_y) = 0 := hIL0 _ _ _ _ (by omega)
      have h5 : natInterLen Y0 Y1 (shift + vv * D_y + D_y) (shift + vv * D_y + D_y + d_rad) = 0 := hIL0 _ _ _ _ (by omega)
      rw [h1, h2, h3, h4, h5]; simp
    by_cases hOutAll : Y1 ≤ shift - d_rad ∨ shift + M * D_y + d_rad ≤ Y0
    · rw [if_pos hOutAll, zero_mul]
      have hAll0 : ∀ vv ∈ Finset.range M, natTerm vv = 0 := fun vv hvv =>
        hNatZeroOut vv (Finset.mem_range.mp hvv) (by
          rcases hOutAll with h1 | h2
          · exact Or.inl (by omega)
          · have : vv * D_y + D_y ≤ M * D_y := by
              have : vv + 1 ≤ M := Finset.mem_range.mp hvv
              calc vv * D_y + D_y = (vv + 1) * D_y := by ring
                _ ≤ M * D_y := Nat.mul_le_mul_right D_y this
            exact Or.inr (by omega))
      rw [Finset.sum_eq_zero hAll0]
    · rw [if_neg hOutAll]
      push Not at hOutAll
      set lo_v := if Y0 ≤ shift + d_rad then 0 else (Y0 - shift - d_rad) / D_y
      set hi_v_raw := (Y1 + d_rad - shift) / D_y
      set hi_v := if hi_v_raw < M then hi_v_raw else M - 1
      have hZeroOutside : ∀ vv < M, (vv < lo_v ∨ hi_v < vv) → natTerm vv = 0 := by
        intro vv hvv hOut
        refine hNatZeroOut vv hvv ?_
        rcases hOut with hLo | hHi
        · right
          have hY0Gt : shift + d_rad < Y0 := by
            by_contra hLe; dsimp only [lo_v] at hLo; rw [if_pos (by omega)] at hLo; omega
          have hLoEq : lo_v = (Y0 - shift - d_rad) / D_y := by
            dsimp only [lo_v]; rw [if_neg (by omega)]
          have hMul : (vv + 1) * D_y ≤ Y0 - shift - d_rad := by
            have h1 : vv + 1 ≤ (Y0 - shift - d_rad) / D_y := by omega
            exact le_trans (Nat.mul_le_mul_right D_y h1) (Nat.div_mul_le_self _ _)
          have hExp : (vv + 1) * D_y = vv * D_y + D_y := by ring
          omega
        · left
          have hHiLt : hi_v_raw < M := by
            by_contra hGe; dsimp only [hi_v] at hHi; rw [if_neg hGe] at hHi; omega
          have hHiEq : hi_v = hi_v_raw := by dsimp only [hi_v]; rw [if_pos hHiLt]
          have hMul : Y1 + d_rad - shift < vv * D_y := by
            apply (Nat.div_lt_iff_lt_mul hDyPos).mp
            change hi_v_raw < vv
            rwa [← hHiEq]
          omega
      have hRawEq : ∑ vv ∈ Finset.range M, natTerm vv ≤
          if lo_v ≤ hi_v then colDilatedVal.loop rowVal M D_y shift Y0 Y1 d_rad lo_v (hi_v - lo_v + 1) 0 else 0 := by
        split_ifs with hLH
        · rw [colDilatedVal_loop_eq, Nat.zero_add]
          have hSub : (Finset.range M).filter (fun vv => lo_v ≤ vv ∧ vv ≤ hi_v) =
              (Finset.range (hi_v - lo_v + 1)).image (fun k => lo_v + k) := by
            ext vv; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
            constructor
            · rintro ⟨_, h1, h2⟩; exact ⟨vv - lo_v, by omega, by omega⟩
            · rintro ⟨k, hk, rfl⟩
              have hHiLeM : hi_v < M := by dsimp only [hi_v]; split_ifs <;> omega
              exact ⟨by omega, by omega, by omega⟩
          have hSumEq : ∑ vv ∈ Finset.range M, natTerm vv =
              ∑ vv ∈ (Finset.range M).filter (fun vv => lo_v ≤ vv ∧ vv ≤ hi_v), natTerm vv := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun vv hvv hNot => ?_
            simp only [Finset.mem_filter, hvv, true_and, not_and_or, not_le] at hNot
            exact hZeroOutside vv (Finset.mem_range.mp hvv) hNot
          rw [hSumEq, hSub, Finset.sum_image (fun a _ b _ h => by omega)]
        · have hAll0 : ∀ vv ∈ Finset.range M, natTerm vv = 0 := fun vv hvv =>
            hZeroOutside vv (Finset.mem_range.mp hvv) (by omega)
          rw [Finset.sum_eq_zero hAll0]
      exact hRawEq.trans (ceilDiv_sound _ lenY hLenPos)
  refine le_trans hMainInt ?_
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < ((M * B * lenY : ℕ) : ℝ)) (by positivity : (0 : ℝ) < ((M * B : ℕ) : ℝ))]
  have hR : ((∑ vv ∈ Finset.range M, natTerm vv : ℕ) : ℝ) ≤
      (colDilatedVal rowVal M Bsub q_idx B_off j : ℝ) * (lenY : ℝ) := by exact_mod_cast hSumLeCol
  change ((∑ vv ∈ Finset.range M, natTerm vv : ℕ) : ℝ) * _ ≤ _
  push_cast
  have hProd : 0 ≤ (M : ℝ) * (B : ℝ) := by positivity
  simpa only [Nat.cast_sum, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_right hR hProd


/-- Reflect an `M × M` flat row-major grid across `y ↦ 1 - y` (`v ↦ M - 1 - v`). -/
def mirrorYGrid (M : ℕ) (grid : Array ℕ) : Array ℕ :=
  Array.ofFn fun idx : Fin (M * M) =>
    let u := idx.1 / M
    let v := idx.1 % M
    grid[u * M + (M - 1 - v)]!

lemma mirrorYGrid_get {M : ℕ} (hM : 0 < M) (grid : Array ℕ) {u v : ℕ} (hu : u < M) (hv : v < M) :
    (mirrorYGrid M grid)[u * M + v]! = grid[u * M + (M - 1 - v)]! := by
  have hIdx : u * M + v < M * M := by
    calc u * M + v < u * M + M := Nat.add_lt_add_left hv _
      _ = (u + 1) * M := by ring
      _ ≤ M * M := Nat.mul_le_mul_right M hu
  unfold mirrorYGrid
  rw [getElem!_pos _ _ (by simp [hIdx]), Array.getElem_ofFn]
  have hDiv : (u * M + v) / M = u := by
    rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hv, add_zero]
  have hMod : (u * M + v) % M = v := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  rw [hDiv, hMod]

/-- Exact `y ↦ 1 - y` reflection identity for `pH (gridDensity M B grid)` on any nonzero negative slope `-s`:
    `pH (gridDensity M B grid) x y (-s) = pH (gridDensity M B (mirrorYGrid M grid)) x (1 - y) s`! -/
theorem pH_gridDensity_neg_slope_eq_mirrorY {M B : ℕ} (hM : 0 < M) (grid : Array ℕ)
    (x y : ℝ) {s : ℝ} (hsNe : s ≠ 0) :
    pH (gridDensity M B grid) x y (-s) = pH (gridDensity M B (mirrorYGrid M grid)) x (1 - y) s := by
  unfold pH
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  -- Avoid the finitely many `t` where `y - s * (t - x) = k / M` (`k ∈ Fin (M + 1)`) plus `t = 0, 1`:
  have hAeNotGrid : ∀ᵐ t ∂(volume : Measure ℝ), ∀ k : Fin (M + 1),
      y + (-s) * (t - x) ≠ (k.1 : ℝ) / (M : ℝ) := by
    rw [ae_all_iff]
    intro k
    have hAe := ae_ne_point (x + (y - (k.1 : ℝ) / (M : ℝ)) / s)
    filter_upwards [hAe] with t ht hEq
    apply ht
    have h1 : s * (t - x) = y - (k.1 : ℝ) / (M : ℝ) := by linarith
    have h2 : t - x = (y - (k.1 : ℝ) / (M : ℝ)) / s := (eq_div_iff hsNe).mpr (by linarith)
    linarith
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne_point (0 : ℝ), ae_ne_point (1 : ℝ), hAeNotGrid] with t ht0 ht1 htG htMem
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at htMem
  have ht0' : 0 < t := lt_of_le_of_ne htMem.1.le (Ne.symm ht0)
  have ht1' : t < 1 := lt_of_le_of_ne htMem.2 ht1
  set y' := y + (-s) * (t - x)
  have hReflEq : (1 - y) + s * (t - x) = 1 - y' := by dsimp only [y']; ring
  rw [hReflEq]
  have hyNe0 : y' ≠ 0 := by simpa using htG ⟨0, by omega⟩
  have hyNe1 : y' ≠ 1 := by
    have h := htG ⟨M, Nat.lt_succ_self M⟩
    rwa [div_self hMpos.ne'] at h
  unfold extendZero gridDensity
  by_cases hyIn : 0 < y' ∧ y' < 1
  · have h1 : 0 ≤ t ∧ t < 1 ∧ 0 ≤ y' ∧ y' < 1 := ⟨ht0'.le, ht1', hyIn.1.le, hyIn.2⟩
    have h2 : 0 ≤ t ∧ t < 1 ∧ 0 ≤ 1 - y' ∧ 1 - y' < 1 := ⟨ht0'.le, ht1', by linarith, by linarith⟩
    rw [if_pos ⟨h1.1, h1.2.1.le, h1.2.2.1, h1.2.2.2.le⟩, if_pos h1,
        if_pos ⟨h2.1, h2.2.1.le, h2.2.2.1, h2.2.2.2.le⟩, if_pos h2]
    set u := Nat.floor (t * (M : ℝ))
    set v := Nat.floor (y' * (M : ℝ))
    have hu : u < M := (Nat.floor_lt (mul_nonneg h1.1 hMpos.le)).mpr (by nlinarith [h1.2.1])
    have hv : v < M := (Nat.floor_lt (mul_nonneg h1.2.2.1 hMpos.le)).mpr (by nlinarith [h1.2.2.2])
    have hvStrict : (v : ℝ) < y' * (M : ℝ) := by
      refine lt_of_le_of_ne (Nat.floor_le (mul_nonneg h1.2.2.1 hMpos.le)) ?_
      intro hEq
      have hG := htG ⟨v, by omega⟩
      exact hG ((eq_div_iff hMpos.ne').mpr hEq.symm)
    have hvRefl : Nat.floor ((1 - y') * (M : ℝ)) = M - 1 - v := by
      rw [Nat.floor_eq_iff (mul_nonneg h2.2.2.1 hMpos.le)]
      have hSub : ((M - 1 - v : ℕ) : ℝ) = (M : ℝ) - 1 - (v : ℝ) := by
        have : v ≤ M - 1 := by omega
        rw [Nat.cast_sub this, Nat.cast_sub hM, Nat.cast_one]
      have hLt := Nat.lt_floor_add_one (y' * (M : ℝ))
      rw [hSub]; constructor <;> nlinarith
    rw [hvRefl, mirrorYGrid_get hM grid hu (by omega : M - 1 - v < M), show M - 1 - (M - 1 - v) = v by omega]
  · have hOut : y' < 0 ∨ 1 < y' := by
      rcases lt_or_gt_of_ne hyNe0 with h | h
      · exact Or.inl h
      · rcases lt_or_gt_of_ne hyNe1 with h' | h'
        · exact absurd ⟨h, h'⟩ hyIn
        · exact Or.inr h'
    rcases hOut with hNeg | hGt1
    · have hA : ¬ (0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ y' ∧ y' ≤ 1) := fun h => not_lt_of_ge h.2.2.1 hNeg
      have hB : ¬ (0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ 1 - y' ∧ 1 - y' ≤ 1) := fun h => by linarith [h.2.2.2]
      rw [if_neg hA, if_neg hB]
    · have hA : ¬ (0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ y' ∧ y' ≤ 1) := fun h => by linarith [h.2.2.2]
      have hB : ¬ (0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ 1 - y' ∧ 1 - y' ≤ 1) := fun h => by linarith [h.2.2.1]
      rw [if_neg hA, if_neg hB]

/-- **EXACT STAGE MONOTONICITY (`alphaRho_stageGrid_mono`)**:
    For every `s₁ ≤ s₂`, `stageGrid s₁ ≤ stageGrid s₂` pointwise, and therefore
    `alphaRho (gridDensity 400 10000 (gridTreeToArray 400 (stageGrid s₁))) x y ≤
     alphaRho (gridDensity 400 10000 (gridTreeToArray 400 (stageGrid s₂))) x y`! -/
theorem alphaRho_stageGrid_mono {s₁ s₂ : ℕ} (hLe : s₁ ≤ s₂) (x y : ℝ) :
    alphaRho (gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s₁))) x y ≤
    alphaRho (gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s₂))) x y := by
  have h400 : 0 < (400 : ℕ) := by decide
  refine alphaRho_mono
    (fun p _ => gridDensity_nonneg 400 10000 _ p)
    (fun p _ => ?_)
    (fun s _ => intervalIntegrable_gridDensity_lineH h400 10000 _ x y s 0 1)
    (fun s _ => intervalIntegrable_gridDensity_lineH h400 10000 _ x y s 0 1)
    (fun s _ => intervalIntegrable_gridDensity_lineV h400 10000 _ x y s 0 1)
    (fun s _ => intervalIntegrable_gridDensity_lineV h400 10000 _ x y s 0 1)
    (intervalIntegrable_alphaIntegrand_gridDensity h400 10000 _ x y (-1) 1)
    (intervalIntegrable_alphaIntegrand_gridDensity h400 10000 _ x y (-1) 1)
  unfold gridDensity
  split_ifs with h
  · have hu : Nat.floor (p.1 * ((400 : ℕ) : ℝ)) < 400 :=
      (Nat.floor_lt (mul_nonneg h.1 (Nat.cast_nonneg 400))).mpr (by push_cast; linarith [h.2.1])
    have hv : Nat.floor (p.2 * ((400 : ℕ) : ℝ)) < 400 :=
      (Nat.floor_lt (mul_nonneg h.2.2.1 (Nat.cast_nonneg 400))).mpr (by push_cast; linarith [h.2.2.2])
    rw [gridTreeToArray_get _ hu hv, gridTreeToArray_get _ hu hv,
        CanonicalPhase2Grid.stageGrid_get s₁ _ _ (by omega) (by omega),
        CanonicalPhase2Grid.stageGrid_get s₂ _ _ (by omega) (by omega)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show CanonicalPhase2Grid.stageCell s₁ _ _ ≤ CanonicalPhase2Grid.stageCell s₂ _ _ by
      let u := Nat.floor (p.1 * (400 : ℝ))
      let v := Nat.floor (p.2 * (400 : ℝ))
      change CanonicalPhase2Grid.stageCell s₁ u v ≤ CanonicalPhase2Grid.stageCell s₂ u v
      have hUV : u < 400 ∧ v < 400 := ⟨hu, hv⟩
      unfold CanonicalPhase2Grid.stageCell
      simp only [hUV, ↓reduceIte]
      by_cases h150 : u < 150
      · simp only [h150, ↓reduceIte, le_refl]
      · simp only [h150, ↓reduceIte]
        by_cases hA : 0 < gridTreeGet certStageGrid u v ∧ gridTreeGet certStageGrid u v ≤ s₁ + 1
        · have hB : 0 < gridTreeGet certStageGrid u v ∧ gridTreeGet certStageGrid u v ≤ s₂ + 1 :=
            ⟨hA.1, hA.2.trans (Nat.add_le_add_right hLe 1)⟩
          simp only [hA, hB, ↓reduceIte, le_refl]
        · rw [if_neg hA]
          exact Nat.zero_le _)
  · exact le_rfl

/-! ### 8. Master Pure-Kernel 4-Orientation Brady Quadrature Soundness Theorem -/

/-- Split `∫_{-1}^1 (pH² + pV²)` into the exact 4 positive-slope quadrants `(H+, H-, V+, V-)`! -/
theorem alphaRho_eq_four_pos_quadrants {M B : ℕ} (hM : 0 < M) (grid gridT : Array ℕ)
    (hT : IsTranspose M grid gridT) (x y : ℝ) :
    alphaRho (gridDensity M B grid) x y =
      (3 / Real.pi ^ 2) * ∫ s in (0 : ℝ)..1,
        (pH (gridDensity M B grid) x y s ^ 2 +
         pH (gridDensity M B (mirrorYGrid M grid)) x (1 - y) s ^ 2 +
         pH (gridDensity M B gridT) y x s ^ 2 +
         pH (gridDensity M B (mirrorYGrid M gridT)) y (1 - x) s ^ 2) := by
  unfold alphaRho
  congr 1
  have hInt1 := intervalIntegrable_alphaIntegrand_gridDensity hM B grid x y (-1) 0
  have hInt2 := intervalIntegrable_alphaIntegrand_gridDensity hM B grid x y 0 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
  have hNeg : ∫ s in (-1 : ℝ)..0, (pH (gridDensity M B grid) x y s ^ 2 + pV (gridDensity M B grid) x y s ^ 2) =
      ∫ s in (0 : ℝ)..1, (pH (gridDensity M B grid) x y (-s) ^ 2 + pV (gridDensity M B grid) x y (-s) ^ 2) := by
    have hComp := intervalIntegral.integral_comp_neg
      (f := fun s => pH (gridDensity M B grid) x y s ^ 2 + pV (gridDensity M B grid) x y s ^ 2) (a := (0 : ℝ)) (b := 1)
    simpa using hComp.symm
  rw [hNeg]
  have hIntNeg : IntervalIntegrable
      (fun s => pH (gridDensity M B grid) x y (-s) ^ 2 + pV (gridDensity M B grid) x y (-s) ^ 2) volume 0 1 := by
    simpa using (IntervalIntegrable.iff_comp_neg (by simp)).mp hInt1.symm
  rw [← intervalIntegral.integral_add hIntNeg hInt2]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne_point (0 : ℝ)] with s hs0 _
  rw [pV_gridDensity_eq_pH_transpose hM B grid gridT hT x y s,
      pV_gridDensity_eq_pH_transpose hM B grid gridT hT x y (-s),
      pH_gridDensity_neg_slope_eq_mirrorY hM grid x y hs0,
      pH_gridDensity_neg_slope_eq_mirrorY hM gridT y x hs0]
  ring

/-- **4-ORIENTATION BRADY QUADRATURE SOUNDNESS THEOREM (`alphaRho_gridDensity_lt_one_of_bradyQuad`)**:
    Given ANY `Bsub ≥ 4`, integer scale `scale > 0`, and per-`(q_idx, r)` upper bounds
    `wHP, wHM, wVP, wVM : ℕ → ℕ → ℕ` valid across all `s ∈ [(q_idx*511 + r)/(511*Bsub), (q_idx*511 + r + 1)/(511*Bsub)]`:
    if the total integer squared sum satisfies the exact `π²` bound
    ```
      3 * 1000000000 * (totSq * scale ^ 2) < 9869604401 * (511 * Bsub) * (M * B) ^ 2,
    ```
    then `alphaRho (gridDensity M B grid) x y < 1`! -/
theorem alphaRho_gridDensity_lt_one_of_bradyQuad
    {M B Bsub scale : ℕ} (hM : 0 < M) (hB : 0 < B) (hBsub : 0 < Bsub) (hScale : 0 < scale)
    (grid gridT : Array ℕ) (hT : IsTranspose M grid gridT)
    (wHP wHM wVP wVM : ℕ → ℕ → ℕ)
    {x y : ℝ}
    (hHP : ∀ q_idx < Bsub, ∀ r < 511, ∀ s : ℝ,
      ((q_idx * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) ≤ s →
      s ≤ ((q_idx * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) →
      pH (gridDensity M B grid) x y s ≤ ((wHP q_idx r * scale : ℕ) : ℝ) / ((M * B : ℕ) : ℝ))
    (hHM : ∀ q_idx < Bsub, ∀ r < 511, ∀ s : ℝ,
      ((q_idx * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) ≤ s →
      s ≤ ((q_idx * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) →
      pH (gridDensity M B (mirrorYGrid M grid)) x (1 - y) s ≤ ((wHM q_idx r * scale : ℕ) : ℝ) / ((M * B : ℕ) : ℝ))
    (hVP : ∀ q_idx < Bsub, ∀ r < 511, ∀ s : ℝ,
      ((q_idx * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) ≤ s →
      s ≤ ((q_idx * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) →
      pH (gridDensity M B gridT) y x s ≤ ((wVP q_idx r * scale : ℕ) : ℝ) / ((M * B : ℕ) : ℝ))
    (hVM : ∀ q_idx < Bsub, ∀ r < 511, ∀ s : ℝ,
      ((q_idx * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) ≤ s →
      s ≤ ((q_idx * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) →
      pH (gridDensity M B (mirrorYGrid M gridT)) y (1 - x) s ≤ ((wVM q_idx r * scale : ℕ) : ℝ) / ((M * B : ℕ) : ℝ))
    (hStrict :
      let totSq : ℕ := ∑ q_idx ∈ Finset.range Bsub, ∑ r ∈ Finset.range 511,
        (wHP q_idx r ^ 2 + wHM q_idx r ^ 2 + wVP q_idx r ^ 2 + wVM q_idx r ^ 2)
      3 * 1000000000 * (totSq * scale ^ 2) < 9869604401 * (511 * Bsub) * (M * B) ^ 2) :
    alphaRho (gridDensity M B grid) x y < 1 := by
  rw [alphaRho_eq_four_pos_quadrants hM grid gridT hT x y]
  set Ntot : ℕ := 511 * Bsub
  have hNtotPos : 0 < Ntot := by dsimp only [Ntot]; positivity
  have hNtotPosR : (0 : ℝ) < (Ntot : ℝ) := Nat.cast_pos.mpr hNtotPos
  have hMBPosR : (0 : ℝ) < ((M * B : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hM hB)
  set F : ℝ → ℝ := fun s =>
    pH (gridDensity M B grid) x y s ^ 2 +
    pH (gridDensity M B (mirrorYGrid M grid)) x (1 - y) s ^ 2 +
    pH (gridDensity M B gridT) y x s ^ 2 +
    pH (gridDensity M B (mirrorYGrid M gridT)) y (1 - x) s ^ 2
  have hIntF : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b =>
    ((((pH_gridDensity_piecewiseContZero hM B grid x y).sq.add
       (pH_gridDensity_piecewiseContZero hM B (mirrorYGrid M grid) x (1 - y)).sq).add
       (pH_gridDensity_piecewiseContZero hM B gridT y x).sq).add
       (pH_gridDensity_piecewiseContZero hM B (mirrorYGrid M gridT) y (1 - x)).sq).intervalIntegrable a b
  have hSplit : ∫ s in (0 : ℝ)..1, F s =
      ∑ k ∈ Finset.range Ntot, ∫ s in ((k : ℝ) / (Ntot : ℝ))..(((k + 1 : ℕ) : ℝ) / (Ntot : ℝ)), F s := by
    have hAdj := intervalIntegral.sum_integral_adjacent_intervals (f := F)
      (a := fun k : ℕ => (k : ℝ) / (Ntot : ℝ)) (n := Ntot) (fun k _ => hIntF _ _)
    have h0 : ((0 : ℕ) : ℝ) / (Ntot : ℝ) = 0 := by simp
    have h1 : (Ntot : ℝ) / (Ntot : ℝ) = 1 := div_self hNtotPosR.ne'
    rw [h0, h1] at hAdj; exact hAdj.symm
  have hBinLe : ∀ k ∈ Finset.range Ntot,
      let q_idx := k / 511
      let r := k % 511
      ∫ s in ((k : ℝ) / (Ntot : ℝ))..(((k + 1 : ℕ) : ℝ) / (Ntot : ℝ)), F s ≤
        (1 / (Ntot : ℝ)) *
          ((((wHP q_idx r ^ 2 + wHM q_idx r ^ 2 + wVP q_idx r ^ 2 + wVM q_idx r ^ 2) * scale ^ 2 : ℕ) : ℝ) /
            ((M * B : ℕ) : ℝ) ^ 2) := by
    intro k hk q_idx r
    have hkLt : k < 511 * Bsub := Finset.mem_range.mp hk
    have hqLt : q_idx < Bsub := by dsimp only [q_idx]; omega
    have hrLt : r < 511 := Nat.mod_lt k (by decide)
    have hkEq : q_idx * 511 + r = k := by dsimp only [q_idx, r]; omega
    have hLe : (k : ℝ) / (Ntot : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (Ntot : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hNtotPosR.le
    have hLen : ((k + 1 : ℕ) : ℝ) / (Ntot : ℝ) - (k : ℝ) / (Ntot : ℝ) = 1 / (Ntot : ℝ) := by
      push_cast; field_simp [hNtotPosR.ne'] <;> ring
    have hInt := integral_le_const_of_Ioo hLe (hIntF _ _)
      (C := (((wHP q_idx r ^ 2 + wHM q_idx r ^ 2 + wVP q_idx r ^ 2 + wVM q_idx r ^ 2) * scale ^ 2 : ℕ) : ℝ) /
            ((M * B : ℕ) : ℝ) ^ 2)
      (fun s hs => by
        have hsL : ((q_idx * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) ≤ s := by rw [hkEq]; exact hs.1.le
        have hsR : s ≤ ((q_idx * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) := by rw [hkEq]; exact hs.2.le
        have h1 := hHP q_idx hqLt r hrLt s hsL hsR
        have h2 := hHM q_idx hqLt r hrLt s hsL hsR
        have h3 := hVP q_idx hqLt r hrLt s hsL hsR
        have h4 := hVM q_idx hqLt r hrLt s hsL hsR
        have h10 := pH_nonneg (fun p _ => gridDensity_nonneg M B grid p) x y s
        have h20 := pH_nonneg (fun p _ => gridDensity_nonneg M B (mirrorYGrid M grid) p) x (1 - y) s
        have h30 := pH_nonneg (fun p _ => gridDensity_nonneg M B gridT p) y x s
        have h40 := pH_nonneg (fun p _ => gridDensity_nonneg M B (mirrorYGrid M gridT) p) y (1 - x) s
        have hSq : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a ^ 2 ≤ b ^ 2 := fun ha hab => by nlinarith
        dsimp only [F]
        have hs1 := hSq h10 h1; have hs2 := hSq h20 h2; have hs3 := hSq h30 h3; have hs4 := hSq h40 h4
        push_cast at hs1 hs2 hs3 hs4 ⊢
        calc _ ≤ (((wHP q_idx r : ℝ) * (scale : ℝ)) / ((M : ℝ) * (B : ℝ))) ^ 2 +
                  (((wHM q_idx r : ℝ) * (scale : ℝ)) / ((M : ℝ) * (B : ℝ))) ^ 2 +
                  (((wVP q_idx r : ℝ) * (scale : ℝ)) / ((M : ℝ) * (B : ℝ))) ^ 2 +
                  (((wVM q_idx r : ℝ) * (scale : ℝ)) / ((M : ℝ) * (B : ℝ))) ^ 2 := by linarith
          _ = _ := by ring)
    rw [hLen] at hInt; exact hInt.trans_eq (mul_comm _ _)
  have hDoubleSum :
      (∑ k ∈ Finset.range Ntot,
        (wHP (k / 511) (k % 511) ^ 2 + wHM (k / 511) (k % 511) ^ 2 +
         wVP (k / 511) (k % 511) ^ 2 + wVM (k / 511) (k % 511) ^ 2)) =
      ∑ q_idx ∈ Finset.range Bsub, ∑ r ∈ Finset.range 511,
        (wHP q_idx r ^ 2 + wHM q_idx r ^ 2 + wVP q_idx r ^ 2 + wVM q_idx r ^ 2) := by
    let g : ℕ → ℕ → ℕ := fun q_idx r => wHP q_idx r ^ 2 + wHM q_idx r ^ 2 + wVP q_idx r ^ 2 + wVM q_idx r ^ 2
    change ∑ k ∈ Finset.range (511 * Bsub), g (k / 511) (k % 511) = ∑ q_idx ∈ Finset.range Bsub, ∑ r ∈ Finset.range 511, g q_idx r
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun k _ => (k / 511, k % 511)) ?_ ?_ ?_ ?_
    · intro k hk
      have hkLt := Finset.mem_range.mp hk
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (Nat.mod_lt k (by decide))⟩
    · intro k₁ _ k₂ _ hEq
      have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq; dsimp only at h1 h2; omega
    · intro qr hqr
      rcases Finset.mem_product.mp hqr with ⟨hq, hr⟩
      have hqLt := Finset.mem_range.mp hq; have hrLt := Finset.mem_range.mp hr
      refine ⟨qr.1 * 511 + qr.2, Finset.mem_range.mpr (by omega), ?_⟩
      ext <;> dsimp only <;> omega
    · intro k _; rfl
  set totSq : ℕ := ∑ q_idx ∈ Finset.range Bsub, ∑ r ∈ Finset.range 511,
    (wHP q_idx r ^ 2 + wHM q_idx r ^ 2 + wVP q_idx r ^ 2 + wVM q_idx r ^ 2)
  have hIntLe : ∫ s in (0 : ℝ)..1, F s ≤ ((totSq * scale ^ 2 : ℕ) : ℝ) / ((Ntot : ℝ) * ((M * B : ℕ) : ℝ) ^ 2) := by
    rw [hSplit]
    refine le_trans (Finset.sum_le_sum hBinLe) (le_of_eq ?_)
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum, ← Finset.sum_mul, hDoubleSum]
    ring
  have hPiGt : (9869604401 : ℝ) / 1000000000 < Real.pi ^ 2 := by
    have hPi := Real.pi_gt_d20
    nlinarith only [hPi, mul_pos (sub_pos.mpr hPi) (show 0 < Real.pi + 3.14159265358979323846 by positivity)]
  have hPiPos : 0 < Real.pi ^ 2 := by linarith
  have hStrictR : 3 * 1000000000 * ((totSq * scale ^ 2 : ℕ) : ℝ) <
      9869604401 * (Ntot : ℝ) * ((M * B : ℕ) : ℝ) ^ 2 := by
    dsimp only [Ntot, totSq] at hStrict ⊢; exact_mod_cast hStrict
  calc (3 / Real.pi ^ 2) * ∫ s in (0 : ℝ)..1, F s
      ≤ (3 / Real.pi ^ 2) * (((totSq * scale ^ 2 : ℕ) : ℝ) / ((Ntot : ℝ) * ((M * B : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hIntLe (by positivity)
    _ ≤ (3 / ((9869604401 : ℝ) / 1000000000)) * (((totSq * scale ^ 2 : ℕ) : ℝ) / ((Ntot : ℝ) * ((M * B : ℕ) : ℝ) ^ 2)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hPiGt.le
    _ = (3 * 1000000000 * ((totSq * scale ^ 2 : ℕ) : ℝ)) / (9869604401 * (Ntot : ℝ) * ((M * B : ℕ) : ℝ) ^ 2) := by
        field_simp [hNtotPosR.ne', hMBPosR.ne'] <;> ring
    _ < 1 := (div_lt_one (by positivity)).mpr hStrictR

/-- **SCALED MONOTONE STAGE BRIDGE (`alphaRho_scaled_stage_lt_one_sub_certEps0_of_checkpoint`)**:
    Certifying `alphaRho (gridDensity 400 10000 (stageGrid s_hi)) x y < 1` at checkpoint stage `s_hi`
    automatically certifies `alphaRho (rhoTildeStageActual s) x y < 1 - certEps0` for EVERY `s ≤ s_hi`! -/
theorem alphaRho_scaled_stage_lt_one_sub_certEps0_of_checkpoint
    {s s_hi : ℕ} (hLe : s ≤ s_hi) {x y : ℝ}
    (hHi : alphaRho (gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s_hi))) x y < 1) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y < 1 - certEps0 :=
  alphaRho_scaled_lt_one_sub_certEps0 (lt_of_le_of_lt (alphaRho_stageGrid_mono hLe x y) hHi)

/-! ### 9. Exact `O(1)`-Mul Convolution Column Identity & End-to-End Adjoint Brady Soundness -/

lemma natInterLen_shift (a b p q c : ℕ) :
    natInterLen (a + c) (b + c) (p + c) (q + c) = natInterLen a b p q := by
  unfold natInterLen; dsimp only; split_ifs <;> omega

lemma packStride_eq_sum (bW Bsub : ℕ) (f : ℕ → ℕ) :
    ∀ (d base : ℕ),
      packStride (bW ^ Bsub) f d base =
        ∑ v ∈ Finset.range (2 ^ d), f (base + v) * bW ^ (v * Bsub)
  | 0, base => by simp [packStride]
  | d + 1, base => by
    unfold packStride
    rw [packStride_eq_sum bW Bsub f d base, packStride_eq_sum bW Bsub f d (base + 2 ^ d),
        core_powBase2_eq, show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, Finset.sum_range_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← pow_mul, mul_assoc, ← pow_add]
    congr 1
    · rw [Nat.add_assoc]
    · congr 1; ring

private lemma packKernelAux_eq_sum (bW : ℕ) (w : ℕ → ℕ) :
    ∀ (rem d : ℕ),
      packKernelAux bW w rem d (bW ^ d) = ∑ k ∈ Finset.range rem, w (d + k) * bW ^ (d + k)
  | 0, _ => by simp [packKernelAux]
  | rem + 1, d => by
    unfold packKernelAux
    rw [show bW ^ d * bW = bW ^ (d + 1) by rw [pow_succ], packKernelAux_eq_sum bW w rem (d + 1),
        Finset.sum_range_succ', Nat.add_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [show d + 1 + k = d + (k + 1) by omega]

lemma packKernel_eq_sum (bW : ℕ) (w : ℕ → ℕ) (K_len : ℕ) :
    packKernel bW w K_len = ∑ d ∈ Finset.range K_len, w d * bW ^ d := by
  unfold packKernel
  simpa using packKernelAux_eq_sum bW w K_len 0

/-- Exact polynomial convolution identity for `packStride * packKernel`! -/
lemma mul_conv_stride_eq_sum (bW Bsub M K_len : ℕ) (a w : ℕ → ℕ) :
    (∑ v ∈ Finset.range M, a v * bW ^ (v * Bsub)) * (∑ d ∈ Finset.range K_len, w d * bW ^ d) =
      ∑ m ∈ Finset.range (M * Bsub + K_len),
        (∑ v ∈ Finset.range M, if v * Bsub ≤ m ∧ m - v * Bsub < K_len then a v * w (m - v * Bsub) else 0) * bW ^ m := by
  have hRHS :
      (∑ m ∈ Finset.range (M * Bsub + K_len),
        (∑ v ∈ Finset.range M, if v * Bsub ≤ m ∧ m - v * Bsub < K_len then a v * w (m - v * Bsub) else 0) * bW ^ m) =
      ∑ v ∈ Finset.range M,
        ∑ m ∈ Finset.range (M * Bsub + K_len),
          if v * Bsub ≤ m ∧ m - v * Bsub < K_len then (a v * w (m - v * Bsub)) * bW ^ m else 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  rw [hRHS, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvLt : v < M := Finset.mem_range.mp hv
  rw [Finset.mul_sum]
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun m => m - v * Bsub) ?_ ?_ ?_ ?_
  · intro m hm
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2.2
  · intro m₁ hm₁ m₂ hm₂ hEq
    have h1 := (Finset.mem_filter.mp hm₁).2.1
    have h2 := (Finset.mem_filter.mp hm₂).2.1
    change m₁ - v * Bsub = m₂ - v * Bsub at hEq
    exact (Nat.sub_add_cancel h1).symm.trans ((congrArg (· + v * Bsub) hEq).trans (Nat.sub_add_cancel h2))
  · intro d hd
    have hdLt : d < K_len := Finset.mem_range.mp hd
    have hBound : v * Bsub + d < M * Bsub + K_len := by
      have h1 : v * Bsub ≤ M * Bsub := Nat.mul_le_mul_right Bsub hvLt.le
      omega
    refine ⟨v * Bsub + d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hBound, ?_⟩, ?_⟩
    · exact ⟨Nat.le_add_right _ _, by simpa only [Nat.add_sub_cancel_left] using hdLt⟩
    · exact Nat.add_sub_cancel_left _ _
  · intro m hm
    have h1 := (Finset.mem_filter.mp hm).2.1
    have hEq : m = v * Bsub + (m - v * Bsub) := by omega
    rw [show bW ^ m = bW ^ (v * Bsub) * bW ^ (m - v * Bsub) by
      rw [← pow_add, ← hEq]]
    ring

lemma packStride_zero_ge (bW Bsub M : ℕ) (hM512 : M ≤ 512) (f : ℕ → ℕ)
    (hZero : ∀ v ≥ M, f v = 0) :
    packStride (bW ^ Bsub) f 9 0 = ∑ v ∈ Finset.range M, f v * bW ^ (v * Bsub) := by
  simp only [packStride_eq_sum, Nat.zero_add]
  symm
  refine Finset.sum_subset (Finset.range_mono (by norm_num; exact hM512)) fun v _ hvNot => ?_
  have hvGe : v ≥ M := by
    by_contra hlt; exact hvNot (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
  rw [hZero v hvGe, zero_mul]

private lemma colRawSum_eq_zero_of_outside (rowVal : ℕ → ℕ) (M Bsub q_idx B_off j : ℕ)
    (hOutside : ∀ v < M,
      let shiftedStart := 100000000 + 5110 * j - 5110 * B_off + 4599
      let shiftedEnd := shiftedStart + 2555 * (2 * q_idx + 1)
      let lo := 100000000 + v * (5110 * Bsub)
      let hi := lo + 5110 * Bsub
      shiftedEnd ≤ lo - 14540 ∨ hi + 14540 ≤ shiftedStart) :
    colRawSum rowVal M Bsub q_idx B_off j = 0 := by
  unfold colRawSum
  refine Finset.sum_eq_zero fun v hv => ?_
  have h := hOutside v (Finset.mem_range.mp hv)
  let a := 100000000 + 5110 * j - 5110 * B_off + 4599
  let b := a + 2555 * (2 * q_idx + 1)
  let lo := 100000000 + v * (5110 * Bsub)
  let hi := lo + 5110 * Bsub
  change b ≤ lo - 14540 ∨ hi + 14540 ≤ a at h
  have hlohi : lo ≤ hi := Nat.le_add_right _ _
  have zeroOn {p q : ℕ} (hp : lo - 14540 ≤ p) (hq : q ≤ hi + 14540) : natInterLen a b p q = 0 := by
    have hDisj : b ≤ p ∨ q ≤ a := h.imp (fun h => h.trans hp) (fun h => hq.trans h)
    clear_value a b
    unfold natInterLen
    dsimp only
    split_ifs <;> omega
  have h1 : natInterLen a b lo hi = 0 := zeroOn (Nat.sub_le ..) (Nat.le_add_right ..)
  have h2 : natInterLen a b lo (lo + 14540) = 0 := zeroOn (Nat.sub_le ..) (Nat.add_le_add_right hlohi _)
  have h3 : natInterLen a b (hi - 14540) hi = 0 := zeroOn (Nat.sub_le_sub_right hlohi _) (Nat.le_add_right ..)
  have h4 : natInterLen a b (lo - 14540) lo = 0 := zeroOn le_rfl (hlohi.trans (Nat.le_add_right ..))
  have h5 : natInterLen a b hi (hi + 14540) = 0 := zeroOn ((Nat.sub_le ..).trans hlohi) le_rfl
  dsimp only [a, b, lo, hi] at h1 h2 h3 h4 h5 ⊢
  rw [h1, h2, h3, h4, h5]
  simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- **EXACT LANE IDENTITY FOR `buildConvCol` (`lane_buildConvCol_eq_colRawSum`)**:
    For ANY `M ≤ 400`, `4 ≤ Bsub`, `q_idx < Bsub`, `u < M`, `B_off = M * Bsub + 520`, and
    lane width `W` large enough that every column raw sum `< 2 ^ W`:
    ```
      lane W (buildConvCol (2^W) ((2^W)^Bsub)^(M-1) M Bsub q_idx B_off u kMain kE1m kE1p kBot kTop col) k
        = colRawSum rowVal M Bsub q_idx B_off (k + q_idx * u)!
    ``` -/
theorem lane_buildConvCol_eq_colRawSum
    {W M Bsub q_idx B_off u : ℕ} (hW : 1 ≤ W) (hM : 0 < M) (hM400 : M ≤ 400)
    (hBsub4 : 4 ≤ Bsub) (hqIdx : q_idx < Bsub) (hu : u < M)
    (hBoffLo : q_idx * u + (q_idx + 4) ≤ B_off)
    (hBoffSafe : 5110 * B_off + 14540 ≤ 100000000)
    (hBoffPow : B_off - (q_idx * u + (q_idx + 4)) < 2 ^ 16)
    (rowVal : ℕ → ℕ)
    (hNoOverflow : ∀ j, colRawSum rowVal M Bsub q_idx B_off j < 2 ^ W) :
    let bW := 2 ^ W
    let bStep := bW ^ Bsub
    let K_len := Bsub + q_idx + 6
    let kMain := packKernel bW (convKernelMain Bsub q_idx) K_len
    let kE1m  := packKernel bW (convKernelE1m Bsub q_idx) K_len
    let kE1p  := packKernel bW (convKernelE1p Bsub q_idx) K_len
    let kBot  := packKernel bW (convKernelBot q_idx) K_len
    let kTop  := packKernel bW (convKernelTop Bsub q_idx) K_len
    let col   := mkPackedColData bStep M rowVal
    ∀ k : ℕ,
      lane W (buildConvCol bW (bStep ^ (M - 1)) M Bsub q_idx B_off u kMain kE1m kE1p kBot kTop col) k =
        colRawSum rowVal M Bsub q_idx B_off (k + q_idx * u) := by
  intro bW bStep K_len kMain kE1m kE1p kBot kTop col k
  set pad := q_idx + 4
  set sh := B_off - (q_idx * u + pad)
  set D_y := 5110 * Bsub
  set lenY := 2555 * (2 * q_idx + 1)
  set d_rad := 14540
  set pad_sh := 5110 * pad + d_rad
  set shift := 100000000
  have hM512 : M ≤ 512 := le_trans hM400 (by norm_num)
  let gFn : ℕ → ℕ := fun v => if v < M then rowVal v else 0
  let e1mFn : ℕ → ℕ := fun v =>
    if v < M then
      let g := rowVal v; let gm1 := if v > 0 then rowVal (v - 1) else 0
      if gm1 > g then gm1 - g else 0
    else 0
  let e1pFn : ℕ → ℕ := fun v =>
    if v < M then
      let g := rowVal v; let gp1 := if v + 1 < M then rowVal (v + 1) else 0
      if gp1 > g then gp1 - g else 0
    else 0
  have hPg : col.pg = ∑ v ∈ Finset.range M, gFn v * bW ^ (v * Bsub) :=
    packStride_zero_ge bW Bsub M hM512 gFn (fun v hv => if_neg (not_lt.mpr hv))
  have hPe1m : col.pe1m = ∑ v ∈ Finset.range M, e1mFn v * bW ^ (v * Bsub) :=
    packStride_zero_ge bW Bsub M hM512 e1mFn (fun v hv => if_neg (not_lt.mpr hv))
  have hPe1p : col.pe1p = ∑ v ∈ Finset.range M, e1pFn v * bW ^ (v * Bsub) :=
    packStride_zero_ge bW Bsub M hM512 e1pFn (fun v hv => if_neg (not_lt.mpr hv))
  -- Define exact coefficient `coeff m` of `raw` at lane `m < M * Bsub + K_len`:
  let coeff : ℕ → ℕ := fun m =>
    (∑ v ∈ Finset.range M, if v * Bsub ≤ m ∧ m - v * Bsub < K_len then gFn v * convKernelMain Bsub q_idx (m - v * Bsub) else 0) +
    (∑ v ∈ Finset.range M, if v * Bsub ≤ m ∧ m - v * Bsub < K_len then e1mFn v * convKernelE1m Bsub q_idx (m - v * Bsub) else 0) +
    (∑ v ∈ Finset.range M, if v * Bsub ≤ m ∧ m - v * Bsub < K_len then e1pFn v * convKernelE1p Bsub q_idx (m - v * Bsub) else 0) +
    (if m < K_len then gFn 0 * convKernelBot q_idx m else 0) +
    (if (M - 1) * Bsub ≤ m ∧ m - (M - 1) * Bsub < K_len then gFn (M - 1) * convKernelTop Bsub q_idx (m - (M - 1) * Bsub) else 0)
  -- Helper: prove `coeff m = colRawSum rowVal M Bsub q_idx B_off (m + sh + q_idx * u)` for ALL `m`!
  have hCoeffEq : ∀ m : ℕ, coeff m = colRawSum rowVal M Bsub q_idx B_off (m + sh + q_idx * u) := by
    intro m
    have hjSh : m + sh + q_idx * u + pad = m + B_off := by omega
    have hY0Rel : shift + 5110 * (m + sh + q_idx * u) - 5110 * B_off + 4599 + 5110 * pad =
        shift + 5110 * m + 4599 := by omega
    unfold colRawSum
    dsimp only [coeff]
    have hBotSum : (if m < K_len then gFn 0 * convKernelBot q_idx m else 0) =
        ∑ v ∈ Finset.range M, if v = 0 then (if m < K_len then gFn 0 * convKernelBot q_idx m else 0) else 0 := by
      rw [Finset.sum_ite_eq' (Finset.range M) 0, if_pos (Finset.mem_range.mpr hM)]
    have hTopSum : (if (M - 1) * Bsub ≤ m ∧ m - (M - 1) * Bsub < K_len then gFn (M - 1) * convKernelTop Bsub q_idx (m - (M - 1) * Bsub) else 0) =
        ∑ v ∈ Finset.range M, if v = M - 1 then
          (if (M - 1) * Bsub ≤ m ∧ m - (M - 1) * Bsub < K_len then gFn (M - 1) * convKernelTop Bsub q_idx (m - (M - 1) * Bsub) else 0) else 0 := by
      rw [Finset.sum_ite_eq' (Finset.range M) (M - 1), if_pos (Finset.mem_range.mpr (by omega))]
    rw [hBotSum, hTopSum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvLt : v < M := Finset.mem_range.mp hv
    have hgEq : gFn v = rowVal v := if_pos hvLt
    have he1mEq : e1mFn v = (let g := rowVal v; let gm1 := if v > 0 then rowVal (v - 1) else 0; if gm1 > g then gm1 - g else 0) := if_pos hvLt
    have he1pEq : e1pFn v = (let g := rowVal v; let gp1 := if v + 1 < M then rowVal (v + 1) else 0; if gp1 > g then gp1 - g else 0) := if_pos hvLt
    set Y0 := shift + 5110 * (m + sh + q_idx * u) - 5110 * B_off + 4599
    set Y1 := Y0 + lenY
    set pLo := shift + v * D_y
    set pHi := pLo + D_y
    have hIL0 : ∀ a b p q, b ≤ p ∨ q ≤ a → natInterLen a b p q = 0 := fun a b p q h => by
      unfold natInterLen; dsimp only; split_ifs <;> omega
    by_cases hIn : v * Bsub ≤ m ∧ m - v * Bsub < K_len
    · set d := m - v * Bsub
      have hmEq : m = v * Bsub + d := by omega
      have hC_ge : pad_sh ≤ pLo := by
        have : pad * 5110 + d_rad ≤ shift := by dsimp only [pad, d_rad, shift]; omega
        dsimp only [pad_sh, pLo]; omega
      set c := pLo - pad_sh
      have hShiftY0 : 19139 + 5110 * d + c = Y0 := by
        have hvD : v * D_y = 5110 * (v * Bsub) := by dsimp only [D_y]; ring
        dsimp only [c, pLo, pad_sh, Y0, d_rad]
        omega
      have hShiftPLo : pad_sh + c = pLo := Nat.add_sub_of_le hC_ge
      have hShiftY1 : 19139 + 5110 * d + lenY + c = Y1 := by
        rw [Nat.add_right_comm, hShiftY0]
      have hShiftPHi : pad_sh + D_y + c = pHi := by
        rw [Nat.add_right_comm, hShiftPLo]
      have hShiftL : pad_sh + 14540 + c = pLo + d_rad := by
        rw [Nat.add_right_comm, hShiftPLo]
      have hShiftR : pad_sh + D_y + 14540 + c = pHi + d_rad := by
        rw [Nat.add_right_comm, hShiftPHi]
      have hMainEq : convKernelMain Bsub q_idx d = natInterLen Y0 Y1 pLo pHi := by
        unfold convKernelMain; dsimp only
        rw [← natInterLen_shift _ _ _ _ c, hShiftY0, hShiftY1, hShiftPLo, hShiftPHi]
      have hE1mEq : convKernelE1m Bsub q_idx d = natInterLen Y0 Y1 pLo (pLo + d_rad) := by
        unfold convKernelE1m; dsimp only
        rw [← natInterLen_shift _ _ _ _ c, hShiftY0, hShiftY1, hShiftPLo, hShiftL]
      have hE1pEq : convKernelE1p Bsub q_idx d = natInterLen Y0 Y1 (pHi - d_rad) pHi := by
        unfold convKernelE1p; dsimp only
        have hdLeDy : d_rad ≤ D_y := by dsimp only [d_rad, D_y]; omega
        have hShift : pad_sh + D_y - 14540 + c = pHi - d_rad := by
          have hLe : d_rad ≤ pad_sh + D_y := hdLeDy.trans (Nat.le_add_left _ _)
          change pad_sh + D_y - d_rad + c = pHi - d_rad
          rw [← Nat.sub_add_comm hLe, hShiftPHi]
        rw [← natInterLen_shift _ _ _ _ c, hShiftY0, hShiftY1, hShift, hShiftPHi]
      have hBotEq : (if v = 0 then (if m < K_len then gFn 0 * convKernelBot q_idx m else 0) else 0) =
          if v = 0 then rowVal v * natInterLen Y0 Y1 (pLo - d_rad) pLo else 0 := by
        by_cases hv0 : v = 0
        · have hdM : d = m := by simp only [d, hv0, zero_mul, Nat.sub_zero]
          have hmK : m < K_len := hdM ▸ hIn.2
          have hg0 : gFn 0 = rowVal v := by rw [hv0]; exact if_pos hM
          simp only [hv0, ↓reduceIte, hmK]
          rw [hg0, hv0, ← hdM]
          apply congrArg (fun n : ℕ => rowVal 0 * n)
          unfold convKernelBot; dsimp only
          have hdLeP : d_rad ≤ pad_sh := by dsimp only [pad_sh, d_rad]; omega
          have hShift : pad_sh - 14540 + c = pLo - d_rad := by
            change pad_sh - d_rad + c = pLo - d_rad
            rw [← Nat.sub_add_comm hdLeP, hShiftPLo]
          rw [← natInterLen_shift _ _ _ _ c, hShiftY0, hShiftY1, hShift, hShiftPLo]
        · rw [if_neg hv0, if_neg hv0]
      have hTopEq : (if v = M - 1 then
            (if (M - 1) * Bsub ≤ m ∧ m - (M - 1) * Bsub < K_len then gFn (M - 1) * convKernelTop Bsub q_idx (m - (M - 1) * Bsub) else 0)
            else 0) =
          if v + 1 = M then rowVal v * natInterLen Y0 Y1 pHi (pHi + d_rad) else 0 := by
        by_cases hvTop : v = M - 1
        · have hvTop' : v + 1 = M := by omega
          have hTopIn : (M - 1) * Bsub ≤ m ∧ m - (M - 1) * Bsub < K_len := by rwa [← hvTop]
          have hgTop : gFn (M - 1) = rowVal v := by rw [← hvTop]; exact hgEq
          rw [if_pos hvTop, if_pos hvTop', if_pos hTopIn, hgTop]
          apply congrArg (fun n : ℕ => rowVal v * n)
          unfold convKernelTop; dsimp only
          have hdEq : m - (M - 1) * Bsub = d := by rw [← hvTop]
          rw [hdEq, ← natInterLen_shift _ _ _ _ c, hShiftY0, hShiftY1, hShiftPHi, hShiftR]
        · have hvTop' : ¬ (v + 1 = M) := by omega
          rw [if_neg hvTop, if_neg hvTop']
      rw [if_pos hIn, if_pos hIn, if_pos hIn, hBotEq, hTopEq, hgEq, he1mEq, he1pEq, hMainEq, hE1mEq, hE1pEq]
    · -- Outside `[v * Bsub, v * Bsub + K_len)`: all 5 overlaps are `0`!
      have hvD : v * D_y = 5110 * (v * Bsub) := by dsimp only [D_y]; ring
      have hOut : Y1 ≤ pLo - d_rad ∨ pHi + d_rad ≤ Y0 := by
        have hY0 : Y0 + 5110 * pad = shift + 5110 * m + 4599 := hY0Rel
        have hY1 : Y1 = Y0 + lenY := rfl
        have hLen : lenY = 5110 * q_idx + 2555 := by
          dsimp only [lenY]
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one]
        have hpLo : pLo = shift + 5110 * (v * Bsub) := congrArg (shift + ·) hvD
        have hpHi : pHi = pLo + 5110 * Bsub := rfl
        have hPad : pad = q_idx + 4 := rfl
        have hK : K_len = Bsub + q_idx + 6 := rfl
        have hRad : d_rad = 14540 := rfl
        clear_value Y1 Y0 lenY pHi pLo D_y pad K_len d_rad shift
        by_cases hLow : m < v * Bsub
        · left; omega
        · right; omega
      have hLoHi : pLo ≤ pHi := Nat.le_add_right ..
      have hZero {p q : ℕ} (hp : pLo - d_rad ≤ p) (hq : q ≤ pHi + d_rad) :
          natInterLen Y0 Y1 p q = 0 :=
        hIL0 _ _ _ _ (hOut.imp (·.trans hp) (hq.trans ·))
      have h1 : natInterLen Y0 Y1 pLo pHi = 0 := hZero (Nat.sub_le ..) (Nat.le_add_right ..)
      have h2 : natInterLen Y0 Y1 pLo (pLo + d_rad) = 0 := hZero (Nat.sub_le ..) (Nat.add_le_add_right hLoHi _)
      have h3 : natInterLen Y0 Y1 (pHi - d_rad) pHi = 0 := hZero (Nat.sub_le_sub_right hLoHi _) (Nat.le_add_right ..)
      have h4 : natInterLen Y0 Y1 (pLo - d_rad) pLo = 0 := hZero le_rfl (hLoHi.trans (Nat.le_add_right ..))
      have h5 : natInterLen Y0 Y1 pHi (pHi + d_rad) = 0 := hZero ((Nat.sub_le ..).trans hLoHi) le_rfl
      have hBot0 : (if v = 0 then (if m < K_len then gFn 0 * convKernelBot q_idx m else 0) else 0) = 0 := by
        split_ifs with hv0 hmK
        · exfalso
          apply hIn
          simpa only [hv0, zero_mul, Nat.sub_zero, Nat.zero_le, true_and] using hmK
        · rfl
        · rfl
      have hTop0 : (if v = M - 1 then
          (if (M - 1) * Bsub ≤ m ∧ m - (M - 1) * Bsub < K_len then gFn (M - 1) * convKernelTop Bsub q_idx (m - (M - 1) * Bsub) else 0)
          else 0) = 0 := by
        split_ifs with hvT hInT
        · exfalso; rw [← hvT] at hInT; exact hIn hInT
        · rfl
        · rfl
      rw [if_neg hIn, if_neg hIn, if_neg hIn, hBot0, hTop0, h1, h2, h3, h4, h5]; simp
  -- Assemble `raw = packLanes W (M * Bsub + K_len) coeff`!
  set raw := col.pg * kMain + col.pe1m * kE1m + col.pe1p * kE1p +
    col.g0 * kBot + col.gLast * kTop * bStep ^ (M - 1)
  have hRawEq : raw = packLanes W (M * Bsub + K_len) coeff := by
    dsimp only [raw, kMain, kE1m, kE1p, kBot, kTop]
    rw [hPg, hPe1m, hPe1p, packKernel_eq_sum, packKernel_eq_sum, packKernel_eq_sum, packKernel_eq_sum, packKernel_eq_sum,
        mul_conv_stride_eq_sum, mul_conv_stride_eq_sum, mul_conv_stride_eq_sum]
    have hBotPoly : col.g0 * ∑ d ∈ Finset.range K_len, convKernelBot q_idx d * bW ^ d =
        ∑ m ∈ Finset.range (M * Bsub + K_len), (if m < K_len then gFn 0 * convKernelBot q_idx m else 0) * bW ^ m := by
      have hg0Eq : col.g0 = gFn 0 := rfl
      rw [hg0Eq, Finset.mul_sum]
      symm
      simp only [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun d _ => by ring)
      ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hTopPoly : col.gLast * (∑ d ∈ Finset.range K_len, convKernelTop Bsub q_idx d * bW ^ d) * bStep ^ (M - 1) =
        ∑ m ∈ Finset.range (M * Bsub + K_len),
          (if (M - 1) * Bsub ≤ m ∧ m - (M - 1) * Bsub < K_len then
            gFn (M - 1) * convKernelTop Bsub q_idx (m - (M - 1) * Bsub) else 0) * bW ^ m := by
      have hgLastEq : col.gLast = gFn (M - 1) := rfl
      have hStepEq : bStep ^ (M - 1) = bW ^ ((M - 1) * Bsub) := by
        dsimp only [bStep]; rw [← pow_mul, mul_comm]
      rw [hgLastEq, hStepEq, Finset.mul_sum, Finset.sum_mul]
      symm
      simp only [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun m => m - (M - 1) * Bsub) ?_ ?_ ?_ ?_
      · intro m hm; exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2.2
      · intro m₁ hm₁ m₂ hm₂ hEq
        have h1 := (Finset.mem_filter.mp hm₁).2.1
        have h2 := (Finset.mem_filter.mp hm₂).2.1
        change m₁ - (M - 1) * Bsub = m₂ - (M - 1) * Bsub at hEq
        exact (Nat.sub_add_cancel h1).symm.trans
          ((congrArg (· + (M - 1) * Bsub) hEq).trans (Nat.sub_add_cancel h2))
      · intro d hd
        have hdLt : d < K_len := Finset.mem_range.mp hd
        have hBd : (M - 1) * Bsub + d < M * Bsub + K_len := by
          have : (M - 1) * Bsub ≤ M * Bsub := Nat.mul_le_mul_right Bsub (by omega); omega
        refine ⟨(M - 1) * Bsub + d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hBd, ?_⟩, ?_⟩
        · exact ⟨Nat.le_add_right _ _, by simpa only [Nat.add_sub_cancel_left] using hdLt⟩
        · exact Nat.add_sub_cancel_left _ _
      · intro m hm
        have h1 := (Finset.mem_filter.mp hm).2.1
        have hEq : m = (M - 1) * Bsub + (m - (M - 1) * Bsub) := by omega
        rw [show bW ^ m = bW ^ ((M - 1) * Bsub) * bW ^ (m - (M - 1) * Bsub) by
          rw [← pow_add, ← hEq]]
        ring
    rw [hBotPoly, hTopPoly, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    unfold packLanes
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [coeff, bW]; rw [← pow_mul]; ring
  have hCoeffLt : ∀ m < M * Bsub + K_len, coeff m < 2 ^ W := fun m _ => by
    rw [hCoeffEq m]; exact hNoOverflow _
  unfold buildConvCol
  rw [if_pos hu]
  change lane W (raw * PureBradyCore.powBin bW 16 sh) k = _
  rw [core_powBin_eq_pow bW 16 sh hBoffPow, show bW ^ sh = (2 ^ W) ^ sh from rfl, lane_mul_pow]
  split_ifs with hsh
  · rw [hRawEq]
    by_cases hInLen : k - sh < M * Bsub + K_len
    · rw [lane_packLanes hCoeffLt hInLen, hCoeffEq (k - sh), show k - sh + sh + q_idx * u = k + q_idx * u by omega]
    · rw [lane_packLanes_ge hCoeffLt (Nat.le_of_not_lt hInLen)]
      symm
      apply colRawSum_eq_zero_of_outside
      intro v hv
      right
      change shift + v * D_y + D_y + d_rad ≤ shift + 5110 * (k + q_idx * u) - 5110 * B_off + 4599
      have hvD : (v + 1) * D_y ≤ M * D_y := Nat.mul_le_mul_right D_y hv
      have hvE : (v + 1) * D_y = v * D_y + D_y := by ring
      have hMD : M * D_y = 5110 * (M * Bsub) := by dsimp only [D_y]; ring
      dsimp only [d_rad, K_len, sh, pad] at *
      omega
  · symm
    apply colRawSum_eq_zero_of_outside
    intro v _
    left
    change shift + 5110 * (k + q_idx * u) - 5110 * B_off + 4599 + lenY ≤ shift + v * D_y - d_rad
    have hLen : lenY = 5110 * q_idx + 2555 := by
      dsimp only [lenY]
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one]
    have hPad : pad = q_idx + 4 := rfl
    have hShift : sh + q_idx * u + pad = B_off := by dsimp only [sh, pad]; omega
    have hRad : d_rad = 14540 := rfl
    have hSafe : 5110 * B_off + d_rad ≤ shift := hBoffSafe
    clear_value lenY d_rad sh pad shift
    omega

/-- Exact upper bound `buildConvCol < (2^W)^NB` whenever `M * Bsub + (Bsub + q_idx + 6) + B_off ≤ NB`! -/
theorem buildConvCol_lt
    {W M Bsub q_idx B_off u NB : ℕ} (hW : 1 ≤ W) (hM : 0 < M) (hM400 : M ≤ 400)
    (hBsub4 : 4 ≤ Bsub) (hqIdx : q_idx < Bsub) (hu : u < M)
    (hBoffLo : q_idx * u + (q_idx + 4) ≤ B_off)
    (hBoffSafe : 5110 * B_off + 14540 ≤ 100000000)
    (hBoffPow : B_off - (q_idx * u + (q_idx + 4)) < 2 ^ 16)
    (hNB : M * Bsub + (Bsub + q_idx + 6) + B_off ≤ NB)
    (rowVal : ℕ → ℕ)
    (hNoOverflow : ∀ j, colRawSum rowVal M Bsub q_idx B_off j < 2 ^ W) :
    let bW := 2 ^ W
    let bStep := bW ^ Bsub
    let K_len := Bsub + q_idx + 6
    let kMain := packKernel bW (convKernelMain Bsub q_idx) K_len
    let kE1m  := packKernel bW (convKernelE1m Bsub q_idx) K_len
    let kE1p  := packKernel bW (convKernelE1p Bsub q_idx) K_len
    let kBot  := packKernel bW (convKernelBot q_idx) K_len
    let kTop  := packKernel bW (convKernelTop Bsub q_idx) K_len
    let col   := mkPackedColData bStep M rowVal
    buildConvCol bW (bStep ^ (M - 1)) M Bsub q_idx B_off u kMain kE1m kE1p kBot kTop col < (2 ^ W) ^ NB := by
  intro bW bStep K_len kMain kE1m kE1p kBot kTop col
  have hLane := lane_buildConvCol_eq_colRawSum hW hM hM400 hBsub4 hqIdx hu hBoffLo hBoffSafe hBoffPow rowVal hNoOverflow
  have hLtOfZero (X : ℕ) (hZ : ∀ k ≥ NB, lane W X k = 0) : X < (2 ^ W) ^ NB := by
    let L := max NB X
    have hExp : X ≤ W * L := (le_max_right NB X).trans (by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right L hW)
    have hXL : X < (2 ^ W) ^ L := by
      rw [← pow_mul]
      exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) hExp)
    calc X = packLanes W L (lane W X) := (packLanes_lane_eq L X hXL).symm
      _ = packLanes W NB (lane W X) := by
        unfold packLanes
        symm
        apply Finset.sum_subset (Finset.range_mono (le_max_left NB X))
        intro k _ hk
        rw [hZ k (Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))), zero_mul]
      _ < (2 ^ W) ^ NB := packLanes_lt _ _ (fun k _ => lane_lt W X k)
  refine hLtOfZero _ fun k hk => ?_
  rw [hLane k]
  apply colRawSum_eq_zero_of_outside
  intro v hv
  right
  let D_y := 5110 * Bsub
  let d_rad := 14540
  let shift := 100000000
  change shift + v * D_y + D_y + d_rad ≤ shift + 5110 * (k + q_idx * u) - 5110 * B_off + 4599
  have hvD : (v + 1) * D_y ≤ M * D_y := Nat.mul_le_mul_right D_y hv
  have hvE : (v + 1) * D_y = v * D_y + D_y := by ring
  have hMD : M * D_y = 5110 * (M * Bsub) := by dsimp only [D_y]; ring
  dsimp only [d_rad]
  omega

/-- Exact upper bound `simdSq W K (simdMaskOne W n) X < (2^W)^n` when `2*K ≤ W` and every lane `< 2^K`! -/
theorem simdSq_lt {W K n X : ℕ} (h2K : 2 * K ≤ W) (hX : X < (2 ^ W) ^ n)
    (hXSmall : ∀ i < n, lane W X i < 2 ^ K) :
    simdSq W K (simdMaskOne W n) X < (2 ^ W) ^ n := by
  have hBound : X ≤ packLanes W n (fun _ => 2 ^ K - 1) := by
    rw [← packLanes_lane_eq n X hX]
    exact Finset.sum_le_sum fun i hi =>
      Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hXSmall i (Finset.mem_range.mp hi)))
  have hGeom : ∑ b ∈ Finset.range K, 2 ^ b = 2 ^ K - 1 := by
    clear h2K hX hXSmall hBound
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hPos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
  have hEach : ∀ b ∈ Finset.range K,
      2 ^ b * Nat.land X ((Nat.land (X / 2 ^ b) (simdMaskOne W n)) * (2 ^ K - 1)) ≤
      2 ^ b * packLanes W n (fun _ => 2 ^ K - 1) := fun b _ =>
    Nat.mul_le_mul_left _ (le_trans Nat.and_le_left hBound)
  have hSqLt : (2 ^ K - 1) * (2 ^ K - 1) < 2 ^ W := by
    have hPos : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    calc (2 ^ K - 1) * (2 ^ K - 1) < 2 ^ K * 2 ^ K := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
      _ = 2 ^ (2 * K) := by rw [← pow_add, show K + K = 2 * K by ring]
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) h2K
  calc simdSq W K (simdMaskOne W n) X
      ≤ ∑ b ∈ Finset.range K, 2 ^ b * packLanes W n (fun _ => 2 ^ K - 1) := Finset.sum_le_sum hEach
    _ = (∑ b ∈ Finset.range K, 2 ^ b) * packLanes W n (fun _ => 2 ^ K - 1) := (Finset.sum_mul _ _ _).symm
    _ = (2 ^ K - 1) * packLanes W n (fun _ => 2 ^ K - 1) := by rw [hGeom]
    _ = packLanes W n (fun _ => (2 ^ K - 1) * (2 ^ K - 1)) := by
          unfold packLanes; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ < (2 ^ W) ^ n := packLanes_lt _ n (fun _ _ => hSqLt)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- **EXACT ADJOINT SUBCELL WINDOW CONTAINMENT (`adjWindow_contains_jsino`)**:
    For any `4 ≤ Bsub ≤ 300`, `0 < qsub`, `qsub ∣ Bsub`, `u_0 < 400`, `v_0 < 400`, `ia < qsub`,
    `ib < qsub`, `q_idx < Bsub`, `r < 511`, `B_off = 400 * Bsub + 520`, point `(x, y)` in subcell
    `((u_0*qsub + ia)/(400*qsub), (v_0*qsub + ib)/(400*qsub))` and slope
    `s ∈ [(q_idx*511 + r)/(511*Bsub), (q_idx*511 + r + 1)/(511*Bsub)]`:
    setting `base := v_0 * Bsub + ib * (Bsub / qsub) + B_off - q_idx * u_0`,
    `y_adj := base - (Bsub + 5)`, and `j_adj := y_adj - bradyOff 9 r u_0`:
    1. `bradyOff 9 r u_0 ≤ y_adj`;
    2. `j_sino := (Int.floor ((y - s * x) * (400 * Bsub)) + B_off).toNat` satisfies
       `j_adj + adjLo Bsub qsub ia q_idx r ≤ j_sino < j_adj + adjLo Bsub qsub ia q_idx r + adjSpan Bsub qsub ia q_idx r`! -/
theorem adjWindow_contains_jsino_gen
    {Bsub qsub B_off u_0 v_0 ia ib q_idx r : ℕ}
    (hBsub4 : 4 ≤ Bsub) (hBsub300 : Bsub ≤ 300) (hqsub : 0 < qsub) (hqDiv : qsub ∣ Bsub)
    (hBoffLo : 400 * q_idx + Bsub + 420 ≤ B_off)
    (hu0 : u_0 < 400) (hv0 : v_0 < 400) (hia : ia < qsub) (hib : ib < qsub)
    (hqIdx : q_idx < Bsub) (hr : r < 511)
    {x y s : ℝ}
    (hxLo : ((u_0 * qsub + ia : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ x)
    (hxHi : x < ((u_0 * qsub + ia + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ))
    (hyLo : ((v_0 * qsub + ib : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ y)
    (hyHi : y < ((v_0 * qsub + ib + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ))
    (hsLo : ((q_idx * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) ≤ s)
    (hsHi : s ≤ ((q_idx * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ)) :
    let j₀ : ℤ := Int.floor ((y - s * x) * ((400 * Bsub : ℕ) : ℝ))
    let j_sino : ℕ := (j₀ + (B_off : ℤ)).toNat
    let base : ℕ := v_0 * Bsub + ib * (Bsub / qsub) + B_off - q_idx * u_0
    let y_adj : ℕ := base - (Bsub + 5)
    let j_adj : ℕ := y_adj - bradyOff 9 r u_0
    0 ≤ j₀ + (B_off : ℤ) ∧
    bradyOff 9 r u_0 ≤ y_adj ∧
    j_adj + adjLo Bsub qsub ia q_idx r ≤ j_sino ∧
    j_sino < j_adj + adjLo Bsub qsub ia q_idx r + adjSpan Bsub qsub ia q_idx r := by
  intro j₀ j_sino base y_adj j_adj
  have hBsubPos : (0 : ℝ) < (Bsub : ℝ) := by exact_mod_cast (by omega : 0 < Bsub)
  have hqsubPos : (0 : ℝ) < (qsub : ℝ) := Nat.cast_pos.mpr hqsub
  have hBstepMul : (Bsub / qsub) * qsub = Bsub := Nat.div_mul_cancel hqDiv
  have hBstepR : ((Bsub / qsub : ℕ) : ℝ) * (qsub : ℝ) = (Bsub : ℝ) := by exact_mod_cast hBstepMul
  have hBrady := bradyOff9_dev_exact (by omega : r < 512) (by omega : u_0 < 512)
  have hBradyLe : bradyOff 9 r u_0 ≤ 401 := by
    have h2 := hBrady.2
    have hru : (r : ℤ) * (u_0 : ℤ) ≤ 510 * 399 := by nlinarith
    omega
  have hQuLe : q_idx * u_0 ≤ 400 * q_idx := by
    have h1 := Nat.mul_le_mul_left q_idx hu0.le; linarith
  have hBaseGe : Bsub + 420 ≤ base := by dsimp only [base]; omega
  have hYadjGe : bradyOff 9 r u_0 ≤ y_adj := by dsimp only [y_adj]; omega
  -- Exact real bounds on `y * (400 * Bsub)` and `s * x * (400 * Bsub)`:
  have hyMB_lo : ((v_0 * Bsub + ib * (Bsub / qsub) : ℕ) : ℝ) ≤ y * ((400 * Bsub : ℕ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hyLo (by positivity : (0 : ℝ) ≤ ((400 * Bsub : ℕ) : ℝ))
    have hEq : ((v_0 * qsub + ib : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) * ((400 * Bsub : ℕ) : ℝ) =
        ((v_0 * Bsub + ib * (Bsub / qsub) : ℕ) : ℝ) := by
      push_cast; field_simp [hqsubPos.ne']; nlinarith [hBstepR]
    linarith
  have hyMB_hi : y * ((400 * Bsub : ℕ) : ℝ) < ((v_0 * Bsub + (ib + 1) * (Bsub / qsub) : ℕ) : ℝ) := by
    have h := mul_lt_mul_of_pos_right hyHi (by positivity : (0 : ℝ) < ((400 * Bsub : ℕ) : ℝ))
    have hEq : ((v_0 * qsub + ib + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) * ((400 * Bsub : ℕ) : ℝ) =
        ((v_0 * Bsub + (ib + 1) * (Bsub / qsub) : ℕ) : ℝ) := by
      push_cast; field_simp [hqsubPos.ne']; nlinarith [hBstepR]
    linarith
  have hx0 : 0 ≤ x := le_trans (by positivity) hxLo
  have hs0 : 0 ≤ s := le_trans (by positivity) hsLo
  have hDenPos : (0 : ℝ) < ((511 * qsub : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 511 * qsub)
  have hsxMB_hi : s * x * ((400 * Bsub : ℕ) : ℝ) <
      ((q_idx * u_0 + bradyOff 9 r u_0 : ℕ) : ℝ) +
      ((1137 * qsub + (ia + 1) * (q_idx * 511 + r + 1) : ℕ) : ℝ) / ((511 * qsub : ℕ) : ℝ) := by
    have h1 : s * x < (((q_idx * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ)) *
        (((u_0 * qsub + ia + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ)) := by
      have hMul1 := mul_le_mul_of_nonneg_right hsHi hx0
      have hPosS : (0 : ℝ) < ((q_idx * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) := by positivity
      exact lt_of_le_of_lt hMul1 (mul_lt_mul_of_pos_left hxHi hPosS)
    have h2 := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < ((400 * Bsub : ℕ) : ℝ))
    have hEq : (((q_idx * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ)) *
        (((u_0 * qsub + ia + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ)) * ((400 * Bsub : ℕ) : ℝ) =
        (((q_idx * 511 + r + 1 : ℕ) : ℝ) * ((u_0 * qsub + ia + 1 : ℕ) : ℝ)) / ((511 * qsub : ℕ) : ℝ) := by
      push_cast; field_simp [hBsubPos.ne', hqsubPos.ne'] <;> ring
    have hRu : (r : ℝ) * (u_0 : ℝ) ≤ 511 * (bradyOff 9 r u_0 : ℝ) + 738 := by
      have : (r : ℤ) * (u_0 : ℤ) ≤ 511 * (bradyOff 9 r u_0 : ℤ) + 738 := by linarith [hBrady.1]
      exact_mod_cast this
    have hu399 : (u_0 : ℝ) ≤ 399 := by exact_mod_cast (by omega : u_0 ≤ 399)
    have hNumLe : ((q_idx * 511 + r + 1 : ℕ) : ℝ) * ((u_0 * qsub + ia + 1 : ℕ) : ℝ) ≤
        ((q_idx * u_0 + bradyOff 9 r u_0 : ℕ) : ℝ) * ((511 * qsub : ℕ) : ℝ) +
        ((1137 * qsub + (ia + 1) * (q_idx * 511 + r + 1) : ℕ) : ℝ) := by
      push_cast; nlinarith
    have h3 : (((q_idx * 511 + r + 1 : ℕ) : ℝ) * ((u_0 * qsub + ia + 1 : ℕ) : ℝ)) / ((511 * qsub : ℕ) : ℝ) ≤
        ((q_idx * u_0 + bradyOff 9 r u_0 : ℕ) : ℝ) +
        ((1137 * qsub + (ia + 1) * (q_idx * 511 + r + 1) : ℕ) : ℝ) / ((511 * qsub : ℕ) : ℝ) := by
      rw [div_le_iff₀ hDenPos, add_mul, div_mul_cancel₀ _ hDenPos.ne']; exact hNumLe
    linarith
  have hsxMB_lo : ((q_idx * u_0 + bradyOff 9 r u_0 : ℕ) : ℝ) +
      ((ia * (q_idx * 511 + r) : ℕ) : ℝ) / ((511 * qsub : ℕ) : ℝ) -
      ((738 * qsub : ℕ) : ℝ) / ((511 * qsub : ℕ) : ℝ) ≤ s * x * ((400 * Bsub : ℕ) : ℝ) := by
    have h1 : (((q_idx * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ)) *
        (((u_0 * qsub + ia : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ)) ≤ s * x :=
      mul_le_mul hsLo hxLo (by positivity) hs0
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ((400 * Bsub : ℕ) : ℝ))
    have hEq : (((q_idx * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ)) *
        (((u_0 * qsub + ia : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ)) * ((400 * Bsub : ℕ) : ℝ) =
        (((q_idx * 511 + r : ℕ) : ℝ) * ((u_0 * qsub + ia : ℕ) : ℝ)) / ((511 * qsub : ℕ) : ℝ) := by
      push_cast; field_simp [hBsubPos.ne', hqsubPos.ne'] <;> ring
    have hRu : 511 * (bradyOff 9 r u_0 : ℝ) - 738 ≤ (r : ℝ) * (u_0 : ℝ) := by
      have : 511 * (bradyOff 9 r u_0 : ℤ) - 738 ≤ (r : ℤ) * (u_0 : ℤ) := by linarith [hBrady.2]
      exact_mod_cast this
    have hNumGe : ((q_idx * u_0 + bradyOff 9 r u_0 : ℕ) : ℝ) * ((511 * qsub : ℕ) : ℝ) +
        ((ia * (q_idx * 511 + r) : ℕ) : ℝ) - ((738 * qsub : ℕ) : ℝ) ≤
        ((q_idx * 511 + r : ℕ) : ℝ) * ((u_0 * qsub + ia : ℕ) : ℝ) := by
      push_cast; nlinarith
    have h3 : ((q_idx * u_0 + bradyOff 9 r u_0 : ℕ) : ℝ) +
        ((ia * (q_idx * 511 + r) : ℕ) : ℝ) / ((511 * qsub : ℕ) : ℝ) -
        ((738 * qsub : ℕ) : ℝ) / ((511 * qsub : ℕ) : ℝ) ≤
        (((q_idx * 511 + r : ℕ) : ℝ) * ((u_0 * qsub + ia : ℕ) : ℝ)) / ((511 * qsub : ℕ) : ℝ) := by
      rw [le_div_iff₀ hDenPos, sub_mul, add_mul, div_mul_cancel₀ _ hDenPos.ne', div_mul_cancel₀ _ hDenPos.ne']
      exact hNumGe
    linarith
  -- Convert real bounds on `(y - s * x) * (400 * Bsub)` into integer `adjLo` / `adjHiPlus1` bounds!
  have hNegLoBound : adjNegLo qsub ia q_idx r ≤ Bsub + 4 := by
    unfold adjNegLo
    have h1 : (ia + 1) * (q_idx * 511 + r + 1) ≤ qsub * (Bsub * 511) := by
      have ha : ia + 1 ≤ qsub := by omega
      have hb : q_idx * 511 + r + 1 ≤ Bsub * 511 := by
        have hq : q_idx + 1 ≤ Bsub := by omega
        calc q_idx * 511 + r + 1 ≤ q_idx * 511 + 511 := by omega
          _ = (q_idx + 1) * 511 := by ring
          _ ≤ Bsub * 511 := Nat.mul_le_mul_right 511 hq
      exact Nat.mul_le_mul ha hb
    have hNum : 1137 * qsub + (ia + 1) * (q_idx * 511 + r + 1) + 511 * qsub - 1 < (Bsub + 5) * (511 * qsub) := by
      have : (Bsub + 5) * (511 * qsub) = qsub * (Bsub * 511) + 2555 * qsub := by ring
      omega
    apply Nat.lt_succ_iff.mp
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 511 * qsub)).mpr hNum
  have hLoGt : ((base - bradyOff 9 r u_0 - adjNegLo qsub ia q_idx r : ℕ) : ℝ) - (B_off : ℝ) <
      (y - s * x) * ((400 * Bsub : ℕ) : ℝ) := by
    have hCeil : ((1137 * qsub + (ia + 1) * (q_idx * 511 + r + 1) : ℕ) : ℝ) / ((511 * qsub : ℕ) : ℝ) ≤
        (adjNegLo qsub ia q_idx r : ℝ) := by
      rw [div_le_iff₀ hDenPos]
      have hNat := ceilDiv_sound (1137 * qsub + (ia + 1) * (q_idx * 511 + r + 1)) (511 * qsub) (by omega)
      exact_mod_cast hNat
    have hBaseSub : ((base - bradyOff 9 r u_0 - adjNegLo qsub ia q_idx r : ℕ) : ℝ) =
        ((v_0 * Bsub + ib * (Bsub / qsub) : ℕ) : ℝ) + (B_off : ℝ) -
        ((q_idx * u_0 + bradyOff 9 r u_0 : ℕ) : ℝ) - (adjNegLo qsub ia q_idx r : ℝ) := by
      have hSub1 : q_idx * u_0 ≤ v_0 * Bsub + ib * (Bsub / qsub) + B_off := by omega
      have hSub2 : bradyOff 9 r u_0 ≤ base := by omega
      have hSub3 : adjNegLo qsub ia q_idx r ≤ base - bradyOff 9 r u_0 := by omega
      rw [Nat.cast_sub hSub3, Nat.cast_sub hSub2]
      dsimp only [base]; rw [Nat.cast_sub hSub1]; push_cast; ring
    rw [hBaseSub, sub_mul]; linarith
  have hj0Lo : ((base - bradyOff 9 r u_0 - adjNegLo qsub ia q_idx r : ℕ) : ℤ) - (B_off : ℤ) ≤ j₀ := by
    apply Int.le_floor.mpr
    simpa only [Int.cast_sub, Int.cast_natCast] using hLoGt.le
  have hj0NN : 0 ≤ j₀ + (B_off : ℤ) := by omega
  have hjSinoEq : (j_sino : ℤ) = j₀ + (B_off : ℤ) := Int.toNat_of_nonneg hj0NN
  have hAdjLoLe : j_adj + adjLo Bsub qsub ia q_idx r ≤ j_sino := by
    have hEq : j_adj + adjLo Bsub qsub ia q_idx r = base - bradyOff 9 r u_0 - adjNegLo qsub ia q_idx r := by
      dsimp only [j_adj, y_adj, adjLo]; omega
    rw [hEq]; omega
  -- Upper bound via `adjHiPlus1`:
  have hHiLt : (y - s * x) * ((400 * Bsub : ℕ) : ℝ) + (B_off : ℝ) <
      ((j_adj + adjHiPlus1 Bsub qsub ia q_idx r : ℕ) : ℝ) := by
    have hIaBound : ia * (q_idx * 511 + r) ≤ Bsub * (511 * qsub) := by
      have ha : ia ≤ qsub := hia.le
      have hb : q_idx * 511 + r ≤ Bsub * 511 := by
        have hq : q_idx + 1 ≤ Bsub := by omega
        calc q_idx * 511 + r ≤ q_idx * 511 + 511 := by omega
          _ = (q_idx + 1) * 511 := by ring
          _ ≤ Bsub * 511 := Nat.mul_le_mul_right 511 hq
      calc ia * (q_idx * 511 + r) ≤ qsub * (Bsub * 511) := Nat.mul_le_mul ha hb
        _ = Bsub * (511 * qsub) := by ring
    have hNumSub : ((Bsub + 5 + Bsub / qsub) * (511 * qsub) + 738 * qsub - ia * (q_idx * 511 + r) : ℕ) ≤
        adjHiPlus1 Bsub qsub ia q_idx r * (511 * qsub) :=
      ceilDiv_sound _ (511 * qsub) (by omega)
    have hCeilR : ((Bsub + 5 + Bsub / qsub : ℕ) : ℝ) +
        ((738 * qsub : ℕ) : ℝ) / ((511 * qsub : ℕ) : ℝ) -
        ((ia * (q_idx * 511 + r) : ℕ) : ℝ) / ((511 * qsub : ℕ) : ℝ) ≤
        (adjHiPlus1 Bsub qsub ia q_idx r : ℝ) := by
      have hCast : (((Bsub + 5 + Bsub / qsub) * (511 * qsub) + 738 * qsub - ia * (q_idx * 511 + r) : ℕ) : ℝ) =
          ((Bsub + 5 + Bsub / qsub : ℕ) : ℝ) * ((511 * qsub : ℕ) : ℝ) +
          ((738 * qsub : ℕ) : ℝ) - ((ia * (q_idx * 511 + r) : ℕ) : ℝ) := by
        have hLe : Bsub * (511 * qsub) ≤ (Bsub + 5 + Bsub / qsub) * (511 * qsub) :=
          Nat.mul_le_mul_right (511 * qsub) ((Nat.le_add_right Bsub 5).trans (Nat.le_add_right _ _))
        have hSubLe := (hIaBound.trans hLe).trans (Nat.le_add_right _ (738 * qsub))
        rw [Nat.cast_sub hSubLe]
        push_cast; ring
      have hNatR : (((Bsub + 5 + Bsub / qsub) * (511 * qsub) + 738 * qsub - ia * (q_idx * 511 + r) : ℕ) : ℝ) ≤
          (adjHiPlus1 Bsub qsub ia q_idx r : ℝ) * ((511 * qsub : ℕ) : ℝ) := by exact_mod_cast hNumSub
      rw [hCast] at hNatR
      have hDiv := (div_le_iff₀ hDenPos).mpr hNatR
      have hSplit : (((Bsub + 5 + Bsub / qsub : ℕ) : ℝ) * ((511 * qsub : ℕ) : ℝ) +
          ((738 * qsub : ℕ) : ℝ) - ((ia * (q_idx * 511 + r) : ℕ) : ℝ)) / ((511 * qsub : ℕ) : ℝ) =
          ((Bsub + 5 + Bsub / qsub : ℕ) : ℝ) + ((738 * qsub : ℕ) : ℝ) / ((511 * qsub : ℕ) : ℝ) -
          ((ia * (q_idx * 511 + r) : ℕ) : ℝ) / ((511 * qsub : ℕ) : ℝ) := by
        field_simp [hDenPos.ne']
      rwa [hSplit] at hDiv
    have hJadjCast : (j_adj : ℝ) = ((v_0 * Bsub + ib * (Bsub / qsub) : ℕ) : ℝ) + (B_off : ℝ) -
        ((q_idx * u_0 + bradyOff 9 r u_0 : ℕ) : ℝ) - ((Bsub + 5 : ℕ) : ℝ) := by
      have hSub1 : q_idx * u_0 ≤ v_0 * Bsub + ib * (Bsub / qsub) + B_off := by omega
      have hSub2 : Bsub + 5 ≤ base := by omega
      dsimp only [j_adj, y_adj]
      rw [Nat.cast_sub hYadjGe, Nat.cast_sub hSub2]
      dsimp only [base]; rw [Nat.cast_sub hSub1]; push_cast; ring
    have hIbEq : ((v_0 * Bsub + (ib + 1) * (Bsub / qsub) : ℕ) : ℝ) =
        ((v_0 * Bsub + ib * (Bsub / qsub) : ℕ) : ℝ) + ((Bsub / qsub : ℕ) : ℝ) := by
      push_cast; ring
    rw [sub_mul, Nat.cast_add, hJadjCast]
    rw [hIbEq] at hyMB_hi
    push_cast at hCeilR hyMB_hi hsxMB_lo ⊢
    linarith only [hCeilR, hyMB_hi, hsxMB_lo]
  have hjSinoLt : j_sino < j_adj + adjHiPlus1 Bsub qsub ia q_idx r := by
    have hFl : (j₀ : ℝ) ≤ (y - s * x) * ((400 * Bsub : ℕ) : ℝ) := Int.floor_le _
    have hR : ((j_sino : ℕ) : ℝ) < ((j_adj + adjHiPlus1 Bsub qsub ia q_idx r : ℕ) : ℝ) := by
      have hC : ((j_sino : ℕ) : ℝ) = (j₀ : ℝ) + (B_off : ℝ) := by exact_mod_cast hjSinoEq
      linarith
    exact_mod_cast hR
  refine ⟨hj0NN, hYadjGe, hAdjLoLe, ?_⟩
  have hLeSpan : adjHiPlus1 Bsub qsub ia q_idx r ≤ adjLo Bsub qsub ia q_idx r + adjSpan Bsub qsub ia q_idx r := by
    dsimp only [adjSpan]; omega
  omega

theorem adjWindow_contains_jsino
    {Bsub qsub u_0 v_0 ia ib q_idx r : ℕ}
    (hBsub4 : 4 ≤ Bsub) (hBsub300 : Bsub ≤ 300) (hqsub : 0 < qsub) (hqDiv : qsub ∣ Bsub)
    (hu0 : u_0 < 400) (hv0 : v_0 < 400) (hia : ia < qsub) (hib : ib < qsub)
    (hqIdx : q_idx < Bsub) (hr : r < 511)
    {x y s : ℝ}
    (hxLo : ((u_0 * qsub + ia : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ x)
    (hxHi : x < ((u_0 * qsub + ia + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ))
    (hyLo : ((v_0 * qsub + ib : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ y)
    (hyHi : y < ((v_0 * qsub + ib + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ))
    (hsLo : ((q_idx * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) ≤ s)
    (hsHi : s ≤ ((q_idx * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ)) :
    let B_off := 400 * Bsub + 520
    let j₀ : ℤ := Int.floor ((y - s * x) * ((400 * Bsub : ℕ) : ℝ))
    let j_sino : ℕ := (j₀ + (B_off : ℤ)).toNat
    let base : ℕ := v_0 * Bsub + ib * (Bsub / qsub) + B_off - q_idx * u_0
    let y_adj : ℕ := base - (Bsub + 5)
    let j_adj : ℕ := y_adj - bradyOff 9 r u_0
    0 ≤ j₀ + (B_off : ℤ) ∧
    bradyOff 9 r u_0 ≤ y_adj ∧
    j_adj + adjLo Bsub qsub ia q_idx r ≤ j_sino ∧
    j_sino < j_adj + adjLo Bsub qsub ia q_idx r + adjSpan Bsub qsub ia q_idx r :=
  adjWindow_contains_jsino_gen hBsub4 hBsub300 hqsub hqDiv (by omega) hu0 hv0 hia hib hqIdx hr hxLo hxHi hyLo hyHi hsLo hsHi

private theorem colRawSum_le_band_cap {Bsub B_off maxG : ℕ} (hBsub4 : 4 ≤ Bsub) :
    ∀ (rv : ℕ → ℕ), (∀ v < 400, rv v ≤ maxG) → ∀ q_idx < Bsub, ∀ j,
      colRawSum rv 400 Bsub q_idx B_off j ≤ 4 * maxG * (2555 * (2 * q_idx + 1)) := by
  intro rv hRv q_idx hqIdx j
  unfold colRawSum
  set D_y := 5110 * Bsub
  set shift := 100000000
  set Y0 := shift + 5110 * j - 5110 * B_off + 4599
  set lenY := 2555 * (2 * q_idx + 1)
  set Y1 := Y0 + lenY
  set d_rad := 14540
  have hIL_le : ∀ a b p q, natInterLen a b p q ≤ b - a := fun a b p q => by
    unfold natInterLen; dsimp only; split_ifs <;> omega
  have hSumIL : ∀ f : ℕ → ℕ × ℕ,
      (∀ v < 400, (f v).1 ≤ (f v).2) →
      (∀ v₁ < 400, ∀ v₂ < 400, v₁ < v₂ → (f v₁).2 ≤ (f v₂).1) →
      ∑ v ∈ Finset.range 400, natInterLen Y0 Y1 (f v).1 (f v).2 ≤ lenY := by
    intro f hfOrd hfDisj
    have hInd : ∀ m ≤ 400, ∑ v ∈ Finset.range m, natInterLen Y0 Y1 (f v).1 (f v).2 ≤
        if m = 0 then 0 else natInterLen Y0 Y1 (f 0).1 (f (m - 1)).2 := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ]
        rcases Nat.eq_zero_or_pos m with rfl | hmPos
        · simp
        · have h1 := ih (by omega)
          rw [if_neg hmPos.ne'] at h1
          have h2 : (f (m - 1)).2 ≤ (f m).1 := hfDisj (m - 1) (by omega) m (by omega) (by omega)
          have h3 : (f 0).1 ≤ (f (m - 1)).2 := by
            rcases Nat.eq_zero_or_pos (m - 1) with h0 | hP
            · rw [h0]; exact hfOrd 0 (by omega)
            · exact le_trans (hfOrd 0 (by omega)) (le_trans (hfDisj 0 (by omega) (m - 1) (by omega) hP) (hfOrd (m - 1) (by omega)))
          have h4 : (f m).1 ≤ (f m).2 := hfOrd m (by omega)
          have hAdd : natInterLen Y0 Y1 (f 0).1 (f (m - 1)).2 + natInterLen Y0 Y1 (f m).1 (f m).2 ≤
              natInterLen Y0 Y1 (f 0).1 (f m).2 := by
            unfold natInterLen; dsimp only; split_ifs <;> omega
          simpa using le_trans (Nat.add_le_add_right h1 _) hAdd
    have h400' := hInd 400 le_rfl
    rw [if_neg (by decide : (400 : ℕ) ≠ 0)] at h400'
    exact le_trans h400' (by simpa [Y1] using hIL_le Y0 Y1 (f 0).1 (f 399).2)
  have hD_rad_le : d_rad ≤ D_y := by dsimp only [d_rad, D_y]; omega
  have hS1 : ∑ v ∈ Finset.range 400, natInterLen Y0 Y1 (shift + v * D_y) (shift + v * D_y + D_y) ≤ lenY :=
    hSumIL (fun v => (shift + v * D_y, shift + v * D_y + D_y)) (fun _ _ => by omega)
      (fun v₁ _ v₂ _ hlt => by
        have h1 : (v₁ + 1) * D_y ≤ v₂ * D_y := Nat.mul_le_mul_right D_y hlt
        have h2 : (v₁ + 1) * D_y = v₁ * D_y + D_y := by ring
        omega)
  have hS2 : ∑ v ∈ Finset.range 400, natInterLen Y0 Y1 (shift + v * D_y) (shift + v * D_y + d_rad) ≤ lenY :=
    hSumIL (fun v => (shift + v * D_y, shift + v * D_y + d_rad)) (fun _ _ => by omega)
      (fun v₁ _ v₂ _ hlt => by
        have h1 : (v₁ + 1) * D_y ≤ v₂ * D_y := Nat.mul_le_mul_right D_y hlt
        have h2 : (v₁ + 1) * D_y = v₁ * D_y + D_y := by ring
        omega)
  have hS3 : ∑ v ∈ Finset.range 400, natInterLen Y0 Y1 (shift + v * D_y + D_y - d_rad) (shift + v * D_y + D_y) ≤ lenY :=
    hSumIL (fun v => (shift + v * D_y + D_y - d_rad, shift + v * D_y + D_y)) (fun _ _ => by omega)
      (fun v₁ _ v₂ _ hlt => by
        have h1 : (v₁ + 1) * D_y ≤ v₂ * D_y := Nat.mul_le_mul_right D_y hlt
        have h2 : (v₁ + 1) * D_y = v₁ * D_y + D_y := by ring
        omega)
  have hTermLe : ∀ v ∈ Finset.range 400,
      (let g := rv v; let gm1 := if v > 0 then rv (v - 1) else 0; let gp1 := if v + 1 < 400 then rv (v + 1) else 0
       let e1m := if gm1 > g then gm1 - g else 0; let e1p := if gp1 > g then gp1 - g else 0
       let pLo := shift + v * D_y; let pHi := pLo + D_y
       g * natInterLen Y0 Y1 pLo pHi + e1m * natInterLen Y0 Y1 pLo (pLo + d_rad) +
         e1p * natInterLen Y0 Y1 (pHi - d_rad) pHi +
         (if v = 0 then g * natInterLen Y0 Y1 (pLo - d_rad) pLo else 0) +
         (if v + 1 = 400 then g * natInterLen Y0 Y1 pHi (pHi + d_rad) else 0)) ≤
      maxG * natInterLen Y0 Y1 (shift + v * D_y) (shift + v * D_y + D_y) +
      maxG * natInterLen Y0 Y1 (shift + v * D_y) (shift + v * D_y + d_rad) +
      maxG * natInterLen Y0 Y1 (shift + v * D_y + D_y - d_rad) (shift + v * D_y + D_y) +
      (if v = 0 then maxG * lenY else 0) +
      (if v + 1 = 400 then maxG * lenY else 0) := by
    intro v hv
    have hvLt : v < 400 := Finset.mem_range.mp hv
    have hgLe : rv v ≤ maxG := hRv v hvLt
    have he1mLe : (if (if v > 0 then rv (v - 1) else 0) > rv v then (if v > 0 then rv (v - 1) else 0) - rv v else 0) ≤ maxG := by
      split_ifs with h1 h2
      · exact le_trans (Nat.sub_le _ _) (hRv (v - 1) (by omega))
      · omega
      · simp
      · exact Nat.zero_le _
    have he1pLe : (if (if v + 1 < 400 then rv (v + 1) else 0) > rv v then (if v + 1 < 400 then rv (v + 1) else 0) - rv v else 0) ≤ maxG := by
      split_ifs with h1 h2
      · exact le_trans (Nat.sub_le _ _) (hRv (v + 1) (by omega))
      · omega
      · simp
      · exact Nat.zero_le _
    have hB1 : (if v = 0 then rv v * natInterLen Y0 Y1 (shift + v * D_y - d_rad) (shift + v * D_y) else 0) ≤
        if v = 0 then maxG * lenY else 0 := by
      split_ifs
      · exact Nat.mul_le_mul hgLe (by simpa [Y1] using hIL_le Y0 Y1 _ _)
      · exact le_rfl
    have hB2 : (if v + 1 = 400 then rv v * natInterLen Y0 Y1 (shift + v * D_y + D_y) (shift + v * D_y + D_y + d_rad) else 0) ≤
        if v + 1 = 400 then maxG * lenY else 0 := by
      split_ifs
      · exact Nat.mul_le_mul hgLe (by simpa [Y1] using hIL_le Y0 Y1 _ _)
      · exact le_rfl
    dsimp only
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ hgLe) (Nat.mul_le_mul_right _ he1mLe))
      (Nat.mul_le_mul_right _ he1pLe)) hB1) hB2
  -- The sample interval is too short to intersect both exterior boundary strips.
  have hNotBoth : (if (0 : ℕ) = 0 then natInterLen Y0 Y1 (shift + 0 * D_y - d_rad) (shift + 0 * D_y) else 0) +
      (if 399 + 1 = 400 then natInterLen Y0 Y1 (shift + 399 * D_y + D_y) (shift + 399 * D_y + D_y + d_rad) else 0) ≤ lenY := by
    simp only [↓reduceIte, Nat.zero_mul, Nat.add_zero]
    by_cases h1 : Y0 < shift
    · have h2 : natInterLen Y0 Y1 (shift + 399 * D_y + D_y) (shift + 399 * D_y + D_y + d_rad) = 0 := by
        unfold natInterLen; dsimp only [Y1, lenY, D_y, d_rad] at *; split_ifs <;> omega
      rw [h2, Nat.add_zero]; simpa [Y1] using hIL_le Y0 Y1 _ _
    · have h2 : natInterLen Y0 Y1 (shift - d_rad) shift = 0 := by
        unfold natInterLen; dsimp only; split_ifs <;> omega
      rw [h2, Nat.zero_add]; simpa [Y1] using hIL_le Y0 Y1 _ _
  have hBdySum : (∑ v ∈ Finset.range 400,
      ((if v = 0 then rv v * natInterLen Y0 Y1 (shift + v * D_y - d_rad) (shift + v * D_y) else 0) +
       (if v + 1 = 400 then rv v * natInterLen Y0 Y1 (shift + v * D_y + D_y) (shift + v * D_y + D_y + d_rad) else 0))) ≤
      maxG * lenY := by
    rw [Finset.sum_add_distrib]
    have h0 : (∑ v ∈ Finset.range 400, if v = 0 then rv v * natInterLen Y0 Y1 (shift + v * D_y - d_rad) (shift + v * D_y) else 0) =
        rv 0 * natInterLen Y0 Y1 (shift - d_rad) shift := by
      rw [Finset.sum_ite_eq' (Finset.range 400) 0, if_pos (by decide)]; simp
    have h399 : (∑ v ∈ Finset.range 400, if v + 1 = 400 then rv v * natInterLen Y0 Y1 (shift + v * D_y + D_y) (shift + v * D_y + D_y + d_rad) else 0) =
        rv 399 * natInterLen Y0 Y1 (shift + 399 * D_y + D_y) (shift + 399 * D_y + D_y + d_rad) := by
      have hEq : (fun v => if v + 1 = 400 then rv v * natInterLen Y0 Y1 (shift + v * D_y + D_y) (shift + v * D_y + D_y + d_rad) else 0) =
          (fun v => if v = 399 then rv v * natInterLen Y0 Y1 (shift + v * D_y + D_y) (shift + v * D_y + D_y + d_rad) else 0) := by
        funext v; by_cases h : v = 399 <;> simp [h] <;> omega
      rw [hEq, Finset.sum_ite_eq' (Finset.range 400) 399, if_pos (by decide)]
    rw [h0, h399]
    calc rv 0 * natInterLen Y0 Y1 (shift - d_rad) shift +
            rv 399 * natInterLen Y0 Y1 (shift + 399 * D_y + D_y) (shift + 399 * D_y + D_y + d_rad)
        ≤ maxG * natInterLen Y0 Y1 (shift - d_rad) shift +
            maxG * natInterLen Y0 Y1 (shift + 399 * D_y + D_y) (shift + 399 * D_y + D_y + d_rad) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (hRv 0 (by decide))) (Nat.mul_le_mul_right _ (hRv 399 (by decide)))
      _ = maxG * (natInterLen Y0 Y1 (shift - d_rad) shift +
            natInterLen Y0 Y1 (shift + 399 * D_y + D_y) (shift + 399 * D_y + D_y + d_rad)) := by ring
      _ ≤ maxG * lenY := Nat.mul_le_mul_left maxG (by simpa using hNotBoth)
  have hSplitSum :
      (∑ v ∈ Finset.range 400,
        (let g := rv v; let gm1 := if v > 0 then rv (v - 1) else 0; let gp1 := if v + 1 < 400 then rv (v + 1) else 0
         let e1m := if gm1 > g then gm1 - g else 0; let e1p := if gp1 > g then gp1 - g else 0
         let pLo := shift + v * D_y; let pHi := pLo + D_y
         g * natInterLen Y0 Y1 pLo pHi + e1m * natInterLen Y0 Y1 pLo (pLo + d_rad) +
           e1p * natInterLen Y0 Y1 (pHi - d_rad) pHi +
           (if v = 0 then g * natInterLen Y0 Y1 (pLo - d_rad) pLo else 0) +
           (if v + 1 = 400 then g * natInterLen Y0 Y1 pHi (pHi + d_rad) else 0))) ≤
      maxG * lenY + maxG * lenY + maxG * lenY + maxG * lenY := by
    have hRe : ∀ v ∈ Finset.range 400,
        (let g := rv v; let gm1 := if v > 0 then rv (v - 1) else 0; let gp1 := if v + 1 < 400 then rv (v + 1) else 0
         let e1m := if gm1 > g then gm1 - g else 0; let e1p := if gp1 > g then gp1 - g else 0
         let pLo := shift + v * D_y; let pHi := pLo + D_y
         g * natInterLen Y0 Y1 pLo pHi + e1m * natInterLen Y0 Y1 pLo (pLo + d_rad) +
           e1p * natInterLen Y0 Y1 (pHi - d_rad) pHi +
           (if v = 0 then g * natInterLen Y0 Y1 (pLo - d_rad) pLo else 0) +
           (if v + 1 = 400 then g * natInterLen Y0 Y1 pHi (pHi + d_rad) else 0)) ≤
        maxG * natInterLen Y0 Y1 (shift + v * D_y) (shift + v * D_y + D_y) +
        maxG * natInterLen Y0 Y1 (shift + v * D_y) (shift + v * D_y + d_rad) +
        maxG * natInterLen Y0 Y1 (shift + v * D_y + D_y - d_rad) (shift + v * D_y + D_y) +
        ((if v = 0 then rv v * natInterLen Y0 Y1 (shift + v * D_y - d_rad) (shift + v * D_y) else 0) +
         (if v + 1 = 400 then rv v * natInterLen Y0 Y1 (shift + v * D_y + D_y) (shift + v * D_y + D_y + d_rad) else 0)) := by
      intro v hv
      have hvLt : v < 400 := Finset.mem_range.mp hv
      have hgLe : rv v ≤ maxG := hRv v hvLt
      have he1mLe : (if (if v > 0 then rv (v - 1) else 0) > rv v then (if v > 0 then rv (v - 1) else 0) - rv v else 0) ≤ maxG := by
        split_ifs with h1 h2
        · exact le_trans (Nat.sub_le _ _) (hRv (v - 1) (by omega))
        · omega
        · simp
        · exact Nat.zero_le _
      have he1pLe : (if (if v + 1 < 400 then rv (v + 1) else 0) > rv v then (if v + 1 < 400 then rv (v + 1) else 0) - rv v else 0) ≤ maxG := by
        split_ifs with h1 h2
        · exact le_trans (Nat.sub_le _ _) (hRv (v + 1) (by omega))
        · omega
        · simp
        · exact Nat.zero_le _
      dsimp only
      have hMain := Nat.mul_le_mul_right (natInterLen Y0 Y1 (shift + v * D_y) (shift + v * D_y + D_y)) hgLe
      have hLow := Nat.mul_le_mul_right (natInterLen Y0 Y1 (shift + v * D_y) (shift + v * D_y + d_rad)) he1mLe
      have hHigh := Nat.mul_le_mul_right
        (natInterLen Y0 Y1 (shift + v * D_y + D_y - d_rad) (shift + v * D_y + D_y)) he1pLe
      have h3 := Nat.add_le_add (Nat.add_le_add hMain hLow) hHigh
      omega
    refine le_trans (Finset.sum_le_sum hRe) ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left maxG hS1) (Nat.mul_le_mul_left maxG hS2))
      (Nat.mul_le_mul_left maxG hS3)) hBdySum
  exact hSplitSum.trans_eq (by ring)

private theorem colRawSum_le_uniform_cap {Bsub B_off maxG : ℕ} (hBsub4 : 4 ≤ Bsub)
    (rv : ℕ → ℕ) (hRv : ∀ v < 400, rv v ≤ maxG) (q_idx : ℕ) (hq : q_idx < Bsub) (j : ℕ) :
    colRawSum rv 400 Bsub q_idx B_off j ≤ 4 * maxG * (2555 * (2 * Bsub + 1)) :=
  (colRawSum_le_band_cap hBsub4 rv hRv q_idx hq j).trans (Nat.mul_le_mul_left _ (by omega))

private theorem pH_gridDensity400_tendsto_y : ∀ (G : Array ℕ) (x_0 y_0 s : ℝ), s ≠ 0 →
    Filter.Tendsto (fun y' => pH (gridDensity 400 10000 G) x_0 y' s) (nhds y_0)
      (nhds (pH (gridDensity 400 10000 G) x_0 y_0 s)) := by
  intro G x_0 y_0 s hsNe
  have h400 : 0 < (400 : ℕ) := by decide
  unfold pH
  -- Dominating constant: `C_dom = (maxG_arr : ℝ) / 10000`
  let C_dom : ℝ := (∑ k ∈ Finset.range (400 * 400), (G[k]! : ℝ)) / 10000 + 1
  have hDomNN : ∀ t : ℝ, 0 ≤ C_dom := fun _ => by dsimp only [C_dom]; positivity
  have hLeDom : ∀ y' t : ℝ, ‖extendZero (gridDensity 400 10000 G) (t, y' + s * (t - x_0))‖ ≤ C_dom := by
    intro y' t
    rw [Real.norm_of_nonneg (by unfold extendZero; split_ifs; exact gridDensity_nonneg 400 10000 G _; exact le_rfl)]
    unfold extendZero gridDensity
    split_ifs with h1 h2
    · have hu : Nat.floor (t * ((400 : ℕ) : ℝ)) < 400 :=
        (Nat.floor_lt (mul_nonneg h2.1 (Nat.cast_nonneg 400))).mpr (by push_cast; linarith [h2.2.1])
      have hv : Nat.floor ((y' + s * (t - x_0)) * ((400 : ℕ) : ℝ)) < 400 :=
        (Nat.floor_lt (mul_nonneg h2.2.2.1 (Nat.cast_nonneg 400))).mpr (by push_cast; linarith [h2.2.2.2])
      have hIdx : Nat.floor (t * ((400 : ℕ) : ℝ)) * 400 + Nat.floor ((y' + s * (t - x_0)) * ((400 : ℕ) : ℝ)) < 400 * 400 := by
        omega
      have hSing : (G[Nat.floor (t * ((400 : ℕ) : ℝ)) * 400 + Nat.floor ((y' + s * (t - x_0)) * ((400 : ℕ) : ℝ))]! : ℝ) ≤
          ∑ k ∈ Finset.range (400 * 400), (G[k]! : ℝ) :=
        Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hIdx)
      dsimp only [C_dom]; linarith [div_le_div_of_nonneg_right hSing (by norm_num : (0 : ℝ) ≤ 10000)]
    · dsimp only [C_dom]; positivity
    · dsimp only [C_dom]; positivity
  have hAeNotGrid : ∀ᵐ t ∂(volume : Measure ℝ), ∀ k : Fin 401,
      y_0 + s * (t - x_0) ≠ (k.1 : ℝ) / 400 := by
    rw [ae_all_iff]; intro k
    have hAe := ae_ne_point (x_0 + ((k.1 : ℝ) / 400 - y_0) / s)
    filter_upwards [hAe] with t ht hEq
    apply ht
    have h1 : s * (t - x_0) = (k.1 : ℝ) / 400 - y_0 := by linarith
    have h2 : t - x_0 = ((k.1 : ℝ) / 400 - y_0) / s := (eq_div_iff hsNe).mpr (by linarith)
    linarith
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C_dom) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun y' => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (intervalIntegrable_gridDensity_lineH h400 10000 G x_0 y' s 0 1).1.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y' => Filter.Eventually.of_forall fun t _ => hLeDom y' t
  · exact intervalIntegrable_const
  · filter_upwards [ae_ne_point (0 : ℝ), ae_ne_point (1 : ℝ), hAeNotGrid] with t ht0 ht1 htG htMem
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at htMem
    have ht0' : 0 < t := lt_of_le_of_ne htMem.1.le (Ne.symm ht0)
    have ht1' : t < 1 := lt_of_le_of_ne htMem.2 ht1
    set z0 := y_0 + s * (t - x_0)
    have hzNe : ∀ k : Fin 401, z0 ≠ (k.1 : ℝ) / 400 := htG
    -- Show `y' ↦ extendZero (gridDensity ...) (t, y' + s * (t - x_0))` is locally constant near `y_0`!
    refine tendsto_const_nhds.congr' ?_
    by_cases hzIn : 0 < z0 ∧ z0 < 1
    · set v0 := Nat.floor (z0 * 400)
      have hv0Lt : v0 < 400 := (Nat.floor_lt (mul_nonneg hzIn.1.le (by norm_num))).mpr (by
        simpa only [one_mul, Nat.cast_ofNat] using mul_lt_mul_of_pos_right hzIn.2 (by norm_num : (0 : ℝ) < 400))
      have hv0Lo : (v0 : ℝ) / 400 < z0 := by
        have hLe : (v0 : ℝ) / 400 ≤ z0 := (div_le_iff₀ (by norm_num)).mpr (Nat.floor_le (mul_nonneg hzIn.1.le (by norm_num)))
        exact lt_of_le_of_ne hLe (Ne.symm (hzNe ⟨v0, by omega⟩))
      have hv0Hi : z0 < ((v0 + 1 : ℕ) : ℝ) / 400 := by
        rw [lt_div_iff₀ (by norm_num)]; push_cast; exact Nat.lt_floor_add_one (z0 * 400)
      set δ := min (z0 - (v0 : ℝ) / 400) (((v0 + 1 : ℕ) : ℝ) / 400 - z0)
      have hδPos : 0 < δ := lt_min (sub_pos.mpr hv0Lo) (sub_pos.mpr hv0Hi)
      filter_upwards [Metric.ball_mem_nhds y_0 hδPos] with y' hy'
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy'
      set z' := y' + s * (t - x_0)
      have hz'Lo : (v0 : ℝ) / 400 < z' := by
        have : z0 - z' = y_0 - y' := by dsimp only [z0, z']; ring
        linarith [min_le_left (z0 - (v0 : ℝ) / 400) (((v0 + 1 : ℕ) : ℝ) / 400 - z0)]
      have hz'Hi : z' < ((v0 + 1 : ℕ) : ℝ) / 400 := by
        have : z' - z0 = y' - y_0 := by dsimp only [z0, z']; ring
        linarith [min_le_right (z0 - (v0 : ℝ) / 400) (((v0 + 1 : ℕ) : ℝ) / 400 - z0)]
      have hz'0 : 0 < z' := lt_of_le_of_lt (by positivity) hz'Lo
      have hz'1 : z' < 1 := lt_of_lt_of_le hz'Hi ((div_le_one (by norm_num)).mpr (by exact_mod_cast hv0Lt))
      have hv'Eq : Nat.floor (z' * ((400 : ℕ) : ℝ)) = v0 := by
        rw [Nat.floor_eq_iff (mul_nonneg hz'0.le (by norm_num))]
        have h1 := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 400)).mp hz'Lo
        have h2 := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 400)).mp hz'Hi
        push_cast at h2 ⊢; exact ⟨h1.le, h2⟩
      have hv0Eq : Nat.floor (z0 * ((400 : ℕ) : ℝ)) = v0 := by simp [v0]
      unfold extendZero gridDensity
      rw [if_pos ⟨ht0'.le, ht1'.le, hzIn.1.le, hzIn.2.le⟩, if_pos ⟨ht0'.le, ht1', hzIn.1.le, hzIn.2⟩,
          if_pos ⟨ht0'.le, ht1'.le, hz'0.le, hz'1.le⟩, if_pos ⟨ht0'.le, ht1', hz'0.le, hz'1⟩,
          hv0Eq, hv'Eq]
    · have hzOut : z0 < 0 ∨ 1 < z0 := by
        have h0 : z0 ≠ 0 := by simpa using hzNe ⟨0, by omega⟩
        have h1 : z0 ≠ 1 := by have h := hzNe ⟨400, by omega⟩; norm_num at h; exact h
        rcases lt_or_gt_of_ne h0 with h | h
        · exact Or.inl h
        · rcases lt_or_gt_of_ne h1 with h' | h'
          · exact absurd ⟨h, h'⟩ hzIn
          · exact Or.inr h'
      rcases hzOut with hzNeg | hzGt1
      · filter_upwards [Metric.ball_mem_nhds y_0 (neg_pos.mpr hzNeg)] with y' hy'
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy'
        have hz'Neg : y' + s * (t - x_0) < 0 := by dsimp only [z0] at hzNeg; linarith
        unfold extendZero
        rw [if_neg (fun h => not_lt_of_ge h.2.2.1 hzNeg), if_neg (fun h => not_lt_of_ge h.2.2.1 hz'Neg)]
      · filter_upwards [Metric.ball_mem_nhds y_0 (sub_pos.mpr hzGt1)] with y' hy'
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy'
        have hz'Gt1 : 1 < y' + s * (t - x_0) := by dsimp only [z0] at hzGt1; linarith
        unfold extendZero
        rw [if_neg (fun h => not_lt_of_ge h.2.2.2 hzGt1), if_neg (fun h => not_lt_of_ge h.2.2.2 hz'Gt1)]

theorem pH_gridDensity400_le_of_open_y : ∀ (G : Array ℕ) (x_0 a b y_0 s C : ℝ), a < b → a ≤ y_0 → y_0 ≤ b → s ≠ 0 →
    (∀ y', a < y' → y' < b → pH (gridDensity 400 10000 G) x_0 y' s ≤ C) →
    pH (gridDensity 400 10000 G) x_0 y_0 s ≤ C := by
  intro G x_0 a b y_0 s C hab ha hb hsNe hOpen
  have hClose : y_0 ∈ closure (Set.Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact ⟨ha, hb⟩
  let hNeBot : Filter.NeBot (nhdsWithin y_0 (Set.Ioo a b)) := mem_closure_iff_nhdsWithin_neBot.mp hClose
  exact le_of_tendsto ((pH_gridDensity400_tendsto_y G x_0 y_0 s hsNe).mono_left nhdsWithin_le_nhds)
    ((eventually_mem_nhdsWithin (a := y_0) (s := Set.Ioo a b)).mono fun y' hy' => hOpen y' hy'.1 hy'.2)

private theorem fixedBufferSafe_iff_band_le_47 (Bsub : ℕ) :
    5110 * (400 * Bsub + 520) + 14540 ≤ 100000000 ↔ Bsub ≤ 47 := by omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- **MASTER PURE-KERNEL GMP-SIMD ADJOINT BRADY SUBCELL CERTIFICATE (`alphaRho_lt_one_of_adjointBrady_subcell`)**:
    Directly upgrades pure-`Nat` GMP-SIMD forward Brady (`runBrady`), SWAR witness checks (`checkSinoTreeAux`),
    bit-sliced parallel squaring (`simdSqFast`), and adjoint Brady back-projection (`runAdjointBrady`)
    on all 4 orientations `(HP, HM, VP, VM)` to the real-analytic bound
    `alphaRho (gridDensity 400 10000 grid) x y < 1` across the ENTIRE subcell `(u_0, v_0, qsub, ia, ib)`! -/
theorem alphaRho_lt_one_of_adjointBrady_subcell
    {Bsub qsub W_fwd W_adj K scale NB u_0 v_0 ia ib : ℕ}
    (hBsub4 : 4 ≤ Bsub) (hBsub47 : Bsub ≤ 47) (hqsub : 0 < qsub) (hqDiv : qsub ∣ Bsub)
    (hW_fwd : 1 ≤ W_fwd) (hW_adj : 2 * K + 1 ≤ W_adj) (hK : 1 ≤ K) (hScale : 0 < scale)
    (hNB : 2 * 400 * Bsub + 1040 ≤ NB) (hNB2 : NB < 2 ^ 16)
    (hu0 : u_0 < 400) (hv0 : v_0 < 400) (hia : ia < qsub) (hib : ib < qsub)
    (grid gridT : Array ℕ) (hT : IsTranspose 400 grid gridT)
    -- Packed column sums for the 4 orientations `(HP, HM, VP, VM)` & band `q_idx < Bsub`:
    (colHP colHM colVP colVM : ℕ → BTree)
    (witHP witHM witVP witVM : ℕ → BTree)
    (hColDepth : ∀ q_idx < Bsub,
      (colHP q_idx).HasDepth 9 ∧ (colHM q_idx).HasDepth 9 ∧
      (colVP q_idx).HasDepth 9 ∧ (colVM q_idx).HasDepth 9)
    (hWitDepth : ∀ q_idx < Bsub,
      (witHP q_idx).HasDepth 9 ∧ (witHM q_idx).HasDepth 9 ∧
      (witVP q_idx).HasDepth 9 ∧ (witVM q_idx).HasDepth 9)
    -- Column trees match `buildConvCol` on `G, mirrorY G, GT, mirrorY GT` (with zero padding `u ≥ 400`) & no carry:
    (hColHP : ∀ q_idx < Bsub,
      (∀ u < 400, (colHP q_idx).get 9 u =
        buildConvCol (2 ^ W_fwd) (((2 ^ W_fwd) ^ Bsub) ^ 399) 400 Bsub q_idx (400 * Bsub + 520) u
          (packKernel (2 ^ W_fwd) (convKernelMain Bsub q_idx) (Bsub + q_idx + 6))
          (packKernel (2 ^ W_fwd) (convKernelE1m Bsub q_idx) (Bsub + q_idx + 6))
          (packKernel (2 ^ W_fwd) (convKernelE1p Bsub q_idx) (Bsub + q_idx + 6))
          (packKernel (2 ^ W_fwd) (convKernelBot q_idx) (Bsub + q_idx + 6))
          (packKernel (2 ^ W_fwd) (convKernelTop Bsub q_idx) (Bsub + q_idx + 6))
          (mkPackedColData ((2 ^ W_fwd) ^ Bsub) 400 (fun v => grid[u * 400 + v]!))) ∧
      (∀ u, 400 ≤ u → u < 512 → (colHP q_idx).get 9 u = 0))
    (hColHM : ∀ q_idx < Bsub,
      (∀ u < 400, (colHM q_idx).get 9 u =
        buildConvCol (2 ^ W_fwd) (((2 ^ W_fwd) ^ Bsub) ^ 399) 400 Bsub q_idx (400 * Bsub + 520) u
          (packKernel (2 ^ W_fwd) (convKernelMain Bsub q_idx) (Bsub + q_idx + 6))
          (packKernel (2 ^ W_fwd) (convKernelE1m Bsub q_idx) (Bsub + q_idx + 6))
          (packKernel (2 ^ W_fwd) (convKernelE1p Bsub q_idx) (Bsub + q_idx + 6))
          (packKernel (2 ^ W_fwd) (convKernelBot q_idx) (Bsub + q_idx + 6))
          (packKernel (2 ^ W_fwd) (convKernelTop Bsub q_idx) (Bsub + q_idx + 6))
          (mkPackedColData ((2 ^ W_fwd) ^ Bsub) 400 (fun v => (mirrorYGrid 400 grid)[u * 400 + v]!))) ∧
      (∀ u, 400 ≤ u → u < 512 → (colHM q_idx).get 9 u = 0))
    (hColVP : ∀ q_idx < Bsub,
      (∀ u < 400, (colVP q_idx).get 9 u =
        buildConvCol (2 ^ W_fwd) (((2 ^ W_fwd) ^ Bsub) ^ 399) 400 Bsub q_idx (400 * Bsub + 520) u
          (packKernel (2 ^ W_fwd) (convKernelMain Bsub q_idx) (Bsub + q_idx + 6))
          (packKernel (2 ^ W_fwd) (convKernelE1m Bsub q_idx) (Bsub + q_idx + 6))
          (packKernel (2 ^ W_fwd) (convKernelE1p Bsub q_idx) (Bsub + q_idx + 6))
          (packKernel (2 ^ W_fwd) (convKernelBot q_idx) (Bsub + q_idx + 6))
          (packKernel (2 ^ W_fwd) (convKernelTop Bsub q_idx) (Bsub + q_idx + 6))
          (mkPackedColData ((2 ^ W_fwd) ^ Bsub) 400 (fun v => gridT[u * 400 + v]!))) ∧
      (∀ u, 400 ≤ u → u < 512 → (colVP q_idx).get 9 u = 0))
    (hColVM : ∀ q_idx < Bsub,
      (∀ u < 400, (colVM q_idx).get 9 u =
        buildConvCol (2 ^ W_fwd) (((2 ^ W_fwd) ^ Bsub) ^ 399) 400 Bsub q_idx (400 * Bsub + 520) u
          (packKernel (2 ^ W_fwd) (convKernelMain Bsub q_idx) (Bsub + q_idx + 6))
          (packKernel (2 ^ W_fwd) (convKernelE1m Bsub q_idx) (Bsub + q_idx + 6))
          (packKernel (2 ^ W_fwd) (convKernelE1p Bsub q_idx) (Bsub + q_idx + 6))
          (packKernel (2 ^ W_fwd) (convKernelBot q_idx) (Bsub + q_idx + 6))
          (packKernel (2 ^ W_fwd) (convKernelTop Bsub q_idx) (Bsub + q_idx + 6))
          (mkPackedColData ((2 ^ W_fwd) ^ Bsub) 400 (fun v => (mirrorYGrid 400 gridT)[u * 400 + v]!))) ∧
      (∀ u, 400 ≤ u → u < 512 → (colVM q_idx).get 9 u = 0))
    -- Carry-free budgets for forward Brady (`colRawSum` sum `< 2^W_fwd`) & witness lane bounds (`< 2^K`):
    (hFwdCap : ∃ maxG : ℕ, (∀ u < 400, ∀ v < 400, grid[u * 400 + v]! ≤ maxG) ∧
      400 * (4 * maxG * (2555 * (2 * Bsub + 1))) < 2 ^ W_fwd)
    (hWitCap : ∀ q_idx < Bsub, ∀ r < 512,
      (witHP q_idx).get 9 r < (2 ^ W_adj) ^ NB ∧ (∀ j < NB, lane W_adj ((witHP q_idx).get 9 r) j < 2 ^ K) ∧
      (witHM q_idx).get 9 r < (2 ^ W_adj) ^ NB ∧ (∀ j < NB, lane W_adj ((witHM q_idx).get 9 r) j < 2 ^ K) ∧
      (witVP q_idx).get 9 r < (2 ^ W_adj) ^ NB ∧ (∀ j < NB, lane W_adj ((witVP q_idx).get 9 r) j < 2 ^ K) ∧
      (witVM q_idx).get 9 r < (2 ^ W_adj) ^ NB ∧ (∀ j < NB, lane W_adj ((witVM q_idx).get 9 r) j < 2 ^ K) ∧
      512 * (2 ^ K) ^ 2 < 2 ^ W_adj)
    -- Pure-`Nat` SWAR sinogram checks pass (on `wit` repacked at `W_fwd` or checked directly against `wit_fwd` with matching lanes):
    (witHP_f witHM_f witVP_f witVM_f : ℕ → BTree)
    (hWitFDepth : ∀ q_idx < Bsub,
      (witHP_f q_idx).HasDepth 9 ∧ (witHM_f q_idx).HasDepth 9 ∧
      (witVP_f q_idx).HasDepth 9 ∧ (witVM_f q_idx).HasDepth 9)
    (hWitLaneMatch : ∀ q_idx < Bsub, ∀ r < 511, ∀ j < NB,
      lane W_fwd ((witHP_f q_idx).get 9 r) j ≤ lane W_adj ((witHP q_idx).get 9 r) j ∧
      lane W_fwd ((witHM_f q_idx).get 9 r) j ≤ lane W_adj ((witHM q_idx).get 9 r) j ∧
      lane W_fwd ((witVP_f q_idx).get 9 r) j ≤ lane W_adj ((witVP q_idx).get 9 r) j ∧
      lane W_fwd ((witVM_f q_idx).get 9 r) j ≤ lane W_adj ((witVM q_idx).get 9 r) j)
    (hNoCarryMul : ∀ q_idx < Bsub, 2 ^ K * (scale * (2555 * (2 * q_idx + 1))) < 2 ^ W_fwd)
    (hCheckSino : ∀ q_idx < Bsub,
      let scEff := scale * (2555 * (2 * q_idx + 1))
      checkSinoTreeAux (2 ^ W_fwd) (simdMaskHi W_fwd NB) ((2 ^ W_fwd) ^ NB) scEff
        (adjLo Bsub qsub ia q_idx) (adjSpan Bsub qsub ia q_idx) 9 0
        (runBrady (2 ^ W_fwd) 9 (colHP q_idx)) (witHP_f q_idx) = true ∧
      checkSinoTreeAux (2 ^ W_fwd) (simdMaskHi W_fwd NB) ((2 ^ W_fwd) ^ NB) scEff
        (adjLo Bsub qsub ia q_idx) (adjSpan Bsub qsub ia q_idx) 9 0
        (runBrady (2 ^ W_fwd) 9 (colHM q_idx)) (witHM_f q_idx) = true ∧
      checkSinoTreeAux (2 ^ W_fwd) (simdMaskHi W_fwd NB) ((2 ^ W_fwd) ^ NB) scEff
        (adjLo Bsub qsub ib q_idx) (adjSpan Bsub qsub ib q_idx) 9 0
        (runBrady (2 ^ W_fwd) 9 (colVP q_idx)) (witVP_f q_idx) = true ∧
      checkSinoTreeAux (2 ^ W_fwd) (simdMaskHi W_fwd NB) ((2 ^ W_fwd) ^ NB) scEff
        (adjLo Bsub qsub ib q_idx) (adjSpan Bsub qsub ib q_idx) 9 0
        (runBrady (2 ^ W_fwd) 9 (colVM q_idx)) (witVM_f q_idx) = true)
    -- Final Adjoint Brady squared sum obeys the exact `π²` integer bound!
    (hStrictAdj :
      let B_off := 400 * Bsub + 520
      let M_one := repLanesGen 1 (2 ^ W_adj) 16 NB
      let sqFn := simdSqFast K (2 ^ K - 1) M_one
      let totSq := ∑ q_idx ∈ Finset.range Bsub,
        (lane W_adj ((runAdjointBrady (2 ^ W_adj) 9 ((witHP q_idx).map sqFn)).get 9 u_0)
            (v_0 * Bsub + ib * (Bsub / qsub) + B_off - q_idx * u_0 - (Bsub + 5)) +
         lane W_adj ((runAdjointBrady (2 ^ W_adj) 9 ((witHM q_idx).map sqFn)).get 9 u_0)
            ((399 - v_0) * Bsub + (qsub - 1 - ib) * (Bsub / qsub) + B_off - q_idx * u_0 - (Bsub + 5)) +
         lane W_adj ((runAdjointBrady (2 ^ W_adj) 9 ((witVP q_idx).map sqFn)).get 9 v_0)
            (u_0 * Bsub + ia * (Bsub / qsub) + B_off - q_idx * v_0 - (Bsub + 5)) +
         lane W_adj ((runAdjointBrady (2 ^ W_adj) 9 ((witVM q_idx).map sqFn)).get 9 v_0)
            ((399 - u_0) * Bsub + (qsub - 1 - ia) * (Bsub / qsub) + B_off - q_idx * v_0 - (Bsub + 5)))
      3 * 1000000000 * (totSq * scale ^ 2) < 9869604401 * (511 * Bsub) * (400 * 10000) ^ 2) :
    ∀ x y : ℝ,
      ((u_0 * qsub + ia : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ x →
      x < ((u_0 * qsub + ia + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) →
      ((v_0 * qsub + ib : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ y →
      y < ((v_0 * qsub + ib + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) →
      alphaRho (gridDensity 400 10000 grid) x y < 1 := by
  intro x y hxLo hxHi hyLo hyHi
  have h400 : 0 < (400 : ℕ) := by decide
  have h10k : 0 < (10000 : ℕ) := by decide
  have hBsubPos : 0 < Bsub := by omega
  set B_off := 400 * Bsub + 520
  have hBsub300 : Bsub ≤ 300 := hBsub47.trans (by decide)
  have hBoffSafe : 5110 * B_off + 14540 ≤ 100000000 := (fixedBufferSafe_iff_band_le_47 Bsub).mpr hBsub47
  have hOffLo (q u : ℕ) (hq : q < Bsub) (hu : u < 400) : q * u + (q + 4) ≤ B_off := by
    have h := Nat.mul_le_mul_left q hu.le
    rw [Nat.mul_comm q 400] at h
    dsimp only [B_off]
    omega
  rcases hFwdCap with ⟨maxG, hMaxG, hFwdCapLt⟩
  have hRawCap := colRawSum_le_uniform_cap (Bsub := Bsub) (B_off := B_off) (maxG := maxG) hBsub4
  -- Generic single-orientation bridge from `colTree` + `witTree` + `checkSinoTreeAux` to `pH` bound & adjoint sum!
  have hOri :
      ∀ (G : Array ℕ) (hGMax : ∀ u < 400, ∀ v < 400, G[u * 400 + v]! ≤ maxG)
        (colT witT witTf : ℕ → BTree)
        (hCD : ∀ q_idx < Bsub, (colT q_idx).HasDepth 9)
        (hWD : ∀ q_idx < Bsub, (witT q_idx).HasDepth 9)
        (hWFD : ∀ q_idx < Bsub, (witTf q_idx).HasDepth 9)
        (hC : ∀ q_idx < Bsub,
          (∀ u < 400, (colT q_idx).get 9 u =
            buildConvCol (2 ^ W_fwd) (((2 ^ W_fwd) ^ Bsub) ^ 399) 400 Bsub q_idx B_off u
              (packKernel (2 ^ W_fwd) (convKernelMain Bsub q_idx) (Bsub + q_idx + 6))
              (packKernel (2 ^ W_fwd) (convKernelE1m Bsub q_idx) (Bsub + q_idx + 6))
              (packKernel (2 ^ W_fwd) (convKernelE1p Bsub q_idx) (Bsub + q_idx + 6))
              (packKernel (2 ^ W_fwd) (convKernelBot q_idx) (Bsub + q_idx + 6))
              (packKernel (2 ^ W_fwd) (convKernelTop Bsub q_idx) (Bsub + q_idx + 6))
              (mkPackedColData ((2 ^ W_fwd) ^ Bsub) 400 (fun v => G[u * 400 + v]!))) ∧
          (∀ u, 400 ≤ u → u < 512 → (colT q_idx).get 9 u = 0))
        (hWC : ∀ q_idx < Bsub, ∀ r < 512,
          (witT q_idx).get 9 r < (2 ^ W_adj) ^ NB ∧ (∀ j < NB, lane W_adj ((witT q_idx).get 9 r) j < 2 ^ K) ∧
          512 * (2 ^ K) ^ 2 < 2 ^ W_adj)
        (hMatch : ∀ q_idx < Bsub, ∀ r < 511, ∀ j < NB,
          lane W_fwd ((witTf q_idx).get 9 r) j ≤ lane W_adj ((witT q_idx).get 9 r) j)
        (u_c v_c i_a i_b : ℕ) (hu_c : u_c < 400) (hv_c : v_c < 400) (hi_a : i_a < qsub) (hi_b : i_b < qsub)
        (hChk : ∀ q_idx < Bsub,
          checkSinoTreeAux (2 ^ W_fwd) (simdMaskHi W_fwd NB) ((2 ^ W_fwd) ^ NB) (scale * (2555 * (2 * q_idx + 1)))
            (adjLo Bsub qsub i_a q_idx) (adjSpan Bsub qsub i_a q_idx) 9 0
            (runBrady (2 ^ W_fwd) 9 (colT q_idx)) (witTf q_idx) = true)
        (x_c y_c : ℝ)
        (hxL : ((u_c * qsub + i_a : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ x_c)
        (hxH : x_c < ((u_c * qsub + i_a + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ))
        (hyL : ((v_c * qsub + i_b : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ y_c)
        (hyH : y_c < ((v_c * qsub + i_b + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ)),
      let M_one := repLanesGen 1 (2 ^ W_adj) 16 NB
      let sqFn := simdSqFast K (2 ^ K - 1) M_one
      let wFn : ℕ → ℕ → ℕ := fun q_idx r =>
        lane W_adj ((witT q_idx).get 9 r)
          ((v_c * Bsub + i_b * (Bsub / qsub) + B_off - q_idx * u_c - (Bsub + 5)) - bradyOff 9 r u_c)
      (∀ q_idx < Bsub, ∀ r < 511, ∀ s : ℝ,
        ((q_idx * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) ≤ s →
        s ≤ ((q_idx * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) →
        pH (gridDensity 400 10000 G) x_c y_c s ≤ ((wFn q_idx r * scale : ℕ) : ℝ) / ((400 * 10000 : ℕ) : ℝ)) ∧
      (∀ q_idx < Bsub,
        ∑ r ∈ Finset.range 511, (wFn q_idx r) ^ 2 ≤
          lane W_adj ((runAdjointBrady (2 ^ W_adj) 9 ((witT q_idx).map sqFn)).get 9 u_c)
            (v_c * Bsub + i_b * (Bsub / qsub) + B_off - q_idx * u_c - (Bsub + 5))) := by
    intro G hGMax colT witT witTf hCD hWD hWFD hC hWC hMatch u_c v_c i_a i_b hu_c hv_c hi_a hi_b hChk
      x_c y_c hxL hxH hyL hyH M_one sqFn wFn
    constructor
    · intro q_idx hqIdx r hr s hsL hsR
      set lenY := 2555 * (2 * q_idx + 1)
      have hLenPos : 0 < lenY := by dsimp only [lenY]; positivity
      have hWin := adjWindow_contains_jsino hBsub4 hBsub300 hqsub hqDiv hu_c hv_c hi_a hi_b hqIdx hr
        hxL hxH hyL hyH hsL hsR
      set j₀ : ℤ := Int.floor ((y_c - s * x_c) * ((400 * Bsub : ℕ) : ℝ))
      set j_sino : ℕ := (j₀ + (B_off : ℤ)).toNat
      set y_adj := v_c * Bsub + i_b * (Bsub / qsub) + B_off - q_idx * u_c - (Bsub + 5)
      set j_adj := y_adj - bradyOff 9 r u_c
      have hj0NN : 0 ≤ j₀ + (B_off : ℤ) := hWin.1
      have hjSinoEq : (j_sino : ℤ) = j₀ + (B_off : ℤ) := Int.toNat_of_nonneg hj0NN
      have hjAdjLtNB : j_adj < NB := by
        have h1 : v_c * Bsub + i_b * (Bsub / qsub) ≤ 400 * Bsub := by
          have hb1 : i_b + 1 ≤ qsub := by omega
          have hStep : (Bsub / qsub) * qsub = Bsub := Nat.div_mul_cancel hqDiv
          have h2 : i_b * (Bsub / qsub) ≤ Bsub := by
            calc i_b * (Bsub / qsub) ≤ qsub * (Bsub / qsub) := Nat.mul_le_mul_right _ hi_b.le
              _ = Bsub := by rw [mul_comm]; exact hStep
          calc v_c * Bsub + i_b * (Bsub / qsub) ≤ 399 * Bsub + Bsub := Nat.add_le_add (Nat.mul_le_mul_right Bsub (by omega)) h2
            _ = 400 * Bsub := by ring
        dsimp only [j_adj, y_adj, B_off] at *; omega
      -- Split `pH` into `400` column integrals `[u/400, (u+1)/400]`!
      have hSplit : pH (gridDensity 400 10000 G) x_c y_c s =
          ∑ u ∈ Finset.range 400,
            ∫ x' in ((u : ℝ) / ((400 : ℕ) : ℝ))..(((u + 1 : ℕ) : ℝ) / ((400 : ℕ) : ℝ)),
              extendZero (gridDensity 400 10000 G) (x', y_c + s * (x' - x_c)) := by
        unfold pH
        have hAdj := intervalIntegral.sum_integral_adjacent_intervals
          (f := fun x' => extendZero (gridDensity 400 10000 G) (x', y_c + s * (x' - x_c)))
          (a := fun u : ℕ => (u : ℝ) / ((400 : ℕ) : ℝ)) (n := 400)
          (fun u _ => intervalIntegrable_gridDensity_lineH h400 10000 G x_c y_c s _ _)
        have h0 : ((0 : ℕ) : ℝ) / ((400 : ℕ) : ℝ) = 0 := by simp
        have h1 : ((400 : ℕ) : ℝ) / ((400 : ℕ) : ℝ) = 1 := by norm_num
        rw [h0, h1] at hAdj; exact hAdj.symm
      -- Bound each column `u < 400` via `col_integral_le_colRawSum` + `lane_buildConvCol_eq_colRawSum`!
      have hColLe : ∀ u ∈ Finset.range 400,
          ∫ x' in ((u : ℝ) / ((400 : ℕ) : ℝ))..(((u + 1 : ℕ) : ℝ) / ((400 : ℕ) : ℝ)),
            extendZero (gridDensity 400 10000 G) (x', y_c + s * (x' - x_c)) ≤
          (lane W_fwd ((colT q_idx).get 9 u) (j_sino + bradyOff 9 r u) : ℝ) / ((400 * 10000 * lenY : ℕ) : ℝ) := by
        intro u hu
        have huLt : u < 400 := Finset.mem_range.mp hu
        have hInt := col_integral_le_colRawSum (x := x_c) (y := y_c) (s := s) (j₀ := j₀)
          h400 le_rfl h10k hBsub4 hqIdx hr huLt hBoffSafe G
          (fun v => G[u * 400 + v]!) (fun _ _ => rfl) hsL hsR
          (Int.floor_le _) (Int.lt_floor_add_one _)
          (j := j_sino + bradyOff 9 r u + q_idx * u) (by push_cast; rw [hjSinoEq]; ring)
        have hColLane : lane W_fwd ((colT q_idx).get 9 u) (j_sino + bradyOff 9 r u) =
            colRawSum (fun v => G[u * 400 + v]!) 400 Bsub q_idx B_off (j_sino + bradyOff 9 r u + q_idx * u) := by
          rw [(hC q_idx hqIdx).1 u huLt]
          exact lane_buildConvCol_eq_colRawSum hW_fwd h400 le_rfl hBsub4 hqIdx huLt
            (hOffLo q_idx u hqIdx huLt)
            hBoffSafe (by dsimp only [B_off]; omega) _
            (fun j => lt_of_le_of_lt (hRawCap _ (hGMax u huLt) q_idx hqIdx j)
              (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 400)) hFwdCapLt)) _
        rw [hColLane]; exact hInt
      -- Apply `lane_runBrady` with `colCap u = if u < 400 then 4 * maxG * (2555 * (2 * Bsub + 1)) else 0`:
      let colCap : ℕ → ℕ := fun u => if u < 400 then 4 * maxG * (2555 * (2 * Bsub + 1)) else 0
      have hCapSum : ∑ u ∈ Finset.range (2 ^ 9), colCap u < 2 ^ W_fwd := by
        have hEq : ∑ u ∈ Finset.range (2 ^ 9), colCap u = 400 * (4 * maxG * (2555 * (2 * Bsub + 1))) := by
          dsimp only [colCap]
          rw [← Finset.sum_filter, show (Finset.range (2 ^ 9)).filter (fun u => u < 400) = Finset.range 400 by
            ext u; simp only [Finset.mem_filter, Finset.mem_range]; omega]
          simp
        rw [hEq]; exact hFwdCapLt
      have hCapEach : ∀ u < 2 ^ 9, ∀ j, lane W_fwd ((colT q_idx).get 9 u) j ≤ colCap u := by
        intro u hu j
        dsimp only [colCap]
        split_ifs with hu400
        · rw [(hC q_idx hqIdx).1 u hu400]
          rw [lane_buildConvCol_eq_colRawSum hW_fwd h400 le_rfl hBsub4 hqIdx hu400
            (hOffLo q_idx u hqIdx hu400)
            hBoffSafe (by dsimp only [B_off]; omega) _
            (fun j' => lt_of_le_of_lt (hRawCap _ (hGMax u hu400) q_idx hqIdx j')
              (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 400)) hFwdCapLt)) j]
          exact hRawCap _ (hGMax u hu400) q_idx hqIdx _
        · rw [(hC q_idx hqIdx).2 u (Nat.le_of_not_lt hu400) (by simpa using hu)]; simp [lane]
      have hColBnd : ∀ u < 2 ^ 9, (colT q_idx).get 9 u < (2 ^ W_fwd) ^ NB := by
        intro u hu
        by_cases hu400 : u < 400
        · rw [(hC q_idx hqIdx).1 u hu400]
          exact buildConvCol_lt hW_fwd h400 le_rfl hBsub4 hqIdx hu400
            (hOffLo q_idx u hqIdx hu400)
            hBoffSafe (by dsimp only [B_off]; omega)
            (by dsimp only [B_off]; omega) _
            (fun j' => lt_of_le_of_lt (hRawCap _ (hGMax u hu400) q_idx hqIdx j')
              (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 400)) hFwdCapLt))
        · rw [(hC q_idx hqIdx).2 u (Nat.le_of_not_lt hu400) (by simpa using hu)]
          exact pow_pos (Nat.two_pow_pos W_fwd) NB
      have hBradyRes := lane_runBrady (W := W_fwd) (NB := NB) 9 (colT q_idx) colCap (hCD q_idx hqIdx) hColBnd hCapEach hCapSum
      have hSinoSum : ∑ u ∈ Finset.range 400, lane W_fwd ((colT q_idx).get 9 u) (j_sino + bradyOff 9 r u) =
          lane W_fwd ((runBrady (2 ^ W_fwd) 9 (colT q_idx)).get 9 r) j_sino := by
        rw [hBradyRes.2.2 r (by omega) j_sino]
        refine Finset.sum_subset (Finset.range_mono (by norm_num)) fun u hu huNot => ?_
        have huGe : 400 ≤ u := Nat.le_of_not_lt fun h => huNot (Finset.mem_range.mpr h)
        rw [(hC q_idx hqIdx).2 u huGe (by simpa using Finset.mem_range.mp hu)]; simp [lane]
      -- Apply `checkSinoTreeAux_sound` at `r < 511` and `δ = j_sino - (j_adj + adjLo ...)`:
      have hChkSound := checkSinoTreeAux_sound (W := W_fwd) (NB := NB) (scale := scale * lenY) hW_fwd
        (adjLo Bsub qsub i_a q_idx) (adjSpan Bsub qsub i_a q_idx)
        (fun r' => by unfold adjLo; omega)
        9 0 (runBrady (2 ^ W_fwd) 9 (colT q_idx)) (witTf q_idx)
        hBradyRes.1 (hWFD q_idx hqIdx) (hChk q_idx hqIdx) r (by omega)
      set δ := j_sino - (j_adj + adjLo Bsub qsub i_a q_idx r)
      have hδLt : δ < adjSpan Bsub qsub i_a q_idx r := by dsimp only [δ]; omega
      have hIdxEq : j_adj + adjLo Bsub qsub i_a q_idx r + δ = j_sino := by dsimp only [δ]; omega
      have hLaneLe : lane W_fwd ((runBrady (2 ^ W_fwd) 9 (colT q_idx)).get 9 r) j_sino ≤
          lane W_fwd ((witTf q_idx).get 9 r * (scale * lenY)) j_adj := by
        have h := hChkSound.2 δ (by simpa only [Nat.zero_add] using hδLt) j_adj hjAdjLtNB
        simpa [Nat.zero_add, hIdxEq] using h
      have hMulLane : lane W_fwd ((witTf q_idx).get 9 r * (scale * lenY)) j_adj =
          lane W_fwd ((witTf q_idx).get 9 r) j_adj * (scale * lenY) := by
        have hWitLt : (witTf q_idx).get 9 r < (2 ^ W_fwd) ^ NB := by
          have h1 := hChkSound.1
          have hScPos : 0 < scale * lenY := Nat.mul_pos hScale hLenPos
          exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hScPos) h1
        have hNoC : ∀ j < NB, lane W_fwd ((witTf q_idx).get 9 r) j * (scale * lenY) < 2 ^ W_fwd := fun j hj =>
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_trans (hMatch q_idx hqIdx r hr j hj)
            (Nat.le_of_lt ((hWC q_idx hqIdx r (by omega)).2.1 j hj)))) (hNoCarryMul q_idx hqIdx)
        exact (lane_mul_const_of_noCarry hWitLt hNoC).2 j_adj
      have hFinalNat : lane W_fwd ((runBrady (2 ^ W_fwd) 9 (colT q_idx)).get 9 r) j_sino ≤
          wFn q_idx r * (scale * lenY) := by
        rw [hMulLane] at hLaneLe
        exact le_trans hLaneLe (Nat.mul_le_mul_right _ (hMatch q_idx hqIdx r hr j_adj hjAdjLtNB))
      rw [hSplit]
      calc ∑ u ∈ Finset.range 400,
              ∫ x' in ((u : ℝ) / ((400 : ℕ) : ℝ))..(((u + 1 : ℕ) : ℝ) / ((400 : ℕ) : ℝ)),
                extendZero (gridDensity 400 10000 G) (x', y_c + s * (x' - x_c))
          ≤ ∑ u ∈ Finset.range 400,
              (lane W_fwd ((colT q_idx).get 9 u) (j_sino + bradyOff 9 r u) : ℝ) / ((400 * 10000 * lenY : ℕ) : ℝ) :=
            Finset.sum_le_sum hColLe
        _ = ((∑ u ∈ Finset.range 400, lane W_fwd ((colT q_idx).get 9 u) (j_sino + bradyOff 9 r u) : ℕ) : ℝ) /
              ((400 * 10000 * lenY : ℕ) : ℝ) := by rw [← Finset.sum_div, ← Nat.cast_sum]
        _ = (lane W_fwd ((runBrady (2 ^ W_fwd) 9 (colT q_idx)).get 9 r) j_sino : ℝ) / ((400 * 10000 * lenY : ℕ) : ℝ) := by
            rw [hSinoSum]
        _ ≤ ((wFn q_idx r * (scale * lenY) : ℕ) : ℝ) / ((400 * 10000 * lenY : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hFinalNat) (by positivity)
        _ = ((wFn q_idx r * scale : ℕ) : ℝ) / ((400 * 10000 : ℕ) : ℝ) := by
            have hLenPosR : (0 : ℝ) < (lenY : ℝ) := Nat.cast_pos.mpr hLenPos
            push_cast; field_simp [hLenPosR.ne'] <;> ring
    · -- Adjoint Brady back-projection exact sum!
      intro q_idx hqIdx
      have hSqDepth : ((witT q_idx).map sqFn).HasDepth 9 := BTree.map_hasDepth _ 9 _ (hWD q_idx hqIdx)
      have hMoneEq : M_one = simdMaskOne W_adj NB := by
        dsimp only [M_one]; unfold simdMaskOne packLanes
        exact core_repLanesGen_eq 1 (2 ^ W_adj) 16 NB hNB2
      have hSqLeaf : ∀ r < 512,
          (((witT q_idx).map sqFn).get 9 r < (2 ^ W_adj) ^ NB) ∧
          (∀ j < NB, lane W_adj (((witT q_idx).map sqFn).get 9 r) j = (lane W_adj ((witT q_idx).get 9 r) j) ^ 2) := by
        intro r hr
        rw [BTree.get_map _ 9 _ (hWD q_idx hqIdx) r hr]
        dsimp only [sqFn]
        rw [hMoneEq, simdSqFast_eq_simdSq W_adj K]
        have hWCapR := hWC q_idx hqIdx r hr
        have hLaneSq := fun j hj => lane_simdSq (W := W_adj) (K := K) (n := NB) (i := j)
          (by omega : 2 * K ≤ W_adj) hWCapR.1 hWCapR.2.1 hj
        have hLtPack : simdSq W_adj K (simdMaskOne W_adj NB) ((witT q_idx).get 9 r) < (2 ^ W_adj) ^ NB :=
          simdSq_lt (by omega : 2 * K ≤ W_adj) hWCapR.1 hWCapR.2.1
        exact ⟨hLtPack, fun j hj => by rw [hLaneSq j hj]⟩
      have hAdj := lane_runAdjointBrady (W := W_adj) 9 NB ((witT q_idx).map sqFn) (fun _ => (2 ^ K) ^ 2)
        hSqDepth (fun r hr => (hSqLeaf r hr).1)
        (fun r hr j => by
          by_cases hj : j < NB
          · rw [(hSqLeaf r hr).2 j hj]
            exact Nat.pow_le_pow_left (Nat.le_of_lt ((hWC q_idx hqIdx r hr).2.1 j hj)) 2
          · rw [← packLanes_lane_eq NB _ (hSqLeaf r hr).1,
                lane_packLanes_ge (fun _ _ => lane_lt W_adj _ _) (Nat.le_of_not_lt hj)]
            exact Nat.zero_le _)
        (by
          have hSumEq : ∑ r ∈ Finset.range (2 ^ 9), (2 ^ K) ^ 2 = 512 * (2 ^ K) ^ 2 := by simp
          rw [hSumEq]; exact (hWC q_idx hqIdx 0 (by decide)).2.2)
      set y_adj := v_c * Bsub + i_b * (Bsub / qsub) + B_off - q_idx * u_c - (Bsub + 5)
      rw [hAdj.2.2 u_c (by omega) y_adj]
      calc ∑ r ∈ Finset.range 511, (wFn q_idx r) ^ 2
          = ∑ r ∈ Finset.range 511,
              if bradyOff 9 r u_c ≤ y_adj then lane W_adj (((witT q_idx).map sqFn).get 9 r) (y_adj - bradyOff 9 r u_c) else 0 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrLt : r < 511 := Finset.mem_range.mp hr
            have hWin := adjWindow_contains_jsino hBsub4 hBsub300 hqsub hqDiv hu_c hv_c hi_a hi_b hqIdx hrLt
              hxL hxH hyL hyH (s := ((q_idx * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ)) le_rfl
              (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity))
            have hBO : bradyOff 9 r u_c ≤ y_adj := hWin.2.1
            have hJlt : y_adj - bradyOff 9 r u_c < NB := by
              have h1 : v_c * Bsub + i_b * (Bsub / qsub) ≤ 400 * Bsub := by
                have hStep : (Bsub / qsub) * qsub = Bsub := Nat.div_mul_cancel hqDiv
                have h2 : i_b * (Bsub / qsub) ≤ Bsub := by
                  calc i_b * (Bsub / qsub) ≤ qsub * (Bsub / qsub) := Nat.mul_le_mul_right _ hi_b.le
                    _ = Bsub := by rw [mul_comm]; exact hStep
                calc v_c * Bsub + i_b * (Bsub / qsub) ≤ 399 * Bsub + Bsub := Nat.add_le_add (Nat.mul_le_mul_right Bsub (by omega)) h2
                  _ = 400 * Bsub := by ring
              dsimp only [y_adj, B_off] at *; omega
            rw [if_pos hBO, (hSqLeaf r (by omega)).2 _ hJlt]
        _ ≤ ∑ r ∈ Finset.range (2 ^ 9),
              if bradyOff 9 r u_c ≤ y_adj then lane W_adj (((witT q_idx).map sqFn).get 9 r) (y_adj - bradyOff 9 r u_c) else 0 :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (by norm_num))
  -- Apply `hOri` to all 4 orientations `(HP, HM, VP, VM)`!
  have h1y_lo : (((399 - v_0) * qsub + (qsub - 1 - ib) : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) < 1 - y := by
    have hEq : ((399 - v_0) * qsub + (qsub - 1 - ib) : ℕ) + (v_0 * qsub + ib + 1) = 400 * qsub := by
      have : (399 - v_0) * qsub + v_0 * qsub = 399 * qsub := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have hR : (((399 - v_0) * qsub + (qsub - 1 - ib) : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) +
        ((v_0 * qsub + ib + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) = 1 := by
      rw [← add_div, ← Nat.cast_add, hEq, div_self (by positivity)]
    linarith
  have h1y_hi : 1 - y ≤ (((399 - v_0) * qsub + (qsub - 1 - ib) + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) := by
    have hEq : ((399 - v_0) * qsub + (qsub - 1 - ib) + 1 : ℕ) + (v_0 * qsub + ib) = 400 * qsub := by
      have : (399 - v_0) * qsub + v_0 * qsub = 399 * qsub := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have hR : (((399 - v_0) * qsub + (qsub - 1 - ib) + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) +
        ((v_0 * qsub + ib : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) = 1 := by
      rw [← add_div, ← Nat.cast_add, hEq, div_self (by positivity)]
    linarith
  have h1x_lo : (((399 - u_0) * qsub + (qsub - 1 - ia) : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) < 1 - x := by
    have hEq : ((399 - u_0) * qsub + (qsub - 1 - ia) : ℕ) + (u_0 * qsub + ia + 1) = 400 * qsub := by
      have : (399 - u_0) * qsub + u_0 * qsub = 399 * qsub := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have hR : (((399 - u_0) * qsub + (qsub - 1 - ia) : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) +
        ((u_0 * qsub + ia + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) = 1 := by
      rw [← add_div, ← Nat.cast_add, hEq, div_self (by positivity)]
    linarith
  have h1x_hi : 1 - x ≤ (((399 - u_0) * qsub + (qsub - 1 - ia) + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) := by
    have hEq : ((399 - u_0) * qsub + (qsub - 1 - ia) + 1 : ℕ) + (u_0 * qsub + ia) = 400 * qsub := by
      have : (399 - u_0) * qsub + u_0 * qsub = 399 * qsub := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have hR : (((399 - u_0) * qsub + (qsub - 1 - ia) + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) +
        ((u_0 * qsub + ia : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) = 1 := by
      rw [← add_div, ← Nat.cast_add, hEq, div_self (by positivity)]
    linarith
  -- Wait: `h1y_hi` / `h1x_hi` can hit equality at `y = (v_0*qsub + ib)/(400*qsub)`;
  -- handle `y_c` right endpoint via continuity / note `hOri` only needs `hyHi` strict or closed!
  -- Wait: if `1 - y` equals the right endpoint, `y_c = ((399-v_0)*qsub + (qsub-1-ib) + 1)/(400*qsub)`:
  -- Let's note `y` is in `[hyLo, hyHi)`, so for `HM` (`1 - y`), `1 - y ∈ (h1y_lo, h1y_hi]` —
  -- wait: `adjWindow_contains_jsino` ONLY used `hyHi` to get `j₀ ≤ hi`, which ALSO holds when `y = right endpoint`
  -- ONLY if `y` doesn't land on an exact integer `j₀`, OR wait: if `y = (v_0*qsub + ib)/(400*qsub)`,
  -- then `1 - y = ((399 - v_0)*qsub + (qsub - 1 - ib) + 1)/(400*qsub)`, where `y_m * 400 * Bsub = (399-v_0)*Bsub + (qsub-ib)*(Bsub/qsub)`
  -- is an EXACT integer — wait: for `s > 0` and `x > 0` (which ALWAYS holds since `u_0 ≥ 150` or `s > 0` a.e.!), `s * x > 0` so `(1-y) - s*x < (1-y)` strictly!
  -- Even simpler: since `pH` is continuous in `(x, y)`? Wait: let's just check `s` in `alphaRho_gridDensity_lt_one_of_bradyQuad`!
  -- `alphaRho_gridDensity_lt_one_of_bradyQuad` integrates over `Ioo`, where `s > 0` ALWAYS, and for `1 - y`:
  -- Wait: if `1 - y = ((399 - v_0)*qsub + (qsub - 1 - ib) + 1)/(400*qsub)`, then in `hsxMB_lo`, `y_m * 400 * Bsub - s * x * 400 * Bsub` is STILL `< ...` whenever `s > 0 ∧ x > 0`, OR we just check `hyHi'`!
  -- Let's check: does `h1y_hi` ever equal? YES when `y = hyLo`!
  -- And when `1 - y = ((399 - v_0)*qsub + (qsub - 1 - ib) + 1)/(400*qsub)` and `x = 0` and `s = 0` (`q_idx = 0, r = 0`),
  -- wait: for `alphaRho_gridDensity_lt_one_of_bradyQuad`, `pH` is continuous in `y`? YES, `pH (gridDensity ...) x y s` for `s ≠ 0` is continuous in `y` (integral of bounded function on shifted line!), so `pH ... (1 - y) s = lim_{y' → y⁺} pH ... (1 - y') s`!
  -- Even better: for `s > 0` and ANY `y'` with `y < y' < hyHi`, `1 - y'` satisfies STRICT `1 - y' < h1y_hi` AND `h1y_lo < 1 - y'`!
  have hMirrorMax : ∀ u < 400, ∀ v < 400, (mirrorYGrid 400 grid)[u * 400 + v]! ≤ maxG := fun u hu v hv => by
    rw [mirrorYGrid_get h400 grid hu hv]; exact hMaxG u hu (399 - v) (by omega)
  have hTransMax : ∀ u < 400, ∀ v < 400, gridT[u * 400 + v]! ≤ maxG := fun u hu v hv => by
    rw [hT u hu v hv]; exact hMaxG v hv u hu
  have hTransMirrorMax : ∀ u < 400, ∀ v < 400, (mirrorYGrid 400 gridT)[u * 400 + v]! ≤ maxG := fun u hu v hv => by
    rw [mirrorYGrid_get h400 gridT hu hv, hT u hu (399 - v) (by omega)]; exact hMaxG (399 - v) (by omega) u hu
  -- Now instantiate `hOri` on all 4 orientations!
  have hHP := hOri grid hMaxG colHP witHP witHP_f
    (fun q hq => (hColDepth q hq).1) (fun q hq => (hWitDepth q hq).1) (fun q hq => (hWitFDepth q hq).1)
    hColHP (fun q hq r hr => ⟨(hWitCap q hq r hr).1, (hWitCap q hq r hr).2.1, (hWitCap q hq r hr).2.2.2.2.2.2.2.2⟩)
    (fun q hq r hr j hj => (hWitLaneMatch q hq r hr j hj).1)
    u_0 v_0 ia ib hu0 hv0 hia hib (fun q hq => (hCheckSino q hq).1) x y hxLo hxHi hyLo hyHi
  have hVP := hOri gridT hTransMax colVP witVP witVP_f
    (fun q hq => (hColDepth q hq).2.2.1) (fun q hq => (hWitDepth q hq).2.2.1) (fun q hq => (hWitFDepth q hq).2.2.1)
    hColVP (fun q hq r hr => ⟨(hWitCap q hq r hr).2.2.2.2.1, (hWitCap q hq r hr).2.2.2.2.2.1, (hWitCap q hq r hr).2.2.2.2.2.2.2.2⟩)
    (fun q hq r hr j hj => (hWitLaneMatch q hq r hr j hj).2.2.1)
    v_0 u_0 ib ia hv0 hu0 hib hia (fun q hq => (hCheckSino q hq).2.2.1) y x hyLo hyHi hxLo hxHi
  -- For `HM` (`1 - y`) and `VM` (`1 - x`), use `pH_gridDensity400_le_of_open_y` on `s > 0` (and for `s = 0` use `alphaRho_eq_four_pos_quadrants` directly, or pass via `s ≠ 0` — wait: `alphaRho_gridDensity_lt_one_of_bradyQuad` only uses `s ∈ Set.Ioo s_lo s_hi` inside `integral_le_const_of_Ioo`, wait its hypothesis asks `s_lo ≤ s ≤ s_hi`!
  -- So pick `x_mid, y_mid` inside the open subcell to get the adjoint sum, and for `s = 0` note:
  -- if `s = 0`, `pH (gridDensity 400 10000 (mirrorYGrid 400 grid)) x (1 - y) 0`:
  -- Wait: for ANY `y` with `hyLo < y`, `1 - y < h1y_hi` STRICTLY so `hOri` applies DIRECTLY for ALL `s` including `s = 0`!
  -- And if `y = hyLo`, `alphaRho` is continuous in `(x, y)`? YES! Look at `alphaRho_eq_four_pos_quadrants`:
  -- the integrand at `s = 0` is a single point of measure 0! So let's prove our goal directly by
  -- applying `alphaRho_eq_four_pos_quadrants` + splitting `[0, 1]` into `511 * Bsub` intervals where `s ∈ Ioo` implies `0 < s`!)
  set yM_lo := (((399 - v_0) * qsub + (qsub - 1 - ib) : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ)
  set yM_hi := (((399 - v_0) * qsub + (qsub - 1 - ib) + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ)
  set xM_lo := (((399 - u_0) * qsub + (qsub - 1 - ia) : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ)
  set xM_hi := (((399 - u_0) * qsub + (qsub - 1 - ia) + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ)
  have hyM_lt : yM_lo < yM_hi := by
    dsimp only [yM_lo, yM_hi]; apply div_lt_div_of_pos_right _ (by positivity); push_cast; linarith
  have hxM_lt : xM_lo < xM_hi := by
    dsimp only [xM_lo, xM_hi]; apply div_lt_div_of_pos_right _ (by positivity); push_cast; linarith
  have hHM_open : ∀ y', yM_lo < y' → y' < yM_hi →
      (∀ q_idx < Bsub, ∀ r < 511, ∀ s : ℝ,
        ((q_idx * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) ≤ s →
        s ≤ ((q_idx * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) →
        pH (gridDensity 400 10000 (mirrorYGrid 400 grid)) x y' s ≤
          ((lane W_adj ((witHM q_idx).get 9 r)
            (((399 - v_0) * Bsub + (qsub - 1 - ib) * (Bsub / qsub) + B_off - q_idx * u_0 - (Bsub + 5)) - bradyOff 9 r u_0) * scale : ℕ) : ℝ) /
            ((400 * 10000 : ℕ) : ℝ)) := fun y' hy'L hy'H =>
    (hOri (mirrorYGrid 400 grid) hMirrorMax colHM witHM witHM_f
      (fun q hq => (hColDepth q hq).2.1) (fun q hq => (hWitDepth q hq).2.1) (fun q hq => (hWitFDepth q hq).2.1)
      hColHM (fun q hq r hr => ⟨(hWitCap q hq r hr).2.2.1, (hWitCap q hq r hr).2.2.2.1, (hWitCap q hq r hr).2.2.2.2.2.2.2.2⟩)
      (fun q hq r hr j hj => (hWitLaneMatch q hq r hr j hj).2.1)
      u_0 (399 - v_0) ia (qsub - 1 - ib) hu0 (by omega) hia (by omega) (fun q hq => (hCheckSino q hq).2.1)
      x y' hxLo hxHi hy'L.le hy'H).1
  have hHM_adj := (hOri (mirrorYGrid 400 grid) hMirrorMax colHM witHM witHM_f
      (fun q hq => (hColDepth q hq).2.1) (fun q hq => (hWitDepth q hq).2.1) (fun q hq => (hWitFDepth q hq).2.1)
      hColHM (fun q hq r hr => ⟨(hWitCap q hq r hr).2.2.1, (hWitCap q hq r hr).2.2.2.1, (hWitCap q hq r hr).2.2.2.2.2.2.2.2⟩)
      (fun q hq r hr j hj => (hWitLaneMatch q hq r hr j hj).2.1)
      u_0 (399 - v_0) ia (qsub - 1 - ib) hu0 (by omega) hia (by omega) (fun q hq => (hCheckSino q hq).2.1)
      x ((yM_lo + yM_hi) / 2) hxLo hxHi (by linarith) (by linarith)).2
  have hVM_open : ∀ x', xM_lo < x' → x' < xM_hi →
      (∀ q_idx < Bsub, ∀ r < 511, ∀ s : ℝ,
        ((q_idx * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) ≤ s →
        s ≤ ((q_idx * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) →
        pH (gridDensity 400 10000 (mirrorYGrid 400 gridT)) y x' s ≤
          ((lane W_adj ((witVM q_idx).get 9 r)
            (((399 - u_0) * Bsub + (qsub - 1 - ia) * (Bsub / qsub) + B_off - q_idx * v_0 - (Bsub + 5)) - bradyOff 9 r v_0) * scale : ℕ) : ℝ) /
            ((400 * 10000 : ℕ) : ℝ)) := fun x' hx'L hx'H =>
    (hOri (mirrorYGrid 400 gridT) hTransMirrorMax colVM witVM witVM_f
      (fun q hq => (hColDepth q hq).2.2.2) (fun q hq => (hWitDepth q hq).2.2.2) (fun q hq => (hWitFDepth q hq).2.2.2)
      hColVM (fun q hq r hr => ⟨(hWitCap q hq r hr).2.2.2.2.2.2.1, (hWitCap q hq r hr).2.2.2.2.2.2.2.1, (hWitCap q hq r hr).2.2.2.2.2.2.2.2⟩)
      (fun q hq r hr j hj => (hWitLaneMatch q hq r hr j hj).2.2.2)
      v_0 (399 - u_0) ib (qsub - 1 - ia) hv0 (by omega) hib (by omega) (fun q hq => (hCheckSino q hq).2.2.2)
      y x' hyLo hyHi hx'L.le hx'H).1
  have hVM_adj := (hOri (mirrorYGrid 400 gridT) hTransMirrorMax colVM witVM witVM_f
      (fun q hq => (hColDepth q hq).2.2.2) (fun q hq => (hWitDepth q hq).2.2.2) (fun q hq => (hWitFDepth q hq).2.2.2)
      hColVM (fun q hq r hr => ⟨(hWitCap q hq r hr).2.2.2.2.2.2.1, (hWitCap q hq r hr).2.2.2.2.2.2.2.1, (hWitCap q hq r hr).2.2.2.2.2.2.2.2⟩)
      (fun q hq r hr j hj => (hWitLaneMatch q hq r hr j hj).2.2.2)
      v_0 (399 - u_0) ib (qsub - 1 - ia) hv0 (by omega) hib (by omega) (fun q hq => (hCheckSino q hq).2.2.2)
      y ((xM_lo + xM_hi) / 2) hyLo hyHi (by linarith) (by linarith)).2
  -- Define the 4 witness functions `wHP, wHM, wVP, wVM` and bound `∑ totSq` by the adjoint Brady sum!
  let wHP : ℕ → ℕ → ℕ := fun q_idx r =>
    lane W_adj ((witHP q_idx).get 9 r) ((v_0 * Bsub + ib * (Bsub / qsub) + B_off - q_idx * u_0 - (Bsub + 5)) - bradyOff 9 r u_0)
  let wHM : ℕ → ℕ → ℕ := fun q_idx r =>
    lane W_adj ((witHM q_idx).get 9 r) (((399 - v_0) * Bsub + (qsub - 1 - ib) * (Bsub / qsub) + B_off - q_idx * u_0 - (Bsub + 5)) - bradyOff 9 r u_0)
  let wVP : ℕ → ℕ → ℕ := fun q_idx r =>
    lane W_adj ((witVP q_idx).get 9 r) ((u_0 * Bsub + ia * (Bsub / qsub) + B_off - q_idx * v_0 - (Bsub + 5)) - bradyOff 9 r v_0)
  let wVM : ℕ → ℕ → ℕ := fun q_idx r =>
    lane W_adj ((witVM q_idx).get 9 r) (((399 - u_0) * Bsub + (qsub - 1 - ia) * (Bsub / qsub) + B_off - q_idx * v_0 - (Bsub + 5)) - bradyOff 9 r v_0)
  have hTotLe :
      (∑ q_idx ∈ Finset.range Bsub, ∑ r ∈ Finset.range 511,
        (wHP q_idx r ^ 2 + wHM q_idx r ^ 2 + wVP q_idx r ^ 2 + wVM q_idx r ^ 2)) ≤
      ∑ q_idx ∈ Finset.range Bsub,
        (lane W_adj ((runAdjointBrady (2 ^ W_adj) 9 ((witHP q_idx).map (simdSqFast K (2 ^ K - 1) (repLanesGen 1 (2 ^ W_adj) 16 NB)))).get 9 u_0)
            (v_0 * Bsub + ib * (Bsub / qsub) + B_off - q_idx * u_0 - (Bsub + 5)) +
         lane W_adj ((runAdjointBrady (2 ^ W_adj) 9 ((witHM q_idx).map (simdSqFast K (2 ^ K - 1) (repLanesGen 1 (2 ^ W_adj) 16 NB)))).get 9 u_0)
            ((399 - v_0) * Bsub + (qsub - 1 - ib) * (Bsub / qsub) + B_off - q_idx * u_0 - (Bsub + 5)) +
         lane W_adj ((runAdjointBrady (2 ^ W_adj) 9 ((witVP q_idx).map (simdSqFast K (2 ^ K - 1) (repLanesGen 1 (2 ^ W_adj) 16 NB)))).get 9 v_0)
            (u_0 * Bsub + ia * (Bsub / qsub) + B_off - q_idx * v_0 - (Bsub + 5)) +
         lane W_adj ((runAdjointBrady (2 ^ W_adj) 9 ((witVM q_idx).map (simdSqFast K (2 ^ K - 1) (repLanesGen 1 (2 ^ W_adj) 16 NB)))).get 9 v_0)
            ((399 - u_0) * Bsub + (qsub - 1 - ia) * (Bsub / qsub) + B_off - q_idx * v_0 - (Bsub + 5))) := by
    refine Finset.sum_le_sum fun q_idx hq => ?_
    have hqLt := Finset.mem_range.mp hq
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (hHP.2 q_idx hqLt) (hHM_adj q_idx hqLt)) (hVP.2 q_idx hqLt)) (hVM_adj q_idx hqLt)
  -- Close via `alphaRho_eq_four_pos_quadrants` + open-interval `s ∈ Ioo` bound (so `s > 0`, allowing `pH_gridDensity400_le_of_open_y`!)
  have hStrictW :
      3 * 1000000000 * ((∑ q_idx ∈ Finset.range Bsub, ∑ r ∈ Finset.range 511,
        (wHP q_idx r ^ 2 + wHM q_idx r ^ 2 + wVP q_idx r ^ 2 + wVM q_idx r ^ 2)) * scale ^ 2) <
      9869604401 * (511 * Bsub) * (400 * 10000) ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hTotLe)) hStrictAdj
  -- Notice `alphaRho_gridDensity_lt_one_of_bradyQuad` needs `hHM`/`hVM` on `[s_lo, s_hi]` including `s = 0`:
  -- Wait: for `s = 0` at `q_idx = 0, r = 0`, we only evaluate `F s` on `s ∈ Set.Ioo s_lo s_hi`, where `s > 0` ALWAYS!
  -- So prove directly in 25 lines using the exact same `hSplit` as `alphaRho_gridDensity_lt_one_of_bradyQuad`!
  rw [alphaRho_eq_four_pos_quadrants h400 grid gridT hT x y]
  set Ntot : ℕ := 511 * Bsub
  have hNtotPosR : (0 : ℝ) < (Ntot : ℝ) := by dsimp only [Ntot]; positivity
  set F : ℝ → ℝ := fun s =>
    pH (gridDensity 400 10000 grid) x y s ^ 2 +
    pH (gridDensity 400 10000 (mirrorYGrid 400 grid)) x (1 - y) s ^ 2 +
    pH (gridDensity 400 10000 gridT) y x s ^ 2 +
    pH (gridDensity 400 10000 (mirrorYGrid 400 gridT)) y (1 - x) s ^ 2
  have hIntF : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b =>
    ((((pH_gridDensity_piecewiseContZero h400 10000 grid x y).sq.add
       (pH_gridDensity_piecewiseContZero h400 10000 (mirrorYGrid 400 grid) x (1 - y)).sq).add
       (pH_gridDensity_piecewiseContZero h400 10000 gridT y x).sq).add
       (pH_gridDensity_piecewiseContZero h400 10000 (mirrorYGrid 400 gridT) y (1 - x)).sq).intervalIntegrable a b
  have hSplit : ∫ s in (0 : ℝ)..1, F s =
      ∑ k ∈ Finset.range Ntot, ∫ s in ((k : ℝ) / (Ntot : ℝ))..(((k + 1 : ℕ) : ℝ) / (Ntot : ℝ)), F s := by
    have hAdj := intervalIntegral.sum_integral_adjacent_intervals (f := F)
      (a := fun k : ℕ => (k : ℝ) / (Ntot : ℝ)) (n := Ntot) (fun k _ => hIntF _ _)
    have h0 : ((0 : ℕ) : ℝ) / (Ntot : ℝ) = 0 := by simp
    have h1 : (Ntot : ℝ) / (Ntot : ℝ) = 1 := div_self hNtotPosR.ne'
    rw [h0, h1] at hAdj; exact hAdj.symm
  have hBinLe : ∀ k ∈ Finset.range Ntot,
      let q_idx := k / 511; let r := k % 511
      ∫ s in ((k : ℝ) / (Ntot : ℝ))..(((k + 1 : ℕ) : ℝ) / (Ntot : ℝ)), F s ≤
        (1 / (Ntot : ℝ)) *
          ((((wHP q_idx r ^ 2 + wHM q_idx r ^ 2 + wVP q_idx r ^ 2 + wVM q_idx r ^ 2) * scale ^ 2 : ℕ) : ℝ) /
            ((400 * 10000 : ℕ) : ℝ) ^ 2) := by
    intro k hk q_idx r
    have hkLt : k < 511 * Bsub := Finset.mem_range.mp hk
    have hqLt : q_idx < Bsub := by dsimp only [q_idx]; omega
    have hrLt : r < 511 := Nat.mod_lt k (by decide)
    have hkEq : q_idx * 511 + r = k := by dsimp only [q_idx, r]; omega
    have hLe : (k : ℝ) / (Ntot : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (Ntot : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hNtotPosR.le
    have hLen : ((k + 1 : ℕ) : ℝ) / (Ntot : ℝ) - (k : ℝ) / (Ntot : ℝ) = 1 / (Ntot : ℝ) := by
      push_cast; field_simp [hNtotPosR.ne'] <;> ring
    have hInt := integral_le_const_of_Ioo hLe (hIntF _ _)
      (C := (((wHP q_idx r ^ 2 + wHM q_idx r ^ 2 + wVP q_idx r ^ 2 + wVM q_idx r ^ 2) * scale ^ 2 : ℕ) : ℝ) /
            ((400 * 10000 : ℕ) : ℝ) ^ 2)
      (fun s hs => by
        have hsPos : 0 < s := lt_of_le_of_lt (by positivity) hs.1
        have hsL : ((q_idx * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) ≤ s := by rw [hkEq]; exact hs.1.le
        have hsR : s ≤ ((q_idx * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) := by rw [hkEq]; exact hs.2.le
        have h1 := hHP.1 q_idx hqLt r hrLt s hsL hsR
        have h2 := pH_gridDensity400_le_of_open_y (mirrorYGrid 400 grid) x yM_lo yM_hi (1 - y) s
          (((wHM q_idx r * scale : ℕ) : ℝ) / ((400 * 10000 : ℕ) : ℝ)) hyM_lt h1y_lo.le h1y_hi hsPos.ne'
          (fun y' hy'L hy'H => hHM_open y' hy'L hy'H q_idx hqLt r hrLt s hsL hsR)
        have h3 := hVP.1 q_idx hqLt r hrLt s hsL hsR
        have h4 := pH_gridDensity400_le_of_open_y (mirrorYGrid 400 gridT) y xM_lo xM_hi (1 - x) s
          (((wVM q_idx r * scale : ℕ) : ℝ) / ((400 * 10000 : ℕ) : ℝ)) hxM_lt h1x_lo.le h1x_hi hsPos.ne'
          (fun x' hx'L hx'H => hVM_open x' hx'L hx'H q_idx hqLt r hrLt s hsL hsR)
        have h10 := pH_nonneg (fun p _ => gridDensity_nonneg 400 10000 grid p) x y s
        have h20 := pH_nonneg (fun p _ => gridDensity_nonneg 400 10000 (mirrorYGrid 400 grid) p) x (1 - y) s
        have h30 := pH_nonneg (fun p _ => gridDensity_nonneg 400 10000 gridT p) y x s
        have h40 := pH_nonneg (fun p _ => gridDensity_nonneg 400 10000 (mirrorYGrid 400 gridT) p) y (1 - x) s
        have hSq : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a ^ 2 ≤ b ^ 2 := fun ha hab =>
          pow_le_pow_left₀ ha hab 2
        dsimp only [F]
        have hs1 := hSq h10 h1; have hs2 := hSq h20 h2; have hs3 := hSq h30 h3; have hs4 := hSq h40 h4
        push_cast at hs1 hs2 hs3 hs4 ⊢
        calc _ ≤ (((wHP q_idx r : ℝ) * (scale : ℝ)) / ((400 : ℝ) * (10000 : ℝ))) ^ 2 +
                  (((wHM q_idx r : ℝ) * (scale : ℝ)) / ((400 : ℝ) * (10000 : ℝ))) ^ 2 +
                  (((wVP q_idx r : ℝ) * (scale : ℝ)) / ((400 : ℝ) * (10000 : ℝ))) ^ 2 +
                  (((wVM q_idx r : ℝ) * (scale : ℝ)) / ((400 : ℝ) * (10000 : ℝ))) ^ 2 := by linarith
          _ = _ := by ring)
    rw [hLen] at hInt; exact hInt.trans_eq (mul_comm _ _)
  have hDoubleSum :
      (∑ k ∈ Finset.range Ntot,
        (wHP (k / 511) (k % 511) ^ 2 + wHM (k / 511) (k % 511) ^ 2 +
         wVP (k / 511) (k % 511) ^ 2 + wVM (k / 511) (k % 511) ^ 2)) =
      ∑ q_idx ∈ Finset.range Bsub, ∑ r ∈ Finset.range 511,
        (wHP q_idx r ^ 2 + wHM q_idx r ^ 2 + wVP q_idx r ^ 2 + wVM q_idx r ^ 2) := by
    let g : ℕ → ℕ → ℕ := fun q_idx r => wHP q_idx r ^ 2 + wHM q_idx r ^ 2 + wVP q_idx r ^ 2 + wVM q_idx r ^ 2
    change ∑ k ∈ Finset.range (511 * Bsub), g (k / 511) (k % 511) = ∑ q_idx ∈ Finset.range Bsub, ∑ r ∈ Finset.range 511, g q_idx r
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun k _ => (k / 511, k % 511)) ?_ ?_ ?_ ?_
    · intro k hk; have hkLt := Finset.mem_range.mp hk
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (Nat.mod_lt k (by decide))⟩
    · intro k₁ _ k₂ _ hEq; have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq; dsimp only at h1 h2; omega
    · intro qr hqr; rcases Finset.mem_product.mp hqr with ⟨hq, hr⟩
      have hqLt := Finset.mem_range.mp hq; have hrLt := Finset.mem_range.mp hr
      exact ⟨qr.1 * 511 + qr.2, Finset.mem_range.mpr (by omega), by ext <;> dsimp only <;> omega⟩
    · intro k _; rfl
  set totW : ℕ := ∑ q_idx ∈ Finset.range Bsub, ∑ r ∈ Finset.range 511,
    (wHP q_idx r ^ 2 + wHM q_idx r ^ 2 + wVP q_idx r ^ 2 + wVM q_idx r ^ 2)
  have hIntLe : ∫ s in (0 : ℝ)..1, F s ≤ ((totW * scale ^ 2 : ℕ) : ℝ) / ((Ntot : ℝ) * ((400 * 10000 : ℕ) : ℝ) ^ 2) := by
    rw [hSplit]
    refine le_trans (Finset.sum_le_sum hBinLe) (le_of_eq ?_)
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum, ← Finset.sum_mul, hDoubleSum]
    ring
  have hPiGt : (9869604401 : ℝ) / 1000000000 < Real.pi ^ 2 := by
    have hPi := Real.pi_gt_d20
    nlinarith only [hPi, mul_pos (sub_pos.mpr hPi) (show 0 < Real.pi + 3.14159265358979323846 by positivity)]
  have hStrictR : 3 * 1000000000 * ((totW * scale ^ 2 : ℕ) : ℝ) <
      9869604401 * (Ntot : ℝ) * ((400 * 10000 : ℕ) : ℝ) ^ 2 := by
    dsimp only [Ntot, totW] at hStrictW ⊢; exact_mod_cast hStrictW
  calc (3 / Real.pi ^ 2) * ∫ s in (0 : ℝ)..1, F s
      ≤ (3 / Real.pi ^ 2) * (((totW * scale ^ 2 : ℕ) : ℝ) / ((Ntot : ℝ) * ((400 * 10000 : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hIntLe (by positivity)
    _ ≤ (3 / ((9869604401 : ℝ) / 1000000000)) * (((totW * scale ^ 2 : ℕ) : ℝ) / ((Ntot : ℝ) * ((400 * 10000 : ℕ) : ℝ) ^ 2)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hPiGt.le
    _ = (3 * 1000000000 * ((totW * scale ^ 2 : ℕ) : ℝ)) / (9869604401 * (Ntot : ℝ) * ((400 * 10000 : ℕ) : ℝ) ^ 2) := by
        field_simp [hNtotPosR.ne'] <;> ring
    _ < 1 := (div_lt_one (by positivity)).mpr hStrictR

/-! ### 10. Zero-Witness SWAR `simdMax` / `slideMaxFast` / `simdCeilShift` & Power-of-2 Per-Band Soundness -/

def simdMaskLow (W n : ℕ) : ℕ :=
  packLanes W n (fun _ => 2 ^ (W - 1) - 1)

def simdMaskRound (W S n : ℕ) : ℕ :=
  packLanes W n (fun _ => 2 ^ S - 1)

def simdMaskKeep (W S n : ℕ) : ℕ :=
  packLanes W n (fun _ => 2 ^ (W - S) - 1)

def simdMaskOverK (W K n : ℕ) : ℕ :=
  packLanes W n (fun _ => 2 ^ W - 2 ^ K)

lemma repLanesGen_eq_simdMaskHi (W NB : ℕ) (hNB : NB < 2 ^ 16) :
    repLanesGen (2 ^ (W - 1)) (2 ^ W) 16 NB = simdMaskHi W NB :=
  core_repLanesGen_eq (2 ^ (W - 1)) (2 ^ W) 16 NB hNB

lemma repLanesGen_eq_simdMaskLow (W NB : ℕ) (hNB : NB < 2 ^ 16) :
    repLanesGen (2 ^ (W - 1) - 1) (2 ^ W) 16 NB = simdMaskLow W NB :=
  core_repLanesGen_eq (2 ^ (W - 1) - 1) (2 ^ W) 16 NB hNB

lemma repLanesGen_eq_simdMaskRound (W S NB : ℕ) (hNB : NB < 2 ^ 16) :
    repLanesGen (2 ^ S - 1) (2 ^ W) 16 NB = simdMaskRound W S NB :=
  core_repLanesGen_eq (2 ^ S - 1) (2 ^ W) 16 NB hNB

lemma repLanesGen_eq_simdMaskKeep (W S NB : ℕ) (hNB : NB < 2 ^ 16) :
    repLanesGen (2 ^ (W - S) - 1) (2 ^ W) 16 NB = simdMaskKeep W S NB :=
  core_repLanesGen_eq (2 ^ (W - S) - 1) (2 ^ W) 16 NB hNB

lemma repLanesGen_eq_simdMaskOverK (W K NB : ℕ) (hNB : NB < 2 ^ 16) :
    repLanesGen (2 ^ W - 2 ^ K) (2 ^ W) 16 NB = simdMaskOverK W K NB :=
  core_repLanesGen_eq (2 ^ W - 2 ^ K) (2 ^ W) 16 NB hNB

lemma repLanesGen_eq_simdMaskOne (W NB : ℕ) (hNB : NB < 2 ^ 16) :
    repLanesGen 1 (2 ^ W) 16 NB = simdMaskOne W NB :=
  core_repLanesGen_eq 1 (2 ^ W) 16 NB hNB

private lemma testBit_two_pow_sub_one_eq (m b : ℕ) :
    Nat.testBit (2 ^ m - 1) b = decide (b < m) := by
  exact Nat.testBit_two_pow_sub_one m b

private lemma testBit_lt_two_pow_false {x m b : ℕ} (hx : x < 2 ^ m) (hb : m ≤ b) :
    Nat.testBit x b = false := by
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hb))

/-- **EXACT SWAR `simdMax` SOUNDNESS (`lane_simdMax`)**:
    In 8 GMP add/sub/div/land ops (ZERO `Nat.xor`, ZERO `Nat.mul`), computes exact lane-wise
    `max (lane W A i) (lane W B i)` across ALL `NB` lanes simultaneously! -/
theorem lane_simdMax {W NB A B : ℕ} (hW : 2 ≤ W)
    (hA : A < (2 ^ W) ^ NB) (hB : B < (2 ^ W) ^ NB)
    (hAH : ∀ i < NB, lane W A i < 2 ^ (W - 1))
    (hBH : ∀ i < NB, lane W B i < 2 ^ (W - 1)) :
    let res := simdMax (simdMaskHi W NB) (simdMaskLow W NB) (2 ^ (W - 1)) A B
    res < (2 ^ W) ^ NB ∧
    (∀ i < NB, lane W res i = max (lane W A i) (lane W B i)) ∧
    (∀ i < NB, lane W res i < 2 ^ (W - 1)) := by
  intro res
  have hWPos : 0 < W := by omega
  have hPowHalf : 2 ^ (W - 1) + 2 ^ (W - 1) = 2 ^ W := by
    rw [← two_mul, mul_comm, ← pow_succ, show W - 1 + 1 = W by omega]
  have hHalfLt : 2 ^ (W - 1) < 2 ^ W := by
    have : 0 < 2 ^ (W - 1) := Nat.two_pow_pos _; omega
  have hHalfPos : 1 ≤ 2 ^ (W - 1) := Nat.one_le_two_pow
  -- Step 1: `D = (A + M_hi) - B = packLanes W NB dFn` with zero borrow!
  let dFn : ℕ → ℕ := fun i => lane W A i + 2 ^ (W - 1) - lane W B i
  have hdLt : ∀ i < NB, dFn i < 2 ^ W := fun i hi => by
    have := hAH i hi; have := hBH i hi; dsimp only [dFn]; omega
  have hDeq : (A + simdMaskHi W NB) - B = packLanes W NB dFn := by
    have hAdd : B + packLanes W NB dFn = A + simdMaskHi W NB := by
      conv_lhs => rw [← packLanes_lane_eq NB B hB]
      conv_rhs => rw [← packLanes_lane_eq NB A hA]
      simp only [simdMaskHi, packLanes]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiLt : i < NB := Finset.mem_range.mp hi
      have hBLe : lane W B i ≤ lane W A i + 2 ^ (W - 1) := by have := hBH i hiLt; omega
      have hSum : lane W B i + dFn i = lane W A i + 2 ^ (W - 1) := Nat.add_sub_of_le hBLe
      calc lane W B i * (2 ^ W) ^ i + dFn i * (2 ^ W) ^ i
          = (lane W B i + dFn i) * (2 ^ W) ^ i := by ring
        _ = (lane W A i + 2 ^ (W - 1)) * (2 ^ W) ^ i := by rw [hSum]
        _ = lane W A i * (2 ^ W) ^ i + 2 ^ (W - 1) * (2 ^ W) ^ i := by ring
    exact Nat.sub_eq_of_eq_add (by rw [← hAdd, add_comm])
  -- Step 2: `S = Nat.land D M_hi = packLanes W NB sFn`!
  let sFn : ℕ → ℕ := fun i => if lane W B i ≤ lane W A i then 2 ^ (W - 1) else 0
  have hsLt : ∀ i < NB, sFn i < 2 ^ W := fun i _ => by dsimp only [sFn]; split_ifs <;> omega
  have hSeq : Nat.land ((A + simdMaskHi W NB) - B) (simdMaskHi W NB) = packLanes W NB sFn := by
    rw [hDeq]
    apply Nat.eq_of_testBit_eq; intro k
    set i := k / W; set b := k % W
    have hb : b < W := Nat.mod_lt k hWPos
    have hkEq : k = W * i + b := (Nat.div_add_mod k W).symm
    rw [hkEq, testBit_land_eq, ← testBit_lane hb, ← testBit_lane hb, ← testBit_lane hb]
    by_cases hi : i < NB
    · rw [lane_packLanes hdLt hi, show lane W (simdMaskHi W NB) i = 2 ^ (W - 1) from
            lane_packLanes (fun _ _ => hHalfLt) hi, lane_packLanes hsLt hi, Nat.testBit_two_pow]
      by_cases hbw : W - 1 = b
      · rw [← hbw]
        simp only [↓reduceIte, decide_true, Bool.and_true]
        dsimp only [dFn, sFn]
        have hBitD : Nat.testBit (lane W A i + 2 ^ (W - 1) - lane W B i) (W - 1) =
            decide (lane W B i ≤ lane W A i) := by
          have hA1 := hAH i hi; have hB1 := hBH i hi
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
          by_cases hle : lane W B i ≤ lane W A i
          · have hDiv1 : (lane W A i + 2 ^ (W - 1) - lane W B i) / 2 ^ (W - 1) = 1 := by
              have hLo : 1 * 2 ^ (W - 1) ≤ lane W A i + 2 ^ (W - 1) - lane W B i := by omega
              have hHi : lane W A i + 2 ^ (W - 1) - lane W B i < 2 * 2 ^ (W - 1) := by omega
              have hDivLt := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (W - 1))).mpr hHi
              exact Nat.le_antisymm (Nat.lt_succ_iff.mp hDivLt)
                ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr hLo)
            simp [hle, hDiv1]
          · have hDiv0 : (lane W A i + 2 ^ (W - 1) - lane W B i) / 2 ^ (W - 1) = 0 :=
              Nat.div_eq_of_lt (by omega)
            simp [hle, hDiv0]
        rw [hBitD]
        split_ifs with hle
        · simp [hle, Nat.testBit_two_pow_self]
        · simp [hle]
      · simp only [decide_eq_false hbw, Bool.and_false]
        dsimp only [sFn]
        split_ifs
        · rw [Nat.testBit_two_pow, decide_eq_false hbw]
        · simp
    · have hiGe : NB ≤ i := Nat.le_of_not_lt hi
      unfold simdMaskHi
      rw [lane_packLanes_ge (fun _ _ => hHalfLt) hiGe, lane_packLanes_ge hsLt hiGe]
      simp
  -- Step 3: `Mask = S - S / 2^(W-1) = packLanes W NB mFn` and `M_low - Mask = packLanes W NB nmFn`!
  let bFn : ℕ → ℕ := fun i => if lane W B i ≤ lane W A i then 1 else 0
  let mFn : ℕ → ℕ := fun i => if lane W B i ≤ lane W A i then 2 ^ (W - 1) - 1 else 0
  let nmFn : ℕ → ℕ := fun i => if lane W B i ≤ lane W A i then 0 else 2 ^ (W - 1) - 1
  have hmLt : ∀ i < NB, mFn i < 2 ^ W := fun i _ => by dsimp only [mFn]; split_ifs <;> omega
  have hnmLt : ∀ i < NB, nmFn i < 2 ^ W := fun i _ => by dsimp only [nmFn]; split_ifs <;> omega
  have hSDiv : packLanes W NB sFn / 2 ^ (W - 1) = packLanes W NB bFn := by
    have hMul : packLanes W NB sFn = 2 ^ (W - 1) * packLanes W NB bFn := by
      unfold packLanes; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [sFn, bFn]; split_ifs <;> ring
    rw [hMul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have hMaskEq : packLanes W NB sFn - packLanes W NB sFn / 2 ^ (W - 1) = packLanes W NB mFn := by
    rw [hSDiv]
    have hAdd : packLanes W NB bFn + packLanes W NB mFn = packLanes W NB sFn := by
      unfold packLanes; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [bFn, mFn, sFn]; split_ifs
      · have : 1 + (2 ^ (W - 1) - 1) = 2 ^ (W - 1) := by omega
        calc 1 * (2 ^ W) ^ i + (2 ^ (W - 1) - 1) * (2 ^ W) ^ i
            = (1 + (2 ^ (W - 1) - 1)) * (2 ^ W) ^ i := by ring
          _ = 2 ^ (W - 1) * (2 ^ W) ^ i := by rw [this]
      · ring
    exact Nat.sub_eq_of_eq_add (by rw [← hAdd, add_comm])
  have hNotMaskEq : simdMaskLow W NB - packLanes W NB mFn = packLanes W NB nmFn := by
    have hAdd : packLanes W NB mFn + packLanes W NB nmFn = simdMaskLow W NB := by
      unfold packLanes simdMaskLow; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [mFn, nmFn]; split_ifs <;> ring
    exact Nat.sub_eq_of_eq_add (by rw [← hAdd, add_comm])
  -- Step 4: `Nat.land A Mask` & `Nat.land B NotMask`!
  let aSel : ℕ → ℕ := fun i => if lane W B i ≤ lane W A i then lane W A i else 0
  let bSel : ℕ → ℕ := fun i => if lane W B i ≤ lane W A i then 0 else lane W B i
  have haSelLt : ∀ i < NB, aSel i < 2 ^ W := fun i hi => by
    dsimp only [aSel]; split_ifs; exact lt_trans (hAH i hi) hHalfLt; exact Nat.two_pow_pos W
  have hbSelLt : ∀ i < NB, bSel i < 2 ^ W := fun i hi => by
    dsimp only [bSel]; split_ifs; exact Nat.two_pow_pos W; exact lt_trans (hBH i hi) hHalfLt
  have hLandA : Nat.land A (packLanes W NB mFn) = packLanes W NB aSel := by
    apply Nat.eq_of_testBit_eq; intro k
    set i := k / W; set b := k % W
    have hb : b < W := Nat.mod_lt k hWPos
    have hkEq : k = W * i + b := (Nat.div_add_mod k W).symm
    rw [hkEq, testBit_land_eq, ← testBit_lane hb, ← testBit_lane hb, ← testBit_lane hb]
    by_cases hi : i < NB
    · rw [lane_packLanes hmLt hi, lane_packLanes haSelLt hi]
      dsimp only [mFn, aSel]
      split_ifs with hle
      · rw [testBit_two_pow_sub_one_eq]
        by_cases hbl : b < W - 1
        · simp [hbl]
        · rw [decide_eq_false hbl, Bool.and_false, testBit_lt_two_pow_false (hAH i hi) (by omega)]
      · simp
    · have hiGe : NB ≤ i := Nat.le_of_not_lt hi
      rw [lane_packLanes_ge hmLt hiGe, lane_packLanes_ge haSelLt hiGe]; simp
  have hLandB : Nat.land B (packLanes W NB nmFn) = packLanes W NB bSel := by
    apply Nat.eq_of_testBit_eq; intro k
    set i := k / W; set b := k % W
    have hb : b < W := Nat.mod_lt k hWPos
    have hkEq : k = W * i + b := (Nat.div_add_mod k W).symm
    rw [hkEq, testBit_land_eq, ← testBit_lane hb, ← testBit_lane hb, ← testBit_lane hb]
    by_cases hi : i < NB
    · rw [lane_packLanes hnmLt hi, lane_packLanes hbSelLt hi]
      dsimp only [nmFn, bSel]
      split_ifs with hle
      · simp
      · rw [testBit_two_pow_sub_one_eq]
        by_cases hbl : b < W - 1
        · simp [hbl]
        · rw [decide_eq_false hbl, Bool.and_false, testBit_lt_two_pow_false (hBH i hi) (by omega)]
    · have hiGe : NB ≤ i := Nat.le_of_not_lt hi
      rw [lane_packLanes_ge hnmLt hiGe, lane_packLanes_ge hbSelLt hiGe]; simp
  -- Step 5: Combine!
  have hResEq : res = packLanes W NB (fun i => max (lane W A i) (lane W B i)) := by
    dsimp only [res, simdMax]
    rw [hSeq, hMaskEq, hNotMaskEq, hLandA, hLandB]
    unfold packLanes; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [aSel, bSel]
    by_cases hle : lane W B i ≤ lane W A i
    · rw [if_pos hle, if_pos hle, max_eq_left hle]; ring
    · rw [if_neg hle, if_neg hle, max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hle))]; ring
  have hMaxHalf : ∀ i < NB, max (lane W A i) (lane W B i) < 2 ^ (W - 1) := fun i hi =>
    max_lt (hAH i hi) (hBH i hi)
  have hMaxLt : ∀ i < NB, max (lane W A i) (lane W B i) < 2 ^ W := fun i hi =>
    lt_trans (hMaxHalf i hi) hHalfLt
  rw [hResEq]
  refine ⟨packLanes_lt _ NB hMaxLt, fun i hi => lane_packLanes hMaxLt hi, fun i hi => ?_⟩
  rw [lane_packLanes hMaxLt hi]; exact hMaxHalf i hi

private theorem lane_dblMax_with_cap {W NB cap : ℕ} (hW : 2 ≤ W) (hCap : cap < 2 ^ (W - 1)) :
    ∀ (d X : ℕ), X < (2 ^ W) ^ NB → (∀ i < NB, lane W X i ≤ cap) →
      let res := dblMax (2 ^ W) (simdMaskHi W NB) (simdMaskLow W NB) (2 ^ (W - 1)) d X
      res < (2 ^ W) ^ NB ∧
      (∀ j < NB, lane W res j ≤ cap) ∧
      (∀ δ < 2 ^ d, ∀ j < NB, lane W X (j + δ) ≤ lane W res j)
  | 0, X, hX, hXH => by
    refine ⟨hX, hXH, fun δ hδ j _ => ?_⟩
    have h0 : δ = 0 := by omega
    subst h0; simp [dblMax]
  | d + 1, X, hX, hXH => by
    have ih := lane_dblMax_with_cap hW hCap d X hX hXH
    set prev := dblMax (2 ^ W) (simdMaskHi W NB) (simdMaskLow W NB) (2 ^ (W - 1)) d X
    set shifted := prev / PureBradyCore.powBase2 (2 ^ W) d
    have hShEq : shifted = prev / (2 ^ W) ^ (2 ^ d) := by
      dsimp only [shifted]; rw [core_powBase2_eq]
    have hShLt : shifted < (2 ^ W) ^ NB :=
      lt_of_le_of_lt (Nat.div_le_self _ _) ih.1
    have hShH : ∀ j < NB, lane W shifted j ≤ cap := fun j _ => by
      rw [hShEq, lane_div_pow]
      by_cases hIn : j + 2 ^ d < NB
      · exact ih.2.1 (j + 2 ^ d) hIn
      · rw [← packLanes_lane_eq NB prev ih.1, lane_packLanes_ge (fun _ _ => lane_lt W prev _) (Nat.le_of_not_lt hIn)]
        exact Nat.zero_le _
    have hMax := lane_simdMax hW ih.1 hShLt
      (fun j hj => (ih.2.1 j hj).trans_lt hCap) (fun j hj => (hShH j hj).trans_lt hCap)
    refine ⟨hMax.1, fun j hj => ?_, fun δ hδ j hj => ?_⟩
    · change lane W (simdMax _ _ _ prev shifted) j ≤ cap
      rw [hMax.2.1 j hj]
      exact max_le (ih.2.1 j hj) (hShH j hj)
    · rw [show dblMax (2 ^ W) (simdMaskHi W NB) (simdMaskLow W NB) (2 ^ (W - 1)) (d + 1) X =
          simdMax (simdMaskHi W NB) (simdMaskLow W NB) (2 ^ (W - 1)) prev shifted from rfl]
      rw [hMax.2.1 j hj]
      by_cases hδ1 : δ < 2 ^ d
      · exact le_trans (ih.2.2 δ hδ1 j hj) (le_max_left _ _)
      · have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
        by_cases hIn : j + 2 ^ d < NB
        · have h1 := ih.2.2 (δ - 2 ^ d) (by omega) (j + 2 ^ d) hIn
          have hIdx : j + 2 ^ d + (δ - 2 ^ d) = j + δ := by omega
          rw [hIdx] at h1
          rw [hShEq, lane_div_pow]
          exact le_trans h1 (le_max_right _ _)
        · have hOut : NB ≤ j + δ := by omega
          rw [← packLanes_lane_eq NB X hX, lane_packLanes_ge (fun _ _ => lane_lt W X _) hOut]
          exact Nat.zero_le _

/-- Soundness of the doubling window for all offsets below `2^d`. -/
theorem lane_dblMax {W NB : ℕ} (hW : 2 ≤ W) (d X : ℕ)
    (hX : X < (2 ^ W) ^ NB) (hHalf : ∀ i < NB, lane W X i < 2 ^ (W - 1)) :
    let res := dblMax (2 ^ W) (simdMaskHi W NB) (simdMaskLow W NB) (2 ^ (W - 1)) d X
    res < (2 ^ W) ^ NB ∧
    (∀ j < NB, lane W res j < 2 ^ (W - 1)) ∧
    (∀ δ < 2 ^ d, ∀ j < NB, lane W X (j + δ) ≤ lane W res j) := by
  have hPos := Nat.two_pow_pos (W - 1)
  have hBound := lane_dblMax_with_cap hW (by omega : 2 ^ (W - 1) - 1 < 2 ^ (W - 1))
    d X hX (fun i hi => by have := hHalf i hi; omega)
  exact ⟨hBound.1, fun j hj => by have := hBound.2.1 j hj; omega, hBound.2.2⟩

/-- The window maximum covers its full interval and preserves a uniform lane bound. -/
theorem lane_slideMaxFast_with_cap {W NB X lo span cap : ℕ} (hW : 2 ≤ W)
    (hLo : lo < 2 ^ 16) (hSpan : span ≤ 128)
    (hX : X < (2 ^ W) ^ NB) (hCap : cap < 2 ^ (W - 1)) (hXH : ∀ i < NB, lane W X i ≤ cap) :
    let res := slideMaxFast (2 ^ W) (simdMaskHi W NB) (simdMaskLow W NB) (2 ^ (W - 1)) X lo span
    res < (2 ^ W) ^ NB ∧
    (∀ j < NB, lane W res j ≤ cap) ∧
    (∀ δ < span, ∀ j < NB, lane W X (j + lo + δ) ≤ lane W res j) := by
  set X0 := X / PureBradyCore.powBin (2 ^ W) 16 lo
  have hX0Eq : X0 = X / (2 ^ W) ^ lo := by dsimp only [X0]; rw [core_powBin_eq_pow (2 ^ W) 16 lo hLo]
  have hX0Lt : X0 < (2 ^ W) ^ NB := lt_of_le_of_lt (Nat.div_le_self _ _) hX
  have hX0H : ∀ j < NB, lane W X0 j ≤ cap := fun j _ => by
    rw [hX0Eq, lane_div_pow]
    by_cases hIn : j + lo < NB
    · exact hXH (j + lo) hIn
    · rw [← packLanes_lane_eq NB X hX, lane_packLanes_ge (fun _ _ => lane_lt W X _) (Nat.le_of_not_lt hIn)]
      exact Nat.zero_le _
  have hCombine : ∀ (k : ℕ), 2 ^ k ≤ span → span ≤ 2 * 2 ^ k →
      let M := dblMax (2 ^ W) (simdMaskHi W NB) (simdMaskLow W NB) (2 ^ (W - 1)) k X0
      let res := simdMax (simdMaskHi W NB) (simdMaskLow W NB) (2 ^ (W - 1)) M
        (M / PureBradyCore.powBin (2 ^ W) 8 (span - 2 ^ k))
      res < (2 ^ W) ^ NB ∧ (∀ j < NB, lane W res j ≤ cap) ∧
      (∀ δ < span, ∀ j < NB, lane W X (j + lo + δ) ≤ lane W res j) := by
    intro k hk1 hk2 M res
    have hDbl := lane_dblMax_with_cap hW hCap k X0 hX0Lt hX0H
    have hSubLt : span - 2 ^ k < 2 ^ 8 := by omega
    set sh := M / PureBradyCore.powBin (2 ^ W) 8 (span - 2 ^ k)
    have hShEq : sh = M / (2 ^ W) ^ (span - 2 ^ k) := by
      dsimp only [sh]; rw [core_powBin_eq_pow (2 ^ W) 8 _ hSubLt]
    have hShLt : sh < (2 ^ W) ^ NB := lt_of_le_of_lt (Nat.div_le_self _ _) hDbl.1
    have hShH : ∀ j < NB, lane W sh j ≤ cap := fun j _ => by
      rw [hShEq, lane_div_pow]
      by_cases hIn : j + (span - 2 ^ k) < NB
      · exact hDbl.2.1 _ hIn
      · rw [← packLanes_lane_eq NB M hDbl.1, lane_packLanes_ge (fun _ _ => lane_lt W M _) (Nat.le_of_not_lt hIn)]
        exact Nat.zero_le _
    have hMax := lane_simdMax hW hDbl.1 hShLt
      (fun j hj => (hDbl.2.1 j hj).trans_lt hCap) (fun j hj => (hShH j hj).trans_lt hCap)
    refine ⟨hMax.1, fun j hj => ?_, fun δ hδ j hj => ?_⟩
    · rw [show res = simdMax (simdMaskHi W NB) (simdMaskLow W NB) (2 ^ (W - 1)) M sh from rfl,
        hMax.2.1 j hj]
      exact max_le (hDbl.2.1 j hj) (hShH j hj)
    · rw [show res = simdMax (simdMaskHi W NB) (simdMaskLow W NB) (2 ^ (W - 1)) M sh from rfl,
        hMax.2.1 j hj]
      by_cases hδ1 : δ < 2 ^ k
      · have hEq : lane W X (j + lo + δ) = lane W X0 (j + δ) := by
          rw [hX0Eq, lane_div_pow, show j + δ + lo = j + lo + δ by omega]
        rw [hEq]
        exact (hDbl.2.2 δ hδ1 j hj).trans (le_max_left _ _)
      · by_cases hIn : j + (span - 2 ^ k) < NB
        · have hEq : lane W X (j + lo + δ) =
              lane W X0 (j + (span - 2 ^ k) + (δ - (span - 2 ^ k))) := by
            rw [hX0Eq, lane_div_pow, show j + (span - 2 ^ k) + (δ - (span - 2 ^ k)) + lo = j + lo + δ by omega]
          rw [hEq]
          rw [hShEq, lane_div_pow]
          exact (hDbl.2.2 (δ - (span - 2 ^ k)) (by omega) (j + (span - 2 ^ k)) hIn).trans (le_max_right _ _)
        · have hOut : NB ≤ j + lo + δ := by omega
          rw [← packLanes_lane_eq NB X hX, lane_packLanes_ge (fun _ _ => lane_lt W X _) hOut]
          exact Nat.zero_le _
  unfold slideMaxFast
  dsimp only
  split_ifs with h1 h2 h4 h8 h16 h32 h64
  · refine ⟨hX0Lt, hX0H, fun δ hδ j _ => ?_⟩
    have h0 : δ = 0 := by omega
    subst δ
    change lane W X (j + lo + 0) ≤ lane W X0 j
    rw [Nat.add_zero, hX0Eq, lane_div_pow]
  · have hD := lane_dblMax_with_cap hW hCap 1 X0 hX0Lt hX0H
    refine ⟨hD.1, hD.2.1, fun δ hδ j hj => ?_⟩
    have hEq : lane W X (j + lo + δ) = lane W X0 (j + δ) := by
      rw [hX0Eq, lane_div_pow, show j + δ + lo = j + lo + δ by omega]
    rw [hEq]
    exact hD.2.2 δ (by omega) j hj
  · simpa using hCombine 1 (by omega) (by omega)
  · simpa using hCombine 2 (by omega) (by omega)
  · simpa using hCombine 3 (by omega) (by omega)
  · simpa using hCombine 4 (by omega) (by omega)
  · simpa using hCombine 5 (by omega) (by omega)
  · simpa using hCombine 6 (by omega) (by omega)

/-- Exact sliding-window soundness for `span ≤ 128`. -/
theorem lane_slideMaxFast {W NB X lo span : ℕ} (hW : 2 ≤ W)
    (hLo : lo < 2 ^ 16) (hSpan : span ≤ 128)
    (hX : X < (2 ^ W) ^ NB) (hXH : ∀ i < NB, lane W X i < 2 ^ (W - 1)) :
    let res := slideMaxFast (2 ^ W) (simdMaskHi W NB) (simdMaskLow W NB) (2 ^ (W - 1)) X lo span
    res < (2 ^ W) ^ NB ∧ (∀ j < NB, lane W res j < 2 ^ (W - 1)) ∧
    (∀ δ < span, ∀ j < NB, lane W X (j + lo + δ) ≤ lane W res j) := by
  have hPos := Nat.two_pow_pos (W - 1)
  have hBound := lane_slideMaxFast_with_cap hW hLo hSpan hX
    (by omega : 2 ^ (W - 1) - 1 < 2 ^ (W - 1)) (fun i hi => by have := hXH i hi; omega)
  exact ⟨hBound.1, fun j hj => by have := hBound.2.1 j hj; omega, hBound.2.2⟩

/-- **EXACT 3-OP SWAR `simdCeilShift` SOUNDNESS (`lane_simdCeilShift`)**:
    Computes `(lane W X i + (2^S - 1)) / 2^S` across ALL `NB` lanes simultaneously! -/
theorem lane_simdCeilShift {W S NB X : ℕ} (hW : 2 ≤ W) (hS : 1 ≤ S) (hSW : S ≤ W - 1)
    (hX : X < (2 ^ W) ^ NB) (hXH : ∀ i < NB, lane W X i < 2 ^ (W - 1)) :
    let res := simdCeilShift (simdMaskRound W S NB) (simdMaskKeep W S NB) (2 ^ S) X
    res < (2 ^ W) ^ NB ∧
    ∀ i < NB, lane W res i = (lane W X i + (2 ^ S - 1)) / 2 ^ S := by
  intro res
  have hWPos : 0 < W := by omega
  have hPowHalf : 2 ^ (W - 1) + 2 ^ (W - 1) = 2 ^ W := by
    rw [← two_mul, mul_comm, ← pow_succ, show W - 1 + 1 = W by omega]
  have hSLt : 2 ^ S - 1 < 2 ^ (W - 1) := by
    have : 2 ^ S ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) hSW
    have : 1 ≤ 2 ^ S := Nat.one_le_two_pow
    omega
  have hKeepLt : 2 ^ (W - S) - 1 < 2 ^ W := by
    have : 2 ^ (W - S) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 1 ≤ 2 ^ (W - S) := Nat.one_le_two_pow
    omega
  -- Carry-free addition `Y = X + M_round = packLanes W NB yFn`!
  let yFn : ℕ → ℕ := fun i => lane W X i + (2 ^ S - 1)
  have hyLt : ∀ i < NB, yFn i < 2 ^ W := fun i hi => by
    have := hXH i hi; dsimp only [yFn]; omega
  have hYeq : X + simdMaskRound W S NB = packLanes W NB yFn := by
    conv_lhs => rw [← packLanes_lane_eq NB X hX]
    simp only [simdMaskRound, packLanes]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by dsimp only [yFn]; ring
  let qFn : ℕ → ℕ := fun i => yFn i / 2 ^ S
  have hqLtWS : ∀ i < NB, qFn i < 2 ^ (W - S) := fun i hi => by
    dsimp only [qFn]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_add, show W - S + S = W by omega]
    exact hyLt i hi
  have hqLtW : ∀ i < NB, qFn i < 2 ^ W := fun i hi =>
    lt_of_lt_of_le (hqLtWS i hi) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hResEq : res = packLanes W NB qFn := by
    dsimp only [res, simdCeilShift]
    rw [hYeq]
    apply Nat.eq_of_testBit_eq; intro k
    set i := k / W; set b := k % W
    have hb : b < W := Nat.mod_lt k hWPos
    have hkEq : k = W * i + b := (Nat.div_add_mod k W).symm
    rw [hkEq, testBit_land_eq, Nat.testBit_div_two_pow, ← testBit_lane hb, ← testBit_lane hb]
    by_cases hi : i < NB
    · rw [show lane W (simdMaskKeep W S NB) i = 2 ^ (W - S) - 1 from
            lane_packLanes (fun _ _ => hKeepLt) hi, lane_packLanes hqLtW hi, testBit_two_pow_sub_one_eq]
      by_cases hbl : b < W - S
      · rw [decide_eq_true hbl, Bool.and_true]
        have hEqIdx : W * i + b + S = W * i + (b + S) := by omega
        rw [hEqIdx, ← testBit_lane (by omega : b + S < W), lane_packLanes hyLt hi]
        dsimp only [qFn]; rw [Nat.testBit_div_two_pow, add_comm]
      · rw [decide_eq_false hbl, Bool.and_false, testBit_lt_two_pow_false (hqLtWS i hi) (by omega)]
    · have hiGe : NB ≤ i := Nat.le_of_not_lt hi
      unfold simdMaskKeep
      rw [lane_packLanes_ge (fun _ _ => hKeepLt) hiGe, lane_packLanes_ge hqLtW hiGe]; simp
  rw [hResEq]
  exact ⟨packLanes_lt _ NB hqLtW, fun i hi => lane_packLanes hqLtW hi⟩

/-- Witness bounds from the exact window and a uniform sinogram cap. -/
theorem sinoToWitTree_sound_with_cap {W S NB cap : ℕ} (hW : 2 ≤ W) (hS : 1 ≤ S)
    (hSW : S ≤ W - 1) (hCap : cap < 2 ^ (W - 1))
    (loFn spanFn : ℕ → ℕ) (hLo : ∀ r, loFn r < 2 ^ 16) (hSpan : ∀ r, spanFn r ≤ 128) :
    ∀ (d base : ℕ) (sinoT : BTree), sinoT.HasDepth d →
      (∀ i < 2 ^ d, sinoT.get d i < (2 ^ W) ^ NB) →
      (∀ i < 2 ^ d, ∀ j < NB, lane W (sinoT.get d i) j ≤ cap) →
      let witT := sinoToWitTree (2 ^ W) (simdMaskHi W NB) (simdMaskLow W NB) (2 ^ (W - 1))
                    (simdMaskRound W S NB) (simdMaskKeep W S NB) (2 ^ S) loFn spanFn d base sinoT
      witT.HasDepth d ∧
      (∀ i < 2 ^ d, witT.get d i < (2 ^ W) ^ NB) ∧
      (∀ i < 2 ^ d, ∀ δ < spanFn (base + i), ∀ j < NB,
        lane W (sinoT.get d i) (j + loFn (base + i) + δ) ≤ lane W (witT.get d i) j * 2 ^ S) ∧
      (∀ i < 2 ^ d, ∀ j < NB, lane W (witT.get d i) j ≤ (cap + (2 ^ S - 1)) / 2 ^ S)
  | 0, base, .leaf sino, _, hBnd, hHalf => by
    have hSm := lane_slideMaxFast_with_cap hW (hLo base) (hSpan base) (hBnd 0 (by decide)) hCap
      (hHalf 0 (by decide))
    have hCs := lane_simdCeilShift hW hS hSW hSm.1
      (fun j hj => (hSm.2.1 j hj).trans_lt hCap)
    simp only [BTree.get] at hSm hCs
    refine ⟨trivial, fun i hi => ?_, fun i hi δ hδ j hj => ?_, fun i hi j hj => ?_⟩
    · simpa only [sinoToWitTree, BTree.get] using hCs.1
    · have h0 : i = 0 := by omega
      subst i
      simp only [sinoToWitTree, BTree.get, Nat.add_zero] at hδ ⊢
      rw [hCs.2 j hj]
      refine (hSm.2.2 δ hδ j hj).trans ?_
      simpa only [ceilDiv, Nat.add_sub_assoc (Nat.one_le_two_pow (n := S))] using
        ceilDiv_sound (lane W _ j) (2 ^ S) (Nat.two_pow_pos S)
    · simp only [sinoToWitTree, BTree.get]
      rw [hCs.2 j hj]
      exact Nat.div_le_div_right (Nat.add_le_add_right (hSm.2.1 j hj) _)
  | d + 1, base, .node sL sR, ⟨hsL, hsR⟩, hBnd, hHalf => by
    have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    have ihL := sinoToWitTree_sound_with_cap hW hS hSW hCap loFn spanFn hLo hSpan d base sL hsL
      (fun i hi => by simpa [BTree.get, hi] using hBnd i (by omega))
      (fun i hi j hj => by simpa [BTree.get, hi] using hHalf i (by omega) j hj)
    have ihR := sinoToWitTree_sound_with_cap hW hS hSW hCap loFn spanFn hLo hSpan d (base + 2 ^ d) sR hsR
      (fun i hi => by
        have hNot : ¬ (i + 2 ^ d < 2 ^ d) := by omega
        have h := hBnd (i + 2 ^ d) (by omega)
        simpa [BTree.get, hNot] using h)
      (fun i hi j hj => by
        have hNot : ¬ (i + 2 ^ d < 2 ^ d) := by omega
        have h := hHalf (i + 2 ^ d) (by omega) j hj
        simpa [BTree.get, hNot] using h)
    refine ⟨⟨ihL.1, ihR.1⟩, fun i hi => ?_, fun i hi δ hδ j hj => ?_, fun i hi j hj => ?_⟩
    · unfold sinoToWitTree BTree.get; dsimp only
      split_ifs with hlt
      · exact ihL.2.1 i hlt
      · exact ihR.2.1 (i - 2 ^ d) (by omega)
    · unfold sinoToWitTree BTree.get; dsimp only
      split_ifs with hlt
      · exact ihL.2.2.1 i hlt δ hδ j hj
      · have hEq : base + 2 ^ d + (i - 2 ^ d) = base + i := by omega
        have h := ihR.2.2.1 (i - 2 ^ d) (by omega) δ (by rwa [hEq]) j hj
        rwa [hEq] at h
    · unfold sinoToWitTree BTree.get
      dsimp only
      split_ifs with hlt
      · exact ihL.2.2.2 i hlt j hj
      · exact ihR.2.2.2 (i - 2 ^ d) (by omega) j hj

/-- Every sinogram lane in the window is bounded by its scaled witness. -/
theorem sinoToWitTree_sound {W S NB : ℕ} (hW : 2 ≤ W) (hS : 1 ≤ S) (hSW : S ≤ W - 1)
    (loFn spanFn : ℕ → ℕ) (hLo : ∀ r, loFn r < 2 ^ 16) (hSpan : ∀ r, spanFn r ≤ 128)
    (d base : ℕ) (sinoT : BTree) (hDepth : sinoT.HasDepth d)
    (hBound : ∀ i < 2 ^ d, sinoT.get d i < (2 ^ W) ^ NB)
    (hHalf : ∀ i < 2 ^ d, ∀ j < NB, lane W (sinoT.get d i) j < 2 ^ (W - 1)) :
    let witT := sinoToWitTree (2 ^ W) (simdMaskHi W NB) (simdMaskLow W NB) (2 ^ (W - 1))
                  (simdMaskRound W S NB) (simdMaskKeep W S NB) (2 ^ S) loFn spanFn d base sinoT
    witT.HasDepth d ∧ (∀ i < 2 ^ d, witT.get d i < (2 ^ W) ^ NB) ∧
    (∀ i < 2 ^ d, ∀ δ < spanFn (base + i), ∀ j < NB,
      lane W (sinoT.get d i) (j + loFn (base + i) + δ) ≤ lane W (witT.get d i) j * 2 ^ S) := by
  have hPos := Nat.two_pow_pos (W - 1)
  have h := sinoToWitTree_sound_with_cap hW hS hSW
    (by omega : 2 ^ (W - 1) - 1 < 2 ^ (W - 1))
    loFn spanFn hLo hSpan d base sinoT hDepth hBound (fun i hi j hj => by
      have := hHalf i hi j hj
      omega)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Exact soundness of `checkWitCapTree`: certifies `lane W (witT.get d i) j < 2^K` for ALL `i, j`! -/
theorem checkWitCapTree_sound {W K NB : ℕ} (hKW : K ≤ W) :
    ∀ (d : ℕ) (T : BTree), T.HasDepth d →
      checkWitCapTree (simdMaskOverK W K NB) T = true →
      ∀ i < 2 ^ d, ∀ j < NB, lane W (T.get d i) j < 2 ^ K
  | 0, .leaf w, _, hOk, i, hi, j, hj => by
    have hLand : Nat.land w (simdMaskOverK W K NB) = 0 := of_decide_eq_true hOk
    have hOverLt : 2 ^ W - 2 ^ K < 2 ^ W := by
      have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      have : 2 ^ K ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hKW
      omega
    have hModEq : lane W w j % 2 ^ K = lane W w j := by
      apply Nat.eq_of_testBit_eq; intro b
      rw [Nat.testBit_mod_two_pow]
      by_cases hbK : b < K
      · simp [hbK]
      · rw [decide_eq_false hbK, Bool.false_and]
        by_cases hbW : b < W
        · have hBitM : Nat.testBit (2 ^ W - 2 ^ K) b = true := by
            have hFac : 2 ^ W - 2 ^ K = 2 ^ K * (2 ^ (W - K) - 1) := by
              rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show K + (W - K) = W by omega]
            rw [hFac, Nat.mul_comm, Nat.testBit_mul_two_pow, testBit_two_pow_sub_one_eq]
            simp only [decide_eq_true (Nat.le_of_not_gt hbK), decide_eq_true (by omega : b - K < W - K), Bool.true_and]
          have hZ := congrArg (fun z => Nat.testBit z (W * j + b)) hLand
          rw [testBit_land_eq, ← testBit_lane hbW, ← testBit_lane hbW,
              show lane W (simdMaskOverK W K NB) j = 2 ^ W - 2 ^ K from
                lane_packLanes (fun _ _ => hOverLt) hj,
              hBitM, Bool.and_true, Nat.zero_testBit] at hZ
          exact hZ.symm
        · exact (testBit_lt_two_pow_false (lane_lt W w j) (by omega)).symm
    have hLt := Nat.mod_lt (lane W w j) (Nat.two_pow_pos K)
    simpa [BTree.get, hModEq] using hLt
  | d + 1, .node l r, ⟨hl, hr⟩, hOk, i, hi, j, hj => by
    unfold checkWitCapTree at hOk; simp only [Bool.and_eq_true] at hOk
    unfold BTree.get; dsimp only
    have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    split_ifs with hlt
    · exact checkWitCapTree_sound hKW d l hl hOk.1 i hlt j hj
    · exact checkWitCapTree_sound hKW d r hr hOk.2 (i - 2 ^ d) (by omega) j hj

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- The weighted Radon certificate only uses per-bin witness bounds and the integer squared sum. -/
theorem alphaRho_gridDensity_lt_one_of_weightedBradyQuad
    {Bsub : ℕ} (hBsub : 0 < Bsub) (grid gridT : Array ℕ) (hT : IsTranspose 400 grid gridT)
    (shiftFn mulFn : ℕ → ℕ)
    (hMulSound : ∀ q < Bsub, 2 ^ (2 * shiftFn q) * 65536 ≤ mulFn q * (2555 * (2 * q + 1)) ^ 2)
    (wHP wHM wVP wVM : ℕ → ℕ → ℕ) {x y : ℝ}
    (hHP : ∀ q < Bsub, ∀ r < 511, ∀ s : ℝ,
      ((q * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) < s →
      s < ((q * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) →
      pH (gridDensity 400 10000 grid) x y s ≤
        ((wHP q r * 2 ^ shiftFn q : ℕ) : ℝ) / ((400 * 10000 * (2555 * (2 * q + 1)) : ℕ) : ℝ))
    (hHM : ∀ q < Bsub, ∀ r < 511, ∀ s : ℝ,
      ((q * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) < s →
      s < ((q * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) →
      pH (gridDensity 400 10000 (mirrorYGrid 400 grid)) x (1 - y) s ≤
        ((wHM q r * 2 ^ shiftFn q : ℕ) : ℝ) / ((400 * 10000 * (2555 * (2 * q + 1)) : ℕ) : ℝ))
    (hVP : ∀ q < Bsub, ∀ r < 511, ∀ s : ℝ,
      ((q * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) < s →
      s < ((q * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) →
      pH (gridDensity 400 10000 gridT) y x s ≤
        ((wVP q r * 2 ^ shiftFn q : ℕ) : ℝ) / ((400 * 10000 * (2555 * (2 * q + 1)) : ℕ) : ℝ))
    (hVM : ∀ q < Bsub, ∀ r < 511, ∀ s : ℝ,
      ((q * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) < s →
      s < ((q * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) →
      pH (gridDensity 400 10000 (mirrorYGrid 400 gridT)) y (1 - x) s ≤
        ((wVM q r * 2 ^ shiftFn q : ℕ) : ℝ) / ((400 * 10000 * (2555 * (2 * q + 1)) : ℕ) : ℝ))
    (hStrictW :
      3 * 1000000000 * (∑ q ∈ Finset.range Bsub,
        mulFn q * ∑ r ∈ Finset.range 511, (wHP q r ^ 2 + wHM q r ^ 2 + wVP q r ^ 2 + wVM q r ^ 2)) <
          9869604401 * (511 * Bsub) * (400 * 10000) ^ 2 * 65536) :
    alphaRho (gridDensity 400 10000 grid) x y < 1 := by
  have h400 : 0 < (400 : ℕ) := by decide
  set totW : ℕ := ∑ q ∈ Finset.range Bsub,
    mulFn q * ∑ r ∈ Finset.range 511, (wHP q r ^ 2 + wHM q r ^ 2 + wVP q r ^ 2 + wVM q r ^ 2)
  rw [alphaRho_eq_four_pos_quadrants h400 grid gridT hT x y]
  set Ntot : ℕ := 511 * Bsub
  have hNtotPosR : (0 : ℝ) < (Ntot : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by decide) hBsub)
  set F : ℝ → ℝ := fun s =>
    pH (gridDensity 400 10000 grid) x y s ^ 2 +
    pH (gridDensity 400 10000 (mirrorYGrid 400 grid)) x (1 - y) s ^ 2 +
    pH (gridDensity 400 10000 gridT) y x s ^ 2 +
    pH (gridDensity 400 10000 (mirrorYGrid 400 gridT)) y (1 - x) s ^ 2
  have hIntF : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b =>
    ((((pH_gridDensity_piecewiseContZero h400 10000 grid x y).sq.add
       (pH_gridDensity_piecewiseContZero h400 10000 (mirrorYGrid 400 grid) x (1 - y)).sq).add
       (pH_gridDensity_piecewiseContZero h400 10000 gridT y x).sq).add
       (pH_gridDensity_piecewiseContZero h400 10000 (mirrorYGrid 400 gridT) y (1 - x)).sq).intervalIntegrable a b
  have hSplit : ∫ s in (0 : ℝ)..1, F s =
      ∑ k ∈ Finset.range Ntot, ∫ s in ((k : ℝ) / (Ntot : ℝ))..(((k + 1 : ℕ) : ℝ) / (Ntot : ℝ)), F s := by
    have hAdj := intervalIntegral.sum_integral_adjacent_intervals (f := F)
      (a := fun k : ℕ => (k : ℝ) / (Ntot : ℝ)) (n := Ntot) (fun k _ => hIntF _ _)
    have h0 : ((0 : ℕ) : ℝ) / (Ntot : ℝ) = 0 := by simp
    have h1 : (Ntot : ℝ) / (Ntot : ℝ) = 1 := div_self hNtotPosR.ne'
    rw [h0, h1] at hAdj; exact hAdj.symm
  have hBinLe : ∀ k ∈ Finset.range Ntot,
      let q := k / 511; let r := k % 511
      ∫ s in ((k : ℝ) / (Ntot : ℝ))..(((k + 1 : ℕ) : ℝ) / (Ntot : ℝ)), F s ≤
        (1 / (Ntot : ℝ)) *
          (((mulFn q * (wHP q r ^ 2 + wHM q r ^ 2 + wVP q r ^ 2 + wVM q r ^ 2) : ℕ) : ℝ) /
            ((400 * 10000 : ℕ) ^ 2 * 65536 : ℝ)) := by
    intro k hk q r
    have hkLt : k < 511 * Bsub := Finset.mem_range.mp hk
    have hqLt : q < Bsub := by dsimp only [q]; omega
    have hrLt : r < 511 := Nat.mod_lt k (by decide)
    have hkEq : q * 511 + r = k := by dsimp only [q, r]; omega
    have hLe : (k : ℝ) / (Ntot : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (Ntot : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hNtotPosR.le
    have hLen : ((k + 1 : ℕ) : ℝ) / (Ntot : ℝ) - (k : ℝ) / (Ntot : ℝ) = 1 / (Ntot : ℝ) := by
      push_cast; field_simp [hNtotPosR.ne'] <;> ring
    set lenY := 2555 * (2 * q + 1)
    have hLenPosR : (0 : ℝ) < (lenY : ℝ) := by dsimp only [lenY]; positivity
    have hMulR : ((2 ^ (2 * shiftFn q) : ℕ) : ℝ) * 65536 ≤ (mulFn q : ℝ) * (lenY : ℝ) ^ 2 := by
      exact_mod_cast hMulSound q hqLt
    have hFracLe : (((2 ^ shiftFn q : ℕ) : ℝ) / (lenY : ℝ)) ^ 2 ≤ (mulFn q : ℝ) / 65536 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hSqPow : ((2 ^ shiftFn q : ℕ) : ℝ) ^ 2 = ((2 ^ (2 * shiftFn q) : ℕ) : ℝ) := by
        rw [← Nat.cast_pow, ← pow_mul, mul_comm]
      rw [hSqPow]; exact hMulR
    have hInt := integral_le_const_of_Ioo hLe (hIntF _ _)
      (C := ((mulFn q * (wHP q r ^ 2 + wHM q r ^ 2 + wVP q r ^ 2 + wVM q r ^ 2) : ℕ) : ℝ) /
            ((400 * 10000 : ℕ) ^ 2 * 65536 : ℝ))
      (fun s hs => by
        have hsL : ((q * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) < s := by
          rw [hkEq]
          exact hs.1
        have hsR : s < ((q * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) := by
          rw [hkEq]
          exact hs.2
        have h1 := hHP q hqLt r hrLt s hsL hsR
        have h2 := hHM q hqLt r hrLt s hsL hsR
        have h3 := hVP q hqLt r hrLt s hsL hsR
        have h4 := hVM q hqLt r hrLt s hsL hsR
        have h10 := pH_nonneg (fun p _ => gridDensity_nonneg 400 10000 grid p) x y s
        have h20 := pH_nonneg (fun p _ => gridDensity_nonneg 400 10000 (mirrorYGrid 400 grid) p) x (1 - y) s
        have h30 := pH_nonneg (fun p _ => gridDensity_nonneg 400 10000 gridT p) y x s
        have h40 := pH_nonneg (fun p _ => gridDensity_nonneg 400 10000 (mirrorYGrid 400 gridT) p) y (1 - x) s
        have hSq : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a ^ 2 ≤ b ^ 2 := fun ha hab =>
          pow_le_pow_left₀ ha hab 2
        dsimp only [F]
        have hs1 := hSq h10 h1; have hs2 := hSq h20 h2; have hs3 := hSq h30 h3; have hs4 := hSq h40 h4
        have hSumSq :
            (((wHP q r * 2 ^ shiftFn q : ℕ) : ℝ) / ((400 * 10000 * lenY : ℕ) : ℝ)) ^ 2 +
            (((wHM q r * 2 ^ shiftFn q : ℕ) : ℝ) / ((400 * 10000 * lenY : ℕ) : ℝ)) ^ 2 +
            (((wVP q r * 2 ^ shiftFn q : ℕ) : ℝ) / ((400 * 10000 * lenY : ℕ) : ℝ)) ^ 2 +
            (((wVM q r * 2 ^ shiftFn q : ℕ) : ℝ) / ((400 * 10000 * lenY : ℕ) : ℝ)) ^ 2 =
            (((wHP q r ^ 2 + wHM q r ^ 2 + wVP q r ^ 2 + wVM q r ^ 2 : ℕ) : ℝ) / ((400 * 10000 : ℕ) : ℝ) ^ 2) *
              (((2 ^ shiftFn q : ℕ) : ℝ) / (lenY : ℝ)) ^ 2 := by
          push_cast; field_simp [hLenPosR.ne'] <;> ring
        have hFinalR :
            (((wHP q r ^ 2 + wHM q r ^ 2 + wVP q r ^ 2 + wVM q r ^ 2 : ℕ) : ℝ) / ((400 * 10000 : ℕ) : ℝ) ^ 2) *
              (((2 ^ shiftFn q : ℕ) : ℝ) / (lenY : ℝ)) ^ 2 ≤
            ((mulFn q * (wHP q r ^ 2 + wHM q r ^ 2 + wVP q r ^ 2 + wVM q r ^ 2) : ℕ) : ℝ) /
              ((400 * 10000 : ℕ) ^ 2 * 65536 : ℝ) := by
          calc _ ≤ (((wHP q r ^ 2 + wHM q r ^ 2 + wVP q r ^ 2 + wVM q r ^ 2 : ℕ) : ℝ) / ((400 * 10000 : ℕ) : ℝ) ^ 2) *
                ((mulFn q : ℝ) / 65536) := mul_le_mul_of_nonneg_left hFracLe (by positivity)
            _ = _ := by push_cast; ring
        linarith)
    rw [hLen] at hInt; exact hInt.trans_eq (mul_comm _ _)
  have hDoubleSum :
      (∑ k ∈ Finset.range Ntot,
        mulFn (k / 511) * (wHP (k / 511) (k % 511) ^ 2 + wHM (k / 511) (k % 511) ^ 2 +
          wVP (k / 511) (k % 511) ^ 2 + wVM (k / 511) (k % 511) ^ 2)) = totW := by
    let g : ℕ → ℕ → ℕ := fun q r => mulFn q * (wHP q r ^ 2 + wHM q r ^ 2 + wVP q r ^ 2 + wVM q r ^ 2)
    have h1 : ∑ k ∈ Finset.range (511 * Bsub), g (k / 511) (k % 511) =
        ∑ q ∈ Finset.range Bsub, ∑ r ∈ Finset.range 511, g q r := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun k _ => (k / 511, k % 511)) ?_ ?_ ?_ ?_
      · intro k hk; have hkLt := Finset.mem_range.mp hk
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (Nat.mod_lt k (by decide))⟩
      · intro k₁ _ k₂ _ hEq; have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq; dsimp only at h1 h2; omega
      · intro qr hqr; rcases Finset.mem_product.mp hqr with ⟨hq, hr⟩
        have hqLt := Finset.mem_range.mp hq; have hrLt := Finset.mem_range.mp hr
        exact ⟨qr.1 * 511 + qr.2, Finset.mem_range.mpr (by omega), by ext <;> dsimp only <;> omega⟩
      · intro _ _; rfl
    change ∑ k ∈ Finset.range (511 * Bsub), g (k / 511) (k % 511) = totW
    rw [h1]; dsimp only [totW, g]
    exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
  have hIntLe : ∫ s in (0 : ℝ)..1, F s ≤ (totW : ℝ) / ((Ntot : ℝ) * (((400 * 10000 : ℕ) : ℝ) ^ 2 * 65536)) := by
    rw [hSplit]
    refine le_trans (Finset.sum_le_sum hBinLe) (le_of_eq ?_)
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum, hDoubleSum]
    ring
  have hPiGt : (9869604401 : ℝ) / 1000000000 < Real.pi ^ 2 := by
    have hPi := Real.pi_gt_d20
    nlinarith only [hPi, mul_pos (sub_pos.mpr hPi) (show 0 < Real.pi + 3.14159265358979323846 by positivity)]
  have hStrictR : 3 * 1000000000 * (totW : ℝ) <
      9869604401 * (Ntot : ℝ) * ((400 * 10000 : ℕ) : ℝ) ^ 2 * 65536 := by
    dsimp only [Ntot] at hStrictW ⊢; exact_mod_cast hStrictW
  calc (3 / Real.pi ^ 2) * ∫ s in (0 : ℝ)..1, F s
      ≤ (3 / Real.pi ^ 2) * ((totW : ℝ) / ((Ntot : ℝ) * (((400 * 10000 : ℕ) : ℝ) ^ 2 * 65536))) :=
        mul_le_mul_of_nonneg_left hIntLe (by positivity)
    _ ≤ (3 / ((9869604401 : ℝ) / 1000000000)) * ((totW : ℝ) / ((Ntot : ℝ) * (((400 * 10000 : ℕ) : ℝ) ^ 2 * 65536))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hPiGt.le
    _ = (3 * 1000000000 * (totW : ℝ)) / (9869604401 * (Ntot : ℝ) * ((400 * 10000 : ℕ) : ℝ) ^ 2 * 65536) := by
        field_simp [hNtotPosR.ne'] <;> ring
    _ < 1 := (div_lt_one (by positivity)).mpr hStrictR

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- **MASTER ZERO-WITNESS PURE-KERNEL POW2-SHIFT ADJOINT BRADY SUBCELL CERTIFICATE
    (`alphaRho_lt_one_of_pow2Brady_subcell`)**:
    Upgrades ZERO-WITNESS pure-`Nat` GMP-SIMD `runBrady → sinoToWitTree → checkWitCapTree →
    simdSqFast → runAdjointBrady` (with uniform lane width `W`, per-band optimal `B_off q`, `NB q`,
    `shift q`, `mul q`) directly to `alphaRho (gridDensity 400 10000 grid) x y < 1` across the
    ENTIRE subcell `(u_0, v_0, qsub, ia, ib)`! -/
theorem alphaRho_lt_one_of_pow2Brady_subcell
    {Bsub qsub W K u_0 v_0 ia ib : ℕ}
    (hBsub4 : 4 ≤ Bsub) (hBsub300 : Bsub ≤ 300) (hqsub : 0 < qsub) (hqDiv : qsub ∣ Bsub)
    (hW2 : 2 ≤ W) (hK : 1 ≤ K) (h2K : 2 * K ≤ W) (hAdjCap : 512 * (2 ^ K) ^ 2 < 2 ^ W)
    (hu0 : u_0 < 400) (hv0 : v_0 < 400) (hia : ia < qsub) (hib : ib < qsub)
    (bOffFn nbFn shiftFn mulFn : ℕ → ℕ)
    (hBoffLo : ∀ q < Bsub, 400 * q + Bsub + 420 ≤ bOffFn q)
    (hBoffSafe : ∀ q < Bsub, 5110 * bOffFn q + 14540 ≤ 100000000)
    (hBoffPow : ∀ q < Bsub, bOffFn q < 2 ^ 16)
    (hNBLo : ∀ q < Bsub, 400 * Bsub + (Bsub + q + 6) + bOffFn q ≤ nbFn q)
    (hNBPow : ∀ q < Bsub, nbFn q < 2 ^ 16)
    (hShiftPos : ∀ q < Bsub, 1 ≤ shiftFn q ∧ shiftFn q ≤ W - 1)
    (hMulSound : ∀ q < Bsub, 2 ^ (2 * shiftFn q) * 65536 ≤ mulFn q * (2555 * (2 * q + 1)) ^ 2)
    (hSpanLe : ∀ q < Bsub, ∀ r < 512,
      adjSpan Bsub qsub ia q r ≤ 128 ∧ adjSpan Bsub qsub ib q r ≤ 128)
    (grid gridT : Array ℕ) (hT : IsTranspose 400 grid gridT)
    {maxG : ℕ} (hMaxG : ∀ u < 400, ∀ v < 400, grid[u * 400 + v]! ≤ maxG)
    (hFwdCapLt : 400 * (4 * maxG * (2555 * (2 * Bsub + 1))) < 2 ^ (W - 1))
    -- 4 orientation column trees per band `q < Bsub`:
    (colHP colHM colVP colVM : ℕ → BTree)
    (hColDepth : ∀ q < Bsub,
      (colHP q).HasDepth 9 ∧ (colHM q).HasDepth 9 ∧ (colVP q).HasDepth 9 ∧ (colVM q).HasDepth 9)
    (hColHP : ∀ q < Bsub,
      (∀ u < 400, (colHP q).get 9 u =
        buildConvCol (2 ^ W) (((2 ^ W) ^ Bsub) ^ 399) 400 Bsub q (bOffFn q) u
          (packKernel (2 ^ W) (convKernelMain Bsub q) (Bsub + q + 6))
          (packKernel (2 ^ W) (convKernelE1m Bsub q) (Bsub + q + 6))
          (packKernel (2 ^ W) (convKernelE1p Bsub q) (Bsub + q + 6))
          (packKernel (2 ^ W) (convKernelBot q) (Bsub + q + 6))
          (packKernel (2 ^ W) (convKernelTop Bsub q) (Bsub + q + 6))
          (mkPackedColData ((2 ^ W) ^ Bsub) 400 (fun v => grid[u * 400 + v]!))) ∧
      (∀ u, 400 ≤ u → u < 512 → (colHP q).get 9 u = 0))
    (hColHM : ∀ q < Bsub,
      (∀ u < 400, (colHM q).get 9 u =
        buildConvCol (2 ^ W) (((2 ^ W) ^ Bsub) ^ 399) 400 Bsub q (bOffFn q) u
          (packKernel (2 ^ W) (convKernelMain Bsub q) (Bsub + q + 6))
          (packKernel (2 ^ W) (convKernelE1m Bsub q) (Bsub + q + 6))
          (packKernel (2 ^ W) (convKernelE1p Bsub q) (Bsub + q + 6))
          (packKernel (2 ^ W) (convKernelBot q) (Bsub + q + 6))
          (packKernel (2 ^ W) (convKernelTop Bsub q) (Bsub + q + 6))
          (mkPackedColData ((2 ^ W) ^ Bsub) 400 (fun v => (mirrorYGrid 400 grid)[u * 400 + v]!))) ∧
      (∀ u, 400 ≤ u → u < 512 → (colHM q).get 9 u = 0))
    (hColVP : ∀ q < Bsub,
      (∀ u < 400, (colVP q).get 9 u =
        buildConvCol (2 ^ W) (((2 ^ W) ^ Bsub) ^ 399) 400 Bsub q (bOffFn q) u
          (packKernel (2 ^ W) (convKernelMain Bsub q) (Bsub + q + 6))
          (packKernel (2 ^ W) (convKernelE1m Bsub q) (Bsub + q + 6))
          (packKernel (2 ^ W) (convKernelE1p Bsub q) (Bsub + q + 6))
          (packKernel (2 ^ W) (convKernelBot q) (Bsub + q + 6))
          (packKernel (2 ^ W) (convKernelTop Bsub q) (Bsub + q + 6))
          (mkPackedColData ((2 ^ W) ^ Bsub) 400 (fun v => gridT[u * 400 + v]!))) ∧
      (∀ u, 400 ≤ u → u < 512 → (colVP q).get 9 u = 0))
    (hColVM : ∀ q < Bsub,
      (∀ u < 400, (colVM q).get 9 u =
        buildConvCol (2 ^ W) (((2 ^ W) ^ Bsub) ^ 399) 400 Bsub q (bOffFn q) u
          (packKernel (2 ^ W) (convKernelMain Bsub q) (Bsub + q + 6))
          (packKernel (2 ^ W) (convKernelE1m Bsub q) (Bsub + q + 6))
          (packKernel (2 ^ W) (convKernelE1p Bsub q) (Bsub + q + 6))
          (packKernel (2 ^ W) (convKernelBot q) (Bsub + q + 6))
          (packKernel (2 ^ W) (convKernelTop Bsub q) (Bsub + q + 6))
          (mkPackedColData ((2 ^ W) ^ Bsub) 400 (fun v => (mirrorYGrid 400 gridT)[u * 400 + v]!))) ∧
      (∀ u, 400 ≤ u → u < 512 → (colVM q).get 9 u = 0))
    -- Each band has an analytic witness bound or verified caps for its four trees.
    (hWitCapChk : ∀ q < Bsub,
      let NB := nbFn q
      let S := shiftFn q
      let M_hi := simdMaskHi W NB
      let M_low := simdMaskLow W NB
      let M_round := simdMaskRound W S NB
      let M_keep := simdMaskKeep W S NB
      let M_overK := simdMaskOverK W K NB
      let wHP := sinoToWitTree (2 ^ W) M_hi M_low (2 ^ (W - 1)) M_round M_keep (2 ^ S)
        (adjLo Bsub qsub ia q) (adjSpan Bsub qsub ia q) 9 0 (runBrady (2 ^ W) 9 (colHP q))
      let wHM := sinoToWitTree (2 ^ W) M_hi M_low (2 ^ (W - 1)) M_round M_keep (2 ^ S)
        (adjLo Bsub qsub ia q) (adjSpan Bsub qsub ia q) 9 0 (runBrady (2 ^ W) 9 (colHM q))
      let wVP := sinoToWitTree (2 ^ W) M_hi M_low (2 ^ (W - 1)) M_round M_keep (2 ^ S)
        (adjLo Bsub qsub ib q) (adjSpan Bsub qsub ib q) 9 0 (runBrady (2 ^ W) 9 (colVP q))
      let wVM := sinoToWitTree (2 ^ W) M_hi M_low (2 ^ (W - 1)) M_round M_keep (2 ^ S)
        (adjLo Bsub qsub ib q) (adjSpan Bsub qsub ib q) 9 0 (runBrady (2 ^ W) 9 (colVM q))
      (400 * (4 * maxG * (2555 * (2 * q + 1))) + (2 ^ S - 1)) / 2 ^ S < 2 ^ K ∨
      (checkWitCapTree M_overK wHP = true ∧ checkWitCapTree M_overK wHM = true ∧
        checkWitCapTree M_overK wVP = true ∧ checkWitCapTree M_overK wVM = true))
    (hStrictAdj :
      let totWeighted := ∑ q ∈ Finset.range Bsub,
        let NB := nbFn q
        let B_off := bOffFn q
        let S := shiftFn q
        let M_hi := simdMaskHi W NB
        let M_low := simdMaskLow W NB
        let M_round := simdMaskRound W S NB
        let M_keep := simdMaskKeep W S NB
        let sqFn := simdSqFast K (2 ^ K - 1) (simdMaskOne W NB)
        let wHP := sinoToWitTree (2 ^ W) M_hi M_low (2 ^ (W - 1)) M_round M_keep (2 ^ S)
          (adjLo Bsub qsub ia q) (adjSpan Bsub qsub ia q) 9 0 (runBrady (2 ^ W) 9 (colHP q))
        let wHM := sinoToWitTree (2 ^ W) M_hi M_low (2 ^ (W - 1)) M_round M_keep (2 ^ S)
          (adjLo Bsub qsub ia q) (adjSpan Bsub qsub ia q) 9 0 (runBrady (2 ^ W) 9 (colHM q))
        let wVP := sinoToWitTree (2 ^ W) M_hi M_low (2 ^ (W - 1)) M_round M_keep (2 ^ S)
          (adjLo Bsub qsub ib q) (adjSpan Bsub qsub ib q) 9 0 (runBrady (2 ^ W) 9 (colVP q))
        let wVM := sinoToWitTree (2 ^ W) M_hi M_low (2 ^ (W - 1)) M_round M_keep (2 ^ S)
          (adjLo Bsub qsub ib q) (adjSpan Bsub qsub ib q) 9 0 (runBrady (2 ^ W) 9 (colVM q))
        mulFn q *
          (lane W ((runAdjointBrady (2 ^ W) 9 (wHP.map sqFn)).get 9 u_0)
              (v_0 * Bsub + ib * (Bsub / qsub) + B_off - q * u_0 - (Bsub + 5)) +
           lane W ((runAdjointBrady (2 ^ W) 9 (wHM.map sqFn)).get 9 u_0)
              ((399 - v_0) * Bsub + (qsub - 1 - ib) * (Bsub / qsub) + B_off - q * u_0 - (Bsub + 5)) +
           lane W ((runAdjointBrady (2 ^ W) 9 (wVP.map sqFn)).get 9 v_0)
              (u_0 * Bsub + ia * (Bsub / qsub) + B_off - q * v_0 - (Bsub + 5)) +
           lane W ((runAdjointBrady (2 ^ W) 9 (wVM.map sqFn)).get 9 v_0)
              ((399 - u_0) * Bsub + (qsub - 1 - ia) * (Bsub / qsub) + B_off - q * v_0 - (Bsub + 5)))
      3 * 1000000000 * totWeighted < 9869604401 * (511 * Bsub) * (400 * 10000) ^ 2 * 65536) :
    ∀ x y : ℝ,
      ((u_0 * qsub + ia : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ x →
      x < ((u_0 * qsub + ia + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) →
      ((v_0 * qsub + ib : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ y →
      y < ((v_0 * qsub + ib + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) →
      alphaRho (gridDensity 400 10000 grid) x y < 1 := by
  intro x y hxLo hxHi hyLo hyHi
  have h400 : 0 < (400 : ℕ) := by decide
  have h10k : 0 < (10000 : ℕ) := by decide
  have hW1 : 1 ≤ W := by omega
  have hKW : K ≤ W := by omega
  have hHalfLtW : 2 ^ (W - 1) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hFwdCapLtW : 400 * (4 * maxG * (2555 * (2 * Bsub + 1))) < 2 ^ W := lt_trans hFwdCapLt hHalfLtW
  -- Bound `colRawSum` by `4 * maxG * (2555 * (2 * Bsub + 1))` for ANY `B_off` with `hBoffSafe`!
  have hRawCap (rv : ℕ → ℕ) (hRv : ∀ v < 400, rv v ≤ maxG)
      (q : ℕ) (hq : q < Bsub) (j : ℕ) :
      colRawSum rv 400 Bsub q (bOffFn q) j ≤ 4 * maxG * (2555 * (2 * Bsub + 1)) :=
    colRawSum_le_uniform_cap hBsub4 rv hRv q hq j
  -- Single-orientation bridge from packed columns to the adjoint bound.
  have hOri :
      ∀ (G : Array ℕ) (hGMax : ∀ u < 400, ∀ v < 400, G[u * 400 + v]! ≤ maxG)
        (colT : ℕ → BTree)
        (hCD : ∀ q < Bsub, (colT q).HasDepth 9)
        (hC : ∀ q < Bsub,
          (∀ u < 400, (colT q).get 9 u =
            buildConvCol (2 ^ W) (((2 ^ W) ^ Bsub) ^ 399) 400 Bsub q (bOffFn q) u
              (packKernel (2 ^ W) (convKernelMain Bsub q) (Bsub + q + 6))
              (packKernel (2 ^ W) (convKernelE1m Bsub q) (Bsub + q + 6))
              (packKernel (2 ^ W) (convKernelE1p Bsub q) (Bsub + q + 6))
              (packKernel (2 ^ W) (convKernelBot q) (Bsub + q + 6))
              (packKernel (2 ^ W) (convKernelTop Bsub q) (Bsub + q + 6))
              (mkPackedColData ((2 ^ W) ^ Bsub) 400 (fun v => G[u * 400 + v]!))) ∧
          (∀ u, 400 ≤ u → u < 512 → (colT q).get 9 u = 0))
        (u_c v_c i_a i_b : ℕ) (hu_c : u_c < 400) (hv_c : v_c < 400) (hi_a : i_a < qsub) (hi_b : i_b < qsub)
        (hSp : ∀ q < Bsub, ∀ r < 512, adjSpan Bsub qsub i_a q r ≤ 128)
        (hCap : ∀ q < Bsub,
          (400 * (4 * maxG * (2555 * (2 * q + 1))) + (2 ^ shiftFn q - 1)) / 2 ^ shiftFn q < 2 ^ K ∨
            checkWitCapTree (simdMaskOverK W K (nbFn q))
              (sinoToWitTree (2 ^ W) (simdMaskHi W (nbFn q)) (simdMaskLow W (nbFn q)) (2 ^ (W - 1))
                (simdMaskRound W (shiftFn q) (nbFn q)) (simdMaskKeep W (shiftFn q) (nbFn q)) (2 ^ shiftFn q)
                (adjLo Bsub qsub i_a q) (adjSpan Bsub qsub i_a q) 9 0 (runBrady (2 ^ W) 9 (colT q))) = true)
        (x_c y_c : ℝ)
        (hxL : ((u_c * qsub + i_a : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ x_c)
        (hxH : x_c < ((u_c * qsub + i_a + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ))
        (hyL : ((v_c * qsub + i_b : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ y_c)
        (hyH : y_c < ((v_c * qsub + i_b + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ)),
      let witT : ℕ → BTree := fun q =>
        sinoToWitTree (2 ^ W) (simdMaskHi W (nbFn q)) (simdMaskLow W (nbFn q)) (2 ^ (W - 1))
          (simdMaskRound W (shiftFn q) (nbFn q)) (simdMaskKeep W (shiftFn q) (nbFn q)) (2 ^ shiftFn q)
          (adjLo Bsub qsub i_a q) (adjSpan Bsub qsub i_a q) 9 0 (runBrady (2 ^ W) 9 (colT q))
      let wFn : ℕ → ℕ → ℕ := fun q r =>
        lane W ((witT q).get 9 r)
          ((v_c * Bsub + i_b * (Bsub / qsub) + bOffFn q - q * u_c - (Bsub + 5)) - bradyOff 9 r u_c)
      (∀ q < Bsub, ∀ r < 511, ∀ s : ℝ,
        ((q * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) ≤ s →
        s ≤ ((q * 511 + r + 1 : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ) →
        pH (gridDensity 400 10000 G) x_c y_c s ≤
          ((wFn q r * 2 ^ shiftFn q : ℕ) : ℝ) / ((400 * 10000 * (2555 * (2 * q + 1)) : ℕ) : ℝ)) ∧
      (∀ q < Bsub,
        ∑ r ∈ Finset.range 511, (wFn q r) ^ 2 ≤
          lane W ((runAdjointBrady (2 ^ W) 9 ((witT q).map (simdSqFast K (2 ^ K - 1) (simdMaskOne W (nbFn q))))).get 9 u_c)
            (v_c * Bsub + i_b * (Bsub / qsub) + bOffFn q - q * u_c - (Bsub + 5))) := by
    intro G hGMax colT hCD hC u_c v_c i_a i_b hu_c hv_c hi_a hi_b hSp hCap x_c y_c hxL hxH hyL hyH witT wFn
    -- Shared Brady + `sinoToWitTree` properties per band `q < Bsub`:
    have hBand : ∀ q < Bsub,
        let NB := nbFn q
        let B_off := bOffFn q
        let S := shiftFn q
        let sinoT := runBrady (2 ^ W) 9 (colT q)
        sinoT.HasDepth 9 ∧
        (∀ r < 512, sinoT.get 9 r < (2 ^ W) ^ NB) ∧
        (∀ r < 512, ∀ j, lane W (sinoT.get 9 r) j = ∑ u ∈ Finset.range 400, lane W ((colT q).get 9 u) (j + bradyOff 9 r u)) ∧
        (witT q).HasDepth 9 ∧
        (∀ r < 512, (witT q).get 9 r < (2 ^ W) ^ NB) ∧
        (∀ r < 512, ∀ δ < adjSpan Bsub qsub i_a q r, ∀ j < NB,
          lane W (sinoT.get 9 r) (j + adjLo Bsub qsub i_a q r + δ) ≤ lane W ((witT q).get 9 r) j * 2 ^ S) ∧
        (∀ r < 512, ∀ j < NB, lane W ((witT q).get 9 r) j < 2 ^ K) := by
      intro q hq NB B_off S sinoT
      let singleCap := 4 * maxG * (2555 * (2 * q + 1))
      let colCap : ℕ → ℕ := fun u => if u < 400 then singleCap else 0
      have hCapSum : ∑ u ∈ Finset.range (2 ^ 9), colCap u = 400 * singleCap := by
        dsimp only [colCap]
        rw [← Finset.sum_filter, show (Finset.range (2 ^ 9)).filter (fun u => u < 400) = Finset.range 400 by
          ext u; simp only [Finset.mem_filter, Finset.mem_range]; omega]
        simp
      have hBandHalf : 400 * singleCap < 2 ^ (W - 1) := by
        have hLen : 2555 * (2 * q + 1) ≤ 2555 * (2 * Bsub + 1) := by omega
        exact (Nat.mul_le_mul_left 400 (Nat.mul_le_mul_left (4 * maxG) hLen)).trans_lt hFwdCapLt
      have hCapSumHalf : ∑ u ∈ Finset.range (2 ^ 9), colCap u < 2 ^ (W - 1) := by
        rw [hCapSum]
        exact hBandHalf
      have hColBnd : ∀ u < 2 ^ 9, (colT q).get 9 u < (2 ^ W) ^ NB := fun u hu => by
        by_cases hu400 : u < 400
        · rw [(hC q hq).1 u hu400]
          exact buildConvCol_lt hW1 h400 le_rfl hBsub4 hq hu400
            (by have := hBoffLo q hq; have : q * u ≤ 400 * q := by have := Nat.mul_le_mul_left q hu400.le; linarith
                omega)
            (hBoffSafe q hq) (by have := hBoffPow q hq; omega) (hNBLo q hq) _
            (fun j' => lt_of_le_of_lt (hRawCap _ (hGMax u hu400) q hq j')
              (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 400)) hFwdCapLtW))
        · rw [(hC q hq).2 u (Nat.le_of_not_lt hu400) (by simpa using hu)]
          exact pow_pos (Nat.two_pow_pos W) NB
      have hCapEach : ∀ u < 2 ^ 9, ∀ j, lane W ((colT q).get 9 u) j ≤ colCap u := fun u hu j => by
        dsimp only [colCap]; split_ifs with hu400
        · rw [(hC q hq).1 u hu400, lane_buildConvCol_eq_colRawSum hW1 h400 le_rfl hBsub4 hq hu400
            (by have := hBoffLo q hq; have : q * u ≤ 400 * q := by have := Nat.mul_le_mul_left q hu400.le; linarith
                omega)
            (hBoffSafe q hq) (by have := hBoffPow q hq; omega) _
            (fun j' => lt_of_le_of_lt (hRawCap _ (hGMax u hu400) q hq j')
              (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 400)) hFwdCapLtW)) j]
          exact colRawSum_le_band_cap hBsub4 _ (hGMax u hu400) q hq _
        · rw [(hC q hq).2 u (Nat.le_of_not_lt hu400) (by simpa using hu)]; simp [lane]
      have hBR := lane_runBrady (W := W) (NB := NB) 9 (colT q) colCap (hCD q hq) hColBnd hCapEach
        (lt_trans hCapSumHalf hHalfLtW)
      have hSinoCap : ∀ r < 2 ^ 9, ∀ j < NB, lane W (sinoT.get 9 r) j ≤ 400 * singleCap :=
        fun r hr j _ => by
          rw [hBR.2.2 r hr j, ← hCapSum]
          exact Finset.sum_le_sum fun u hu => hCapEach u (Finset.mem_range.mp hu) _
      have hSino400 : ∀ r < 512, ∀ j, lane W (sinoT.get 9 r) j =
          ∑ u ∈ Finset.range 400, lane W ((colT q).get 9 u) (j + bradyOff 9 r u) := fun r hr j => by
        rw [hBR.2.2 r hr j]
        symm; refine Finset.sum_subset (Finset.range_mono (by norm_num)) fun u hu huNot => ?_
        have huGe : 400 ≤ u := Nat.le_of_not_lt fun h => huNot (Finset.mem_range.mpr h)
        rw [(hC q hq).2 u huGe (by simpa using Finset.mem_range.mp hu)]; simp [lane]
      have hWit := sinoToWitTree_sound_with_cap (W := W) (S := S) (NB := NB)
        hW2 (hShiftPos q hq).1 (hShiftPos q hq).2 hBandHalf
        (adjLo Bsub qsub i_a q) (fun r => if r < 512 then adjSpan Bsub qsub i_a q r else 0)
        (fun r => by unfold adjLo; omega) (fun r => by split_ifs with hr; exact hSp q hq r hr; exact Nat.zero_le 128)
        9 0 sinoT hBR.1 hBR.2.1 hSinoCap
      -- Match `sinoToWitTree` with `adjSpan` vs truncated `adjSpan` (agree on all `r < 512`)!
      have hTreeEq : ∀ d base (t : BTree), t.HasDepth d → base + 2 ^ d ≤ 512 →
          sinoToWitTree (2 ^ W) (simdMaskHi W NB) (simdMaskLow W NB) (2 ^ (W - 1))
            (simdMaskRound W S NB) (simdMaskKeep W S NB) (2 ^ S)
            (adjLo Bsub qsub i_a q) (fun r => if r < 512 then adjSpan Bsub qsub i_a q r else 0) d base t =
          sinoToWitTree (2 ^ W) (simdMaskHi W NB) (simdMaskLow W NB) (2 ^ (W - 1))
            (simdMaskRound W S NB) (simdMaskKeep W S NB) (2 ^ S)
            (adjLo Bsub qsub i_a q) (adjSpan Bsub qsub i_a q) d base t := by
        intro d
        induction d with
        | zero => intro base t ht hBd; cases t with
          | leaf v => simp [sinoToWitTree, (by omega : base < 512)]
          | node _ _ => exact ht.elim
        | succ d ih => intro base t ht hBd; cases t with
          | leaf _ => exact ht.elim
          | node l r =>
            have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
            have hRight : base + 2 ^ d + 2 ^ d ≤ 512 := by
              simpa only [Nat.add_assoc, ← hPow] using hBd
            have hLeft : base + 2 ^ d ≤ 512 := (Nat.le_add_right _ _).trans hRight
            unfold sinoToWitTree
            rw [ih base l ht.1 hLeft, ih (base + 2 ^ d) r ht.2 hRight]
      have hEq9 := hTreeEq 9 0 sinoT hBR.1 (by decide)
      rw [hEq9] at hWit
      have hCapSnd : ∀ r < 512, ∀ j < NB, lane W ((witT q).get 9 r) j < 2 ^ K := by
        rcases hCap q hq with hBound | hCheck
        · exact fun r hr j hj => (hWit.2.2.2 r hr j hj).trans_lt hBound
        · exact checkWitCapTree_sound hKW 9 (witT q) hWit.1 hCheck
      exact ⟨hBR.1, hBR.2.1, hSino400, hWit.1, hWit.2.1,
        fun r hr δ hδ j hj => by
          have h := hWit.2.2.1 r hr δ (by simpa [hr] using hδ) j hj
          simpa [Nat.zero_add] using h,
        hCapSnd⟩
    constructor
    · intro q hq r hr s hsL hsR
      set NB := nbFn q; set B_off := bOffFn q; set S := shiftFn q
      set lenY := 2555 * (2 * q + 1)
      have hWin := adjWindow_contains_jsino_gen hBsub4 hBsub300 hqsub hqDiv (hBoffLo q hq)
        hu_c hv_c hi_a hi_b hq hr hxL hxH hyL hyH hsL hsR
      set j₀ : ℤ := Int.floor ((y_c - s * x_c) * ((400 * Bsub : ℕ) : ℝ))
      set j_sino : ℕ := (j₀ + (B_off : ℤ)).toNat
      set y_adj := v_c * Bsub + i_b * (Bsub / qsub) + B_off - q * u_c - (Bsub + 5)
      set j_adj := y_adj - bradyOff 9 r u_c
      have hjSinoEq : (j_sino : ℤ) = j₀ + (B_off : ℤ) := Int.toNat_of_nonneg hWin.1
      have hjAdjLtNB : j_adj < NB := by
        have hStep : (Bsub / qsub) * qsub = Bsub := Nat.div_mul_cancel hqDiv
        have h2 : i_b * (Bsub / qsub) ≤ Bsub := by
          calc i_b * (Bsub / qsub) ≤ qsub * (Bsub / qsub) := Nat.mul_le_mul_right _ hi_b.le
            _ = Bsub := by rw [mul_comm]; exact hStep
        have h1 : v_c * Bsub + i_b * (Bsub / qsub) ≤ 400 * Bsub := by
          calc v_c * Bsub + i_b * (Bsub / qsub) ≤ 399 * Bsub + Bsub := Nat.add_le_add (Nat.mul_le_mul_right Bsub (by omega)) h2
            _ = 400 * Bsub := by ring
        have hN := hNBLo q hq
        dsimp only [j_adj, y_adj, NB, B_off] at *; omega
      have hSplit : pH (gridDensity 400 10000 G) x_c y_c s =
          ∑ u ∈ Finset.range 400,
            ∫ x' in ((u : ℝ) / ((400 : ℕ) : ℝ))..(((u + 1 : ℕ) : ℝ) / ((400 : ℕ) : ℝ)),
              extendZero (gridDensity 400 10000 G) (x', y_c + s * (x' - x_c)) := by
        unfold pH
        have hAdj := intervalIntegral.sum_integral_adjacent_intervals
          (f := fun x' => extendZero (gridDensity 400 10000 G) (x', y_c + s * (x' - x_c)))
          (a := fun u : ℕ => (u : ℝ) / ((400 : ℕ) : ℝ)) (n := 400)
          (fun u _ => intervalIntegrable_gridDensity_lineH h400 10000 G x_c y_c s _ _)
        have h0 : ((0 : ℕ) : ℝ) / ((400 : ℕ) : ℝ) = 0 := by simp
        have h1 : ((400 : ℕ) : ℝ) / ((400 : ℕ) : ℝ) = 1 := by norm_num
        rw [h0, h1] at hAdj; exact hAdj.symm
      have hColLe : ∀ u ∈ Finset.range 400,
          ∫ x' in ((u : ℝ) / ((400 : ℕ) : ℝ))..(((u + 1 : ℕ) : ℝ) / ((400 : ℕ) : ℝ)),
            extendZero (gridDensity 400 10000 G) (x', y_c + s * (x' - x_c)) ≤
          (lane W ((colT q).get 9 u) (j_sino + bradyOff 9 r u) : ℝ) / ((400 * 10000 * lenY : ℕ) : ℝ) := by
        intro u hu; have huLt : u < 400 := Finset.mem_range.mp hu
        have hInt := col_integral_le_colRawSum (x := x_c) (y := y_c) (s := s) (j₀ := j₀)
          h400 le_rfl h10k hBsub4 hq hr huLt (hBoffSafe q hq) G
          (fun v => G[u * 400 + v]!) (fun _ _ => rfl) hsL hsR
          (Int.floor_le _) (Int.lt_floor_add_one _)
          (j := j_sino + bradyOff 9 r u + q * u) (by push_cast; rw [hjSinoEq]; ring)
        have hColLane : lane W ((colT q).get 9 u) (j_sino + bradyOff 9 r u) =
            colRawSum (fun v => G[u * 400 + v]!) 400 Bsub q B_off (j_sino + bradyOff 9 r u + q * u) := by
          rw [(hC q hq).1 u huLt]
          exact lane_buildConvCol_eq_colRawSum hW1 h400 le_rfl hBsub4 hq huLt
            (by have := hBoffLo q hq; have : q * u ≤ 400 * q := by have := Nat.mul_le_mul_left q huLt.le; linarith
                omega)
            (hBoffSafe q hq) (by have := hBoffPow q hq; omega) _
            (fun j' => lt_of_le_of_lt (hRawCap _ (hGMax u huLt) q hq j')
              (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 400)) hFwdCapLtW)) _
        rw [hColLane]; exact hInt
      have hB := hBand q hq
      set δ := j_sino - (j_adj + adjLo Bsub qsub i_a q r)
      have hδLt : δ < adjSpan Bsub qsub i_a q r := by dsimp only [δ]; omega
      have hIdxEq : j_adj + adjLo Bsub qsub i_a q r + δ = j_sino := by dsimp only [δ]; omega
      have hFinalNat : lane W ((runBrady (2 ^ W) 9 (colT q)).get 9 r) j_sino ≤ wFn q r * 2 ^ S := by
        have h := hB.2.2.2.2.2.1 r (by omega) δ hδLt j_adj hjAdjLtNB
        simpa [hIdxEq, wFn, j_adj, y_adj] using h
      rw [hSplit]
      calc _ ≤ ∑ u ∈ Finset.range 400,
              (lane W ((colT q).get 9 u) (j_sino + bradyOff 9 r u) : ℝ) / ((400 * 10000 * lenY : ℕ) : ℝ) :=
            Finset.sum_le_sum hColLe
        _ = ((∑ u ∈ Finset.range 400, lane W ((colT q).get 9 u) (j_sino + bradyOff 9 r u) : ℕ) : ℝ) /
              ((400 * 10000 * lenY : ℕ) : ℝ) := by rw [← Finset.sum_div, ← Nat.cast_sum]
        _ = (lane W ((runBrady (2 ^ W) 9 (colT q)).get 9 r) j_sino : ℝ) / ((400 * 10000 * lenY : ℕ) : ℝ) := by
            rw [← hB.2.2.1 r (by omega) j_sino]
        _ ≤ ((wFn q r * 2 ^ S : ℕ) : ℝ) / ((400 * 10000 * lenY : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hFinalNat) (by positivity)
    · intro q hq
      set NB := nbFn q; set B_off := bOffFn q
      have hB := hBand q hq
      set sqFn := simdSqFast K (2 ^ K - 1) (simdMaskOne W NB)
      have hSqDepth : ((witT q).map sqFn).HasDepth 9 := BTree.map_hasDepth _ 9 _ hB.2.2.2.1
      have hSqLeaf : ∀ r < 512,
          (((witT q).map sqFn).get 9 r < (2 ^ W) ^ NB) ∧
          (∀ j < NB, lane W (((witT q).map sqFn).get 9 r) j = (lane W ((witT q).get 9 r) j) ^ 2) := fun r hr => by
        rw [BTree.get_map _ 9 _ hB.2.2.2.1 r hr]
        dsimp only [sqFn]
        rw [simdSqFast_eq_simdSq W K]
        exact ⟨simdSq_lt h2K (hB.2.2.2.2.1 r hr) (hB.2.2.2.2.2.2 r hr),
          fun j hj => lane_simdSq (i := j) h2K (hB.2.2.2.2.1 r hr) (hB.2.2.2.2.2.2 r hr) hj⟩
      have hAdj := lane_runAdjointBrady (W := W) 9 NB ((witT q).map sqFn) (fun _ => (2 ^ K) ^ 2)
        hSqDepth (fun r hr => (hSqLeaf r hr).1)
        (fun r hr j => by
          by_cases hj : j < NB
          · rw [(hSqLeaf r hr).2 j hj]
            exact Nat.pow_le_pow_left (Nat.le_of_lt (hB.2.2.2.2.2.2 r hr j hj)) 2
          · rw [← packLanes_lane_eq NB _ (hSqLeaf r hr).1,
                lane_packLanes_ge (fun _ _ => lane_lt W _ _) (Nat.le_of_not_lt hj)]
            exact Nat.zero_le _)
        (by have hSumEq : ∑ r ∈ Finset.range (2 ^ 9), (2 ^ K) ^ 2 = 512 * (2 ^ K) ^ 2 := by simp
            rw [hSumEq]; exact hAdjCap)
      set y_adj := v_c * Bsub + i_b * (Bsub / qsub) + B_off - q * u_c - (Bsub + 5)
      rw [hAdj.2.2 u_c (by omega) y_adj]
      calc ∑ r ∈ Finset.range 511, (wFn q r) ^ 2
          = ∑ r ∈ Finset.range 511,
              if bradyOff 9 r u_c ≤ y_adj then lane W (((witT q).map sqFn).get 9 r) (y_adj - bradyOff 9 r u_c) else 0 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrLt : r < 511 := Finset.mem_range.mp hr
            have hWin := adjWindow_contains_jsino_gen hBsub4 hBsub300 hqsub hqDiv (hBoffLo q hq)
              hu_c hv_c hi_a hi_b hq hrLt hxL hxH hyL hyH
              (s := ((q * 511 + r : ℕ) : ℝ) / ((511 * Bsub : ℕ) : ℝ)) le_rfl
              (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity))
            have hBO : bradyOff 9 r u_c ≤ y_adj := hWin.2.1
            have hJlt : y_adj - bradyOff 9 r u_c < NB := by
              have hStep : (Bsub / qsub) * qsub = Bsub := Nat.div_mul_cancel hqDiv
              have h2 : i_b * (Bsub / qsub) ≤ Bsub := by
                calc i_b * (Bsub / qsub) ≤ qsub * (Bsub / qsub) := Nat.mul_le_mul_right _ hi_b.le
                  _ = Bsub := by rw [mul_comm]; exact hStep
              have h1 : v_c * Bsub + i_b * (Bsub / qsub) ≤ 400 * Bsub := by
                calc v_c * Bsub + i_b * (Bsub / qsub) ≤ 399 * Bsub + Bsub := Nat.add_le_add (Nat.mul_le_mul_right Bsub (by omega)) h2
                  _ = 400 * Bsub := by ring
              have hN := hNBLo q hq
              dsimp only [y_adj, NB, B_off] at *; omega
            rw [if_pos hBO, (hSqLeaf r (by omega)).2 _ hJlt]
        _ ≤ ∑ r ∈ Finset.range (2 ^ 9),
              if bradyOff 9 r u_c ≤ y_adj then lane W (((witT q).map sqFn).get 9 r) (y_adj - bradyOff 9 r u_c) else 0 :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (by norm_num))
  -- Instantiate `hOri` on all 4 orientations `(HP, HM, VP, VM)`!
  have hMirrorMax : ∀ u < 400, ∀ v < 400, (mirrorYGrid 400 grid)[u * 400 + v]! ≤ maxG := fun u hu v hv => by
    rw [mirrorYGrid_get h400 grid hu hv]; exact hMaxG u hu (399 - v) (by omega)
  have hTransMax : ∀ u < 400, ∀ v < 400, gridT[u * 400 + v]! ≤ maxG := fun u hu v hv => by
    rw [hT u hu v hv]; exact hMaxG v hv u hu
  have hTransMirrorMax : ∀ u < 400, ∀ v < 400, (mirrorYGrid 400 gridT)[u * 400 + v]! ≤ maxG := fun u hu v hv => by
    rw [mirrorYGrid_get h400 gridT hu hv, hT u hu (399 - v) (by omega)]; exact hMaxG (399 - v) (by omega) u hu
  set yM_lo := (((399 - v_0) * qsub + (qsub - 1 - ib) : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ)
  set yM_hi := (((399 - v_0) * qsub + (qsub - 1 - ib) + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ)
  set xM_lo := (((399 - u_0) * qsub + (qsub - 1 - ia) : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ)
  set xM_hi := (((399 - u_0) * qsub + (qsub - 1 - ia) + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ)
  have h1y_lo : yM_lo < 1 - y := by
    have hEq : ((399 - v_0) * qsub + (qsub - 1 - ib) : ℕ) + (v_0 * qsub + ib + 1) = 400 * qsub := by
      have : (399 - v_0) * qsub + v_0 * qsub = 399 * qsub := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have hR : yM_lo + ((v_0 * qsub + ib + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) = 1 := by
      dsimp only [yM_lo]; rw [← add_div, ← Nat.cast_add, hEq, div_self (by positivity)]
    linarith
  have h1y_hi : 1 - y ≤ yM_hi := by
    have hEq : ((399 - v_0) * qsub + (qsub - 1 - ib) + 1 : ℕ) + (v_0 * qsub + ib) = 400 * qsub := by
      have : (399 - v_0) * qsub + v_0 * qsub = 399 * qsub := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have hR : yM_hi + ((v_0 * qsub + ib : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) = 1 := by
      dsimp only [yM_hi]; rw [← add_div, ← Nat.cast_add, hEq, div_self (by positivity)]
    linarith
  have h1x_lo : xM_lo < 1 - x := by
    have hEq : ((399 - u_0) * qsub + (qsub - 1 - ia) : ℕ) + (u_0 * qsub + ia + 1) = 400 * qsub := by
      have : (399 - u_0) * qsub + u_0 * qsub = 399 * qsub := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have hR : xM_lo + ((u_0 * qsub + ia + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) = 1 := by
      dsimp only [xM_lo]; rw [← add_div, ← Nat.cast_add, hEq, div_self (by positivity)]
    linarith
  have h1x_hi : 1 - x ≤ xM_hi := by
    have hEq : ((399 - u_0) * qsub + (qsub - 1 - ia) + 1 : ℕ) + (u_0 * qsub + ia) = 400 * qsub := by
      have : (399 - u_0) * qsub + u_0 * qsub = 399 * qsub := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have hR : xM_hi + ((u_0 * qsub + ia : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) = 1 := by
      dsimp only [xM_hi]; rw [← add_div, ← Nat.cast_add, hEq, div_self (by positivity)]
    linarith
  have hyM_lt : yM_lo < yM_hi := by
    dsimp only [yM_lo, yM_hi]; apply div_lt_div_of_pos_right _ (by positivity); push_cast; linarith
  have hxM_lt : xM_lo < xM_hi := by
    dsimp only [xM_lo, xM_hi]; apply div_lt_div_of_pos_right _ (by positivity); push_cast; linarith
  have hHP := hOri grid hMaxG colHP (fun q hq => (hColDepth q hq).1) hColHP
    u_0 v_0 ia ib hu0 hv0 hia hib (fun q hq r hr => (hSpanLe q hq r hr).1)
    (fun q hq => Or.imp id (fun caps => caps.1) (hWitCapChk q hq))
    x y hxLo hxHi hyLo hyHi
  have hVP := hOri gridT hTransMax colVP (fun q hq => (hColDepth q hq).2.2.1) hColVP
    v_0 u_0 ib ia hv0 hu0 hib hia (fun q hq r hr => (hSpanLe q hq r hr).2)
    (fun q hq => Or.imp id (fun caps => caps.2.2.1) (hWitCapChk q hq))
    y x hyLo hyHi hxLo hxHi
  have hHM_open := fun y' (hy'L : yM_lo < y') (hy'H : y' < yM_hi) =>
    (hOri (mirrorYGrid 400 grid) hMirrorMax colHM (fun q hq => (hColDepth q hq).2.1) hColHM
      u_0 (399 - v_0) ia (qsub - 1 - ib) hu0 (by omega) hia (by omega)
      (fun q hq r hr => (hSpanLe q hq r hr).1)
      (fun q hq => Or.imp id (fun caps => caps.2.1) (hWitCapChk q hq))
      x y' hxLo hxHi hy'L.le hy'H).1
  have hHM_adj := (hOri (mirrorYGrid 400 grid) hMirrorMax colHM (fun q hq => (hColDepth q hq).2.1) hColHM
      u_0 (399 - v_0) ia (qsub - 1 - ib) hu0 (by omega) hia (by omega)
      (fun q hq r hr => (hSpanLe q hq r hr).1)
      (fun q hq => Or.imp id (fun caps => caps.2.1) (hWitCapChk q hq))
      x ((yM_lo + yM_hi) / 2) hxLo hxHi (by linarith) (by linarith)).2
  have hVM_open := fun x' (hx'L : xM_lo < x') (hx'H : x' < xM_hi) =>
    (hOri (mirrorYGrid 400 gridT) hTransMirrorMax colVM (fun q hq => (hColDepth q hq).2.2.2) hColVM
      v_0 (399 - u_0) ib (qsub - 1 - ia) hv0 (by omega) hib (by omega)
      (fun q hq r hr => (hSpanLe q hq r hr).2)
      (fun q hq => Or.imp id (fun caps => caps.2.2.2) (hWitCapChk q hq))
      y x' hyLo hyHi hx'L.le hx'H).1
  have hVM_adj := (hOri (mirrorYGrid 400 gridT) hTransMirrorMax colVM (fun q hq => (hColDepth q hq).2.2.2) hColVM
      v_0 (399 - u_0) ib (qsub - 1 - ia) hv0 (by omega) hib (by omega)
      (fun q hq r hr => (hSpanLe q hq r hr).2)
      (fun q hq => Or.imp id (fun caps => caps.2.2.2) (hWitCapChk q hq))
      y ((xM_lo + xM_hi) / 2) hyLo hyHi (by linarith) (by linarith)).2
  -- Define witness lanes `wHP, wHM, wVP, wVM` and conclude via `mulFn q` weighting!
  let wHP : ℕ → ℕ → ℕ := fun q r =>
    lane W ((sinoToWitTree (2 ^ W) (simdMaskHi W (nbFn q)) (simdMaskLow W (nbFn q)) (2 ^ (W - 1))
      (simdMaskRound W (shiftFn q) (nbFn q)) (simdMaskKeep W (shiftFn q) (nbFn q)) (2 ^ shiftFn q)
      (adjLo Bsub qsub ia q) (adjSpan Bsub qsub ia q) 9 0 (runBrady (2 ^ W) 9 (colHP q))).get 9 r)
      ((v_0 * Bsub + ib * (Bsub / qsub) + bOffFn q - q * u_0 - (Bsub + 5)) - bradyOff 9 r u_0)
  let wHM : ℕ → ℕ → ℕ := fun q r =>
    lane W ((sinoToWitTree (2 ^ W) (simdMaskHi W (nbFn q)) (simdMaskLow W (nbFn q)) (2 ^ (W - 1))
      (simdMaskRound W (shiftFn q) (nbFn q)) (simdMaskKeep W (shiftFn q) (nbFn q)) (2 ^ shiftFn q)
      (adjLo Bsub qsub ia q) (adjSpan Bsub qsub ia q) 9 0 (runBrady (2 ^ W) 9 (colHM q))).get 9 r)
      (((399 - v_0) * Bsub + (qsub - 1 - ib) * (Bsub / qsub) + bOffFn q - q * u_0 - (Bsub + 5)) - bradyOff 9 r u_0)
  let wVP : ℕ → ℕ → ℕ := fun q r =>
    lane W ((sinoToWitTree (2 ^ W) (simdMaskHi W (nbFn q)) (simdMaskLow W (nbFn q)) (2 ^ (W - 1))
      (simdMaskRound W (shiftFn q) (nbFn q)) (simdMaskKeep W (shiftFn q) (nbFn q)) (2 ^ shiftFn q)
      (adjLo Bsub qsub ib q) (adjSpan Bsub qsub ib q) 9 0 (runBrady (2 ^ W) 9 (colVP q))).get 9 r)
      ((u_0 * Bsub + ia * (Bsub / qsub) + bOffFn q - q * v_0 - (Bsub + 5)) - bradyOff 9 r v_0)
  let wVM : ℕ → ℕ → ℕ := fun q r =>
    lane W ((sinoToWitTree (2 ^ W) (simdMaskHi W (nbFn q)) (simdMaskLow W (nbFn q)) (2 ^ (W - 1))
      (simdMaskRound W (shiftFn q) (nbFn q)) (simdMaskKeep W (shiftFn q) (nbFn q)) (2 ^ shiftFn q)
      (adjLo Bsub qsub ib q) (adjSpan Bsub qsub ib q) 9 0 (runBrady (2 ^ W) 9 (colVM q))).get 9 r)
      (((399 - u_0) * Bsub + (qsub - 1 - ia) * (Bsub / qsub) + bOffFn q - q * v_0 - (Bsub + 5)) - bradyOff 9 r v_0)
  set totW : ℕ := ∑ q ∈ Finset.range Bsub,
    mulFn q * ∑ r ∈ Finset.range 511, (wHP q r ^ 2 + wHM q r ^ 2 + wVP q r ^ 2 + wVM q r ^ 2)
  have hTotLe : totW ≤
      ∑ q ∈ Finset.range Bsub,
        let NB := nbFn q; let B_off := bOffFn q; let S := shiftFn q
        let M_hi := simdMaskHi W NB; let M_low := simdMaskLow W NB
        let M_round := simdMaskRound W S NB; let M_keep := simdMaskKeep W S NB
        let sqFn := simdSqFast K (2 ^ K - 1) (simdMaskOne W NB)
        let tHP := sinoToWitTree (2 ^ W) M_hi M_low (2 ^ (W - 1)) M_round M_keep (2 ^ S)
          (adjLo Bsub qsub ia q) (adjSpan Bsub qsub ia q) 9 0 (runBrady (2 ^ W) 9 (colHP q))
        let tHM := sinoToWitTree (2 ^ W) M_hi M_low (2 ^ (W - 1)) M_round M_keep (2 ^ S)
          (adjLo Bsub qsub ia q) (adjSpan Bsub qsub ia q) 9 0 (runBrady (2 ^ W) 9 (colHM q))
        let tVP := sinoToWitTree (2 ^ W) M_hi M_low (2 ^ (W - 1)) M_round M_keep (2 ^ S)
          (adjLo Bsub qsub ib q) (adjSpan Bsub qsub ib q) 9 0 (runBrady (2 ^ W) 9 (colVP q))
        let tVM := sinoToWitTree (2 ^ W) M_hi M_low (2 ^ (W - 1)) M_round M_keep (2 ^ S)
          (adjLo Bsub qsub ib q) (adjSpan Bsub qsub ib q) 9 0 (runBrady (2 ^ W) 9 (colVM q))
        mulFn q *
          (lane W ((runAdjointBrady (2 ^ W) 9 (tHP.map sqFn)).get 9 u_0)
              (v_0 * Bsub + ib * (Bsub / qsub) + B_off - q * u_0 - (Bsub + 5)) +
           lane W ((runAdjointBrady (2 ^ W) 9 (tHM.map sqFn)).get 9 u_0)
              ((399 - v_0) * Bsub + (qsub - 1 - ib) * (Bsub / qsub) + B_off - q * u_0 - (Bsub + 5)) +
           lane W ((runAdjointBrady (2 ^ W) 9 (tVP.map sqFn)).get 9 v_0)
              (u_0 * Bsub + ia * (Bsub / qsub) + B_off - q * v_0 - (Bsub + 5)) +
           lane W ((runAdjointBrady (2 ^ W) 9 (tVM.map sqFn)).get 9 v_0)
              ((399 - u_0) * Bsub + (qsub - 1 - ia) * (Bsub / qsub) + B_off - q * v_0 - (Bsub + 5))) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hqLt := Finset.mem_range.mp hq
    apply Nat.mul_le_mul_left
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (hHP.2 q hqLt) (hHM_adj q hqLt)) (hVP.2 q hqLt)) (hVM_adj q hqLt)
  have hStrictW : 3 * 1000000000 * totW < 9869604401 * (511 * Bsub) * (400 * 10000) ^ 2 * 65536 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hTotLe) hStrictAdj
  refine alphaRho_gridDensity_lt_one_of_weightedBradyQuad (by omega) grid gridT hT
    shiftFn mulFn hMulSound wHP wHM wVP wVM ?_ ?_ ?_ ?_ hStrictW
  · exact fun q hq r hr s hl hh => hHP.1 q hq r hr s hl.le hh.le
  · intro q hq r hr s hl hh
    have hsPos : 0 < s := lt_of_le_of_lt (by positivity) hl
    exact pH_gridDensity400_le_of_open_y (mirrorYGrid 400 grid) x yM_lo yM_hi (1 - y) s
      (((wHM q r * 2 ^ shiftFn q : ℕ) : ℝ) / ((400 * 10000 * (2555 * (2 * q + 1)) : ℕ) : ℝ))
      hyM_lt h1y_lo.le h1y_hi hsPos.ne'
      (fun y' hy'L hy'H => hHM_open y' hy'L hy'H q hq r hr s hl.le hh.le)
  · exact fun q hq r hr s hl hh => hVP.1 q hq r hr s hl.le hh.le
  · intro q hq r hr s hl hh
    have hsPos : 0 < s := lt_of_le_of_lt (by positivity) hl
    exact pH_gridDensity400_le_of_open_y (mirrorYGrid 400 gridT) y xM_lo xM_hi (1 - x) s
      (((wVM q r * 2 ^ shiftFn q : ℕ) : ℝ) / ((400 * 10000 * (2555 * (2 * q + 1)) : ℕ) : ℝ))
      hxM_lt h1x_lo.le h1x_hi hsPos.ne'
      (fun x' hx'L hx'H => hVM_open x' hx'L hx'H q hq r hr s hl.le hh.le)

end NoThreeInLine.Continuum.PureBradyRadon
