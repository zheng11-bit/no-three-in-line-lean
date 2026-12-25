import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure-Kernel GMP-SIMD Arithmetic & Exact Kronecker Convolution (`PureGmpSimd`)

Exploits Lean 4's trusted C++ GMP `Nat` kernel primitives (`Nat.add`, `Nat.sub`, `Nat.mul`,
`Nat.div`, `Nat.mod`, `Nat.land`, `Nat.ble`) to execute **vectorized SIMD inequalities,
exact multi-hundred-thousand-point convolutions, and parallel squarings** directly inside
the Lean 4 kernel (`rfl` / `decide`) with **ZERO `native_decide`**, **ZERO `Lean.ofReduceBool`**,
and **strictly standard axioms (`[propext, Classical.choice, Quot.sound]`)**!

Key soundness theorems proved here:
1. `lane_packLanes`: exact lane extraction from radix-`2^W` packed `Nat`s;
2. `simd_lt_half_of_land_eq_zero`: `Nat.land X M_hi = 0` certifies `∀ i < n, lane W X i < 2^(W-1)`
   in a single GMP bitwise AND;
3. `simd_le_of_land`: SWAR subtraction `Nat.land ((B + M_hi) - A) M_hi = M_hi` certifies
   `∀ i < n, lane W A i ≤ lane W B i` across all `n` lanes simultaneously in a single GMP op;
4. `lane_mul_packLanes`: exact Kronecker convolution via a single GMP `Nat.mul`;
5. `lane_simdSq`: bit-sliced parallel squaring of all `n` lanes in `K` GMP bitwise ops!
-/

namespace NoThreeInLine.Continuum.PureGmpSimd

open scoped BigOperators

/-! ### 1. Fast Kernel Helpers (`powBin`, `repLanes`) Avoiding `exponentiation.threshold` -/

/-- Binary exponentiation via `Nat.mul` only (bypasses Lean's `exponentiation.threshold` warning
    while executing natively in GMP inside the kernel!). -/
def powBin (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e =>
    if e = 0 then 1
    else
      let h := powBin b f (e / 2)
      let sq := h * h
      if e % 2 = 1 then sq * b else sq

theorem powBin_eq_pow (b : ℕ) : ∀ (f e : ℕ), e < 2 ^ f → powBin b f e = b ^ e
  | 0, e, he => by
    have h0 : e = 0 := by omega
    subst h0; simp [powBin]
  | f + 1, e, he => by
    unfold powBin
    split_ifs with h0 h1
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [powBin_eq_pow b f (e / 2) hlt]
      have hEq : e = (e / 2) * 2 + 1 := by omega
      conv_rhs => rw [hEq]
      rw [pow_succ, pow_mul, sq]
    · have hlt : e / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [powBin_eq_pow b f (e / 2) hlt]
      have hEq : e = (e / 2) * 2 := by omega
      conv_rhs => rw [hEq]
      rw [pow_mul, sq]

/-- Repeated squaring `base ^ (2 ^ k)` using `Nat.mul` only. -/
def powBase2 (base : ℕ) : ℕ → ℕ
  | 0 => base
  | k + 1 => let x := powBase2 base k; x * x

theorem powBase2_eq (base : ℕ) : ∀ k : ℕ, powBase2 base k = base ^ (2 ^ k)
  | 0 => by simp [powBase2]
  | k + 1 => by
    simp only [powBase2, powBase2_eq base k]
    rw [← pow_add, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring]

/-- Tree-doubling lane broadcaster: builds `∑ i ∈ Finset.range (2^k), val * base^i` in `k` GMP ops! -/
def repLanes (val base : ℕ) : ℕ → ℕ
  | 0 => val
  | k + 1 =>
    let half := repLanes val base k
    half + half * powBase2 base k

theorem repLanes_eq (val base : ℕ) : ∀ k : ℕ,
    repLanes val base k = ∑ i ∈ Finset.range (2 ^ k), val * base ^ i
  | 0 => by simp [repLanes]
  | k + 1 => by
    simp only [repLanes, repLanes_eq val base k, powBase2_eq]
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring, Finset.sum_range_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add]; ring

/-! ### 2. Radix-`2^W` Lane Packing & Extraction -/

/-- Extract the `i`-th `W`-bit lane of a packed `Nat` `X`. -/
def lane (W X i : ℕ) : ℕ :=
  (X / 2 ^ (W * i)) % 2 ^ W

lemma lane_lt (W X i : ℕ) : lane W X i < 2 ^ W :=
  Nat.mod_lt _ (Nat.two_pow_pos W)

/-- Pack `n` lanes `f 0, ..., f (n-1)` into a single `Nat` in radix `2^W`. -/
def packLanes (W n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, f i * (2 ^ W) ^ i

lemma packLanes_lt {W : ℕ} (f : ℕ → ℕ) :
    ∀ n : ℕ, (∀ i < n, f i < 2 ^ W) → packLanes W n f < (2 ^ W) ^ n
  | 0, _ => by simp [packLanes]
  | n + 1, hf => by
    unfold packLanes
    rw [Finset.sum_range_succ]
    have hIH : packLanes W n f < (2 ^ W) ^ n :=
      packLanes_lt f n (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hLast : f n + 1 ≤ 2 ^ W := hf n (Nat.lt_succ_self n)
    have hMul : (f n + 1) * (2 ^ W) ^ n ≤ 2 ^ W * (2 ^ W) ^ n :=
      Nat.mul_le_mul_right _ hLast
    have hPow : 2 ^ W * (2 ^ W) ^ n = (2 ^ W) ^ (n + 1) := by rw [pow_succ, mul_comm]
    unfold packLanes at hIH
    linarith

lemma packLanes_split {W n k : ℕ} (hk : k ≤ n) (f : ℕ → ℕ) :
    packLanes W n f =
      packLanes W k f + (2 ^ W) ^ k * packLanes W (n - k) (fun j => f (k + j)) := by
  unfold packLanes
  have hEq : n = k + (n - k) := by omega
  conv_lhs => rw [hEq]
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]; ring

theorem lane_packLanes {W n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ W) {i : ℕ} (hi : i < n) :
    lane W (packLanes W n f) i = f i := by
  unfold lane
  rw [show 2 ^ (W * i) = (2 ^ W) ^ i by rw [pow_mul]]
  have h1 := packLanes_split (W := W) (le_of_lt hi) f
  have h2 := packLanes_split (W := W) (show 1 ≤ n - i by omega) (fun j => f (i + j))
  have hLow : packLanes W i f < (2 ^ W) ^ i :=
    packLanes_lt f i (fun j hj => hf j (lt_trans hj hi))
  have hOne : packLanes W 1 (fun j => f (i + j)) = f i := by simp [packLanes]
  rw [hOne] at h2
  rw [h1, h2]
  set B := (2 ^ W) ^ i
  have hBPos : 0 < B := pow_pos (Nat.two_pow_pos W) i
  set Q := packLanes W (n - i - 1) (fun j => f (i + (1 + j)))
  have hRewrite : packLanes W i f + B * (f i + (2 ^ W) ^ 1 * Q) =
      packLanes W i f + (f i + 2 ^ W * Q) * B := by ring
  rw [hRewrite, Nat.add_mul_div_right _ _ hBPos, Nat.div_eq_of_lt hLow, zero_add]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf i hi)]

lemma lane_packLanes_ge {W n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ W) {i : ℕ} (hi : n ≤ i) :
    lane W (packLanes W n f) i = 0 := by
  unfold lane
  have hLt : packLanes W n f < 2 ^ (W * i) := by
    calc packLanes W n f < (2 ^ W) ^ n := packLanes_lt f n hf
      _ ≤ (2 ^ W) ^ i := Nat.pow_le_pow_right (Nat.two_pow_pos W) hi
      _ = 2 ^ (W * i) := by rw [pow_mul]
  rw [Nat.div_eq_of_lt hLt, Nat.zero_mod]

/-- Exact lane-by-lane reconstruction: any `X < (2^W)^n` equals `packLanes W n (lane W X)`! -/
theorem packLanes_lane_eq {W : ℕ} :
    ∀ (n X : ℕ), X < (2 ^ W) ^ n → packLanes W n (lane W X) = X
  | 0, X, hX => by
    have : X = 0 := by simp at hX; omega
    subst this; simp [packLanes]
  | n + 1, X, hX => by
    unfold packLanes
    rw [Finset.sum_range_succ]
    set B := (2 ^ W) ^ n
    have hBPos : 0 < B := pow_pos (Nat.two_pow_pos W) n
    have hDivLt : X / B < 2 ^ W := by
      rw [Nat.div_lt_iff_lt_mul hBPos]
      simpa [pow_succ, mul_comm] using hX
    have hModLt : X % B < B := Nat.mod_lt X hBPos
    have hLaneEq : ∀ i ∈ Finset.range n, lane W X i = lane W (X % B) i := fun i hi => by
      have hin : i < n := Finset.mem_range.mp hi
      unfold lane
      have hDiv : 2 ^ (W * i) ∣ B := by
        rw [show 2 ^ (W * i) = (2 ^ W) ^ i by rw [pow_mul]]
        exact pow_dvd_pow _ hin.le
      rcases hDiv with ⟨c, hc⟩
      have hc2 : 2 ^ W ∣ c := by
        have h1 : (2 ^ W) ^ (i + 1) ∣ B := pow_dvd_pow _ hin
        rw [pow_succ] at h1
        have hPos : 0 < (2 ^ W) ^ i := pow_pos (Nat.two_pow_pos W) i
        have hEqB : B = (2 ^ W) ^ i * c := by simpa [pow_mul] using hc
        rcases h1 with ⟨d, hd⟩
        refine ⟨d, ?_⟩
        have : (2 ^ W) ^ i * c = (2 ^ W) ^ i * (2 ^ W * d) := by
          rw [← hEqB, hd]; ring
        exact Nat.eq_of_mul_eq_mul_left hPos this
      rcases hc2 with ⟨d, rfl⟩
      have hPowPos : 0 < 2 ^ (W * i) := Nat.two_pow_pos _
      have hStep : X = X % B + (2 ^ W * (d * (X / B))) * 2 ^ (W * i) := by
        calc X = X % B + B * (X / B) := (Nat.mod_add_div X B).symm
          _ = X % B + (2 ^ (W * i) * (2 ^ W * d)) * (X / B) := by rw [hc]
          _ = X % B + (2 ^ W * (d * (X / B))) * 2 ^ (W * i) := by ring
      conv_lhs => rw [hStep]
      rw [Nat.add_mul_div_right _ _ hPowPos, Nat.add_mul_mod_self_left]
    have hSumEq : (∑ i ∈ Finset.range n, lane W X i * (2 ^ W) ^ i) = packLanes W n (lane W (X % B)) :=
      Finset.sum_congr rfl fun i hi => by rw [hLaneEq i hi]
    rw [hSumEq, packLanes_lane_eq n (X % B) hModLt]
    have hTop : lane W X n = X / B := by
      unfold lane
      rw [show 2 ^ (W * n) = B by dsimp only [B]; rw [pow_mul]]
      exact Nat.mod_eq_of_lt hDivLt
    rw [hTop, mul_comm (X / B) B, Nat.mod_add_div]

/-! ### 3. Bitwise Guard Masks & SWAR Parallel Inequalities (`simd_le_of_land`) -/

/-- Guard-bit mask `M_hi`: bit `W - 1` set to `1` in every lane `0 ≤ i < n`. -/
def simdMaskHi (W n : ℕ) : ℕ :=
  packLanes W n (fun _ => 2 ^ (W - 1))

lemma testBit_lane {W X i b : ℕ} (hb : b < W) :
    Nat.testBit (lane W X i) b = Nat.testBit X (W * i + b) := by
  unfold lane
  rw [Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and, Nat.testBit_div_two_pow]
  congr 1; omega

lemma testBit_simdMaskHi {W n i : ℕ} (hW : 1 ≤ W) (hi : i < n) :
    Nat.testBit (simdMaskHi W n) (W * i + (W - 1)) = true := by
  have hLt : 2 ^ (W - 1) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [← testBit_lane (by omega : W - 1 < W)]
  unfold simdMaskHi
  rw [lane_packLanes (fun _ _ => hLt) hi, Nat.testBit_two_pow_self]

lemma testBit_land_eq (a b k : ℕ) :
    Nat.testBit (Nat.land a b) k = (Nat.testBit a k && Nat.testBit b k) :=
  Nat.testBit_and a b k

/-- **SIMD Guard-Bit Check**: `Nat.land X (simdMaskHi W n) = 0` proves `∀ i < n, lane W X i < 2^(W-1)`! -/
theorem simd_lt_half_of_land_eq_zero {W n X : ℕ} (hW : 1 ≤ W)
    (hLand : Nat.land X (simdMaskHi W n) = 0) :
    ∀ i < n, lane W X i < 2 ^ (W - 1) := by
  intro i hi
  have hBit0 : Nat.testBit (lane W X i) (W - 1) = false := by
    rw [testBit_lane (by omega : W - 1 < W)]
    have h := congrArg (fun z => Nat.testBit z (W * i + (W - 1))) hLand
    rw [testBit_land_eq, testBit_simdMaskHi hW hi, Bool.and_true, Nat.zero_testBit] at h
    exact h
  have hLtW : lane W X i < 2 ^ W := lane_lt W X i
  set q := lane W X i / 2 ^ (W - 1)
  have hDivLt2 : q < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (W - 1))]
    have hPow : 2 * 2 ^ (W - 1) = 2 ^ W := by
      rw [mul_comm, ← pow_succ, show W - 1 + 1 = W by omega]
    omega
  have hMod2 : q % 2 = 0 := by
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two] at hBit0
    change q % 2 = 0
    omega
  have hDiv0 : q = 0 := by
    rw [← Nat.mod_eq_of_lt hDivLt2]
    exact hMod2
  by_contra hGe; push Not at hGe
  have hPos : 1 ≤ q := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hGe)
  omega

/-- **SWAR PARALLEL INEQUALITY THEOREM (`simd_le_of_land`)**:
    In a SINGLE GMP bitwise AND (`Nat.land ((B + M_hi) - A) M_hi = M_hi`), proves
    `lane W A i ≤ lane W B i` for ALL `i < n` simultaneously! -/
theorem simd_le_of_land {W n A B : ℕ} (hW : 1 ≤ W)
    (hABnd : A < (2 ^ W) ^ n) (hBBnd : B < (2 ^ W) ^ n)
    (hAHalf : ∀ i < n, lane W A i < 2 ^ (W - 1))
    (hBHalf : ∀ i < n, lane W B i < 2 ^ (W - 1))
    (hCheck : Nat.land ((B + simdMaskHi W n) - A) (simdMaskHi W n) = simdMaskHi W n) :
    ∀ i < n, lane W A i ≤ lane W B i := by
  -- Prove by strong induction on `i < n`, maintaining exact low-`i`-lane subtraction with zero borrow!
  have hPowHalf : 2 ^ (W - 1) + 2 ^ (W - 1) = 2 ^ W := by
    rw [← two_mul, mul_comm, ← pow_succ, show W - 1 + 1 = W by omega]
  have hInd : ∀ m ≤ n,
      (∀ i < m, lane W A i ≤ lane W B i) ∧
      packLanes W m (lane W A) ≤ packLanes W m (lane W B) + simdMaskHi W m := by
    intro m hm
    induction m with
    | zero => exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), by simp [packLanes, simdMaskHi]⟩
    | succ m ih =>
      rcases ih (Nat.le_of_succ_le hm) with ⟨hPrev, _⟩
      -- Decompose `A`, `B`, `M_hi` at index `m`:
      have hAeq := packLanes_lane_eq n A hABnd
      have hBeq := packLanes_lane_eq n B hBBnd
      have hASp := packLanes_split (W := W) (Nat.le_of_succ_le hm) (lane W A)
      have hBSp := packLanes_split (W := W) (Nat.le_of_succ_le hm) (lane W B)
      have hMSp := packLanes_split (W := W) (Nat.le_of_succ_le hm) (fun _ => 2 ^ (W - 1))
      -- Low `m` lanes satisfy `A_low ≤ B_low + M_low` with exact difference `< (2^W)^m`!
      set A_lo := packLanes W m (lane W A)
      set B_lo := packLanes W m (lane W B)
      set M_lo := packLanes W m (fun _ => 2 ^ (W - 1))
      have hDiffLo : A_lo ≤ B_lo + M_lo ∧ (B_lo + M_lo) - A_lo < (2 ^ W) ^ m := by
        have hEqDiff : B_lo + M_lo = A_lo + packLanes W m (fun j => lane W B j + 2 ^ (W - 1) - lane W A j) := by
          dsimp only [A_lo, B_lo, M_lo]; unfold packLanes
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j < m := Finset.mem_range.mp hj
          have hle := hPrev j hjm
          have : lane W A j + (lane W B j + 2 ^ (W - 1) - lane W A j) = lane W B j + 2 ^ (W - 1) :=
            Nat.add_sub_of_le (le_trans hle (Nat.le_add_right _ _))
          calc (lane W B j * (2 ^ W) ^ j + 2 ^ (W - 1) * (2 ^ W) ^ j)
              = (lane W B j + 2 ^ (W - 1)) * (2 ^ W) ^ j := by ring
            _ = (lane W A j + (lane W B j + 2 ^ (W - 1) - lane W A j)) * (2 ^ W) ^ j := by rw [this]
            _ = lane W A j * (2 ^ W) ^ j + (lane W B j + 2 ^ (W - 1) - lane W A j) * (2 ^ W) ^ j := by ring
        have hBound : packLanes W m (fun j => lane W B j + 2 ^ (W - 1) - lane W A j) < (2 ^ W) ^ m :=
          packLanes_lt _ m fun j hj => by
            have := hBHalf j (lt_trans hj hm); omega
        have hEqDiff2 := hEqDiff
        omega
      -- Now look at lane `m` of `(B + M_hi) - A`:
      -- Let `A_hi = packLanes (n - m) (lane A (m + ·))`, `B_hi = ...`, `M_hi' = ...`.
      set A_hi := packLanes W (n - m) (fun j => lane W A (m + j))
      set B_hi := packLanes W (n - m) (fun j => lane W B (m + j))
      set M_hi' := packLanes W (n - m) (fun _ => 2 ^ (W - 1))
      set Bm := (2 ^ W) ^ m
      have hBmPos : 0 < Bm := pow_pos (Nat.two_pow_pos W) m
      have hSubEq : (B + simdMaskHi W n) - A =
          ((B_lo + M_lo) - A_lo) + Bm * ((B_hi + M_hi') - A_hi) := by
        have hA' : A = A_lo + Bm * A_hi := by rw [← hAeq]; exact hASp
        have hB' : B = B_lo + Bm * B_hi := by rw [← hBeq]; exact hBSp
        have hM' : simdMaskHi W n = M_lo + Bm * M_hi' := hMSp
        rw [hA', hB', hM']
        have hStep1 : (B_lo + Bm * B_hi) + (M_lo + Bm * M_hi') =
            (B_lo + M_lo) + Bm * (B_hi + M_hi') := by ring
        rw [hStep1]
        by_cases hGe : A_hi ≤ B_hi + M_hi'
        · have h1 := hDiffLo.1
          have h2 : Bm * A_hi ≤ Bm * (B_hi + M_hi') := Nat.mul_le_mul_left Bm hGe
          have hAdd : (B_lo + M_lo - A_lo) + Bm * (B_hi + M_hi' - A_hi) + (A_lo + Bm * A_hi) =
              (B_lo + M_lo) + Bm * (B_hi + M_hi') := by
            have : Bm * (B_hi + M_hi' - A_hi) + Bm * A_hi = Bm * (B_hi + M_hi') := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hGe]
            omega
          omega
        · -- If `B_hi + M_hi' < A_hi`, then `(B + M) - A = 0` since `B_lo + M_lo - A_lo < Bm`, contradicting bit `m` = true!
          have hLtHi : B_hi + M_hi' + 1 ≤ A_hi := by omega
          have hZero : (B_lo + M_lo) + Bm * (B_hi + M_hi') ≤ A_lo + Bm * A_hi := by
            have h1 : Bm * (B_hi + M_hi' + 1) ≤ Bm * A_hi := Nat.mul_le_mul_left Bm hLtHi
            have h2 := hDiffLo.2
            have : Bm * (B_hi + M_hi' + 1) = Bm * (B_hi + M_hi') + Bm := by ring
            omega
          have hAllZ : (B + simdMaskHi W n) - A = 0 := by
            rw [hA', hB', hM', hStep1]; exact Nat.sub_eq_zero_of_le hZero
          exfalso
          have hBit := congrArg (fun z => Nat.testBit z (W * m + (W - 1))) hCheck
          rw [hAllZ, testBit_land_eq, Nat.zero_testBit, Bool.false_and, testBit_simdMaskHi hW hm] at hBit
          exact Bool.false_ne_true hBit
      -- Extract lane `m` of `(B + M_hi) - A`:
      have hLaneM : lane W ((B + simdMaskHi W n) - A) m = ((B_hi + M_hi') - A_hi) % 2 ^ W := by
        unfold lane
        rw [hSubEq, show 2 ^ (W * m) = Bm by dsimp only [Bm]; rw [pow_mul]]
        rw [mul_comm Bm, Nat.add_mul_div_right _ _ hBmPos, Nat.div_eq_of_lt hDiffLo.2, zero_add]
      -- And its bit `W - 1` MUST be `true`!
      have hBitM : Nat.testBit (lane W ((B + simdMaskHi W n) - A) m) (W - 1) = true := by
        rw [testBit_lane (by omega : W - 1 < W)]
        have h := congrArg (fun z => Nat.testBit z (W * m + (W - 1))) hCheck
        rw [testBit_land_eq, testBit_simdMaskHi hW hm, Bool.and_true] at h
        exact h
      -- Now split `A_hi`, `B_hi`, `M_hi'` at their 0-th lane (`lane m`)!
      have hNmPos : 1 ≤ n - m := by omega
      have hAhi0 : A_hi % 2 ^ W = lane W A m := by
        have := lane_packLanes (W := W) (n := n - m) (f := fun j => lane W A (m + j))
          (fun j _ => lane_lt W A (m + j)) (i := 0) (by omega)
        simpa [A_hi, lane, Nat.add_zero] using this
      have hBhi0 : B_hi % 2 ^ W = lane W B m := by
        have := lane_packLanes (W := W) (n := n - m) (f := fun j => lane W B (m + j))
          (fun j _ => lane_lt W B (m + j)) (i := 0) (by omega)
        simpa [B_hi, lane, Nat.add_zero] using this
      have hMhi0 : M_hi' % 2 ^ W = 2 ^ (W - 1) := by
        have := lane_packLanes (W := W) (n := n - m) (f := fun _ => 2 ^ (W - 1))
          (fun _ _ => by omega) (i := 0) (by omega)
        simpa [M_hi', lane] using this
      -- If `lane W B m < lane W A m`, then `(B_hi + M_hi') - A_hi` mod `2^W` is `< 2^(W-1)`, contradicting `hBitM`!
      have hLeM : lane W A m ≤ lane W B m := by
        by_contra hGt; push Not at hGt
        have hAm : lane W A m < 2 ^ (W - 1) := hAHalf m hm
        have hBm : lane W B m < 2 ^ (W - 1) := hBHalf m hm
        -- Express `A_hi = a0 + 2^W * aq`, `B_hi + M_hi' = (b0 + 2^(W-1)) + 2^W * bq`!
        have hAdiv : A_hi = lane W A m + 2 ^ W * (A_hi / 2 ^ W) := by
          rw [← hAhi0, Nat.mod_add_div]
        have hBMdiv : B_hi + M_hi' = (lane W B m + 2 ^ (W - 1)) + 2 ^ W * (B_hi / 2 ^ W + M_hi' / 2 ^ W) := by
          have h1 : B_hi = lane W B m + 2 ^ W * (B_hi / 2 ^ W) := by rw [← hBhi0, Nat.mod_add_div]
          have h2 : M_hi' = 2 ^ (W - 1) + 2 ^ W * (M_hi' / 2 ^ W) := by rw [← hMhi0, Nat.mod_add_div]
          linarith
        -- Notice `a0 ≤ b0 + 2^(W-1)` ALWAYS (since `a0 < 2^(W-1)`), so NO borrow at lane 0!
        have hValLt : ((B_hi + M_hi') - A_hi) % 2 ^ W < 2 ^ (W - 1) := by
          by_cases hQ : A_hi / 2 ^ W ≤ B_hi / 2 ^ W + M_hi' / 2 ^ W
          · have hSub0 : (B_hi + M_hi') - A_hi =
                (lane W B m + 2 ^ (W - 1) - lane W A m) + 2 ^ W * (B_hi / 2 ^ W + M_hi' / 2 ^ W - A_hi / 2 ^ W) := by
              have hMulSub : 2 ^ W * (B_hi / 2 ^ W + M_hi' / 2 ^ W - A_hi / 2 ^ W) + 2 ^ W * (A_hi / 2 ^ W) =
                  2 ^ W * (B_hi / 2 ^ W + M_hi' / 2 ^ W) := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hQ]
              have hLowAdd : (lane W B m + 2 ^ (W - 1) - lane W A m) + lane W A m = lane W B m + 2 ^ (W - 1) := by omega
              refine Nat.sub_eq_of_eq_add ?_
              calc B_hi + M_hi'
                  = (lane W B m + 2 ^ (W - 1)) + 2 ^ W * (B_hi / 2 ^ W + M_hi' / 2 ^ W) := hBMdiv
                _ = ((lane W B m + 2 ^ (W - 1) - lane W A m) + lane W A m) +
                      (2 ^ W * (B_hi / 2 ^ W + M_hi' / 2 ^ W - A_hi / 2 ^ W) + 2 ^ W * (A_hi / 2 ^ W)) := by
                    rw [hLowAdd, hMulSub]
                _ = ((lane W B m + 2 ^ (W - 1) - lane W A m) +
                      2 ^ W * (B_hi / 2 ^ W + M_hi' / 2 ^ W - A_hi / 2 ^ W)) +
                    (lane W A m + 2 ^ W * (A_hi / 2 ^ W)) := by ring
                _ = ((lane W B m + 2 ^ (W - 1) - lane W A m) +
                      2 ^ W * (B_hi / 2 ^ W + M_hi' / 2 ^ W - A_hi / 2 ^ W)) + A_hi := by rw [← hAdiv]
            rw [hSub0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            omega
          · have hSubZ : (B_hi + M_hi') - A_hi = 0 := by
              rw [hBMdiv, hAdiv]
              have h1 : B_hi / 2 ^ W + M_hi' / 2 ^ W + 1 ≤ A_hi / 2 ^ W := by omega
              have h2 : 2 ^ W * (B_hi / 2 ^ W + M_hi' / 2 ^ W + 1) ≤ 2 ^ W * (A_hi / 2 ^ W) :=
                Nat.mul_le_mul_left _ h1
              have h3 : 2 ^ W * (B_hi / 2 ^ W + M_hi' / 2 ^ W + 1) =
                  2 ^ W * (B_hi / 2 ^ W + M_hi' / 2 ^ W) + 2 ^ W := by ring
              omega
            rw [hSubZ, Nat.zero_mod]
            exact Nat.two_pow_pos (W - 1)
        rw [hLaneM] at hBitM
        have hBitF : Nat.testBit (((B_hi + M_hi') - A_hi) % 2 ^ W) (W - 1) = false :=
          Nat.testBit_lt_two_pow hValLt
        rw [hBitF] at hBitM
        exact Bool.false_ne_true hBitM
      refine ⟨fun i hi => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hPrev i hlt
        · exact hLeM
      · unfold simdMaskHi packLanes
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        have h1 : lane W A m * (2 ^ W) ^ m ≤ lane W B m * (2 ^ W) ^ m :=
          Nat.mul_le_mul_right _ hLeM
        have h2 := hDiffLo.1
        dsimp only [A_lo, B_lo, M_lo] at h2
        unfold packLanes at h2
        omega
  exact (hInd n le_rfl).1

/-! ### 4. Exact Kronecker Convolution (`lane_mul_packLanes`) -/

/-- Exact discrete convolution `(f * g)[k] = ∑_{i < n, i ≤ k, k - i < m} f i * g (k - i)`. -/
def discConv (n m : ℕ) (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if i ≤ k ∧ k - i < m then f i * g (k - i) else 0

theorem packLanes_mul_conv_exact {W n m : ℕ} (f g : ℕ → ℕ) :
    packLanes W n f * packLanes W m g = packLanes W (n + m) (discConv n m f g) := by
  unfold packLanes discConv
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hSwap : (∑ k ∈ Finset.range (n + m),
        (∑ i ∈ Finset.range n, if i ≤ k ∧ k - i < m then f i * g (k - i) else 0) * (2 ^ W) ^ k) =
      ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (n + m),
        (if i ≤ k ∧ k - i < m then f i * g (k - i) * (2 ^ W) ^ k else 0) := by
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    exact Finset.sum_comm
  rw [hSwap]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i < n := Finset.mem_range.mp hi
  have hFilt : (∑ k ∈ Finset.range (n + m),
        if i ≤ k ∧ k - i < m then f i * g (k - i) * (2 ^ W) ^ k else 0) =
      ∑ k ∈ (Finset.range (n + m)).filter (fun k => i ≤ k ∧ k - i < m),
        f i * g (k - i) * (2 ^ W) ^ k := (Finset.sum_filter _ _).symm
  rw [hFilt]
  refine Finset.sum_bij (fun j _ => i + j) ?_ ?_ ?_ ?_
  · intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  · intro j₁ _ j₂ _ h; omega
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨_, hle, hlt⟩
    exact ⟨k - i, Finset.mem_range.mpr hlt, by omega⟩
  · intro j _
    simp only [Nat.add_sub_cancel_left, pow_add]
    ring

/-- **EXACT KRONECKER CONVOLUTION EXTRACTION (`lane_mul_packLanes`)**:
    When every convolution output fits in `W` bits, lane `k` of a SINGLE GMP `Nat.mul`
    equals `discConv n m f g k` identically! -/
theorem lane_mul_packLanes {W n m : ℕ} {f g : ℕ → ℕ}
    (hNoCarry : ∀ k < n + m, discConv n m f g k < 2 ^ W) {k : ℕ} (hk : k < n + m) :
    lane W (packLanes W n f * packLanes W m g) k = discConv n m f g k := by
  rw [packLanes_mul_conv_exact]
  exact lane_packLanes hNoCarry hk

/-! ### 5. Bit-Sliced Parallel SIMD Squaring (`simdSq`) -/

/-- One-bit-per-lane mask `M_one = ∑ i ∈ range n, (2^W)^i`. -/
def simdMaskOne (W n : ℕ) : ℕ :=
  packLanes W n (fun _ => 1)

/-- Bit-sliced SIMD squarer: computes `x_i^2` across all `n` lanes simultaneously in `K` GMP ops! -/
def simdSq (W K M_one X : ℕ) : ℕ :=
  ∑ b ∈ Finset.range K,
    2 ^ b * Nat.land X ((Nat.land (X / 2 ^ b) M_one) * (2 ^ K - 1))

private lemma lane_bitSelect {W n K X b : ℕ} (hK : K ≤ W) (hb : b < K)
    (hX : X < (2 ^ W) ^ n) (hXSmall : ∀ i < n, lane W X i < 2 ^ K) {i : ℕ} (hi : i < n) :
    lane W (Nat.land X ((Nat.land (X / 2 ^ b) (simdMaskOne W n)) * (2 ^ K - 1))) i =
      if Nat.testBit (lane W X i) b then lane W X i else 0 := by
  -- Prove bit-by-bit equality for all `j < W`!
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hjW : j < W
  · rw [testBit_lane hjW, testBit_land_eq]
    -- First show `Nat.land (X / 2^b) (simdMaskOne W n) = packLanes W n (fun r => if testBit (lane W X r) b then 1 else 0)`!
    have hBitPack : Nat.land (X / 2 ^ b) (simdMaskOne W n) =
        packLanes W n (fun r => if Nat.testBit (lane W X r) b then 1 else 0) := by
      apply Nat.eq_of_testBit_eq; intro t
      rw [testBit_land_eq, Nat.testBit_div_two_pow]
      set q := t / W; set rem := t % W
      have hWPos : 0 < W := by omega
      have htEq : t = W * q + rem := (Nat.div_add_mod t W).symm
      have hremLt : rem < W := Nat.mod_lt t hWPos
      have hT1 : ∀ k : ℕ, Nat.testBit 1 k = decide (k = 0) := fun k => by
        cases k with
        | zero => rfl
        | succ k => simp [Nat.testBit_succ]
      have hOne : Nat.testBit (simdMaskOne W n) t = (decide (q < n) && decide (rem = 0)) := by
        rw [htEq, ← testBit_lane hremLt]
        unfold simdMaskOne
        by_cases hqn : q < n
        · rw [lane_packLanes (fun _ _ => Nat.one_lt_two_pow (by omega)) hqn, hT1]
          simp [hqn]
        · rw [lane_packLanes_ge (fun _ _ => Nat.one_lt_two_pow (by omega)) (by omega)]
          simp [hqn]
      have hP : Nat.testBit (packLanes W n (fun r => if Nat.testBit (lane W X r) b then 1 else 0)) t =
          (decide (q < n) && decide (rem = 0) && Nat.testBit (lane W X q) b) := by
        rw [htEq, ← testBit_lane hremLt]
        by_cases hqn : q < n
        · rw [lane_packLanes (fun r _ => by split_ifs <;> exact Nat.lt_of_le_of_lt (by omega) (Nat.one_lt_two_pow (by omega))) hqn]
          split_ifs with htb
          · rw [hT1]; simp [hqn, htb]
          · simp [hqn, htb]
        · rw [lane_packLanes_ge (fun r _ => by split_ifs <;> exact Nat.lt_of_le_of_lt (by omega) (Nat.one_lt_two_pow (by omega))) (by omega)]
          simp [hqn]
      rw [hOne, hP]
      by_cases hqn : q < n
      · by_cases hrem0 : rem = 0
        · rw [hrem0] at htEq ⊢
          have h1 : W * q + 0 + b = W * q + b := by omega
          rw [htEq, h1, ← testBit_lane (lt_of_lt_of_le hb hK)]
          simp [hqn]
        · simp [hqn, hrem0]
      · simp [hqn]
    rw [hBitPack]
    -- Multiply `packLanes` by `2^K - 1`: distributes into every lane!
    have hMulDist : packLanes W n (fun r => if Nat.testBit (lane W X r) b then 1 else 0) * (2 ^ K - 1) =
        packLanes W n (fun r => if Nat.testBit (lane W X r) b then 2 ^ K - 1 else 0) := by
      unfold packLanes; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only; split_ifs <;> ring
    rw [hMulDist, ← testBit_lane hjW, ← testBit_lane hjW]
    have hMaskLt : ∀ r < n, (if Nat.testBit (lane W X r) b then 2 ^ K - 1 else 0) < 2 ^ W := fun r _ => by
      have hKW : 2 ^ K ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hK
      have hKPos : 0 < 2 ^ K := Nat.two_pow_pos K
      have hWPos2 : 0 < 2 ^ W := Nat.two_pow_pos W
      split_ifs <;> omega
    rw [lane_packLanes hMaskLt hi]
    split_ifs with htb
    · by_cases hjK : j < K
      · have hAll1 : Nat.testBit (2 ^ K - 1) j = true := by
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hjK
        rw [hAll1, Bool.and_true]
      · have hBit0 : Nat.testBit (lane W X i) j = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hXSmall i hi) (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [hBit0, Bool.false_and]
    · simp
  · have h1 : Nat.testBit (lane W (Nat.land X ((Nat.land (X / 2 ^ b) (simdMaskOne W n)) * (2 ^ K - 1))) i) j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt W _ i) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : Nat.testBit (if Nat.testBit (lane W X i) b then lane W X i else 0) j = false := by
      split_ifs
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt W X i) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      · simp
    rw [h1, h2]

/-- **EXACT PARALLEL SIMD SQUARING (`lane_simdSq`)**:
    When `lane W X i < 2^K` with `2 * K ≤ W`, lane `i` of `simdSq W K (simdMaskOne W n) X`
    equals `(lane W X i) ^ 2` identically for ALL `i < n` simultaneously! -/
theorem lane_simdSq {W n K X : ℕ} (h2K : 2 * K ≤ W)
    (hX : X < (2 ^ W) ^ n) (hXSmall : ∀ i < n, lane W X i < 2 ^ K) {i : ℕ} (hi : i < n) :
    lane W (simdSq W K (simdMaskOne W n) X) i = (lane W X i) ^ 2 := by
  have hK : K ≤ W := by omega
  -- Rewrite each summand as `packLanes` and sum!
  have hEach : ∀ b ∈ Finset.range K,
      2 ^ b * Nat.land X ((Nat.land (X / 2 ^ b) (simdMaskOne W n)) * (2 ^ K - 1)) =
      packLanes W n (fun r => 2 ^ b * (if Nat.testBit (lane W X r) b then lane W X r else 0)) := fun b hb => by
    have hbt : b < K := Finset.mem_range.mp hb
    have hLandLt : Nat.land X ((Nat.land (X / 2 ^ b) (simdMaskOne W n)) * (2 ^ K - 1)) < (2 ^ W) ^ n :=
      lt_of_le_of_lt (Nat.and_le_left (n := X) (m := (Nat.land (X / 2 ^ b) (simdMaskOne W n)) * (2 ^ K - 1))) hX
    have hP := packLanes_lane_eq n _ hLandLt
    rw [← hP]; unfold packLanes; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [lane_bitSelect hK hbt hX hXSmall (Finset.mem_range.mp hr)]; ring
  have hSumPack : simdSq W K (simdMaskOne W n) X =
      packLanes W n (fun r => ∑ b ∈ Finset.range K, 2 ^ b * (if Nat.testBit (lane W X r) b then lane W X r else 0)) := by
    unfold simdSq
    rw [Finset.sum_congr rfl hEach]
    unfold packLanes
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
  have hValSq : ∀ r < n,
      (∑ b ∈ Finset.range K, 2 ^ b * (if Nat.testBit (lane W X r) b then lane W X r else 0)) =
      (lane W X r) ^ 2 := fun r hr => by
    have hBin : ∀ (m y : ℕ), y < 2 ^ m →
        (∑ b ∈ Finset.range m, 2 ^ b * (if Nat.testBit y b then 1 else 0)) = y := by
      intro m
      induction m with
      | zero => intro y hy; simp at hy; simp [hy]
      | succ m ih =>
        intro y hy
        rw [Finset.sum_range_succ']
        have hDivLt : y / 2 < 2 ^ m := by
          rw [pow_succ, mul_comm] at hy; omega
        have hShift : (∑ b ∈ Finset.range m, 2 ^ (b + 1) * (if Nat.testBit y (b + 1) then 1 else 0)) =
            2 * ∑ b ∈ Finset.range m, 2 ^ b * (if Nat.testBit (y / 2) b then 1 else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Nat.testBit_succ, pow_succ]; ring
        rw [hShift, ih (y / 2) hDivLt]
        simp only [pow_zero, one_mul, Nat.testBit_zero]
        have : (if decide (y % 2 = 1) = true then 1 else 0) = y % 2 := by
          by_cases h : y % 2 = 1 <;> simp [h]; omega
        rw [this]; omega
    have hFactor : (∑ b ∈ Finset.range K, 2 ^ b * (if Nat.testBit (lane W X r) b then lane W X r else 0)) =
        (∑ b ∈ Finset.range K, 2 ^ b * (if Nat.testBit (lane W X r) b then 1 else 0)) * lane W X r := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    rw [hFactor, hBin K (lane W X r) (hXSmall r hr), sq]
  rw [hSumPack]
  have hSqLt : ∀ r < n,
      (∑ b ∈ Finset.range K, 2 ^ b * (if Nat.testBit (lane W X r) b then lane W X r else 0)) < 2 ^ W := fun r hr => by
    rw [hValSq r hr]
    have h1 : lane W X r < 2 ^ K := hXSmall r hr
    calc (lane W X r) ^ 2 < (2 ^ K) ^ 2 := by nlinarith
      _ = 2 ^ (2 * K) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) h2K
  rw [lane_packLanes hSqLt hi, hValSq i hi]

end NoThreeInLine.Continuum.PureGmpSimd
