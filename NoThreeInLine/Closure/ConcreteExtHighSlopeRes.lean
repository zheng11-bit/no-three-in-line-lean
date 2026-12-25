import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteExtFinalDischarge
import NoThreeInLine.Closure.ConcreteConStkTypes
import NoThreeInLine.Closure.ConcreteConSeqHelpers
import NoThreeInLine.Closure.ConcreteMissingHelpers2

/-!
# High-Slope Band-3 Line Open-Site Cap on All Live `Band3RegionRes` (`ConcreteExtHighSlopeRes`)

Supplies the lightweight `rExtExtra := ruleExtHighSlopeLineRes` plugged into
`ConcreteExtFinalDischarge.concretePaperSpecFull_extActual_tail_discharged`, extending
`ruleExtHighSlopeLineOpen` from currently active macro cells `c ∈ spec.A_cur k` to **ALL**
live residue-refined macro/micro regions `reg : Band3RegionRes R0 M_dir m_micro D₀` with
`k ≤ paperRefinedCellExitTick n R0 (band3RegionResCell reg)` — with **ZERO `sorry`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Exact Micro-Square High-Slope Line Intersection Bound (`card_primLinePts_inter_microSquarePts_le`)**:
   `|primLinePts u v ∩ microSquarePts hn hm i j| ≤ 2 * n / (m * RB2) + 1`!
2. **Concrete `ruleExtHighSlopeLineRes` Failure Rule**:
   For every `k ≤ ⌊certMass * n⌋`, every `u ≠ v` with `RB2 < rInfVec (primVec (v - u))`, and every
   `reg : Band3RegionRes R0 M_dir m_micro D₀` with `paperRefinedCellIsLive` and `k ≤ exitTick`:
   `|(st.openSet ∩ primLinePts u v ∩ band3RegionResPts reg)| ≤ 16 * (|primLinePts u v ∩ band3RegionResPts reg| * q̂_sl(k, cell reg) + extMomentOrder n)`!
3. **Complete Super-Polynomial First-Failure Tail (`concretePaperSpecFull_extHighSlopeLineRes_tail_discharged`)**:
   Discharged directly from `concretePaperSpecFull_highSlopeLine_open_packing_tail_sharp` with
   explicit vanishing bound `extHighSlopeLineResTailBound → 0`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Exact High-Slope Line Intersection Bounds on Micro-Squares & `Band3RegionRes` -/

/-- For ANY primitive vector `e = primVec (v - u)` with `RB2 < rInfVec e` and ANY `m × m` micro-square
    `(i, j)`, the intersection `primLinePts u v ∩ microSquarePts hn hm i j` has cardinality
    at most `2 * n / (m * RB2) + 1`! -/
theorem card_primLinePts_inter_microSquarePts_le {n m RB2 : ℕ} (hn : 0 < n) (hm : 0 < m) (hRB2 : 0 < RB2)
    {u v : Fin n × Fin n} (huv : u ≠ v)
    (hGt : RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))))
    (i j : Fin m) :
    ((primLinePts u v ∩ microSquarePts hn hm i j).card : ℝ) ≤
      2 * (n : ℝ) / ((m : ℝ) * (RB2 : ℝ)) + 1 := by
  set S := primLinePts u v ∩ microSquarePts hn hm i j
  by_cases hEmp : S = ∅
  · rw [hEmp, Finset.card_empty, Nat.cast_zero]; positivity
  · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
    have huvVec : ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)) ≠ (0, 0) := by
      intro h0; apply huv
      have h1 : (v.1 : ℤ) = (u.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
      have h2 : (v.2 : ℤ) = (u.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
      exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
    set e := primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))
    have hePrim : IsPrimitiveVec e := isPrimitiveVec_primVec huvVec
    have heInfPos : 0 < rInfVec e := lt_trans hRB2 hGt
    -- Every `w ∈ S` satisfies `det2 e (w - w₀) = 0`, so `w - w₀ = t • e` for a unique integer `t`!
    have hDetW : ∀ w ∈ S, det2 e ((w.1 : ℤ) - (w₀.1 : ℤ), (w.2 : ℤ) - (w₀.2 : ℤ)) = 0 := by
      intro w hw
      have hColW : Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w) :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
      have hCol0 : Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w₀) :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp hw₀).1).2
      have hdW := (collinear_iff_det2_eq_zero _ _ _).mp hColW
      have hd0 := (collinear_iff_det2_eq_zero _ _ _).mp hCol0
      unfold Process.toZ at hdW hd0; dsimp only at hdW hd0
      rw [← mul_primVec_eq ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)), det2_smul_left] at hdW hd0
      have hg : ((gcdVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)) : ℕ) : ℤ) ≠ 0 := by
        exact_mod_cast (gcdVec_pos_of_ne_zero huvVec).ne'
      have hW0 : det2 e ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ)) = 0 := (mul_eq_zero.mp hdW).resolve_left hg
      have h00 : det2 e ((w₀.1 : ℤ) - (u.1 : ℤ), (w₀.2 : ℤ) - (u.2 : ℤ)) = 0 := (mul_eq_zero.mp hd0).resolve_left hg
      unfold det2 at hW0 h00 ⊢; linarith
    -- Coordinate separation inside `microSquarePts hn hm i j` is `≤ n / m`!
    have hCoordDiff : ∀ w ∈ S,
        ((w.1 : ℤ) - (w₀.1 : ℤ)).natAbs ≤ n / m ∧ ((w.2 : ℤ) - (w₀.2 : ℤ)).natAbs ≤ n / m := by
      intro w hw
      have hSqW := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
      have hSq0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw₀).2).2
      have hxW : (m * w.1.1) / n = i.1 := congrArg (fun p : Fin m × Fin m => p.1.1) hSqW
      have hx0 : (m * w₀.1.1) / n = i.1 := congrArg (fun p : Fin m × Fin m => p.1.1) hSq0
      have hyW : (m * w.2.1) / n = j.1 := congrArg (fun p : Fin m × Fin m => p.2.1) hSqW
      have hy0 : (m * w₀.2.1) / n = j.1 := congrArg (fun p : Fin m × Fin m => p.2.1) hSq0
      have hBound : ∀ a b k : ℕ, (m * a) / n = k → (m * b) / n = k → ((a : ℤ) - (b : ℤ)).natAbs ≤ n / m := by
        intro a b k ha hb
        have h1 : k * n ≤ m * a ∧ m * a < k * n + n := by
          have hDiv := Nat.div_add_mod (m * a) n
          have hMod := Nat.mod_lt (m * a) hn
          rw [ha] at hDiv
          have hComm : n * k = k * n := mul_comm n k
          omega
        have h2 : k * n ≤ m * b ∧ m * b < k * n + n := by
          have hDiv := Nat.div_add_mod (m * b) n
          have hMod := Nat.mod_lt (m * b) hn
          rw [hb] at hDiv
          have hComm : n * k = k * n := mul_comm n k
          omega
        have hMul : m * ((a : ℤ) - (b : ℤ)).natAbs < n := by
          by_cases hab : b ≤ a
          · have hAbs : ((a : ℤ) - (b : ℤ)).natAbs = a - b := by omega
            rw [hAbs, Nat.mul_sub]; omega
          · have hAbs : ((a : ℤ) - (b : ℤ)).natAbs = b - a := by omega
            rw [hAbs, Nat.mul_sub]; omega
        exact Nat.le_div_iff_mul_le hm |>.mpr (by rw [mul_comm]; exact hMul.le)
      exact ⟨hBound w.1.1 w₀.1.1 i.1 hxW hx0, hBound w.2.1 w₀.2.1 j.1 hyW hy0⟩
    -- Map each `w ∈ S` injectively to `t ∈ Finset.Icc (-K : ℤ) K` where `K := n / (m * RB2)`!
    let K : ℕ := n / (m * RB2)
    have hExT : ∀ w ∈ S, ∃ t : ℤ, t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) ∧
        (w.1 : ℤ) - (w₀.1 : ℤ) = t * e.1 ∧ (w.2 : ℤ) - (w₀.2 : ℤ) = t * e.2 := by
      intro w hw
      have hDet := hDetW w hw
      have hCop : IsCoprime e.1 e.2 := Int.isCoprime_iff_gcd_eq_one.mpr hePrim
      have hdvd1 : e.1 ∣ (w.1 : ℤ) - (w₀.1 : ℤ) := by
        have h1 : e.1 ∣ e.2 * ((w.1 : ℤ) - (w₀.1 : ℤ)) := by
          refine ⟨(w.2 : ℤ) - (w₀.2 : ℤ), ?_⟩; unfold det2 at hDet; linarith
        exact hCop.dvd_of_dvd_mul_left h1
      have hdvd2 : e.2 ∣ (w.2 : ℤ) - (w₀.2 : ℤ) := by
        have h2 : e.2 ∣ e.1 * ((w.2 : ℤ) - (w₀.2 : ℤ)) := by
          refine ⟨(w.1 : ℤ) - (w₀.1 : ℤ), ?_⟩; unfold det2 at hDet; linarith
        exact hCop.symm.dvd_of_dvd_mul_left h2
      have hEqBoth : ∃ t : ℤ, (w.1 : ℤ) - (w₀.1 : ℤ) = t * e.1 ∧ (w.2 : ℤ) - (w₀.2 : ℤ) = t * e.2 := by
        by_cases he1 : e.1 = 0
        · rcases hdvd2 with ⟨t, ht⟩
          have hw1 : (w.1 : ℤ) - (w₀.1 : ℤ) = 0 := by
            unfold det2 at hDet; rw [he1, zero_mul, zero_sub, neg_eq_zero] at hDet
            have he2 : e.2 ≠ 0 := fun h2 => by
              unfold rInfVec at heInfPos; rw [he1, h2] at heInfPos; simp at heInfPos
            exact (mul_eq_zero.mp hDet).resolve_left he2
          exact ⟨t, by rw [he1, mul_zero, hw1], by linarith⟩
        · rcases hdvd1 with ⟨t, ht⟩
          have hw2 : (w.2 : ℤ) - (w₀.2 : ℤ) = t * e.2 := by
            unfold det2 at hDet
            have h0 : e.1 * ((w.2 : ℤ) - (w₀.2 : ℤ) - t * e.2) = 0 := by rw [ht] at hDet; linarith
            have := (mul_eq_zero.mp h0).resolve_left he1; linarith
          exact ⟨t, by linarith, hw2⟩
      rcases hEqBoth with ⟨t, ht1, ht2⟩
      rcases hCoordDiff w hw with ⟨hdx, hdy⟩
      have htAbs : t.natAbs * rInfVec e ≤ n / m := by
        unfold rInfVec
        have h1 : t.natAbs * e.1.natAbs ≤ n / m := by
          rw [← Int.natAbs_mul, ← ht1]; exact hdx
        have h2 : t.natAbs * e.2.natAbs ≤ n / m := by
          rw [← Int.natAbs_mul, ← ht2]; exact hdy
        rcases max_choice e.1.natAbs e.2.natAbs with hM | hM <;> rw [hM]
        · exact h1
        · exact h2
      have htLeK : t.natAbs ≤ K := by
        dsimp only [K]
        rw [Nat.le_div_iff_mul_le (Nat.mul_pos hm hRB2)]
        have h1 : t.natAbs * RB2 ≤ n / m := le_trans (Nat.mul_le_mul_left _ hGt.le) htAbs
        have h2 : (t.natAbs * RB2) * m ≤ (n / m) * m := Nat.mul_le_mul_right m h1
        have h3 : (n / m) * m ≤ n := Nat.div_mul_le_self n m
        have hEq : t.natAbs * (m * RB2) = (t.natAbs * RB2) * m := by ring
        omega
      refine ⟨t, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ht1, ht2⟩
      · rcases Int.natAbs_eq t with h | h <;> omega
      · rcases Int.natAbs_eq t with h | h <;> omega
    let fMap : {w // w ∈ S} → ℤ := fun w => Classical.choose (hExT w.1 w.2)
    have hfMem : ∀ w : {w // w ∈ S}, fMap w ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) :=
      fun w => (Classical.choose_spec (hExT w.1 w.2)).1
    have hfInj : Function.Injective fMap := by
      intro w₁ w₂ hEq
      have h1 := (Classical.choose_spec (hExT w₁.1 w₁.2)).2
      have h2 := (Classical.choose_spec (hExT w₂.1 w₂.2)).2
      change Classical.choose (hExT w₁.1 w₁.2) = Classical.choose (hExT w₂.1 w₂.2) at hEq
      rw [hEq] at h1
      apply Subtype.ext
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have hCardLe : S.card ≤ (Finset.Icc (-(K : ℤ)) (K : ℤ)).card := by
      calc S.card = Fintype.card {w // w ∈ S} := (Fintype.card_coe S).symm
        _ = (Finset.univ.image fMap).card := (Finset.card_image_of_injective Finset.univ hfInj).symm
        _ ≤ (Finset.Icc (-(K : ℤ)) (K : ℤ)).card :=
            Finset.card_le_card fun z hz => by
              rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩; exact hfMem w
    have hIccCard : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
      rw [Int.card_Icc]; omega
    have hKReal : (K : ℝ) ≤ (n : ℝ) / ((m : ℝ) * (RB2 : ℝ)) := by
      dsimp only [K]
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (by
        have := Nat.div_mul_le_self n (m * RB2)
        simpa [mul_assoc] using this)
    have hCast : (S.card : ℝ) ≤ 2 * (K : ℝ) + 1 := by
      have : S.card ≤ 2 * K + 1 := hIccCard ▸ hCardLe
      exact_mod_cast this
    linarith [show 2 * ((n : ℝ) / ((m : ℝ) * (RB2 : ℝ))) = 2 * (n : ℝ) / ((m : ℝ) * (RB2 : ℝ)) by ring]

/-- Unified high-slope line intersection bound on ANY `Band3RegionRes`:
    - macro cell (`Sum.inl`): `≤ 2 * n / RB2 + 1`;
    - micro-subcell (`Sum.inr`): `≤ 2 * n / (m_micro * RB2) + 1`! -/
theorem card_primLinePts_inter_band3RegionResPts_le {n R0 M_dir RB2 m_micro D₀ : ℕ}
    (hn : 0 < n) (hm : 0 < m_micro) (hRB2 : 0 < RB2)
    {u v : Fin n × Fin n} (huv : u ≠ v)
    (hGt : RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))))
    (reg : Band3RegionRes R0 M_dir m_micro D₀) :
    ((primLinePts u v ∩ band3RegionResPts hn R0 M_dir hm D₀ reg).card : ℝ) ≤
      if reg.1.isRight then 2 * (n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ)) + 1
      else 2 * (n : ℝ) / (RB2 : ℝ) + 1 := by
  have hSubBase : primLinePts u v ∩ band3RegionResPts hn R0 M_dir hm D₀ reg ⊆
      primLinePts u v ∩ band3RegionPts hn R0 M_dir hm reg.1 := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨h1, h2⟩
    refine Finset.mem_inter.mpr ⟨h1, ?_⟩
    rcases reg with ⟨r0, opt⟩
    cases opt with
    | none => exact h2
    | some _ => exact Finset.filter_subset _ _ h2
  rcases reg with ⟨r0, opt⟩
  cases r0 with
  | inl c =>
    simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left))
      (card_primLinePts_le_of_rInf_gt hRB2 huv hGt)
  | inr m =>
    rcases m with ⟨c, ix, iy⟩
    simp only [Sum.isRight_inr, ↓reduceIte]
    have hSubSq : primLinePts u v ∩ band3RegionResPts hn R0 M_dir hm D₀ (Sum.inr (c, ix, iy), opt) ⊆
        primLinePts u v ∩ microSquarePts hn hm ix iy :=
      Finset.Subset.trans hSubBase (Finset.inter_subset_inter_left (microSubCellPts_subset_square hn R0 M_dir hm ⟨c.1, ix, iy⟩))
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubSq))
      (card_primLinePts_inter_microSquarePts_le hn hm hRB2 huv hGt ix iy)

/-! ### 2. Live-Cell `hCancel` & Concrete `ruleExtHighSlopeLineRes` Tail Discharge -/

/-- Exact discharge of `hCancel` for ANY live refined cell `c` and ANY step `j ≤ exitTick c`
    (`j ≤ ⌊certMass * n⌋`), generalizing `concretePaperSpecFull_hCancel_of_pointwiseY` from
    `c ∈ spec.A_cur j` to all live cells! -/
theorem concretePaperSpecFull_hCancel_live_of_pointwiseY_ext {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 δ_Y : ℝ}
    (hδSmall : 2 * (n : ℝ) * δ_Y ≤ 1 / 2)
    (hLipSmall : certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2)
    (j : ℕ) (hj : j ≤ Nat.floor (certMass * (n : ℝ)))
    (c : PaperRefinedCell R0) (hcLive : paperRefinedCellIsLive R0 c)
    (hjEx : j ≤ paperRefinedCellExitTick n R0 c)
    (z : Fin n × Fin n) (hz : z ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    Real.exp (-(∑ i ∈ Finset.range j, (hLowLive spec i z + extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y i z))) ≤
      Real.exp (1 : ℝ) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c := by
  intro hn spec
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hjLe2n : (j : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (j : ℝ) ≤ (Nat.floor (certMass * (n : ℝ)) : ℝ) := Nat.cast_le.mpr hj
    have h2 : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ certMass * (n : ℝ) :=
      Nat.floor_le (by unfold certMass; positivity)
    have h3 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith
  have hCellZ : paperRefinedCellOfPt hn R0 M_dir z = c := (Finset.mem_filter.mp hz).2
  have hStepH : ∀ i ∈ Finset.range j,
      concreteHLowMax C0 uMax eta1 n i +
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 i c * (Real.log (n : ℝ) / (n : ℝ)) - δ_Y ≤
      hLowLive spec i z + extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y i z := by
    intro i hi
    have hiLt : i < j := Finset.mem_range.mp hi
    have hzLive : z ∈ spec.livePts i :=
      mem_livePts_of_live_le_exitTick hn C0 uMax eta1 hcLive (le_trans hiLt.le hjEx) hz
    have hLowEq : hLowLive spec i z = concreteHLowMax C0 uMax eta1 n i := by
      unfold hLowLive; rw [if_pos hzLive]; rfl
    have hExtGe : concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 i c * (Real.log (n : ℝ) / (n : ℝ)) - δ_Y ≤
        extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y i z := by
      unfold extHLo
      refine le_trans ?_ (le_max_right _ _)
      unfold pSubLive; rw [if_pos hzLive]
      change _ ≤ concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 i z * (Real.log (n : ℝ) / (n : ℝ)) +
        concretePSubGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 i z - δ_Y
      unfold concretePSubGen; dsimp only; rw [hCellZ]; linarith
    linarith
  have hTele : concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c * Real.log (n : ℝ) =
      ∑ i ∈ Finset.range j,
        (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (i + 1) c -
         concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 i c) * Real.log (n : ℝ) := by
    rw [← Finset.sum_mul, Finset.sum_range_sub (fun i =>
      concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 i c)]
    have h0 : concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 0 c = 0 := by
      unfold concreteAlphaTotGen; simp
    rw [h0, sub_zero]
  have hAlphaUpper :
      concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c * Real.log (n : ℝ) ≤
      (∑ i ∈ Finset.range j,
        (concreteHLowMax C0 uMax eta1 n i +
         concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
           certStageMass (certStageOfStep n) hn R0 M_dir RB2 i c * (Real.log (n : ℝ) / (n : ℝ)))) +
      (j : ℝ) * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) := by
    rw [hTele]
    have hEach : ∀ i ∈ Finset.range j,
        (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (i + 1) c -
         concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 i c) * Real.log (n : ℝ) ≤
        (concreteHLowMax C0 uMax eta1 n i +
         concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
           certStageMass (certStageOfStep n) hn R0 M_dir RB2 i c * (Real.log (n : ℝ) / (n : ℝ))) +
        (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := fun i _ => by
      have hQ := (concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) i c).2
      linarith
    calc _ ≤ ∑ i ∈ Finset.range j, ((concreteHLowMax C0 uMax eta1 n i +
            concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 i c * (Real.log (n : ℝ) / (n : ℝ))) +
            (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) := Finset.sum_le_sum hEach
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hSumH :
      (∑ i ∈ Finset.range j,
        (concreteHLowMax C0 uMax eta1 n i +
         concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
           certStageMass (certStageOfStep n) hn R0 M_dir RB2 i c * (Real.log (n : ℝ) / (n : ℝ)))) -
      (j : ℝ) * δ_Y ≤
      ∑ i ∈ Finset.range j, (hLowLive spec i z + extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y i z) := by
    calc _ = ∑ i ∈ Finset.range j,
            (concreteHLowMax C0 uMax eta1 n i +
             concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
               certStageMass (certStageOfStep n) hn R0 M_dir RB2 i c * (Real.log (n : ℝ) / (n : ℝ)) - δ_Y) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hStepH
  have hjδLe : (j : ℝ) * δ_Y ≤ 1 / 2 := by
    by_cases hδ0 : 0 ≤ δ_Y
    · exact le_trans (mul_le_mul_of_nonneg_right hjLe2n hδ0) hδSmall
    · push Not at hδ0
      have : (j : ℝ) * δ_Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) hδ0.le
      linarith
  have hjLipLe : (j : ℝ) * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) ≤ 1 / 2 := by
    have hNN : 0 ≤ (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := by
      unfold certAlphaDiscStepLip; positivity
    calc (j : ℝ) * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)))
        ≤ (2 * (n : ℝ)) * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_right hjLe2n hNN
      _ = certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) := by field_simp [hnPos.ne']
      _ ≤ 1 / 2 := hLipSmall
  unfold concreteQSlHatGen
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

/-- **Concrete Extra `I_ext` Rule (`ruleExtHighSlopeLineRes`)**:
    Bounds open-site survival on EVERY high-slope line `primLinePts u v` (`RB2 < r_∞`) inside
    EVERY live `Band3RegionRes` (macro OR micro-subcell, with optional `(ℤ / D₀ ℤ)²` residue)! -/
noncomputable def ruleExtHighSlopeLineRes {n : ℕ} (hn : 0 < n) (M_dir RB2 D₀ : ℕ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))) :=
  let p := certScheduleBaseActual
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  fun k pref =>
    let st := pref (Fin.last k.1)
    ∃ u v : Fin n × Fin n, u ≠ v ∧
      RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) ∧
      ∃ reg : Band3RegionRes p.R0 M_dir m D₀,
        paperRefinedCellIsLive p.R0 (band3RegionResCell reg) ∧
        k.1 ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg) ∧
        16 * ((((primLinePts u v ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg).card : ℝ) *
            concreteQSlCell hn M_dir RB2 k.1 (band3RegionResCell reg)) +
          (extMomentOrder n : ℝ)) <
        ((st.openSet ∩ primLinePts u v ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg).card : ℝ)

/-- Explicit super-polynomial tail bound for `ruleExtHighSlopeLineRes`. -/
noncomputable def extHighSlopeLineResTailBound (M_dir D₀ n : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let m := egloMicroGridM p n
  (2 * (n : ℝ) + 1) * ((n : ℝ) ^ 4) *
    ((paperRefinedCellFinset p.R0 M_dir).card * (1 + m ^ 2) * (1 + D₀ ^ 2) : ℕ) *
    (3 * ((1 / 4 : ℝ) ^ (extMomentOrder n)))

/-- `extHighSlopeLineResTailBound M_dir D₀ n → 0` super-polynomially as `n → ∞`! -/
theorem tendsto_extHighSlopeLineResTailBound_zero (M_dir D₀ : ℕ) :
    Tendsto (extHighSlopeLineResTailBound M_dir D₀) atTop (nhds 0) := by
  let p := certScheduleBaseActual
  have h1 : ∀ᶠ n in atTop,
      0 ≤ extHighSlopeLineResTailBound M_dir D₀ n ∧
      extHighSlopeLineResTailBound M_dir D₀ n ≤
        (9 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) * 5) *
          ((n : ℝ) ^ (7 : ℕ)) * Real.exp (-(Real.log (n : ℝ)) ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn3
    have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h4 : (1 / 4 : ℝ) ^ extMomentOrder n ≤ Real.exp (-(Real.log (n : ℝ)) ^ 2) := by
      have hLn4 : (1 : ℝ) ≤ Real.log 4 := by
        have hE4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE4
      have hS : (Real.log (n : ℝ)) ^ 2 ≤ (extMomentOrder n : ℝ) := by
        unfold extMomentOrder; exact le_trans (Nat.le_ceil _) (by norm_cast; omega)
      have hEq : (1 / 4 : ℝ) ^ extMomentOrder n = Real.exp (-((extMomentOrder n : ℝ) * Real.log 4)) := by
        rw [one_div, inv_pow, Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast]
      rw [hEq]; apply Real.exp_le_exp.mpr
      have hSqNN : 0 ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
      nlinarith
    have hmLe : (egloMicroGridM p n : ℝ) ≤ 2 * (n : ℝ) := by
      have h1' := egloMicroGridM_le_two_rpow p hn3
      have hEta : p.eta1 / 3 ≤ 1 := by linarith [p.eta1_lt_one_div_seven, p.eta1_pos]
      have hPow : (n : ℝ) ^ (p.eta1 / 3) ≤ (n : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hEta
      linarith
    have hmSq : (1 + ((egloMicroGridM p n : ℝ) ^ 2)) ≤ 5 * (n : ℝ) ^ 2 := by
      have h0 : 0 ≤ (egloMicroGridM p n : ℝ) := Nat.cast_nonneg _
      nlinarith
    constructor
    · unfold extHighSlopeLineResTailBound; positivity
    · unfold extHighSlopeLineResTailBound
      have h2n1 : 2 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) := by linarith
      have hCast : (((paperRefinedCellFinset p.R0 M_dir).card * (1 + egloMicroGridM p n ^ 2) * (1 + D₀ ^ 2) : ℕ) : ℝ) ≤
          ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (5 * (n : ℝ) ^ 2) * (1 + (D₀ : ℝ) ^ 2) := by
        push_cast
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmSq (Nat.cast_nonneg _)) (by positivity)
      have hP1 : (2 * (n : ℝ) + 1) * (n : ℝ) ^ 4 *
            (((paperRefinedCellFinset p.R0 M_dir).card * (1 + egloMicroGridM p n ^ 2) * (1 + D₀ ^ 2) : ℕ) : ℝ) ≤
          (3 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) * 5) * (n : ℝ) ^ 7 := by
        have hM := mul_le_mul (mul_le_mul_of_nonneg_right h2n1 (by positivity : 0 ≤ (n : ℝ) ^ 4))
          hCast (Nat.cast_nonneg _) (by positivity)
        linarith only [hM]
      have hP2 := mul_le_mul hP1 (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 3)) (by positivity) (by positivity)
      linarith only [hP2]
  have hLim := tendsto_poly_mul_exp_neg_sq_log_zero
    (9 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) * 5) 7
  exact squeeze_zero' (h1.mono fun _ h => h.1) (h1.mono fun _ h => h.2) hLim

set_option maxHeartbeats 800000 in
/-- **DISCHARGED SUPER-POLYNOMIAL TAIL FOR `ruleExtHighSlopeLineRes`**:
    Given ONLY `ruleGloCore`, `ruleExtActual`, and pointwise depth-1 Band-3 tracking `≤ δ_Y`
    (`n * δ_Y ≤ 1 / (ln n)²`), bounds `ℙ(prefixStop ruleExtHighSlopeLineRes ≤ min(N, prefixStop rStop))`
    by `extHighSlopeLineResTailBound M_dir D₀ n → 0`! -/
theorem concretePaperSpecFull_extHighSlopeLineRes_tail_discharged
    {M_dir D₀ : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    {N_qSl : ℕ} (hNqSl3 : 3 ≤ N_qSl)
    (hQSlLive : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)
      ∀ c : PaperRefinedCell certScheduleBaseActual.R0, paperRefinedCellIsLive certScheduleBaseActual.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn certScheduleBaseActual.R0 M_dir RB2
              certScheduleBaseActual.C0 165000 certScheduleBaseActual.eta1 k c) :
    ∃ N_res : ℕ, 3 ≤ N_res ∧ ∀ n ≥ N_res, ∀ (hn : 0 < n),
      let p := certScheduleBaseActual
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      ∀ (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N) (δ_Y : ℝ),
        0 ≤ δ_Y → (n : ℝ) * δ_Y ≤ 1 / (Real.log (n : ℝ)) ^ 2 →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtActual hn p.R0 M_dir RB2 p.C0 p.eta1 rExtExtra k pref) →
        (∀ (j : ℕ) (hj : j < N) (ω), j < prefixStop rStop ω →
          let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
          ∀ u ∈ st.openSet,
            |band3DelProb spec j st u -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u *
                (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_Y) →
        let rRes := ruleExtHighSlopeLineRes hn M_dir RB2 D₀
        μ.probOf (fun ω => prefixStop rRes ω ≤ N ∧ prefixStop rRes ω ≤ prefixStop rStop ω) ≤
          extHighSlopeLineResTailBound M_dir D₀ n := by
  let p := certScheduleBaseActual
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  obtain ⟨c_cell, hcCellPos, N_q, hNq3, hQRefAll⟩ :=
    exists_N_concreteQRef_sharp_lower p.R0 M_dir p.C0 p.uMax p.eta1 p.R0_pos p.C0_pos.le p.eta1_pos.le certScheduleBaseActual_uMax hM hDiv80k hMSize hNqSl3
      (fun n hnGe hn c hcL k hkN hkEx => by simpa only [p, certScheduleBaseActual_uMax] using hQSlLive n hnGe hn c hcL k hkN hkEx)
  obtain ⟨N_pair, hNpair3, hPairAll⟩ :=
    exists_N_ext_pairPerStep_le_one p.eta1 p.eta1_pos c_cell ((3 / 4 : ℝ) * c_cell) hcCellPos (by positivity) 1
  obtain ⟨N_rb2, hNrb2⟩ := exists_N_rpow_ge (δ := p.eta1) p.eta1_pos ((p.R0 : ℝ) + 2)
  obtain ⟨N_lip, _, hNlip⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 2 * (certAlphaDiscStepLip + 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) + 1)
    (δ := (1 : ℝ)) zero_lt_one 1
  let N_res : ℕ := max 8 (max (max N_q N_pair) (max N_rb2 N_lip))
  refine ⟨N_res, by omega, fun n hnGe hn => ?_⟩
  have hn8 : 8 ≤ n := le_trans (le_max_left _ _) hnGe
  have hn3 : 3 ≤ n := by omega
  have hnQ : N_q ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe))
  have hnPair : N_pair ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe))
  have hnRb2 : N_rb2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hnLip : N_lip ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE2 : Real.exp 2 ≤ (n : ℝ) := by
      have hE1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hSq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hSq]; have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
      nlinarith [Real.exp_pos (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hE2
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith
  intro p' N RB2 spec μ rExtExtra rStop δ_Y hδ0 hδCal hCovCore hCovExt hB3Pt rRes
  have hR0RB2 : p.R0 ≤ RB2 := by
    have h1 := hNrb2 n hnRb2
    have hFl := Nat.sub_one_lt_floor ((n : ℝ) ^ p.eta1)
    have hR : (p.R0 : ℝ) ≤ (RB2 : ℝ) := by dsimp only [RB2]; linarith
    exact_mod_cast hR
  have hRB2Pos : 0 < RB2 := lt_of_lt_of_le p.R0_pos hR0RB2
  -- Attach `ruleStateAborted` via `prefixStop_or_ruleStateAborted_eq_of_prob_pos`!
  let rStop' := orFailureRule rStop (ruleStateAborted (n := n) (N := N) (L_idx := PaperBand1LineIdx n p.R0))
  have hStopEq : ∀ ω, 0 < μ.prob ω → prefixStop rStop' ω = prefixStop rStop ω := fun ω hPos =>
    prefixStop_or_ruleStateAborted_eq_of_prob_pos spec rStop
      (fun k pref hN hEmp => hCovCore k pref hN (by
        -- `ruleGloCore` implies `¬ ruleGloOpenLower` via `hQRefAll`:
        exfalso
        rcases hEmp with ⟨hkN, c, hcAct, hLtHalf⟩
        have hNotM : ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k pref :=
          fun h => hCovCore k pref hN (Or.inl h)
        have hMac : |((pref (Fin.last k.1)).openSet ∩ spec.cellPts c).card -
            concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c| ≤
            certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c := by
          by_contra hGt; push Not at hGt; exact hNotM ⟨hkN, c, hcAct, hGt⟩
        have hQ2 := (hQRefAll n hnQ hn k.1 hkN c hcAct).2.2
        have hTol := certGloCoreRelTol_le_quarter
        have hLo := (abs_le.mp hMac).1
        unfold concreteEmptyThresh at hLtHalf
        nlinarith))
      ω hPos
  have hStop'Le : ∀ ω, prefixStop rStop' ω ≤ prefixStop rStop ω := fun ω =>
    prefixStop_or_le_left rStop _ ω
  have hProbEq : μ.probOf (fun ω => prefixStop rRes ω ≤ N ∧ prefixStop rRes ω ≤ prefixStop rStop ω) =
      μ.probOf (fun ω => prefixStop rRes ω ≤ N ∧ prefixStop rRes ω ≤ prefixStop rStop' ω) := by
    unfold FinProbSpace.probOf
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hP : μ.prob ω = 0
    · simp [hP]
    · have hEqS := hStopEq ω (lt_of_le_of_ne (μ.prob_nonneg ω) (Ne.symm hP))
      dsimp only
      by_cases hC : prefixStop rRes ω ≤ N ∧ prefixStop rRes ω ≤ prefixStop rStop ω
      · rw [if_pos hC, if_pos (by rwa [hEqS])]
      · rw [if_neg hC, if_neg (by rwa [hEqS])]
  rw [hProbEq]
  -- Extract parameters `(Q_min, p_col_max, M_4cyc)` from `hPairAll`:
  let Q_min : ℝ := (3 / 4 : ℝ) * c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
  let p_col_max : ℝ :=
    (64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) +
    (64 / 3) * (extMomentOrder n : ℝ) / Q_min
  let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
  let s : ℕ := extMomentOrder n
  let pairPerStep : ℝ := ((s : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min)
  have hQPos : 0 < Q_min := by dsimp only [Q_min]; positivity
  have hColNN : 0 ≤ p_col_max := by dsimp only [p_col_max]; positivity
  have hM40 : 0 ≤ M_4cyc := by dsimp only [M_4cyc]; positivity
  have hPairLe1 : (N : ℝ) * pairPerStep ≤ 1 := by
    have hP := (hPairAll n hnPair).2
    simpa [pairPerStep, Q_min, p_col_max, M_4cyc, s, RB2, N, Nat.mul_one] using hP
  have hExpPairLe3 : Real.exp ((N : ℝ) * pairPerStep) ≤ 3 :=
    le_trans (Real.exp_le_exp.mpr hPairLe1) Real.exp_one_lt_three.le
  have hLipBoth := hNlip n hnLip; rw [pow_one, Real.rpow_one] at hLipBoth
  have hLipSmall : certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hnPos]
    have hRestNN : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * Real.log (n : ℝ) := by
      have hC0 : 0 ≤ p.C0 := p.C0_pos.le
      have hU : 0 ≤ p.uMax := by rw [show p.uMax = 165000 from certScheduleBaseActual_uMax]; norm_num
      have hE : 0 ≤ p.eta1 := p.eta1_pos.le
      unfold certAlphaDiscDerivMax; positivity
    linarith
  have hLowSubLe1 : ∀ j < N, ∀ v : Fin n × Fin n, spec.hLowMax j + spec.pSub j v ≤ 1 := fun j hj v => by
    have hPSub := concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le v
    change concreteHLowMax p.C0 p.uMax p.eta1 n j + concretePSub hn p.R0 M_dir RB2 j v ≤ 1
    unfold concreteHLowMax
    have h1 : (20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ)) / (n : ℝ) +
        certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) =
        ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * Real.log (n : ℝ)) / (n : ℝ) := by ring
    have h2 : ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * Real.log (n : ℝ)) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hnPos]
      have hLip0 : 0 ≤ certAlphaDiscStepLip * Real.log (n : ℝ) := by unfold certAlphaDiscStepLip; positivity
      linarith
    linarith
  have hδHalf : 2 * (n : ℝ) * δ_Y ≤ 1 / 2 := by
    have h1 : 1 / (Real.log (n : ℝ)) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hLogPos) (by norm_num : (0 : ℝ) < 4)]; nlinarith only [hLogGe2]
    linarith
  -- Good-step invariants on `j < prefixStop rStop' ω`:
  have hGoodStepAll : ∀ (j : ℕ) (hj : j < N) (ω), j < prefixStop rStop' ω →
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
      0 ≤ spec.hLowMax j ∧
      (∀ v, 0 ≤ spec.pSub j v ∧ spec.hLowMax j + spec.pSub j v ≤ 1) ∧
      (∀ u v : Fin n × Fin n, u ≠ v →
        RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
          (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
      (∀ u v : Fin n × Fin n, u ≠ v → u ∈ st.openSet → v ∈ st.openSet →
        ((allFourCycleMidpoints p.R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc) := by
    intro j hj ω hjI' st
    let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
    have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
    have hNotR' : ¬ rStop' jF (pathPrefix ω jF) := fun hF => by
      have hLe : prefixStop rStop' ω ≤ j :=
        (firstFailure_le_iff (fun t => rStop' t (pathPrefix ω t)) jF).mpr ⟨jF, le_rfl, hF⟩
      omega
    have hNotR : ¬ rStop jF (pathPrefix ω jF) := fun h => hNotR' (Or.inl h)
    have hNotAb : st.aborted = false := by
      have h1 : ¬ ((pathPrefix ω jF (Fin.last j)).aborted = true) := fun h => hNotR' (Or.inr h)
      rw [hPtJ] at h1; cases h : st.aborted <;> simp_all
    have hNotCore := hCovCore jF (pathPrefix ω jF) hNotR
    have hNotExt := hCovExt jF (pathPrefix ω jF) hNotR
    refine ⟨hNotAb, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      have hMac : |((st.openSet ∩ spec.cellPts c).card : ℝ) -
          concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c| ≤
          certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c := by
        by_contra hGt; push Not at hGt
        apply hNotCore; left
        refine ⟨hj, c, hc, ?_⟩
        dsimp only [p', p, spec, concretePaperSpecFull, jF] at hGt ⊢
        rwa [hPtJ]
      have hQ := (hQRefAll n hnQ hn j hj c hc).2.1
      have hTol := certGloCoreRelTol_le_quarter
      have hLo := (abs_le.mp hMac).1
      have hQNN : 0 ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c :=
        le_trans (by positivity) hQ
      have hTolMul : certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c ≤
          (1 / 4 : ℝ) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c :=
        mul_le_mul_of_nonneg_right hTol hQNN
      dsimp only [Q_min]; linarith only [hQ, hLo, hTolMul]
    · change 0 ≤ concreteHLowMax p.C0 p.uMax p.eta1 n j; unfold concreteHLowMax
      have hC0 : 0 ≤ p.C0 := p.C0_pos.le
      have hU : 0 ≤ p.uMax := by rw [show p.uMax = 165000 from certScheduleBaseActual_uMax]; norm_num
      have hE : 0 ≤ p.eta1 := p.eta1_pos.le
      positivity
    · intro v; exact ⟨concretePSubGen_nonneg _ _ _ _ hn p.R0 M_dir RB2 j v, hLowSubLe1 j hj v⟩
    · intro u v huv hHS
      have hNotLine : ¬ ruleExtHighSlopeLineOpen hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) :=
        fun h => hNotExt (Or.inl h)
      have hCol := not_ruleExtHighSlopeLineOpen_implies_colHit_le hn p.R0 M_dir RB2 hRB2Pos p.C0 p.uMax p.eta1
        hcCellPos hQPos jF hj (pathPrefix ω jF) hNotCore hNotLine
        (fun c hc => (hQRefAll n hnQ hn j hj c hc).1)
        (fun c hc => le_trans (by dsimp only [Q_min]; nlinarith [Real.rpow_pos_of_pos hnPos (1 + (96 / 100 : ℝ) * certEps0)])
          (hQRefAll n hnQ hn j hj c hc).2.1)
        huv hHS
      rw [hPtJ] at hCol
      dsimp only [p', p, spec, p_col_max, jF] at hCol ⊢
      exact hCol
    · intro u v huv _ _
      by_contra hGt; push Not at hGt
      have hPtJ' : pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = st := hPtJ
      exact hNotExt (Or.inr (Or.inl (Or.inl ⟨u, v, huv, by
        rw [hPtJ']
        dsimp only [p', p, M_4cyc] at hGt ⊢
        exact hGt⟩)))
  -- Union bound over `Idx := Fin (N + 1) × (Fin n × Fin n) × (Fin n × Fin n) × Band3RegionRes`!
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  let Idx := Fin (N + 1) × (Fin n × Fin n) × (Fin n × Fin n) × Band3RegionRes p.R0 M_dir m D₀
  have hCover : μ.probOf (fun ω => prefixStop rRes ω ≤ N ∧ prefixStop rRes ω ≤ prefixStop rStop' ω) ≤
      μ.probOf (fun ω => ∃ idx : Idx,
        let k := idx.1.1; let u := idx.2.1; let v := idx.2.2.1; let reg := idx.2.2.2
        u ≠ v ∧ RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) ∧
        paperRefinedCellIsLive p.R0 (band3RegionResCell reg) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg) ∧
        k ≤ prefixStop rStop' ω ∧
        16 * ((((primLinePts u v ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg).card : ℝ) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg)) + (s : ℝ)) ≤
          (((primLinePts u v ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg) ∩ (ω idx.1).openSet).card : ℝ)) := by
    refine μ.probOf_mono ?_
    rintro ω ⟨hRN, hRLe⟩
    have hEx := (firstFailure_le_iff (fun j => rRes j (pathPrefix ω j))
      ⟨prefixStop rRes ω, Nat.lt_succ_of_le hRN⟩).mp le_rfl
    rcases hEx with ⟨j, hjLeFin, u, v, huv, hHS, reg, hLive, hjEx, hGt⟩
    have hjLe : j.1 ≤ prefixStop rRes ω := Fin.le_iff_val_le_val.mp hjLeFin
    have hPt : pathPrefix ω j (Fin.last j.1) = ω j := by unfold pathPrefix; congr 1
    rw [hPt] at hGt
    have hInterEq : (primLinePts u v ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg) ∩ (ω j).openSet =
        (ω j).openSet ∩ primLinePts u v ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg := by
      ext w; simp only [Finset.mem_inter]; tauto
    refine ⟨(j, u, v, reg), huv, hHS, hLive, hjEx, le_trans hjLe hRLe, ?_⟩
    rw [hInterEq]; exact hGt.le
  have hEach : ∀ idx : Idx,
      μ.probOf (fun ω =>
        let k := idx.1.1; let u := idx.2.1; let v := idx.2.2.1; let reg := idx.2.2.2
        u ≠ v ∧ RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) ∧
        paperRefinedCellIsLive p.R0 (band3RegionResCell reg) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg) ∧
        k ≤ prefixStop rStop' ω ∧
        16 * ((((primLinePts u v ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg).card : ℝ) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg)) + (s : ℝ)) ≤
          (((primLinePts u v ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg) ∩ (ω idx.1).openSet).card : ℝ)) ≤
      3 * ((1 / 4 : ℝ) ^ s) := by
    intro ⟨kF, u, v, reg⟩
    set k := kF.1
    have hkLeN : k ≤ N := Nat.le_of_lt_succ kF.2
    by_cases hCond : u ≠ v ∧ RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) ∧
        paperRefinedCellIsLive p.R0 (band3RegionResCell reg) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg)
    · rcases hCond with ⟨huv, hHS, hLive, hkEx⟩
      let W : Finset (Fin n × Fin n) := primLinePts u v ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg
      let c := band3RegionResCell reg
      let qSl : ℝ := concreteQSlCell hn M_dir RB2 k c
      let W_tot : ℝ := 3 * ((W.card : ℝ) * qSl)
      let M_thr : ℝ := 16 * ((W.card : ℝ) * qSl + (s : ℝ))
      let h_lo : ℕ → (Fin n × Fin n) → ℝ := fun j w =>
        hLowLive spec j w + extHLo hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 δ_Y j w
      have hWeightSum : (∑ w ∈ W, Real.exp (-(∑ j ∈ Finset.range k, h_lo j w))) ≤ W_tot := by
        calc ∑ w ∈ W, Real.exp (-(∑ j ∈ Finset.range k, h_lo j w))
            ≤ ∑ _w ∈ W, (Real.exp 1 * qSl) := Finset.sum_le_sum fun w hw => by
              have hwCell : w ∈ paperRefinedCellPts hn p.R0 M_dir c :=
                band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ reg (Finset.mem_inter.mp hw).2
              exact concretePaperSpecFull_hCancel_live_of_pointwiseY_ext hn3 p.R0 M_dir RB2
                hδHalf hLipSmall k hkLeN c hLive hkEx w hwCell
          _ = (W.card : ℝ) * (Real.exp 1 * qSl) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (W.card : ℝ) * (3 * qSl) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le)
                (Nat.cast_nonneg _)
          _ = W_tot := by dsimp only [W_tot]; ring
      have hsPos : (0 : ℝ) < (s : ℝ) := by dsimp only [s, extMomentOrder]; positivity
      have hMgt : (s : ℝ) < M_thr := by
        dsimp only [M_thr]; have : 0 ≤ (W.card : ℝ) * qSl := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le; linarith
      have hPack := concretePaperSpecFull_highSlopeLine_open_packing_tail_sharp hn p.R0 M_dir RB2 hR0RB2
        p.C0 p.uMax p.eta1 rStop' huv hHS W Finset.inter_subset_left hkLeN h_lo hMgt hQPos hColNN hM40
        (fun j hj ω hI => by
          have hjN : j < N := lt_of_lt_of_le hj hkLeN
          rcases hGoodStepAll j hjN ω hI with ⟨hNA, hQGe, hLow0, hSubAll, hColAll, hM4All⟩
          refine ⟨hNA, hQGe, hLow0, fun w _ => hSubAll w, fun w _ hwO => ?_, hColAll u v huv hHS,
            fun x _ y _ hxy hxO hyO => hM4All x y hxy hxO hyO⟩
          have hB3 := extHLo_le_band3_add_pSubLive hn p.R0 M_dir RB2 j _ w
            (hB3Pt j hjN ω (lt_of_lt_of_le hI (hStop'Le ω)) w hwO)
          dsimp only [h_lo]; linarith)
        hWeightSum
      have hRatioLe : W_tot / (M_thr - (s : ℝ)) ≤ 1 / 4 := by
        dsimp only [W_tot, M_thr]
        have hWQ : 0 ≤ (W.card : ℝ) * qSl := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
        rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]; linarith
      have hDropCond : μ.probOf (fun ω =>
            u ≠ v ∧ RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) ∧
            paperRefinedCellIsLive p.R0 c ∧ k ≤ paperRefinedCellExitTick n p.R0 c ∧
            k ≤ prefixStop rStop' ω ∧ M_thr ≤ ((W ∩ (ω kF).openSet).card : ℝ)) ≤
          μ.probOf (fun ω => k ≤ prefixStop rStop' ω ∧ M_thr ≤ ((W ∩ (ω ⟨k, Nat.lt_succ_of_le hkLeN⟩).openSet).card : ℝ)) :=
        μ.probOf_mono fun _ h => ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
      have hExpMono : Real.exp ((k : ℝ) * pairPerStep) ≤ 3 :=
        le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hkLeN) (by dsimp only [pairPerStep]; positivity)))
          hExpPairLe3
      have hWtotNN : 0 ≤ W_tot := mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      have hPowMono : (W_tot / (M_thr - (s : ℝ))) ^ s ≤ (1 / 4 : ℝ) ^ s :=
        pow_le_pow_left₀ (div_nonneg hWtotNN (sub_pos.mpr hMgt).le) hRatioLe s
      exact le_trans (le_trans hDropCond hPack)
        (mul_le_mul hExpMono hPowMono (pow_nonneg (div_nonneg hWtotNN (sub_pos.mpr hMgt).le) s) (by norm_num))
    · have h0 : μ.probOf (fun ω =>
          u ≠ v ∧ RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) ∧
          paperRefinedCellIsLive p.R0 (band3RegionResCell reg) ∧
          k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg) ∧
          k ≤ prefixStop rStop' ω ∧
          16 * ((((primLinePts u v ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg).card : ℝ) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg)) + (s : ℝ)) ≤
            (((primLinePts u v ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg) ∩ (ω kF).openSet).card : ℝ)) = 0 := by
        unfold FinProbSpace.probOf
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h
        · exact absurd ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩ hCond
        · rfl
      rw [h0]; positivity
  have hCardIdx : (Fintype.card Idx : ℝ) ≤
      (2 * (n : ℝ) + 1) * ((n : ℝ) ^ 4) *
        (((paperRefinedCellFinset p.R0 M_dir).card * (1 + m ^ 2) * (1 + D₀ ^ 2) : ℕ) : ℝ) := by
    have hEq : Fintype.card Idx = (N + 1) * n ^ 4 * Fintype.card (Band3RegionRes p.R0 M_dir m D₀) := by
      dsimp only [Idx]
      simp only [Fintype.card_prod, Fintype.card_fin]; ring
    have hN1 : (N + 1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by
      have hFl : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
      have hM2 : certMass ≤ 2 := by unfold certMass; norm_num
      nlinarith
    have hReg := card_band3RegionRes_le p.R0 M_dir m D₀
    rw [hEq]; push_cast
    exact mul_le_mul (mul_le_mul_of_nonneg_right hN1 (by positivity))
      (by exact_mod_cast hReg) (Nat.cast_nonneg _) (by positivity)
  calc μ.probOf (fun ω => prefixStop rRes ω ≤ N ∧ prefixStop rRes ω ≤ prefixStop rStop' ω)
      ≤ ∑ idx : Idx, μ.probOf _ := le_trans hCover (μ.probOf_exists_univ_le _)
    _ ≤ ∑ _idx : Idx, (3 * ((1 / 4 : ℝ) ^ s)) := Finset.sum_le_sum fun idx _ => hEach idx
    _ = (Fintype.card Idx : ℝ) * (3 * ((1 / 4 : ℝ) ^ s)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ extHighSlopeLineResTailBound M_dir D₀ n :=
        mul_le_mul_of_nonneg_right hCardIdx (by positivity)

end NoThreeInLine.Closure
