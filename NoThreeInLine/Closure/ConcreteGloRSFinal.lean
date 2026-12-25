import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloRSDischarge
import NoThreeInLine.Closure.ConcreteExtFinalDischarge

/-!
# Concrete `I_glo` Triple-Residual One-Step Drift & First-Failure Tail (`ConcreteGloRSFinal`)

Completes the full discharge of `ruleGloEgloRSActual` (`R_k, S_k, R̂_k, Ŝ_k`) directly on
`markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` with **ZERO `sorry`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Exact One-Step Product Measure `oneStepWeight` & Pairwise Overlap Marginals**:
   - Proves `bernWeight_marginal`, `bernWeight_pair_marginal`, `oneStepWeight_sum_one`,
     `fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight`, and exact 1-event/2-event marginals
     (`oneStepWeight_lineHit_eq_targetRate`, `oneStepWeight_band23OrThin`, plus Band-1×Band-1,
     Band-1×Band-2/3, and Band-2/3×Band-2/3 overlap bounds using `band3Triple_band1Lines_disjoint`,
     `card_line_geomBlocked_le_of_not_coneJump`, and `realHitProb_band23KillerSet_inter_highSlopeLine_sharp`).
2. **Exact Single-Triple One-Step Drift (`fullThreeBandKernel_oneStep_openTriple_drift`,
   `fullThreeBandKernel_oneStep_placedTriple_drift`, and Creation Drift)**:
   - Applies `oneStep_atMostOne_events_err_le` to the `3D + 3` events of an open Band-3 triple
     and the `2D + 2` events of a placed-open-open Band-3 triple!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Exact One-Step Product Measure `oneStepWeight` & Pairwise Overlap Marginals -/

private lemma ite_eq_ite_of_iff {α : Type*} {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    (h : p ↔ q) (a b : α) : @ite α p dp a b = @ite α q dq a b := by
  cases dp with
  | isTrue hp =>
    cases dq with
    | isTrue _ => rfl
    | isFalse hq => exact absurd (h.mp hp) hq
  | isFalse hp =>
    cases dq with
    | isTrue hq => exact absurd (h.mpr hq) hp
    | isFalse _ => rfl

lemma bernWeight_sum_one {α : Type*} [Fintype α] [Fintype (α → Bool)] (p : α → ℝ) :
    (∑ bits : α → Bool, bernWeight p bits) = 1 := by
  convert sum_bernWeight p

lemma mem_band3KillerSet_iff {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx) (v w : Fin n × Fin n) :
    w ∈ band3KillerSet spec st v ↔
      w ∈ st.openSet ∧ v ∈ geometricBlocked st.placed w ∧
      w ∉ band2KillerSet spec st v ∧ ∀ l ∈ band1CloseSet spec st v, w ∉ spec.linePts l := by
  unfold band3KillerSet; exact Finset.mem_filter

lemma bernWeight_marginal {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ) (i₀ : α) :
    (∑ bits : α → Bool, if bits i₀ = true then bernWeight p bits else 0) = p i₀ := by
  let f : α → Bool → ℝ := fun i b =>
    if i = i₀ then (if b = true then p i else 0) else (if b = true then p i else 1 - p i)
  have hEach : ∀ bits : α → Bool,
      (if bits i₀ = true then bernWeight p bits else 0) = ∏ i : α, f i (bits i) := fun bits => by
    by_cases hb : bits i₀ = true
    · rw [if_pos hb]; unfold bernWeight
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [f]
      by_cases hi : i = i₀
      · subst hi; simp [hb]
      · simp [hi]
    · rw [if_neg hb]; symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      dsimp only [f]; simp [hb]
  simp_rw [hEach, ← Fintype.prod_sum]
  rw [Finset.prod_eq_single i₀]
  · dsimp only [f]; simp [Fintype.sum_bool]
  · intro i _ hi
    dsimp only [f]; simp [hi, Fintype.sum_bool]
  · intro h; exact absurd (Finset.mem_univ i₀) h

lemma bernWeight_pair_marginal {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ)
    {i₁ i₂ : α} (hNe : i₁ ≠ i₂) :
    (∑ bits : α → Bool, if bits i₁ = true ∧ bits i₂ = true then bernWeight p bits else 0) =
      p i₁ * p i₂ := by
  let f : α → Bool → ℝ := fun i b =>
    if i = i₁ ∨ i = i₂ then (if b = true then p i else 0) else (if b = true then p i else 1 - p i)
  have hEach : ∀ bits : α → Bool,
      (if bits i₁ = true ∧ bits i₂ = true then bernWeight p bits else 0) = ∏ i : α, f i (bits i) := fun bits => by
    by_cases hb : bits i₁ = true ∧ bits i₂ = true
    · rw [if_pos hb]; unfold bernWeight
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [f]
      by_cases h12 : i = i₁ ∨ i = i₂
      · rw [if_pos h12]
        have hbt : bits i = true := by rcases h12 with rfl | rfl <;> [exact hb.1; exact hb.2]
        simp [hbt]
      · rw [if_neg h12]
    · rw [if_neg hb]; symm
      rcases not_and_or.mp hb with h1 | h2
      · refine Finset.prod_eq_zero (Finset.mem_univ i₁) ?_
        dsimp only [f]; simp [h1]
      · refine Finset.prod_eq_zero (Finset.mem_univ i₂) ?_
        dsimp only [f]; simp [h2]
  simp_rw [hEach, ← Fintype.prod_sum]
  have hProd : (∏ i : α, ∑ b : Bool, f i b) =
      ∏ i ∈ ({i₁, i₂} : Finset α), ∑ b : Bool, f i b := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hNot : ¬ (i = i₁ ∨ i = i₂) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi; exact hi
    dsimp only [f]; simp [hNot, Fintype.sum_bool]
  rw [hProd, Finset.prod_pair hNe]
  dsimp only [f]; simp [Fintype.sum_bool]

/-- Normalized one-step sample-space type `(w_pick, virtCoins, thinCoins)`. -/
abbrev OneStepOutcome (n : ℕ) (L_idx : Type*) :=
  (Fin n × Fin n) × (L_idx → Bool) × ((Fin n × Fin n) → Bool)

/-- Normalized site-selection probability `pPick(w)` for `w ∈ [0, n)²`. -/
noncomputable def oneStepPickProb {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (w : Fin n × Fin n) : ℝ :=
  ∑ c ∈ spec.A_cur k,
    if w ∈ st.openSet ∩ spec.cellPts c then
      spec.pCell k c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
    else 0

/-- Exact product probability weight on `OneStepOutcome n L_idx`. -/
noncomputable def oneStepWeight {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (s : OneStepOutcome n L_idx) : ℝ :=
  oneStepPickProb spec k st s.1 *
    bernWeight (pVirtOfState spec k st) s.2.1 *
    bernWeight (pThinOfState spec k st) s.2.2

lemma oneStepPickProb_nonneg {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (w : Fin n × Fin n) : 0 ≤ oneStepPickProb spec k st w := by
  unfold oneStepPickProb
  refine Finset.sum_nonneg fun c hc => ?_
  split_ifs
  · exact div_nonneg (spec.hp0 k c hc) (Nat.cast_nonneg _)
  · exact le_rfl

lemma oneStepPickProb_sum_subset {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (A : Finset (Fin n × Fin n)) :
    (∑ w : Fin n × Fin n, if w ∈ A then oneStepPickProb spec k st w else 0) =
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) A := by
  unfold oneStepPickProb realHitProb
  have hL : (∑ w : Fin n × Fin n, if w ∈ A then
        ∑ c ∈ spec.A_cur k,
          if w ∈ st.openSet ∩ spec.cellPts c then
            spec.pCell k c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
          else 0
      else 0) =
      ∑ c ∈ spec.A_cur k, ∑ w : Fin n × Fin n,
        if w ∈ (st.openSet ∩ spec.cellPts c) ∩ A then
          spec.pCell k c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
        else 0 := by
    have hIn : ∀ w : Fin n × Fin n,
        (if w ∈ A then
          ∑ c ∈ spec.A_cur k,
            if w ∈ st.openSet ∩ spec.cellPts c then
              spec.pCell k c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
            else 0
        else 0) =
        ∑ c ∈ spec.A_cur k,
          if w ∈ (st.openSet ∩ spec.cellPts c) ∩ A then
            spec.pCell k c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
          else 0 := fun w => by
      by_cases hwA : w ∈ A
      · rw [if_pos hwA]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [Finset.mem_inter, hwA]
      · rw [if_neg hwA]; symm
        refine Finset.sum_eq_zero fun c _ => ?_
        simp [Finset.mem_inter, hwA]
    simp_rw [hIn]; exact Finset.sum_comm
  rw [hL]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hFiltEq : (Finset.univ.filter fun w => w ∈ (st.openSet ∩ spec.cellPts c) ∩ A) =
      A ∩ (st.openSet ∩ spec.cellPts c) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]; tauto
  rw [hFiltEq]
  split_ifs with h0
  · simp [h0]
  · ring

lemma oneStepPickProb_sum_one {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0) :
    (∑ w : Fin n × Fin n, oneStepPickProb spec k st w) = 1 := by
  have h1 := oneStepPickProb_sum_subset spec k st Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at h1
  rw [h1]
  unfold realHitProb
  have hEach : ∀ c ∈ spec.A_cur k,
      (if (st.openSet ∩ spec.cellPts c).card = 0 then (0 : ℝ)
       else spec.pCell k c * (((Finset.univ ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) /
        ((st.openSet ∩ spec.cellPts c).card : ℝ))) = spec.pCell k c := fun c hc => by
    rw [if_neg (hNonempty c hc), Finset.univ_inter, div_self (Nat.cast_ne_zero.mpr (hNonempty c hc)), mul_one]
  rw [Finset.sum_congr rfl hEach, spec.hpSum k]

lemma oneStepWeight_nonneg {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (s : OneStepOutcome n L_idx) : 0 ≤ oneStepWeight spec k st s := by
  unfold oneStepWeight
  have h1 := oneStepPickProb_nonneg spec k st s.1
  have h2 := bernWeight_nonneg (fun l => (pVirtOfState_bounds spec k st l).1)
    (fun l => (pVirtOfState_bounds spec k st l).2) s.2.1
  have h3 := bernWeight_nonneg (fun v => (pThinOfState_bounds spec k st v).1)
    (fun v => (pThinOfState_bounds spec k st v).2) s.2.2
  positivity

lemma oneStepWeight_sum_one {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0) :
    (∑ s : OneStepOutcome n L_idx, oneStepWeight spec k st s) = 1 := by
  unfold oneStepWeight
  rw [Fintype.sum_prod_type]
  have hInner : ∀ w : Fin n × Fin n,
      (∑ vt : (L_idx → Bool) × ((Fin n × Fin n) → Bool),
        oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) vt.1 *
          bernWeight (pThinOfState spec k st) vt.2) = oneStepPickProb spec k st w := fun w => by
    rw [Fintype.sum_prod_type]
    have hT : ∀ v : L_idx → Bool,
        (∑ t : (Fin n × Fin n) → Bool,
          oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v *
            bernWeight (pThinOfState spec k st) t) =
        oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v := fun v => by
      rw [← Finset.mul_sum, bernWeight_sum_one, mul_one]
    simp_rw [hT, ← Finset.mul_sum, bernWeight_sum_one, mul_one]
  simp_rw [hInner]
  exact oneStepPickProb_sum_one spec k st hNonempty

/-- Exact representation of `condExp` on `fullThreeBandKernel` as expectation over `oneStepWeight`! -/
theorem fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight
    {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N)
    (f : FullProcessState n L_idx → ℝ)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
        (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k, ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ spec.cellPts c).card ≠ 0) :
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
      (pathFiltration (FullProcessState n L_idx) N) k
      (fun ω' => f (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) ω =
    ∑ s : OneStepOutcome n L_idx,
      oneStepWeight spec k st s * f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) := by
  intro st
  rw [fullThreeBandKernel_oneStep_expect spec hk f ω hFiber hNotAb hNonempty]
  -- Swap `∑ c ∈ spec.A_cur k` inside `∑ w : Fin n × Fin n`!
  let F : (Fin n × Fin n) → ℝ := fun w =>
    ∑ v : L_idx → Bool, bernWeight (pVirtOfState spec k st) v *
      ∑ t : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) t *
        f (stepFromCoins spec.linePts st w v t)
  have hRHS : (∑ s : OneStepOutcome n L_idx,
        oneStepWeight spec k st s * f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)) =
      ∑ w : Fin n × Fin n, oneStepPickProb spec k st w * F w := by
    unfold oneStepWeight
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fintype.sum_prod_type]; dsimp only [F]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hRHS]
  unfold oneStepPickProb
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hSwap : (∑ w : Fin n × Fin n,
        (if w ∈ st.openSet ∩ spec.cellPts c then
          spec.pCell k c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
        else 0) * F w) =
      spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ w ∈ st.openSet ∩ spec.cellPts c, F w) := by
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hEqS : (Finset.univ.filter fun w => w ∈ st.openSet ∩ spec.cellPts c) =
        st.openSet ∩ spec.cellPts c := by ext w; simp
    rw [hEqS, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring
  rw [hSwap]
  refine congrArg (spec.pCell k c * ·) (congrArg ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) * ·)
    (Finset.sum_congr rfl fun w _ =>
      Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ => rfl))

/-! #### Exact Event Marginal & Pairwise-Overlap Formulas Under `oneStepWeight` -/

lemma oneStepWeight_realHit {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (A : Finset (Fin n × Fin n)) :
    (∑ s : OneStepOutcome n L_idx, if s.1 ∈ A then oneStepWeight spec k st s else 0) =
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) A := by
  rw [← oneStepPickProb_sum_subset spec k st A]
  unfold oneStepWeight
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : w ∈ A
  · simp only [hw, ↓reduceIte]
    rw [Fintype.sum_prod_type]
    have hT : ∀ v : L_idx → Bool,
        (∑ t : (Fin n × Fin n) → Bool,
          oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v *
            bernWeight (pThinOfState spec k st) t) =
        oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v := fun v => by
      rw [← Finset.mul_sum, bernWeight_sum_one, mul_one]
    simp_rw [hT, ← Finset.mul_sum, bernWeight_sum_one, mul_one]
  · simp [hw]

lemma oneStepWeight_realAndVirt {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (A : Finset (Fin n × Fin n)) (l : L_idx) :
    (∑ s : OneStepOutcome n L_idx, if s.1 ∈ A ∧ s.2.1 l = true then oneStepWeight spec k st s else 0) =
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) A *
        pVirtOfState spec k st l := by
  rw [← oneStepPickProb_sum_subset spec k st A, Finset.sum_mul]
  unfold oneStepWeight
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : w ∈ A
  · simp only [hw, true_and, ↓reduceIte]
    rw [Fintype.sum_prod_type]
    have hT : ∀ v : L_idx → Bool,
        (∑ t : (Fin n × Fin n) → Bool,
          if v l = true then
            oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v *
              bernWeight (pThinOfState spec k st) t
          else 0) =
        oneStepPickProb spec k st w * (if v l = true then bernWeight (pVirtOfState spec k st) v else 0) := fun v => by
      by_cases hv : v l = true
      · simp only [hv, ↓reduceIte]; rw [← Finset.mul_sum, bernWeight_sum_one, mul_one]
      · simp [hv]
    simp_rw [hT, ← Finset.mul_sum, bernWeight_marginal]
  · simp [hw]

lemma oneStepWeight_realAndThin {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (A : Finset (Fin n × Fin n)) (u : Fin n × Fin n) :
    (∑ s : OneStepOutcome n L_idx, if s.1 ∈ A ∧ s.2.2 u = true then oneStepWeight spec k st s else 0) =
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) A *
        pThinOfState spec k st u := by
  rw [← oneStepPickProb_sum_subset spec k st A, Finset.sum_mul]
  unfold oneStepWeight
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : w ∈ A
  · simp only [hw, true_and, ↓reduceIte]
    rw [Fintype.sum_prod_type]
    have hT : ∀ v : L_idx → Bool,
        (∑ t : (Fin n × Fin n) → Bool,
          if t u = true then
            oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v *
              bernWeight (pThinOfState spec k st) t
          else 0) =
        oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v *
          pThinOfState spec k st u := fun v => by
      have hFact : ∀ t : (Fin n × Fin n) → Bool,
          (if t u = true then
            oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v *
              bernWeight (pThinOfState spec k st) t
          else 0) =
          (oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v) *
            (if t u = true then bernWeight (pThinOfState spec k st) t else 0) := fun t => by split_ifs <;> ring
      simp_rw [hFact, ← Finset.mul_sum, bernWeight_marginal]
    simp_rw [hT, ← Finset.sum_mul, ← Finset.mul_sum, bernWeight_sum_one, mul_one]
  · simp [hw]

lemma oneStepWeight_virt {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0) (l : L_idx) :
    (∑ s : OneStepOutcome n L_idx, if s.2.1 l = true then oneStepWeight spec k st s else 0) =
      pVirtOfState spec k st l := by
  have h := oneStepWeight_realAndVirt spec k st Finset.univ l
  simp only [Finset.mem_univ, true_and] at h
  rw [h]
  have h1 : realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) Finset.univ = 1 := by
    rw [← oneStepPickProb_sum_subset]; simp only [Finset.mem_univ, ↓reduceIte]
    exact oneStepPickProb_sum_one spec k st hNonempty
  rw [h1, one_mul]

lemma oneStepWeight_thin {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0) (u : Fin n × Fin n) :
    (∑ s : OneStepOutcome n L_idx, if s.2.2 u = true then oneStepWeight spec k st s else 0) =
      pThinOfState spec k st u := by
  have h := oneStepWeight_realAndThin spec k st Finset.univ u
  simp only [Finset.mem_univ, true_and] at h
  rw [h]
  have h1 : realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) Finset.univ = 1 := by
    rw [← oneStepPickProb_sum_subset]; simp only [Finset.mem_univ, ↓reduceIte]
    exact oneStepPickProb_sum_one spec k st hNonempty
  rw [h1, one_mul]

lemma oneStepWeight_virtPair {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    {l₁ l₂ : L_idx} (hNe : l₁ ≠ l₂) :
    (∑ s : OneStepOutcome n L_idx, if s.2.1 l₁ = true ∧ s.2.1 l₂ = true then oneStepWeight spec k st s else 0) =
      pVirtOfState spec k st l₁ * pVirtOfState spec k st l₂ := by
  unfold oneStepWeight
  rw [Fintype.sum_prod_type]
  have hIn : ∀ w : Fin n × Fin n,
      (∑ vt : (L_idx → Bool) × ((Fin n × Fin n) → Bool),
        if vt.1 l₁ = true ∧ vt.1 l₂ = true then
          oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) vt.1 *
            bernWeight (pThinOfState spec k st) vt.2
        else 0) =
      oneStepPickProb spec k st w * (pVirtOfState spec k st l₁ * pVirtOfState spec k st l₂) := fun w => by
    rw [Fintype.sum_prod_type]
    have hT : ∀ v : L_idx → Bool,
        (∑ t : (Fin n × Fin n) → Bool,
          if v l₁ = true ∧ v l₂ = true then
            oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v *
              bernWeight (pThinOfState spec k st) t
          else 0) =
        oneStepPickProb spec k st w *
          (if v l₁ = true ∧ v l₂ = true then bernWeight (pVirtOfState spec k st) v else 0) := fun v => by
      by_cases hv : v l₁ = true ∧ v l₂ = true
      · simp only [if_pos hv]; rw [← Finset.mul_sum, bernWeight_sum_one, mul_one]
      · simp only [if_neg hv, Finset.sum_const_zero, mul_zero]
    simp_rw [hT, ← Finset.mul_sum, bernWeight_pair_marginal _ hNe]
  simp_rw [hIn, ← Finset.sum_mul, oneStepPickProb_sum_one spec k st hNonempty, one_mul]

lemma oneStepWeight_thinPair {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    {u₁ u₂ : Fin n × Fin n} (hNe : u₁ ≠ u₂) :
    (∑ s : OneStepOutcome n L_idx, if s.2.2 u₁ = true ∧ s.2.2 u₂ = true then oneStepWeight spec k st s else 0) =
      pThinOfState spec k st u₁ * pThinOfState spec k st u₂ := by
  unfold oneStepWeight
  rw [Fintype.sum_prod_type]
  have hIn : ∀ w : Fin n × Fin n,
      (∑ vt : (L_idx → Bool) × ((Fin n × Fin n) → Bool),
        if vt.2 u₁ = true ∧ vt.2 u₂ = true then
          oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) vt.1 *
            bernWeight (pThinOfState spec k st) vt.2
        else 0) =
      oneStepPickProb spec k st w * (pThinOfState spec k st u₁ * pThinOfState spec k st u₂) := fun w => by
    rw [Fintype.sum_prod_type]
    have hT : ∀ v : L_idx → Bool,
        (∑ t : (Fin n × Fin n) → Bool,
          if t u₁ = true ∧ t u₂ = true then
            oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v *
              bernWeight (pThinOfState spec k st) t
          else 0) =
        oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v *
          (pThinOfState spec k st u₁ * pThinOfState spec k st u₂) := fun v => by
      have hFact : ∀ t : (Fin n × Fin n) → Bool,
          (if t u₁ = true ∧ t u₂ = true then
            oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v *
              bernWeight (pThinOfState spec k st) t
          else 0) =
          (oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v) *
            (if t u₁ = true ∧ t u₂ = true then bernWeight (pThinOfState spec k st) t else 0) := fun t => by split_ifs <;> ring
      simp_rw [hFact, ← Finset.mul_sum, bernWeight_pair_marginal _ hNe]
    simp_rw [hT, ← Finset.sum_mul, ← Finset.mul_sum, bernWeight_sum_one, mul_one]
  simp_rw [hIn, ← Finset.sum_mul, oneStepPickProb_sum_one spec k st hNonempty, one_mul]

lemma oneStepWeight_virtAndThin {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (l : L_idx) (u : Fin n × Fin n) :
    (∑ s : OneStepOutcome n L_idx, if s.2.1 l = true ∧ s.2.2 u = true then oneStepWeight spec k st s else 0) =
      pVirtOfState spec k st l * pThinOfState spec k st u := by
  unfold oneStepWeight
  rw [Fintype.sum_prod_type]
  have hIn : ∀ w : Fin n × Fin n,
      (∑ vt : (L_idx → Bool) × ((Fin n × Fin n) → Bool),
        if vt.1 l = true ∧ vt.2 u = true then
          oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) vt.1 *
            bernWeight (pThinOfState spec k st) vt.2
        else 0) =
      oneStepPickProb spec k st w * (pVirtOfState spec k st l * pThinOfState spec k st u) := fun w => by
    rw [Fintype.sum_prod_type]
    have hT : ∀ v : L_idx → Bool,
        (∑ t : (Fin n × Fin n) → Bool,
          if v l = true ∧ t u = true then
            oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v *
              bernWeight (pThinOfState spec k st) t
          else 0) =
        oneStepPickProb spec k st w *
          (if v l = true then bernWeight (pVirtOfState spec k st) v else 0) *
          pThinOfState spec k st u := fun v => by
      by_cases hv : v l = true
      · simp only [hv, true_and, ↓reduceIte]
        have hFact : ∀ t : (Fin n × Fin n) → Bool,
            (if t u = true then
              oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v *
                bernWeight (pThinOfState spec k st) t
            else 0) =
            (oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v) *
              (if t u = true then bernWeight (pThinOfState spec k st) t else 0) := fun t => by split_ifs <;> ring
        simp_rw [hFact, ← Finset.mul_sum, bernWeight_marginal]
      · simp [hv]
    simp_rw [hT, ← Finset.sum_mul, ← Finset.mul_sum, bernWeight_marginal]; ring
  simp_rw [hIn, ← Finset.sum_mul, oneStepPickProb_sum_one spec k st hNonempty, one_mul]

/-- Exact Band-1 line-hit probability equals `spec.targetRate k l` under slack! -/
lemma oneStepWeight_lineHit_eq_targetRate {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (l : L_idx) (hLt2 : (st.lineState l).1 < 2)
    (hSlack :
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) < 1) :
    (∑ s : OneStepOutcome n L_idx,
      if s.1 ∈ spec.linePts l ∨ s.2.1 l = true then oneStepWeight spec k st s else 0) =
    spec.targetRate k l := by
  have hInc : ∀ s : OneStepOutcome n L_idx,
      (if s.1 ∈ spec.linePts l ∨ s.2.1 l = true then oneStepWeight spec k st s else 0) =
      (if s.1 ∈ spec.linePts l then oneStepWeight spec k st s else 0) +
      (if s.2.1 l = true then oneStepWeight spec k st s else 0) -
      (if s.1 ∈ spec.linePts l ∧ s.2.1 l = true then oneStepWeight spec k st s else 0) := fun s => by
    by_cases h1 : s.1 ∈ spec.linePts l <;> by_cases h2 : s.2.1 l = true <;> simp [h1, h2]
  simp_rw [hInc, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [oneStepWeight_realHit, oneStepWeight_virt spec k st hNonempty, oneStepWeight_realAndVirt]
  set pR := realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l)
  have hpV : pVirtOfState spec k st l = (spec.targetRate k l - pR) / (1 - pR) := by
    unfold pVirtOfState virtualHitProb
    rw [if_pos hLt2]
    have h1m : 0 < 1 - pR := sub_pos.mpr hSlack.2.2
    have h0 : 0 ≤ (spec.targetRate k l - pR) / (1 - pR) := div_nonneg (sub_nonneg.mpr hSlack.1) h1m.le
    have h1 : (spec.targetRate k l - pR) / (1 - pR) ≤ 1 := by
      rw [div_le_one h1m]; linarith [hSlack.2.1]
    split_ifs with hGe
    · linarith [hSlack.2.2]
    · rw [max_eq_right h0, min_eq_right h1]
  rw [hpV]
  have h1m : 1 - pR ≠ 0 := (sub_pos.mpr hSlack.2.2).ne'
  field_simp [h1m]; ring

/-- Exact Band-2/3-or-thinning probability identity for any open site `u`. -/
lemma oneStepWeight_band23OrThin {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (u : Fin n × Fin n) :
    (∑ s : OneStepOutcome n L_idx,
      if s.1 ∈ band23KillerSet spec st u ∨ s.2.2 u = true then oneStepWeight spec k st s else 0) =
    band2DelProb spec k st u + band3DelProb spec k st u + pThinOfState spec k st u -
      (band2DelProb spec k st u + band3DelProb spec k st u) * pThinOfState spec k st u := by
  have hInc : ∀ s : OneStepOutcome n L_idx,
      (if s.1 ∈ band23KillerSet spec st u ∨ s.2.2 u = true then oneStepWeight spec k st s else 0) =
      (if s.1 ∈ band23KillerSet spec st u then oneStepWeight spec k st s else 0) +
      (if s.2.2 u = true then oneStepWeight spec k st s else 0) -
      (if s.1 ∈ band23KillerSet spec st u ∧ s.2.2 u = true then oneStepWeight spec k st s else 0) := fun s => by
    by_cases h1 : s.1 ∈ band23KillerSet spec st u <;> by_cases h2 : s.2.2 u = true <;> simp [h1, h2]
  simp_rw [hInc, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [oneStepWeight_realHit, oneStepWeight_thin spec k st hNonempty, oneStepWeight_realAndThin,
      realHitProb_band23KillerSet_eq]

/-- Helper: event probability monotonicity under `oneStepWeight`. -/
lemma oneStepWeight_prob_mono {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    {P Q : OneStepOutcome n L_idx → Prop} (hImp : ∀ s, P s → Q s) :
    (∑ s : OneStepOutcome n L_idx, if P s then oneStepWeight spec k st s else 0) ≤
    (∑ s : OneStepOutcome n L_idx, if Q s then oneStepWeight spec k st s else 0) := by
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hImp s h1) h2
  · exact oneStepWeight_nonneg spec k st s
  · exact le_rfl

/-- Helper: event union bound under `oneStepWeight`. -/
lemma oneStepWeight_prob_or_le {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (P Q : OneStepOutcome n L_idx → Prop) :
    (∑ s : OneStepOutcome n L_idx, if P s ∨ Q s then oneStepWeight spec k st s else 0) ≤
    (∑ s : OneStepOutcome n L_idx, if P s then oneStepWeight spec k st s else 0) +
    (∑ s : OneStepOutcome n L_idx, if Q s then oneStepWeight spec k st s else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have hNN := oneStepWeight_nonneg spec k st s
  by_cases hp : P s <;> by_cases hq : Q s <;> simp [hp, hq] <;> linarith

/-- Abstract `L_idx` 4-way union bound for `(P₁ ∨ Q₁) ∧ (P₂ ∨ Q₂)` under `oneStepWeight`. -/
lemma oneStepWeight_or_and_or_le {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (P₁ Q₁ P₂ Q₂ : OneStepOutcome n L_idx → Prop)
    [DecidablePred P₁] [DecidablePred Q₁] [DecidablePred P₂] [DecidablePred Q₂] :
    (∑ s : OneStepOutcome n L_idx, if (P₁ s ∨ Q₁ s) ∧ (P₂ s ∨ Q₂ s) then oneStepWeight spec k st s else 0) ≤
    (∑ s : OneStepOutcome n L_idx, if P₁ s ∧ P₂ s then oneStepWeight spec k st s else 0) +
    (∑ s : OneStepOutcome n L_idx, if P₁ s ∧ Q₂ s then oneStepWeight spec k st s else 0) +
    (∑ s : OneStepOutcome n L_idx, if Q₁ s ∧ P₂ s then oneStepWeight spec k st s else 0) +
    (∑ s : OneStepOutcome n L_idx, if Q₁ s ∧ Q₂ s then oneStepWeight spec k st s else 0) := by
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have hNN := oneStepWeight_nonneg spec k st s
  by_cases h1 : P₁ s <;> by_cases h2 : Q₁ s <;> by_cases h3 : P₂ s <;> by_cases h4 : Q₂ s <;>
    simp [h1, h2, h3, h4] <;> linarith

lemma oneStepWeight_pair_line_line_le {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    {l₁ l₂ : L_idx} (hlNe : l₁ ≠ l₂) :
    (∑ s : OneStepOutcome n L_idx,
      if (s.1 ∈ spec.linePts l₁ ∨ s.2.1 l₁ = true) ∧ (s.1 ∈ spec.linePts l₂ ∨ s.2.1 l₂ = true)
      then oneStepWeight spec k st s else 0) ≤
    realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₁ ∩ spec.linePts l₂) +
    realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₁) * pVirtOfState spec k st l₂ +
    realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₂) * pVirtOfState spec k st l₁ +
    pVirtOfState spec k st l₁ * pVirtOfState spec k st l₂ := by
  have h0 := oneStepWeight_or_and_or_le spec k st
    (fun s => s.1 ∈ spec.linePts l₁) (fun s => s.2.1 l₁ = true)
    (fun s => s.1 ∈ spec.linePts l₂) (fun s => s.2.1 l₂ = true)
  have h1 : (∑ s : OneStepOutcome n L_idx, if s.1 ∈ spec.linePts l₁ ∧ s.1 ∈ spec.linePts l₂ then oneStepWeight spec k st s else 0) =
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₁ ∩ spec.linePts l₂) := by
    rw [← oneStepWeight_realHit]
    refine Finset.sum_congr rfl fun s _ => by simp only [Finset.mem_inter]
  have h2 := oneStepWeight_realAndVirt spec k st (spec.linePts l₁) l₂
  have h3 : (∑ s : OneStepOutcome n L_idx, if s.2.1 l₁ = true ∧ s.1 ∈ spec.linePts l₂ then oneStepWeight spec k st s else 0) =
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₂) * pVirtOfState spec k st l₁ := by
    rw [← oneStepWeight_realAndVirt]
    refine Finset.sum_congr rfl fun s _ => by simp only [and_comm]
  have h4 := oneStepWeight_virtPair spec k st hNonempty hlNe
  rw [h1, h2, h3, h4] at h0; exact h0

lemma oneStepWeight_pair_line_b23_le {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (l₁ : L_idx) (u : Fin n × Fin n) :
    (∑ s : OneStepOutcome n L_idx,
      if (s.1 ∈ spec.linePts l₁ ∨ s.2.1 l₁ = true) ∧ (s.1 ∈ band23KillerSet spec st u ∨ s.2.2 u = true)
      then oneStepWeight spec k st s else 0) ≤
    realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₁ ∩ band23KillerSet spec st u) +
    realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₁) * pThinOfState spec k st u +
    realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (band23KillerSet spec st u) * pVirtOfState spec k st l₁ +
    pVirtOfState spec k st l₁ * pThinOfState spec k st u := by
  have h0 := oneStepWeight_or_and_or_le spec k st
    (fun s => s.1 ∈ spec.linePts l₁) (fun s => s.2.1 l₁ = true)
    (fun s => s.1 ∈ band23KillerSet spec st u) (fun s => s.2.2 u = true)
  have h1 : (∑ s : OneStepOutcome n L_idx, if s.1 ∈ spec.linePts l₁ ∧ s.1 ∈ band23KillerSet spec st u then oneStepWeight spec k st s else 0) =
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₁ ∩ band23KillerSet spec st u) := by
    rw [← oneStepWeight_realHit]
    refine Finset.sum_congr rfl fun s _ => by simp only [Finset.mem_inter]
  have h2 := oneStepWeight_realAndThin spec k st (spec.linePts l₁) u
  have h3 : (∑ s : OneStepOutcome n L_idx, if s.2.1 l₁ = true ∧ s.1 ∈ band23KillerSet spec st u then oneStepWeight spec k st s else 0) =
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (band23KillerSet spec st u) * pVirtOfState spec k st l₁ := by
    rw [← oneStepWeight_realAndVirt]
    refine Finset.sum_congr rfl fun s _ => by simp only [and_comm]
  have h4 := oneStepWeight_virtAndThin spec k st hNonempty l₁ u
  rw [h1, h2, h3, h4] at h0; exact h0

lemma oneStepWeight_pair_b23_b23_le {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    {u₁ u₂ : Fin n × Fin n} (huNe : u₁ ≠ u₂) :
    (∑ s : OneStepOutcome n L_idx,
      if (s.1 ∈ band23KillerSet spec st u₁ ∨ s.2.2 u₁ = true) ∧ (s.1 ∈ band23KillerSet spec st u₂ ∨ s.2.2 u₂ = true)
      then oneStepWeight spec k st s else 0) ≤
    realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (band23KillerSet spec st u₁ ∩ band23KillerSet spec st u₂) +
    realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (band23KillerSet spec st u₁) * pThinOfState spec k st u₂ +
    realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (band23KillerSet spec st u₂) * pThinOfState spec k st u₁ +
    pThinOfState spec k st u₁ * pThinOfState spec k st u₂ := by
  have h0 := oneStepWeight_or_and_or_le spec k st
    (fun s => s.1 ∈ band23KillerSet spec st u₁) (fun s => s.2.2 u₁ = true)
    (fun s => s.1 ∈ band23KillerSet spec st u₂) (fun s => s.2.2 u₂ = true)
  have h1 : (∑ s : OneStepOutcome n L_idx, if s.1 ∈ band23KillerSet spec st u₁ ∧ s.1 ∈ band23KillerSet spec st u₂ then oneStepWeight spec k st s else 0) =
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (band23KillerSet spec st u₁ ∩ band23KillerSet spec st u₂) := by
    rw [← oneStepWeight_realHit]
    refine Finset.sum_congr rfl fun s _ => by simp only [Finset.mem_inter]
  have h2 := oneStepWeight_realAndThin spec k st (band23KillerSet spec st u₁) u₂
  have h3 : (∑ s : OneStepOutcome n L_idx, if s.2.2 u₁ = true ∧ s.1 ∈ band23KillerSet spec st u₂ then oneStepWeight spec k st s else 0) =
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (band23KillerSet spec st u₂) * pThinOfState spec k st u₁ := by
    rw [← oneStepWeight_realAndThin]
    refine Finset.sum_congr rfl fun s _ => by simp only [and_comm]
  have h4 := oneStepWeight_thinPair spec k st hNonempty huNe
  rw [h1, h2, h3, h4] at h0; exact h0

/-! ### 2. Exact Single-Site & Single-Triple Transition under `stepFromCoins` -/

/-- Under `FullBand1Invariant`, an open site `u ∈ st.openSet` has `(st.lineState l).1 < 2` for every Band-1 line through `u`. -/
lemma open_site_band1Line_lt_two {n R0 : ℕ} {C : Type*}
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLine : ∀ l : PaperBand1LineIdx n R0, spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant spec st)
    {u : Fin n × Fin n} (hu : u ∈ st.openSet) (d : PaperBand1DirIdx R0) :
    (st.lineState (band1LineOfPtDir d u)).1 < 2 := by
  by_contra hGe
  have h2 : st.lineState (band1LineOfPtDir d u) = 2 := Fin.ext (by have := (st.lineState (band1LineOfPtDir d u)).2; omega)
  have huL : u ∈ spec.linePts (band1LineOfPtDir d u) := by
    rw [hLine]; exact mem_latticeLinePts_band1LineOfPtDir d u
  exact Finset.disjoint_left.mp (hInv1.1 (band1LineOfPtDir d u) h2) hu huL

/-- Exact characterization of `u ∈ (stepFromCoins ...).openSet` in terms of Band-1 line hits and Band-2/3+thin events! -/
lemma stepFromCoins_site_open_iff {n R0 : ℕ} {C : Type*}
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLine : ∀ l : PaperBand1LineIdx n R0, spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept)
    (hB2Col : ∀ p w v, spec.isBand2Triple p w v → Collinear (Process.toZ p) (Process.toZ w) (Process.toZ v))
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant spec st)
    {u : Fin n × Fin n} (hu : u ∈ st.openSet)
    {w : Fin n × Fin n} (hwO : w ∈ st.openSet)
    (virt : PaperBand1LineIdx n R0 → Bool) (thin : (Fin n × Fin n) → Bool) :
    u ∈ (stepFromCoins spec.linePts st w virt thin).openSet ↔
      (w ∉ band23KillerSet spec st u ∧ thin u = false ∧
       ∀ d : PaperBand1DirIdx R0,
         siteStateSig st u d = true →
         ¬ (w ∈ spec.linePts (band1LineOfPtDir d u) ∨ virt (band1LineOfPtDir d u) = true)) := by
  have hB1Mem : ∀ l : PaperBand1LineIdx n R0, u ∈ spec.linePts l → l = band1LineOfPtDir l.dirIdx u := fun l hul => by
    rw [hLine] at hul
    exact (mem_latticeLinePts_iff_eq_band1LineOfPtDir l u).mp hul
  constructor
  · intro hOpen
    unfold stepFromCoins at hOpen; dsimp only at hOpen
    have hSurv := Finset.mem_sdiff.mp (Finset.mem_filter.mp hOpen).1
    have hThin : thin u = false := (Finset.mem_filter.mp hOpen).2
    refine ⟨?_, hThin, ?_⟩
    · intro hwB23
      apply hSurv.2
      unfold band23KillerSet at hwB23
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      rcases Finset.mem_union.mp hwB23 with h2 | h3
      · unfold band2KillerSet at h2
        rcases (Finset.mem_filter.mp h2).2 with ⟨p, hp, hB2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr ⟨p, hp, hB2Col p w u hB2⟩⟩
      · exact ((mem_band3KillerSet_iff spec st u w).mp h3).2.1
    · intro d hSig1 hHit
      have hSt1 : st.lineState (band1LineOfPtDir d u) = 1 := by
        unfold siteStateSig at hSig1; exact of_decide_eq_true hSig1
      have huL : u ∈ spec.linePts (band1LineOfPtDir d u) := by
        rw [hLine]; exact mem_latticeLinePts_band1LineOfPtDir d u
      apply hSurv.2
      rcases hHit with hwL | hvT
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_biUnion.mpr ⟨band1LineOfPtDir d u, Finset.mem_univ _, ?_⟩
        rw [if_pos ⟨hwL, hSt1⟩]; exact huL
      · by_cases hwL : w ∈ spec.linePts (band1LineOfPtDir d u)
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_biUnion.mpr ⟨band1LineOfPtDir d u, Finset.mem_univ _, ?_⟩
          rw [if_pos ⟨hwL, hSt1⟩]; exact huL
        · refine Finset.mem_union_right _ ?_
          refine Finset.mem_biUnion.mpr ⟨band1LineOfPtDir d u, Finset.mem_univ _, ?_⟩
          have hLt2 : (st.lineState (band1LineOfPtDir d u)).1 < 2 := by rw [hSt1]; decide
          have hVF : (st.lineState (band1LineOfPtDir d u)).1 < 2 ∧ w ∉ spec.linePts (band1LineOfPtDir d u) ∧
              virt (band1LineOfPtDir d u) = true := ⟨hLt2, hwL, hvT⟩
          have hNext2 : (if (st.lineState (band1LineOfPtDir d u)).1 < 2 ∧ w ∉ spec.linePts (band1LineOfPtDir d u) ∧
                virt (band1LineOfPtDir d u) = true then
                bumpLineState (if w ∈ spec.linePts (band1LineOfPtDir d u) then
                  bumpLineState (st.lineState (band1LineOfPtDir d u))
                else st.lineState (band1LineOfPtDir d u))
              else if w ∈ spec.linePts (band1LineOfPtDir d u) then
                bumpLineState (st.lineState (band1LineOfPtDir d u))
              else st.lineState (band1LineOfPtDir d u)) = 2 := by
            rw [if_pos hVF, if_neg hwL, hSt1]; rfl
          rw [if_pos ⟨hVF, hNext2⟩]; exact huL
  · rintro ⟨hwNot23, hThin, hNoHit1⟩
    by_contra hNotOpen
    have hImp := stepFromCoins_notMem_openSet_imp spec st w virt thin hu hNotOpen
    rcases hImp with hwS2 | ⟨l, hlClose, hvT⟩ | hT
    · rcases Finset.mem_union.mp hwS2 with hGeo | hB1
      · have hGeoSym : u ∈ geometricBlocked st.placed w := by
          rcases (Finset.mem_filter.mp hGeo).2 with rfl | ⟨p, hp, hCol⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨p, hp, by rwa [collinear_symm_23]⟩⟩
        by_cases hB2 : w ∈ band2KillerSet spec st u
        · exact hwNot23 (Finset.mem_union_left _ hB2)
        · by_cases hB1Close : ∃ l ∈ band1CloseSet spec st u, w ∈ spec.linePts l
          · rcases hB1Close with ⟨l, hlC, hwl⟩
            rcases Finset.mem_filter.mp hlC with ⟨_, hSt1, hul⟩
            have hlEq := hB1Mem l hul
            have hSig1 : siteStateSig st u l.dirIdx = true := by
              unfold siteStateSig; rw [← hlEq, hSt1]; rfl
            exact hNoHit1 l.dirIdx hSig1 (Or.inl (hlEq ▸ hwl))
          · push Not at hB1Close
            exact hwNot23 (Finset.mem_union_right _ ((mem_band3KillerSet_iff spec st u w).mpr ⟨hwO, hGeoSym, hB2, hB1Close⟩))
      · rcases Finset.mem_biUnion.mp hB1 with ⟨l, hlC, hwl⟩
        rcases Finset.mem_filter.mp hlC with ⟨_, hSt1, hul⟩
        have hlEq := hB1Mem l hul
        have hSig1 : siteStateSig st u l.dirIdx = true := by
          unfold siteStateSig; rw [← hlEq, hSt1]; rfl
        exact hNoHit1 l.dirIdx hSig1 (Or.inl (hlEq ▸ hwl))
    · rcases Finset.mem_filter.mp hlClose with ⟨_, hSt1, hul⟩
      have hlEq := hB1Mem l hul
      have hSig1 : siteStateSig st u l.dirIdx = true := by
        unfold siteStateSig; rw [← hlEq, hSt1]; rfl
      exact hNoHit1 l.dirIdx hSig1 (Or.inr (hlEq ▸ hvT))
    · rw [hThin] at hT; exact Bool.false_ne_true hT

/-- Exact signature update for an open site `u` whose Band-1 lines experience hit predicate `hitL`. -/
lemma stepFromCoins_site_sig_eq {n R0 : ℕ} {C : Type*}
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLine : ∀ l : PaperBand1LineIdx n R0, spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant spec st)
    {u : Fin n × Fin n} (hu : u ∈ st.openSet)
    (w : Fin n × Fin n) (virt : PaperBand1LineIdx n R0 → Bool) (thin : (Fin n × Fin n) → Bool)
    (d : PaperBand1DirIdx R0) (hSig0 : siteStateSig st u d = false) :
    siteStateSig (stepFromCoins spec.linePts st w virt thin) u d =
      decide (w ∈ spec.linePts (band1LineOfPtDir d u) ∨ virt (band1LineOfPtDir d u) = true) := by
  set l := band1LineOfPtDir d u
  have hLt2 : (st.lineState l).1 < 2 := open_site_band1Line_lt_two spec hLine st hInv1 hu d
  have hSt0 : st.lineState l = 0 := by
    have hNe1 : st.lineState l ≠ 1 := fun h1 => by
      have : siteStateSig st u d = true := by unfold siteStateSig; rw [h1]; rfl
      rw [hSig0] at this; exact Bool.false_ne_true this
    have hv := (st.lineState l).2
    exact Fin.ext (by have : (st.lineState l).1 ≠ 1 := fun h => hNe1 (Fin.ext h); omega)
  have hB0 : bumpLineState (0 : Fin 3) = 1 := by unfold bumpLineState; decide
  by_cases hwL : w ∈ spec.linePts l
  · have hNext : (stepFromCoins spec.linePts st w virt thin).lineState l = 1 := by
      unfold stepFromCoins; dsimp only
      rw [if_neg (fun h => h.2.1 hwL), if_pos hwL, hSt0, hB0]
    unfold siteStateSig; rw [hNext]
    exact (decide_eq_true rfl).trans (decide_eq_true (Or.inl hwL)).symm
  · by_cases hvT : virt l = true
    · have hNext : (stepFromCoins spec.linePts st w virt thin).lineState l = 1 := by
        unfold stepFromCoins; dsimp only
        rw [if_pos ⟨hLt2, hwL, hvT⟩, if_neg hwL, hSt0, hB0]
      unfold siteStateSig; rw [hNext]
      exact (decide_eq_true rfl).trans (decide_eq_true (Or.inr hvT)).symm
    · have hNext : (stepFromCoins spec.linePts st w virt thin).lineState l = 0 := by
        unfold stepFromCoins; dsimp only
        rw [if_neg (fun h => hvT h.2.2), if_neg hwL, hSt0]
      unfold siteStateSig; rw [hNext]
      exact (decide_eq_false (by decide : (0 : Fin 3) ≠ 1)).trans
        (decide_eq_false (not_or.mpr ⟨hwL, hvT⟩)).symm

/-- When `siteStateSig st u d = true` and `l` is NOT hit, `siteStateSig next u d = true` stays unchanged! -/
lemma stepFromCoins_site_sig_stay_true {n R0 : ℕ}
    (linePts : PaperBand1LineIdx n R0 → Finset (Fin n × Fin n))
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (u w : Fin n × Fin n) (virt : PaperBand1LineIdx n R0 → Bool) (thin : (Fin n × Fin n) → Bool)
    (d : PaperBand1DirIdx R0) (hSig1 : siteStateSig st u d = true)
    (hNoHit : ¬ (w ∈ linePts (band1LineOfPtDir d u) ∨ virt (band1LineOfPtDir d u) = true)) :
    siteStateSig (stepFromCoins linePts st w virt thin) u d = true := by
  rcases not_or.mp hNoHit with ⟨hwL, hvT⟩
  have hNext : (stepFromCoins linePts st w virt thin).lineState (band1LineOfPtDir d u) =
      st.lineState (band1LineOfPtDir d u) := by
    unfold stepFromCoins; dsimp only
    rw [if_neg (fun h => hvT h.2.2), if_neg hwL]
  unfold siteStateSig at hSig1 ⊢; rw [hNext]; exact hSig1

/-- Every Band-2 or Band-3 killer of `u` lies in `st.openSet ∩ geometricBlocked st.placed u`. -/
lemma band23KillerSet_subset_open_geomBlocked_gen {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (hB2Col : ∀ p w v, spec.isBand2Triple p w v → Collinear (toZ p) (toZ w) (toZ v))
    (st : FullProcessState n L_idx) (u : Fin n × Fin n) :
    band23KillerSet spec st u ⊆ st.openSet ∩ geometricBlocked st.placed u := by
  intro w hw
  unfold band23KillerSet at hw
  rcases Finset.mem_union.mp hw with hw2 | hw3
  · unfold band2KillerSet at hw2
    rcases Finset.mem_filter.mp hw2 with ⟨hwO, p, hp, hLat⟩
    refine Finset.mem_inter.mpr ⟨hwO, Finset.mem_filter.mpr ⟨Finset.mem_univ w, Or.inr ⟨p, hp, ?_⟩⟩⟩
    have hCol : Collinear (toZ p) (toZ w) (toZ u) := hB2Col p w u hLat
    rwa [collinear_symm_23]
  · rcases (mem_band3KillerSet_iff spec st u w).mp hw3 with ⟨hwO, hGeo, _, _⟩
    refine Finset.mem_inter.mpr ⟨hwO, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩⟩
    rcases (Finset.mem_filter.mp hGeo).2 with rfl | ⟨p, hp, hCol⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨p, hp, by rwa [collinear_symm_23]⟩

/-- For ANY Band-1 line `l` through `u`, `band23KillerSet spec st u ∩ spec.linePts l ⊆ {u}`! -/
lemma band23KillerSet_inter_band1Line_subset_singleton {n k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (hR0RB2 : R0 ≤ RB2) (C0 uMax eta1 : ℝ)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st)
    (hInvSt : StateInvariant k st.toProcessState)
    (l : PaperBand1LineIdx n R0) {u : Fin n × Fin n}
    (huOpen : u ∈ st.openSet)
    (huL : u ∈ latticeLinePts l.dir l.toLatticeIntercept) :
    band23KillerSet (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st u ∩
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).linePts l ⊆ {u} := by
  intro w hw
  rcases Finset.mem_inter.mp hw with ⟨hw23, hwL⟩
  rcases Finset.mem_union.mp hw23 with hw2 | hw3
  · rw [Finset.mem_singleton]
    by_contra hwNe
    rcases (Finset.mem_filter.mp hw2).2 with ⟨p, _, hpw, _, _, hCol, hR0Lt, _⟩
    have hdPrim : IsPrimitiveVec l.dir := paperBand1Dir_isPrimitiveVec l.dirIdx
    have hdR0 : rInfVec l.dir ≤ R0 := paperBand1Dir_rInfVec_le l.dirIdx
    have huEq := (Finset.mem_filter.mp huL).2
    have hwEq := (Finset.mem_filter.mp hwL).2
    have hDetDWU : det2 l.dir ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ)) = 0 := by
      unfold det2; dsimp only; linarith
    set wp : ℤ × ℤ := ((w.1 : ℤ) - (p.1 : ℤ), (w.2 : ℤ) - (p.2 : ℤ))
    have hwpNe0 : wp ≠ (0, 0) := fun h0 => hpw (by
      have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0; dsimp only [wp] at h1 h2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    have hwuNe0 : ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ)) ≠ (0, 0) := fun h0 => hwNe (by
      have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0; dsimp only at h1 h2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    have hDetWPWU : det2 wp ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ)) = 0 := by
      have hColEq : ((w.1 : ℤ) - (p.1 : ℤ)) * ((u.2 : ℤ) - (p.2 : ℤ)) =
          ((w.2 : ℤ) - (p.2 : ℤ)) * ((u.1 : ℤ) - (p.1 : ℤ)) := hCol
      unfold det2; dsimp only [wp]; linear_combination -hColEq
    have hDetPrim : det2 (primVec wp) ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ)) = 0 := by
      have hgPos : ((gcdVec wp : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (gcdVec_pos_of_ne_zero hwpNe0).ne'
      have hScale : ((gcdVec wp : ℕ) : ℤ) * det2 (primVec wp) ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ)) = 0 := by
        rw [← det2_smul_left, mul_primVec_eq]; exact hDetWPWU
      exact (mul_eq_zero.mp hScale).resolve_left hgPos
    have hDetDP : det2 l.dir (primVec wp) = 0 := by
      unfold det2 at hDetDWU hDetPrim ⊢; dsimp only at hDetDWU hDetPrim ⊢
      by_cases hdx : (w.1 : ℤ) - (u.1 : ℤ) ≠ 0
      · have : ((w.1 : ℤ) - (u.1 : ℤ)) * (l.dir.1 * (primVec wp).2 - l.dir.2 * (primVec wp).1) = 0 := by
          linear_combination (primVec wp).1 * hDetDWU - l.dir.1 * hDetPrim
        exact (mul_eq_zero.mp this).resolve_left hdx
      · push Not at hdx
        have hdy : (w.2 : ℤ) - (u.2 : ℤ) ≠ 0 := fun h => hwuNe0 (Prod.ext hdx h)
        have : ((w.2 : ℤ) - (u.2 : ℤ)) * (l.dir.1 * (primVec wp).2 - l.dir.2 * (primVec wp).1) = 0 := by
          linear_combination (primVec wp).2 * hDetDWU - l.dir.2 * hDetPrim
        exact (mul_eq_zero.mp this).resolve_left hdy
    have hEqR := rInfVec_eq_of_isPrimitiveVec_det2_zero hdPrim (isPrimitiveVec_primVec hwpNe0) hDetDP
    omega
  · exact band3KillerSet_inter_band1Line_subset_singleton hn R0 M_dir RB2 hR0RB2 C0 uMax eta1 st
      hInv1 hInvSt l huOpen huL (Finset.mem_inter.mpr ⟨hw3, hwL⟩)

/-- Standalone pairwise event-overlap cap for any `m`-tuple of distinct high-slope open sites (`openTuple_pair_overlap_le`). -/
private lemma openTuple_pair_overlap_le
    {n k R0 RB2 m : ℕ} {C : Type*} (hR0RB2 : R0 ≤ RB2)
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLine : ∀ l : PaperBand1LineIdx n R0, spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept)
    (hB2 : spec.isBand2Triple = isLatticeBand2Triple R0 RB2)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant spec st) (hInvSt : StateInvariant k st.toProcessState)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (u : Fin m → Fin n × Fin n) (huNe : Function.Injective u)
    (huOpen : ∀ i : Fin m, u i ∈ st.openSet)
    (huB3 : ∀ i j : Fin m, i ≠ j →
      RB2 < rInfVec (primVec (((u j).1.1 : ℤ) - ((u i).1.1 : ℤ), ((u j).2.1 : ℤ) - ((u i).2.1 : ℤ))))
    (hB23Sing : ∀ i : Fin m, ∀ d : PaperBand1DirIdx R0,
      band23KillerSet spec st (u i) ∩ spec.linePts (band1LineOfPtDir d (u i)) ⊆ {u i})
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0, (st.lineState l).1 < 2 →
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {Q_min p_col_max M_4cyc M_cone R1_max H_sl_max P_thin_max : ℝ}
    (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max) (hM4NN : 0 ≤ M_4cyc) (hMconeNN : 0 ≤ M_cone)
    (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max)
    (hQGe : ∀ c ∈ spec.A_cur k, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ))
    (hColHit : ∀ i j : Fin m, i ≠ j →
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c')
        (st.openSet ∩ primLinePts (u i) (u j)) ≤ p_col_max)
    (hM4 : ∀ i j : Fin m, i ≠ j → ((allFourCycleMidpoints R0 st.placed st.openSet (u i) (u j)).card : ℝ) ≤ M_4cyc)
    (hCone : ∀ i j : Fin m, i ≠ j → ∀ d : PaperBand1DirIdx R0,
      let l := band1LineOfPtDir d (u i)
      (((st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept) ∩ geometricBlocked st.placed (u j)).card : ℝ) ≤ 1 + M_cone)
    (hR1Le : ∀ i : Fin m, ∀ d : PaperBand1DirIdx R0, spec.targetRate k (band1LineOfPtDir d (u i)) ≤ R1_max)
    (hSlLe : ∀ i : Fin m,
      band2DelProb spec k st (u i) + band3DelProb spec k st (u i) ≤ H_sl_max ∧
      pThinOfState spec k st (u i) ≤ P_thin_max)
    (e₁ e₂ : (Fin m × PaperBand1DirIdx R0) ⊕ Fin m) (hNe : e₁ ≠ e₂) :
    let E : ((Fin m × PaperBand1DirIdx R0) ⊕ Fin m) → OneStepOutcome n (PaperBand1LineIdx n R0) → Prop := fun e s =>
      match e with
      | Sum.inl (i, d) => s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true
      | Sum.inr i => s.1 ∈ band23KillerSet spec st (u i) ∨ s.2.2 (u i) = true
    (∑ s : OneStepOutcome n (PaperBand1LineIdx n R0), if E e₁ s ∧ E e₂ s then oneStepWeight spec k st s else 0) ≤
      p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2 := by
  intro E
  have hB2Col : ∀ p w v, spec.isBand2Triple p w v → Collinear (toZ p) (toZ w) (toZ v) := fun p w v h => by
    rw [hB2] at h; exact h.2.2.2.1
  let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
  change _ ≤ pairCap
  have hVirtLe : ∀ i d, pVirtOfState spec k st (band1LineOfPtDir d (u i)) ≤ R1_max := fun i d =>
    le_trans (pVirtOfState_le_target spec k st _ (by
      have hLt2 := open_site_band1Line_lt_two spec hLine st hInv1 (huOpen i) d
      exact le_trans (realHitProb_bounds _ _ _ _ (spec.hp0 k) (spec.hpSum k).le).1 (hSlackAll _ hLt2).1))
      (hR1Le i d)
  have hRealLineLe : ∀ i d,
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c')
        (spec.linePts (band1LineOfPtDir d (u i))) ≤ R1_max := fun i d => by
    have hLt2 := open_site_band1Line_lt_two spec hLine st hInv1 (huOpen i) d
    exact le_trans (hSlackAll _ hLt2).1 (hR1Le i d)
  have hB23RealLe : ∀ i,
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c')
        (band23KillerSet spec st (u i)) ≤ H_sl_max := fun i => by
    rw [realHitProb_band23KillerSet_eq]; exact (hSlLe i).1
  have hB1xB23 : ∀ (id : Fin m × PaperBand1DirIdx R0) (j : Fin m),
      (∑ s : OneStepOutcome n (PaperBand1LineIdx n R0),
        if E (Sum.inl id) s ∧ E (Sum.inr j) s then oneStepWeight spec k st s else 0) ≤ pairCap := fun id j => by
    set l₁ := band1LineOfPtDir id.2 (u id.1)
    have hBase := oneStepWeight_pair_line_b23_le spec k st hNonempty l₁ (u j)
    have hInterCard : ((spec.linePts l₁ ∩ band23KillerSet spec st (u j)).card : ℝ) ≤ 1 + M_cone := by
      by_cases hij : id.1 = j
      · subst hij
        have hSub1 : spec.linePts l₁ ∩ band23KillerSet spec st (u id.1) ⊆ {u id.1} := by
          rw [Finset.inter_comm]; exact hB23Sing id.1 id.2
        have hC1 : ((spec.linePts l₁ ∩ band23KillerSet spec st (u id.1)).card : ℝ) ≤ 1 := by
          exact_mod_cast le_trans (Finset.card_le_card hSub1) (by simp)
        linarith only [hC1, hMconeNN]
      · have hSub2 : spec.linePts l₁ ∩ band23KillerSet spec st (u j) ⊆
            (st.openSet ∩ latticeLinePts l₁.dir l₁.toLatticeIntercept) ∩ geometricBlocked st.placed (u j) := by
          intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hwL, hw23⟩
          rw [hLine] at hwL
          have hwOG := band23KillerSet_subset_open_geomBlocked_gen spec hB2Col st (u j) hw23
          rcases Finset.mem_inter.mp hwOG with ⟨hwO, hwG⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hwO, hwL⟩, hwG⟩
        exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub2)) (hCone id.1 j hij id.2)
    have hInterProb : realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c')
        (spec.linePts l₁ ∩ band23KillerSet spec st (u j)) ≤ (1 + M_cone) / Q_min :=
      le_trans (realHitProb_le_card_div _ _ _ _ hQPos (spec.hp0 k) (spec.hpSum k) hQGe)
        (div_le_div_of_nonneg_right hInterCard hQPos.le)
    have hP1 := mul_le_mul (hRealLineLe id.1 id.2) (hSlLe j).2 (pThinOfState_bounds spec k st (u j)).1 hR1NN
    have hP2 := mul_le_mul (hB23RealLe j) (hVirtLe id.1 id.2) (pVirtOfState_bounds spec k st l₁).1 hHslNN
    have hP3 := mul_le_mul (hVirtLe id.1 id.2) (hSlLe j).2 (pThinOfState_bounds spec k st (u j)).1 hR1NN
    have hDivLe : (1 + M_cone) / Q_min ≤ (2 + M_4cyc + M_cone) / Q_min :=
      div_le_div_of_nonneg_right (by linarith only [hM4NN]) hQPos.le
    have hSqLe : R1_max * P_thin_max + H_sl_max * R1_max + R1_max * P_thin_max ≤
        4 * (R1_max + H_sl_max + P_thin_max) ^ 2 := by nlinarith only [hR1NN, hHslNN, hPthinNN]
    dsimp only [E, pairCap]; linarith only [hBase, hInterProb, hP1, hP2, hP3, hDivLe, hSqLe, hColNN]
  cases e₁ with
  | inl id1 =>
    cases e₂ with
    | inl id2 =>
      set l₁ := band1LineOfPtDir id1.2 (u id1.1)
      set l₂ := band1LineOfPtDir id2.2 (u id2.1)
      have hlNe : l₁ ≠ l₂ := by
        by_cases hi : id1.1 = id2.1
        · intro hEq; apply hNe
          have hd : id1.2 = id2.2 := by
            have := congrArg PaperBand1LineIdx.dirIdx hEq
            simpa only [l₁, l₂, band1LineOfPtDir_dirIdx] using this
          exact congrArg Sum.inl (Prod.ext hi hd)
        · exact band3Triple_band1Lines_disjoint hR0RB2 (fun h => hi (huNe h)) (huB3 id1.1 id2.1 hi) id1.2 id2.2
      have hInterCard : (spec.linePts l₁ ∩ spec.linePts l₂).card ≤ 1 := by
        rw [hLine l₁, hLine l₂]
        exact Finset.card_le_one.mpr fun p hp q hq => by
          by_contra hpq
          rcases Finset.mem_inter.mp hp with ⟨hp1, hp2⟩
          rcases Finset.mem_inter.mp hq with ⟨hq1, hq2⟩
          have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hq1).2
          have h3 := (Finset.mem_filter.mp hp2).2; have h4 := (Finset.mem_filter.mp hq2).2
          have hDet1 : det2 l₁.dir ((q.1.1 : ℤ) - (p.1.1 : ℤ), (q.2.1 : ℤ) - (p.2.1 : ℤ)) = 0 := by unfold det2; dsimp only; linarith only [h1, h2]
          have hDet2 : det2 l₂.dir ((q.1.1 : ℤ) - (p.1.1 : ℤ), (q.2.1 : ℤ) - (p.2.1 : ℤ)) = 0 := by unfold det2; dsimp only; linarith only [h3, h4]
          have hVecNe : ((q.1.1 : ℤ) - (p.1.1 : ℤ), (q.2.1 : ℤ) - (p.2.1 : ℤ)) ≠ (0, 0) := fun h0 => hpq (by
            have hx := congrArg Prod.fst h0; have hy := congrArg Prod.snd h0; dsimp only at hx hy
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
          have hDirDet : l₁.dirIdx.1.1 * l₂.dirIdx.1.2 - l₁.dirIdx.1.2 * l₂.dirIdx.1.1 = 0 := by
            have hx := hDet1; have hy := hDet2; unfold det2 at hx hy; dsimp only at hx hy
            by_cases hdx : (q.1.1 : ℤ) - (p.1.1 : ℤ) ≠ 0
            · have : ((q.1.1 : ℤ) - (p.1.1 : ℤ)) * (l₁.dir.1 * l₂.dir.2 - l₁.dir.2 * l₂.dir.1) = 0 := by
                linear_combination l₂.dir.1 * hx - l₁.dir.1 * hy
              exact (mul_eq_zero.mp this).resolve_left hdx
            · push Not at hdx
              have hdy : (q.2.1 : ℤ) - (p.2.1 : ℤ) ≠ 0 := fun h => hVecNe (Prod.ext hdx h)
              have : ((q.2.1 : ℤ) - (p.2.1 : ℤ)) * (l₁.dir.1 * l₂.dir.2 - l₁.dir.2 * l₂.dir.1) = 0 := by
                linear_combination l₂.dir.2 * hx - l₁.dir.2 * hy
              exact (mul_eq_zero.mp this).resolve_left hdy
          have hDirEq : l₁.dirIdx = l₂.dirIdx := by
            by_contra hNeD; exact paperBand1Dir_det_ne_zero hNeD hDirDet
          have hEqL : l₁ = l₂ := by
            have hP1 := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l₁ p).mp hp1
            have hP2 := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l₂ p).mp hp2
            rw [hP1, hP2, hDirEq]
          exact hlNe hEqL
      have hBase := oneStepWeight_pair_line_line_le spec k st hNonempty hlNe
      have hInterProb : realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c')
          (spec.linePts l₁ ∩ spec.linePts l₂) ≤ 1 / Q_min :=
        le_trans (realHitProb_le_card_div _ _ _ _ hQPos (spec.hp0 k) (spec.hpSum k) hQGe)
          (div_le_div_of_nonneg_right (by exact_mod_cast hInterCard) hQPos.le)
      have hP1 := mul_le_mul (hRealLineLe id1.1 id1.2) (hVirtLe id2.1 id2.2) (pVirtOfState_bounds spec k st l₂).1 hR1NN
      have hP2 := mul_le_mul (hRealLineLe id2.1 id2.2) (hVirtLe id1.1 id1.2) (pVirtOfState_bounds spec k st l₁).1 hR1NN
      have hP3 := mul_le_mul (hVirtLe id1.1 id1.2) (hVirtLe id2.1 id2.2) (pVirtOfState_bounds spec k st l₂).1 hR1NN
      have hDivLe : 1 / Q_min ≤ (2 + M_4cyc + M_cone) / Q_min :=
        div_le_div_of_nonneg_right (by linarith only [hM4NN, hMconeNN]) hQPos.le
      have hSqLe : R1_max * R1_max + R1_max * R1_max + R1_max * R1_max ≤
          4 * (R1_max + H_sl_max + P_thin_max) ^ 2 := by nlinarith only [hR1NN, hHslNN, hPthinNN]
      have hSubGoal : (∑ s : OneStepOutcome n (PaperBand1LineIdx n R0),
            if (s.1 ∈ spec.linePts l₁ ∨ s.2.1 l₁ = true) ∧ (s.1 ∈ spec.linePts l₂ ∨ s.2.1 l₂ = true)
            then oneStepWeight spec k st s else 0) ≤ pairCap := by
        dsimp only [pairCap]; linarith only [hBase, hInterProb, hP1, hP2, hP3, hDivLe, hSqLe, hColNN]
      exact le_trans (le_of_eq (Finset.sum_congr rfl fun s _ => ite_eq_ite_of_iff Iff.rfl _ _)) hSubGoal
    | inr j =>
      exact le_trans (le_of_eq (Finset.sum_congr rfl fun s _ => ite_eq_ite_of_iff Iff.rfl _ _)) (hB1xB23 id1 j)
  | inr i =>
    cases e₂ with
    | inl id2 =>
      exact le_trans (le_of_eq (Finset.sum_congr rfl fun s _ => ite_eq_ite_of_iff and_comm _ _)) (hB1xB23 id2 i)
    | inr j =>
      have hij : i ≠ j := fun h => hNe (congrArg Sum.inr h)
      have huij : u i ≠ u j := fun h => hij (huNe h)
      have hBase := oneStepWeight_pair_b23_b23_le spec k st hNonempty huij
      have hB23Sharp := realHitProb_band23KillerSet_inter_highSlopeLine_sharp hR0RB2 spec
        hLine hB2 st hInv1 hInvSt hQPos hQGe huij (huOpen i) (huOpen j)
        (huB3 i j hij) (hColHit i j hij)
      have hM4Div : (2 + ((allFourCycleMidpoints R0 st.placed st.openSet (u i) (u j)).card : ℝ)) / Q_min ≤
          (2 + M_4cyc + M_cone) / Q_min :=
        div_le_div_of_nonneg_right (by linarith only [hM4 i j hij, hMconeNN]) hQPos.le
      have hP1 := mul_le_mul (hB23RealLe i) (hSlLe j).2 (pThinOfState_bounds spec k st (u j)).1 hHslNN
      have hP2 := mul_le_mul (hB23RealLe j) (hSlLe i).2 (pThinOfState_bounds spec k st (u i)).1 hHslNN
      have hP3 := mul_le_mul (hSlLe i).2 (hSlLe j).2 (pThinOfState_bounds spec k st (u j)).1 hPthinNN
      have hSqLe : H_sl_max * P_thin_max + H_sl_max * P_thin_max + P_thin_max * P_thin_max ≤
          4 * (R1_max + H_sl_max + P_thin_max) ^ 2 := by nlinarith only [hR1NN, hHslNN, hPthinNN]
      have hSubGoal : (∑ s : OneStepOutcome n (PaperBand1LineIdx n R0),
            if (s.1 ∈ band23KillerSet spec st (u i) ∨ s.2.2 (u i) = true) ∧
               (s.1 ∈ band23KillerSet spec st (u j) ∨ s.2.2 (u j) = true)
            then oneStepWeight spec k st s else 0) ≤ pairCap := by
        dsimp only [pairCap]; linarith only [hBase, hB23Sharp, hM4Div, hP1, hP2, hP3, hSqLe]
      exact le_trans (le_of_eq (Finset.sum_congr rfl fun s _ => ite_eq_ite_of_iff Iff.rfl _ _)) hSubGoal

/-- **GENERIC SINGLE-TRIPLE ONE-STEP DRIFT (`fullThreeBandKernel_oneStep_openTriple_drift_gen`)**:
    Completely polymorphic in `spec` (so `certStageGrid` NEVER enters `isDefEq`!) — proves exact
    one-step drift for ANY `m`-tuple (`m = 3` for `R_k / R̂_k`, `m = 2` for `S_k / Ŝ_k`!) of
    distinct open Band-3 pairwise high-slope sites! -/
theorem fullThreeBandKernel_oneStep_openTuple_drift_gen
    {n N k R0 RB2 m : ℕ} {C : Type*} (hR0RB2 : R0 ≤ RB2) (hk : k < N)
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLine : ∀ l : PaperBand1LineIdx n R0, spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept)
    (hB2 : spec.isBand2Triple = isLatticeBand2Triple R0 RB2)
    (u : Fin m → Fin n × Fin n)
    (huNe : Function.Injective u)
    (huB3 : ∀ i j : Fin m, i ≠ j →
      RB2 < rInfVec (primVec (((u j).1.1 : ℤ) - ((u i).1.1 : ℤ), ((u j).2.1 : ℤ) - ((u i).2.1 : ℤ))))
    (rVec : Fin m × PaperBand1DirIdx R0 → ℝ)
    (hRateEq : ∀ id : Fin m × PaperBand1DirIdx R0, spec.targetRate k (band1LineOfPtDir id.2 (u id.1)) = rVec id)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k, ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (huOpen : ∀ i : Fin m, u i ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet)
    (hB23Sing : ∀ i : Fin m, ∀ d : PaperBand1DirIdx R0,
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band23KillerSet spec st (u i) ∩ spec.linePts (band1LineOfPtDir d (u i)) ⊆ {u i})
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {Q_min p_col_max M_4cyc M_cone R1_max H_sl_max P_thin_max : ℝ}
    (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max) (hM4NN : 0 ≤ M_4cyc) (hMconeNN : 0 ≤ M_cone)
    (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max)
    (hQGe : ∀ c ∈ spec.A_cur k, Q_min ≤ (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ spec.cellPts c).card : ℝ))
    (hColHit : ∀ i j : Fin m, i ≠ j →
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c')
        (st.openSet ∩ primLinePts (u i) (u j)) ≤ p_col_max)
    (hM4 : ∀ i j : Fin m, i ≠ j →
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      ((allFourCycleMidpoints R0 st.placed st.openSet (u i) (u j)).card : ℝ) ≤ M_4cyc)
    (hCone : ∀ i j : Fin m, i ≠ j → ∀ d : PaperBand1DirIdx R0,
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let l := band1LineOfPtDir d (u i)
      (((st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept) ∩
        geometricBlocked st.placed (u j)).card : ℝ) ≤ 1 + M_cone)
    (hR1Le : ∀ i : Fin m, ∀ d : PaperBand1DirIdx R0, spec.targetRate k (band1LineOfPtDir d (u i)) ≤ R1_max)
    (hSlLe : ∀ i : Fin m,
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st (u i) + band3DelProb spec k st (u i) ≤ H_sl_max ∧
      pThinOfState spec k st (u i) ≤ P_thin_max)
    (σ : Fin m × PaperBand1DirIdx R0 → Bool) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let ind : FullProcessState n (PaperBand1LineIdx n R0) → (Fin m × PaperBand1DirIdx R0 → Bool) → ℝ :=
      fun s τ => if ∀ i : Fin m, u i ∈ s.openSet ∧ ∀ d, siteStateSig s (u i) d = τ (i, d) then 1 else 0
    let Dm : ℕ := m * Fintype.card (PaperBand1DirIdx R0) + m
    let pairCap : ℝ :=
      p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
    |μ.condExp ℱ k (fun ω' => ind (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - ind st σ) ω -
      ((metzlerOp rVec (ind st) σ - ind st σ) -
       ind st σ * ∑ i : Fin m, (band2DelProb spec k st (u i) + band3DelProb spec k st (u i) + pThinOfState spec k st (u i)))| ≤
      (m : ℝ) * (H_sl_max * P_thin_max) + (2 * ((max 1 Dm : ℝ) ^ 3)) * pairCap := by
  intro μ ℱ st ind Dm pairCap
  have hB2Col : ∀ p w v, spec.isBand2Triple p w v → Collinear (toZ p) (toZ w) (toZ v) := fun p w v h => by
    rw [hB2] at h; exact h.2.2.2.1
  have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb k hk.le
  have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 k hk.le
  have hFib : μ.fiberProb ℱ k ω ≠ 0 := by
    have hPos : 0 < μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      have hSingle := Finset.single_le_sum (f := fun x => if ℱ.hist k x = ℱ.hist k ω then μ.prob x else 0)
        (fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Finset.mem_univ ω)
      simp only [↓reduceIte] at hSingle
      exact lt_of_lt_of_le hProb hSingle
    exact hPos.ne'
  let ι := (Fin m × PaperBand1DirIdx R0) ⊕ Fin m
  let E : ι → OneStepOutcome n (PaperBand1LineIdx n R0) → Prop := fun e s =>
    match e with
    | Sum.inl (i, d) => s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true
    | Sum.inr i => s.1 ∈ band23KillerSet spec st (u i) ∨ s.2.2 (u i) = true
  let τ₀ : Fin m × PaperBand1DirIdx R0 → Bool := fun ⟨i, d⟩ => siteStateSig st (u i) d
  have hIndSt : ∀ τ, ind st τ = if τ = τ₀ then 1 else 0 := fun τ => by
    dsimp only [ind, τ₀]
    by_cases h1 : ∀ i : Fin m, u i ∈ st.openSet ∧ ∀ d, siteStateSig st (u i) d = τ (i, d)
    · have hEq : τ = fun ⟨i, d⟩ => siteStateSig st (u i) d := by
        funext ⟨i, d⟩; exact ((h1 i).2 d).symm
      rw [if_pos h1, if_pos hEq]
    · by_cases hEq : τ = fun ⟨i, d⟩ => siteStateSig st (u i) d
      · exfalso; apply h1; intro i; exact ⟨huOpen i, fun d => by rw [hEq]⟩
      · rw [if_neg h1, if_neg hEq]
  let f : OneStepOutcome n (PaperBand1LineIdx n R0) → ℝ := fun s =>
    ind (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) σ - ind st σ
  let c₀ : ℝ := 0
  let c₁f : ι → ℝ := fun e =>
    match e with
    | Sum.inl id =>
        if τ₀ id = false then
          (if σ = Function.update τ₀ id true then 1 else 0) - ind st σ
        else -ind st σ
    | Sum.inr _ => -ind st σ
  let f' : OneStepOutcome n (PaperBand1LineIdx n R0) → ℝ := fun s =>
    if s.1 ∈ st.openSet then f s else
      c₀ + ∑ e : ι, if E e s then (c₁f e - c₀) else 0
  have hCondEq : μ.condExp ℱ k (fun ω' => ind (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - ind st σ) ω =
      ∑ s : OneStepOutcome n (PaperBand1LineIdx n R0), oneStepWeight spec k st s * f' s := by
    have hExp := fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hk (fun s => ind s σ - ind st σ) ω hFib hNotAb hNonempty
    rw [hExp]
    refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun s _ => ?_
    by_cases hwO : s.1 ∈ st.openSet
    · dsimp only [f', f]; rw [if_pos hwO]
    · have hW0 : oneStepWeight spec k st s = 0 := by
        unfold oneStepWeight oneStepPickProb
        have hP0 : (∑ c ∈ spec.A_cur k, if s.1 ∈ st.openSet ∩ spec.cellPts c then
            spec.pCell k c / ((st.openSet ∩ spec.cellPts c).card : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun c _ => if_neg fun h => hwO (Finset.mem_inter.mp h).1
        rw [hP0, zero_mul, zero_mul]
      rw [hW0, zero_mul, zero_mul]
  have hNone : ∀ s, (∀ e, ¬ E e s) → f' s = c₀ := by
    intro s hNo
    dsimp only [f']
    split_ifs with hwO
    · dsimp only [f, c₀]
      have hNextEq : ind (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) σ = ind st σ := by
        dsimp only [ind]
        have hOpenNext : ∀ i : Fin m, u i ∈ (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).openSet := fun i => by
          rw [stepFromCoins_site_open_iff spec hLine hB2Col st hInv1 (huOpen i) hwO]
          refine ⟨fun h => hNo (Sum.inr i) (Or.inl h), ?_, fun d _ hHit => hNo (Sum.inl (i, d)) hHit⟩
          cases ht : s.2.2 (u i)
          · rfl
          · exact absurd (Or.inr ht) (hNo (Sum.inr i))
        have hSigNext : ∀ i : Fin m, ∀ d : PaperBand1DirIdx R0,
            siteStateSig (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) (u i) d = siteStateSig st (u i) d := fun i d => by
          cases hs0 : siteStateSig st (u i) d
          · rw [stepFromCoins_site_sig_eq spec hLine st hInv1 (huOpen i) s.1 s.2.1 s.2.2 d hs0]
            exact decide_eq_false (hNo (Sum.inl (i, d)))
          · exact stepFromCoins_site_sig_stay_true spec.linePts st (u i) s.1 s.2.1 s.2.2 d hs0 (hNo (Sum.inl (i, d)))
        refine if_congr (forall_congr' fun i => ?_) rfl rfl
        simp only [hOpenNext i, true_and]
        exact ⟨fun h => ⟨huOpen i, fun d => by rw [← hSigNext i d]; exact h d⟩,
          fun h d => by rw [hSigNext i d]; exact h.2 d⟩
      rw [hNextEq, sub_self]
    · simp only [c₀, zero_add]
      exact Finset.sum_eq_zero fun e _ => if_neg (hNo e)
  have hUnique : ∀ e s, E e s → (∀ e', e' ≠ e → ¬ E e' s) → f' s = c₁f e := by
    intro e s hE hOth
    dsimp only [f']
    split_ifs with hwO
    · dsimp only [f]
      cases e with
      | inl id =>
        rcases id with ⟨i₀, d₀⟩
        dsimp only [c₁f]
        by_cases hT0 : τ₀ (i₀, d₀) = false
        · rw [if_pos hT0]
          have hOpenNext : ∀ i : Fin m, u i ∈ (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).openSet := fun i => by
            rw [stepFromCoins_site_open_iff spec hLine hB2Col st hInv1 (huOpen i) hwO]
            refine ⟨fun h => hOth (Sum.inr i) (by simp) (Or.inl h), ?_, fun d hS1 hHit => ?_⟩
            · cases ht : s.2.2 (u i)
              · rfl
              · exact absurd (Or.inr ht) (hOth (Sum.inr i) (by simp))
            · by_cases hEq : (i, d) = (i₀, d₀)
              · rw [show τ₀ (i₀, d₀) = siteStateSig st (u i₀) d₀ from rfl] at hT0
                have h1 : i = i₀ := congrArg Prod.fst hEq
                have h2 : d = d₀ := congrArg Prod.snd hEq
                subst h1; subst h2; rw [hT0] at hS1; exact Bool.false_ne_true hS1
              · exact hOth (Sum.inl (i, d)) (by intro h; exact hEq (Sum.inl.inj h)) hHit
          have hSigNext : ∀ i : Fin m, ∀ d : PaperBand1DirIdx R0,
              siteStateSig (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) (u i) d =
                Function.update τ₀ (i₀, d₀) true (i, d) := fun i d => by
            by_cases hEq : (i, d) = (i₀, d₀)
            · have h1 : i = i₀ := congrArg Prod.fst hEq
              have h2 : d = d₀ := congrArg Prod.snd hEq
              subst h1; subst h2
              rw [Function.update_self]
              rw [stepFromCoins_site_sig_eq spec hLine st hInv1 (huOpen i) s.1 s.2.1 s.2.2 d hT0]
              exact decide_eq_true hE
            · rw [Function.update_of_ne hEq]
              have hNoHit : ¬ E (Sum.inl (i, d)) s := hOth (Sum.inl (i, d)) (by intro h; exact hEq (Sum.inl.inj h))
              dsimp only [τ₀]
              cases hs0 : siteStateSig st (u i) d
              · rw [stepFromCoins_site_sig_eq spec hLine st hInv1 (huOpen i) s.1 s.2.1 s.2.2 d hs0]
                exact decide_eq_false hNoHit
              · exact stepFromCoins_site_sig_stay_true spec.linePts st (u i) s.1 s.2.1 s.2.2 d hs0 hNoHit
          have hIndNext : ind (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) σ =
              if σ = Function.update τ₀ (i₀, d₀) true then 1 else 0 := by
            dsimp only [ind]
            by_cases h1 : ∀ i : Fin m, u i ∈ (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).openSet ∧
                ∀ d, siteStateSig (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) (u i) d = σ (i, d)
            · have hEq : σ = Function.update τ₀ (i₀, d₀) true := by
                funext ⟨i, d⟩; rw [← (h1 i).2 d, hSigNext i d]
              rw [if_pos h1, if_pos hEq]
            · by_cases hEq : σ = Function.update τ₀ (i₀, d₀) true
              · exfalso; apply h1; intro i; exact ⟨hOpenNext i, fun d => by rw [hEq, hSigNext i d]⟩
              · rw [if_neg h1, if_neg hEq]
          rw [hIndNext]
        · rw [if_neg hT0]
          have hSig1 : siteStateSig st (u i₀) d₀ = true := by
            cases h : siteStateSig st (u i₀) d₀
            · exact absurd h hT0
            · rfl
          have hDead : u i₀ ∉ (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).openSet := fun hO =>
            ((stepFromCoins_site_open_iff spec hLine hB2Col st hInv1 (huOpen i₀) hwO s.2.1 s.2.2).mp hO).2.2 d₀ hSig1 hE
          have hInd0 : ind (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) σ = 0 := by
            dsimp only [ind]; exact if_neg fun h => hDead (h i₀).1
          rw [hInd0, zero_sub]
      | inr i₀ =>
        dsimp only [c₁f]
        have hDead : u i₀ ∉ (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).openSet := fun hO => by
          have hP := (stepFromCoins_site_open_iff spec hLine hB2Col st hInv1 (huOpen i₀) hwO s.2.1 s.2.2).mp hO
          rcases hE with hw23 | hTh
          · exact hP.1 hw23
          · rw [hP.2.1] at hTh; exact Bool.false_ne_true hTh
        have hInd0 : ind (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) σ = 0 := by
          dsimp only [ind]; exact if_neg fun h => hDead (h i₀).1
        rw [hInd0, zero_sub]
    · have hSum : (∑ e' : ι, if E e' s then (c₁f e' - c₀) else 0) = c₁f e - c₀ := by
        rw [Finset.sum_eq_single e]
        · rw [if_pos hE]
        · intro e' _ hne; rw [if_neg (hOth e' hne)]
        · intro h; exact absurd (Finset.mem_univ e) h
      rw [hSum]; ring
  have hc1Le : ∀ e : ι, |c₁f e| ≤ 1 := fun e => by
    cases e with
    | inl id => dsimp only [c₁f, ind]; split_ifs <;> norm_num
    | inr i => dsimp only [c₁f, ind]; split_ifs <;> norm_num
  have hCardIota : Fintype.card ι = Dm := by
    dsimp only [ι, Dm]; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hfBound : ∀ s, |f' s| ≤ (max 1 Dm : ℝ) := fun s => by
    dsimp only [f']
    split_ifs
    · dsimp only [f, ind]
      have h1 : (1 : ℝ) ≤ (max 1 Dm : ℝ) := by exact_mod_cast le_max_left 1 Dm
      split_ifs <;> simp only [sub_self, zero_sub, sub_zero, abs_zero, abs_neg, abs_one] <;> linarith
    · dsimp only [c₀]; rw [zero_add]
      calc |∑ e : ι, if E e s then c₁f e - 0 else 0|
          ≤ ∑ e : ι, |if E e s then c₁f e - 0 else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e : ι, (1 : ℝ) := Finset.sum_le_sum fun e _ => by
            split_ifs
            · simpa only [sub_zero] using hc1Le e
            · rw [abs_zero]; exact zero_le_one
        _ = (Dm : ℝ) := by rw [Finset.sum_const, Finset.card_univ, hCardIota, nsmul_eq_mul, mul_one]
        _ ≤ (max 1 Dm : ℝ) := by exact_mod_cast le_max_right 1 Dm
  have hMain := oneStep_atMostOne_events_err_le
    (oneStepWeight spec k st) (oneStepWeight_nonneg spec k st) (oneStepWeight_sum_one spec k st hNonempty)
    E f' c₀ c₁f (M_f := (max 1 Dm : ℝ)) (le_trans zero_le_one (le_max_left 1 (Dm : ℝ))) hfBound hNone hUnique
  have hSumLinear :
      (c₀ + ∑ e : ι, (c₁f e - c₀) * (∑ s : OneStepOutcome n (PaperBand1LineIdx n R0), if E e s then oneStepWeight spec k st s else 0)) =
      (metzlerOp rVec (ind st) σ - ind st σ) -
      ind st σ * ∑ i : Fin m,
        (band2DelProb spec k st (u i) + band3DelProb spec k st (u i) + pThinOfState spec k st (u i) -
         (band2DelProb spec k st (u i) + band3DelProb spec k st (u i)) * pThinOfState spec k st (u i)) := by
    dsimp only [c₀]
    simp only [zero_add, sub_zero]
    rw [Fintype.sum_sum_type]
    have hInl : (∑ id : Fin m × PaperBand1DirIdx R0,
          c₁f (Sum.inl id) * (∑ s : OneStepOutcome n (PaperBand1LineIdx n R0),
            if E (Sum.inl id) s then oneStepWeight spec k st s else 0)) =
        metzlerOp rVec (ind st) σ - ind st σ := by
      have hP : ∀ id : Fin m × PaperBand1DirIdx R0,
          (∑ s : OneStepOutcome n (PaperBand1LineIdx n R0),
            if E (Sum.inl id) s then oneStepWeight spec k st s else 0) = rVec id := fun ⟨i, d⟩ => by
        have hLt2 := open_site_band1Line_lt_two spec hLine st hInv1 (huOpen i) d
        exact (Finset.sum_congr rfl fun s _ => if_congr Iff.rfl rfl rfl).trans
          ((oneStepWeight_lineHit_eq_targetRate spec k st hNonempty _ hLt2 (hSlackAll _ hLt2)).trans (hRateEq (i, d)))
      simp_rw [hP]
      unfold metzlerOp
      have hSub : (1 - ∑ id : Fin m × PaperBand1DirIdx R0, rVec id) * ind st σ +
          (∑ id : Fin m × PaperBand1DirIdx R0,
            if σ id = true then rVec id * ind st (Function.update σ id false) else 0) - ind st σ =
          ∑ id : Fin m × PaperBand1DirIdx R0,
            ((if σ id = true then ind st (Function.update σ id false) else 0) - ind st σ) * rVec id := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        have h1 : (∑ id : Fin m × PaperBand1DirIdx R0,
              (if σ id = true then ind st (Function.update σ id false) else 0) * rVec id) =
            ∑ id : Fin m × PaperBand1DirIdx R0,
              if σ id = true then rVec id * ind st (Function.update σ id false) else 0 :=
          Finset.sum_congr rfl fun id _ => by split_ifs <;> ring
        have h2 : (∑ id : Fin m × PaperBand1DirIdx R0, ind st σ * rVec id) =
            (∑ id : Fin m × PaperBand1DirIdx R0, rVec id) * ind st σ := by
          rw [← Finset.mul_sum, mul_comm]
        rw [h1, h2]; ring
      rw [hSub]
      refine Finset.sum_congr rfl fun id _ => ?_
      congr 1
      dsimp only [c₁f]
      rw [hIndSt (Function.update σ id false)]
      by_cases hT : τ₀ id = false
      · rw [if_pos hT]
        have hIff : σ = Function.update τ₀ id true ↔ σ id = true ∧ Function.update σ id false = τ₀ := by
          constructor
          · intro hEq; subst hEq
            refine ⟨by simp, funext fun x => ?_⟩
            by_cases hx : x = id
            · subst hx; simp [hT]
            · simp [hx]
          · rintro ⟨hS, hUp⟩; funext x
            by_cases hx : x = id
            · subst hx; simp [hS]
            · have := congrFun hUp x; simp [hx] at this ⊢; exact this
        by_cases hS : σ id = true
        · rw [if_pos hS]
          by_cases hU : Function.update σ id false = τ₀
          · rw [if_pos hU, if_pos (hIff.mpr ⟨hS, hU⟩)]
          · rw [if_neg hU, if_neg (fun h => hU (hIff.mp h).2)]
        · rw [if_neg hS, if_neg (fun h => hS (hIff.mp h).1)]
      · rw [if_neg hT]
        have hT1 : τ₀ id = true := by cases h : τ₀ id <;> [exact absurd h hT; rfl]
        have hNe : Function.update σ id false ≠ τ₀ := fun hEq => by
          have := congrFun hEq id; simp [hT1] at this
        by_cases hS : σ id = true <;> simp [hS, hNe]
    have hInr : (∑ i : Fin m,
          c₁f (Sum.inr i) * (∑ s : OneStepOutcome n (PaperBand1LineIdx n R0),
            if E (Sum.inr i) s then oneStepWeight spec k st s else 0)) =
        -(ind st σ * ∑ i : Fin m,
          (band2DelProb spec k st (u i) + band3DelProb spec k st (u i) + pThinOfState spec k st (u i) -
           (band2DelProb spec k st (u i) + band3DelProb spec k st (u i)) * pThinOfState spec k st (u i))) := by
      dsimp only [c₁f]
      have hEach : ∀ i : Fin m, (∑ s : OneStepOutcome n (PaperBand1LineIdx n R0),
            if E (Sum.inr i) s then oneStepWeight spec k st s else 0) =
          band2DelProb spec k st (u i) + band3DelProb spec k st (u i) + pThinOfState spec k st (u i) -
          (band2DelProb spec k st (u i) + band3DelProb spec k st (u i)) * pThinOfState spec k st (u i) := fun i =>
        (Finset.sum_congr rfl fun s _ => ite_eq_ite_of_iff Iff.rfl _ _).trans
          (oneStepWeight_band23OrThin spec k st hNonempty (u i))
      simp_rw [hEach, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (sub_eq_add_neg _ _).symm
    · exact (Finset.sum_congr rfl fun id _ => congrArg (c₁f (Sum.inl id) * ·)
        (Finset.sum_congr rfl fun s _ => ite_eq_ite_of_iff Iff.rfl _ _)).trans hInl
    · exact (Finset.sum_congr rfl fun i _ => congrArg (c₁f (Sum.inr i) * ·)
        (Finset.sum_congr rfl fun s _ => ite_eq_ite_of_iff Iff.rfl _ _)).trans hInr
  have hPairLe : ∀ e₁ : ι, ∀ e₂ ∈ (Finset.univ : Finset ι).erase e₁,
      (∑ s : OneStepOutcome n (PaperBand1LineIdx n R0),
        if E e₁ s ∧ E e₂ s then oneStepWeight spec k st s else 0) ≤ pairCap := fun e₁ e₂ he₂ =>
    openTuple_pair_overlap_le hR0RB2 spec hLine hB2 st hInv1 hInvSt hNonempty u huNe huOpen huB3
      hB23Sing hSlackAll hQPos hColNN hM4NN hMconeNN hR1NN hHslNN hPthinNN hQGe hColHit hM4 hCone
      hR1Le hSlLe e₁ e₂ (Finset.mem_erase.mp he₂).1.symm
  have hPairCapNN : 0 ≤ pairCap := by
    dsimp only [pairCap]
    have hD : 0 ≤ (2 + M_4cyc + M_cone) / Q_min := div_nonneg (by linarith only [hM4NN, hMconeNN]) hQPos.le
    have hS : 0 ≤ 4 * (R1_max + H_sl_max + P_thin_max) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    linarith only [hColNN, hD, hS]
  have hPairSumLe :
      (∑ e₁ : ι, ∑ e₂ ∈ (Finset.univ : Finset ι).erase e₁,
        ∑ s : OneStepOutcome n (PaperBand1LineIdx n R0),
          if E e₁ s ∧ E e₂ s then oneStepWeight spec k st s else 0) ≤ ((max 1 Dm : ℝ) ^ 2) * pairCap := by
    calc (∑ e₁ : ι, ∑ e₂ ∈ (Finset.univ : Finset ι).erase e₁,
            ∑ s : OneStepOutcome n (PaperBand1LineIdx n R0),
              if E e₁ s ∧ E e₂ s then oneStepWeight spec k st s else 0)
        ≤ ∑ e₁ : ι, ∑ _e₂ ∈ (Finset.univ : Finset ι).erase e₁, pairCap :=
          Finset.sum_le_sum fun e₁ _ => Finset.sum_le_sum fun e₂ he₂ => hPairLe e₁ e₂ he₂
      _ ≤ ∑ _e₁ : ι, ∑ _e₂ : ι, pairCap := by
          refine Finset.sum_le_sum fun e₁ _ => ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset e₁ _) (fun _ _ _ => hPairCapNN)
      _ = ((Dm : ℝ) ^ 2) * pairCap := by
          simp only [Finset.sum_const, Finset.card_univ, hCardIota, nsmul_eq_mul]; ring
      _ ≤ ((max 1 Dm : ℝ) ^ 2) * pairCap := by
          refine mul_le_mul_of_nonneg_right ?_ hPairCapNN
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_max_right 1 Dm) 2
  have hMainBound :
      |∑ s : OneStepOutcome n (PaperBand1LineIdx n R0), oneStepWeight spec k st s * f' s -
        ((metzlerOp rVec (ind st) σ - ind st σ) -
         ind st σ * ∑ i : Fin m,
           (band2DelProb spec k st (u i) + band3DelProb spec k st (u i) + pThinOfState spec k st (u i) -
            (band2DelProb spec k st (u i) + band3DelProb spec k st (u i)) * pThinOfState spec k st (u i)))| ≤
      (2 * ((max 1 Dm : ℝ) ^ 3)) * pairCap := by
    rw [← hSumLinear]
    have hCoeffNN : 0 ≤ (max 1 Dm : ℝ) + |c₀| + ∑ e : ι, |c₁f e - c₀| :=
      add_nonneg (add_nonneg (le_trans zero_le_one (le_max_left 1 (Dm : ℝ))) (abs_nonneg _))
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have h1 := le_trans hMain (mul_le_mul_of_nonneg_left hPairSumLe hCoeffNN)
    have hSumC : ∑ e : ι, |c₁f e - c₀| ≤ (max 1 Dm : ℝ) := by
      calc ∑ e : ι, |c₁f e - c₀|
          ≤ ∑ _e : ι, (1 : ℝ) := Finset.sum_le_sum fun e _ => by
              dsimp only [c₀]; simpa only [sub_zero] using hc1Le e
        _ = (Dm : ℝ) := by rw [Finset.sum_const, Finset.card_univ, hCardIota, nsmul_eq_mul, mul_one]
        _ ≤ (max 1 Dm : ℝ) := le_max_right 1 (Dm : ℝ)
    have hA : (max 1 Dm : ℝ) + |c₀| + ∑ e : ι, |c₁f e - c₀| ≤ 2 * (max 1 Dm : ℝ) := by
      dsimp only [c₀]; rw [abs_zero, add_zero]; linarith only [hSumC]
    have h2 : ((max 1 Dm : ℝ) + |c₀| + ∑ e : ι, |c₁f e - c₀|) * (((max 1 Dm : ℝ) ^ 2) * pairCap) ≤
        (2 * (max 1 Dm : ℝ)) * (((max 1 Dm : ℝ) ^ 2) * pairCap) :=
      mul_le_mul_of_nonneg_right hA (mul_nonneg (sq_nonneg _) hPairCapNN)
    calc _ ≤ _ := le_trans h1 h2
      _ = (2 * ((max 1 Dm : ℝ) ^ 3)) * pairCap := by ring
  have hThinCross :
      |ind st σ * ∑ i : Fin m, (band2DelProb spec k st (u i) + band3DelProb spec k st (u i)) * pThinOfState spec k st (u i)| ≤
        (m : ℝ) * (H_sl_max * P_thin_max) := by
    have hIndLe1 : |ind st σ| ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
    rw [abs_mul]
    calc |ind st σ| * |∑ i : Fin m, (band2DelProb spec k st (u i) + band3DelProb spec k st (u i)) * pThinOfState spec k st (u i)|
        ≤ 1 * ∑ i : Fin m, |(band2DelProb spec k st (u i) + band3DelProb spec k st (u i)) * pThinOfState spec k st (u i)| :=
          mul_le_mul hIndLe1 (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
      _ ≤ ∑ _i : Fin m, (H_sl_max * P_thin_max) := by
          rw [one_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          have hB23NN : 0 ≤ band2DelProb spec k st (u i) + band3DelProb spec k st (u i) := by
            have h1 := (realHitProb_bounds (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
              (st.openSet.filter fun w => ∃ p ∈ st.placed, spec.isBand2Triple p w (u i)) (spec.hp0 k) (spec.hpSum k).le).1
            have h2 := (realHitProb_bounds (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
              (band3KillerSet spec st (u i)) (spec.hp0 k) (spec.hpSum k).le).1
            exact add_nonneg h1 h2
          have hThNN := (pThinOfState_bounds spec k st (u i)).1
          rw [abs_of_nonneg (mul_nonneg hB23NN hThNN)]
          exact mul_le_mul (hSlLe i).1 (hSlLe i).2 hThNN hHslNN
      _ = (m : ℝ) * (H_sl_max * P_thin_max) := by simp
  rw [hCondEq]
  have hDiffEq :
      (∑ s : OneStepOutcome n (PaperBand1LineIdx n R0), oneStepWeight spec k st s * f' s) -
        ((metzlerOp rVec (ind st) σ - ind st σ) -
         ind st σ * ∑ i : Fin m, (band2DelProb spec k st (u i) + band3DelProb spec k st (u i) + pThinOfState spec k st (u i))) =
      ((∑ s : OneStepOutcome n (PaperBand1LineIdx n R0), oneStepWeight spec k st s * f' s) -
        ((metzlerOp rVec (ind st) σ - ind st σ) -
         ind st σ * ∑ i : Fin m,
           (band2DelProb spec k st (u i) + band3DelProb spec k st (u i) + pThinOfState spec k st (u i) -
            (band2DelProb spec k st (u i) + band3DelProb spec k st (u i)) * pThinOfState spec k st (u i)))) +
      ind st σ * ∑ i : Fin m, (band2DelProb spec k st (u i) + band3DelProb spec k st (u i)) * pThinOfState spec k st (u i) := by
    simp only [Finset.sum_sub_distrib]; ring
  rw [hDiffEq]
  calc _ ≤ _ + _ := abs_add_le _ _
    _ ≤ (2 * ((max 1 Dm : ℝ) ^ 3)) * pairCap + (m : ℝ) * (H_sl_max * P_thin_max) := add_le_add hMainBound hThinCross
    _ = (m : ℝ) * (H_sl_max * P_thin_max) + (2 * ((max 1 Dm : ℝ) ^ 3)) * pairCap := add_comm _ _

/-- **EXACT SINGLE-TRIPLE ONE-STEP DRIFT (`fullThreeBandKernel_oneStep_openTriple_drift`)** on `concretePaperSpecFull` (`m = 3`)! -/
theorem fullThreeBandKernel_oneStep_openTriple_drift
    {n N k R0 M_dir RB2 : ℕ} (hR0RB2 : R0 ≤ RB2) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hn : 0 < n)
    (c₁ c₂ c₃ : PaperRefinedCell R0)
    (u : Fin 3 → Fin n × Fin n)
    (huCell : u 0 ∈ paperRefinedCellPts hn R0 M_dir c₁ ∧
              u 1 ∈ paperRefinedCellPts hn R0 M_dir c₂ ∧
              u 2 ∈ paperRefinedCellPts hn R0 M_dir c₃)
    (huNe : Function.Injective u)
    (huB3 : ∀ i j : Fin 3, i ≠ j →
      RB2 < rInfVec (primVec (((u j).1.1 : ℤ) - ((u i).1.1 : ℤ), ((u j).2.1 : ℤ) - ((u i).2.1 : ℤ))))
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c).card ≠ 0)
    (huOpen : ∀ i : Fin 3, u i ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {Q_min p_col_max M_4cyc M_cone R1_max H_sl_max P_thin_max : ℝ}
    (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max) (hM4NN : 0 ≤ M_4cyc) (hMconeNN : 0 ≤ M_cone)
    (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max)
    (hQGe : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      Q_min ≤ (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c).card : ℝ))
    (hColHit : ∀ i j : Fin 3, i ≠ j →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c')
        (st.openSet ∩ primLinePts (u i) (u j)) ≤ p_col_max)
    (hM4 : ∀ i j : Fin 3, i ≠ j →
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      ((allFourCycleMidpoints R0 st.placed st.openSet (u i) (u j)).card : ℝ) ≤ M_4cyc)
    (hCone : ∀ i j : Fin 3, i ≠ j → ∀ d : PaperBand1DirIdx R0,
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let l := band1LineOfPtDir d (u i)
      (((st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept) ∩
        geometricBlocked st.placed (u j)).card : ℝ) ≤ 1 + M_cone)
    (hR1Le : ∀ i : Fin 3, ∀ d : PaperBand1DirIdx R0,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate k (band1LineOfPtDir d (u i)) ≤ R1_max)
    (hSlLe : ∀ i : Fin 3,
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st (u i) + band3DelProb spec k st (u i) ≤ H_sl_max ∧
      pThinOfState spec k st (u i) ≤ P_thin_max)
    (σ : Fin 3 × PaperBand1DirIdx R0 → Bool) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let ind : FullProcessState n (PaperBand1LineIdx n R0) → (Fin 3 × PaperBand1DirIdx R0 → Bool) → ℝ :=
      fun s τ => if ∀ i : Fin 3, u i ∈ s.openSet ∧ ∀ d, siteStateSig s (u i) d = τ (i, d) then 1 else 0
    let rVec := prod3Rates M_dir n k c₁ c₂ c₃
    let D3 : ℕ := 3 * Fintype.card (PaperBand1DirIdx R0) + 3
    let pairCap : ℝ :=
      p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
    |μ.condExp ℱ k (fun ω' => ind (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - ind st σ) ω -
      ((metzlerOp rVec (ind st) σ - ind st σ) -
       ind st σ * ∑ i : Fin 3, (band2DelProb spec k st (u i) + band3DelProb spec k st (u i) + pThinOfState spec k st (u i)))| ≤
      3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap := by
  intro spec μ ℱ st ind rVec D3 pairCap
  have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb k hk.le
  have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 k hk.le
  have hRateEq : ∀ id : Fin 3 × PaperBand1DirIdx R0, spec.targetRate k (band1LineOfPtDir id.2 (u id.1)) = rVec id := fun ⟨i, d⟩ => by
    match i with
    | ⟨0, _⟩ => exact concretePaperSpecFull_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 k c₁ huCell.1 d
    | ⟨1, _⟩ => exact concretePaperSpecFull_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 k c₂ huCell.2.1 d
    | ⟨2, _⟩ => exact concretePaperSpecFull_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 k c₃ huCell.2.2 d
  have hB23Sing : ∀ i : Fin 3, ∀ d : PaperBand1DirIdx R0,
      band23KillerSet spec st (u i) ∩ spec.linePts (band1LineOfPtDir d (u i)) ⊆ {u i} := fun i d =>
    band23KillerSet_inter_band1Line_subset_singleton hn R0 M_dir RB2 hR0RB2 C0 uMax eta1 st
      hInv1 hInvSt (band1LineOfPtDir d (u i)) (huOpen i) (mem_latticeLinePts_band1LineOfPtDir d (u i))
  have hMain := fullThreeBandKernel_oneStep_openTuple_drift_gen hR0RB2 hk spec (fun _ => rfl) rfl
    u huNe huB3 rVec hRateEq ω hProb hNotAb hNonempty huOpen hB23Sing hSlackAll
    hQPos hColNN hM4NN hMconeNN hR1NN hHslNN hPthinNN hQGe hColHit hM4 hCone hR1Le hSlLe σ
  refine le_trans hMain (le_of_eq ?_)
  have hMaxEq2 : max (1 : ℝ) (D3 : ℝ) = (D3 : ℝ) :=
    max_eq_right (by exact_mod_cast (by dsimp only [D3]; omega : 1 ≤ D3))
  dsimp only [D3, pairCap] at hMaxEq2 ⊢
  simp only [Nat.cast_ofNat, hMaxEq2]

/-! ### 3. Placed-Open-Open Triple Survival/Creation Drift & Weighted `R_k, S_k, R̂_k, Ŝ_k` Drifts -/

/-- For any three pairwise distinct collinear points `a, b, c`, `rInfVec (primVec (b - a)) = rInfVec (primVec (c - a))`
    and `rInfVec (primVec (a - b)) = rInfVec (primVec (b - a))`. -/
lemma rInfVec_primVec_eq_of_collinear {n : ℕ} {a b c : Fin n × Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hCol : Collinear (Process.toZ a) (Process.toZ b) (Process.toZ c)) :
    rInfVec (primVec (((b.1.1 : ℤ) - (a.1.1 : ℤ)), ((b.2.1 : ℤ) - (a.2.1 : ℤ)))) =
    rInfVec (primVec (((c.1.1 : ℤ) - (a.1.1 : ℤ)), ((c.2.1 : ℤ) - (a.2.1 : ℤ)))) := by
  set v1 : ℤ × ℤ := ((b.1.1 : ℤ) - (a.1.1 : ℤ), (b.2.1 : ℤ) - (a.2.1 : ℤ))
  set v2 : ℤ × ℤ := ((c.1.1 : ℤ) - (a.1.1 : ℤ), (c.2.1 : ℤ) - (a.2.1 : ℤ))
  have hv1 : v1 ≠ (0, 0) := fun h0 => hab (by
    have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0; dsimp only [v1] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hv2 : v2 ≠ (0, 0) := fun h0 => hac (by
    have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0; dsimp only [v2] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hDet : det2 v1 v2 = 0 := by
    have hEq : v1.1 * v2.2 = v1.2 * v2.1 := hCol
    unfold det2; linarith only [hEq]
  exact primVec_rInf_eq_of_det2_zero hv1 hv2 hDet

lemma rInfVec_primVec_symm {n : ℕ} {a b : Fin n × Fin n} (hab : a ≠ b) :
    rInfVec (primVec (((a.1.1 : ℤ) - (b.1.1 : ℤ)), ((a.2.1 : ℤ) - (b.2.1 : ℤ)))) =
    rInfVec (primVec (((b.1.1 : ℤ) - (a.1.1 : ℤ)), ((b.2.1 : ℤ) - (a.2.1 : ℤ)))) := by
  set v1 : ℤ × ℤ := ((a.1.1 : ℤ) - (b.1.1 : ℤ), (a.2.1 : ℤ) - (b.2.1 : ℤ))
  set v2 : ℤ × ℤ := ((b.1.1 : ℤ) - (a.1.1 : ℤ), (b.2.1 : ℤ) - (a.2.1 : ℤ))
  have hv1 : v1 ≠ (0, 0) := fun h0 => hab (by
    have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0; dsimp only [v1] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hv2 : v2 ≠ (0, 0) := fun h0 => hab (by
    have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0; dsimp only [v2] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hDet : det2 v1 v2 = 0 := by unfold det2; dsimp only [v1, v2]; ring
  exact primVec_rInf_eq_of_det2_zero hv1 hv2 hDet

lemma rInfVec_primVec_triple_all {n RB2 : ℕ} {p w v : Fin n × Fin n}
    (hvp : v ≠ p) (hvw : v ≠ w) (hpw : p ≠ w)
    (hCol : Collinear (Process.toZ v) (Process.toZ p) (Process.toZ w))
    (hB3 : RB2 < rInfVec (primVec (((p.1.1 : ℤ) - (v.1.1 : ℤ)), ((p.2.1 : ℤ) - (v.2.1 : ℤ))))) :
    ∀ i j : Fin 3, i ≠ j →
      let u : Fin 3 → Fin n × Fin n := ![p, w, v]
      RB2 < rInfVec (primVec (((u j).1.1 : ℤ) - ((u i).1.1 : ℤ), ((u j).2.1 : ℤ) - ((u i).2.1 : ℤ))) := by
  have hCol1 : Collinear (Process.toZ p) (Process.toZ v) (Process.toZ w) := by
    unfold Collinear Process.toZ at hCol ⊢; dsimp only at hCol ⊢; linarith only [hCol]
  have hVP := rInfVec_primVec_symm hvp
  have hVW := rInfVec_primVec_eq_of_collinear hvp hvw hCol
  have hWV := rInfVec_primVec_symm hvw
  have hPW := rInfVec_primVec_eq_of_collinear hvp.symm hpw hCol1
  have hWP := rInfVec_primVec_symm hpw
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Exact creation expectation for a single Band-3 triple `(p, u 0, u 1)` when `p, u 0, u 1 ∈ st.openSet`:
    - If `p ∉ band23KillerSet (u 0) ∪ band23KillerSet (u 1)`, creation equals `oneStepPickProb p * ind2 st σ`
      up to `oneStepPickProb p * (2 * D * R1_max + 2 * P_thin_max)`;
    - Otherwise, creation differs from `oneStepPickProb p * ind2 st σ` by at most `oneStepPickProb p`! -/
theorem fullThreeBandKernel_oneStep_placedTriple_create_drift_gen
    {n N k R0 RB2 : ℕ} {C : Type*} (hR0RB2 : R0 ≤ RB2) (hk : k < N)
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLine : ∀ l : PaperBand1LineIdx n R0, spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept)
    (hB2 : spec.isBand2Triple = isLatticeBand2Triple R0 RB2)
    (p : Fin n × Fin n) (u : Fin 2 → Fin n × Fin n)
    (hp0 : p ≠ u 0) (hp1 : p ≠ u 1)
    (hB3p0 : RB2 < rInfVec (primVec (((u 0).1.1 : ℤ) - (p.1.1 : ℤ), ((u 0).2.1 : ℤ) - (p.2.1 : ℤ))))
    (hB3p1 : RB2 < rInfVec (primVec (((u 1).1.1 : ℤ) - (p.1.1 : ℤ), ((u 1).2.1 : ℤ) - (p.2.1 : ℤ))))
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k, ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (hpOpen : p ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet)
    (huOpen : ∀ i : Fin 2, u i ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {R1_max P_thin_max : ℝ} (hR1NN : 0 ≤ R1_max) (hPthinNN : 0 ≤ P_thin_max)
    (hR1Le : ∀ i : Fin 2, ∀ d : PaperBand1DirIdx R0, spec.targetRate k (band1LineOfPtDir d (u i)) ≤ R1_max)
    (hThinLe : ∀ i : Fin 2, pThinOfState spec k (ω ⟨k, Nat.lt_succ_of_le hk.le⟩) (u i) ≤ P_thin_max)
    (σ : Fin 2 × PaperBand1DirIdx R0 → Bool) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let indS : FullProcessState n (PaperBand1LineIdx n R0) → (Fin 2 × PaperBand1DirIdx R0 → Bool) → ℝ :=
      fun s τ => if p ∈ s.placed ∧ ∀ i : Fin 2, u i ∈ s.openSet ∧ ∀ d, siteStateSig s (u i) d = τ (i, d) then 1 else 0
    let ind2 : FullProcessState n (PaperBand1LineIdx n R0) → (Fin 2 × PaperBand1DirIdx R0 → Bool) → ℝ :=
      fun s τ => if ∀ i : Fin 2, u i ∈ s.openSet ∧ ∀ d, siteStateSig s (u i) d = τ (i, d) then 1 else 0
    |μ.condExp ℱ k (fun ω' => indS (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - indS st σ) ω -
      oneStepPickProb spec k st p * ind2 st σ| ≤
      if p ∉ band23KillerSet spec st (u 0) ∧ p ∉ band23KillerSet spec st (u 1) then
        oneStepPickProb spec k st p *
          (2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + 2 * P_thin_max)
      else oneStepPickProb spec k st p := by
  intro μ ℱ st indS ind2
  have hB2Col : ∀ p' w v, spec.isBand2Triple p' w v → Collinear (toZ p') (toZ w) (toZ v) := fun p' w v h => by
    rw [hB2] at h; exact h.2.2.2.1
  have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb k hk.le
  have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 k hk.le
  have hpNotPl : p ∉ st.placed := fun hPl => Finset.disjoint_left.mp hInvSt.2.1 hpOpen hPl
  have hIndS0 : indS st σ = 0 := by dsimp only [indS]; exact if_neg fun h => hpNotPl h.1
  have hFib : μ.fiberProb ℱ k ω ≠ 0 := by
    have hPos : 0 < μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      have hSingle := Finset.single_le_sum (f := fun x => if ℱ.hist k x = ℱ.hist k ω then μ.prob x else 0)
        (fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Finset.mem_univ ω)
      simp only [↓reduceIte] at hSingle; exact lt_of_lt_of_le hProb hSingle
    exact hPos.ne'
  have hExp := fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hk (fun s => indS s σ - indS st σ) ω hFib hNotAb hNonempty
  dsimp only at hExp
  rw [hExp]
  have hPickNN := oneStepPickProb_nonneg spec k st p
  have hSumOnlyP :
      (∑ s : OneStepOutcome n (PaperBand1LineIdx n R0),
        oneStepWeight spec k st s * (indS (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) σ - indS st σ)) =
      ∑ vt : (PaperBand1LineIdx n R0 → Bool) × ((Fin n × Fin n) → Bool),
        oneStepPickProb spec k st p * bernWeight (pVirtOfState spec k st) vt.1 * bernWeight (pThinOfState spec k st) vt.2 *
          indS (stepFromCoins spec.linePts st p vt.1 vt.2) σ := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p]
    · refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun vt _ => ?_
      rw [hIndS0, sub_zero]; rfl
    · intro w _ hwp
      refine Finset.sum_eq_zero fun vt _ => ?_
      have hNotIn : p ∉ (stepFromCoins spec.linePts st w vt.1 vt.2).placed := by
        unfold stepFromCoins; dsimp only; simp [Finset.mem_insert, hwp.symm, hpNotPl]
      have hZ : indS (stepFromCoins spec.linePts st w vt.1 vt.2) σ = 0 := by
        dsimp only [indS]; exact if_neg fun h => hNotIn h.1
      rw [hZ, hIndS0, sub_self, mul_zero]
    · intro h; exact absurd (Finset.mem_univ p) h
  rw [hSumOnlyP]
  have hVtSumOne :
      (∑ vt : (PaperBand1LineIdx n R0 → Bool) × ((Fin n × Fin n) → Bool),
        bernWeight (pVirtOfState spec k st) vt.1 * bernWeight (pThinOfState spec k st) vt.2) = 1 := by
    rw [Fintype.sum_prod_type]
    have hT : ∀ v : PaperBand1LineIdx n R0 → Bool,
        (∑ t : (Fin n × Fin n) → Bool, bernWeight (pVirtOfState spec k st) v * bernWeight (pThinOfState spec k st) t) =
        bernWeight (pVirtOfState spec k st) v := fun v => by
      rw [← Finset.mul_sum, bernWeight_sum_one, mul_one]
    simp_rw [hT]; exact bernWeight_sum_one _
  have hVtNN : ∀ vt : (PaperBand1LineIdx n R0 → Bool) × ((Fin n × Fin n) → Bool),
      0 ≤ bernWeight (pVirtOfState spec k st) vt.1 * bernWeight (pThinOfState spec k st) vt.2 := fun vt =>
    mul_nonneg
      (bernWeight_nonneg (fun l => (pVirtOfState_bounds spec k st l).1) (fun l => (pVirtOfState_bounds spec k st l).2) vt.1)
      (bernWeight_nonneg (fun z => (pThinOfState_bounds spec k st z).1) (fun z => (pThinOfState_bounds spec k st z).2) vt.2)
  have hDiffFactor :
      (∑ vt : (PaperBand1LineIdx n R0 → Bool) × ((Fin n × Fin n) → Bool),
        oneStepPickProb spec k st p * bernWeight (pVirtOfState spec k st) vt.1 * bernWeight (pThinOfState spec k st) vt.2 *
          indS (stepFromCoins spec.linePts st p vt.1 vt.2) σ) -
        oneStepPickProb spec k st p * ind2 st σ =
      oneStepPickProb spec k st p *
        ∑ vt : (PaperBand1LineIdx n R0 → Bool) × ((Fin n × Fin n) → Bool),
          bernWeight (pVirtOfState spec k st) vt.1 * bernWeight (pThinOfState spec k st) vt.2 *
            (indS (stepFromCoins spec.linePts st p vt.1 vt.2) σ - ind2 st σ) := by
    have hL : (∑ vt : (PaperBand1LineIdx n R0 → Bool) × ((Fin n × Fin n) → Bool),
          oneStepPickProb spec k st p * bernWeight (pVirtOfState spec k st) vt.1 * bernWeight (pThinOfState spec k st) vt.2 *
            indS (stepFromCoins spec.linePts st p vt.1 vt.2) σ) =
        oneStepPickProb spec k st p *
          ∑ vt : (PaperBand1LineIdx n R0 → Bool) × ((Fin n × Fin n) → Bool),
            bernWeight (pVirtOfState spec k st) vt.1 * bernWeight (pThinOfState spec k st) vt.2 *
              indS (stepFromCoins spec.linePts st p vt.1 vt.2) σ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun vt _ => by ring
    have hR : oneStepPickProb spec k st p * ind2 st σ =
        oneStepPickProb spec k st p *
          ∑ vt : (PaperBand1LineIdx n R0 → Bool) × ((Fin n × Fin n) → Bool),
            bernWeight (pVirtOfState spec k st) vt.1 * bernWeight (pThinOfState spec k st) vt.2 * ind2 st σ := by
      rw [← Finset.sum_mul, hVtSumOne, one_mul]
    rw [hL, hR, ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (oneStepPickProb spec k st p * ·) (Finset.sum_congr rfl fun vt _ => by ring)
  rw [hDiffFactor, abs_mul, abs_of_nonneg hPickNN]
  split_ifs with hNoKill
  · refine mul_le_mul_of_nonneg_left ?_ hPickNN
    have hpNotB1 : ∀ (i : Fin 2) (d : PaperBand1DirIdx R0), p ∉ spec.linePts (band1LineOfPtDir d (u i)) := by
      intro i d hpL
      rw [hLine] at hpL
      have hEq := (mem_latticeLinePts_iff_eq_band1LineOfPtDir (band1LineOfPtDir d (u i)) p).mp hpL
      rw [band1LineOfPtDir_dirIdx] at hEq
      have hDisj : band1LineOfPtDir d (u i) ≠ band1LineOfPtDir d p := by
        fin_cases i
        · exact (band3Triple_band1Lines_disjoint hR0RB2 hp0 hB3p0 d d).symm
        · exact (band3Triple_band1Lines_disjoint hR0RB2 hp1 hB3p1 d d).symm
      exact hDisj hEq
    have hPointLe : ∀ vt : (PaperBand1LineIdx n R0 → Bool) × ((Fin n × Fin n) → Bool),
        |indS (stepFromCoins spec.linePts st p vt.1 vt.2) σ - ind2 st σ| ≤
        (∑ i : Fin 2, ∑ d : PaperBand1DirIdx R0, if vt.1 (band1LineOfPtDir d (u i)) = true then (1 : ℝ) else 0) +
        (∑ i : Fin 2, if vt.2 (u i) = true then (1 : ℝ) else 0) := by
      intro vt
      by_cases hAny : (∃ i : Fin 2, ∃ d : PaperBand1DirIdx R0, vt.1 (band1LineOfPtDir d (u i)) = true) ∨
          (∃ i : Fin 2, vt.2 (u i) = true)
      · have hAbsLe1 : |indS (stepFromCoins spec.linePts st p vt.1 vt.2) σ - ind2 st σ| ≤ 1 := by
          dsimp only [indS, ind2]; split_ifs <;> norm_num
        have hGe1 : 1 ≤
            (∑ i : Fin 2, ∑ d : PaperBand1DirIdx R0, if vt.1 (band1LineOfPtDir d (u i)) = true then (1 : ℝ) else 0) +
            (∑ i : Fin 2, if vt.2 (u i) = true then (1 : ℝ) else 0) := by
          have hNN1 : 0 ≤ ∑ i : Fin 2, ∑ d : PaperBand1DirIdx R0, if vt.1 (band1LineOfPtDir d (u i)) = true then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          have hNN2 : 0 ≤ ∑ i : Fin 2, if vt.2 (u i) = true then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          rcases hAny with ⟨i₀, d₀, hT⟩ | ⟨i₀, hT⟩
          · have hS1 : (1 : ℝ) ≤ ∑ d : PaperBand1DirIdx R0, if vt.1 (band1LineOfPtDir d (u i₀)) = true then (1 : ℝ) else 0 := by
              have hS := Finset.single_le_sum (f := fun d => if vt.1 (band1LineOfPtDir d (u i₀)) = true then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ d₀)
              simpa only [hT, ↓reduceIte] using hS
            have hS2 : (∑ d : PaperBand1DirIdx R0, if vt.1 (band1LineOfPtDir d (u i₀)) = true then (1 : ℝ) else 0) ≤
                ∑ i : Fin 2, ∑ d : PaperBand1DirIdx R0, if vt.1 (band1LineOfPtDir d (u i)) = true then (1 : ℝ) else 0 :=
              Finset.single_le_sum (f := fun i : Fin 2 => ∑ d : PaperBand1DirIdx R0, if vt.1 (band1LineOfPtDir d (u i)) = true then (1 : ℝ) else 0)
                (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
            linarith only [hS1, hS2, hNN2]
          · have hS1 : (1 : ℝ) ≤ ∑ i : Fin 2, if vt.2 (u i) = true then (1 : ℝ) else 0 := by
              have hS := Finset.single_le_sum (f := fun i => if vt.2 (u i) = true then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
              simpa only [hT, ↓reduceIte] using hS
            linarith only [hS1, hNN1]
        linarith only [hAbsLe1, hGe1]
      · push Not at hAny
        rcases hAny with ⟨hNoV, hNoT⟩
        have hOpenNext : ∀ i : Fin 2, u i ∈ (stepFromCoins spec.linePts st p vt.1 vt.2).openSet := fun i => by
          rw [stepFromCoins_site_open_iff spec hLine hB2Col st hInv1 (huOpen i) hpOpen]
          refine ⟨by fin_cases i <;> [exact hNoKill.1; exact hNoKill.2], ?_, fun d _ hHit => ?_⟩
          · cases ht : vt.2 (u i)
            · rfl
            · exact absurd ht (hNoT i)
          · rcases hHit with hpL | hvT
            · exact hpNotB1 i d hpL
            · exact hNoV i d hvT
        have hSigNext : ∀ (i : Fin 2) (d : PaperBand1DirIdx R0),
            siteStateSig (stepFromCoins spec.linePts st p vt.1 vt.2) (u i) d = siteStateSig st (u i) d := fun i d => by
          have hNoHit : ¬ (p ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ vt.1 (band1LineOfPtDir d (u i)) = true) :=
            not_or.mpr ⟨hpNotB1 i d, hNoV i d⟩
          cases hs0 : siteStateSig st (u i) d
          · rw [stepFromCoins_site_sig_eq spec hLine st hInv1 (huOpen i) p vt.1 vt.2 d hs0]
            exact decide_eq_false hNoHit
          · exact stepFromCoins_site_sig_stay_true spec.linePts st (u i) p vt.1 vt.2 d hs0 hNoHit
        have hpInNext : p ∈ (stepFromCoins spec.linePts st p vt.1 vt.2).placed := by
          unfold stepFromCoins; dsimp only; exact Finset.mem_insert_self p st.placed
        have hEqInd : indS (stepFromCoins spec.linePts st p vt.1 vt.2) σ = ind2 st σ := by
          dsimp only [indS, ind2]
          refine if_congr ⟨fun h i => ⟨huOpen i, fun d => by rw [← hSigNext i d]; exact (h.2 i).2 d⟩,
            fun h => ⟨hpInNext, fun i => ⟨hOpenNext i, fun d => by rw [hSigNext i d]; exact (h i).2 d⟩⟩⟩ rfl rfl
        rw [hEqInd, sub_self, abs_zero]
        exact add_nonneg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    calc |∑ vt : (PaperBand1LineIdx n R0 → Bool) × ((Fin n × Fin n) → Bool),
            bernWeight (pVirtOfState spec k st) vt.1 * bernWeight (pThinOfState spec k st) vt.2 *
              (indS (stepFromCoins spec.linePts st p vt.1 vt.2) σ - ind2 st σ)|
        ≤ ∑ vt : (PaperBand1LineIdx n R0 → Bool) × ((Fin n × Fin n) → Bool),
            |bernWeight (pVirtOfState spec k st) vt.1 * bernWeight (pThinOfState spec k st) vt.2 *
              (indS (stepFromCoins spec.linePts st p vt.1 vt.2) σ - ind2 st σ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ vt : (PaperBand1LineIdx n R0 → Bool) × ((Fin n × Fin n) → Bool),
            bernWeight (pVirtOfState spec k st) vt.1 * bernWeight (pThinOfState spec k st) vt.2 *
              ((∑ i : Fin 2, ∑ d : PaperBand1DirIdx R0, if vt.1 (band1LineOfPtDir d (u i)) = true then (1 : ℝ) else 0) +
               (∑ i : Fin 2, if vt.2 (u i) = true then (1 : ℝ) else 0)) := by
          refine Finset.sum_le_sum fun vt _ => ?_
          rw [abs_mul, abs_of_nonneg (hVtNN vt)]
          exact mul_le_mul_of_nonneg_left (hPointLe vt) (hVtNN vt)
      _ = (∑ i : Fin 2, ∑ d : PaperBand1DirIdx R0, pVirtOfState spec k st (band1LineOfPtDir d (u i))) +
          (∑ i : Fin 2, pThinOfState spec k st (u i)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          have hP1 : (∑ vt : (PaperBand1LineIdx n R0 → Bool) × ((Fin n × Fin n) → Bool),
                bernWeight (pVirtOfState spec k st) vt.1 * bernWeight (pThinOfState spec k st) vt.2 *
                  ∑ i : Fin 2, ∑ d : PaperBand1DirIdx R0, if vt.1 (band1LineOfPtDir d (u i)) = true then (1 : ℝ) else 0) =
              ∑ i : Fin 2, ∑ d : PaperBand1DirIdx R0, pVirtOfState spec k st (band1LineOfPtDir d (u i)) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Fintype.sum_prod_type]
            have hT : ∀ v : PaperBand1LineIdx n R0 → Bool,
                (∑ t : (Fin n × Fin n) → Bool,
                  bernWeight (pVirtOfState spec k st) v * bernWeight (pThinOfState spec k st) t *
                    (if v (band1LineOfPtDir d (u i)) = true then (1 : ℝ) else 0)) =
                if v (band1LineOfPtDir d (u i)) = true then bernWeight (pVirtOfState spec k st) v else 0 := fun v => by
              by_cases hv : v (band1LineOfPtDir d (u i)) = true
              · simp only [if_pos hv, mul_one]; rw [← Finset.mul_sum, bernWeight_sum_one, mul_one]
              · simp only [if_neg hv, mul_zero, Finset.sum_const_zero]
            simp_rw [hT]; exact bernWeight_marginal _ _
          have hP2 : (∑ vt : (PaperBand1LineIdx n R0 → Bool) × ((Fin n × Fin n) → Bool),
                bernWeight (pVirtOfState spec k st) vt.1 * bernWeight (pThinOfState spec k st) vt.2 *
                  ∑ i : Fin 2, if vt.2 (u i) = true then (1 : ℝ) else 0) =
              ∑ i : Fin 2, pThinOfState spec k st (u i) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Fintype.sum_prod_type]
            have hT : ∀ v : PaperBand1LineIdx n R0 → Bool,
                (∑ t : (Fin n × Fin n) → Bool,
                  bernWeight (pVirtOfState spec k st) v * bernWeight (pThinOfState spec k st) t *
                    (if t (u i) = true then (1 : ℝ) else 0)) =
                bernWeight (pVirtOfState spec k st) v * pThinOfState spec k st (u i) := fun v => by
              have hFact : ∀ t : (Fin n × Fin n) → Bool,
                  bernWeight (pVirtOfState spec k st) v * bernWeight (pThinOfState spec k st) t *
                    (if t (u i) = true then (1 : ℝ) else 0) =
                  bernWeight (pVirtOfState spec k st) v *
                    (if t (u i) = true then bernWeight (pThinOfState spec k st) t else 0) := fun t => by split_ifs <;> ring
              simp_rw [hFact, ← Finset.mul_sum, bernWeight_marginal]
            simp_rw [hT, ← Finset.sum_mul, bernWeight_sum_one, one_mul]
          rw [hP1, hP2]
      _ ≤ (∑ _i : Fin 2, ∑ _d : PaperBand1DirIdx R0, R1_max) + (∑ _i : Fin 2, P_thin_max) := by
          refine add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ => ?_)
            (Finset.sum_le_sum fun i _ => hThinLe i)
          have hLt2 := open_site_band1Line_lt_two spec hLine st hInv1 (huOpen i) d
          exact le_trans (pVirtOfState_le_target spec k st _
            (le_trans (realHitProb_bounds _ _ _ _ (spec.hp0 k) (spec.hpSum k).le).1 (hSlackAll _ hLt2).1)) (hR1Le i d)
      _ = 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + 2 * P_thin_max := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hPickNN) (mul_one _).le
    calc |∑ vt : (PaperBand1LineIdx n R0 → Bool) × ((Fin n × Fin n) → Bool),
            bernWeight (pVirtOfState spec k st) vt.1 * bernWeight (pThinOfState spec k st) vt.2 *
              (indS (stepFromCoins spec.linePts st p vt.1 vt.2) σ - ind2 st σ)|
        ≤ ∑ vt : (PaperBand1LineIdx n R0 → Bool) × ((Fin n × Fin n) → Bool),
            |bernWeight (pVirtOfState spec k st) vt.1 * bernWeight (pThinOfState spec k st) vt.2 *
              (indS (stepFromCoins spec.linePts st p vt.1 vt.2) σ - ind2 st σ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ vt : (PaperBand1LineIdx n R0 → Bool) × ((Fin n × Fin n) → Bool),
            bernWeight (pVirtOfState spec k st) vt.1 * bernWeight (pThinOfState spec k st) vt.2 * 1 := by
          refine Finset.sum_le_sum fun vt _ => ?_
          rw [abs_mul, abs_of_nonneg (hVtNN vt)]
          refine mul_le_mul_of_nonneg_left ?_ (hVtNN vt)
          dsimp only [indS, ind2]; split_ifs <;> norm_num
      _ = 1 := by simp only [mul_one, hVtSumOne]

/-- Geometric Band-3 ordered collinear triple finset `(p, w, v) ∈ S₁ × S₂ × S₃` with `rInf(p - v) > RB2`. -/
noncomputable def band3TripleFinset {n : ℕ} (RB2 : ℕ) (S₁ S₂ S₃ : Finset (Fin n × Fin n)) :
    Finset ((Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n)) :=
  (S₁ ×ˢ (S₂ ×ˢ S₃)).filter fun t =>
    t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1 ∧ t.1 ≠ t.2.1 ∧
    Collinear (toZ t.2.2) (toZ t.1) (toZ t.2.1) ∧
    RB2 < rInfVec (primVec ((t.1.1 : ℤ) - (t.2.2.1 : ℤ), (t.1.2 : ℤ) - (t.2.2.2 : ℤ)))

/-- Unified weighted open-open-open Band-3 triple count (`wt = 1` gives `egloROpen`; `wt = egloCharWeight` gives `egloRHat`). -/
noncomputable def egloROpenWt {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (wt : (Fin n × Fin n) → ℝ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ : Fin 3 × PaperBand1DirIdx R0 → Bool) : ℝ :=
  ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (2, d)),
    wt v * (band3CollinearPairs RB2 v
      (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) (fun d => σ (0, d)))
      (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (1, d))) : ℝ)

/-- Unified weighted placed-open-open Band-3 triple count (`wt = 1` gives `egloSOpen`; `wt = egloCharWeight` gives `egloSHat`). -/
noncomputable def egloSOpenWt {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (wt : (Fin n × Fin n) → ℝ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ : Fin 2 × PaperBand1DirIdx R0 → Bool) : ℝ :=
  ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (1, d)),
    wt v * (band3CollinearPairs RB2 v
      (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
      (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (0, d))) : ℝ)

lemma egloROpenWt_eq_egloROpen {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) (σ₁ σ₂ σ₃ : Band1StateSig R0) :
    egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, σ₂, σ₃)) =
      egloROpen hn R0 M_dir RB2 hm st c₁ c₂ B₃ σ₁ σ₂ σ₃ := by
  unfold egloROpenWt egloROpen prod3SigEquiv; simp

lemma egloROpenWt_eq_egloRHat {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ₁ σ₂ σ₃ : Band1StateSig R0) (a : NonTrivCharIdx D₀) (isIm : Bool) :
    egloROpenWt hn R0 M_dir RB2 hm (egloCharWeight D₀ a isIm) st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, σ₂, σ₃)) =
      egloRHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm := by
  unfold egloROpenWt egloRHat prod3SigEquiv; simp

lemma egloSOpenWt_eq_egloSOpen {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) (σ₂ σ₃ : Band1StateSig R0) :
    egloSOpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ (prod2SigEquiv R0 (σ₂, σ₃)) =
      egloSOpen hn R0 M_dir RB2 hm st c₁ c₂ B₃ σ₂ σ₃ := by
  unfold egloSOpenWt egloSOpen prod2SigEquiv; simp

lemma egloSOpenWt_eq_egloSHat {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ₂ σ₃ : Band1StateSig R0) (a : NonTrivCharIdx D₀) (isIm : Bool) :
    egloSOpenWt hn R0 M_dir RB2 hm (egloCharWeight D₀ a isIm) st c₁ c₂ B₃ (prod2SigEquiv R0 (σ₂, σ₃)) =
      egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm := by
  unfold egloSOpenWt egloSHat prod2SigEquiv; simp

/-- Exact triple-sum representation of `egloROpenWt` over `band3TripleFinset`! -/
lemma egloROpenWt_eq_sum_triples {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (wt : (Fin n × Fin n) → ℝ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ : Fin 3 × PaperBand1DirIdx R0 → Bool) :
    egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ =
      ∑ t ∈ band3TripleFinset RB2
          (paperRefinedCellPts hn R0 M_dir c₁)
          (paperRefinedCellPts hn R0 M_dir c₂)
          (microSubCellPts hn R0 M_dir hm B₃),
        wt t.2.2 *
          (if ∀ i : Fin 3, (![t.1, t.2.1, t.2.2] i) ∈ st.openSet ∧
              ∀ d, siteStateSig st (![t.1, t.2.1, t.2.2] i) d = σ (i, d) then 1 else 0) := by
  set C₁ := paperRefinedCellPts hn R0 M_dir c₁
  set C₂ := paperRefinedCellPts hn R0 M_dir c₂
  set B := microSubCellPts hn R0 M_dir hm B₃
  set σ₀ : Band1StateSig R0 := fun d => σ (0, d)
  set σ₁ : Band1StateSig R0 := fun d => σ (1, d)
  set σ₂ : Band1StateSig R0 := fun d => σ (2, d)
  have hRHS :
      (∑ t ∈ band3TripleFinset RB2 C₁ C₂ B,
        wt t.2.2 *
          (if ∀ i : Fin 3, (![t.1, t.2.1, t.2.2] i) ∈ st.openSet ∧
              ∀ d, siteStateSig st (![t.1, t.2.1, t.2.2] i) d = σ (i, d) then 1 else 0)) =
      ∑ p ∈ C₁, ∑ w ∈ C₂, ∑ v ∈ B,
        if (v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
            RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))) ∧
           (p ∈ stateLabeledOpenSet st C₁ σ₀ ∧ w ∈ stateLabeledOpenSet st C₂ σ₁ ∧ v ∈ stateLabeledOpenSet st B σ₂)
        then wt v else 0 := by
    unfold band3TripleFinset
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun v hv => ?_
    have hIff : (∀ i : Fin 3, (![p, w, v] i) ∈ st.openSet ∧ ∀ d, siteStateSig st (![p, w, v] i) d = σ (i, d)) ↔
        (p ∈ stateLabeledOpenSet st C₁ σ₀ ∧ w ∈ stateLabeledOpenSet st C₂ σ₁ ∧ v ∈ stateLabeledOpenSet st B σ₂) := by
      unfold stateLabeledOpenSet
      simp only [Finset.mem_filter, Finset.mem_inter, hp, hw, hv, and_true]
      constructor
      · intro h
        refine ⟨⟨(h 0).1, funext fun d => (h 0).2 d⟩, ⟨(h 1).1, funext fun d => (h 1).2 d⟩,
          ⟨(h 2).1, funext fun d => (h 2).2 d⟩⟩
      · rintro ⟨⟨hpO, hpS⟩, ⟨hwO, hwS⟩, ⟨hvO, hvS⟩⟩ i
        fin_cases i
        · exact ⟨hpO, fun d => congrFun hpS d⟩
        · exact ⟨hwO, fun d => congrFun hwS d⟩
        · exact ⟨hvO, fun d => congrFun hvS d⟩
    by_cases hG : v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
        RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))
    · by_cases hS : p ∈ stateLabeledOpenSet st C₁ σ₀ ∧ w ∈ stateLabeledOpenSet st C₂ σ₁ ∧ v ∈ stateLabeledOpenSet st B σ₂
      · rw [if_pos hG, if_pos (hIff.mpr hS), mul_one, if_pos ⟨hG, hS⟩]
      · rw [if_pos hG, if_neg (mt hIff.mp hS), mul_zero, if_neg (fun h => hS h.2)]
    · rw [if_neg hG, if_neg (fun h => hG h.1)]
  rw [hRHS]
  rw [Finset.sum_comm]
  have hSwap2 : ∀ w ∈ C₂,
      (∑ p ∈ C₁, ∑ v ∈ B,
        if (v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
            RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))) ∧
           (p ∈ stateLabeledOpenSet st C₁ σ₀ ∧ w ∈ stateLabeledOpenSet st C₂ σ₁ ∧ v ∈ stateLabeledOpenSet st B σ₂)
        then wt v else 0) =
      ∑ v ∈ B, ∑ p ∈ C₁,
        if (v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
            RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))) ∧
           (p ∈ stateLabeledOpenSet st C₁ σ₀ ∧ w ∈ stateLabeledOpenSet st C₂ σ₁ ∧ v ∈ stateLabeledOpenSet st B σ₂)
        then wt v else 0 := fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hSwap2, Finset.sum_comm]
  unfold egloROpenWt
  have hSubB : stateLabeledOpenSet st B σ₂ ⊆ B := fun v hv => (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2
  rw [← Finset.sum_subset hSubB]
  · refine Finset.sum_congr rfl fun v hv => ?_
    unfold band3CollinearPairs
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_product]
    simp only [Nat.cast_one, mul_one]
    have hSub1 : stateLabeledOpenSet st C₁ σ₀ ⊆ C₁ := fun p hp => (Finset.mem_inter.mp (Finset.mem_filter.mp hp).1).2
    have hSub2 : stateLabeledOpenSet st C₂ σ₁ ⊆ C₂ := fun w hw => (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).2
    symm
    rw [Finset.sum_comm]
    rw [← Finset.sum_subset hSub1]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_subset hSub2]
      · refine Finset.sum_congr rfl fun w hw => ?_
        by_cases hG : v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
            RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))
        · rw [if_pos hG, if_pos ⟨hG, hp, hw, hv⟩]
        · rw [if_neg hG, if_neg (fun h => hG h.1)]
      · intro w _ hwNot; rw [if_neg (fun h => hwNot h.2.2.1)]
    · intro p _ hpNot
      refine Finset.sum_eq_zero fun w _ => ?_; rw [if_neg (fun h => hpNot h.2.1)]
  · intro v _ hvNot
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun p _ => ?_; rw [if_neg (fun h => hvNot h.2.2.2)]

/-- Exact triple-sum representation of `egloSOpenWt` over `band3TripleFinset`! -/
lemma egloSOpenWt_eq_sum_triples {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (wt : (Fin n × Fin n) → ℝ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ : Fin 2 × PaperBand1DirIdx R0 → Bool) :
    egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ =
      ∑ t ∈ band3TripleFinset RB2
          (paperRefinedCellPts hn R0 M_dir c₁)
          (paperRefinedCellPts hn R0 M_dir c₂)
          (microSubCellPts hn R0 M_dir hm B₃),
        wt t.2.2 *
          (if t.1 ∈ st.placed ∧ ∀ i : Fin 2, (![t.2.1, t.2.2] i) ∈ st.openSet ∧
              ∀ d, siteStateSig st (![t.2.1, t.2.2] i) d = σ (i, d) then 1 else 0) := by
  set C₁ := paperRefinedCellPts hn R0 M_dir c₁
  set C₂ := paperRefinedCellPts hn R0 M_dir c₂
  set B := microSubCellPts hn R0 M_dir hm B₃
  set σ₀ : Band1StateSig R0 := fun d => σ (0, d)
  set σ₁ : Band1StateSig R0 := fun d => σ (1, d)
  have hRHS :
      (∑ t ∈ band3TripleFinset RB2 C₁ C₂ B,
        wt t.2.2 *
          (if t.1 ∈ st.placed ∧ ∀ i : Fin 2, (![t.2.1, t.2.2] i) ∈ st.openSet ∧
              ∀ d, siteStateSig st (![t.2.1, t.2.2] i) d = σ (i, d) then 1 else 0)) =
      ∑ p ∈ C₁, ∑ w ∈ C₂, ∑ v ∈ B,
        if (v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
            RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))) ∧
           (p ∈ st.placed ∩ C₁ ∧ w ∈ stateLabeledOpenSet st C₂ σ₀ ∧ v ∈ stateLabeledOpenSet st B σ₁)
        then wt v else 0 := by
    unfold band3TripleFinset
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun v hv => ?_
    have hIff : (p ∈ st.placed ∧ ∀ i : Fin 2, (![w, v] i) ∈ st.openSet ∧ ∀ d, siteStateSig st (![w, v] i) d = σ (i, d)) ↔
        (p ∈ st.placed ∩ C₁ ∧ w ∈ stateLabeledOpenSet st C₂ σ₀ ∧ v ∈ stateLabeledOpenSet st B σ₁) := by
      unfold stateLabeledOpenSet
      simp only [Finset.mem_filter, Finset.mem_inter, hp, hw, hv, and_true]
      constructor
      · rintro ⟨hpP, h⟩
        exact ⟨hpP, ⟨(h 0).1, funext fun d => (h 0).2 d⟩, ⟨(h 1).1, funext fun d => (h 1).2 d⟩⟩
      · rintro ⟨hpP, ⟨hwO, hwS⟩, ⟨hvO, hvS⟩⟩
        refine ⟨hpP, fun i => ?_⟩
        fin_cases i
        · exact ⟨hwO, fun d => congrFun hwS d⟩
        · exact ⟨hvO, fun d => congrFun hvS d⟩
    by_cases hG : v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
        RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))
    · by_cases hS : p ∈ st.placed ∩ C₁ ∧ w ∈ stateLabeledOpenSet st C₂ σ₀ ∧ v ∈ stateLabeledOpenSet st B σ₁
      · rw [if_pos hG, if_pos (hIff.mpr hS), mul_one, if_pos ⟨hG, hS⟩]
      · rw [if_pos hG, if_neg (mt hIff.mp hS), mul_zero, if_neg (fun h => hS h.2)]
    · rw [if_neg hG, if_neg (fun h => hG h.1)]
  rw [hRHS, Finset.sum_comm]
  have hSwap2 : ∀ w ∈ C₂,
      (∑ p ∈ C₁, ∑ v ∈ B,
        if (v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
            RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))) ∧
           (p ∈ st.placed ∩ C₁ ∧ w ∈ stateLabeledOpenSet st C₂ σ₀ ∧ v ∈ stateLabeledOpenSet st B σ₁)
        then wt v else 0) =
      ∑ v ∈ B, ∑ p ∈ C₁,
        if (v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
            RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))) ∧
           (p ∈ st.placed ∩ C₁ ∧ w ∈ stateLabeledOpenSet st C₂ σ₀ ∧ v ∈ stateLabeledOpenSet st B σ₁)
        then wt v else 0 := fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hSwap2, Finset.sum_comm]
  unfold egloSOpenWt
  have hSubB : stateLabeledOpenSet st B σ₁ ⊆ B := fun v hv => (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2
  rw [← Finset.sum_subset hSubB]
  · refine Finset.sum_congr rfl fun v hv => ?_
    unfold band3CollinearPairs
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_product]
    simp only [Nat.cast_one, mul_one]
    have hSub1 : st.placed ∩ C₁ ⊆ C₁ := Finset.inter_subset_right
    have hSub2 : stateLabeledOpenSet st C₂ σ₀ ⊆ C₂ := fun w hw => (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).2
    symm
    rw [Finset.sum_comm]
    rw [← Finset.sum_subset hSub1]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_subset hSub2]
      · refine Finset.sum_congr rfl fun w hw => ?_
        by_cases hG : v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
            RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))
        · rw [if_pos hG, if_pos ⟨hG, hp, hw, hv⟩]
        · rw [if_neg hG, if_neg (fun h => hG h.1)]
      · intro w _ hwNot; rw [if_neg (fun h => hwNot h.2.2.1)]
    · intro p _ hpNot
      refine Finset.sum_eq_zero fun w _ => ?_; rw [if_neg (fun h => hpNot h.2.1)]
  · intro v _ hvNot
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun p _ => ?_; rw [if_neg (fun h => hvNot h.2.2.2)]

end NoThreeInLine.Closure
