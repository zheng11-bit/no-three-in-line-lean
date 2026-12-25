import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloRSFinal

/-!
# Concrete `I_glo` Weighted Triple One-Step Drifts, Product-Metzler Tensor Identities & Creation Cancellation (`ConcreteGloRSDrift`)

Bridges the single-tuple drift theorems of `ConcreteGloRSFinal` to full weighted triple counts
`egloROpenWt` (`R_k, R̂_k`) and `egloSOpenWt` (`S_k, Ŝ_k`), and proves the exact product-Metzler
tensor identities and creation cancellations for `egloTR`, `egloTRHat`, `egloTSClean`, `egloTSHat`:

1. **Exact Product-Metzler Tensor Identities (`metzlerOp_prod3_tensor`, `metzlerOp_prod2_tensor`)**:
   - Zero-error algebraic decomposition of `metzlerOp (prod3Rates ...) (f₁ ⊗ f₂ ⊗ f₃)` and
     `metzlerOp (prod2Rates ...) (f₂ ⊗ f₃)`, plus linearity (`metzlerOp_smul`, `metzlerOp_sub`,
     `metzlerOp_finset_sum`).
2. **Exact Single-Site Weighted Drift (`fullThreeBandKernel_oneStep_weightedOpen_drift_exact`)**:
   - Specializes `fullThreeBandKernel_oneStep_openTuple_drift_gen` to `m = 1` with `δ_B3(v)` kept
     EXACTLY on the LHS so it cancels coordinate-by-coordinate against `R_k / S_k / R̂_k / Ŝ_k`.
3. **Exact Weighted Triple Drifts (`fullThreeBandKernel_oneStep_egloROpenWt_drift`,
   `fullThreeBandKernel_oneStep_egloSOpenWt_drift`)**:
   - Sums `m = 3`, `m = 2`, and `fullThreeBandKernel_oneStep_placedTriple_create_drift_gen` over
     `band3TripleFinset`, proving the exact creation-death collision bound
     `≤ p_col_max * ∑ v ∈ st.openSet ∩ B₃, band3CollinearPairs RB2 v st.placed (st.openSet ∩ C₂)`!
4. **Exact Linearized Reference Creation Cancellation (`sum_egloTR_over_sig1_eq`,
   `sum_egloTRHat_over_sig1_eq`, `egloWhRho_step_sub`, `egloWhRhoHat_step_sub`)**.

**ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`!**
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Exact Product-Metzler Linearity & Tensor Identities (ZERO Error!) -/

lemma metzlerOp_smul {D : Type*} [Fintype D] [DecidableEq D]
    (r : D → ℝ) (c : ℝ) (f : (D → Bool) → ℝ) (σ : D → Bool) :
    metzlerOp r (fun τ => c * f τ) σ = c * metzlerOp r f σ := by
  unfold metzlerOp
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> ring

lemma metzlerOp_sub {D : Type*} [Fintype D] [DecidableEq D]
    (r : D → ℝ) (f g : (D → Bool) → ℝ) (σ : D → Bool) :
    metzlerOp r (fun τ => f τ - g τ) σ = metzlerOp r f σ - metzlerOp r g σ := by
  unfold metzlerOp
  rw [mul_sub]
  have hS : (∑ d : D, if σ d = true then r d * (f (Function.update σ d false) - g (Function.update σ d false)) else 0) =
      (∑ d : D, if σ d = true then r d * f (Function.update σ d false) else 0) -
      (∑ d : D, if σ d = true then r d * g (Function.update σ d false) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> ring
  rw [hS]; ring

lemma metzlerOp_finset_sum {D ι : Type*} [Fintype D] [DecidableEq D]
    (r : D → ℝ) (S : Finset ι) (f : ι → (D → Bool) → ℝ) (σ : D → Bool) :
    metzlerOp r (fun τ => ∑ x ∈ S, f x τ) σ = ∑ x ∈ S, metzlerOp r (f x) σ := by
  unfold metzlerOp
  rw [Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  have hL : (∑ d : D, if σ d = true then r d * ∑ x ∈ S, f x (Function.update σ d false) else 0) =
      ∑ d : D, ∑ x ∈ S, if σ d = true then r d * f x (Function.update σ d false) else 0 := by
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : σ d = true
    · rw [if_pos h, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => (if_pos h).symm
    · rw [if_neg h]; symm; exact Finset.sum_eq_zero fun x _ => if_neg h
  rw [hL, Finset.sum_comm]

lemma metzlerOp_sub_id_eq {D : Type*} [Fintype D] [DecidableEq D]
    (r : D → ℝ) (f : (D → Bool) → ℝ) (σ : D → Bool) :
    metzlerOp r f σ - f σ =
      ∑ d : D, r d * ((if σ d = true then f (Function.update σ d false) else 0) - f σ) := by
  unfold metzlerOp
  have h1 : (1 - ∑ d : D, r d) * f σ - f σ = -(∑ d : D, r d * f σ) := by
    rw [← Finset.sum_mul]; ring
  have h2 : (∑ d : D, if σ d = true then r d * f (Function.update σ d false) else 0) =
      ∑ d : D, r d * (if σ d = true then f (Function.update σ d false) else 0) :=
    Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
  rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg, h1, h2, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => by ring

/-- Exact 3-factor tensor product identity for `metzlerOp` on `Fin 3 × D`: ZERO cross-term error! -/
theorem metzlerOp_prod3_tensor {D : Type*} [Fintype D] [DecidableEq D]
    (r₁ r₂ r₃ : D → ℝ) (f₁ f₂ f₃ : (D → Bool) → ℝ) (σ : Fin 3 × D → Bool) :
    let r3 : Fin 3 × D → ℝ := fun ⟨i, d⟩ =>
      match i with | ⟨0, _⟩ => r₁ d | ⟨1, _⟩ => r₂ d | ⟨2, _⟩ => r₃ d
    let F : (Fin 3 × D → Bool) → ℝ := fun τ =>
      f₁ (fun d => τ (0, d)) * f₂ (fun d => τ (1, d)) * f₃ (fun d => τ (2, d))
    let σ₁ : D → Bool := fun d => σ (0, d)
    let σ₂ : D → Bool := fun d => σ (1, d)
    let σ₃ : D → Bool := fun d => σ (2, d)
    metzlerOp r3 F σ - F σ =
      (metzlerOp r₁ f₁ σ₁ - f₁ σ₁) * f₂ σ₂ * f₃ σ₃ +
      f₁ σ₁ * (metzlerOp r₂ f₂ σ₂ - f₂ σ₂) * f₃ σ₃ +
      f₁ σ₁ * f₂ σ₂ * (metzlerOp r₃ f₃ σ₃ - f₃ σ₃) := by
  intro r3 F σ₁ σ₂ σ₃
  rw [metzlerOp_sub_id_eq, metzlerOp_sub_id_eq, metzlerOp_sub_id_eq, metzlerOp_sub_id_eq]
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  have hUpd0 : ∀ d : D, F (Function.update σ (0, d) false) =
      f₁ (Function.update σ₁ d false) * f₂ σ₂ * f₃ σ₃ := fun d => by
    dsimp only [F, σ₁, σ₂, σ₃]
    have h0 : (fun d' => Function.update σ (0, d) false (0, d')) = Function.update (fun d' => σ (0, d')) d false := by
      funext d'; by_cases h : d' = d <;> simp [h]
    have h1 : (fun d' => Function.update σ (0, d) false (1, d')) = fun d' => σ (1, d') := by
      funext d'; simp [Function.update_of_ne]
    have h2 : (fun d' => Function.update σ (0, d) false (2, d')) = fun d' => σ (2, d') := by
      funext d'; simp [Function.update_of_ne]
    rw [h0, h1, h2]
  have hUpd1 : ∀ d : D, F (Function.update σ (1, d) false) =
      f₁ σ₁ * f₂ (Function.update σ₂ d false) * f₃ σ₃ := fun d => by
    dsimp only [F, σ₁, σ₂, σ₃]
    have h0 : (fun d' => Function.update σ (1, d) false (0, d')) = fun d' => σ (0, d') := by
      funext d'; simp [Function.update_of_ne]
    have h1 : (fun d' => Function.update σ (1, d) false (1, d')) = Function.update (fun d' => σ (1, d')) d false := by
      funext d'; by_cases h : d' = d <;> simp [h]
    have h2 : (fun d' => Function.update σ (1, d) false (2, d')) = fun d' => σ (2, d') := by
      funext d'; simp [Function.update_of_ne]
    rw [h0, h1, h2]
  have hUpd2 : ∀ d : D, F (Function.update σ (2, d) false) =
      f₁ σ₁ * f₂ σ₂ * f₃ (Function.update σ₃ d false) := fun d => by
    dsimp only [F, σ₁, σ₂, σ₃]
    have h0 : (fun d' => Function.update σ (2, d) false (0, d')) = fun d' => σ (0, d') := by
      funext d'; simp [Function.update_of_ne]
    have h1 : (fun d' => Function.update σ (2, d) false (1, d')) = fun d' => σ (1, d') := by
      funext d'; simp [Function.update_of_ne]
    have h2 : (fun d' => Function.update σ (2, d) false (2, d')) = Function.update (fun d' => σ (2, d')) d false := by
      funext d'; by_cases h : d' = d <;> simp [h]
    rw [h0, h1, h2]
  have hT0 : (∑ d : D, r3 (0, d) * ((if σ (0, d) = true then F (Function.update σ (0, d) false) else 0) - F σ)) =
      (∑ d : D, r₁ d * ((if σ₁ d = true then f₁ (Function.update σ₁ d false) else 0) - f₁ σ₁)) * f₂ σ₂ * f₃ σ₃ := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    change r₁ d * ((if σ₁ d = true then F (Function.update σ (0, d) false) else 0) - F σ) = _
    rw [hUpd0 d]; dsimp only [F, σ₁, σ₂, σ₃]; split_ifs <;> ring
  have hT1 : (∑ d : D, r3 (1, d) * ((if σ (1, d) = true then F (Function.update σ (1, d) false) else 0) - F σ)) =
      f₁ σ₁ * (∑ d : D, r₂ d * ((if σ₂ d = true then f₂ (Function.update σ₂ d false) else 0) - f₂ σ₂)) * f₃ σ₃ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    change r₂ d * ((if σ₂ d = true then F (Function.update σ (1, d) false) else 0) - F σ) = _
    rw [hUpd1 d]; dsimp only [F, σ₁, σ₂, σ₃]; split_ifs <;> ring
  have hT2 : (∑ d : D, r3 (2, d) * ((if σ (2, d) = true then F (Function.update σ (2, d) false) else 0) - F σ)) =
      f₁ σ₁ * f₂ σ₂ * (∑ d : D, r₃ d * ((if σ₃ d = true then f₃ (Function.update σ₃ d false) else 0) - f₃ σ₃)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    change r₃ d * ((if σ₃ d = true then F (Function.update σ (2, d) false) else 0) - F σ) = _
    rw [hUpd2 d]; dsimp only [F, σ₁, σ₂, σ₃]; split_ifs <;> ring
  rw [hT0, hT1, hT2]

/-- Exact 2-factor tensor product identity for `metzlerOp` on `Fin 2 × D`: ZERO cross-term error! -/
theorem metzlerOp_prod2_tensor {D : Type*} [Fintype D] [DecidableEq D]
    (r₂ r₃ : D → ℝ) (f₂ f₃ : (D → Bool) → ℝ) (σ : Fin 2 × D → Bool) :
    let r2 : Fin 2 × D → ℝ := fun ⟨i, d⟩ =>
      match i with | ⟨0, _⟩ => r₂ d | ⟨1, _⟩ => r₃ d
    let F : (Fin 2 × D → Bool) → ℝ := fun τ =>
      f₂ (fun d => τ (0, d)) * f₃ (fun d => τ (1, d))
    let σ₂ : D → Bool := fun d => σ (0, d)
    let σ₃ : D → Bool := fun d => σ (1, d)
    metzlerOp r2 F σ - F σ =
      (metzlerOp r₂ f₂ σ₂ - f₂ σ₂) * f₃ σ₃ +
      f₂ σ₂ * (metzlerOp r₃ f₃ σ₃ - f₃ σ₃) := by
  intro r2 F σ₂ σ₃
  rw [metzlerOp_sub_id_eq, metzlerOp_sub_id_eq, metzlerOp_sub_id_eq]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hUpd0 : ∀ d : D, F (Function.update σ (0, d) false) =
      f₂ (Function.update σ₂ d false) * f₃ σ₃ := fun d => by
    dsimp only [F, σ₂, σ₃]
    have h0 : (fun d' => Function.update σ (0, d) false (0, d')) = Function.update (fun d' => σ (0, d')) d false := by
      funext d'; by_cases h : d' = d <;> simp [h]
    have h1 : (fun d' => Function.update σ (0, d) false (1, d')) = fun d' => σ (1, d') := by
      funext d'; simp [Function.update_of_ne]
    rw [h0, h1]
  have hUpd1 : ∀ d : D, F (Function.update σ (1, d) false) =
      f₂ σ₂ * f₃ (Function.update σ₃ d false) := fun d => by
    dsimp only [F, σ₂, σ₃]
    have h0 : (fun d' => Function.update σ (1, d) false (0, d')) = fun d' => σ (0, d') := by
      funext d'; simp [Function.update_of_ne]
    have h1 : (fun d' => Function.update σ (1, d) false (1, d')) = Function.update (fun d' => σ (1, d')) d false := by
      funext d'; by_cases h : d' = d <;> simp [h]
    rw [h0, h1]
  have hT0 : (∑ d : D, r2 (0, d) * ((if σ (0, d) = true then F (Function.update σ (0, d) false) else 0) - F σ)) =
      (∑ d : D, r₂ d * ((if σ₂ d = true then f₂ (Function.update σ₂ d false) else 0) - f₂ σ₂)) * f₃ σ₃ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    change r₂ d * ((if σ₂ d = true then F (Function.update σ (0, d) false) else 0) - F σ) = _
    rw [hUpd0 d]; dsimp only [F, σ₂, σ₃]; split_ifs <;> ring
  have hT1 : (∑ d : D, r2 (1, d) * ((if σ (1, d) = true then F (Function.update σ (1, d) false) else 0) - F σ)) =
      f₂ σ₂ * (∑ d : D, r₃ d * ((if σ₃ d = true then f₃ (Function.update σ₃ d false) else 0) - f₃ σ₃)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    change r₃ d * ((if σ₃ d = true then F (Function.update σ (1, d) false) else 0) - F σ) = _
    rw [hUpd1 d]; dsimp only [F, σ₂, σ₃]; split_ifs <;> ring
  rw [hT0, hT1]

/-! ### 2. Exact Single-Site Hazard Identity & Weighted Open-Count Drift (`m = 1`, `δ_B3` on LHS) -/

/-- Exact site hazard decomposition on `concretePaperSpecFull`:
    `band2DelProb + band3DelProb + pThin = (hLowMax + barAlphaRate) + deltaB3` whenever
    `v ∈ st.openSet ∩ livePts ∩ cellPts c`, `band2DelProb ≤ hLowMax`, and `hLowMax - band2 + pSub ≤ 1`. -/
lemma concretePaperSpecFull_siteHaz_eq_barAlpha_add_deltaB3
    {n R0 M_dir RB2 : ℕ} (hn : 0 < n) {C0 uMax eta1 : ℝ} (k : ℕ)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c : PaperRefinedCell R0) {v : Fin n × Fin n}
    (hvOpen : v ∈ st.openSet)
    (hvCell : v ∈ paperRefinedCellPts hn R0 M_dir c)
    (hvLive : v ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).livePts k)
    (hB2Le : band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k st v ≤
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k)
    (hThinLe1 : (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k -
      band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k st v +
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub k v ≤ 1) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let barAlphaRate : ℝ :=
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c * (Real.log (n : ℝ) / (n : ℝ))
    let deltaB3 : ℝ :=
      band3DelProb spec k st v -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))
    band2DelProb spec k st v + band3DelProb spec k st v + pThinOfState spec k st v =
      (spec.hLowMax k + barAlphaRate) + deltaB3 := by
  intro spec barAlphaRate deltaB3
  have hcEq : paperRefinedCellOfPt hn R0 M_dir v = c := (Finset.mem_filter.mp hvCell).2
  have hPSubNN : 0 ≤ spec.pSub k v := concretePSubGen_nonneg _ _ _ _ hn R0 M_dir RB2 k v
  have hThinEq : pThinOfState spec k st v = (spec.hLowMax k - band2DelProb spec k st v) + spec.pSub k v := by
    unfold pThinOfState
    rw [if_pos (Finset.mem_inter.mpr ⟨hvOpen, hvLive⟩), max_eq_right (sub_nonneg.mpr hB2Le),
        max_eq_right (add_nonneg (sub_nonneg.mpr hB2Le) hPSubNN), min_eq_right hThinLe1]
  have hPSubDef : spec.pSub k v =
      barAlphaRate - concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)) := by
    change concretePSubGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 k v = _
    unfold concretePSubGen; dsimp only; rw [hcEq]; dsimp only [barAlphaRate]; ring
  rw [hThinEq, hPSubDef]; dsimp only [deltaB3]; ring

private lemma condExp_finset_sum_drift {Ω β : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (k : ℕ)
    (S : Finset β) (F : β → Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ k (fun ω' => ∑ b ∈ S, F b ω') ω = ∑ b ∈ S, μ.condExp ℱ k (F b) ω := by
  induction S using Finset.induction_on with
  | empty => unfold FinProbSpace.condExp; simp
  | insert a s ha ih =>
    have hEq : (fun ω' => ∑ b ∈ insert a s, F b ω') = fun ω' => F a ω' + ∑ b ∈ s, F b ω' :=
      funext fun ω' => Finset.sum_insert ha
    rw [hEq, μ.condExp_add ℱ k, ih, Finset.sum_insert ha]

private lemma condExp_zero_of_fiber_zero {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (k : ℕ) (f : Ω → ℝ) (ω : Ω)
    (hZero : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' → f ω' = 0) :
    μ.condExp ℱ k f ω = 0 := by
  unfold FinProbSpace.condExp
  split_ifs with hFib
  · rfl
  · rw [div_eq_zero_iff]; left
    refine Finset.sum_eq_zero fun ω' _ => ?_
    split_ifs with hH
    · by_cases hPos : 0 < μ.prob ω'
      · rw [hZero ω' hH hPos, mul_zero]
      · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω')
        rw [h0, zero_mul]
    · rfl

private lemma step_openSet_subset_of_fiber_pos {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N)
    (ω ω' : Fin (N + 1) → FullProcessState n L_idx)
    (hH : (pathFiltration (FullProcessState n L_idx) N).hist k ω' =
          (pathFiltration (FullProcessState n L_idx) N).hist k ω)
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω') :
    (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ⊆ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet := by
  have hAtK : ω' ⟨k, Nat.lt_succ_of_le hk.le⟩ = ω ⟨k, Nat.lt_succ_of_le hk.le⟩ :=
    agree_of_pathFiltration_eq hk.le hH ⟨k, Nat.lt_succ_of_le hk.le⟩ le_rfl
  have hStepPos : 0 < fullThreeBandTrans spec k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩)
      (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) := by
    by_contra hLe
    have h0 : fullThreeBandTrans spec k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩)
        (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) = 0 :=
      le_antisymm (not_lt.mp hLe) ((fullThreeBandKernel spec).nonneg k _ _)
    have hProd0 : (∏ i : Fin N, fullThreeBandTrans spec i.1 (ω' i.castSucc) (ω' i.succ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨k, hk⟩ : Fin N)) h0
    have hProbPos : 0 < (if ω' 0 = initFullState n L_idx then (1 : ℝ) else 0) *
        ∏ i : Fin N, fullThreeBandTrans spec i.1 (ω' i.castSucc) (ω' i.succ) := hPos
    rw [hProd0, mul_zero] at hProbPos; exact lt_irrefl 0 hProbPos
  rw [← hAtK]
  exact fullThreeBandTrans_openSet_subset spec k _ _ hStepPos

private lemma step_placed_subset_of_fiber_pos {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N)
    (ω ω' : Fin (N + 1) → FullProcessState n L_idx)
    (hH : (pathFiltration (FullProcessState n L_idx) N).hist k ω' =
          (pathFiltration (FullProcessState n L_idx) N).hist k ω)
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω') :
    (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).placed ⊆ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).placed := by
  have hAtK : ω' ⟨k, Nat.lt_succ_of_le hk.le⟩ = ω ⟨k, Nat.lt_succ_of_le hk.le⟩ :=
    agree_of_pathFiltration_eq hk.le hH ⟨k, Nat.lt_succ_of_le hk.le⟩ le_rfl
  have hStepPos : 0 < fullThreeBandTrans spec k (ω ⟨k, Nat.lt_succ_of_le hk.le⟩)
      (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) := by
    rw [← hAtK]
    by_contra hLe
    have h0 : fullThreeBandTrans spec k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩)
        (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) = 0 :=
      le_antisymm (not_lt.mp hLe) ((fullThreeBandKernel spec).nonneg k _ _)
    have hProd0 : (∏ i : Fin N, fullThreeBandTrans spec i.1 (ω' i.castSucc) (ω' i.succ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨k, hk⟩ : Fin N)) h0
    have hProbPos : 0 < (if ω' 0 = initFullState n L_idx then (1 : ℝ) else 0) *
        ∏ i : Fin N, fullThreeBandTrans spec i.1 (ω' i.castSucc) (ω' i.succ) := hPos
    rw [hProd0, mul_zero] at hProbPos; exact lt_irrefl 0 hProbPos
  set st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
  set st' := ω' ⟨k + 1, Nat.succ_lt_succ hk⟩
  by_cases hAb : st.aborted = true
  · unfold fullThreeBandTrans at hStepPos
    rw [if_pos hAb] at hStepPos
    by_cases hEq : st' = st
    · rw [hEq]
    · rw [if_neg hEq] at hStepPos; exact absurd hStepPos (lt_irrefl 0)
  · by_cases hEqAb : st' = { placed := st.placed, openSet := st.openSet, lineState := st.lineState, aborted := true }
    · rw [hEqAb]
    · have hEx : ∃ w ∈ st.openSet, ∃ (v : L_idx → Bool) (t : (Fin n × Fin n) → Bool),
          st' = stepFromCoins spec.linePts st w v t := by
        by_contra hNo; push Not at hNo
        have hZero : fullThreeBandTrans spec k st st' = 0 := by
          unfold fullThreeBandTrans
          rw [if_neg hAb]
          refine Finset.sum_eq_zero fun c _ => ?_
          refine mul_eq_zero_of_right _ ?_
          dsimp only
          by_cases hVc : (st.openSet ∩ spec.cellPts c).card = 0
          · rw [if_pos hVc, if_neg hEqAb]
          · rw [if_neg hVc]
            refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w hw => ?_)
            have hwO : w ∈ st.openSet := (Finset.mem_inter.mp hw).1
            refine Finset.sum_eq_zero fun v _ => mul_eq_zero_of_right _ ?_
            refine Finset.sum_eq_zero fun t _ => mul_eq_zero_of_right _ ?_
            exact if_neg (hNo w hwO v t)
        linarith only [hStepPos, hZero]
      rcases hEx with ⟨w, _, v, t, hEq⟩
      intro x hx
      rw [hEq]; unfold stepFromCoins; exact Finset.mem_insert_of_mem hx

private lemma step_placed_diff_subset_open_of_fiber_pos {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N)
    (ω ω' : Fin (N + 1) → FullProcessState n L_idx)
    (hH : (pathFiltration (FullProcessState n L_idx) N).hist k ω' =
          (pathFiltration (FullProcessState n L_idx) N).hist k ω)
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω')
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k, ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ spec.cellPts c).card ≠ 0) :
    (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).placed ⊆
      (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).placed ∪ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet := by
  have hAtK : ω' ⟨k, Nat.lt_succ_of_le hk.le⟩ = ω ⟨k, Nat.lt_succ_of_le hk.le⟩ :=
    agree_of_pathFiltration_eq hk.le hH ⟨k, Nat.lt_succ_of_le hk.le⟩ le_rfl
  have hStepPos : 0 < fullThreeBandTrans spec k (ω ⟨k, Nat.lt_succ_of_le hk.le⟩)
      (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) := by
    rw [← hAtK]
    by_contra hLe
    have h0 : fullThreeBandTrans spec k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩)
        (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) = 0 :=
      le_antisymm (not_lt.mp hLe) ((fullThreeBandKernel spec).nonneg k _ _)
    have hProd0 : (∏ i : Fin N, fullThreeBandTrans spec i.1 (ω' i.castSucc) (ω' i.succ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨k, hk⟩ : Fin N)) h0
    have hProbPos : 0 < (if ω' 0 = initFullState n L_idx then (1 : ℝ) else 0) *
        ∏ i : Fin N, fullThreeBandTrans spec i.1 (ω' i.castSucc) (ω' i.succ) := hPos
    rw [hProd0, mul_zero] at hProbPos; exact lt_irrefl 0 hProbPos
  set st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
  set st' := ω' ⟨k + 1, Nat.succ_lt_succ hk⟩
  have hEx : ∃ w ∈ st.openSet, ∃ (v : L_idx → Bool) (t : (Fin n × Fin n) → Bool),
      st' = stepFromCoins spec.linePts st w v t := by
    by_contra hNo; push Not at hNo
    have hZero : fullThreeBandTrans spec k st st' = 0 := by
      unfold fullThreeBandTrans
      rw [if_neg (by simp [hNotAb])]
      refine Finset.sum_eq_zero fun c hc => ?_
      refine mul_eq_zero_of_right _ ?_
      dsimp only
      rw [if_neg (hNonempty c hc)]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w hw => ?_)
      have hwO : w ∈ st.openSet := (Finset.mem_inter.mp hw).1
      refine Finset.sum_eq_zero fun v _ => mul_eq_zero_of_right _ ?_
      refine Finset.sum_eq_zero fun t _ => mul_eq_zero_of_right _ ?_
      exact if_neg (hNo w hwO v t)
    linarith only [hStepPos, hZero]
  rcases hEx with ⟨w, hwO, v, t, hEq⟩
  intro x hx
  rw [hEq] at hx
  unfold stepFromCoins at hx
  rcases Finset.mem_insert.mp hx with rfl | hxPl
  · exact Finset.mem_union_right _ hwO
  · exact Finset.mem_union_left _ hxPl

/-- **EXACT WEIGHTED OPEN-COUNT ONE-STEP DRIFT (`m = 1`, `δ_B3` ON LHS)**:
    Specializes `ConcreteGloRSFinal.fullThreeBandKernel_oneStep_openTuple_drift_gen` to `m = 1`
    and sums over `v ∈ st.openSet ∩ A` (keeping `∑ wt(v) * δ_B3(v)` EXACTLY on the LHS!). -/
theorem fullThreeBandKernel_oneStep_weightedOpen_drift_exact
    {n N k R0 M_dir RB2 : ℕ} (hR0RB2 : R0 ≤ RB2) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hn : 0 < n)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (hASub : A ⊆ paperRefinedCellPts hn R0 M_dir c)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hALive : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ A,
      v ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).livePts k)
    (hB2Le : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ A,
      band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
        (ω ⟨k, Nat.lt_succ_of_le hk.le⟩) v ≤
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k)
    (hThinLe1 : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ A,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k -
        band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
          (ω ⟨k, Nat.lt_succ_of_le hk.le⟩) v +
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub k v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {Q_min R1_max H_sl_max P_thin_max : ℝ}
    (hQPos : 0 < Q_min) (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max)
    (hQGe : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      Q_min ≤ (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card : ℝ))
    (hR1Le : ∀ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c.band1Band d) ≤ R1_max)
    (hSlLe : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ A,
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st v + band3DelProb spec k st v ≤ H_sl_max ∧
      pThinOfState spec k st v ≤ P_thin_max)
    (σ : Band1StateSig R0) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n k d.1 (c.band1Band d)
    let barAlphaRate : ℝ :=
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c * (Real.log (n : ℝ) / (n : ℝ))
    let deltaB3 : (Fin n × Fin n) → ℝ := fun v =>
      band3DelProb spec k st v -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))
    let D1 : ℕ := Fintype.card (PaperBand1DirIdx R0) + 1
    let pairCap1 : ℝ := 2 / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
    |μ.condExp ℱ k (fun ω' =>
        weightedStateOpenCount wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ -
        weightedStateOpenCount wt st A σ) ω -
      ((metzlerOp rC (weightedStateOpenCount wt st A) σ - weightedStateOpenCount wt st A σ) -
       (spec.hLowMax k + barAlphaRate) * weightedStateOpenCount wt st A σ -
       ∑ v ∈ stateLabeledOpenSet st A σ, wt v * deltaB3 v)| ≤
      ((st.openSet ∩ A).card : ℝ) * (H_sl_max * P_thin_max + 2 * ((D1 : ℝ) ^ 3) * pairCap1) := by
  intro spec μ ℱ st rC barAlphaRate deltaB3 D1 pairCap1
  have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb k hk.le
  have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 k hk.le
  let ind1 : (Fin n × Fin n) → FullProcessState n (PaperBand1LineIdx n R0) → (Fin 1 × PaperBand1DirIdx R0 → Bool) → ℝ :=
    fun v s τ => if ∀ i : Fin 1, v ∈ s.openSet ∧ ∀ d, siteStateSig s v d = τ (i, d) then 1 else 0
  let liftSig : Band1StateSig R0 → (Fin 1 × PaperBand1DirIdx R0 → Bool) := fun τ id => τ id.2
  have hCountEq : ∀ (s : FullProcessState n (PaperBand1LineIdx n R0)) (τ : Band1StateSig R0),
      weightedStateOpenCount wt s A τ = ∑ v ∈ A, wt v * ind1 v s (liftSig τ) := fun s τ => by
    unfold weightedStateOpenCount stateLabeledOpenSet
    have hSub : (s.openSet ∩ A).filter (fun v => siteStateSig s v = τ) =
        A.filter (fun v => v ∈ s.openSet ∧ siteStateSig s v = τ) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
    rw [hSub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [ind1, liftSig]
    have hIff : (v ∈ s.openSet ∧ siteStateSig s v = τ) ↔
        (∀ _i : Fin 1, v ∈ s.openSet ∧ ∀ d, siteStateSig s v d = τ d) := by
      constructor
      · rintro ⟨hO, hS⟩ _; exact ⟨hO, fun d => congrFun hS d⟩
      · intro h; exact ⟨(h 0).1, funext fun d => (h 0).2 d⟩
    by_cases hv : v ∈ s.openSet ∧ siteStateSig s v = τ
    · rw [if_pos hv, if_pos (hIff.mp hv), mul_one]
    · rw [if_neg hv, if_neg (mt hIff.mpr hv), mul_zero]
  have hCountOpen : ∀ (τ : Band1StateSig R0),
      weightedStateOpenCount wt st A τ = ∑ v ∈ st.openSet ∩ A, wt v * ind1 v st (liftSig τ) := fun τ => by
    rw [hCountEq st τ]
    symm
    refine Finset.sum_subset Finset.inter_subset_right fun v hvA hvNot => ?_
    have hvNotO : v ∉ st.openSet := fun hO => hvNot (Finset.mem_inter.mpr ⟨hO, hvA⟩)
    have h0 : ind1 v st (liftSig τ) = 0 := by dsimp only [ind1]; exact if_neg fun h => hvNotO (h 0).1
    rw [h0, mul_zero]
  -- Conditional expectation splits over `v ∈ st.openSet ∩ A` (non-open sites stay `0`!)
  have hCondSplit : μ.condExp ℱ k (fun ω' =>
        weightedStateOpenCount wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ -
        weightedStateOpenCount wt st A σ) ω =
      ∑ v ∈ st.openSet ∩ A, wt v *
        μ.condExp ℱ k (fun ω' => ind1 v (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (liftSig σ) - ind1 v st (liftSig σ)) ω := by
    have hFn : (fun (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) =>
          weightedStateOpenCount wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ - weightedStateOpenCount wt st A σ) =
        fun ω' => ∑ v ∈ A, wt v * (ind1 v (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (liftSig σ) - ind1 v st (liftSig σ)) := by
      funext ω'
      rw [hCountEq _ σ, hCountEq _ σ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hFn, condExp_finset_sum_drift]
    have hPull : ∀ v ∈ A, μ.condExp ℱ k (fun ω' => wt v * (ind1 v (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (liftSig σ) - ind1 v st (liftSig σ))) ω =
        wt v * μ.condExp ℱ k (fun ω' => ind1 v (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (liftSig σ) - ind1 v st (liftSig σ)) ω :=
      fun v _ => μ.condExp_const_mul ℱ k (wt v) _ ω
    rw [Finset.sum_congr rfl hPull]
    symm
    refine Finset.sum_subset Finset.inter_subset_right fun v hvA hvNot => ?_
    have hvNotO : v ∉ st.openSet := fun hO => hvNot (Finset.mem_inter.mpr ⟨hO, hvA⟩)
    have hZ : μ.condExp ℱ k (fun ω' => ind1 v (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (liftSig σ) - ind1 v st (liftSig σ)) ω = 0 := by
      refine condExp_zero_of_fiber_zero μ ℱ k _ ω fun ω' hH hPos' => ?_
      have hSub := step_openSet_subset_of_fiber_pos spec hk ω ω' hH hPos'
      have hvNot1 : v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet := fun h => hvNotO (hSub h)
      dsimp only [ind1]
      rw [if_neg (fun h => hvNot1 (h 0).1), if_neg (fun h => hvNotO (h 0).1), sub_self]
    rw [hZ, mul_zero]
  -- Metzler operator splits over `v ∈ st.openSet ∩ A`!
  let rVec1 : Fin 1 × PaperBand1DirIdx R0 → ℝ := fun id => rC id.2
  have hMetSplit : metzlerOp rC (weightedStateOpenCount wt st A) σ - weightedStateOpenCount wt st A σ =
      ∑ v ∈ st.openSet ∩ A, wt v * (metzlerOp rVec1 (ind1 v st) (liftSig σ) - ind1 v st (liftSig σ)) := by
    have hFun : weightedStateOpenCount wt st A = fun τ => ∑ v ∈ st.openSet ∩ A, wt v * ind1 v st (liftSig τ) :=
      funext hCountOpen
    rw [hFun, metzlerOp_finset_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [metzlerOp_smul, ← mul_sub]
    refine congrArg (wt v * ·) ?_
    rw [metzlerOp_sub_id_eq, metzlerOp_sub_id_eq, Fintype.sum_prod_type, Fin.sum_univ_one]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hUpd : liftSig (Function.update σ d false) = Function.update (liftSig σ) (0, d) false := by
      funext ⟨i, d'⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi; dsimp only [liftSig]
      by_cases hd : d' = d <;> simp [hd]
    rw [hUpd]
  -- Hazard term splits over `v ∈ st.openSet ∩ A`!
  have hHazSplit :
      (spec.hLowMax k + barAlphaRate) * weightedStateOpenCount wt st A σ +
        ∑ v ∈ stateLabeledOpenSet st A σ, wt v * deltaB3 v =
      ∑ v ∈ st.openSet ∩ A, wt v * (ind1 v st (liftSig σ) *
        (band2DelProb spec k st v + band3DelProb spec k st v + pThinOfState spec k st v)) := by
    rw [hCountOpen σ, Finset.mul_sum]
    have hD3 : (∑ v ∈ stateLabeledOpenSet st A σ, wt v * deltaB3 v) =
        ∑ v ∈ st.openSet ∩ A, wt v * (ind1 v st (liftSig σ) * deltaB3 v) := by
      unfold stateLabeledOpenSet
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvO : v ∈ st.openSet := (Finset.mem_inter.mp hv).1
      dsimp only [ind1, liftSig]
      by_cases hS : siteStateSig st v = σ
      · rw [if_pos hS, if_pos (fun _ => ⟨hvO, fun d => congrFun hS d⟩), one_mul]
      · rw [if_neg hS, if_neg (fun h => hS (funext fun d => (h 0).2 d)), zero_mul, mul_zero]
    rw [hD3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvO : v ∈ st.openSet := (Finset.mem_inter.mp hv).1
    have hvC : v ∈ paperRefinedCellPts hn R0 M_dir c := hASub (Finset.mem_inter.mp hv).2
    have hHaz := concretePaperSpecFull_siteHaz_eq_barAlpha_add_deltaB3 hn k st c hvO hvC
      (hALive v hv) (hB2Le v hv) (hThinLe1 v hv)
    dsimp only at hHaz
    rw [hHaz]; ring
  rw [hCondSplit, hMetSplit, sub_sub, hHazSplit, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hFact : (∑ v ∈ st.openSet ∩ A,
        (wt v * μ.condExp ℱ k (fun ω' => ind1 v (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (liftSig σ) - ind1 v st (liftSig σ)) ω -
         (wt v * (metzlerOp rVec1 (ind1 v st) (liftSig σ) - ind1 v st (liftSig σ)) -
          wt v * (ind1 v st (liftSig σ) * (band2DelProb spec k st v + band3DelProb spec k st v + pThinOfState spec k st v))))) =
      ∑ v ∈ st.openSet ∩ A, wt v *
        (μ.condExp ℱ k (fun ω' => ind1 v (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (liftSig σ) - ind1 v st (liftSig σ)) ω -
         ((metzlerOp rVec1 (ind1 v st) (liftSig σ) - ind1 v st (liftSig σ)) -
          ind1 v st (liftSig σ) * ∑ _i : Fin 1, (band2DelProb spec k st v + band3DelProb spec k st v + pThinOfState spec k st v))) := by
    refine Finset.sum_congr rfl fun v _ => by simp only [Fin.sum_univ_one]; ring
  rw [hFact]
  calc |∑ v ∈ st.openSet ∩ A, _|
      ≤ ∑ v ∈ st.openSet ∩ A, |wt v * _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ st.openSet ∩ A, (H_sl_max * P_thin_max + 2 * ((D1 : ℝ) ^ 3) * pairCap1) := by
        refine Finset.sum_le_sum fun v hv => ?_
        rw [abs_mul]
        have hvO : v ∈ st.openSet := (Finset.mem_inter.mp hv).1
        have hvC : v ∈ paperRefinedCellPts hn R0 M_dir c := hASub (Finset.mem_inter.mp hv).2
        have hSingle := fullThreeBandKernel_oneStep_openTuple_drift_gen (m := 1) hR0RB2 hk spec
          (fun _ => rfl) rfl (fun _ => v) (fun i j _ => Subsingleton.elim i j)
          (fun i j hij => absurd (Subsingleton.elim i j) hij) rVec1
          (fun ⟨_, d⟩ => concretePaperSpecFull_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 k c hvC d)
          ω hProb hNotAb hNonempty (fun _ => hvO)
          (fun _ d => band23KillerSet_inter_band1Line_subset_singleton hn R0 M_dir RB2 hR0RB2 C0 uMax eta1 st
            hInv1 hInvSt (band1LineOfPtDir d v) hvO (mem_latticeLinePts_band1LineOfPtDir d v))
          hSlackAll hQPos le_rfl le_rfl le_rfl hR1NN hHslNN hPthinNN hQGe
          (fun i j hij => absurd (Subsingleton.elim i j) hij)
          (fun i j hij => absurd (Subsingleton.elim i j) hij)
          (fun i j hij => absurd (Subsingleton.elim i j) hij)
          (fun _ d => by
            rw [concretePaperSpecFull_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 k c hvC d]
            exact hR1Le d)
          (fun _ => hSlLe v hv) (liftSig σ)
        have hD1Eq : max (1 : ℝ) ((1 * Fintype.card (PaperBand1DirIdx R0) + 1 : ℕ) : ℝ) = (D1 : ℝ) := by
          dsimp only [D1]; rw [one_mul]; exact max_eq_right (by exact_mod_cast (by omega : 1 ≤ Fintype.card (PaperBand1DirIdx R0) + 1))
        dsimp only at hSingle
        rw [hD1Eq] at hSingle
        simp only [Nat.cast_one] at hSingle
        have hSimp : (1 : ℝ) * (H_sl_max * P_thin_max) + 2 * ((D1 : ℝ) ^ 3) *
            (0 + (2 + 0 + 0) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2) =
            H_sl_max * P_thin_max + 2 * ((D1 : ℝ) ^ 3) * pairCap1 := by
          dsimp only [pairCap1]; ring
        rw [hSimp] at hSingle
        exact le_trans (mul_le_mul_of_nonneg_right (hwt v) (abs_nonneg _)) (by rw [one_mul]; exact hSingle)
    _ = ((st.openSet ∩ A).card : ℝ) * (H_sl_max * P_thin_max + 2 * ((D1 : ℝ) ^ 3) * pairCap1) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-! ### 3. Exact Weighted Open-Open-Open (`egloROpenWt`) & Placed-Open-Open (`egloSOpenWt`) Drifts -/

/-- Coordinate-2 weighted open-open Band-3 sum rooted at `w`:
    `∑ v ∈ V_k^{(σ₃)}(B₃), wt v * band3CollinearPairs RB2 v (V_k^{(σ₁)}(C₁)) {w}`! -/
noncomputable def egloCoord2OpenWt {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (wt : (Fin n × Fin n) → ℝ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ₁ σ₃ : Band1StateSig R0) (w : Fin n × Fin n) : ℝ :=
  ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
    wt v * (band3CollinearPairs RB2 v
      (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁) {w} : ℝ)

/-- Coordinate-1 weighted open-open Band-3 sum rooted at `p`:
    `∑ v ∈ V_k^{(σ₃)}(B₃), wt v * band3CollinearPairs RB2 v {p} (V_k^{(σ₂)}(C₂))`! -/
noncomputable def egloCoord1OpenWt {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (wt : (Fin n × Fin n) → ℝ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ₂ σ₃ : Band1StateSig R0) (p : Fin n × Fin n) : ℝ :=
  ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
    wt v * (band3CollinearPairs RB2 v {p}
      (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)

/-- Coordinate-2 weighted placed-open Band-3 sum rooted at `w`:
    `∑ v ∈ V_k^{(σ₃)}(B₃), wt v * band3CollinearPairs RB2 v (st.placed ∩ C₁) {w}`! -/
noncomputable def egloCoord2PlacedWt {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (wt : (Fin n × Fin n) → ℝ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ₃ : Band1StateSig R0) (w : Fin n × Fin n) : ℝ :=
  ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
    wt v * (band3CollinearPairs RB2 v (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁) {w} : ℝ)

set_option maxHeartbeats 800000 in
/-- **EXACT WEIGHTED `egloROpenWt` ONE-STEP DRIFT (`R_k` AND `R̂_k`)**:
    Summing `fullThreeBandKernel_oneStep_openTriple_drift` over currently open Band-3 triples
    `(p, w, v) ∈ (V_k(C₁) × V_k(C₂) × V_k(B₃)) ∩ band3TripleFinset`, keeps all three
    `δ_B3` sums on the LHS so they cancel against `egloTR` / `egloTRHat`! -/
theorem fullThreeBandKernel_oneStep_egloROpenWt_drift
    {n N k R0 M_dir RB2 : ℕ} {m : ℕ} (hR0RB2 : R0 ≤ RB2) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hn : 0 < n) (hm : 0 < m)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hLiveAll : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      (v ∈ paperRefinedCellPts hn R0 M_dir c₁ ∨ v ∈ paperRefinedCellPts hn R0 M_dir c₂ ∨
       v ∈ microSubCellPts hn R0 M_dir hm B₃) →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      v ∈ spec.livePts k ∧
      band2DelProb spec k st v ≤ spec.hLowMax k ∧
      (spec.hLowMax k - band2DelProb spec k st v) + spec.pSub k v ≤ 1)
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
    (hQGe : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      Q_min ≤ (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card : ℝ))
    (hColHit : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet →
      v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet → u ≠ v →
      RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c')
        (st.openSet ∩ primLinePts u v) ≤ p_col_max)
    (hM4 : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet →
      v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet → u ≠ v →
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      ((allFourCycleMidpoints R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc)
    (hCone : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet →
      v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet → u ≠ v →
      RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      ∀ d : PaperBand1DirIdx R0,
        let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
        let l := band1LineOfPtDir d u
        (((st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept) ∩
          geometricBlocked st.placed v).card : ℝ) ≤ 1 + M_cone)
    (hR1Le : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1_max)
    (hSlLe : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st u + band3DelProb spec k st u ≤ H_sl_max ∧
      pThinOfState spec k st u ≤ P_thin_max)
    (σ : Fin 3 × PaperBand1DirIdx R0 → Bool) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let rVec := prod3Rates M_dir n k c₁ c₂ B₃.cell
    let Δcell : PaperRefinedCell R0 → ℝ := fun c =>
      spec.hLowMax k +
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c * (Real.log (n : ℝ) / (n : ℝ))
    let deltaB3 : (Fin n × Fin n) → ℝ := fun u =>
      band3DelProb spec k st u -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k u * (Real.log (n : ℝ) / (n : ℝ))
    let σ₁ : Band1StateSig R0 := fun d => σ (0, d)
    let σ₂ : Band1StateSig R0 := fun d => σ (1, d)
    let σ₃ : Band1StateSig R0 := fun d => σ (2, d)
    let openTripCard : ℝ :=
      ∑ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
        (band3CollinearPairs RB2 v
          (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁)
          (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
    let D3 : ℕ := 3 * Fintype.card (PaperBand1DirIdx R0) + 3
    let pairCap : ℝ :=
      p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
    |μ.condExp ℱ k (fun ω' =>
        egloROpenWt hn R0 M_dir RB2 hm wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ -
        egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) ω -
      ((metzlerOp rVec (egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃) σ -
          egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) -
       (Δcell c₁ + Δcell c₂ + Δcell B₃.cell) * egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ -
       ((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
           wt v * deltaB3 v *
             (band3CollinearPairs RB2 v
               (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
               (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)) +
        (∑ w ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂,
           deltaB3 w * egloCoord2OpenWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₁ σ₃ w) +
        (∑ p ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁,
           deltaB3 p * egloCoord1OpenWt hn R0 M_dir RB2 hm wt st c₂ B₃ σ₂ σ₃ p)))| ≤
      openTripCard * (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap) := by
  intro spec μ ℱ st rVec Δcell deltaB3 σ₁ σ₂ σ₃ openTripCard D3 pairCap
  set C₁ := paperRefinedCellPts hn R0 M_dir c₁
  set C₂ := paperRefinedCellPts hn R0 M_dir c₂
  set B := microSubCellPts hn R0 M_dir hm B₃
  set T_all := band3TripleFinset RB2 C₁ C₂ B
  set T_open := T_all.filter fun t => t.1 ∈ st.openSet ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet
  let ind3 : ((Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n)) →
      FullProcessState n (PaperBand1LineIdx n R0) → (Fin 3 × PaperBand1DirIdx R0 → Bool) → ℝ :=
    fun t s τ =>
      if ∀ i : Fin 3, (![t.1, t.2.1, t.2.2] i) ∈ s.openSet ∧
          ∀ d, siteStateSig s (![t.1, t.2.1, t.2.2] i) d = τ (i, d) then 1 else 0
  have hROpenEq : ∀ τ, egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ τ =
      ∑ t ∈ T_open, wt t.2.2 * ind3 t st τ := fun τ => by
    rw [egloROpenWt_eq_sum_triples]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t htAll htNot => ?_
    have h0 : ind3 t st τ = 0 := by
      dsimp only [ind3]; refine if_neg fun h => htNot (Finset.mem_filter.mpr ⟨htAll, (h 0).1, (h 1).1, (h 2).1⟩)
    rw [h0, mul_zero]
  -- Split `condExp` over `T_open`!
  have hCondSplit : μ.condExp ℱ k (fun ω' =>
        egloROpenWt hn R0 M_dir RB2 hm wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ -
        egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) ω =
      ∑ t ∈ T_open, wt t.2.2 *
        μ.condExp ℱ k (fun ω' => ind3 t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - ind3 t st σ) ω := by
    have hFn : (fun (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) =>
          egloROpenWt hn R0 M_dir RB2 hm wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ -
          egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) =
        fun ω' => ∑ t ∈ T_all, wt t.2.2 * (ind3 t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - ind3 t st σ) := by
      funext ω'
      rw [egloROpenWt_eq_sum_triples, egloROpenWt_eq_sum_triples, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hFn, condExp_finset_sum_drift]
    have hPull : ∀ t ∈ T_all, μ.condExp ℱ k (fun ω' => wt t.2.2 * (ind3 t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - ind3 t st σ)) ω =
        wt t.2.2 * μ.condExp ℱ k (fun ω' => ind3 t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - ind3 t st σ) ω :=
      fun t _ => μ.condExp_const_mul ℱ k (wt t.2.2) _ ω
    rw [Finset.sum_congr rfl hPull]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t htAll htNot => ?_
    have hNotO : ¬ (t.1 ∈ st.openSet ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet) :=
      fun h => htNot (Finset.mem_filter.mpr ⟨htAll, h⟩)
    have hZ : μ.condExp ℱ k (fun ω' => ind3 t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - ind3 t st σ) ω = 0 := by
      refine condExp_zero_of_fiber_zero μ ℱ k _ ω fun ω' hH hPos' => ?_
      have hSub := step_openSet_subset_of_fiber_pos spec hk ω ω' hH hPos'
      dsimp only [ind3]
      rw [if_neg (fun h => hNotO ⟨hSub (h 0).1, hSub (h 1).1, hSub (h 2).1⟩),
          if_neg (fun h => hNotO ⟨(h 0).1, (h 1).1, (h 2).1⟩), sub_self]
    rw [hZ, mul_zero]
  -- Split `metzlerOp` over `T_open`!
  have hMetSplit : metzlerOp rVec (egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃) σ -
        egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ =
      ∑ t ∈ T_open, wt t.2.2 * (metzlerOp rVec (ind3 t st) σ - ind3 t st σ) := by
    have hFun : egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ = fun τ => ∑ t ∈ T_open, wt t.2.2 * ind3 t st τ :=
      funext hROpenEq
    rw [hFun, metzlerOp_finset_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => by rw [metzlerOp_smul, ← mul_sub]
  -- Exact triple hazard sum decomposition over `T_open`!
  have hHazSplit :
      (Δcell c₁ + Δcell c₂ + Δcell B₃.cell) * egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ +
      ((∑ v ∈ stateLabeledOpenSet st B σ₃,
          wt v * deltaB3 v *
            (band3CollinearPairs RB2 v (stateLabeledOpenSet st C₁ σ₁) (stateLabeledOpenSet st C₂ σ₂) : ℝ)) +
       (∑ w ∈ stateLabeledOpenSet st C₂ σ₂,
          deltaB3 w * egloCoord2OpenWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₁ σ₃ w) +
       (∑ p ∈ stateLabeledOpenSet st C₁ σ₁,
          deltaB3 p * egloCoord1OpenWt hn R0 M_dir RB2 hm wt st c₂ B₃ σ₂ σ₃ p)) =
      ∑ t ∈ T_open, wt t.2.2 * (ind3 t st σ *
        ∑ i : Fin 3, (band2DelProb spec k st (![t.1, t.2.1, t.2.2] i) +
          band3DelProb spec k st (![t.1, t.2.1, t.2.2] i) + pThinOfState spec k st (![t.1, t.2.1, t.2.2] i))) := by
    -- Rewrite each of the 3 `deltaB3` sums as a sum over `t ∈ T_open`!
    have hCoordSum : ∀ (g : (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n) → ℝ),
        (∑ t ∈ T_open, g t * ind3 t st σ) =
        ∑ p ∈ stateLabeledOpenSet st C₁ σ₁, ∑ w ∈ stateLabeledOpenSet st C₂ σ₂,
          ∑ v ∈ stateLabeledOpenSet st B σ₃,
            if v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
               RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))
            then g (p, w, v) else 0 := by
      intro g
      have hSubAll : (∑ t ∈ T_open, g t * ind3 t st σ) = ∑ t ∈ T_all, g t * ind3 t st σ := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun t htAll htNot => ?_
        have h0 : ind3 t st σ = 0 := by
          dsimp only [ind3]; exact if_neg fun h => htNot (Finset.mem_filter.mpr ⟨htAll, (h 0).1, (h 1).1, (h 2).1⟩)
        rw [h0, mul_zero]
      rw [hSubAll]
      unfold T_all band3TripleFinset
      rw [Finset.sum_filter, Finset.sum_product]
      have hSub1 : stateLabeledOpenSet st C₁ σ₁ ⊆ C₁ := fun p hp => (Finset.mem_inter.mp (Finset.mem_filter.mp hp).1).2
      have hSub2 : stateLabeledOpenSet st C₂ σ₂ ⊆ C₂ := fun w hw => (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).2
      have hSub3 : stateLabeledOpenSet st B σ₃ ⊆ B := fun v hv => (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2
      symm
      rw [← Finset.sum_subset hSub1]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.sum_product, ← Finset.sum_subset hSub2]
        · refine Finset.sum_congr rfl fun w hw => ?_
          rw [← Finset.sum_subset hSub3]
          · refine Finset.sum_congr rfl fun v hv => ?_
            have hInd1 : ind3 (p, w, v) st σ = 1 := by
              dsimp only [ind3]
              refine if_pos fun i => ?_
              fin_cases i
              · exact ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hp).1).1, fun d => congrFun (Finset.mem_filter.mp hp).2 d⟩
              · exact ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).1, fun d => congrFun (Finset.mem_filter.mp hw).2 d⟩
              · exact ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1, fun d => congrFun (Finset.mem_filter.mp hv).2 d⟩
            rw [hInd1, mul_one]
          · intro v hvB hvNot
            have hInd0 : ind3 (p, w, v) st σ = 0 := by
              dsimp only [ind3]
              exact if_neg fun h => hvNot (Finset.mem_filter.mpr
                ⟨Finset.mem_inter.mpr ⟨(h 2).1, hvB⟩, funext fun d => (h 2).2 d⟩)
            rw [hInd0, mul_zero, ite_self]
        · intro w hwC2 hwNot
          refine Finset.sum_eq_zero fun v _ => ?_
          have hInd0 : ind3 (p, w, v) st σ = 0 := by
            dsimp only [ind3]
            exact if_neg fun h => hwNot (Finset.mem_filter.mpr
              ⟨Finset.mem_inter.mpr ⟨(h 1).1, hwC2⟩, funext fun d => (h 1).2 d⟩)
          rw [hInd0, mul_zero, ite_self]
      · intro p hpC1 hpNot
        rw [Finset.sum_product]
        refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun v _ => ?_
        have hInd0 : ind3 (p, w, v) st σ = 0 := by
          dsimp only [ind3]
          exact if_neg fun h => hpNot (Finset.mem_filter.mpr
            ⟨Finset.mem_inter.mpr ⟨(h 0).1, hpC1⟩, funext fun d => (h 0).2 d⟩)
        rw [hInd0, mul_zero, ite_self]
    have hD3Eq : (∑ v ∈ stateLabeledOpenSet st B σ₃, wt v * deltaB3 v *
          (band3CollinearPairs RB2 v (stateLabeledOpenSet st C₁ σ₁) (stateLabeledOpenSet st C₂ σ₂) : ℝ)) =
        ∑ t ∈ T_open, (wt t.2.2 * deltaB3 t.2.2) * ind3 t st σ := by
      rw [hCoordSum (fun t => wt t.2.2 * deltaB3 t.2.2)]
      rw [Finset.sum_comm]
      have hSw : ∀ w ∈ stateLabeledOpenSet st C₂ σ₂,
          (∑ p ∈ stateLabeledOpenSet st C₁ σ₁, ∑ v ∈ stateLabeledOpenSet st B σ₃,
            if v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
               RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))
            then wt v * deltaB3 v else 0) =
          ∑ v ∈ stateLabeledOpenSet st B σ₃, ∑ p ∈ stateLabeledOpenSet st C₁ σ₁,
            if v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
               RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))
            then wt v * deltaB3 v else 0 := fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hSw, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold band3CollinearPairs
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    have hD2Eq : (∑ w ∈ stateLabeledOpenSet st C₂ σ₂,
          deltaB3 w * egloCoord2OpenWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₁ σ₃ w) =
        ∑ t ∈ T_open, (wt t.2.2 * deltaB3 t.2.1) * ind3 t st σ := by
      rw [hCoordSum (fun t => wt t.2.2 * deltaB3 t.2.1), Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      unfold egloCoord2OpenWt band3CollinearPairs
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun p _ => by
        rw [Finset.sum_singleton]; split_ifs <;> ring
    have hD1Eq : (∑ p ∈ stateLabeledOpenSet st C₁ σ₁,
          deltaB3 p * egloCoord1OpenWt hn R0 M_dir RB2 hm wt st c₂ B₃ σ₂ σ₃ p) =
        ∑ t ∈ T_open, (wt t.2.2 * deltaB3 t.1) * ind3 t st σ := by
      rw [hCoordSum (fun t => wt t.2.2 * deltaB3 t.1)]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold egloCoord1OpenWt band3CollinearPairs
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_product,
          Finset.sum_singleton]
      refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
    rw [hROpenEq σ, Finset.mul_sum, hD3Eq, hD2Eq, hD1Eq, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases Finset.mem_filter.mp ht with ⟨htAll, hpO, hwO, hvO⟩
    have htProd := (Finset.mem_filter.mp htAll).1
    have hpC1 : t.1 ∈ C₁ := (Finset.mem_product.mp htProd).1
    have hwC2 : t.2.1 ∈ C₂ := (Finset.mem_product.mp (Finset.mem_product.mp htProd).2).1
    have hvB : t.2.2 ∈ B := (Finset.mem_product.mp (Finset.mem_product.mp htProd).2).2
    have hvC3 : t.2.2 ∈ paperRefinedCellPts hn R0 M_dir B₃.cell := microSubCellPts_subset_cell hn R0 M_dir hm B₃ hvB
    have hL1 := hLiveAll t.1 hpO (Or.inl hpC1)
    have hL2 := hLiveAll t.2.1 hwO (Or.inr (Or.inl hwC2))
    have hL3 := hLiveAll t.2.2 hvO (Or.inr (Or.inr hvB))
    have hH1 := concretePaperSpecFull_siteHaz_eq_barAlpha_add_deltaB3 hn k st c₁ hpO hpC1 hL1.1 hL1.2.1 hL1.2.2
    have hH2 := concretePaperSpecFull_siteHaz_eq_barAlpha_add_deltaB3 hn k st c₂ hwO hwC2 hL2.1 hL2.2.1 hL2.2.2
    have hH3 := concretePaperSpecFull_siteHaz_eq_barAlpha_add_deltaB3 hn k st B₃.cell hvO hvC3 hL3.1 hL3.2.1 hL3.2.2
    dsimp only at hH1 hH2 hH3
    rw [Fin.sum_univ_three]
    change _ = wt t.2.2 * (ind3 t st σ *
      ((band2DelProb spec k st t.1 + band3DelProb spec k st t.1 + pThinOfState spec k st t.1) +
       (band2DelProb spec k st t.2.1 + band3DelProb spec k st t.2.1 + pThinOfState spec k st t.2.1) +
       (band2DelProb spec k st t.2.2 + band3DelProb spec k st t.2.2 + pThinOfState spec k st t.2.2)))
    rw [hH1, hH2, hH3]; dsimp only [Δcell, deltaB3]; ring
  -- Card of `T_open` equals `openTripCard`!
  have hCardTOpen : (T_open.card : ℝ) = openTripCard := by
    have hNat : T_open.card = ∑ v ∈ st.openSet ∩ B,
        band3CollinearPairs RB2 v (st.openSet ∩ C₁) (st.openSet ∩ C₂) := by
      have hEq : T_open = band3TripleFinset RB2 (st.openSet ∩ C₁) (st.openSet ∩ C₂) (st.openSet ∩ B) := by
        ext ⟨p, w, v⟩
        simp only [T_open, T_all, band3TripleFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
        tauto
      rw [hEq]
      unfold band3TripleFinset band3CollinearPairs
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      simp_rw [Finset.sum_product]
      rw [Finset.sum_comm]
      have hSw : ∀ w ∈ st.openSet ∩ C₂,
          (∑ p ∈ st.openSet ∩ C₁, ∑ v ∈ st.openSet ∩ B,
            if v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
               RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ))) then 1 else 0) =
          ∑ v ∈ st.openSet ∩ B, ∑ p ∈ st.openSet ∩ C₁,
            if v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
               RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ))) then 1 else 0 :=
        fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hSw, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
    rw [hNat, Nat.cast_sum]
  rw [hCondSplit, hMetSplit, sub_sub, hHazSplit, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hFact : (∑ t ∈ T_open,
        (wt t.2.2 * μ.condExp ℱ k (fun ω' => ind3 t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - ind3 t st σ) ω -
         (wt t.2.2 * (metzlerOp rVec (ind3 t st) σ - ind3 t st σ) -
          wt t.2.2 * (ind3 t st σ * ∑ i : Fin 3, (band2DelProb spec k st (![t.1, t.2.1, t.2.2] i) +
            band3DelProb spec k st (![t.1, t.2.1, t.2.2] i) + pThinOfState spec k st (![t.1, t.2.1, t.2.2] i)))))) =
      ∑ t ∈ T_open, wt t.2.2 *
        (μ.condExp ℱ k (fun ω' => ind3 t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - ind3 t st σ) ω -
         ((metzlerOp rVec (ind3 t st) σ - ind3 t st σ) -
          ind3 t st σ * ∑ i : Fin 3, (band2DelProb spec k st (![t.1, t.2.1, t.2.2] i) +
            band3DelProb spec k st (![t.1, t.2.1, t.2.2] i) + pThinOfState spec k st (![t.1, t.2.1, t.2.2] i)))) :=
    Finset.sum_congr rfl fun t _ => by ring
  rw [hFact]
  calc |∑ t ∈ T_open, _|
      ≤ ∑ t ∈ T_open, |wt t.2.2 * _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ T_open, (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap) := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [abs_mul]
        rcases Finset.mem_filter.mp ht with ⟨htAll, hpO, hwO, hvO⟩
        rcases Finset.mem_filter.mp htAll with ⟨htProd, hvp, hvw, hpw, hCol, hB3⟩
        have hpC1 : t.1 ∈ C₁ := (Finset.mem_product.mp htProd).1
        have hwC2 : t.2.1 ∈ C₂ := (Finset.mem_product.mp (Finset.mem_product.mp htProd).2).1
        have hvB : t.2.2 ∈ B := (Finset.mem_product.mp (Finset.mem_product.mp htProd).2).2
        have hvC3 : t.2.2 ∈ paperRefinedCellPts hn R0 M_dir B₃.cell := microSubCellPts_subset_cell hn R0 M_dir hm B₃ hvB
        let u : Fin 3 → Fin n × Fin n := ![t.1, t.2.1, t.2.2]
        have huInj : Function.Injective u := fun i j hEq => by
          fin_cases i <;> fin_cases j <;> simp_all [u]
        have huB3 : ∀ i j : Fin 3, i ≠ j →
            RB2 < rInfVec (primVec (((u j).1.1 : ℤ) - ((u i).1.1 : ℤ), ((u j).2.1 : ℤ) - ((u i).2.1 : ℤ))) :=
          rInfVec_primVec_triple_all hvp hvw hpw hCol hB3
        have huOpen : ∀ i : Fin 3, u i ∈ st.openSet := fun i => by fin_cases i <;> assumption
        have hSingle := fullThreeBandKernel_oneStep_openTriple_drift hR0RB2 hk hn c₁ c₂ B₃.cell u
          ⟨hpC1, hwC2, hvC3⟩ huInj huB3 ω hProb hNotAb hNonempty huOpen hSlackAll
          hQPos hColNN hM4NN hMconeNN hR1NN hHslNN hPthinNN hQGe
          (fun i j hij => hColHit (u i) (u j) (huOpen i) (huOpen j) (fun h => hij (huInj h)) (huB3 i j hij))
          (fun i j hij => hM4 (u i) (u j) (huOpen i) (huOpen j) (fun h => hij (huInj h)))
          (fun i j hij d => hCone (u i) (u j) (huOpen i) (huOpen j) (fun h => hij (huInj h)) (huB3 i j hij) d)
          (fun i d => hR1Le _)
          (fun i => hSlLe (u i) (huOpen i)) σ
        exact le_trans (mul_le_mul_of_nonneg_right (hwt t.2.2) (abs_nonneg _)) (by rw [one_mul]; exact hSingle)
    _ = openTripCard * (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap) := by
        rw [Finset.sum_const, nsmul_eq_mul, hCardTOpen]

/-- Helper: if `(p, w, v)` is a Band-3 collinear triple with `p, w, v ∈ st.openSet` and
    `p ∈ band23KillerSet st w ∪ band23KillerSet st v`, then there exists `q' ∈ st.placed` such that
    `(q', w, v)` is a Band-3 collinear triple (on the SAME line `primLinePts w v`)! -/
lemma exists_placed_collinear_of_mem_band23KillerSet
    {n RB2 : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (hB2Col : ∀ a b c : Fin n × Fin n, spec.isBand2Triple a b c → Collinear (toZ a) (toZ b) (toZ c))
    {st : FullProcessState n L_idx}
    (hDisj : Disjoint st.openSet st.placed)
    {p w v : Fin n × Fin n}
    (hwO : w ∈ st.openSet) (hvO : v ∈ st.openSet)
    (hvp : v ≠ p) (hvw : v ≠ w) (hpw : p ≠ w)
    (hCol : Collinear (toZ v) (toZ p) (toZ w))
    (hB3 : RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ))))
    (hKill : p ∈ band23KillerSet spec st w ∨ p ∈ band23KillerSet spec st v) :
    ∃ q' ∈ st.placed, v ≠ q' ∧ q' ≠ w ∧ Collinear (toZ v) (toZ q') (toZ w) ∧
      RB2 < rInfVec (primVec ((q'.1.1 : ℤ) - (v.1.1 : ℤ), (q'.2.1 : ℤ) - (v.2.1 : ℤ))) := by
  have hColWV : ∀ {a b : Fin n × Fin n}, a ≠ b → Collinear (toZ a) (toZ b) (toZ w) → Collinear (toZ a) (toZ b) (toZ v) →
      ∀ (q' : Fin n × Fin n), Collinear (toZ a) (toZ b) (toZ q') → Collinear (toZ v) (toZ q') (toZ w) := by
    intro a b hab hW hV q' hQ
    unfold Collinear at hW hV hQ ⊢
    set a1 := (toZ a).1; set a2 := (toZ a).2
    set b1 := (toZ b).1; set b2 := (toZ b).2
    set w1 := (toZ w).1; set w2 := (toZ w).2
    set v1 := (toZ v).1; set v2 := (toZ v).2
    set q1 := (toZ q').1; set q2 := (toZ q').2
    have hNe : b1 - a1 ≠ 0 ∨ b2 - a2 ≠ 0 := by
      by_contra h0; push Not at h0; apply hab
      exact Prod.ext (Fin.ext (by dsimp only [a1, b1, Process.toZ] at h0; omega))
        (Fin.ext (by dsimp only [a2, b2, Process.toZ] at h0; omega))
    have eW : (b1 - a1) * (w2 - a2) - (b2 - a2) * (w1 - a1) = 0 := by linarith
    have eV : (b1 - a1) * (v2 - a2) - (b2 - a2) * (v1 - a1) = 0 := by linarith
    have eQ : (b1 - a1) * (q2 - a2) - (b2 - a2) * (q1 - a1) = 0 := by linarith
    have id1 : (b1 - a1) * ((q1 - v1) * (w2 - v2) - (q2 - v2) * (w1 - v1)) =
        (q1 - v1) * ((b1 - a1) * (w2 - a2) - (b2 - a2) * (w1 - a1)) -
        (w1 - v1) * ((b1 - a1) * (q2 - a2) - (b2 - a2) * (q1 - a1)) +
        (w1 - q1) * ((b1 - a1) * (v2 - a2) - (b2 - a2) * (v1 - a1)) := by ring
    have id2 : (b2 - a2) * ((q1 - v1) * (w2 - v2) - (q2 - v2) * (w1 - v1)) =
        (q2 - v2) * ((b1 - a1) * (w2 - a2) - (b2 - a2) * (w1 - a1)) -
        (w2 - v2) * ((b1 - a1) * (q2 - a2) - (b2 - a2) * (q1 - a1)) +
        (w2 - q2) * ((b1 - a1) * (v2 - a2) - (b2 - a2) * (v1 - a1)) := by ring
    rw [eW, eV, eQ] at id1 id2
    rcases hNe with h1 | h2
    · have hMul0 : (b1 - a1) * ((q1 - v1) * (w2 - v2) - (q2 - v2) * (w1 - v1)) = 0 := by linarith [id1]
      have h0 := (mul_eq_zero.mp hMul0).resolve_left h1; linarith
    · have hMul0 : (b2 - a2) * ((q1 - v1) * (w2 - v2) - (q2 - v2) * (w1 - v1)) = 0 := by linarith [id2]
      have h0 := (mul_eq_zero.mp hMul0).resolve_left h2; linarith
  have hExQ : ∃ q' ∈ st.placed, Collinear (toZ v) (toZ q') (toZ w) := by
    unfold band23KillerSet band2KillerSet band3KillerSet geometricBlocked at hKill
    rcases hKill with hKw | hKv
    · rcases Finset.mem_union.mp hKw with hB2 | hB3k
      · rcases (Finset.mem_filter.mp hB2).2 with ⟨q', hqPl, hTri⟩
        refine ⟨q', hqPl, hColWV hpw (by unfold Collinear; ring) (by unfold Collinear at hCol ⊢; linarith) q' ?_⟩
        have hC := hB2Col q' p w hTri
        unfold Collinear at hC ⊢; linarith
      · rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hB3k).2.1).2 with rfl | ⟨q', hqPl, hC⟩
        · exact absurd rfl hpw.symm
        · refine ⟨q', hqPl, hColWV hpw (by unfold Collinear; ring) (by unfold Collinear at hCol ⊢; linarith) q' ?_⟩
          unfold Collinear at hC ⊢; linarith
    · rcases Finset.mem_union.mp hKv with hB2 | hB3k
      · rcases (Finset.mem_filter.mp hB2).2 with ⟨q', hqPl, hTri⟩
        refine ⟨q', hqPl, hColWV hvp.symm (by unfold Collinear at hCol ⊢; linarith) (by unfold Collinear; ring) q' ?_⟩
        have hC := hB2Col q' p v hTri
        unfold Collinear at hC ⊢; linarith
      · rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hB3k).2.1).2 with rfl | ⟨q', hqPl, hC⟩
        · exact absurd rfl hvp
        · refine ⟨q', hqPl, hColWV hvp.symm (by unfold Collinear at hCol ⊢; linarith) (by unfold Collinear; ring) q' ?_⟩
          unfold Collinear at hC ⊢; linarith
  rcases hExQ with ⟨q', hqPl, hColQ⟩
  have hvq : v ≠ q' := fun h => Finset.disjoint_left.mp hDisj hvO (h ▸ hqPl)
  have hqw : q' ≠ w := fun h => Finset.disjoint_left.mp hDisj hwO (h ▸ hqPl)
  have hRinfEq : rInfVec (primVec ((q'.1.1 : ℤ) - (v.1.1 : ℤ), (q'.2.1 : ℤ) - (v.2.1 : ℤ))) =
      rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ))) := by
    have h1 := rInfVec_primVec_eq_of_collinear hvq hvw hColQ
    have h2 := rInfVec_primVec_eq_of_collinear hvp hvw hCol
    exact h1.trans h2.symm
  exact ⟨q', hqPl, hvq, hqw, hColQ, by rw [hRinfEq]; exact hB3⟩

set_option maxHeartbeats 800000 in
/-- **EXACT WEIGHTED `egloSOpenWt` ONE-STEP DRIFT (`S_k` AND `Ŝ_k`)**:
    Combines `m = 2` open-pair survival (on `p ∈ st.placed ∧ w, v ∈ st.openSet`) with
    `fullThreeBandKernel_oneStep_placedTriple_create_drift_gen` creation (on `p, w, v ∈ st.openSet`),
    bounding creation-death collisions cleanly by
    `p_col_max * ∑ v ∈ st.openSet ∩ B₃, band3CollinearPairs RB2 v st.placed (st.openSet ∩ C₂)`! -/
theorem fullThreeBandKernel_oneStep_egloSOpenWt_drift
    {n N k R0 M_dir RB2 : ℕ} {m : ℕ} (hR0RB2 : R0 ≤ RB2) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hn : 0 < n) (hm : 0 < m)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hLiveAll : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      (v ∈ paperRefinedCellPts hn R0 M_dir c₂ ∨ v ∈ microSubCellPts hn R0 M_dir hm B₃) →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      v ∈ spec.livePts k ∧
      band2DelProb spec k st v ≤ spec.hLowMax k ∧
      (spec.hLowMax k - band2DelProb spec k st v) + spec.pSub k v ≤ 1)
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
    (hQGe : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      Q_min ≤ (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card : ℝ))
    (hColHit : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet →
      v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet → u ≠ v →
      RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c')
        (st.openSet ∩ primLinePts u v) ≤ p_col_max)
    (hM4 : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet →
      v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet → u ≠ v →
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      ((allFourCycleMidpoints R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc)
    (hCone : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet →
      v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet → u ≠ v →
      RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      ∀ d : PaperBand1DirIdx R0,
        let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
        let l := band1LineOfPtDir d u
        (((st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept) ∩
          geometricBlocked st.placed v).card : ℝ) ≤ 1 + M_cone)
    (hR1Le : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1_max)
    (hSlLe : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st u + band3DelProb spec k st u ≤ H_sl_max ∧
      pThinOfState spec k st u ≤ P_thin_max)
    (σ : Fin 2 × PaperBand1DirIdx R0 → Bool) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let rVec := prod2Rates M_dir n k c₂ B₃.cell
    let Δcell : PaperRefinedCell R0 → ℝ := fun c =>
      spec.hLowMax k +
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c * (Real.log (n : ℝ) / (n : ℝ))
    let deltaB3 : (Fin n × Fin n) → ℝ := fun u =>
      band3DelProb spec k st u -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k u * (Real.log (n : ℝ) / (n : ℝ))
    let σ₂ : Band1StateSig R0 := fun d => σ (0, d)
    let σ₃ : Band1StateSig R0 := fun d => σ (1, d)
    let pickC1 : ℝ :=
      if c₁ ∈ spec.A_cur k then
        spec.pCell k c₁ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ)
      else 0
    let createTerm : ℝ :=
      pickC1 * ∑ σ₁ : Band1StateSig R0,
        egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, σ₂, σ₃))
    let placedTripCard : ℝ :=
      ∑ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
        (band3CollinearPairs RB2 v
          (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
          (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
    let allPlacedTripCard : ℝ :=
      ∑ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
        (band3CollinearPairs RB2 v st.placed (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
    let openTripCard : ℝ :=
      ∑ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
        (band3CollinearPairs RB2 v
          (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁)
          (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
    let D2 : ℕ := 2 * Fintype.card (PaperBand1DirIdx R0) + 2
    let pairCap : ℝ :=
      p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
    |μ.condExp ℱ k (fun ω' =>
        egloSOpenWt hn R0 M_dir RB2 hm wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ -
        egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) ω -
      ((metzlerOp rVec (egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃) σ -
          egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) +
       createTerm -
       (Δcell c₂ + Δcell B₃.cell) * egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ -
       ((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
           wt v * deltaB3 v *
             (band3CollinearPairs RB2 v
               (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
               (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)) +
        (∑ w ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂,
           deltaB3 w * egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w)))| ≤
      placedTripCard * (2 * (H_sl_max * P_thin_max) + (2 * ((D2 : ℝ) ^ 3)) * pairCap) +
      (pickC1 * openTripCard) * (2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + 2 * P_thin_max) +
      p_col_max * allPlacedTripCard := by
  intro spec μ ℱ st rVec Δcell deltaB3 σ₂ σ₃ pickC1 createTerm placedTripCard allPlacedTripCard openTripCard D2 pairCap
  have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb k hk.le
  have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 k hk.le
  set C₁ := paperRefinedCellPts hn R0 M_dir c₁
  set C₂ := paperRefinedCellPts hn R0 M_dir c₂
  set B := microSubCellPts hn R0 M_dir hm B₃
  set T_all := band3TripleFinset RB2 C₁ C₂ B
  set T_pl := T_all.filter fun t => t.1 ∈ st.placed ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet
  set T_op := T_all.filter fun t => t.1 ∈ st.openSet ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet
  have hDisjPlOp : Disjoint T_pl T_op := by
    rw [Finset.disjoint_left]; intro t h1 h2
    exact Finset.disjoint_left.mp hInvSt.2.1 (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  let indS : ((Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n)) →
      FullProcessState n (PaperBand1LineIdx n R0) → (Fin 2 × PaperBand1DirIdx R0 → Bool) → ℝ :=
    fun t s τ =>
      if t.1 ∈ s.placed ∧ ∀ i : Fin 2, (![t.2.1, t.2.2] i) ∈ s.openSet ∧
          ∀ d, siteStateSig s (![t.2.1, t.2.2] i) d = τ (i, d) then 1 else 0
  let ind2 : ((Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n)) →
      FullProcessState n (PaperBand1LineIdx n R0) → (Fin 2 × PaperBand1DirIdx R0 → Bool) → ℝ :=
    fun t s τ =>
      if ∀ i : Fin 2, (![t.2.1, t.2.2] i) ∈ s.openSet ∧
          ∀ d, siteStateSig s (![t.2.1, t.2.2] i) d = τ (i, d) then 1 else 0
  have hPickEq : ∀ p ∈ st.openSet ∩ C₁, oneStepPickProb spec k st p = pickC1 := fun p hp => by
    unfold oneStepPickProb
    have hpO : p ∈ st.openSet := (Finset.mem_inter.mp hp).1
    have hpC1 : p ∈ C₁ := (Finset.mem_inter.mp hp).2
    by_cases hAct : c₁ ∈ spec.A_cur k
    · dsimp only [pickC1]; rw [if_pos hAct]
      rw [Finset.sum_eq_single c₁]
      · change (if p ∈ st.openSet ∩ C₁ then spec.pCell k c₁ / ((st.openSet ∩ C₁).card : ℝ) else 0) = _
        rw [if_pos (Finset.mem_inter.mpr ⟨hpO, hpC1⟩)]
      · intro c' _ hne
        refine if_neg fun hMem => hne ?_
        have hc1 : paperRefinedCellOfPt hn R0 M_dir p = c₁ := (Finset.mem_filter.mp hpC1).2
        have hc2 : paperRefinedCellOfPt hn R0 M_dir p = c' := (Finset.mem_filter.mp (Finset.mem_inter.mp hMem).2).2
        exact hc2.symm.trans hc1
      · intro h; exact absurd hAct h
    · dsimp only [pickC1]; rw [if_neg hAct]
      refine Finset.sum_eq_zero fun c' hc' => if_neg fun hMem => hAct ?_
      have hc1 : paperRefinedCellOfPt hn R0 M_dir p = c₁ := (Finset.mem_filter.mp hpC1).2
      have hc2 : paperRefinedCellOfPt hn R0 M_dir p = c' := (Finset.mem_filter.mp (Finset.mem_inter.mp hMem).2).2
      exact (hc1.symm.trans hc2) ▸ hc'
  have hSOpenEq : ∀ τ, egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ τ =
      ∑ t ∈ T_pl, wt t.2.2 * ind2 t st τ := fun τ => by
    rw [egloSOpenWt_eq_sum_triples]
    have hEq1 : (∑ t ∈ T_all, wt t.2.2 * indS t st τ) = ∑ t ∈ T_pl, wt t.2.2 * indS t st τ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun t htAll htNot => ?_
      have h0 : indS t st τ = 0 := by
        dsimp only [indS]
        exact if_neg fun h => htNot (Finset.mem_filter.mpr ⟨htAll, h.1, (h.2 0).1, (h.2 1).1⟩)
      rw [h0, mul_zero]
    rw [hEq1]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hpP : t.1 ∈ st.placed := (Finset.mem_filter.mp ht).2.1
    congr 1; dsimp only [indS, ind2]; exact if_congr ⟨fun h => h.2, fun h => ⟨hpP, h⟩⟩ rfl rfl
  -- Step 1: Split `condExp` over `T_pl ∪ T_op` (all other triples stay `0`!)
  have hCondSplit : μ.condExp ℱ k (fun ω' =>
        egloSOpenWt hn R0 M_dir RB2 hm wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ -
        egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) ω =
      (∑ t ∈ T_pl, wt t.2.2 *
        μ.condExp ℱ k (fun ω' => ind2 t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - ind2 t st σ) ω) +
      (∑ t ∈ T_op, wt t.2.2 *
        μ.condExp ℱ k (fun ω' => indS t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - indS t st σ) ω) := by
    have hFn : (fun (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) =>
          egloSOpenWt hn R0 M_dir RB2 hm wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ -
          egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) =
        fun ω' => ∑ t ∈ T_all, wt t.2.2 * (indS t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - indS t st σ) := by
      funext ω'
      rw [egloSOpenWt_eq_sum_triples, egloSOpenWt_eq_sum_triples, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hFn, condExp_finset_sum_drift]
    have hPull : ∀ t ∈ T_all, μ.condExp ℱ k (fun ω' => wt t.2.2 * (indS t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - indS t st σ)) ω =
        wt t.2.2 * μ.condExp ℱ k (fun ω' => indS t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - indS t st σ) ω :=
      fun t _ => μ.condExp_const_mul ℱ k (wt t.2.2) _ ω
    rw [Finset.sum_congr rfl hPull]
    have hSubU : T_pl ∪ T_op ⊆ T_all := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.sum_subset hSubU]
    · rw [Finset.sum_union hDisjPlOp]
      refine congrArg (· + _) (Finset.sum_congr rfl fun t ht => ?_)
      have hpP : t.1 ∈ st.placed := (Finset.mem_filter.mp ht).2.1
      congr 1
      have hSubZero : μ.condExp ℱ k (fun ω' => (indS t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - indS t st σ) +
            (-1) * (ind2 t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - ind2 t st σ)) ω = 0 := by
        refine condExp_zero_of_fiber_zero μ ℱ k _ ω fun ω' hH hPos' => ?_
        have hpP' : t.1 ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).placed :=
          step_placed_subset_of_fiber_pos spec hk ω ω' hH hPos' hpP
        have h1 : indS t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ = ind2 t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ := by
          dsimp only [indS, ind2]; exact if_congr ⟨fun h => h.2, fun h => ⟨hpP', h⟩⟩ rfl rfl
        have h2 : indS t st σ = ind2 t st σ := by
          dsimp only [indS, ind2]; exact if_congr ⟨fun h => h.2, fun h => ⟨hpP, h⟩⟩ rfl rfl
        rw [h1, h2]; ring
      rw [μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k (-1)] at hSubZero
      linarith
    · intro t htAll htNot
      have hZ : μ.condExp ℱ k (fun ω' => indS t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - indS t st σ) ω = 0 := by
        refine condExp_zero_of_fiber_zero μ ℱ k _ ω fun ω' hH hPos' => ?_
        have hSubO := step_openSet_subset_of_fiber_pos spec hk ω ω' hH hPos'
        have hSubPl := step_placed_diff_subset_open_of_fiber_pos spec hk ω ω' hH hPos' hNotAb hNonempty
        have hNo0 : indS t st σ = 0 := by
          dsimp only [indS]; refine if_neg fun h => htNot ?_
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htAll, h.1, (h.2 0).1, (h.2 1).1⟩)
        have hNo1 : indS t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ = 0 := by
          dsimp only [indS]; refine if_neg fun h => htNot ?_
          rcases Finset.mem_union.mp (hSubPl h.1) with hpPl | hpOp
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htAll, hpPl, hSubO (h.2 0).1, hSubO (h.2 1).1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htAll, hpOp, hSubO (h.2 0).1, hSubO (h.2 1).1⟩)
        rw [hNo0, hNo1, sub_self]
      rw [hZ, mul_zero]
  -- Step 2: Survival part on `T_pl` (`m = 2`)!
  have hMetSplit : metzlerOp rVec (egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃) σ -
        egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ =
      ∑ t ∈ T_pl, wt t.2.2 * (metzlerOp rVec (ind2 t st) σ - ind2 t st σ) := by
    have hFun : egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ = fun τ => ∑ t ∈ T_pl, wt t.2.2 * ind2 t st τ :=
      funext hSOpenEq
    rw [hFun, metzlerOp_finset_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => by rw [metzlerOp_smul, ← mul_sub]
  have hHazSplit :
      (Δcell c₂ + Δcell B₃.cell) * egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ +
      ((∑ v ∈ stateLabeledOpenSet st B σ₃,
          wt v * deltaB3 v *
            (band3CollinearPairs RB2 v (st.placed ∩ C₁) (stateLabeledOpenSet st C₂ σ₂) : ℝ)) +
       (∑ w ∈ stateLabeledOpenSet st C₂ σ₂,
          deltaB3 w * egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w)) =
      ∑ t ∈ T_pl, wt t.2.2 * (ind2 t st σ *
        ∑ i : Fin 2, (band2DelProb spec k st (![t.2.1, t.2.2] i) +
          band3DelProb spec k st (![t.2.1, t.2.2] i) + pThinOfState spec k st (![t.2.1, t.2.2] i))) := by
    have hCoordSum : ∀ (g : (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n) → ℝ),
        (∑ t ∈ T_pl, g t * ind2 t st σ) =
        ∑ p ∈ st.placed ∩ C₁, ∑ w ∈ stateLabeledOpenSet st C₂ σ₂,
          ∑ v ∈ stateLabeledOpenSet st B σ₃,
            if v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
               RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))
            then g (p, w, v) else 0 := by
      intro g
      have hSubAll : (∑ t ∈ T_pl, g t * ind2 t st σ) = ∑ t ∈ T_all, g t * indS t st σ := by
        have h1 : (∑ t ∈ T_pl, g t * ind2 t st σ) = ∑ t ∈ T_pl, g t * indS t st σ :=
          Finset.sum_congr rfl fun t ht => by
            have hpP : t.1 ∈ st.placed := (Finset.mem_filter.mp ht).2.1
            congr 1; dsimp only [indS, ind2]; exact if_congr ⟨fun h => ⟨hpP, h⟩, fun h => h.2⟩ rfl rfl
        rw [h1]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun t htAll htNot => ?_
        have h0 : indS t st σ = 0 := by
          dsimp only [indS]; exact if_neg fun h => htNot (Finset.mem_filter.mpr ⟨htAll, h.1, (h.2 0).1, (h.2 1).1⟩)
        rw [h0, mul_zero]
      rw [hSubAll]
      unfold T_all band3TripleFinset
      rw [Finset.sum_filter, Finset.sum_product]
      have hSub1 : st.placed ∩ C₁ ⊆ C₁ := Finset.inter_subset_right
      have hSub2 : stateLabeledOpenSet st C₂ σ₂ ⊆ C₂ := fun w hw => (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).2
      have hSub3 : stateLabeledOpenSet st B σ₃ ⊆ B := fun v hv => (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2
      symm
      rw [← Finset.sum_subset hSub1]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.sum_product, ← Finset.sum_subset hSub2]
        · refine Finset.sum_congr rfl fun w hw => ?_
          rw [← Finset.sum_subset hSub3]
          · refine Finset.sum_congr rfl fun v hv => ?_
            have hInd1 : indS (p, w, v) st σ = 1 := by
              dsimp only [indS]
              refine if_pos ⟨(Finset.mem_inter.mp hp).1, fun i => ?_⟩
              fin_cases i
              · exact ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).1, fun d => congrFun (Finset.mem_filter.mp hw).2 d⟩
              · exact ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1, fun d => congrFun (Finset.mem_filter.mp hv).2 d⟩
            rw [hInd1, mul_one]
          · intro v hvB hvNot
            have hInd0 : indS (p, w, v) st σ = 0 := by
              dsimp only [indS]
              exact if_neg fun h => hvNot (Finset.mem_filter.mpr
                ⟨Finset.mem_inter.mpr ⟨(h.2 1).1, hvB⟩, funext fun d => (h.2 1).2 d⟩)
            rw [hInd0, mul_zero, ite_self]
        · intro w hwC2 hwNot
          refine Finset.sum_eq_zero fun v _ => ?_
          have hInd0 : indS (p, w, v) st σ = 0 := by
            dsimp only [indS]
            exact if_neg fun h => hwNot (Finset.mem_filter.mpr
              ⟨Finset.mem_inter.mpr ⟨(h.2 0).1, hwC2⟩, funext fun d => (h.2 0).2 d⟩)
          rw [hInd0, mul_zero, ite_self]
      · intro p hpC1 hpNot
        rw [Finset.sum_product]
        refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun v _ => ?_
        have hInd0 : indS (p, w, v) st σ = 0 := by
          dsimp only [indS]
          exact if_neg fun h => hpNot (Finset.mem_inter.mpr ⟨h.1, hpC1⟩)
        rw [hInd0, mul_zero, ite_self]
    have hD3Eq : (∑ v ∈ stateLabeledOpenSet st B σ₃, wt v * deltaB3 v *
          (band3CollinearPairs RB2 v (st.placed ∩ C₁) (stateLabeledOpenSet st C₂ σ₂) : ℝ)) =
        ∑ t ∈ T_pl, (wt t.2.2 * deltaB3 t.2.2) * ind2 t st σ := by
      rw [hCoordSum (fun t => wt t.2.2 * deltaB3 t.2.2), Finset.sum_comm]
      have hSw : ∀ w ∈ stateLabeledOpenSet st C₂ σ₂,
          (∑ p ∈ st.placed ∩ C₁, ∑ v ∈ stateLabeledOpenSet st B σ₃,
            if v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
               RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))
            then wt v * deltaB3 v else 0) =
          ∑ v ∈ stateLabeledOpenSet st B σ₃, ∑ p ∈ st.placed ∩ C₁,
            if v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
               RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))
            then wt v * deltaB3 v else 0 := fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hSw, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold band3CollinearPairs
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    have hD2Eq : (∑ w ∈ stateLabeledOpenSet st C₂ σ₂,
          deltaB3 w * egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w) =
        ∑ t ∈ T_pl, (wt t.2.2 * deltaB3 t.2.1) * ind2 t st σ := by
      rw [hCoordSum (fun t => wt t.2.2 * deltaB3 t.2.1), Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      unfold egloCoord2PlacedWt band3CollinearPairs
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_singleton]; split_ifs <;> ring
    rw [hSOpenEq σ, Finset.mul_sum, hD3Eq, hD2Eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases Finset.mem_filter.mp ht with ⟨htAll, _, hwO, hvO⟩
    have htProd := (Finset.mem_filter.mp htAll).1
    have hwC2 : t.2.1 ∈ C₂ := (Finset.mem_product.mp (Finset.mem_product.mp htProd).2).1
    have hvB : t.2.2 ∈ B := (Finset.mem_product.mp (Finset.mem_product.mp htProd).2).2
    have hvC3 : t.2.2 ∈ paperRefinedCellPts hn R0 M_dir B₃.cell := microSubCellPts_subset_cell hn R0 M_dir hm B₃ hvB
    have hL2 := hLiveAll t.2.1 hwO (Or.inl hwC2)
    have hL3 := hLiveAll t.2.2 hvO (Or.inr hvB)
    have hH2 := concretePaperSpecFull_siteHaz_eq_barAlpha_add_deltaB3 hn k st c₂ hwO hwC2 hL2.1 hL2.2.1 hL2.2.2
    have hH3 := concretePaperSpecFull_siteHaz_eq_barAlpha_add_deltaB3 hn k st B₃.cell hvO hvC3 hL3.1 hL3.2.1 hL3.2.2
    dsimp only at hH2 hH3
    rw [Fin.sum_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
    rw [hH2, hH3]; dsimp only [Δcell, deltaB3]; ring
  have hCardTpl : (T_pl.card : ℝ) = placedTripCard := by
    have hNat : T_pl.card = ∑ v ∈ st.openSet ∩ B,
        band3CollinearPairs RB2 v (st.placed ∩ C₁) (st.openSet ∩ C₂) := by
      have hEq : T_pl = band3TripleFinset RB2 (st.placed ∩ C₁) (st.openSet ∩ C₂) (st.openSet ∩ B) := by
        ext ⟨p, w, v⟩
        simp only [T_pl, T_all, band3TripleFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_inter]; tauto
      rw [hEq]; unfold band3TripleFinset band3CollinearPairs
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      simp_rw [Finset.sum_product]; rw [Finset.sum_comm]
      have hSw : ∀ w ∈ st.openSet ∩ C₂,
          (∑ p ∈ st.placed ∩ C₁, ∑ v ∈ st.openSet ∩ B,
            if v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
               RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ))) then 1 else 0) =
          ∑ v ∈ st.openSet ∩ B, ∑ p ∈ st.placed ∩ C₁,
            if v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
               RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ))) then 1 else 0 :=
        fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hSw, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
    rw [hNat, Nat.cast_sum]
  have hSurvBound :
      |(∑ t ∈ T_pl, wt t.2.2 *
          μ.condExp ℱ k (fun ω' => ind2 t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - ind2 t st σ) ω) -
       ((metzlerOp rVec (egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃) σ -
           egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) -
        ((Δcell c₂ + Δcell B₃.cell) * egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ +
         ((∑ v ∈ stateLabeledOpenSet st B σ₃,
             wt v * deltaB3 v *
               (band3CollinearPairs RB2 v (st.placed ∩ C₁) (stateLabeledOpenSet st C₂ σ₂) : ℝ)) +
          (∑ w ∈ stateLabeledOpenSet st C₂ σ₂,
             deltaB3 w * egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w))))| ≤
      placedTripCard * (2 * (H_sl_max * P_thin_max) + (2 * ((D2 : ℝ) ^ 3)) * pairCap) := by
    rw [hMetSplit, hHazSplit, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hF : (∑ t ∈ T_pl,
          (wt t.2.2 * μ.condExp ℱ k (fun ω' => ind2 t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - ind2 t st σ) ω -
           (wt t.2.2 * (metzlerOp rVec (ind2 t st) σ - ind2 t st σ) -
            wt t.2.2 * (ind2 t st σ * ∑ i : Fin 2, (band2DelProb spec k st (![t.2.1, t.2.2] i) +
              band3DelProb spec k st (![t.2.1, t.2.2] i) + pThinOfState spec k st (![t.2.1, t.2.2] i)))))) =
        ∑ t ∈ T_pl, wt t.2.2 *
          (μ.condExp ℱ k (fun ω' => ind2 t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - ind2 t st σ) ω -
           ((metzlerOp rVec (ind2 t st) σ - ind2 t st σ) -
            ind2 t st σ * ∑ i : Fin 2, (band2DelProb spec k st (![t.2.1, t.2.2] i) +
              band3DelProb spec k st (![t.2.1, t.2.2] i) + pThinOfState spec k st (![t.2.1, t.2.2] i)))) :=
      Finset.sum_congr rfl fun t _ => by ring
    rw [hF]
    calc |∑ t ∈ T_pl, _|
        ≤ ∑ t ∈ T_pl, |wt t.2.2 * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ T_pl, (2 * (H_sl_max * P_thin_max) + (2 * ((D2 : ℝ) ^ 3)) * pairCap) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [abs_mul]
          rcases Finset.mem_filter.mp ht with ⟨htAll, _, hwO, hvO⟩
          rcases Finset.mem_filter.mp htAll with ⟨htProd, hvp, hvw, hpw, hCol, hB3⟩
          have hwC2 : t.2.1 ∈ C₂ := (Finset.mem_product.mp (Finset.mem_product.mp htProd).2).1
          have hvB : t.2.2 ∈ B := (Finset.mem_product.mp (Finset.mem_product.mp htProd).2).2
          have hvC3 : t.2.2 ∈ paperRefinedCellPts hn R0 M_dir B₃.cell := microSubCellPts_subset_cell hn R0 M_dir hm B₃ hvB
          let u : Fin 2 → Fin n × Fin n := ![t.2.1, t.2.2]
          have huInj : Function.Injective u := fun i j hEq => by fin_cases i <;> fin_cases j <;> simp_all [u]
          have hAllB3 := rInfVec_primVec_triple_all hvp hvw hpw hCol hB3
          have huB3 : ∀ i j : Fin 2, i ≠ j →
              RB2 < rInfVec (primVec (((u j).1.1 : ℤ) - ((u i).1.1 : ℤ), ((u j).2.1 : ℤ) - ((u i).2.1 : ℤ))) :=
            fun i j hij => by
              fin_cases i <;> fin_cases j
              · exact absurd rfl hij
              · exact hAllB3 1 2 (by decide)
              · exact hAllB3 2 1 (by decide)
              · exact absurd rfl hij
          have huOpen : ∀ i : Fin 2, u i ∈ st.openSet := fun i => by fin_cases i <;> assumption
          have hRateEq : ∀ id : Fin 2 × PaperBand1DirIdx R0,
              spec.targetRate k (band1LineOfPtDir id.2 (u id.1)) = rVec id := fun ⟨i, d⟩ => by
            match i with
            | ⟨0, _⟩ => exact concretePaperSpecFull_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 k c₂ hwC2 d
            | ⟨1, _⟩ => exact concretePaperSpecFull_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell hvC3 d
          have hSingle := fullThreeBandKernel_oneStep_openTuple_drift_gen (m := 2) hR0RB2 hk spec
            (fun _ => rfl) rfl u huInj huB3 rVec hRateEq ω hProb hNotAb hNonempty huOpen
            (fun i d => band23KillerSet_inter_band1Line_subset_singleton hn R0 M_dir RB2 hR0RB2 C0 uMax eta1 st
              hInv1 hInvSt (band1LineOfPtDir d (u i)) (huOpen i) (mem_latticeLinePts_band1LineOfPtDir d (u i)))
            hSlackAll hQPos hColNN hM4NN hMconeNN hR1NN hHslNN hPthinNN hQGe
            (fun i j hij => hColHit (u i) (u j) (huOpen i) (huOpen j) (fun h => hij (huInj h)) (huB3 i j hij))
            (fun i j hij => hM4 (u i) (u j) (huOpen i) (huOpen j) (fun h => hij (huInj h)))
            (fun i j hij d => hCone (u i) (u j) (huOpen i) (huOpen j) (fun h => hij (huInj h)) (huB3 i j hij) d)
            (fun i d => hR1Le _) (fun i => hSlLe (u i) (huOpen i)) σ
          have hD2Eq : max (1 : ℝ) ((2 * Fintype.card (PaperBand1DirIdx R0) + 2 : ℕ) : ℝ) = (D2 : ℝ) :=
            max_eq_right (by exact_mod_cast (by dsimp only [D2]; omega : 1 ≤ D2))
          dsimp only at hSingle; rw [hD2Eq] at hSingle; simp only [Nat.cast_ofNat] at hSingle
          exact le_trans (mul_le_mul_of_nonneg_right (hwt t.2.2) (abs_nonneg _)) (by rw [one_mul]; exact hSingle)
      _ = placedTripCard * (2 * (H_sl_max * P_thin_max) + (2 * ((D2 : ℝ) ^ 3)) * pairCap) := by
          rw [Finset.sum_const, nsmul_eq_mul, hCardTpl]
  -- Step 3: Creation part on `T_op`!
  have hCreateEq : createTerm = ∑ t ∈ T_op, wt t.2.2 * (oneStepPickProb spec k st t.1 * ind2 t st σ) := by
    dsimp only [createTerm]
    have hSumR : (∑ σ₁ : Band1StateSig R0,
          egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, σ₂, σ₃))) =
        ∑ t ∈ T_op, wt t.2.2 * ind2 t st σ := by
      simp_rw [egloROpenWt_eq_sum_triples]
      rw [Finset.sum_comm]
      have hSub : (∑ t ∈ T_all, ∑ σ₁ : Band1StateSig R0, wt t.2.2 *
            (if ∀ i : Fin 3, (![t.1, t.2.1, t.2.2] i) ∈ st.openSet ∧
                ∀ d, siteStateSig st (![t.1, t.2.1, t.2.2] i) d = prod3SigEquiv R0 (σ₁, σ₂, σ₃) (i, d)
             then (1 : ℝ) else 0)) =
          ∑ t ∈ T_op, ∑ σ₁ : Band1StateSig R0, wt t.2.2 *
            (if ∀ i : Fin 3, (![t.1, t.2.1, t.2.2] i) ∈ st.openSet ∧
                ∀ d, siteStateSig st (![t.1, t.2.1, t.2.2] i) d = prod3SigEquiv R0 (σ₁, σ₂, σ₃) (i, d)
             then (1 : ℝ) else 0) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun t htAll htNot => ?_
        refine Finset.sum_eq_zero fun σ₁ _ => ?_
        have h0 : (if ∀ i : Fin 3, (![t.1, t.2.1, t.2.2] i) ∈ st.openSet ∧
            ∀ d, siteStateSig st (![t.1, t.2.1, t.2.2] i) d = prod3SigEquiv R0 (σ₁, σ₂, σ₃) (i, d) then (1 : ℝ) else 0) = 0 :=
          if_neg fun h => htNot (Finset.mem_filter.mpr ⟨htAll, (h 0).1, (h 1).1, (h 2).1⟩)
        rw [h0, mul_zero]
      rw [hSub]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hpO : t.1 ∈ st.openSet := (Finset.mem_filter.mp ht).2.1
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_eq_single (siteStateSig st t.1)]
      · dsimp only [ind2, prod3SigEquiv]
        refine if_congr ?_ rfl rfl
        constructor
        · intro h i; fin_cases i
          · exact ⟨(h 1).1, fun d => (h 1).2 d⟩
          · exact ⟨(h 2).1, fun d => (h 2).2 d⟩
        · intro h i; fin_cases i
          · exact ⟨hpO, fun _ => rfl⟩
          · exact ⟨(h 0).1, fun d => (h 0).2 d⟩
          · exact ⟨(h 1).1, fun d => (h 1).2 d⟩
      · intro σ₁ _ hne
        exact if_neg fun h => hne (funext fun d => ((h 0).2 d).symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hSumR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hpO : t.1 ∈ st.openSet := (Finset.mem_filter.mp ht).2.1
    have hpC1 : t.1 ∈ C₁ := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1
    rw [hPickEq t.1 (Finset.mem_inter.mpr ⟨hpO, hpC1⟩)]; ring
  have hCardTop : (T_op.card : ℝ) = openTripCard := by
    have hNat : T_op.card = ∑ v ∈ st.openSet ∩ B,
        band3CollinearPairs RB2 v (st.openSet ∩ C₁) (st.openSet ∩ C₂) := by
      have hEq : T_op = band3TripleFinset RB2 (st.openSet ∩ C₁) (st.openSet ∩ C₂) (st.openSet ∩ B) := by
        ext ⟨p, w, v⟩
        simp only [T_op, T_all, band3TripleFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_inter]; tauto
      rw [hEq]; unfold band3TripleFinset band3CollinearPairs
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      simp_rw [Finset.sum_product]; rw [Finset.sum_comm]
      have hSw : ∀ w ∈ st.openSet ∩ C₂,
          (∑ p ∈ st.openSet ∩ C₁, ∑ v ∈ st.openSet ∩ B,
            if v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
               RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ))) then 1 else 0) =
          ∑ v ∈ st.openSet ∩ B, ∑ p ∈ st.openSet ∩ C₁,
            if v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
               RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ))) then 1 else 0 :=
        fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hSw, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
    rw [hNat, Nat.cast_sum]
  -- Creation-death collision sum bounded by `p_col_max * allPlacedTripCard`!
  set T_col := T_op.filter fun t =>
    ¬ (t.1 ∉ band23KillerSet spec st t.2.1 ∧ t.1 ∉ band23KillerSet spec st t.2.2)
  have hColBound : (∑ t ∈ T_col, oneStepPickProb spec k st t.1) ≤ p_col_max * allPlacedTripCard := by
    let goodWV : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
      ((st.openSet ∩ C₂) ×ˢ (st.openSet ∩ B)).filter fun wv =>
        wv.2 ≠ wv.1 ∧
        RB2 < rInfVec (primVec ((wv.1.1.1 : ℤ) - (wv.2.1.1 : ℤ), (wv.1.2.1 : ℤ) - (wv.2.2.1 : ℤ))) ∧
        ∃ q' ∈ st.placed, wv.2 ≠ q' ∧ q' ≠ wv.1 ∧ Collinear (toZ wv.2) (toZ q') (toZ wv.1) ∧
          RB2 < rInfVec (primVec ((q'.1.1 : ℤ) - (wv.2.1.1 : ℤ), (q'.2.1 : ℤ) - (wv.2.2.1 : ℤ)))
    have hMap : ∀ t ∈ T_col, (t.2.1, t.2.2) ∈ goodWV := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htOp, hKill⟩
      rcases Finset.mem_filter.mp htOp with ⟨htAll, hpO, hwO, hvO⟩
      rcases Finset.mem_filter.mp htAll with ⟨htProd, hvp, hvw, hpw, hCol, hB3⟩
      have hwC2 : t.2.1 ∈ C₂ := (Finset.mem_product.mp (Finset.mem_product.mp htProd).2).1
      have hvB : t.2.2 ∈ B := (Finset.mem_product.mp (Finset.mem_product.mp htProd).2).2
      have hKillOr : t.1 ∈ band23KillerSet spec st t.2.1 ∨ t.1 ∈ band23KillerSet spec st t.2.2 := by
        by_contra hNo; push Not at hNo; exact hKill hNo
      have hEx := exists_placed_collinear_of_mem_band23KillerSet spec (fun _ _ _ h => h.2.2.2.1) hInvSt.2.1 hwO hvO hvp hvw hpw hCol hB3 hKillOr
      have hRinfWV : RB2 < rInfVec (primVec ((t.2.1.1.1 : ℤ) - (t.2.2.1.1 : ℤ), (t.2.1.2.1 : ℤ) - (t.2.2.2.1 : ℤ))) := by
        rw [← rInfVec_primVec_eq_of_collinear hvp hvw hCol]; exact hB3
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hwO, hwC2⟩,
        Finset.mem_inter.mpr ⟨hvO, hvB⟩⟩, hvw, hRinfWV, hEx⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t => (t.2.1, t.2.2)) hMap]
    have hPerWV : ∀ wv ∈ goodWV,
        (∑ t ∈ T_col.filter (fun t => (t.2.1, t.2.2) = wv), oneStepPickProb spec k st t.1) ≤ p_col_max := by
      intro wv hwv
      rcases Finset.mem_filter.mp hwv with ⟨hProd, hvw, hB3wv, _⟩
      have hwO : wv.1 ∈ st.openSet := (Finset.mem_inter.mp (Finset.mem_product.mp hProd).1).1
      have hvO : wv.2 ∈ st.openSet := (Finset.mem_inter.mp (Finset.mem_product.mp hProd).2).1
      let P_wv : Finset (Fin n × Fin n) := (T_col.filter fun t => (t.2.1, t.2.2) = wv).image Prod.fst
      have hEqImg : (∑ t ∈ T_col.filter (fun t => (t.2.1, t.2.2) = wv), oneStepPickProb spec k st t.1) =
          ∑ p ∈ P_wv, oneStepPickProb spec k st p := by
        refine (Finset.sum_image ?_).symm
        intro t₁ ht₁ t₂ ht₂ hFst
        have e1 := (Finset.mem_filter.mp ht₁).2; have e2 := (Finset.mem_filter.mp ht₂).2
        have h2 : t₁.2 = t₂.2 := Prod.ext (congrArg Prod.fst (e1.trans e2.symm)) (congrArg Prod.snd (e1.trans e2.symm))
        exact Prod.ext hFst h2
      rw [hEqImg]
      have hSubLine : P_wv ⊆ st.openSet ∩ primLinePts wv.2 wv.1 := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
        rcases Finset.mem_filter.mp ht with ⟨htCol, htEq⟩
        have htOp := (Finset.mem_filter.mp htCol).1
        have hpO : t.1 ∈ st.openSet := (Finset.mem_filter.mp htOp).2.1
        have hColT : Collinear (toZ t.2.2) (toZ t.1) (toZ t.2.1) := (Finset.mem_filter.mp (Finset.mem_filter.mp htOp).1).2.2.2.2.1
        have hwEq : t.2.1 = wv.1 := congrArg Prod.fst htEq
        have hvEq : t.2.2 = wv.2 := congrArg Prod.snd htEq
        rw [hwEq, hvEq] at hColT
        refine Finset.mem_inter.mpr ⟨hpO, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        unfold Collinear at hColT ⊢; linarith
      have hSumLe : (∑ p ∈ P_wv, oneStepPickProb spec k st p) ≤
          realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c')
            (st.openSet ∩ primLinePts wv.2 wv.1) := by
        calc _ ≤ ∑ p ∈ st.openSet ∩ primLinePts wv.2 wv.1, oneStepPickProb spec k st p :=
              Finset.sum_le_sum_of_subset_of_nonneg hSubLine fun p _ _ => oneStepPickProb_nonneg spec k st p
          _ = _ := by
              unfold oneStepPickProb realHitProb
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c' _ => ?_
              by_cases h0 : (st.openSet ∩ spec.cellPts c').card = 0
              · rw [if_pos h0, Finset.sum_eq_zero fun p _ => by
                  have hEmp : st.openSet ∩ spec.cellPts c' = ∅ := Finset.card_eq_zero.mp h0
                  simp [hEmp]]
              · rw [if_neg h0, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                have hFiltEq : ((st.openSet ∩ primLinePts wv.2 wv.1).filter fun p => p ∈ st.openSet ∩ spec.cellPts c') =
                    (st.openSet ∩ primLinePts wv.2 wv.1) ∩ (st.openSet ∩ spec.cellPts c') := by
                  ext p; simp only [Finset.mem_filter, Finset.mem_inter]
                rw [hFiltEq]; ring
      exact le_trans hSumLe (hColHit wv.2 wv.1 hvO hwO hvw hB3wv)
    have hCardGood : (goodWV.card : ℝ) ≤ allPlacedTripCard := by
      have hNat : goodWV.card ≤ ∑ v ∈ st.openSet ∩ B,
          band3CollinearPairs RB2 v st.placed (st.openSet ∩ C₂) := by
        have hEq : goodWV.card = ∑ v ∈ st.openSet ∩ B,
            ((st.openSet ∩ C₂).filter fun w =>
              v ≠ w ∧
              RB2 < rInfVec (primVec ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ))) ∧
              ∃ q' ∈ st.placed, v ≠ q' ∧ q' ≠ w ∧ Collinear (toZ v) (toZ q') (toZ w) ∧
                RB2 < rInfVec (primVec ((q'.1.1 : ℤ) - (v.1.1 : ℤ), (q'.2.1 : ℤ) - (v.2.1 : ℤ)))).card := by
          unfold goodWV
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [hEq]
        refine Finset.sum_le_sum fun v _ => ?_
        unfold band3CollinearPairs
        let S_w := (st.openSet ∩ C₂).filter fun w =>
          v ≠ w ∧ RB2 < rInfVec (primVec ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ))) ∧
          ∃ q' ∈ st.placed, v ≠ q' ∧ q' ≠ w ∧ Collinear (toZ v) (toZ q') (toZ w) ∧
            RB2 < rInfVec (primVec ((q'.1.1 : ℤ) - (v.1.1 : ℤ), (q'.2.1 : ℤ) - (v.2.1 : ℤ)))
        refine Finset.card_le_card_of_injOn
          (fun w => (if h : ∃ q' ∈ st.placed, v ≠ q' ∧ q' ≠ w ∧ Collinear (toZ v) (toZ q') (toZ w) ∧
            RB2 < rInfVec (primVec ((q'.1.1 : ℤ) - (v.1.1 : ℤ), (q'.2.1 : ℤ) - (v.2.1 : ℤ))) then h.choose else w, w))
          ?_ ?_
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwIn, hvw, _, hEx⟩
          dsimp only
          rw [dif_pos hEx]
          rcases hEx.choose_spec with ⟨hqPl, hvq, hqw, hColQ, hB3Q⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqPl, hwIn⟩, hvq, hvw, hqw, hColQ, hB3Q⟩
        · intro w₁ _ w₂ _ hEq; exact congrArg Prod.snd hEq
      calc (goodWV.card : ℝ)
          ≤ ((∑ v ∈ st.openSet ∩ B, band3CollinearPairs RB2 v st.placed (st.openSet ∩ C₂) : ℕ) : ℝ) := by exact_mod_cast hNat
        _ = allPlacedTripCard := by rw [Nat.cast_sum]
    calc _ ≤ ∑ _wv ∈ goodWV, p_col_max := Finset.sum_le_sum hPerWV
      _ = (goodWV.card : ℝ) * p_col_max := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ allPlacedTripCard * p_col_max := mul_le_mul_of_nonneg_right hCardGood hColNN
      _ = p_col_max * allPlacedTripCard := mul_comm _ _
  have hCreateBound :
      |(∑ t ∈ T_op, wt t.2.2 *
          μ.condExp ℱ k (fun ω' => indS t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - indS t st σ) ω) - createTerm| ≤
      (pickC1 * openTripCard) * (2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + 2 * P_thin_max) +
      p_col_max * allPlacedTripCard := by
    rw [hCreateEq, ← Finset.sum_sub_distrib]
    have hF : (∑ t ∈ T_op, (wt t.2.2 * μ.condExp ℱ k (fun ω' => indS t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - indS t st σ) ω -
          wt t.2.2 * (oneStepPickProb spec k st t.1 * ind2 t st σ))) =
        ∑ t ∈ T_op, wt t.2.2 *
          (μ.condExp ℱ k (fun ω' => indS t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - indS t st σ) ω -
           oneStepPickProb spec k st t.1 * ind2 t st σ) := Finset.sum_congr rfl fun _ _ => by ring
    rw [hF]
    calc |∑ t ∈ T_op, _|
        ≤ ∑ t ∈ T_op, |wt t.2.2 * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ T_op,
            (if t.1 ∉ band23KillerSet spec st t.2.1 ∧ t.1 ∉ band23KillerSet spec st t.2.2 then
              oneStepPickProb spec k st t.1 *
                (2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + 2 * P_thin_max)
             else oneStepPickProb spec k st t.1) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [abs_mul]
          rcases Finset.mem_filter.mp ht with ⟨htAll, hpO, hwO, hvO⟩
          rcases Finset.mem_filter.mp htAll with ⟨_, hvp, hvw, hpw, hCol, hB3⟩
          have hAllB3 := rInfVec_primVec_triple_all hvp hvw hpw hCol hB3
          have hSingle := fullThreeBandKernel_oneStep_placedTriple_create_drift_gen hR0RB2 hk spec
            (fun _ => rfl) rfl t.1 ![t.2.1, t.2.2] hpw hvp.symm
            (hAllB3 0 1 (by decide)) (hAllB3 0 2 (by decide))
            ω hProb hNotAb hNonempty hpO (fun i => by fin_cases i <;> assumption)
            hSlackAll hR1NN hPthinNN (fun i d => hR1Le _)
            (fun i => (hSlLe (![t.2.1, t.2.2] i) (by fin_cases i <;> assumption)).2) σ
          exact le_trans (mul_le_mul_of_nonneg_right (hwt t.2.2) (abs_nonneg _)) (by rw [one_mul]; exact hSingle)
      _ ≤ (∑ t ∈ T_op, oneStepPickProb spec k st t.1 *
            (2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + 2 * P_thin_max)) +
          (∑ t ∈ T_col, oneStepPickProb spec k st t.1) := by
          rw [show (∑ t ∈ T_col, oneStepPickProb spec k st t.1) =
              ∑ t ∈ T_op, if ¬ (t.1 ∉ band23KillerSet spec st t.2.1 ∧ t.1 ∉ band23KillerSet spec st t.2.2)
                then oneStepPickProb spec k st t.1 else 0 from Finset.sum_filter _ _,
              ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun t _ => ?_
          have hpNN := oneStepPickProb_nonneg spec k st t.1
          have hFacNN : 0 ≤ 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + 2 * P_thin_max := by positivity
          split_ifs with hNo
          · linarith
          · linarith [mul_nonneg hpNN hFacNN]
      _ ≤ (pickC1 * openTripCard) * (2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + 2 * P_thin_max) +
          p_col_max * allPlacedTripCard := by
          have hSum1 : (∑ t ∈ T_op, oneStepPickProb spec k st t.1 *
                (2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + 2 * P_thin_max)) =
              (pickC1 * openTripCard) * (2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + 2 * P_thin_max) := by
            have hEach : ∀ t ∈ T_op, oneStepPickProb spec k st t.1 = pickC1 := fun t ht =>
              hPickEq t.1 (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ht).2.1,
                (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1⟩)
            rw [← Finset.sum_mul, Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul, hCardTop]; ring
          rw [hSum1]; exact add_le_add le_rfl hColBound
  rw [hCondSplit]
  have hRearr :
      ((∑ t ∈ T_pl, wt t.2.2 * μ.condExp ℱ k (fun ω' => ind2 t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - ind2 t st σ) ω) +
       (∑ t ∈ T_op, wt t.2.2 * μ.condExp ℱ k (fun ω' => indS t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - indS t st σ) ω)) -
      ((metzlerOp rVec (egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃) σ -
          egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) + createTerm -
       (Δcell c₂ + Δcell B₃.cell) * egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ -
       ((∑ v ∈ stateLabeledOpenSet st B σ₃, wt v * deltaB3 v *
           (band3CollinearPairs RB2 v (st.placed ∩ C₁) (stateLabeledOpenSet st C₂ σ₂) : ℝ)) +
        (∑ w ∈ stateLabeledOpenSet st C₂ σ₂, deltaB3 w * egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w))) =
      ((∑ t ∈ T_pl, wt t.2.2 * μ.condExp ℱ k (fun ω' => ind2 t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - ind2 t st σ) ω) -
       ((metzlerOp rVec (egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃) σ -
           egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) -
        ((Δcell c₂ + Δcell B₃.cell) * egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ +
         ((∑ v ∈ stateLabeledOpenSet st B σ₃, wt v * deltaB3 v *
             (band3CollinearPairs RB2 v (st.placed ∩ C₁) (stateLabeledOpenSet st C₂ σ₂) : ℝ)) +
          (∑ w ∈ stateLabeledOpenSet st C₂ σ₂, deltaB3 w * egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w))))) +
      ((∑ t ∈ T_op, wt t.2.2 * μ.condExp ℱ k (fun ω' => indS t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - indS t st σ) ω) -
       createTerm) := by ring
  rw [hRearr]
  linarith [abs_add_le
    ((∑ t ∈ T_pl, wt t.2.2 * μ.condExp ℱ k (fun ω' => ind2 t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - ind2 t st σ) ω) -
     ((metzlerOp rVec (egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃) σ -
         egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) -
      ((Δcell c₂ + Δcell B₃.cell) * egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ +
       ((∑ v ∈ stateLabeledOpenSet st B σ₃, wt v * deltaB3 v *
           (band3CollinearPairs RB2 v (st.placed ∩ C₁) (stateLabeledOpenSet st C₂ σ₂) : ℝ)) +
        (∑ w ∈ stateLabeledOpenSet st C₂ σ₂, deltaB3 w * egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w)))))
    ((∑ t ∈ T_op, wt t.2.2 * μ.condExp ℱ k (fun ω' => indS t (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - indS t st σ) ω) -
     createTerm),
    hSurvBound, hCreateBound]

/-! ### 4. Exact Linearized Reference Creation Cancellation & One-Step `egloWhRho` Increments -/

/-- Exact sum of `egloTR` over `σ₁`: isolates the `egloWhRho` creation increment identically! -/
theorem sum_egloTR_over_sig1_eq {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) (σ₂ σ₃ : Band1StateSig R0) :
    let qHat1 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁
    let q2 := band1SigProbStep M_dir n k c₂ σ₂ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂
    let q3 := band1SigProbStep M_dir n k B₃.cell σ₃ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell
    (∑ σ₁ : Band1StateSig R0, egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃) =
      (egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * qHat1 +
       ∑ ij : Fin m × Fin m,
         egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
           egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₁, ij.1, ij.2⟩) * q2 * q3 +
      qHat1 * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
          egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st B₃ σ₃ * q2 +
        (∑ ij : Fin m × Fin m,
          egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂) * q3) := by
  intro qHat1 q2 q3
  let qSl1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁
  have hSumQ1 : (∑ σ₁ : Band1StateSig R0, band1SigProbStep M_dir n k c₁ σ₁ * qSl1) = qHat1 := by
    rw [← Finset.sum_mul, sum_band1SigProbStep_eq_prod k c₁]; rfl
  unfold egloTR
  simp_rw [Finset.sum_add_distrib]
  have h1 : (∑ σ₁ : Band1StateSig R0, egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (band1SigProbStep M_dir n k c₁ σ₁ * qSl1) * q2 * q3) =
      egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * qHat1 * q2 * q3 := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hSumQ1]
  have h2 : (∑ σ₁ : Band1StateSig R0, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st B₃ σ₃ * (band1SigProbStep M_dir n k c₁ σ₁ * qSl1) * q2) =
      qHat1 * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st B₃ σ₃ * q2) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hSumQ1]; ring
  have h3 : (∑ σ₁ : Band1StateSig R0, (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂) *
        (band1SigProbStep M_dir n k c₁ σ₁ * qSl1) * q3) =
      qHat1 * ((∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂) * q3) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hSumQ1]; ring
  have h4 : (∑ σ₁ : Band1StateSig R0, (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₁, ij.1, ij.2⟩ σ₁) * q2 * q3) =
      (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₁, ij.1, ij.2⟩) * q2 * q3 := by
    have hInner : (∑ ij : Fin m × Fin m, ∑ σ₁ : Band1StateSig R0,
          egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
            egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₁, ij.1, ij.2⟩ σ₁) =
        ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₁, ij.1, ij.2⟩ :=
      Finset.sum_congr rfl fun ij _ => by rw [← Finset.mul_sum]; rfl
    rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_comm, hInner]
  change _ + _ + _ + _ = _
  rw [h1, h2, h3, h4]; ring

/-- Exact sum of `egloTRHat` over `σ₁`: isolates the `egloWhRhoHat` creation increment identically! -/
theorem sum_egloTRHat_over_sig1_eq {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) (σ₂ σ₃ : Band1StateSig R0)
    (a : NonTrivCharIdx D₀) (isIm : Bool) :
    let qHat1 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁
    let q2 := band1SigProbStep M_dir n k c₂ σ₂ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂
    let q3 := band1SigProbStep M_dir n k B₃.cell σ₃ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell
    (∑ σ₁ : Band1StateSig R0, egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm) =
      (∑ ij : Fin m × Fin m,
        egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          (∑ σ₁ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm)) * q2 * q3 +
      qHat1 * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
          egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm * q2 +
        (∑ ij : Fin m × Fin m,
          egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm) * q3) := by
  intro qHat1 q2 q3
  let qSl1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁
  have hSumQ1 : (∑ σ₁ : Band1StateSig R0, band1SigProbStep M_dir n k c₁ σ₁ * qSl1) = qHat1 := by
    rw [← Finset.sum_mul, sum_band1SigProbStep_eq_prod k c₁]; rfl
  unfold egloTRHat
  simp_rw [Finset.sum_add_distrib]
  have h1 : (∑ σ₁ : Band1StateSig R0, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
        egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm * (band1SigProbStep M_dir n k c₁ σ₁ * qSl1) * q2) =
      qHat1 * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm * q2) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hSumQ1]; ring
  have h2 : (∑ σ₁ : Band1StateSig R0, (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm) *
        (band1SigProbStep M_dir n k c₁ σ₁ * qSl1) * q3) =
      qHat1 * ((∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm) * q3) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hSumQ1]; ring
  have h3 : (∑ σ₁ : Band1StateSig R0, (∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        egloQHat hn R0 M_dir hm D₀ st ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm) * q2 * q3) =
      (∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        (∑ σ₁ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm)) * q2 * q3 := by
    have hInner : (∑ ij : Fin m × Fin m, ∑ σ₁ : Band1StateSig R0,
          egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
            egloQHat hn R0 M_dir hm D₀ st ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm) =
        ∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          (∑ σ₁ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm) :=
      Finset.sum_congr rfl fun ij _ => by rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_comm, hInner]
  change _ + _ + _ = _
  rw [h1, h2, h3]; ring

/-- Exact one-step increment of `egloWhRho` along any trajectory `ω`. -/
lemma egloWhRho_step_sub {n N j : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (hj : j < N)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let stj := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let Qj := ((stj.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ)
    let qHat1 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c₁
    egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
        (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) c₁ c₂ B₃ -
      egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
        (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) c₁ c₂ B₃ =
      if c₁ ∈ spec.A_cur j then
        if Qj = 0 then 0 else
          (spec.pCell j c₁ / Qj) *
            (egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * qHat1 +
             ∑ ij : Fin m × Fin m,
               egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                 egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 j stj ⟨c₁, ij.1, ij.2⟩)
      else 0 := by
  dsimp only
  unfold egloWhRho
  rw [Fin.sum_univ_castSucc]
  exact add_sub_cancel_left _ _

/-- Exact one-step increment of `egloWhRhoHat` along any trajectory `ω`. -/
lemma egloWhRhoHat_step_sub {n N j : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (hj : j < N)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (a : NonTrivCharIdx D₀) (isIm : Bool) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let stj := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let Qj := ((stj.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ)
    egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
        (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) c₁ c₂ B₃ a isIm -
      egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
        (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) c₁ c₂ B₃ a isIm =
      if c₁ ∈ spec.A_cur j then
        if Qj = 0 then 0 else
          (spec.pCell j c₁ / Qj) *
            (∑ ij : Fin m × Fin m,
              egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                (∑ σ₁ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ stj ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm))
      else 0 := by
  dsimp only
  unfold egloWhRhoHat
  rw [Fin.sum_univ_castSucc]
  exact add_sub_cancel_left _ _

/-- Exact one-step increment of `unifiedStepCellDensityGen / n`. -/
lemma unifiedStepCellDensity_step_sub {n j R0 : ℕ} (hn : 0 < n) (c₁ : PaperRefinedCell R0) :
    unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) n (j + 1) c₁ / (n : ℝ) -
      unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) n j c₁ / (n : ℝ) =
      unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n j) c₁ / ((n : ℝ) ^ 2) := by
  unfold unifiedStepCellDensityGen
  rw [Finset.sum_range_succ]
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  field_simp [hnPos.ne']; ring

end NoThreeInLine.Closure
