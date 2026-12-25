import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloRSDriftFull

/-!
# Concrete `I_glo` Assembled 1-Step Normalized Drift Bounds (`ConcreteGloRSStepDrifts`)

Completes the exact assembled 1-step normalized drift bounds (`hStepDrift`) required by
`concretePaperSpecFull_prodMetzler_truncated_firstFailure_tail_var` for all four `I_glo`
Band-3 triple processes (`R_k, R̂_k, S_k, Ŝ_k`) with **ZERO `sorry`, ZERO `native_decide`,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Polymorphic Helpers**:
   - `metzlerOp_sub_id_add`, `metzlerOp_sub_id_const_mul`, `metzlerOp_sub_id_sum`;
   - `condExp_norm_step_eq`: exact identity
     `(1/q₁) * E[X' - X | ℱ_k] + (1/q₁ - 1/q₀) * X = E[X'/q₁ - X/q₀ | ℱ_k]`;
   - `weightedSum_egloWeightedDelta_norm_oneStep_drift`: unified `L¹` drift + `L¹` norm +
     `L¹` expected-increment bundle for any weighted sum of normalized micro-cell factors.
2. **Assembled 1-Step Normalized Drift Bounds**:
   - `egloR_stepDrift_le` (`R_k = egloROpen - egloTR`);
   - `egloRHat_stepDrift_le` (`R̂_k = egloRHat - egloTRHat`);
   - `egloS_stepDrift_le` (`S_k = egloSOpen - egloTSClean`);
   - `egloSHat_stepDrift_le` (`Ŝ_k = egloSHat - egloTSHat`).
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Polymorphic Linearity, Normalized-Step & Weighted-Sum Drift Helpers -/

lemma sd_pos_of_ge3 {n : ℕ} (hn3 : 3 ≤ n) : 0 < n := by omega

lemma sd_condExp_sub {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω)
    (ℱ : FinFiltration Ω) (k : ℕ) (f g : Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ k (fun ω' => f ω' - g ω') ω = μ.condExp ℱ k f ω - μ.condExp ℱ k g ω := by
  have hEq : (fun ω' => f ω' - g ω') = fun ω' => f ω' + (-1 : ℝ) * g ω' := funext fun ω' => by ring
  rw [hEq, μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k]; ring

lemma sd_condExp_finset_sum {Ω ι : Type*} [Fintype Ω] (μ : FinProbSpace Ω)
    (ℱ : FinFiltration Ω) (k : ℕ) (s : Finset ι) (f : ι → Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ k (fun ω' => ∑ i ∈ s, f i ω') ω = ∑ i ∈ s, μ.condExp ℱ k (f i) ω := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]; unfold FinProbSpace.condExp; split_ifs <;> simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]; rw [μ.condExp_add ℱ k, ih]

lemma sd_condExp_congr_fiber {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω)
    (ℱ : FinFiltration Ω) (k : ℕ) (ω : Ω) (f g : Ω → ℝ)
    (hEq : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → f ω' = g ω') :
    μ.condExp ℱ k f ω = μ.condExp ℱ k g ω := by
  unfold FinProbSpace.condExp
  split_ifs with h0
  · rfl
  · congr 1; refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
    · simp only [hH, ↓reduceIte, hEq ω' hH]
    · simp only [hH, ↓reduceIte]

lemma metzlerOp_sub_id_add {D : Type*} [Fintype D] [DecidableEq D]
    (r : D → ℝ) (f g : (D → Bool) → ℝ) (σ : D → Bool) :
    metzlerOp r (fun τ => f τ + g τ) σ - (f σ + g σ) =
      (metzlerOp r f σ - f σ) + (metzlerOp r g σ - g σ) := by
  rw [metzlerOp_sub_id_eq, metzlerOp_sub_id_eq, metzlerOp_sub_id_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring

lemma metzlerOp_sub_id_sub {D : Type*} [Fintype D] [DecidableEq D]
    (r : D → ℝ) (f g : (D → Bool) → ℝ) (σ : D → Bool) :
    metzlerOp r (fun τ => f τ - g τ) σ - (f σ - g σ) =
      (metzlerOp r f σ - f σ) - (metzlerOp r g σ - g σ) := by
  rw [metzlerOp_sub_id_eq, metzlerOp_sub_id_eq, metzlerOp_sub_id_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring

lemma metzlerOp_sub_id_const_mul {D : Type*} [Fintype D] [DecidableEq D]
    (r : D → ℝ) (a : ℝ) (f : (D → Bool) → ℝ) (σ : D → Bool) :
    metzlerOp r (fun τ => a * f τ) σ - a * f σ = a * (metzlerOp r f σ - f σ) := by
  rw [metzlerOp_sub_id_eq, metzlerOp_sub_id_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring

lemma metzlerOp_sub_id_sum {D ι : Type*} [Fintype D] [DecidableEq D]
    (r : D → ℝ) (s : Finset ι) (f : ι → (D → Bool) → ℝ) (σ : D → Bool) :
    metzlerOp r (fun τ => ∑ i ∈ s, f i τ) σ - (∑ i ∈ s, f i σ) =
      ∑ i ∈ s, (metzlerOp r (f i) σ - f i σ) := by
  rw [metzlerOp_sub_id_eq]
  simp_rw [metzlerOp_sub_id_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  by_cases hd : σ d = true
  · simp only [hd, ↓reduceIte, Finset.sum_sub_distrib]
  · simp only [hd, ↓reduceIte, Bool.false_eq_true, zero_sub, Finset.sum_neg_distrib]

/-- Exact normalized-step conditional-expectation telescoping identity! -/
lemma condExp_norm_step_eq {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω)
    (ℱ : FinFiltration Ω) (k : ℕ) (ω : Ω) (hFib : μ.fiberProb ℱ k ω ≠ 0)
    (X_cur X_next : Ω → ℝ) (hMeas : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → X_cur ω' = X_cur ω)
    {q0 q1 : ℝ} (hq0 : q0 ≠ 0) (hq1 : q1 ≠ 0) :
    (1 / q1) * μ.condExp ℱ k (fun ω' => X_next ω' - X_cur ω') ω + (1 / q1 - 1 / q0) * X_cur ω =
      μ.condExp ℱ k (fun ω' => X_next ω' / q1 - X_cur ω' / q0) ω := by
  have hCong := sd_condExp_congr_fiber μ ℱ k ω
    (fun ω' => X_next ω' / q1 - X_cur ω' / q0)
    (fun ω' => (1 / q1) * (X_next ω' - X_cur ω') + (1 / q1 - 1 / q0) * X_cur ω)
    (fun ω' hH => by rw [hMeas ω' hH]; field_simp [hq0, hq1]; ring)
  rw [hCong, μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k, μ.condExp_const ℱ k _ ω hFib]

lemma band1BlockTargetRate_nonneg_sd (M_dir n k : ℕ) (d : ℤ × ℤ) (b : ℤ) :
    0 ≤ band1BlockTargetRate M_dir n k d b := by
  unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
  have hNum := (band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    M_dir (certStageOfStep n k) d b).le
  have hu0 := band1ParamOfLoad_nonneg (band1CumLoadStepGen (gridTreeGet certStageGrid)
    (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d b)
  have hDen : 0 ≤ betaTotOf (band1ParamOfLoad (band1CumLoadStepGen (gridTreeGet certStageGrid)
      (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d b)) * (n : ℝ) := by
    unfold betaTotOf; positivity
  exact div_nonneg hNum hDen

/-- **UNIFIED POLYMORPHIC WEIGHTED-SUM MICRO-CELL DRIFT BUNDLE**:
    Simultaneously supplies ALL THREE hypotheses (`hUDrift`, `hUCard`, `hUΔCard`) required by
    `condExp_prod3_fluct*` and `condExp_prod2_fluct*` for ANY finite weighted sum of normalized
    micro-cell factors! -/
theorem weightedSum_egloWeightedDelta_norm_oneStep_drift
    {n N k R0 M_dir RB2 : ℕ} {ι : Type*} [Fintype ι]
    (hn3 : 3 ≤ n) (hR0RB2 : R0 ≤ RB2) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1) (subBase : Bool)
    (c : PaperRefinedCell R0) (w : ι → ℝ) (A : ι → Finset (Fin n × Fin n))
    (hASub : ∀ i : ι, A i ⊆ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hLiveCell : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c,
      let spec := concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      v ∈ spec.livePts k ∧
      band2DelProb spec k st v ≤ spec.hLowMax k ∧
      (spec.hLowMax k - band2DelProb spec k st v) + spec.pSub k v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {W_cap Q_min R1_max H_sl_max P_thin_max c_cap L Δ_max δ_Y : ℝ}
    (hQPos : 0 < Q_min) (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max)
    (hcPos : 0 < c_cap) (hLPos : 0 < L) (hΔ1 : Δ_max ≤ 1) (hδY0 : 0 ≤ δ_Y)
    (hQGe : ∀ c' ∈ (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      Q_min ≤ (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).cellPts c').card : ℝ))
    (hR1Le : ∀ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c.band1Band d) ≤ R1_max)
    (hSlLe : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c,
      let spec := concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st v + band3DelProb spec k st v ≤ H_sl_max ∧
      pThinOfState spec k st v ≤ P_thin_max)
    (hCapNext : ∀ d : PaperBand1DirIdx R0,
      band1CumLoadStep M_dir n (k + 1) d.1 (c.band1Band d) ≤ 2 - c_cap)
    (hRateLeL : ∀ d : PaperBand1DirIdx R0,
      band1TildeLambda M_dir (certStageOfStep n k) d.1 (c.band1Band d) ≤ L)
    (hΔLe :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (hWtot : (∑ i : ι, |w i| * ((A i).card : ℝ)) ≤ W_cap)
    (hOpen : (∑ i : ι, |w i| * (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ A i).card : ℝ)) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c)
    (hDeltaB3 : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c,
      let spec := concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      |band3DelProb spec k st v -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_Y) :
    let hn : 0 < n := sd_pos_of_ge3 hn3
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n k d.1 (c.band1Band d)
    let qSl : ℕ → ℝ := fun t => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let U_cur : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Band1StateSig R0 → ℝ := fun ω' τ =>
      ∑ i : ι, w i * (weightedStateOpenCount wt (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) (A i) τ / qSl k -
        (if subBase then ((A i).card : ℝ) * band1SigProbStep M_dir n k c τ else 0))
    let U_next : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Band1StateSig R0 → ℝ := fun ω' τ =>
      ∑ i : ι, w i * (weightedStateOpenCount wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (A i) τ / qSl (k + 1) -
        (if subBase then ((A i).card : ℝ) * band1SigProbStep M_dir n (k + 1) c τ else 0))
    let deltaB3 : (Fin n × Fin n) → ℝ := fun v =>
      band3DelProb spec k st v -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))
    let δ_sum : Band1StateSig R0 → ℝ := fun τ =>
      (1 / qSl (k + 1)) * ∑ i : ι, w i * ∑ v ∈ stateLabeledOpenSet st (A i) τ, wt v * deltaB3 v
    let D_card : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let card1D : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    let D1 : ℕ := Fintype.card (PaperBand1DirIdx R0) + 1
    let pairCap1 : ℝ := 2 / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
    let e1 : ℝ := 4 * (L / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L / (c_cap * (n : ℝ)) + e1
    let errE : ℝ := D_card * e1 + (D_card * stepB) ^ 2
    let e_single : ℝ := H_sl_max * P_thin_max + 2 * ((D1 : ℝ) ^ 3) * pairCap1 +
      (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δ_max ^ 2 + 2 * Δ_max * (D_card * R1_max)
    let E_drift : ℝ := (6 * card1D * e_single + (if subBase then card1D * errE else 0)) * W_cap
    (∑ τ : Band1StateSig R0,
      |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω -
        ((metzlerOp rC (U_cur ω) τ - U_cur ω τ) - δ_sum τ)|) ≤ E_drift ∧
    (∑ τ : Band1StateSig R0, |U_cur ω τ|) ≤ 3 * W_cap ∧
    (∑ τ : Band1StateSig R0, |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω|) ≤
      E_drift + (6 * (D_card * R1_max) + 6 * δ_Y) * W_cap := by
  intro hn spec μ ℱ st rC qSl U_cur U_next deltaB3 δ_sum D_card card1D D1 pairCap1 e1 stepB errE e_single E_drift
  have hQSlPos : ∀ t, 0 < qSl t := fun _ => Real.exp_pos _
  have hRat := concreteQSlHatGen_step_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c (le_trans hΔLe hΔ1)
  dsimp only at hRat
  have hΔ0 : 0 ≤ Δ_max := le_trans hRat.1 hΔLe
  have hRat3 : qSl k / qSl (k + 1) ≤ 3 := by linarith [hRat.2.2.2.2.2, hΔLe, hΔ1]
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hESingle0 : 0 ≤ e_single := by dsimp only [e_single, pairCap1]; unfold certAlphaDiscStepLip; positivity
  have hErrE0 : 0 ≤ errE := by dsimp only [errE, e1, stepB]; positivity
  have hOpenDivNext : (1 / qSl (k + 1)) * (∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) ≤ 6 * W_cap := by
    have hOk : (∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) / qSl k ≤ 2 * W_cap := (div_le_iff₀ (hQSlPos k)).mpr hOpen
    have hEq : (1 / qSl (k + 1)) * (∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) =
        ((∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) / qSl k) * (qSl k / qSl (k + 1)) := by
      rw [one_div_mul_eq_div, div_mul_div_comm, mul_comm (qSl k) (qSl (k + 1)), mul_div_mul_right _ _ (hQSlPos k).ne']
    rw [hEq]
    calc _ ≤ (2 * W_cap) * 3 :=
          mul_le_mul hOk hRat3 (div_nonneg (hQSlPos k).le (hQSlPos (k + 1)).le)
            (le_trans (div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (hQSlPos k).le) hOk)
      _ = 6 * W_cap := by ring
  -- (2) `hUCard`: direct from `weightedSum_egloNormFactor_sum_abs_le`!
  have hCard : (∑ τ : Band1StateSig R0, |U_cur ω τ|) ≤ 3 * W_cap :=
    weightedSum_egloNormFactor_sum_abs_le hn C0 uMax eta1 wt hwt subBase c w A st hWtot hOpen
  -- (1) `hUDrift`: linearity + `egloWeightedDelta_norm_oneStep_drift` per `i` and `τ`!
  let Ui : ι → ℕ → FullProcessState n (PaperBand1LineIdx n R0) → Band1StateSig R0 → ℝ := fun i t s τ =>
    weightedStateOpenCount wt s (A i) τ / qSl t -
      (if subBase then ((A i).card : ℝ) * band1SigProbStep M_dir n t c τ else 0)
  have hDrift : (∑ τ : Band1StateSig R0,
      |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω -
        ((metzlerOp rC (U_cur ω) τ - U_cur ω τ) - δ_sum τ)|) ≤ E_drift := by
    have hPerSig : ∀ τ : Band1StateSig R0,
        |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω -
          ((metzlerOp rC (U_cur ω) τ - U_cur ω τ) - δ_sum τ)| ≤
        (6 * e_single + (if subBase then errE else 0)) * W_cap := by
      intro τ
      have hCondEq : μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω =
          ∑ i : ι, w i * μ.condExp ℱ k (fun ω' => Ui i (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) τ - Ui i k st τ) ω := by
        have h1 := sd_condExp_congr_fiber μ ℱ k ω
          (fun ω' => U_next ω' τ - U_cur ω' τ)
          (fun ω' => ∑ i : ι, w i * (Ui i (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) τ - Ui i k st τ))
          (fun ω' hH => by
            have hK : ω' ⟨k, Nat.lt_succ_of_le hk.le⟩ = st := congrFun hH ⟨k, by omega⟩
            dsimp only [U_next, U_cur, Ui]; rw [hK, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring)
        rw [h1, sd_condExp_finset_sum]
        exact Finset.sum_congr rfl fun i _ => μ.condExp_const_mul ℱ k _ _ ω
      have hMetEq : metzlerOp rC (U_cur ω) τ - U_cur ω τ =
          ∑ i : ι, w i * (metzlerOp rC (Ui i k st) τ - Ui i k st τ) := by
        have hF : U_cur ω = fun σ => ∑ i : ι, (fun σ' => w i * Ui i k st σ') σ := rfl
        rw [hF, metzlerOp_sub_id_sum]
        exact Finset.sum_congr rfl fun i _ => metzlerOp_sub_id_const_mul rC (w i) (Ui i k st) τ
      have hDelEq : δ_sum τ = ∑ i : ι, w i * ((1 / qSl (k + 1)) * ∑ v ∈ stateLabeledOpenSet st (A i) τ, wt v * deltaB3 v) := by
        dsimp only [δ_sum]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hCondEq, hMetEq, hDelEq, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      calc |∑ i : ι, _|
          ≤ ∑ i : ι, |w i| * |μ.condExp ℱ k (fun ω' => Ui i (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) τ - Ui i k st τ) ω -
              ((metzlerOp rC (Ui i k st) τ - Ui i k st τ) -
               (1 / qSl (k + 1)) * ∑ v ∈ stateLabeledOpenSet st (A i) τ, wt v * deltaB3 v)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
            have hEq : w i * μ.condExp ℱ k (fun ω' => Ui i (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) τ - Ui i k st τ) ω -
                (w i * (metzlerOp rC (Ui i k st) τ - Ui i k st τ) -
                 w i * ((1 / qSl (k + 1)) * ∑ v ∈ stateLabeledOpenSet st (A i) τ, wt v * deltaB3 v)) =
                w i * (μ.condExp ℱ k (fun ω' => Ui i (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) τ - Ui i k st τ) ω -
                  ((metzlerOp rC (Ui i k st) τ - Ui i k st τ) -
                   (1 / qSl (k + 1)) * ∑ v ∈ stateLabeledOpenSet st (A i) τ, wt v * deltaB3 v)) := by ring
            rw [hEq, abs_mul]
        _ ≤ ∑ i : ι, (e_single * ((1 / qSl (k + 1)) * (|w i| * ((st.openSet ∩ A i).card : ℝ))) +
              (if subBase then errE else 0) * (|w i| * ((A i).card : ℝ))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := egloWeightedDelta_norm_oneStep_drift hn3 hR0RB2 hk hC0 huMax heta1 wt hwt subBase c (A i)
              (hASub i) ω hProb hNotAb hNonempty
              (fun v hv => (hLiveCell v (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hASub i (Finset.mem_inter.mp hv).2⟩)).1)
              (fun v hv => (hLiveCell v (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hASub i (Finset.mem_inter.mp hv).2⟩)).2.1)
              (fun v hv => (hLiveCell v (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hASub i (Finset.mem_inter.mp hv).2⟩)).2.2)
              hSlackAll hQPos hR1NN hHslNN hPthinNN hcPos hLPos hQGe hR1Le
              (fun v hv => hSlLe v (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hASub i (Finset.mem_inter.mp hv).2⟩))
              hCapNext hRateLeL (le_trans hΔLe hΔ1) τ
            dsimp only at h1
            set Δ_c : ℝ := (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
                (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
              concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
                (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ)
            have hΔSq : Δ_c ^ 2 ≤ Δ_max ^ 2 := sq_le_sq' (by linarith [hRat.1, hΔ0]) hΔLe
            have hΔLin : 2 * Δ_c * (D_card * R1_max) ≤ 2 * Δ_max * (D_card * R1_max) :=
              mul_le_mul_of_nonneg_right (by linarith [hΔLe]) (mul_nonneg (Nat.cast_nonneg _) hR1NN)
            have hTermLe : (1 / qSl (k + 1)) * ((st.openSet ∩ A i).card : ℝ) *
                (H_sl_max * P_thin_max + 2 * ((D1 : ℝ) ^ 3) * pairCap1 +
                  (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) +
                  Δ_c ^ 2 + 2 * Δ_c * (D_card * R1_max)) ≤
                ((1 / qSl (k + 1)) * ((st.openSet ∩ A i).card : ℝ)) * e_single :=
              mul_le_mul_of_nonneg_left (by dsimp only [e_single]; linarith)
                (mul_nonneg (one_div_nonneg.mpr (hQSlPos (k + 1)).le) (Nat.cast_nonneg _))
            have hBase : (if subBase then ((A i).card : ℝ) * errE else 0) =
                (if subBase then errE else 0) * ((A i).card : ℝ) := by cases subBase <;> simp [mul_comm]
            have hIn : |μ.condExp ℱ k (fun ω' => Ui i (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) τ - Ui i k st τ) ω -
                ((metzlerOp rC (Ui i k st) τ - Ui i k st τ) -
                 (1 / qSl (k + 1)) * ∑ v ∈ stateLabeledOpenSet st (A i) τ, wt v * deltaB3 v)| ≤
                ((1 / qSl (k + 1)) * ((st.openSet ∩ A i).card : ℝ)) * e_single +
                (if subBase then errE else 0) * ((A i).card : ℝ) := by linarith
            calc _ ≤ |w i| * (((1 / qSl (k + 1)) * ((st.openSet ∩ A i).card : ℝ)) * e_single +
                    (if subBase then errE else 0) * ((A i).card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hIn (abs_nonneg _)
              _ = _ := by ring
        _ = e_single * ((1 / qSl (k + 1)) * ∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) +
            (if subBase then errE else 0) * ∑ i : ι, |w i| * ((A i).card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ e_single * (6 * W_cap) + (if subBase then errE else 0) * W_cap :=
            add_le_add (mul_le_mul_of_nonneg_left hOpenDivNext hESingle0)
              (mul_le_mul_of_nonneg_left hWtot (by cases subBase <;> simp [hErrE0]))
        _ = (6 * e_single + (if subBase then errE else 0)) * W_cap := by ring
    calc ∑ τ : Band1StateSig R0, _
        ≤ ∑ _τ : Band1StateSig R0, ((6 * e_single + (if subBase then errE else 0)) * W_cap) :=
          Finset.sum_le_sum fun τ _ => hPerSig τ
      _ = card1D * ((6 * e_single + (if subBase then errE else 0)) * W_cap) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = E_drift := by dsimp only [E_drift]; cases subBase <;> simp <;> ring
  -- (3) `hUΔCard`: 10-line triangle inequality from `hDrift`, `hCard`, `sum_abs_metzlerOp_sub_le`, and `∑ |δ_sum|`!
  have hΔCard : (∑ τ : Band1StateSig R0, |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω|) ≤
      E_drift + (6 * (D_card * R1_max) + 6 * δ_Y) * W_cap := by
    have hMet : (∑ τ : Band1StateSig R0, |metzlerOp rC (U_cur ω) τ - U_cur ω τ|) ≤ 6 * (D_card * R1_max) * W_cap := by
      have hM := metzlerOp_sum_abs_sub_le rC (fun d => band1BlockTargetRate_nonneg_sd M_dir n k d.1 (c.band1Band d)) (U_cur ω)
      have hSumR : (∑ d : PaperBand1DirIdx R0, rC d) ≤ D_card * R1_max := by
        calc _ ≤ ∑ _d : PaperBand1DirIdx R0, R1_max := Finset.sum_le_sum fun d _ => hR1Le d
          _ = D_card * R1_max := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc _ ≤ 2 * (∑ d : PaperBand1DirIdx R0, rC d) * (∑ τ, |U_cur ω τ|) := hM
        _ ≤ 2 * (D_card * R1_max) * (3 * W_cap) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hSumR zero_le_two) hCard
              (Finset.sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) hR1NN))
        _ = 6 * (D_card * R1_max) * W_cap := by ring
    have hDel : (∑ τ : Band1StateSig R0, |δ_sum τ|) ≤ 6 * δ_Y * W_cap := by
      calc ∑ τ : Band1StateSig R0, |δ_sum τ|
          ≤ ∑ τ : Band1StateSig R0, (1 / qSl (k + 1)) * ∑ i : ι, |w i| *
              ∑ v ∈ stateLabeledOpenSet st (A i) τ, δ_Y := by
            refine Finset.sum_le_sum fun τ _ => ?_
            dsimp only [δ_sum]; rw [abs_mul, abs_of_pos (one_div_pos.mpr (hQSlPos (k + 1)))]
            refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_))
              (one_div_nonneg.mpr (hQSlPos (k + 1)).le)
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v hv => ?_)) (abs_nonneg _)
            rw [abs_mul]
            have hvC : v ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c :=
              Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1,
                hASub i (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2⟩
            have hdv : |deltaB3 v| ≤ δ_Y := hDeltaB3 v hvC
            calc |wt v| * |deltaB3 v| ≤ 1 * δ_Y := mul_le_mul (hwt v) hdv (abs_nonneg _) zero_le_one
              _ = δ_Y := one_mul δ_Y
        _ = δ_Y * ((1 / qSl (k + 1)) * ∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) := by
            rw [← Finset.mul_sum]
            have hSwap : (∑ τ : Band1StateSig R0, ∑ i : ι, |w i| * ∑ _v ∈ stateLabeledOpenSet st (A i) τ, δ_Y) =
                δ_Y * ∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ) := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.mul_sum]
              have hCardS : (∑ τ : Band1StateSig R0, ∑ _v ∈ stateLabeledOpenSet st (A i) τ, δ_Y) =
                  δ_Y * ((st.openSet ∩ A i).card : ℝ) := by
                have h1 : (∑ τ : Band1StateSig R0, ∑ _v ∈ stateLabeledOpenSet st (A i) τ, δ_Y) =
                    (∑ τ : Band1StateSig R0, ((stateLabeledOpenSet st (A i) τ).card : ℝ)) * δ_Y := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun τ _ => by rw [Finset.sum_const, nsmul_eq_mul]
                rw [h1, mul_comm]; refine congrArg (δ_Y * ·) ?_; exact_mod_cast sum_stateLabeledOpenSet_card st (A i)
              rw [hCardS]; ring
            rw [hSwap]; ring
        _ ≤ δ_Y * (6 * W_cap) := mul_le_mul_of_nonneg_left hOpenDivNext hδY0
        _ = 6 * δ_Y * W_cap := by ring
    have hTri : ∀ τ : Band1StateSig R0,
        |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω| ≤
        |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω -
          ((metzlerOp rC (U_cur ω) τ - U_cur ω τ) - δ_sum τ)| +
        |metzlerOp rC (U_cur ω) τ - U_cur ω τ| + |δ_sum τ| := fun τ => by
      set a := μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω
      set b := metzlerOp rC (U_cur ω) τ - U_cur ω τ
      set d := δ_sum τ
      have hId : a = (a - (b - d)) + (b - d) := by ring
      calc |a| ≤ |a - (b - d)| + |b - d| := by
            conv_lhs => rw [hId]
            exact abs_add_le (a - (b - d)) (b - d)
        _ ≤ |a - (b - d)| + (|b| + |d|) := add_le_add le_rfl (abs_sub b d)
        _ = _ := by ring
    calc ∑ τ, |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω|
        ≤ (∑ τ, |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω -
            ((metzlerOp rC (U_cur ω) τ - U_cur ω τ) - δ_sum τ)|) +
          (∑ τ, |metzlerOp rC (U_cur ω) τ - U_cur ω τ|) + (∑ τ, |δ_sum τ|) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun τ _ => hTri τ
      _ ≤ _ := by
          have hS := add_le_add (add_le_add hDrift hMet) hDel
          refine le_trans hS (le_of_eq ?_); ring
  exact ⟨hDrift, hCard, hΔCard⟩

/-! ### 2. Assembled 1-Step Normalized Drift Bounds for `R_k`, `R̂_k`, `S_k`, `Ŝ_k` -/

lemma sum_microSubCellPts_stateLabeledOpenSet {n R0 M_dir m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (c : PaperRefinedCell R0)
    (σ : Band1StateSig R0) (f : (Fin n × Fin n) → ℝ) :
    (∑ ij : Fin m × Fin m, ∑ u ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) σ, f u) =
    ∑ u ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c) σ, f u := by
  have hDisj : ((Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).PairwiseDisjoint
      (fun ij => stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) σ) := by
    intro a _ b _ hNe
    rw [Function.onFun, Finset.disjoint_left]; intro u hua hub
    have hD := microSubCellPts_disjoint hn R0 M_dir hm (B₁ := ⟨c, a.1, a.2⟩) (B₂ := ⟨c, b.1, b.2⟩)
      (fun h => hNe (Prod.ext (congrArg MicroSubCell.ix h) (congrArg MicroSubCell.iy h)))
    exact Finset.disjoint_left.mp hD
      (Finset.mem_inter.mp (Finset.mem_filter.mp hua).1).2
      (Finset.mem_inter.mp (Finset.mem_filter.mp hub).1).2
  have hBi : (Finset.univ : Finset (Fin m × Fin m)).biUnion
      (fun ij => stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) σ) =
      stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c) σ := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨ij, ⟨huO, huM⟩, hSig⟩
      exact ⟨⟨huO, microSubCellPts_subset_cell hn R0 M_dir hm ⟨c, ij.1, ij.2⟩ huM⟩, hSig⟩
    · rintro ⟨⟨huO, huC⟩, hSig⟩
      rw [← biUnion_microSubCellPts_eq_cell hn R0 M_dir hm c] at huC
      rcases Finset.mem_biUnion.mp huC with ⟨ij, _, huM⟩
      exact ⟨ij, ⟨huO, huM⟩, hSig⟩
  rw [← Finset.sum_biUnion hDisj, hBi]

lemma sd_deltaB3_sum_abs_le {n k R0 M_dir RB2 : ℕ} {ι : Type*} [Fintype ι]
    (hn3 : 3 ≤ n) {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1)
    (c : PaperRefinedCell R0) (w : ι → ℝ) (A : ι → Finset (Fin n × Fin n))
    (hASub : ∀ i : ι, A i ⊆ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (deltaB3 : (Fin n × Fin n) → ℝ) {W_cap Δ_max δ_Y : ℝ} (hΔ1 : Δ_max ≤ 1) (hδY0 : 0 ≤ δ_Y)
    (hΔLe :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (hOpen : (∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c)
    (hDeltaB3 : ∀ v ∈ st.openSet ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c, |deltaB3 v| ≤ δ_Y) :
    let hn : 0 < n := sd_pos_of_ge3 hn3
    let qSl : ℕ → ℝ := fun t => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    (∑ τ : Band1StateSig R0, |(1 / qSl (k + 1)) * ∑ i : ι, w i * ∑ v ∈ stateLabeledOpenSet st (A i) τ, wt v * deltaB3 v|) ≤
      6 * δ_Y * W_cap := by
  intro hn qSl
  have hQPos : ∀ t, 0 < qSl t := fun _ => Real.exp_pos _
  have hRat := concreteQSlHatGen_step_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c (le_trans hΔLe hΔ1)
  dsimp only at hRat
  have hRat3 : qSl k / qSl (k + 1) ≤ 3 := by linarith [hRat.2.2.2.2.2, hΔLe, hΔ1]
  have hOpenDivNext : (1 / qSl (k + 1)) * (∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) ≤ 6 * W_cap := by
    have hOk : (∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) / qSl k ≤ 2 * W_cap := (div_le_iff₀ (hQPos k)).mpr hOpen
    have hEq : (1 / qSl (k + 1)) * (∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) =
        ((∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) / qSl k) * (qSl k / qSl (k + 1)) := by
      rw [one_div_mul_eq_div, div_mul_div_comm, mul_comm (qSl k) (qSl (k + 1)), mul_div_mul_right _ _ (hQPos k).ne']
    rw [hEq]
    calc _ ≤ (2 * W_cap) * 3 :=
          mul_le_mul hOk hRat3 (div_nonneg (hQPos k).le (hQPos (k + 1)).le)
            (le_trans (div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (hQPos k).le) hOk)
      _ = 6 * W_cap := by ring
  calc ∑ τ : Band1StateSig R0, |(1 / qSl (k + 1)) * ∑ i : ι, w i * ∑ v ∈ stateLabeledOpenSet st (A i) τ, wt v * deltaB3 v|
      ≤ ∑ τ : Band1StateSig R0, (1 / qSl (k + 1)) * ∑ i : ι, |w i| * ∑ _v ∈ stateLabeledOpenSet st (A i) τ, δ_Y := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [abs_mul, abs_of_pos (one_div_pos.mpr (hQPos (k + 1)))]
        refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_))
          (one_div_nonneg.mpr (hQPos (k + 1)).le)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v hv => ?_)) (abs_nonneg _)
        rw [abs_mul]
        have hvC : v ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c :=
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1,
            hASub i (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2⟩
        exact (mul_le_mul (hwt v) (hDeltaB3 v hvC) (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    _ = δ_Y * ((1 / qSl (k + 1)) * ∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) := by
        rw [← Finset.mul_sum]
        have hSwap : (∑ τ : Band1StateSig R0, ∑ i : ι, |w i| * ∑ _v ∈ stateLabeledOpenSet st (A i) τ, δ_Y) =
            δ_Y * ∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]
          have hCardS : (∑ τ : Band1StateSig R0, ∑ _v ∈ stateLabeledOpenSet st (A i) τ, δ_Y) =
              δ_Y * ((st.openSet ∩ A i).card : ℝ) := by
            have h1 : (∑ τ : Band1StateSig R0, ∑ _v ∈ stateLabeledOpenSet st (A i) τ, δ_Y) =
                (∑ τ : Band1StateSig R0, ((stateLabeledOpenSet st (A i) τ).card : ℝ)) * δ_Y := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun τ _ => by rw [Finset.sum_const, nsmul_eq_mul]
            rw [h1, mul_comm]; refine congrArg (δ_Y * ·) ?_; exact_mod_cast sum_stateLabeledOpenSet_card st (A i)
          rw [hCardS]; ring
        rw [hSwap]; ring
    _ ≤ δ_Y * (6 * W_cap) := mul_le_mul_of_nonneg_left hOpenDivNext hδY0
    _ = 6 * δ_Y * W_cap := by ring

lemma sd_sum_prod3_abs_mul {R0 : ℕ} (g1 g2 g3 : Band1StateSig R0 → ℝ) :
    (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      |g1 (fun d => σ (0, d)) * g2 (fun d => σ (1, d)) * g3 (fun d => σ (2, d))|) =
    (∑ σ₁ : Band1StateSig R0, |g1 σ₁|) * (∑ σ₂ : Band1StateSig R0, |g2 σ₂|) * (∑ σ₃ : Band1StateSig R0, |g3 σ₃|) := by
  rw [← Equiv.sum_comp (prod3SigEquiv R0)]
  simp only [Fintype.sum_prod_type]
  have hAt : ∀ σ₁ σ₂ σ₃,
      |g1 (fun d => prod3SigEquiv R0 (σ₁, σ₂, σ₃) (0, d)) *
       g2 (fun d => prod3SigEquiv R0 (σ₁, σ₂, σ₃) (1, d)) *
       g3 (fun d => prod3SigEquiv R0 (σ₁, σ₂, σ₃) (2, d))| = |g1 σ₁| * |g2 σ₂| * |g3 σ₃| := fun σ₁ σ₂ σ₃ => by
    change |g1 σ₁ * g2 σ₂ * g3 σ₃| = |g1 σ₁| * |g2 σ₂| * |g3 σ₃|
    rw [abs_mul, abs_mul]
  simp_rw [hAt]
  have hOut : ∀ a b : ℝ, (∑ σ₃ : Band1StateSig R0, a * b * |g3 σ₃|) = a * b * ∑ σ₃, |g3 σ₃| :=
    fun a b => (Finset.mul_sum _ _ _).symm
  simp_rw [hOut, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]

lemma sd_sum_prod2_abs_mul {R0 : ℕ} (g2 g3 : Band1StateSig R0 → ℝ) :
    (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      |g2 (fun d => σ (0, d)) * g3 (fun d => σ (1, d))|) =
    (∑ σ₂ : Band1StateSig R0, |g2 σ₂|) * (∑ σ₃ : Band1StateSig R0, |g3 σ₃|) := by
  rw [← Equiv.sum_comp (prod2SigEquiv R0)]
  simp only [Fintype.sum_prod_type]
  have hAt : ∀ σ₂ σ₃,
      |g2 (fun d => prod2SigEquiv R0 (σ₂, σ₃) (0, d)) *
       g3 (fun d => prod2SigEquiv R0 (σ₂, σ₃) (1, d))| = |g2 σ₂| * |g3 σ₃| := fun σ₂ σ₃ => by
    change |g2 σ₂ * g3 σ₃| = |g2 σ₂| * |g3 σ₃|
    rw [abs_mul]
  simp_rw [hAt]
  have hOut : ∀ a : ℝ, (∑ σ₃ : Band1StateSig R0, a * |g3 σ₃|) = a * ∑ σ₃, |g3 σ₃| :=
    fun a => (Finset.mul_sum _ _ _).symm
  simp_rw [hOut, ← Finset.sum_mul]

lemma sd_lin_sub {p q x y u v : ℝ} :
    p * (x - y) + q * (u - v) = (p * x + q * u) - (p * y + q * v) := by ring

lemma sd_sub_add4 {a a' b b' c c' d d' : ℝ} :
    (a' + b' + c' + d') - (a + b + c + d) = (a' - a) + (b' - b) + (c' - c) + (d' - d) := by ring

lemma sd_tri4 {a b c d : ℝ} : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]


lemma sd_tri3_diff {a b ma mb da db : ℝ} :
    |(a - b) - (ma - mb)| ≤ |a - (ma - da)| + |b - (mb - db)| + |da - db| := by
  have hId : (a - b) - (ma - mb) = (a - (ma - da)) - (b - (mb - db)) - (da - db) := by ring
  rw [hId]
  linarith [abs_sub ((a - (ma - da)) - (b - (mb - db))) (da - db),
    abs_sub (a - (ma - da)) (b - (mb - db))]

lemma sd_tri4_split {b0 b3 b2 b1 m0 m3 m2 m1 d3 d2 d1 : ℝ} :
    |(b0 + b3 + b2 + b1) - ((m0 + m3 + m2 + m1) - (d3 + d2 + d1))| ≤
    |b0 - m0| + |b3 - (m3 - d3)| + |b2 - (m2 - d2)| + |b1 - (m1 - d1)| := by
  have hId : (b0 + b3 + b2 + b1) - ((m0 + m3 + m2 + m1) - (d3 + d2 + d1)) =
      (b0 - m0) + (b3 - (m3 - d3)) + (b2 - (m2 - d2)) + (b1 - (m1 - d1)) := by ring
  rw [hId]; exact sd_tri4

lemma sd_deltaB3_pt_id_3 {q1n q2n q3n q1k q2k q3k b1 b2 b3 S3 S2 S1 T3 T2 T1 : ℝ}
    (hq1 : q1n ≠ 0) (hq2 : q2n ≠ 0) (hq3 : q3n ≠ 0) :
    (1 / (q1n * q2n * q3n)) * (S3 + S2 + S1) -
      (b1 * b2 * ((1 / q3n) * T3) + ((1 / q2n) * T2) * b1 * b3 + ((1 / q1n) * T1) * b2 * b3) =
    (1 / (q1n * q2n * q3n)) *
      ((S3 - (b1 * q1k) * (b2 * q2k) * T3) +
       (S2 - (b1 * q1k) * (b3 * q3k) * T2) +
       (S1 - (b2 * q2k) * (b3 * q3k) * T1)) +
    ((q1k * q2k) / (q1n * q2n) - 1) * (b1 * b2 * ((1 / q3n) * T3)) +
    ((q1k * q3k) / (q1n * q3n) - 1) * (b1 * ((1 / q2n) * T2) * b3) +
    ((q2k * q3k) / (q2n * q3n) - 1) * (((1 / q1n) * T1) * b2 * b3) := by
  field_simp [hq1, hq2, hq3]; ring

lemma sd_tr_norm_eq_3 {q1 q2 q3 b1 b2 b3 B0 D3 D2 D1 : ℝ}
    (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) (hq3 : q3 ≠ 0) :
    (B0 * (b1 * q1) * (b2 * q2) * (b3 * q3) +
     D3 * (b1 * q1) * (b2 * q2) + D2 * (b1 * q1) * (b3 * q3) + D1 * (b2 * q2) * (b3 * q3)) / (q1 * q2 * q3) =
    B0 * (b1 * b2 * b3) + b1 * b2 * (D3 / q3) + (D2 / q2) * b1 * b3 + (D1 / q1) * b2 * b3 := by
  field_simp [hq1, hq2, hq3]

lemma sd_deltaB3_pt_id_2 {q2n q3n q2k q3k b2 b3 ρ1 S3 S2 T3 T2 : ℝ}
    (hq2 : q2n ≠ 0) (hq3 : q3n ≠ 0) :
    (1 / (q2n * q3n)) * (S3 + S2) -
      (ρ1 * (b2 * ((1 / q3n) * T3)) + ρ1 * (((1 / q2n) * T2) * b3)) =
    (1 / (q2n * q3n)) *
      ((S3 - ρ1 * (b2 * q2k) * T3) + (S2 - ρ1 * (b3 * q3k) * T2)) +
    (q2k / q2n - 1) * (ρ1 * (b2 * ((1 / q3n) * T3))) +
    (q3k / q3n - 1) * (ρ1 * (((1 / q2n) * T2) * b3)) := by
  field_simp [hq2, hq3]; ring

lemma sd_ts_norm_eq_2 {q2 q3 b2 b3 wh ρ1 D3 D2 : ℝ}
    (hq2 : q2 ≠ 0) (hq3 : q3 ≠ 0) :
    (wh * (b2 * q2) * (b3 * q3) + ρ1 * (D3 * (b2 * q2)) + ρ1 * (D2 * (b3 * q3))) / (q2 * q3) =
    wh * (b2 * b3) + ρ1 * (b2 * (D3 / q3)) + ρ1 * ((D2 / q2) * b3) := by
  field_simp [hq2, hq3]

/-- **STANDALONE NORMALIZED `δ_B3` CANCELLATION FOR `R_k` (`χ = 1`)**:
    Cancels `(1/qDen(k+1)) * δSumR` against `β₁ β₂ δ₃ + δ₂ β₁ β₃ + δ₁ β₂ β₃` with exact
    `72 * Δ_max * δ_Y * B0` ratio-mismatch bound. -/
theorem egloR_deltaB3_cancel_norm_le
    {n k R0 M_dir RB2 m : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (deltaB3 : (Fin n × Fin n) → ℝ)
    {Δ_max δ_Y ε_X osc_T3 osc_W : ℝ}
    (hΔ1 : 3 * Δ_max ≤ 1) (hδY0 : 0 ≤ δ_Y) (hεX0 : 0 ≤ ε_X) (hOscT30 : 0 ≤ osc_T3) (hOscW0 : 0 ≤ osc_W)
    (hΔLe : ∀ c ∈ ({c₁, c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (hDeltaB3 : ∀ u ∈ st.openSet,
      (u ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁ ∨
       u ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂ ∨
       u ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir B₃.cell) → |deltaB3 u| ≤ δ_Y)
    (hOpenB3 : ((st.openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃).card : ℝ) ≤
      2 * egloScaleB n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpenWt3 : egloT3 (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm c₁ c₂ B₃ *
      ((st.openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃).card : ℝ) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpenC2 : ((st.openSet ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂).card : ℝ) ≤
      ((n : ℝ) ^ 2) * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOpenC1 : ((st.openSet ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁).card : ℝ) ≤
      ((n : ℝ) ^ 2) * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₁)
    (hOpenWt2 : (∑ ij : Fin m × Fin m,
      egloT2 (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((st.openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOpenWt1 : (∑ ij : Fin m × Fin m,
      egloT1 (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        ((st.openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₁)
    (hBTripLe : egloBTrip (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ 64 * egloRScale n m)
    (hStk3 : ∀ v ∈ st.openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃, ∀ σ₁ σ₂ : Band1StateSig R0,
      |(band3CollinearPairs RB2 v
          (stateLabeledOpenSet st (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁) σ₁)
          (stateLabeledOpenSet st (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂) σ₂) : ℝ) -
        (band3CollinearPairs RB2 v
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂) : ℝ) *
          (band1SigProbStep M_dir n k c₁ σ₁ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₁) *
          (band1SigProbStep M_dir n k c₂ σ₂ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)| ≤
      ε_X * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₁ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hStk2 : ∀ w ∈ st.openSet ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂, ∀ σ₁ σ₃ : Band1StateSig R0,
      |(band3CollinearPairs RB2 w
          (stateLabeledOpenSet st (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁) σ₁)
          (stateLabeledOpenSet st (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃) σ₃) : ℝ) -
        (band3CollinearPairs RB2 w
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃) : ℝ) *
          (band1SigProbStep M_dir n k c₁ σ₁ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₁) *
          (band1SigProbStep M_dir n k B₃.cell σ₃ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)| ≤
      ε_X * ((band3CollinearPairs RB2 w
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₁ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hStk1 : ∀ p ∈ st.openSet ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁, ∀ σ₂ σ₃ : Band1StateSig R0,
      |(band3CollinearPairs RB2 p
          (stateLabeledOpenSet st (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃) σ₃)
          (stateLabeledOpenSet st (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂) σ₂) : ℝ) -
        (band3CollinearPairs RB2 p
          (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃)
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂) : ℝ) *
          (band1SigProbStep M_dir n k c₂ σ₂ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂) *
          (band1SigProbStep M_dir n k B₃.cell σ₃ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)| ≤
      ε_X * ((band3CollinearPairs RB2 p
          (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃)
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOsc3 : ∀ v ∈ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃,
      |(band3CollinearPairs RB2 v (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂) : ℝ) -
        egloT3 (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm c₁ c₂ B₃| ≤ osc_T3 * (((n : ℝ) ^ 2) * Real.log (n : ℝ)))
    (hOsc2 : (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
      |(band3CollinearPairs RB2 w (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃) : ℝ) -
        egloT2 (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOsc1 : (∑ ij : Fin m × Fin m, ∑ p ∈ st.openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
      |(band3CollinearPairs RB2 p (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃)
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂) : ℝ) -
        egloT1 (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₁) :
    let hn : 0 < n := sd_pos_of_ge3 hn3
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₁ * qSl t c₂ * qSl t B₃.cell
    let δ3 : Band1StateSig R0 → ℝ := fun τ =>
      (1 / qSl (k + 1) B₃.cell) * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
        ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) τ, (1 : ℝ) * deltaB3 v
    let δ2 : Band1StateSig R0 → ℝ := fun τ =>
      (1 / qSl (k + 1) c₂) * ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) τ, (1 : ℝ) * deltaB3 w
    let δ1 : Band1StateSig R0 → ℝ := fun τ =>
      (1 / qSl (k + 1) c₁) * ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) τ, (1 : ℝ) * deltaB3 p
    let card2D : ℝ := (Fintype.card (Band1StateSig R0) : ℝ) ^ 2
    (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      |(1 / qDen (k + 1)) *
        ((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (2, d)),
            (1 : ℝ) * deltaB3 v *
              (band3CollinearPairs RB2 v
                (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) (fun d => σ (0, d)))
                (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (1, d))) : ℝ)) +
         (∑ w ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (1, d)),
            deltaB3 w * egloCoord2OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ (fun d => σ (0, d)) (fun d => σ (2, d)) w) +
         (∑ p ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) (fun d => σ (0, d)),
            deltaB3 p * egloCoord1OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₂ B₃ (fun d => σ (1, d)) (fun d => σ (2, d)) p)) -
       (band1SigProbStep M_dir n k c₁ (fun d => σ (0, d)) * band1SigProbStep M_dir n k c₂ (fun d => σ (1, d)) * δ3 (fun d => σ (2, d)) +
        δ2 (fun d => σ (1, d)) * band1SigProbStep M_dir n k c₁ (fun d => σ (0, d)) * band1SigProbStep M_dir n k B₃.cell (fun d => σ (2, d)) +
        δ1 (fun d => σ (0, d)) * band1SigProbStep M_dir n k c₂ (fun d => σ (1, d)) * band1SigProbStep M_dir n k B₃.cell (fun d => σ (2, d)))|) ≤
      3 * δ_Y * (2 * card2D * ε_X * (1 + 129 + osc_W) + 2 * (osc_T3 + osc_W)) * egloRScale n m +
      72 * Δ_max * δ_Y * (64 * egloRScale n m) := by
  intro hn qSl qDen δ3 δ2 δ1 card2D
  have hQSlPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
  have hQDenPos : ∀ t, 0 < qDen t := fun t => mul_pos (mul_pos (hQSlPos t c₁) (hQSlPos t c₂)) (hQSlPos t B₃.cell)
  set B0 : ℝ := 64 * egloRScale n m
  have hB0NN : 0 ≤ B0 := mul_nonneg (by norm_num) (egloRScale_pos (le_trans (by decide : 2 ≤ 3) hn3) m).le
  have hBTripNN : 0 ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hΔc1 := hΔLe c₁ (by simp)
  have hΔc2 := hΔLe c₂ (by simp)
  have hΔc3 := hΔLe B₃.cell (by simp)
  have hΔSum1 :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₁ -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁) * Real.log (n : ℝ) +
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) * Real.log (n : ℝ) +
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell) * Real.log (n : ℝ) ≤ 1 := by
    linarith only [hΔc1, hΔc2, hΔc3, hΔ1]
  have hRat3 := concreteQSlHatGen_prod3_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c₁ c₂ B₃.cell hΔSum1
  dsimp only at hRat3
  have hΔ0 : 0 ≤ Δ_max := by linarith only [hRat3.1, hΔc1, hΔc2, hΔc3]
  have hΔEach1 : Δ_max ≤ 1 := by linarith only [hΔ0, hΔ1]
  have hRat3Le : qDen k / qDen (k + 1) ≤ 3 := by linarith only [hRat3.2.2.2.2, hΔSum1]
  have hPairRat : ∀ (ca cb : PaperRefinedCell R0), ca ∈ ({c₁, c₂, B₃.cell} : Finset _) → cb ∈ ({c₁, c₂, B₃.cell} : Finset _) →
      |(qSl k ca * qSl k cb) / (qSl (k + 1) ca * qSl (k + 1) cb) - 1| ≤ 4 * Δ_max := fun ca cb hca hcb => by
    have hΔca := hΔLe ca hca
    have hΔcb := hΔLe cb hcb
    have hS1 :
        (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) ca -
         concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k ca) * Real.log (n : ℝ) +
        (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) cb -
         concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k cb) * Real.log (n : ℝ) ≤ 1 := by
      linarith only [hΔca, hΔcb, hΔ0, hΔ1]
    have hR2 := concreteQSlHatGen_prod2_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k ca cb hS1
    dsimp only at hR2
    rw [abs_of_nonneg (by linarith only [hR2.2.2.2.1])]
    linarith only [hR2.2.2.2.2, hΔca, hΔcb]
  let f1 := band1SigProbStep M_dir n k c₁
  let f2 := band1SigProbStep M_dir n k c₂
  let f3 := band1SigProbStep M_dir n k B₃.cell
  have hS1 : (∑ σ : Band1StateSig R0, |f1 σ|) ≤ 1 := sum_abs_band1SigProbStep_le_one c₁
  have hS2 : (∑ σ : Band1StateSig R0, |f2 σ|) ≤ 1 := sum_abs_band1SigProbStep_le_one c₂
  have hS3 : (∑ σ : Band1StateSig R0, |f3 σ|) ≤ 1 := sum_abs_band1SigProbStep_le_one B₃.cell
  have hT3NN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    unfold egloT3; dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg hBTripNN (Nat.cast_nonneg _)
  have hO3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ 2 * B0 * qSl k B₃.cell := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]
    calc _ ≤ 128 * egloRScale n m * qSl k B₃.cell := hOpenWt3
      _ = 2 * B0 * qSl k B₃.cell := by dsimp only [B0]; ring
  have hO2 : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ 2 * B0 * qSl k c₂ := by
    have hEq : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) =
        ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) :=
      Finset.sum_congr rfl fun ij _ => by rw [abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)]
    rw [hEq]; calc _ ≤ 128 * egloRScale n m * qSl k c₂ := hOpenWt2
      _ = 2 * B0 * qSl k c₂ := by dsimp only [B0]; ring
  have hO1 : (∑ ij : Fin m × Fin m, |egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤ 2 * B0 * qSl k c₁ := by
    have hEq : (∑ ij : Fin m × Fin m, |egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) =
        ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) :=
      Finset.sum_congr rfl fun ij _ => by rw [abs_of_nonneg (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)]
    rw [hEq]; calc _ ≤ 128 * egloRScale n m * qSl k c₁ := hOpenWt1
      _ = 2 * B0 * qSl k c₁ := by dsimp only [B0]; ring
  have hD3B : (∑ τ : Band1StateSig R0, |δ3 τ|) ≤ 6 * δ_Y * B0 :=
    sd_deltaB3_sum_abs_le hn3 hC0 huMax heta1 (fun _ => 1) (fun _ => by norm_num) B₃.cell
      (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) (fun _ => microSubCellPts hn R0 M_dir hm B₃)
      (fun _ => microSubCellPts_subset_cell hn R0 M_dir hm B₃) st deltaB3 (W_cap := B0) hΔEach1 hδY0
      (hΔLe B₃.cell (by simp)) hO3 (fun v hv => hDeltaB3 v (Finset.mem_inter.mp hv).1 (Or.inr (Or.inr (Finset.mem_inter.mp hv).2)))
  have hD2B : (∑ τ : Band1StateSig R0, |δ2 τ|) ≤ 6 * δ_Y * B0 :=
    sd_deltaB3_sum_abs_le hn3 hC0 huMax heta1 (fun _ => 1) (fun _ => by norm_num) c₂
      (fun ij : Fin m × Fin m => egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
      (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩)
      (fun ij => microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) st deltaB3 (W_cap := B0) hΔEach1 hδY0
      (hΔLe c₂ (by simp)) hO2 (fun v hv => hDeltaB3 v (Finset.mem_inter.mp hv).1 (Or.inr (Or.inl (Finset.mem_inter.mp hv).2)))
  have hD1B : (∑ τ : Band1StateSig R0, |δ1 τ|) ≤ 6 * δ_Y * B0 :=
    sd_deltaB3_sum_abs_le hn3 hC0 huMax heta1 (fun _ => 1) (fun _ => by norm_num) c₁
      (fun ij : Fin m × Fin m => egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃)
      (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩)
      (fun ij => microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) st deltaB3 (W_cap := B0) hΔEach1 hδY0
      (hΔLe c₁ (by simp)) hO1 (fun v hv => hDeltaB3 v (Finset.mem_inter.mp hv).1 (Or.inl (Finset.mem_inter.mp hv).2))
  have hDelCan_raw := egloR_deltaB3_cancel_le hn hm C0 uMax eta1 k st c₁ c₂ B₃ deltaB3 hδY0 hεX0 hOscT30 hOscW0
    (fun u hu huIn => hDeltaB3 u hu (by rcases huIn with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (microSubCellPts_subset_cell hn R0 M_dir hm B₃ h))))
    hOpenB3 hOpenC2 hOpenC1 hOpenWt2 hOpenWt1 hBTripLe hStk3 hStk2 hStk1 hOsc3 hOsc2 hOsc1
  dsimp only at hDelCan_raw
  let α3 : ℝ := (qSl k c₁ * qSl k c₂) / (qSl (k + 1) c₁ * qSl (k + 1) c₂) - 1
  let α2 : ℝ := (qSl k c₁ * qSl k B₃.cell) / (qSl (k + 1) c₁ * qSl (k + 1) B₃.cell) - 1
  let α1 : ℝ := (qSl k c₂ * qSl k B₃.cell) / (qSl (k + 1) c₂ * qSl (k + 1) B₃.cell) - 1
  have hα3 : |α3| ≤ 4 * Δ_max := hPairRat c₁ c₂ (by simp) (by simp)
  have hα2 : |α2| ≤ 4 * Δ_max := hPairRat c₁ B₃.cell (by simp) (by simp)
  have hα1 : |α1| ≤ 4 * Δ_max := hPairRat c₂ B₃.cell (by simp) (by simp)
  let canTerm : Band1StateSig R0 → Band1StateSig R0 → Band1StateSig R0 → ℝ := fun σ₁ σ₂ σ₃ =>
    (∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
        deltaB3 v *
          ((band3CollinearPairs RB2 v
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
           egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (f1 σ₁ * qSl k c₁) * (f2 σ₂ * qSl k c₂))) +
    (∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
        deltaB3 w *
          (egloCoord2OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ σ₁ σ₃ w -
           egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * (f1 σ₁ * qSl k c₁) * (f3 σ₃ * qSl k B₃.cell))) +
    (∑ ij : Fin m × Fin m, ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁,
        deltaB3 p *
          (egloCoord1OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₂ B₃ σ₂ σ₃ p -
           egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * (f2 σ₂ * qSl k c₂) * (f3 σ₃ * qSl k B₃.cell)))
  have hPtId : ∀ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      (1 / qDen (k + 1)) *
        ((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (2, d)),
            (1 : ℝ) * deltaB3 v *
              (band3CollinearPairs RB2 v
                (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) (fun d => σ (0, d)))
                (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (1, d))) : ℝ)) +
         (∑ w ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (1, d)),
            deltaB3 w * egloCoord2OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ (fun d => σ (0, d)) (fun d => σ (2, d)) w) +
         (∑ p ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) (fun d => σ (0, d)),
            deltaB3 p * egloCoord1OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₂ B₃ (fun d => σ (1, d)) (fun d => σ (2, d)) p)) -
       (f1 (fun d => σ (0, d)) * f2 (fun d => σ (1, d)) * δ3 (fun d => σ (2, d)) +
        δ2 (fun d => σ (1, d)) * f1 (fun d => σ (0, d)) * f3 (fun d => σ (2, d)) +
        δ1 (fun d => σ (0, d)) * f2 (fun d => σ (1, d)) * f3 (fun d => σ (2, d))) =
      (1 / qDen (k + 1)) * canTerm (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) +
      α3 * (f1 (fun d => σ (0, d)) * f2 (fun d => σ (1, d)) * δ3 (fun d => σ (2, d))) +
      α2 * (f1 (fun d => σ (0, d)) * δ2 (fun d => σ (1, d)) * f3 (fun d => σ (2, d))) +
      α1 * (δ1 (fun d => σ (0, d)) * f2 (fun d => σ (1, d)) * f3 (fun d => σ (2, d))) := by
    intro σ
    set σ₁ : Band1StateSig R0 := fun d => σ (0, d)
    set σ₂ : Band1StateSig R0 := fun d => σ (1, d)
    set σ₃ : Band1StateSig R0 := fun d => σ (2, d)
    rw [(sum_microSubCellPts_stateLabeledOpenSet hn hm st c₂ σ₂
        (fun w => deltaB3 w * egloCoord2OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ σ₁ σ₃ w)).symm,
      (sum_microSubCellPts_stateLabeledOpenSet hn hm st c₁ σ₁
        (fun p => deltaB3 p * egloCoord1OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₂ B₃ σ₂ σ₃ p)).symm]
    have hC3 : (∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
          deltaB3 v * ((band3CollinearPairs RB2 v (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
            (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
            egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (f1 σ₁ * qSl k c₁) * (f2 σ₂ * qSl k c₂))) =
        (∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃, (1 : ℝ) * deltaB3 v *
          (band3CollinearPairs RB2 v (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
            (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)) -
        (f1 σ₁ * qSl k c₁) * (f2 σ₂ * qSl k c₂) *
          (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃, deltaB3 v) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    have hC2 : (∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
          deltaB3 w * (egloCoord2OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ σ₁ σ₃ w -
            egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * (f1 σ₁ * qSl k c₁) * (f3 σ₃ * qSl k B₃.cell))) =
        (∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
          deltaB3 w * egloCoord2OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ σ₁ σ₃ w) -
        (f1 σ₁ * qSl k c₁) * (f3 σ₃ * qSl k B₃.cell) *
          (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂, deltaB3 w) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => by ring
    have hC1 : (∑ ij : Fin m × Fin m, ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁,
          deltaB3 p * (egloCoord1OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₂ B₃ σ₂ σ₃ p -
            egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * (f2 σ₂ * qSl k c₂) * (f3 σ₃ * qSl k B₃.cell))) =
        (∑ ij : Fin m × Fin m, ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁,
          deltaB3 p * egloCoord1OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₂ B₃ σ₂ σ₃ p) -
        (f2 σ₂ * qSl k c₂) * (f3 σ₃ * qSl k B₃.cell) *
          (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
            ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁, deltaB3 p) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    dsimp only [canTerm, α3, α2, α1, δ3, δ2, δ1, qDen]
    rw [hC3, hC2, hC1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, one_mul]
    set q1n := qSl (k + 1) c₁
    set q2n := qSl (k + 1) c₂
    set q3n := qSl (k + 1) B₃.cell
    set q1k := qSl k c₁
    set q2k := qSl k c₂
    set q3k := qSl k B₃.cell
    set b1 := f1 σ₁
    set b2 := f2 σ₂
    set b3 := f3 σ₃
    set S3 := ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
      deltaB3 v * (band3CollinearPairs RB2 v
        (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
        (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)
    set S2 := ∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
      deltaB3 w * egloCoord2OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ σ₁ σ₃ w
    set S1 := ∑ ij : Fin m × Fin m, ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁,
      deltaB3 p * egloCoord1OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₂ B₃ σ₂ σ₃ p
    set T3 := egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃, deltaB3 v
    set T2 := ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂, deltaB3 w
    set T1 := ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
      ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁, deltaB3 p
    have hq1 : q1n ≠ 0 := (hQSlPos (k + 1) c₁).ne'
    have hq2 : q2n ≠ 0 := (hQSlPos (k + 1) c₂).ne'
    have hq3 : q3n ≠ 0 := (hQSlPos (k + 1) B₃.cell).ne'
    exact sd_deltaB3_pt_id_3 hq1 hq2 hq3
  have hCanSum : (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      |(1 / qDen (k + 1)) * canTerm (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))|) ≤
      3 * δ_Y * (2 * card2D * ε_X * (1 + 129 + osc_W) + 2 * (osc_T3 + osc_W)) * egloRScale n m := by
    have hEq : (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
        |(1 / qDen (k + 1)) * canTerm (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))|) =
        (1 / qDen (k + 1)) * ∑ σ₁, ∑ σ₂, ∑ σ₃, |canTerm σ₁ σ₂ σ₃| := by
      rw [← Equiv.sum_comp (prod3SigEquiv R0), Finset.mul_sum]
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => Finset.sum_congr rfl fun σ₃ _ => ?_
      change |(1 / qDen (k + 1)) * canTerm σ₁ σ₂ σ₃| = (1 / qDen (k + 1)) * |canTerm σ₁ σ₂ σ₃|
      rw [abs_mul, abs_of_pos (one_div_pos.mpr (hQDenPos (k + 1)))]
    rw [hEq]
    have hC0' : 0 ≤ δ_Y * (2 * card2D * ε_X * (1 + 129 + osc_W) + 2 * (osc_T3 + osc_W)) * egloRScale n m :=
      mul_nonneg (mul_nonneg hδY0 (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hεX0) (by linarith only [hOscW0])) (by linarith only [hOscT30, hOscW0])))
        (egloRScale_pos (by omega : 2 ≤ n) m).le
    calc (1 / qDen (k + 1)) * ∑ σ₁, ∑ σ₂, ∑ σ₃, |canTerm σ₁ σ₂ σ₃|
        ≤ (1 / qDen (k + 1)) * (δ_Y * (2 * card2D * ε_X * (1 + 129 + osc_W) + 2 * (osc_T3 + osc_W)) * egloRScale n m * qDen k) :=
          mul_le_mul_of_nonneg_left hDelCan_raw (one_div_nonneg.mpr (hQDenPos (k + 1)).le)
      _ = (qDen k / qDen (k + 1)) * (δ_Y * (2 * card2D * ε_X * (1 + 129 + osc_W) + 2 * (osc_T3 + osc_W)) * egloRScale n m) := by ring
      _ ≤ 3 * (δ_Y * (2 * card2D * ε_X * (1 + 129 + osc_W) + 2 * (osc_T3 + osc_W)) * egloRScale n m) :=
          mul_le_mul_of_nonneg_right hRat3Le hC0'
      _ = _ := by ring
  have h60 : 0 ≤ 6 * δ_Y * B0 := mul_nonneg (mul_nonneg (by norm_num) hδY0) hB0NN
  have hM3 : (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      |α3 * (f1 (fun d => σ (0, d)) * f2 (fun d => σ (1, d)) * δ3 (fun d => σ (2, d)))|) ≤ 24 * Δ_max * δ_Y * B0 := by
    have hEq : (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
        |α3 * (f1 (fun d => σ (0, d)) * f2 (fun d => σ (1, d)) * δ3 (fun d => σ (2, d)))|) =
        |α3| * ((∑ σ₁, |f1 σ₁|) * (∑ σ₂, |f2 σ₂|) * (∑ σ₃, |δ3 σ₃|)) := by
      rw [← sd_sum_prod3_abs_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => abs_mul _ _
    rw [hEq]
    have hP : (∑ σ₁, |f1 σ₁|) * (∑ σ₂, |f2 σ₂|) * (∑ σ₃, |δ3 σ₃|) ≤ 1 * 1 * (6 * δ_Y * B0) :=
      mul_le_mul (mul_le_mul hS1 hS2 (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_one) hD3B
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg zero_le_one zero_le_one)
    have hP0 : 0 ≤ (∑ σ₁, |f1 σ₁|) * (∑ σ₂, |f2 σ₂|) * (∑ σ₃, |δ3 σ₃|) :=
      mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    calc _ ≤ (4 * Δ_max) * (6 * δ_Y * B0) := mul_le_mul hα3 (by linarith only [hP]) hP0 (by linarith only [hΔ0])
      _ = 24 * Δ_max * δ_Y * B0 := by ring
  have hM2 : (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      |α2 * (f1 (fun d => σ (0, d)) * δ2 (fun d => σ (1, d)) * f3 (fun d => σ (2, d)))|) ≤ 24 * Δ_max * δ_Y * B0 := by
    have hEq : (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
        |α2 * (f1 (fun d => σ (0, d)) * δ2 (fun d => σ (1, d)) * f3 (fun d => σ (2, d)))|) =
        |α2| * ((∑ σ₁, |f1 σ₁|) * (∑ σ₂, |δ2 σ₂|) * (∑ σ₃, |f3 σ₃|)) := by
      rw [← sd_sum_prod3_abs_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => abs_mul _ _
    rw [hEq]
    have hP : (∑ σ₁, |f1 σ₁|) * (∑ σ₂, |δ2 σ₂|) * (∑ σ₃, |f3 σ₃|) ≤ 1 * (6 * δ_Y * B0) * 1 :=
      mul_le_mul (mul_le_mul hS1 hD2B (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_one) hS3
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg zero_le_one h60)
    have hP0 : 0 ≤ (∑ σ₁, |f1 σ₁|) * (∑ σ₂, |δ2 σ₂|) * (∑ σ₃, |f3 σ₃|) :=
      mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    calc _ ≤ (4 * Δ_max) * (6 * δ_Y * B0) := mul_le_mul hα2 (by linarith only [hP]) hP0 (by linarith only [hΔ0])
      _ = 24 * Δ_max * δ_Y * B0 := by ring
  have hM1 : (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      |α1 * (δ1 (fun d => σ (0, d)) * f2 (fun d => σ (1, d)) * f3 (fun d => σ (2, d)))|) ≤ 24 * Δ_max * δ_Y * B0 := by
    have hEq : (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
        |α1 * (δ1 (fun d => σ (0, d)) * f2 (fun d => σ (1, d)) * f3 (fun d => σ (2, d)))|) =
        |α1| * ((∑ σ₁, |δ1 σ₁|) * (∑ σ₂, |f2 σ₂|) * (∑ σ₃, |f3 σ₃|)) := by
      rw [← sd_sum_prod3_abs_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => abs_mul _ _
    rw [hEq]
    have hP : (∑ σ₁, |δ1 σ₁|) * (∑ σ₂, |f2 σ₂|) * (∑ σ₃, |f3 σ₃|) ≤ (6 * δ_Y * B0) * 1 * 1 :=
      mul_le_mul (mul_le_mul hD1B hS2 (Finset.sum_nonneg fun _ _ => abs_nonneg _) h60) hS3
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg h60 zero_le_one)
    have hP0 : 0 ≤ (∑ σ₁, |δ1 σ₁|) * (∑ σ₂, |f2 σ₂|) * (∑ σ₃, |f3 σ₃|) :=
      mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    calc _ ≤ (4 * Δ_max) * (6 * δ_Y * B0) := mul_le_mul hα1 (by linarith only [hP]) hP0 (by linarith only [hΔ0])
      _ = 24 * Δ_max * δ_Y * B0 := by ring
  calc ∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool, _
      ≤ (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool, |(1 / qDen (k + 1)) * canTerm (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))|) +
        (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool, |α3 * (f1 (fun d => σ (0, d)) * f2 (fun d => σ (1, d)) * δ3 (fun d => σ (2, d)))|) +
        (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool, |α2 * (f1 (fun d => σ (0, d)) * δ2 (fun d => σ (1, d)) * f3 (fun d => σ (2, d)))|) +
        (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool, |α1 * (δ1 (fun d => σ (0, d)) * f2 (fun d => σ (1, d)) * f3 (fun d => σ (2, d)))|) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun σ _ => by rw [hPtId σ]; exact sd_tri4
    _ ≤ _ := by
        have hS := add_le_add (add_le_add (add_le_add hCanSum hM3) hM2) hM1
        refine le_trans hS (le_of_eq ?_); ring

/-- **STANDALONE NORMALIZED 1-STEP DRIFT FOR `egloTR` (`χ = 1`)**! -/
theorem egloTR_norm_step_drift_le
    {n N k R0 M_dir RB2 m : ℕ} (hn3 : 3 ≤ n) (hR0RB2 : R0 ≤ RB2) (hm : 0 < m) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hLiveAll : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      (v ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁ ∨
       v ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂ ∨
       v ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir B₃.cell) →
      let spec := concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      v ∈ spec.livePts k ∧
      band2DelProb spec k st v ≤ spec.hLowMax k ∧
      (spec.hLowMax k - band2DelProb spec k st v) + spec.pSub k v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {Q_min R1_max H_sl_max P_thin_max c_cap L Δ_max δ_Y : ℝ}
    (hQPos : 0 < Q_min) (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max)
    (hcPos : 0 < c_cap) (hLPos : 0 < L) (hΔ1 : 3 * Δ_max ≤ 1) (hδY0 : 0 ≤ δ_Y)
    (hQGe : ∀ c' ∈ (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      Q_min ≤ (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).cellPts c').card : ℝ))
    (hR1BlockLe : ∀ c ∈ ({c₁, c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c.band1Band d) ≤ R1_max)
    (hSlLe : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      let spec := concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st u + band3DelProb spec k st u ≤ H_sl_max ∧
      pThinOfState spec k st u ≤ P_thin_max)
    (hCapNext : ∀ c ∈ ({c₁, c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1CumLoadStep M_dir n (k + 1) d.1 (c.band1Band d) ≤ 2 - c_cap)
    (hRateLeL : ∀ c ∈ ({c₁, c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1TildeLambda M_dir (certStageOfStep n k) d.1 (c.band1Band d) ≤ L)
    (hΔLe : ∀ c ∈ ({c₁, c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (hDeltaB3 : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      (u ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁ ∨
       u ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂ ∨
       u ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir B₃.cell) →
      let spec := concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      |band3DelProb spec k st u -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 k u * (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_Y)
    (hBTripLe : egloBTrip (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ 64 * egloRScale n m)
    (hOpenWt3 : egloT3 (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm c₁ c₂ B₃ *
      (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃).card : ℝ) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpenWt2 : (∑ ij : Fin m × Fin m,
      egloT2 (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOpenWt1 : (∑ ij : Fin m × Fin m,
      egloT1 (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₁) :
    let hn : 0 < n := sd_pos_of_ge3 hn3
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₁ * qSl t c₂ * qSl t B₃.cell
    let rVec := prod3Rates M_dir n k c₁ c₂ B₃.cell
    let TR : ℕ → FullProcessState n (PaperBand1LineIdx n R0) → (Fin 3 × PaperBand1DirIdx R0 → Bool) → ℝ := fun t s σ =>
      egloTR hn R0 M_dir RB2 hm C0 uMax eta1 t s c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))
    let deltaB3 : (Fin n × Fin n) → ℝ := fun u =>
      band3DelProb spec k st u -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k u * (Real.log (n : ℝ) / (n : ℝ))
    let δ3 : Band1StateSig R0 → ℝ := fun τ =>
      (1 / qSl (k + 1) B₃.cell) * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
        ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) τ, (1 : ℝ) * deltaB3 v
    let δ2 : Band1StateSig R0 → ℝ := fun τ =>
      (1 / qSl (k + 1) c₂) * ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) τ, (1 : ℝ) * deltaB3 w
    let δ1 : Band1StateSig R0 → ℝ := fun τ =>
      (1 / qSl (k + 1) c₁) * ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) τ, (1 : ℝ) * deltaB3 p
    let D_card : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let card1D : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    let D1 : ℕ := Fintype.card (PaperBand1DirIdx R0) + 1
    let pairCap1 : ℝ := 2 / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
    let e1 : ℝ := 4 * (L / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L / (c_cap * (n : ℝ)) + e1
    let errE : ℝ := D_card * e1 + (D_card * stepB) ^ 2
    let varB : ℝ := 2 * (D_card * R1_max) + card1D * errE
    let e_single : ℝ := H_sl_max * P_thin_max + 2 * ((D1 : ℝ) ^ 3) * pairCap1 +
      (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δ_max ^ 2 + 2 * Δ_max * (D_card * R1_max)
    let B0 : ℝ := 64 * egloRScale n m
    let E_u : ℝ := (6 * card1D * e_single + card1D * errE) * B0
    (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' => TR (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - TR k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) σ) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * TR k st σ) -
       ((metzlerOp rVec (fun τ => TR k st τ / qDen k) σ - TR k st σ / qDen k) -
        (band1SigProbStep M_dir n k c₁ (fun d => σ (0, d)) * band1SigProbStep M_dir n k c₂ (fun d => σ (1, d)) * δ3 (fun d => σ (2, d)) +
         δ2 (fun d => σ (1, d)) * band1SigProbStep M_dir n k c₁ (fun d => σ (0, d)) * band1SigProbStep M_dir n k B₃.cell (fun d => σ (2, d)) +
         δ1 (fun d => σ (0, d)) * band1SigProbStep M_dir n k c₂ (fun d => σ (1, d)) * band1SigProbStep M_dir n k B₃.cell (fun d => σ (2, d))))|) ≤
      B0 * (3 * (card1D * errE) + 3 * varB ^ 2 + varB ^ 3) +
      3 * (E_u + (2 * (card1D * errE) + varB ^ 2) * (3 * B0) +
        (2 * varB + varB ^ 2) * (E_u + (6 * (D_card * R1_max) + 6 * δ_Y) * B0)) := by
  intro hn spec μ ℱ st qSl qDen rVec TR deltaB3 δ3 δ2 δ1 D_card card1D D1 pairCap1 e1 stepB errE varB e_single B0 E_u
  have hFib : μ.fiberProb ℱ k ω ≠ 0 := by
    have hLe : μ.prob ω ≤ μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      have hT : μ.prob ω = if ℱ.hist k ω = ℱ.hist k ω then μ.prob ω else 0 := by simp
      rw [hT]; exact Finset.single_le_sum (f := fun ω' => if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
    linarith only [hProb, hLe]
  have hQSlPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
  have hQDenPos : ∀ t, 0 < qDen t := fun t => mul_pos (mul_pos (hQSlPos t c₁) (hQSlPos t c₂)) (hQSlPos t B₃.cell)
  let B_trip : ℝ := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hBTripNN : 0 ≤ B_trip := egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hB0NN : 0 ≤ B0 := mul_nonneg (by norm_num) (egloRScale_pos (le_trans (by decide : 2 ≤ 3) hn3) m).le
  have hΔc1 := hΔLe c₁ (by simp)
  have hΔc2 := hΔLe c₂ (by simp)
  have hΔc3 := hΔLe B₃.cell (by simp)
  have hΔSum1 :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₁ -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁) * Real.log (n : ℝ) +
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) * Real.log (n : ℝ) +
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell) * Real.log (n : ℝ) ≤ 1 := by
    linarith only [hΔc1, hΔc2, hΔc3, hΔ1]
  have hRat3 := concreteQSlHatGen_prod3_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c₁ c₂ B₃.cell hΔSum1
  have hΔ0 : 0 ≤ Δ_max := by linarith only [hRat3.1, hΔc1, hΔc2, hΔc3]
  have hΔEach1 : Δ_max ≤ 1 := by linarith only [hΔ0, hΔ1]
  let f1 := fun t => band1SigProbStep M_dir n t c₁
  let f2 := fun t => band1SigProbStep M_dir n t c₂
  let f3 := fun t => band1SigProbStep M_dir n t B₃.cell
  let r1 := fun d : PaperBand1DirIdx R0 => band1BlockTargetRate M_dir n k d.1 (c₁.band1Band d)
  let r2 := fun d : PaperBand1DirIdx R0 => band1BlockTargetRate M_dir n k d.1 (c₂.band1Band d)
  let r3 := fun d : PaperBand1DirIdx R0 => band1BlockTargetRate M_dir n k d.1 (B₃.cell.band1Band d)
  have hS1 : (∑ σ : Band1StateSig R0, |f1 k σ|) ≤ 1 := sum_abs_band1SigProbStep_le_one c₁
  have hS2 : (∑ σ : Band1StateSig R0, |f2 k σ|) ≤ 1 := sum_abs_band1SigProbStep_le_one c₂
  have hS3 : (∑ σ : Band1StateSig R0, |f3 k σ|) ≤ 1 := sum_abs_band1SigProbStep_le_one B₃.cell
  have hV1 : (∑ σ : Band1StateSig R0, |f1 (k + 1) σ - f1 k σ|) ≤ varB :=
    sum_abs_band1SigProbStep_step_sub_le hn c₁ hcPos hLPos (hCapNext c₁ (by simp)) (hRateLeL c₁ (by simp)) (hR1BlockLe c₁ (by simp))
  have hV2 : (∑ σ : Band1StateSig R0, |f2 (k + 1) σ - f2 k σ|) ≤ varB :=
    sum_abs_band1SigProbStep_step_sub_le hn c₂ hcPos hLPos (hCapNext c₂ (by simp)) (hRateLeL c₂ (by simp)) (hR1BlockLe c₂ (by simp))
  have hV3 : (∑ σ : Band1StateSig R0, |f3 (k + 1) σ - f3 k σ|) ≤ varB :=
    sum_abs_band1SigProbStep_step_sub_le hn B₃.cell hcPos hLPos (hCapNext B₃.cell (by simp)) (hRateLeL B₃.cell (by simp)) (hR1BlockLe B₃.cell (by simp))
  have hE1 : (∑ σ : Band1StateSig R0, |f1 (k + 1) σ - metzlerOp r1 (f1 k) σ|) ≤ card1D * errE :=
    le_trans (Finset.sum_le_sum fun σ _ => band1SigProbStep_euler_err hn c₁ σ hcPos hLPos (hCapNext c₁ (by simp)) (hRateLeL c₁ (by simp)))
      (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  have hE2 : (∑ σ : Band1StateSig R0, |f2 (k + 1) σ - metzlerOp r2 (f2 k) σ|) ≤ card1D * errE :=
    le_trans (Finset.sum_le_sum fun σ _ => band1SigProbStep_euler_err hn c₂ σ hcPos hLPos (hCapNext c₂ (by simp)) (hRateLeL c₂ (by simp)))
      (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  have hE3 : (∑ σ : Band1StateSig R0, |f3 (k + 1) σ - metzlerOp r3 (f3 k) σ|) ≤ card1D * errE :=
    le_trans (Finset.sum_le_sum fun σ _ => band1SigProbStep_euler_err hn B₃.cell σ hcPos hLPos (hCapNext B₃.cell (by simp)) (hRateLeL B₃.cell (by simp)))
      (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  have hT3NN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    unfold egloT3; dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg hBTripNN (Nat.cast_nonneg _)
  have hW3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ B0 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]
    rw [egloT3_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃]; exact hBTripLe
  have hW2 : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ B0 := by
    have hEq : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
        ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) =
        egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      rw [← sum_egloT2_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃]
      exact Finset.sum_congr rfl fun ij _ => by rw [abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)]
    rw [hEq]; exact hBTripLe
  have hW1 : (∑ ij : Fin m × Fin m, |egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤ B0 := by
    have hEq : (∑ ij : Fin m × Fin m, |egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
        ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) =
        egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      rw [← sum_egloT1_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃]
      exact Finset.sum_congr rfl fun ij _ => by rw [abs_of_nonneg (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)]
    rw [hEq]; exact hBTripLe
  have hO3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ 2 * B0 * qSl k B₃.cell := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]
    calc _ ≤ 128 * egloRScale n m * qSl k B₃.cell := hOpenWt3
      _ = 2 * B0 * qSl k B₃.cell := by dsimp only [B0]; ring
  have hO2 : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ 2 * B0 * qSl k c₂ := by
    have hEq : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) =
        ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) :=
      Finset.sum_congr rfl fun ij _ => by rw [abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)]
    rw [hEq]; calc _ ≤ 128 * egloRScale n m * qSl k c₂ := hOpenWt2
      _ = 2 * B0 * qSl k c₂ := by dsimp only [B0]; ring
  have hO1 : (∑ ij : Fin m × Fin m, |egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤ 2 * B0 * qSl k c₁ := by
    have hEq : (∑ ij : Fin m × Fin m, |egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) =
        ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) :=
      Finset.sum_congr rfl fun ij _ => by rw [abs_of_nonneg (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)]
    rw [hEq]; calc _ ≤ 128 * egloRScale n m * qSl k c₁ := hOpenWt1
      _ = 2 * B0 * qSl k c₁ := by dsimp only [B0]; ring
  have hU3 := weightedSum_egloWeightedDelta_norm_oneStep_drift hn3 hR0RB2 hk hC0 huMax heta1
    (fun _ => 1) (fun _ => by norm_num) true B₃.cell
    (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) (fun _ => microSubCellPts hn R0 M_dir hm B₃)
    (fun _ => microSubCellPts_subset_cell hn R0 M_dir hm B₃) ω hProb hNotAb hNonempty
    (fun v hv => hLiveAll v (Finset.mem_inter.mp hv).1 (Or.inr (Or.inr (Finset.mem_inter.mp hv).2)))
    hSlackAll (W_cap := B0) hQPos hR1NN hHslNN hPthinNN hcPos hLPos hΔEach1 hδY0 hQGe (hR1BlockLe B₃.cell (by simp))
    (fun v hv => hSlLe v (Finset.mem_inter.mp hv).1) (hCapNext B₃.cell (by simp)) (hRateLeL B₃.cell (by simp))
    (hΔLe B₃.cell (by simp)) hW3 hO3
    (fun v hv => hDeltaB3 v (Finset.mem_inter.mp hv).1 (Or.inr (Or.inr (Finset.mem_inter.mp hv).2)))
  have hU2 := weightedSum_egloWeightedDelta_norm_oneStep_drift hn3 hR0RB2 hk hC0 huMax heta1
    (fun _ => 1) (fun _ => by norm_num) true c₂
    (fun ij : Fin m × Fin m => egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩)
    (fun ij => microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) ω hProb hNotAb hNonempty
    (fun v hv => hLiveAll v (Finset.mem_inter.mp hv).1 (Or.inr (Or.inl (Finset.mem_inter.mp hv).2)))
    hSlackAll (W_cap := B0) hQPos hR1NN hHslNN hPthinNN hcPos hLPos hΔEach1 hδY0 hQGe (hR1BlockLe c₂ (by simp))
    (fun v hv => hSlLe v (Finset.mem_inter.mp hv).1) (hCapNext c₂ (by simp)) (hRateLeL c₂ (by simp))
    (hΔLe c₂ (by simp)) hW2 hO2
    (fun v hv => hDeltaB3 v (Finset.mem_inter.mp hv).1 (Or.inr (Or.inl (Finset.mem_inter.mp hv).2)))
  have hU1 := weightedSum_egloWeightedDelta_norm_oneStep_drift hn3 hR0RB2 hk hC0 huMax heta1
    (fun _ => 1) (fun _ => by norm_num) true c₁
    (fun ij : Fin m × Fin m => egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩)
    (fun ij => microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) ω hProb hNotAb hNonempty
    (fun v hv => hLiveAll v (Finset.mem_inter.mp hv).1 (Or.inl (Finset.mem_inter.mp hv).2))
    hSlackAll (W_cap := B0) hQPos hR1NN hHslNN hPthinNN hcPos hLPos hΔEach1 hδY0 hQGe (hR1BlockLe c₁ (by simp))
    (fun v hv => hSlLe v (Finset.mem_inter.mp hv).1) (hCapNext c₁ (by simp)) (hRateLeL c₁ (by simp))
    (hΔLe c₁ (by simp)) hW1 hO1
    (fun v hv => hDeltaB3 v (Finset.mem_inter.mp hv).1 (Or.inl (Finset.mem_inter.mp hv).2))
  dsimp only at hU3 hU2 hU1; simp only [↓reduceIte] at hU3 hU2 hU1
  let F : ℕ → (Fin 3 × PaperBand1DirIdx R0 → Bool) → ℝ := fun t σ =>
    f1 t (fun d => σ (0, d)) * f2 t (fun d => σ (1, d)) * f3 t (fun d => σ (2, d))
  have hP0_base := band1SigProbStep_prod3_sub_metzler hn c₁ c₂ B₃.cell hcPos hLPos hR1NN hCapNext hRateLeL hR1BlockLe
  dsimp only at hP0_base
  have hP0_rhs0 : 0 ≤ 3 * (card1D * errE) + 3 * varB ^ 2 + varB ^ 3 := by
    have he10 : 0 ≤ e1 := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hcPos.le
    have herr0 : 0 ≤ errE := add_nonneg (mul_nonneg (Nat.cast_nonneg _) he10) (sq_nonneg _)
    have hvar0 : 0 ≤ varB := add_nonneg (mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) hR1NN)) (mul_nonneg (Nat.cast_nonneg _) herr0)
    positivity
  have hP0 : (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      |(B_trip * F (k + 1) σ - B_trip * F k σ) - (metzlerOp rVec (fun τ => B_trip * F k τ) σ - B_trip * F k σ)|) ≤
      B0 * (3 * (card1D * errE) + 3 * varB ^ 2 + varB ^ 3) := by
    have hEq : (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
        |(B_trip * F (k + 1) σ - B_trip * F k σ) - (metzlerOp rVec (fun τ => B_trip * F k τ) σ - B_trip * F k σ)|) =
        B_trip * ∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
          |(F (k + 1) σ - F k σ) - (metzlerOp rVec (F k) σ - F k σ)| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
      rw [metzlerOp_sub_id_const_mul, show (B_trip * F (k + 1) σ - B_trip * F k σ) - B_trip * (metzlerOp rVec (F k) σ - F k σ) =
        B_trip * ((F (k + 1) σ - F k σ) - (metzlerOp rVec (F k) σ - F k σ)) by ring, abs_mul, abs_of_nonneg hBTripNN]
    rw [hEq]
    exact le_trans (mul_le_mul_of_nonneg_left hP0_base hBTripNN) (mul_le_mul_of_nonneg_right hBTripLe hP0_rhs0)
  let U3 : ℕ → FullProcessState n (PaperBand1LineIdx n R0) → Band1StateSig R0 → ℝ := fun t s τ =>
    ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
      (weightedStateOpenCount (fun _ => 1) s (microSubCellPts hn R0 M_dir hm B₃) τ / qSl t B₃.cell -
       ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * band1SigProbStep M_dir n t B₃.cell τ)
  let U2 : ℕ → FullProcessState n (PaperBand1LineIdx n R0) → Band1StateSig R0 → ℝ := fun t s τ =>
    ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      (weightedStateOpenCount (fun _ => 1) s (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) τ / qSl t c₂ -
       ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) * band1SigProbStep M_dir n t c₂ τ)
  let U1 : ℕ → FullProcessState n (PaperBand1LineIdx n R0) → Band1StateSig R0 → ℝ := fun t s τ =>
    ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
      (weightedStateOpenCount (fun _ => 1) s (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) τ / qSl t c₁ -
       ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) * band1SigProbStep M_dir n t c₁ τ)
  have hP3 : (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      |μ.condExp ℱ k (fun ω' => f1 (k + 1) (fun d => σ (0, d)) * f2 (k + 1) (fun d => σ (1, d)) * U3 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (2, d)) -
          f1 k (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * U3 k st (fun d => σ (2, d))) ω -
       ((metzlerOp rVec (fun τ => f1 k (fun d => τ (0, d)) * f2 k (fun d => τ (1, d)) * U3 k st (fun d => τ (2, d))) σ -
         f1 k (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * U3 k st (fun d => σ (2, d))) -
        f1 k (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * δ3 (fun d => σ (2, d)))|) ≤
      E_u + (2 * (card1D * errE) + varB ^ 2) * (3 * B0) +
        (2 * varB + varB ^ 2) * (E_u + (6 * (D_card * R1_max) + 6 * δ_Y) * B0) :=
    condExp_prod3_fluct_sub_metzler μ ℱ k ω hFib r1 r2 r3 (f1 k) (f1 (k + 1)) (f2 k) (f2 (k + 1))
      hS1 hS2 hV1 hV2 hE1 hE2 (fun ω' τ => U3 k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) τ)
      (fun ω' τ => U3 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) τ)
      (fun τ ω' hH => by have hK : ω' ⟨k, Nat.lt_succ_of_le hk.le⟩ = st := congrFun hH ⟨k, by omega⟩; rw [hK]) δ3 hU3.1 hU3.2.1 hU3.2.2
  have hP2 : (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      |μ.condExp ℱ k (fun ω' => U2 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (1, d)) * f1 (k + 1) (fun d => σ (0, d)) * f3 (k + 1) (fun d => σ (2, d)) -
          U2 k st (fun d => σ (1, d)) * f1 k (fun d => σ (0, d)) * f3 k (fun d => σ (2, d))) ω -
       ((metzlerOp rVec (fun τ => U2 k st (fun d => τ (1, d)) * f1 k (fun d => τ (0, d)) * f3 k (fun d => τ (2, d))) σ -
         U2 k st (fun d => σ (1, d)) * f1 k (fun d => σ (0, d)) * f3 k (fun d => σ (2, d))) -
        δ2 (fun d => σ (1, d)) * f1 k (fun d => σ (0, d)) * f3 k (fun d => σ (2, d)))|) ≤
      E_u + (2 * (card1D * errE) + varB ^ 2) * (3 * B0) +
        (2 * varB + varB ^ 2) * (E_u + (6 * (D_card * R1_max) + 6 * δ_Y) * B0) :=
    condExp_prod3_fluct_mid_sub_metzler μ ℱ k ω hFib r1 r2 r3 (f1 k) (f1 (k + 1)) (f3 k) (f3 (k + 1))
      hS1 hS3 hV1 hV3 hE1 hE3 (fun ω' τ => U2 k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) τ)
      (fun ω' τ => U2 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) τ)
      (fun τ ω' hH => by have hK : ω' ⟨k, Nat.lt_succ_of_le hk.le⟩ = st := congrFun hH ⟨k, by omega⟩; rw [hK]) δ2 hU2.1 hU2.2.1 hU2.2.2
  have hP1 : (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      |μ.condExp ℱ k (fun ω' => U1 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (0, d)) * f2 (k + 1) (fun d => σ (1, d)) * f3 (k + 1) (fun d => σ (2, d)) -
          U1 k st (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * f3 k (fun d => σ (2, d))) ω -
       ((metzlerOp rVec (fun τ => U1 k st (fun d => τ (0, d)) * f2 k (fun d => τ (1, d)) * f3 k (fun d => τ (2, d))) σ -
         U1 k st (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * f3 k (fun d => σ (2, d))) -
        δ1 (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * f3 k (fun d => σ (2, d)))|) ≤
      E_u + (2 * (card1D * errE) + varB ^ 2) * (3 * B0) +
        (2 * varB + varB ^ 2) * (E_u + (6 * (D_card * R1_max) + 6 * δ_Y) * B0) :=
    condExp_prod3_fluct_fst_sub_metzler μ ℱ k ω hFib r1 r2 r3 (f2 k) (f2 (k + 1)) (f3 k) (f3 (k + 1))
      hS2 hS3 hV2 hV3 hE2 hE3 (fun ω' τ => U1 k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) τ)
      (fun ω' τ => U1 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) τ)
      (fun τ ω' hH => by have hK : ω' ⟨k, Nat.lt_succ_of_le hk.le⟩ = st := congrFun hH ⟨k, by omega⟩; rw [hK]) δ1 hU1.1 hU1.2.1 hU1.2.2
  have hTRNormEq : ∀ t s (σ : Fin 3 × PaperBand1DirIdx R0 → Bool),
      TR t s σ / qDen t =
      B_trip * F t σ +
      f1 t (fun d => σ (0, d)) * f2 t (fun d => σ (1, d)) * U3 t s (fun d => σ (2, d)) +
      U2 t s (fun d => σ (1, d)) * f1 t (fun d => σ (0, d)) * f3 t (fun d => σ (2, d)) +
      U1 t s (fun d => σ (0, d)) * f2 t (fun d => σ (1, d)) * f3 t (fun d => σ (2, d)) := by
    intro t s σ
    set σ₁ : Band1StateSig R0 := fun d => σ (0, d)
    set σ₂ : Band1StateSig R0 := fun d => σ (1, d)
    set σ₃ : Band1StateSig R0 := fun d => σ (2, d)
    have hW1Eq : ∀ (A : Finset (Fin n × Fin n)) (τ : Band1StateSig R0),
        weightedStateOpenCount (fun _ => 1) s A τ = ((stateLabeledOpenSet s A τ).card : ℝ) := fun A τ => by
      unfold weightedStateOpenCount; rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hDQ : ∀ (B : MicroSubCell R0 m) (τ : Band1StateSig R0),
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t s B τ / qSl t B.cell =
          weightedStateOpenCount (fun _ => 1) s (microSubCellPts hn R0 M_dir hm B) τ / qSl t B.cell -
          ((microSubCellPts hn R0 M_dir hm B).card : ℝ) * band1SigProbStep M_dir n t B.cell τ := fun B τ => by
      unfold egloDeltaQ egloQOpen; rw [hW1Eq]
      have hqB : qSl t B.cell ≠ 0 := (hQSlPos t B.cell).ne'
      dsimp only [qSl] at hqB ⊢; field_simp [hqB]
    have hU3Eq : U3 t s σ₃ = (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t s B₃ σ₃) / qSl t B₃.cell := by
      dsimp only [U3]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]; rw [mul_div_assoc, hDQ]
    have hU2Eq : U2 t s σ₂ = (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t s ⟨c₂, ij.1, ij.2⟩ σ₂) / qSl t c₂ := by
      dsimp only [U2]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ij _ => by rw [mul_div_assoc, hDQ]
    have hU1Eq : U1 t s σ₁ = (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t s ⟨c₁, ij.1, ij.2⟩ σ₁) / qSl t c₁ := by
      dsimp only [U1]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ij _ => by rw [mul_div_assoc, hDQ]
    rw [hU3Eq, hU2Eq, hU1Eq]
    dsimp only [TR]; unfold egloTR; dsimp only [qDen, qSl, B_trip, F, f1, f2, f3]
    set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c₁
    set q2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c₂
    set q3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t B₃.cell
    set b1 := band1SigProbStep M_dir n t c₁ σ₁
    set b2 := band1SigProbStep M_dir n t c₂ σ₂
    set b3 := band1SigProbStep M_dir n t B₃.cell σ₃
    set D3 := egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t s B₃ σ₃
    set D2 := ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t s ⟨c₂, ij.1, ij.2⟩ σ₂
    set D1 := ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
      egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t s ⟨c₁, ij.1, ij.2⟩ σ₁
    have hq1 : q1 ≠ 0 := (Real.exp_pos _).ne'
    have hq2 : q2 ≠ 0 := (Real.exp_pos _).ne'
    have hq3 : q3 ≠ 0 := (Real.exp_pos _).ne'
    exact sd_tr_norm_eq_3 hq1 hq2 hq3
  have hPt : ∀ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' => TR (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - TR k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) σ) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * TR k st σ) -
       ((metzlerOp rVec (fun τ => TR k st τ / qDen k) σ - TR k st σ / qDen k) -
        (f1 k (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * δ3 (fun d => σ (2, d)) +
         δ2 (fun d => σ (1, d)) * f1 k (fun d => σ (0, d)) * f3 k (fun d => σ (2, d)) +
         δ1 (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * f3 k (fun d => σ (2, d))))| ≤
      |(B_trip * F (k + 1) σ - B_trip * F k σ) - (metzlerOp rVec (fun τ => B_trip * F k τ) σ - B_trip * F k σ)| +
      |μ.condExp ℱ k (fun ω' => f1 (k + 1) (fun d => σ (0, d)) * f2 (k + 1) (fun d => σ (1, d)) * U3 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (2, d)) -
          f1 k (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * U3 k st (fun d => σ (2, d))) ω -
       ((metzlerOp rVec (fun τ => f1 k (fun d => τ (0, d)) * f2 k (fun d => τ (1, d)) * U3 k st (fun d => τ (2, d))) σ -
         f1 k (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * U3 k st (fun d => σ (2, d))) -
        f1 k (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * δ3 (fun d => σ (2, d)))| +
      |μ.condExp ℱ k (fun ω' => U2 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (1, d)) * f1 (k + 1) (fun d => σ (0, d)) * f3 (k + 1) (fun d => σ (2, d)) -
          U2 k st (fun d => σ (1, d)) * f1 k (fun d => σ (0, d)) * f3 k (fun d => σ (2, d))) ω -
       ((metzlerOp rVec (fun τ => U2 k st (fun d => τ (1, d)) * f1 k (fun d => τ (0, d)) * f3 k (fun d => τ (2, d))) σ -
         U2 k st (fun d => σ (1, d)) * f1 k (fun d => σ (0, d)) * f3 k (fun d => σ (2, d))) -
        δ2 (fun d => σ (1, d)) * f1 k (fun d => σ (0, d)) * f3 k (fun d => σ (2, d)))| +
      |μ.condExp ℱ k (fun ω' => U1 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (0, d)) * f2 (k + 1) (fun d => σ (1, d)) * f3 (k + 1) (fun d => σ (2, d)) -
          U1 k st (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * f3 k (fun d => σ (2, d))) ω -
       ((metzlerOp rVec (fun τ => U1 k st (fun d => τ (0, d)) * f2 k (fun d => τ (1, d)) * f3 k (fun d => τ (2, d))) σ -
         U1 k st (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * f3 k (fun d => σ (2, d))) -
        δ1 (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * f3 k (fun d => σ (2, d)))| := by
    intro σ
    have hStep := condExp_norm_step_eq μ ℱ k ω hFib
      (fun ω' => TR k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) σ)
      (fun ω' => TR (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ)
      (fun ω' hH => by have hK : ω' ⟨k, Nat.lt_succ_of_le hk.le⟩ = st := congrFun hH ⟨k, by omega⟩; rw [hK]) (hQDenPos k).ne' (hQDenPos (k + 1)).ne'
    have hSplitCond : μ.condExp ℱ k (fun ω' => TR (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ / qDen (k + 1) -
          TR k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) σ / qDen k) ω =
        (B_trip * F (k + 1) σ - B_trip * F k σ) +
        μ.condExp ℱ k (fun ω' => f1 (k + 1) (fun d => σ (0, d)) * f2 (k + 1) (fun d => σ (1, d)) * U3 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (2, d)) -
          f1 k (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * U3 k st (fun d => σ (2, d))) ω +
        μ.condExp ℱ k (fun ω' => U2 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (1, d)) * f1 (k + 1) (fun d => σ (0, d)) * f3 (k + 1) (fun d => σ (2, d)) -
          U2 k st (fun d => σ (1, d)) * f1 k (fun d => σ (0, d)) * f3 k (fun d => σ (2, d))) ω +
        μ.condExp ℱ k (fun ω' => U1 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (0, d)) * f2 (k + 1) (fun d => σ (1, d)) * f3 (k + 1) (fun d => σ (2, d)) -
          U1 k st (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * f3 k (fun d => σ (2, d))) ω := by
      have hCong := sd_condExp_congr_fiber μ ℱ k ω
        (fun ω' => TR (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ / qDen (k + 1) - TR k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) σ / qDen k)
        (fun ω' => (B_trip * F (k + 1) σ - B_trip * F k σ) +
          (f1 (k + 1) (fun d => σ (0, d)) * f2 (k + 1) (fun d => σ (1, d)) * U3 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (2, d)) -
            f1 k (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * U3 k st (fun d => σ (2, d))) +
          (U2 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (1, d)) * f1 (k + 1) (fun d => σ (0, d)) * f3 (k + 1) (fun d => σ (2, d)) -
            U2 k st (fun d => σ (1, d)) * f1 k (fun d => σ (0, d)) * f3 k (fun d => σ (2, d))) +
          (U1 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (0, d)) * f2 (k + 1) (fun d => σ (1, d)) * f3 (k + 1) (fun d => σ (2, d)) -
            U1 k st (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * f3 k (fun d => σ (2, d))))
        (fun ω' hH => by have hK : ω' ⟨k, Nat.lt_succ_of_le hk.le⟩ = st := congrFun hH ⟨k, by omega⟩; rw [hTRNormEq (k + 1), hTRNormEq k, hK]; exact sd_sub_add4)
      rw [hCong, μ.condExp_add ℱ k, μ.condExp_add ℱ k, μ.condExp_add ℱ k, μ.condExp_const ℱ k _ ω hFib]
    have hMet : metzlerOp rVec (fun τ => TR k st τ / qDen k) σ - TR k st σ / qDen k =
        (metzlerOp rVec (fun τ => B_trip * F k τ) σ - B_trip * F k σ) +
        (metzlerOp rVec (fun τ => f1 k (fun d => τ (0, d)) * f2 k (fun d => τ (1, d)) * U3 k st (fun d => τ (2, d))) σ -
         f1 k (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * U3 k st (fun d => σ (2, d))) +
        (metzlerOp rVec (fun τ => U2 k st (fun d => τ (1, d)) * f1 k (fun d => τ (0, d)) * f3 k (fun d => τ (2, d))) σ -
         U2 k st (fun d => σ (1, d)) * f1 k (fun d => σ (0, d)) * f3 k (fun d => σ (2, d))) +
        (metzlerOp rVec (fun τ => U1 k st (fun d => τ (0, d)) * f2 k (fun d => τ (1, d)) * f3 k (fun d => τ (2, d))) σ -
         U1 k st (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * f3 k (fun d => σ (2, d))) := by
      have hFun : (fun τ => TR k st τ / qDen k) = fun τ =>
          B_trip * F k τ +
          f1 k (fun d => τ (0, d)) * f2 k (fun d => τ (1, d)) * U3 k st (fun d => τ (2, d)) +
          U2 k st (fun d => τ (1, d)) * f1 k (fun d => τ (0, d)) * f3 k (fun d => τ (2, d)) +
          U1 k st (fun d => τ (0, d)) * f2 k (fun d => τ (1, d)) * f3 k (fun d => τ (2, d)) :=
        funext fun τ => hTRNormEq k st τ
      rw [hFun, hTRNormEq k st σ, metzlerOp_sub_id_add, metzlerOp_sub_id_add, metzlerOp_sub_id_add]
    rw [hStep, hSplitCond, hMet]; exact sd_tri4_split
  calc ∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool, _
      ≤ (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool, |(B_trip * F (k + 1) σ - B_trip * F k σ) - (metzlerOp rVec (fun τ => B_trip * F k τ) σ - B_trip * F k σ)|) +
        (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool, |μ.condExp ℱ k (fun ω' => f1 (k + 1) (fun d => σ (0, d)) * f2 (k + 1) (fun d => σ (1, d)) * U3 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (2, d)) -
            f1 k (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * U3 k st (fun d => σ (2, d))) ω -
         ((metzlerOp rVec (fun τ => f1 k (fun d => τ (0, d)) * f2 k (fun d => τ (1, d)) * U3 k st (fun d => τ (2, d))) σ -
           f1 k (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * U3 k st (fun d => σ (2, d))) -
          f1 k (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * δ3 (fun d => σ (2, d)))|) +
        (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool, |μ.condExp ℱ k (fun ω' => U2 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (1, d)) * f1 (k + 1) (fun d => σ (0, d)) * f3 (k + 1) (fun d => σ (2, d)) -
            U2 k st (fun d => σ (1, d)) * f1 k (fun d => σ (0, d)) * f3 k (fun d => σ (2, d))) ω -
         ((metzlerOp rVec (fun τ => U2 k st (fun d => τ (1, d)) * f1 k (fun d => τ (0, d)) * f3 k (fun d => τ (2, d))) σ -
           U2 k st (fun d => σ (1, d)) * f1 k (fun d => σ (0, d)) * f3 k (fun d => σ (2, d))) -
          δ2 (fun d => σ (1, d)) * f1 k (fun d => σ (0, d)) * f3 k (fun d => σ (2, d)))|) +
        (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool, |μ.condExp ℱ k (fun ω' => U1 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (0, d)) * f2 (k + 1) (fun d => σ (1, d)) * f3 (k + 1) (fun d => σ (2, d)) -
            U1 k st (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * f3 k (fun d => σ (2, d))) ω -
         ((metzlerOp rVec (fun τ => U1 k st (fun d => τ (0, d)) * f2 k (fun d => τ (1, d)) * f3 k (fun d => τ (2, d))) σ -
           U1 k st (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * f3 k (fun d => σ (2, d))) -
          δ1 (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) * f3 k (fun d => σ (2, d)))|) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun σ _ => hPt σ
    _ ≤ _ := by
        have hS := add_le_add (add_le_add (add_le_add hP0 hP3) hP2) hP1
        refine le_trans hS (le_of_eq ?_); ring

/-- **ASSEMBLED 1-STEP NORMALIZED DRIFT BOUND FOR `R_k = egloROpenWt (1) - egloTR`**!
    Directly matches `hStepDrift` in `concretePaperSpecFull_prodMetzler_truncated_firstFailure_tail_var`. -/
theorem egloR_stepDrift_le
    {n N k R0 M_dir RB2 m : ℕ} (hn3 : 3 ≤ n) (hR0RB2 : R0 ≤ RB2) (hm : 0 < m) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hLiveAll : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      (v ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁ ∨
       v ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂ ∨
       v ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir B₃.cell) →
      let spec := concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      v ∈ spec.livePts k ∧
      band2DelProb spec k st v ≤ spec.hLowMax k ∧
      (spec.hLowMax k - band2DelProb spec k st v) + spec.pSub k v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {Q_min p_col_max M_4cyc M_cone R1_max H_sl_max P_thin_max c_cap L Δ_max δ_Y ε_X osc_T3 osc_W : ℝ}
    (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max) (hM4NN : 0 ≤ M_4cyc) (hMconeNN : 0 ≤ M_cone)
    (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max)
    (hcPos : 0 < c_cap) (hLPos : 0 < L) (hΔ1 : 3 * Δ_max ≤ 1)
    (hδY0 : 0 ≤ δ_Y) (hεX0 : 0 ≤ ε_X) (hOscT30 : 0 ≤ osc_T3) (hOscW0 : 0 ≤ osc_W)
    (hQGe : ∀ c' ∈ (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      Q_min ≤ (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).cellPts c').card : ℝ))
    (hColHit : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet →
      v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet → u ≠ v →
      RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      let spec := concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1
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
      (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1_max)
    (hR1BlockLe : ∀ c ∈ ({c₁, c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c.band1Band d) ≤ R1_max)
    (hSlLe : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      let spec := concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st u + band3DelProb spec k st u ≤ H_sl_max ∧
      pThinOfState spec k st u ≤ P_thin_max)
    (hCapNext : ∀ c ∈ ({c₁, c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1CumLoadStep M_dir n (k + 1) d.1 (c.band1Band d) ≤ 2 - c_cap)
    (hRateLeL : ∀ c ∈ ({c₁, c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1TildeLambda M_dir (certStageOfStep n k) d.1 (c.band1Band d) ≤ L)
    (hΔLe : ∀ c ∈ ({c₁, c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (hDeltaB3 : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      (u ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁ ∨
       u ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂ ∨
       u ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir B₃.cell) →
      let spec := concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      |band3DelProb spec k st u -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 k u * (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_Y)
    (hOpenB3 : (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃).card : ℝ) ≤
      2 * egloScaleB n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpenWt3 : egloT3 (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm c₁ c₂ B₃ *
      (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃).card : ℝ) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpenC2 : (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂).card : ℝ) ≤
      ((n : ℝ) ^ 2) * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOpenC1 : (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁).card : ℝ) ≤
      ((n : ℝ) ^ 2) * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₁)
    (hOpenWt2 : (∑ ij : Fin m × Fin m,
      egloT2 (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOpenWt1 : (∑ ij : Fin m × Fin m,
      egloT1 (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₁)
    (hBTripLe : egloBTrip (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ 64 * egloRScale n m)
    (hStk3 : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃,
      ∀ σ₁ σ₂ : Band1StateSig R0,
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      |(band3CollinearPairs RB2 v
          (stateLabeledOpenSet st (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁) σ₁)
          (stateLabeledOpenSet st (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂) σ₂) : ℝ) -
        (band3CollinearPairs RB2 v
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂) : ℝ) *
          (band1SigProbStep M_dir n k c₁ σ₁ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₁) *
          (band1SigProbStep M_dir n k c₂ σ₂ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)| ≤
      ε_X * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₁ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hStk2 : ∀ w ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂,
      ∀ σ₁ σ₃ : Band1StateSig R0,
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      |(band3CollinearPairs RB2 w
          (stateLabeledOpenSet st (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁) σ₁)
          (stateLabeledOpenSet st (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃) σ₃) : ℝ) -
        (band3CollinearPairs RB2 w
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃) : ℝ) *
          (band1SigProbStep M_dir n k c₁ σ₁ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₁) *
          (band1SigProbStep M_dir n k B₃.cell σ₃ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)| ≤
      ε_X * ((band3CollinearPairs RB2 w
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₁ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hStk1 : ∀ p ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁,
      ∀ σ₂ σ₃ : Band1StateSig R0,
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      |(band3CollinearPairs RB2 p
          (stateLabeledOpenSet st (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃) σ₃)
          (stateLabeledOpenSet st (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂) σ₂) : ℝ) -
        (band3CollinearPairs RB2 p
          (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃)
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂) : ℝ) *
          (band1SigProbStep M_dir n k c₂ σ₂ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂) *
          (band1SigProbStep M_dir n k B₃.cell σ₃ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)| ≤
      ε_X * ((band3CollinearPairs RB2 p
          (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃)
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOsc3 : ∀ v ∈ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃,
      |(band3CollinearPairs RB2 v (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂) : ℝ) -
        egloT3 (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm c₁ c₂ B₃| ≤ osc_T3 * (((n : ℝ) ^ 2) * Real.log (n : ℝ)))
    (hOsc2 : (∑ ij : Fin m × Fin m, ∑ w ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
      |(band3CollinearPairs RB2 w (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃) : ℝ) -
        egloT2 (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOsc1 : (∑ ij : Fin m × Fin m, ∑ p ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
      |(band3CollinearPairs RB2 p (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃)
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂) : ℝ) -
        egloT1 (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₁) :
    let hn : 0 < n := sd_pos_of_ge3 hn3
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₁ * qSl t c₂ * qSl t B₃.cell
    let rVec := prod3Rates M_dir n k c₁ c₂ B₃.cell
    let Z : ℕ → FullProcessState n (PaperBand1LineIdx n R0) → (Fin 3 × PaperBand1DirIdx R0 → Bool) → ℝ := fun t s σ =>
      egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) s c₁ c₂ B₃ σ -
      egloTR hn R0 M_dir RB2 hm C0 uMax eta1 t s c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))
    let openTripCard : ℝ :=
      ∑ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
        (band3CollinearPairs RB2 v
          (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁)
          (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
    let D_card : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let card1D : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    let card2D : ℝ := card1D ^ 2
    let card3 : ℝ := (Fintype.card (Fin 3 × PaperBand1DirIdx R0 → Bool) : ℝ)
    let D1 : ℕ := Fintype.card (PaperBand1DirIdx R0) + 1
    let D3 : ℕ := 3 * Fintype.card (PaperBand1DirIdx R0) + 3
    let pairCap1 : ℝ := 2 / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
    let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
    let e1 : ℝ := 4 * (L / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L / (c_cap * (n : ℝ)) + e1
    let errE : ℝ := D_card * e1 + (D_card * stepB) ^ 2
    let varB : ℝ := 2 * (D_card * R1_max) + card1D * errE
    let e_single : ℝ := H_sl_max * P_thin_max + 2 * ((D1 : ℝ) ^ 3) * pairCap1 +
      (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δ_max ^ 2 + 2 * Δ_max * (D_card * R1_max)
    let B0 : ℝ := 64 * egloRScale n m
    let E_u : ℝ := (6 * card1D * e_single + card1D * errE) * B0
    (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' => Z (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - Z k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) σ) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * Z k st σ) -
       (metzlerOp rVec (fun τ => Z k st τ / qDen k) σ - Z k st σ / qDen k)|) ≤
      (openTripCard / qDen (k + 1)) *
        (card3 * (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap) +
         (3 / 2 : ℝ) * certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (3 * Δ_max) ^ 2 +
         18 * Δ_max * (D_card * R1_max)) +
      B0 * (3 * (card1D * errE) + 3 * varB ^ 2 + varB ^ 3) +
      3 * (E_u + (2 * (card1D * errE) + varB ^ 2) * (3 * B0) +
        (2 * varB + varB ^ 2) * (E_u + (6 * (D_card * R1_max) + 6 * δ_Y) * B0)) +
      3 * δ_Y * (2 * card2D * ε_X * (1 + 129 + osc_W) + 2 * (osc_T3 + osc_W)) * egloRScale n m +
      72 * Δ_max * δ_Y * B0 := by
  intro hn spec μ ℱ st qSl qDen rVec Z openTripCard D_card card1D card2D card3 D1 D3 pairCap1 pairCap e1 stepB errE varB e_single B0 E_u
  have hQDenPos : ∀ t, 0 < qDen t := fun t => mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _)
  set Δsum_raw : ℝ :=
    (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₁ -
     concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁) * Real.log (n : ℝ) +
    (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ -
     concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) * Real.log (n : ℝ) +
    (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell -
     concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell) * Real.log (n : ℝ)
  have hΔc1 := hΔLe c₁ (by simp)
  have hΔc2 := hΔLe c₂ (by simp)
  have hΔc3 := hΔLe B₃.cell (by simp)
  have hΔSum1 : Δsum_raw ≤ 1 := by
    dsimp only [Δsum_raw]; linarith only [hΔc1, hΔc2, hΔc3, hΔ1]
  have hRat3 := concreteQSlHatGen_prod3_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c₁ c₂ B₃.cell hΔSum1
  have hΔsumLe : 0 ≤ Δsum_raw ∧ Δsum_raw ≤ 3 * Δ_max :=
    ⟨hRat3.1, by dsimp only [Δsum_raw]; linarith only [hΔc1, hΔc2, hΔc3]⟩
  let deltaB3 : (Fin n × Fin n) → ℝ := fun u =>
    band3DelProb spec k st u -
      concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k u * (Real.log (n : ℝ) / (n : ℝ))
  let δ3 : Band1StateSig R0 → ℝ := fun τ =>
    (1 / qSl (k + 1) B₃.cell) * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
      ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) τ, (1 : ℝ) * deltaB3 v
  let δ2 : Band1StateSig R0 → ℝ := fun τ =>
    (1 / qSl (k + 1) c₂) * ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) τ, (1 : ℝ) * deltaB3 w
  let δ1 : Band1StateSig R0 → ℝ := fun τ =>
    (1 / qSl (k + 1) c₁) * ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
      ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) τ, (1 : ℝ) * deltaB3 p
  -- Piece 1: Raw `egloROpenWt` core drift:
  have hRaw := egloROpenWt_norm_drift_core hn3 hR0RB2 hk hC0 huMax heta1 hm (fun _ => 1) (fun _ => by norm_num)
    c₁ c₂ B₃ ω hProb hNotAb hNonempty
    (fun v hv hvIn => hLiveAll v hv (by rcases hvIn with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (microSubCellPts_subset_cell hn R0 M_dir hm B₃ h))))
    hSlackAll hQPos hColNN hM4NN hMconeNN hR1NN hHslNN hPthinNN
    hQGe hColHit hM4 hCone hR1Le hR1BlockLe hSlLe hΔSum1
  have hRaw' :
      (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
        |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' =>
              egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ -
              egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ σ) ω +
          (1 / qDen (k + 1) - 1 / qDen k) * egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ σ) -
         ((metzlerOp rVec (fun τ => egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ τ / qDen k) σ -
           egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ σ / qDen k) -
          (1 / qDen (k + 1)) *
            ((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (2, d)),
                (1 : ℝ) * deltaB3 v *
                  (band3CollinearPairs RB2 v
                    (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) (fun d => σ (0, d)))
                    (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (1, d))) : ℝ)) +
             (∑ w ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (1, d)),
                deltaB3 w * egloCoord2OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ (fun d => σ (0, d)) (fun d => σ (2, d)) w) +
             (∑ p ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) (fun d => σ (0, d)),
                deltaB3 p * egloCoord1OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₂ B₃ (fun d => σ (1, d)) (fun d => σ (2, d)) p)))|) ≤
        (openTripCard / qDen (k + 1)) *
          (card3 * (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap) +
           (3 / 2 : ℝ) * certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (3 * Δ_max) ^ 2 +
           18 * Δ_max * (D_card * R1_max)) := by
    refine le_trans hRaw (mul_le_mul_of_nonneg_left ?_ (div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (hQDenPos (k + 1)).le))
    have hSq : Δsum_raw ^ 2 ≤ (3 * Δ_max) ^ 2 := sq_le_sq' (by linarith only [hΔsumLe.1, hΔsumLe.2]) hΔsumLe.2
    have hLin : 6 * Δsum_raw * (D_card * R1_max) ≤ 18 * Δ_max * (D_card * R1_max) :=
      mul_le_mul_of_nonneg_right (by linarith only [hΔsumLe.2]) (mul_nonneg (Nat.cast_nonneg _) hR1NN)
    linarith only [hSq, hLin]
  -- Piece 2: `egloTR` normalized drift:
  have hTR := egloTR_norm_step_drift_le hn3 hR0RB2 hm hk hC0 huMax heta1 c₁ c₂ B₃ ω
    hProb hNotAb hNonempty hLiveAll hSlackAll hQPos hR1NN hHslNN hPthinNN hcPos hLPos hΔ1 hδY0
    hQGe hR1BlockLe hSlLe hCapNext hRateLeL hΔLe hDeltaB3 hBTripLe hOpenWt3 hOpenWt2 hOpenWt1
  -- Piece 3: Exact `δ_B3` cancellation + `72 * Δ_max * δ_Y * B0`:
  have hDelCan := egloR_deltaB3_cancel_norm_le hn3 hm hC0 huMax heta1 st c₁ c₂ B₃ deltaB3
    hΔ1 hδY0 hεX0 hOscT30 hOscW0 hΔLe hDeltaB3 hOpenB3 hOpenWt3 hOpenC2 hOpenC1
    hOpenWt2 hOpenWt1 hBTripLe hStk3 hStk2 hStk1 hOsc3 hOsc2 hOsc1
  -- Combine the 3 pieces via `sd_tri3_diff` (ZERO giant terms!):
  have hPt : ∀ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' => Z (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - Z k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) σ) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * Z k st σ) -
       (metzlerOp rVec (fun τ => Z k st τ / qDen k) σ - Z k st σ / qDen k)| ≤
      |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' =>
            egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ -
            egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ σ) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ σ) -
       ((metzlerOp rVec (fun τ => egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ τ / qDen k) σ -
         egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ σ / qDen k) -
        (1 / qDen (k + 1)) *
          ((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (2, d)),
              (1 : ℝ) * deltaB3 v *
                (band3CollinearPairs RB2 v
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) (fun d => σ (0, d)))
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (1, d))) : ℝ)) +
           (∑ w ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (1, d)),
              deltaB3 w * egloCoord2OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ (fun d => σ (0, d)) (fun d => σ (2, d)) w) +
           (∑ p ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) (fun d => σ (0, d)),
              deltaB3 p * egloCoord1OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₂ B₃ (fun d => σ (1, d)) (fun d => σ (2, d)) p)))| +
      |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' =>
            egloTR hn R0 M_dir RB2 hm C0 uMax eta1 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) -
            egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))) -
       ((metzlerOp rVec (fun τ => egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ (fun d => τ (0, d)) (fun d => τ (1, d)) (fun d => τ (2, d)) / qDen k) σ -
         egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) / qDen k) -
        (band1SigProbStep M_dir n k c₁ (fun d => σ (0, d)) * band1SigProbStep M_dir n k c₂ (fun d => σ (1, d)) * δ3 (fun d => σ (2, d)) +
         δ2 (fun d => σ (1, d)) * band1SigProbStep M_dir n k c₁ (fun d => σ (0, d)) * band1SigProbStep M_dir n k B₃.cell (fun d => σ (2, d)) +
         δ1 (fun d => σ (0, d)) * band1SigProbStep M_dir n k c₂ (fun d => σ (1, d)) * band1SigProbStep M_dir n k B₃.cell (fun d => σ (2, d))))| +
      |(1 / qDen (k + 1)) *
        ((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (2, d)),
            (1 : ℝ) * deltaB3 v *
              (band3CollinearPairs RB2 v
                (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) (fun d => σ (0, d)))
                (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (1, d))) : ℝ)) +
         (∑ w ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (1, d)),
            deltaB3 w * egloCoord2OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ (fun d => σ (0, d)) (fun d => σ (2, d)) w) +
         (∑ p ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) (fun d => σ (0, d)),
            deltaB3 p * egloCoord1OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₂ B₃ (fun d => σ (1, d)) (fun d => σ (2, d)) p)) -
       (band1SigProbStep M_dir n k c₁ (fun d => σ (0, d)) * band1SigProbStep M_dir n k c₂ (fun d => σ (1, d)) * δ3 (fun d => σ (2, d)) +
        δ2 (fun d => σ (1, d)) * band1SigProbStep M_dir n k c₁ (fun d => σ (0, d)) * band1SigProbStep M_dir n k B₃.cell (fun d => σ (2, d)) +
        δ1 (fun d => σ (0, d)) * band1SigProbStep M_dir n k c₂ (fun d => σ (1, d)) * band1SigProbStep M_dir n k B₃.cell (fun d => σ (2, d)))| := by
    intro σ
    have hCondZ : μ.condExp ℱ k (fun ω' => Z (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - Z k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) σ) ω =
        μ.condExp ℱ k (fun ω' => egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ -
            egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ σ) ω -
        μ.condExp ℱ k (fun ω' =>
            egloTR hn R0 M_dir RB2 hm C0 uMax eta1 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) -
            egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))) ω := by
      have h1 := sd_condExp_congr_fiber μ ℱ k ω
        (fun ω' => Z (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - Z k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) σ)
        (fun ω' => (egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ -
            egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ σ) -
          (egloTR hn R0 M_dir RB2 hm C0 uMax eta1 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) -
            egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))))
        (fun ω' hH => by have hK : ω' ⟨k, Nat.lt_succ_of_le hk.le⟩ = st := congrFun hH ⟨k, by omega⟩; dsimp only [Z]; rw [hK]; ring)
      rw [h1, sd_condExp_sub μ ℱ k]
    have hMetZ : metzlerOp rVec (fun τ => Z k st τ / qDen k) σ - Z k st σ / qDen k =
        (metzlerOp rVec (fun τ => egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ τ / qDen k) σ -
         egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ σ / qDen k) -
        (metzlerOp rVec (fun τ => egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ (fun d => τ (0, d)) (fun d => τ (1, d)) (fun d => τ (2, d)) / qDen k) σ -
         egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) / qDen k) := by
      have hFun : (fun τ => Z k st τ / qDen k) = fun τ =>
          egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ τ / qDen k -
          egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ (fun d => τ (0, d)) (fun d => τ (1, d)) (fun d => τ (2, d)) / qDen k :=
        funext fun τ => sub_div _ _ _
      rw [hFun, show Z k st σ / qDen k = _ from sub_div _ _ _, metzlerOp_sub_id_sub]
    have hZAt : Z k st σ = egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ σ -
        egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) := rfl
    rw [hCondZ, hMetZ, hZAt, sd_lin_sub]
    exact sd_tri3_diff
  calc ∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool, _
      ≤ (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool, |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' =>
            egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ -
            egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ σ) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ σ) -
       ((metzlerOp rVec (fun τ => egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ τ / qDen k) σ -
         egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ σ / qDen k) -
        (1 / qDen (k + 1)) *
          ((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (2, d)),
              (1 : ℝ) * deltaB3 v *
                (band3CollinearPairs RB2 v
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) (fun d => σ (0, d)))
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (1, d))) : ℝ)) +
           (∑ w ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (1, d)),
              deltaB3 w * egloCoord2OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ (fun d => σ (0, d)) (fun d => σ (2, d)) w) +
           (∑ p ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) (fun d => σ (0, d)),
              deltaB3 p * egloCoord1OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₂ B₃ (fun d => σ (1, d)) (fun d => σ (2, d)) p)))|) +
        (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool, |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' =>
            egloTR hn R0 M_dir RB2 hm C0 uMax eta1 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) -
            egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))) -
       ((metzlerOp rVec (fun τ => egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ (fun d => τ (0, d)) (fun d => τ (1, d)) (fun d => τ (2, d)) / qDen k) σ -
         egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) / qDen k) -
        (band1SigProbStep M_dir n k c₁ (fun d => σ (0, d)) * band1SigProbStep M_dir n k c₂ (fun d => σ (1, d)) * δ3 (fun d => σ (2, d)) +
         δ2 (fun d => σ (1, d)) * band1SigProbStep M_dir n k c₁ (fun d => σ (0, d)) * band1SigProbStep M_dir n k B₃.cell (fun d => σ (2, d)) +
         δ1 (fun d => σ (0, d)) * band1SigProbStep M_dir n k c₂ (fun d => σ (1, d)) * band1SigProbStep M_dir n k B₃.cell (fun d => σ (2, d))))|) +
        (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool, |(1 / qDen (k + 1)) *
        ((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (2, d)),
            (1 : ℝ) * deltaB3 v *
              (band3CollinearPairs RB2 v
                (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) (fun d => σ (0, d)))
                (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (1, d))) : ℝ)) +
         (∑ w ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (1, d)),
            deltaB3 w * egloCoord2OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ (fun d => σ (0, d)) (fun d => σ (2, d)) w) +
         (∑ p ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) (fun d => σ (0, d)),
            deltaB3 p * egloCoord1OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₂ B₃ (fun d => σ (1, d)) (fun d => σ (2, d)) p)) -
       (band1SigProbStep M_dir n k c₁ (fun d => σ (0, d)) * band1SigProbStep M_dir n k c₂ (fun d => σ (1, d)) * δ3 (fun d => σ (2, d)) +
        δ2 (fun d => σ (1, d)) * band1SigProbStep M_dir n k c₁ (fun d => σ (0, d)) * band1SigProbStep M_dir n k B₃.cell (fun d => σ (2, d)) +
        δ1 (fun d => σ (0, d)) * band1SigProbStep M_dir n k c₂ (fun d => σ (1, d)) * band1SigProbStep M_dir n k B₃.cell (fun d => σ (2, d)))|) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun σ _ => hPt σ
    _ ≤ _ := by
        have hS := add_le_add (add_le_add hRaw' hTR) hDelCan
        refine le_trans hS (le_of_eq ?_); ring

end NoThreeInLine.Closure
