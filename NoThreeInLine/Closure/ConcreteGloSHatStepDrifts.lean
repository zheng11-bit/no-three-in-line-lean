import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloSStepDrifts

/-!
# Concrete `I_glo` Assembled 1-Step Normalized Drift Bounds for `Ŝ_k` (`ConcreteGloSHatStepDrifts`)

Completes the exact assembled 1-step normalized drift bound (`egloSHat_stepDrift_le`) for the
character-weighted placed-open-open Band-3 triple process
`Ŝ_k = egloSOpenWt (egloCharWeight D₀ a isIm) - egloTSHat` (`χ ≠ 1`), using
`egloSOpenWt_norm_drift_core`, `egloSHat_creation_cancel_le`, and `egloSHat_deltaB3_cancel_le`,
with **ZERO `sorry`, ZERO `native_decide`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`**.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

lemma egloWhRhoHat_cur_eq_of_hist {n N k m : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (hk : k < N) (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    {ω ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)}
    (hH : (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N).hist k ω' =
          (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N).hist k ω) :
    egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
      (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm =
    egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
      (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm := by
  unfold egloWhRhoHat
  refine Finset.sum_congr rfl fun j _ => ?_
  have hSt : pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ =
      pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ :=
    agree_of_pathFiltration_eq hk.le hH ⟨j.1, Nat.lt_succ_of_lt (lt_trans j.2 hk)⟩ (Nat.le_of_lt j.2)
  simp only [hSt]

lemma egloWhRhoHat_succ_eq_of_hist {n N k m : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (hk : k < N) (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    {ω ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)}
    (hH : (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N).hist k ω' =
          (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N).hist k ω) :
    egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
      (pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ a isIm =
    egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
      (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ a isIm := by
  unfold egloWhRhoHat
  refine Finset.sum_congr rfl fun j _ => ?_
  have hSt : pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ =
      pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ :=
    agree_of_pathFiltration_eq hk.le hH ⟨j.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ j.2) hk.le)⟩ (Nat.le_of_lt_succ j.2)
  simp only [hSt]

/-- **STANDALONE NORMALIZED `δ_B3` CANCELLATION FOR `Ŝ_k` (`χ ≠ 1`)**! -/
theorem egloSHat_deltaB3_cancel_norm_le
    {n k R0 M_dir RB2 D₀ m : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m) (hD₀ : 0 < D₀)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (deltaB3 : (Fin n × Fin n) → ℝ)
    {Δ_max δ_Y ε_Y ρ_max osc_T3 osc_W : ℝ}
    (hΔ1 : 2 * Δ_max ≤ 1) (hδY0 : 0 ≤ δ_Y) (hεY0 : 0 ≤ ε_Y) (hρMax0 : 0 ≤ ρ_max)
    (hOscT30 : 0 ≤ osc_T3) (hOscW0 : 0 ≤ osc_W)
    (hρLe : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) n k c₁ ≤ ρ_max)
    (hΔLe : ∀ c ∈ ({c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (hDeltaB3 : ∀ u ∈ st.openSet,
      (u ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂ ∨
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
    (hOpenWt2 : (∑ ij : Fin m × Fin m,
      egloT2 (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((st.openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hBTripLe : egloBTrip (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ 64 * egloRScale n m)
    (hStkS3 : ∀ v ∈ st.openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃, ∀ σ₂ : Band1StateSig R0,
      |(band3CollinearPairs RB2 v
          (st.placed ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (stateLabeledOpenSet st (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂) σ₂) : ℝ) -
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 v
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂) : ℝ) *
          (band1SigProbStep M_dir n k c₂ σ₂ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)| ≤
      ε_Y * ((n : ℝ) * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hStkS2Res : ∀ w ∈ st.openSet ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂,
      ∀ σ₃ : Band1StateSig R0, ∀ r : Fin D₀ × Fin D₀,
      |(band3CollinearPairs RB2 w
          (st.placed ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (residueSubFinset D₀ (stateLabeledOpenSet st (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃) σ₃) r) : ℝ) -
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 w
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (residueSubFinset D₀ (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃) r) : ℝ) *
          (band1SigProbStep M_dir n k B₃.cell σ₃ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)| ≤
      ε_Y * (((band3CollinearPairs RB2 w
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (residueSubFinset D₀ (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃) r) : ℝ) +
          egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ)) *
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
    (hOsc2Hat : (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
      |(∑ v ∈ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃,
          band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁) {w} false) -
        egloT2Hat (sd_pos_of_ge3 hn3) R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOscSin2 : (∑ w ∈ st.openSet ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂,
      |∑ v ∈ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃,
        band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁) {w} false|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂) :
    let hn : 0 < n := sd_pos_of_ge3 hn3
    let wt : (Fin n × Fin n) → ℝ := egloCharWeight D₀ a isIm
    let ρ1 : ℝ := unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₂ * qSl t B₃.cell
    let δ3 : Band1StateSig R0 → ℝ := fun τ =>
      (1 / qSl (k + 1) B₃.cell) * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
        ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) τ, wt v * deltaB3 v
    let δ2 : Band1StateSig R0 → ℝ := fun τ =>
      (1 / qSl (k + 1) c₂) * ∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) τ, wt w * deltaB3 w
    let card1D : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      |(1 / qDen (k + 1)) *
        ((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (1, d)),
            wt v * deltaB3 v *
              (band3CollinearPairs RB2 v
                (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (0, d))) : ℝ)) +
         (∑ w ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (0, d)),
            deltaB3 w * egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ (fun d => σ (1, d)) w)) -
       (ρ1 * (band1SigProbStep M_dir n k c₂ (fun d => σ (0, d)) * δ3 (fun d => σ (1, d))) +
        ρ1 * (δ2 (fun d => σ (0, d)) * band1SigProbStep M_dir n k B₃.cell (fun d => σ (1, d))))|) ≤
      3 * δ_Y * (card1D * ε_Y * (130 + ((D₀ : ℝ) ^ 2) + osc_W) + 2 * ρ_max * (osc_T3 + osc_W)) * egloSScale n m +
      24 * Δ_max * δ_Y * ρ_max * ((64 * egloRScale n m) / (n : ℝ)) := by
  intro hn wt ρ1 qSl qDen δ3 δ2 card1D
  have hwt : ∀ v, |wt v| ≤ 1 := egloCharWeight_abs_le_one D₀ a isIm
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hQSlPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
  have hQDenPos : ∀ t, 0 < qDen t := fun t => mul_pos (hQSlPos t c₂) (hQSlPos t B₃.cell)
  have hρ1NN : 0 ≤ ρ1 := div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ n k c₁) hnPos.le
  have hρ1Le : ρ1 ≤ ρ_max / (n : ℝ) := div_le_div_of_nonneg_right hρLe hnPos.le
  set B0 : ℝ := 64 * egloRScale n m
  have hB0NN : 0 ≤ B0 := mul_nonneg (by norm_num) (egloRScale_pos (le_trans (by decide : 2 ≤ 3) hn3) m).le
  have hBTripNN : 0 ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hΔc2 := hΔLe c₂ (by simp)
  have hΔc3 := hΔLe B₃.cell (by simp)
  have hΔSum1 :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) * Real.log (n : ℝ) +
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell) * Real.log (n : ℝ) ≤ 1 := by
    linarith only [hΔc2, hΔc3, hΔ1]
  have hRat2 := concreteQSlHatGen_prod2_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c₂ B₃.cell hΔSum1
  dsimp only at hRat2
  have hΔ0 : 0 ≤ Δ_max := by linarith only [hRat2.1, hΔc2, hΔc3]
  have hΔEach1 : Δ_max ≤ 1 := by linarith only [hΔ0, hΔ1]
  have hRat2Le : qDen k / qDen (k + 1) ≤ 3 := by linarith only [hRat2.2.2.2.2, hΔSum1]
  have hSingleRat : ∀ ca ∈ ({c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      |qSl k ca / qSl (k + 1) ca - 1| ≤ 2 * Δ_max := fun ca hca => by
    have hΔca := hΔLe ca hca
    have hR1 := concreteQSlHatGen_step_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k ca (le_trans hΔca hΔEach1)
    dsimp only at hR1
    rw [abs_of_nonneg (by linarith only [hR1.2.2.2.2.1])]
    linarith only [hR1.2.2.2.2.2, hΔca]
  let f2 := band1SigProbStep M_dir n k c₂
  let f3 := band1SigProbStep M_dir n k B₃.cell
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
  have hO2 : (∑ ij : Fin m × Fin m, |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ 2 * B0 * qSl k c₂ := by
    calc _ ≤ ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) :=
          Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_right
            (abs_egloT2Hat_le_egloT2 hn hm a isIm c₁ _ B₃) (Nat.cast_nonneg _)
      _ ≤ 128 * egloRScale n m * qSl k c₂ := hOpenWt2
      _ = 2 * B0 * qSl k c₂ := by dsimp only [B0]; ring
  have hD3B : (∑ τ : Band1StateSig R0, |δ3 τ|) ≤ 6 * δ_Y * B0 :=
    sd_deltaB3_sum_abs_le hn3 hC0 huMax heta1 wt hwt B₃.cell
      (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) (fun _ => microSubCellPts hn R0 M_dir hm B₃)
      (fun _ => microSubCellPts_subset_cell hn R0 M_dir hm B₃) st deltaB3 (W_cap := B0) hΔEach1 hδY0 hΔc3
      hO3 (fun v hv => hDeltaB3 v (Finset.mem_inter.mp hv).1 (Or.inr (Finset.mem_inter.mp hv).2))
  have hD2B : (∑ τ : Band1StateSig R0, |δ2 τ|) ≤ 6 * δ_Y * B0 :=
    sd_deltaB3_sum_abs_le hn3 hC0 huMax heta1 wt hwt c₂
      (fun ij : Fin m × Fin m => egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
      (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩)
      (fun ij => microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) st deltaB3 (W_cap := B0) hΔEach1 hδY0 hΔc2
      hO2 (fun v hv => hDeltaB3 v (Finset.mem_inter.mp hv).1 (Or.inl (Finset.mem_inter.mp hv).2))
  have hDelCan_raw := egloSHat_deltaB3_cancel_le hn hm hD₀ C0 uMax eta1 k st c₁ c₂ B₃ a isIm deltaB3
    hδY0 hεY0 hρMax0 hOscT30 hOscW0 hρLe
    (fun u hu huIn => hDeltaB3 u hu (by rcases huIn with h | h; exact Or.inl h; exact Or.inr (microSubCellPts_subset_cell hn R0 M_dir hm B₃ h)))
    hOpenB3 hOpenC2 hOpenWt2 hBTripLe hStkS3 hStkS2Res hOsc3 hOsc2 hOsc2Hat hOscSin2
  dsimp only at hDelCan_raw
  let α2 : ℝ := qSl k c₂ / qSl (k + 1) c₂ - 1
  let α3 : ℝ := qSl k B₃.cell / qSl (k + 1) B₃.cell - 1
  have hα2 : |α2| ≤ 2 * Δ_max := hSingleRat c₂ (by simp)
  have hα3 : |α3| ≤ 2 * Δ_max := hSingleRat B₃.cell (by simp)
  let canTerm : Band1StateSig R0 → Band1StateSig R0 → ℝ := fun σ₂ σ₃ =>
    (∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
        wt v * deltaB3 v *
          ((band3CollinearPairs RB2 v
              (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
           ρ1 * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (f2 σ₂ * qSl k c₂))) +
    (∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
        deltaB3 w *
          (egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w -
           wt w * ρ1 * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * (f3 σ₃ * qSl k B₃.cell)))
  have hPtId : ∀ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      (1 / qDen (k + 1)) *
        ((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (1, d)),
            wt v * deltaB3 v *
              (band3CollinearPairs RB2 v
                (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (0, d))) : ℝ)) +
         (∑ w ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (0, d)),
            deltaB3 w * egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ (fun d => σ (1, d)) w)) -
       (ρ1 * (f2 (fun d => σ (0, d)) * δ3 (fun d => σ (1, d))) +
        ρ1 * (δ2 (fun d => σ (0, d)) * f3 (fun d => σ (1, d)))) =
      (1 / qDen (k + 1)) * canTerm (fun d => σ (0, d)) (fun d => σ (1, d)) +
      α2 * (ρ1 * (f2 (fun d => σ (0, d)) * δ3 (fun d => σ (1, d)))) +
      α3 * (ρ1 * (δ2 (fun d => σ (0, d)) * f3 (fun d => σ (1, d)))) := by
    intro σ
    set σ₂ : Band1StateSig R0 := fun d => σ (0, d)
    set σ₃ : Band1StateSig R0 := fun d => σ (1, d)
    rw [(sum_microSubCellPts_stateLabeledOpenSet hn hm st c₂ σ₂
        (fun w => deltaB3 w * egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w)).symm]
    have hC3 : (∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
          wt v * deltaB3 v * ((band3CollinearPairs RB2 v (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
            (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
            ρ1 * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (f2 σ₂ * qSl k c₂))) =
        (∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃, wt v * deltaB3 v *
          (band3CollinearPairs RB2 v (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
            (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)) -
        ρ1 * (f2 σ₂ * qSl k c₂) *
          (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃, wt v * deltaB3 v) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    have hC2 : (∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
          deltaB3 w * (egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w -
            wt w * ρ1 * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * (f3 σ₃ * qSl k B₃.cell))) =
        (∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
          deltaB3 w * egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w) -
        ρ1 * (f3 σ₃ * qSl k B₃.cell) *
          (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂, wt w * deltaB3 w) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => by ring
    dsimp only [canTerm, α2, α3, δ3, δ2, qDen]
    rw [hC3, hC2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
    set q2n := qSl (k + 1) c₂
    set q3n := qSl (k + 1) B₃.cell
    set q2k := qSl k c₂
    set q3k := qSl k B₃.cell
    set b2 := f2 σ₂
    set b3 := f3 σ₃
    set S3 := ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
      wt v * deltaB3 v * (band3CollinearPairs RB2 v (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
        (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)
    set S2 := ∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
      deltaB3 w * egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w
    set T3 := egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃, wt v * deltaB3 v
    set T2 := ∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂, wt w * deltaB3 w
    exact sd_deltaB3_pt_id_2 (hQSlPos (k + 1) c₂).ne' (hQSlPos (k + 1) B₃.cell).ne'
  have hCanSum : (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      |(1 / qDen (k + 1)) * canTerm (fun d => σ (0, d)) (fun d => σ (1, d))|) ≤
      3 * δ_Y * (card1D * ε_Y * (130 + ((D₀ : ℝ) ^ 2) + osc_W) + 2 * ρ_max * (osc_T3 + osc_W)) * egloSScale n m := by
    have hEq : (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
        |(1 / qDen (k + 1)) * canTerm (fun d => σ (0, d)) (fun d => σ (1, d))|) =
        (1 / qDen (k + 1)) * ∑ σ₂, ∑ σ₃, |canTerm σ₂ σ₃| := by
      rw [← Equiv.sum_comp (prod2SigEquiv R0), Finset.mul_sum]
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ₂ _ => Finset.sum_congr rfl fun σ₃ _ => ?_
      change |(1 / qDen (k + 1)) * canTerm σ₂ σ₃| = (1 / qDen (k + 1)) * |canTerm σ₂ σ₃|
      rw [abs_mul, abs_of_pos (one_div_pos.mpr (hQDenPos (k + 1)))]
    rw [hEq]
    have hD0Sq : (0 : ℝ) ≤ (D₀ : ℝ) ^ 2 := sq_nonneg _
    have hC0' : 0 ≤ δ_Y * (card1D * ε_Y * (130 + ((D₀ : ℝ) ^ 2) + osc_W) + 2 * ρ_max * (osc_T3 + osc_W)) * egloSScale n m :=
      mul_nonneg (mul_nonneg hδY0 (add_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hεY0) (by linarith only [hD0Sq, hOscW0]))
        (mul_nonneg (mul_nonneg zero_le_two hρMax0) (by linarith only [hOscT30, hOscW0]))))
        (egloSScale_pos (by omega : 2 ≤ n) m).le
    calc (1 / qDen (k + 1)) * ∑ σ₂, ∑ σ₃, |canTerm σ₂ σ₃|
        ≤ (1 / qDen (k + 1)) * (δ_Y * (card1D * ε_Y * (130 + ((D₀ : ℝ) ^ 2) + osc_W) + 2 * ρ_max * (osc_T3 + osc_W)) * egloSScale n m * qDen k) :=
          mul_le_mul_of_nonneg_left hDelCan_raw (one_div_nonneg.mpr (hQDenPos (k + 1)).le)
      _ = (qDen k / qDen (k + 1)) * (δ_Y * (card1D * ε_Y * (130 + ((D₀ : ℝ) ^ 2) + osc_W) + 2 * ρ_max * (osc_T3 + osc_W)) * egloSScale n m) := by ring
      _ ≤ 3 * (δ_Y * (card1D * ε_Y * (130 + ((D₀ : ℝ) ^ 2) + osc_W) + 2 * ρ_max * (osc_T3 + osc_W)) * egloSScale n m) :=
          mul_le_mul_of_nonneg_right hRat2Le hC0'
      _ = _ := by ring
  have h60 : 0 ≤ 6 * δ_Y * B0 := mul_nonneg (mul_nonneg (by norm_num) hδY0) hB0NN
  have hM2 : (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      |α2 * (ρ1 * (f2 (fun d => σ (0, d)) * δ3 (fun d => σ (1, d))))|) ≤
      12 * Δ_max * δ_Y * ρ_max * (B0 / (n : ℝ)) := by
    have hEq : (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
        |α2 * (ρ1 * (f2 (fun d => σ (0, d)) * δ3 (fun d => σ (1, d))))|) =
        |α2| * ρ1 * ((∑ σ₂, |f2 σ₂|) * (∑ σ₃, |δ3 σ₃|)) := by
      rw [← sd_sum_prod2_abs_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by rw [abs_mul, abs_mul, abs_of_nonneg hρ1NN]; ring
    rw [hEq]
    have hP : (∑ σ₂, |f2 σ₂|) * (∑ σ₃, |δ3 σ₃|) ≤ 1 * (6 * δ_Y * B0) :=
      mul_le_mul hS2 hD3B (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_one
    have hP0 : 0 ≤ (∑ σ₂, |f2 σ₂|) * (∑ σ₃, |δ3 σ₃|) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hA : |α2| * ρ1 ≤ (2 * Δ_max) * (ρ_max / (n : ℝ)) :=
      mul_le_mul hα2 hρ1Le hρ1NN (by linarith only [hΔ0])
    calc _ ≤ ((2 * Δ_max) * (ρ_max / (n : ℝ))) * (6 * δ_Y * B0) :=
          mul_le_mul hA (by linarith only [hP]) hP0 (mul_nonneg (by linarith only [hΔ0]) (div_nonneg hρMax0 hnPos.le))
      _ = 12 * Δ_max * δ_Y * ρ_max * (B0 / (n : ℝ)) := by ring
  have hM3 : (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      |α3 * (ρ1 * (δ2 (fun d => σ (0, d)) * f3 (fun d => σ (1, d))))|) ≤
      12 * Δ_max * δ_Y * ρ_max * (B0 / (n : ℝ)) := by
    have hEq : (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
        |α3 * (ρ1 * (δ2 (fun d => σ (0, d)) * f3 (fun d => σ (1, d))))|) =
        |α3| * ρ1 * ((∑ σ₂, |δ2 σ₂|) * (∑ σ₃, |f3 σ₃|)) := by
      rw [← sd_sum_prod2_abs_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by rw [abs_mul, abs_mul, abs_of_nonneg hρ1NN]; ring
    rw [hEq]
    have hP : (∑ σ₂, |δ2 σ₂|) * (∑ σ₃, |f3 σ₃|) ≤ (6 * δ_Y * B0) * 1 :=
      mul_le_mul hD2B hS3 (Finset.sum_nonneg fun _ _ => abs_nonneg _) h60
    have hP0 : 0 ≤ (∑ σ₂, |δ2 σ₂|) * (∑ σ₃, |f3 σ₃|) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hA : |α3| * ρ1 ≤ (2 * Δ_max) * (ρ_max / (n : ℝ)) :=
      mul_le_mul hα3 hρ1Le hρ1NN (by linarith only [hΔ0])
    calc _ ≤ ((2 * Δ_max) * (ρ_max / (n : ℝ))) * (6 * δ_Y * B0) :=
          mul_le_mul hA (by linarith only [hP]) hP0 (mul_nonneg (by linarith only [hΔ0]) (div_nonneg hρMax0 hnPos.le))
      _ = 12 * Δ_max * δ_Y * ρ_max * (B0 / (n : ℝ)) := by ring
  calc ∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, _
      ≤ (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, |(1 / qDen (k + 1)) * canTerm (fun d => σ (0, d)) (fun d => σ (1, d))|) +
        (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, |α2 * (ρ1 * (f2 (fun d => σ (0, d)) * δ3 (fun d => σ (1, d))))|) +
        (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, |α3 * (ρ1 * (δ2 (fun d => σ (0, d)) * f3 (fun d => σ (1, d))))|) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun σ _ => by
          rw [hPtId σ]
          exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
        have hS := add_le_add (add_le_add hCanSum hM2) hM3
        refine le_trans hS (le_of_eq ?_); ring

/-- **STANDALONE NORMALIZED 1-STEP DRIFT FOR `egloTSHat` (`χ ≠ 1`)**! -/
theorem egloTSHat_norm_step_drift_le
    {n N k R0 M_dir RB2 D₀ m : ℕ} (hn3 : 3 ≤ n) (hR0RB2 : R0 ≤ RB2) (hm : 0 < m) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hLiveAll : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      (v ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂ ∨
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
    {Q_min R1_max H_sl_max P_thin_max c_cap L Δ_max δ_Y W_cur ρ_max u_max : ℝ}
    (hQPos : 0 < Q_min) (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max)
    (hcPos : 0 < c_cap) (hLPos : 0 < L) (hΔ1 : 2 * Δ_max ≤ 1) (hδY0 : 0 ≤ δ_Y)
    (hWcur0 : 0 ≤ W_cur) (hρMax0 : 0 ≤ ρ_max) (huMax0 : 0 ≤ u_max)
    (hWhCur : |egloWhRhoHat (N := N) (sd_pos_of_ge3 hn3) R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
      (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm| ≤ W_cur)
    (hρLe : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k c₁ ≤ ρ_max)
    (hU1Le : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₁ ≤ u_max)
    (hQGe : ∀ c' ∈ (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      Q_min ≤ (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).cellPts c').card : ℝ))
    (hR1BlockLe : ∀ c ∈ ({c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c.band1Band d) ≤ R1_max)
    (hSlLe : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      let spec := concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st u + band3DelProb spec k st u ≤ H_sl_max ∧
      pThinOfState spec k st u ≤ P_thin_max)
    (hCapNext : ∀ c ∈ ({c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1CumLoadStep M_dir n (k + 1) d.1 (c.band1Band d) ≤ 2 - c_cap)
    (hRateLeL : ∀ c ∈ ({c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1TildeLambda M_dir (certStageOfStep n k) d.1 (c.band1Band d) ≤ L)
    (hΔLe : ∀ c ∈ ({c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (hDeltaB3 : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      (u ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂ ∨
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
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂) :
    let hn : 0 < n := sd_pos_of_ge3 hn3
    let wt : (Fin n × Fin n) → ℝ := egloCharWeight D₀ a isIm
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₂ * qSl t B₃.cell
    let rVec := prod2Rates M_dir n k c₂ B₃.cell
    let ρ1 : ℝ := unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)
    let u1 : ℝ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₁
    let Δwh : ℝ :=
      egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
        (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ a isIm -
      egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
        (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm
    let TSH : (t : Fin (N + 1)) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) →
        (Fin 2 × PaperBand1DirIdx R0 → Bool) → ℝ := fun t ω' σ =>
      egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 t (pathPrefix ω' t) c₁ c₂ B₃
        (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm
    let deltaB3 : (Fin n × Fin n) → ℝ := fun u =>
      band3DelProb spec k st u -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k u * (Real.log (n : ℝ) / (n : ℝ))
    let δ3 : Band1StateSig R0 → ℝ := fun τ =>
      (1 / qSl (k + 1) B₃.cell) * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
        ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) τ, wt v * deltaB3 v
    let δ2 : Band1StateSig R0 → ℝ := fun τ =>
      (1 / qSl (k + 1) c₂) * ∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) τ, wt w * deltaB3 w
    let createTSH : (Fin 2 × PaperBand1DirIdx R0 → Bool) → ℝ := fun σ =>
      let σ₂ : Band1StateSig R0 := fun d => σ (0, d)
      let σ₃ : Band1StateSig R0 := fun d => σ (1, d)
      Δwh * (band1SigProbStep M_dir n (k + 1) c₂ σ₂ * band1SigProbStep M_dir n (k + 1) B₃.cell σ₃) +
      (u1 / ((n : ℝ) ^ 2)) *
        (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
            (egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm / qSl k B₃.cell) *
            band1SigProbStep M_dir n k c₂ σ₂ +
          (∑ ij : Fin m × Fin m,
            egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm / qSl k c₂)) *
            band1SigProbStep M_dir n k B₃.cell σ₃)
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
    let E_u_hat : ℝ := (6 * card1D * e_single) * B0
    (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' => TSH ⟨k + 1, Nat.succ_lt_succ hk⟩ ω' σ - TSH ⟨k, Nat.lt_succ_of_lt hk⟩ ω' σ) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * TSH ⟨k, Nat.lt_succ_of_lt hk⟩ ω σ) -
       ((metzlerOp rVec (fun τ => TSH ⟨k, Nat.lt_succ_of_lt hk⟩ ω τ / qDen k) σ - TSH ⟨k, Nat.lt_succ_of_lt hk⟩ ω σ / qDen k) +
        createTSH σ -
        (ρ1 * (band1SigProbStep M_dir n k c₂ (fun d => σ (0, d)) * δ3 (fun d => σ (1, d))) +
         ρ1 * (δ2 (fun d => σ (0, d)) * band1SigProbStep M_dir n k B₃.cell (fun d => σ (1, d)))))|) ≤
      W_cur * (2 * (card1D * errE) + varB ^ 2) +
      2 * ((ρ_max / (n : ℝ)) * (E_u_hat + (card1D * errE) * (3 * B0) + varB * (E_u_hat + (6 * (D_card * R1_max) + 6 * δ_Y) * B0)) +
           (u_max / ((n : ℝ) ^ 2)) * (varB * (3 * B0) + (1 + varB) * (E_u_hat + (6 * (D_card * R1_max) + 6 * δ_Y) * B0))) := by
  intro hn wt spec μ ℱ st qSl qDen rVec ρ1 u1 Δwh TSH deltaB3 δ3 δ2 createTSH D_card card1D D1 pairCap1 e1 stepB errE varB e_single B0 E_u_hat
  have hwt : ∀ v, |wt v| ≤ 1 := egloCharWeight_abs_le_one D₀ a isIm
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hFib : μ.fiberProb ℱ k ω ≠ 0 := by
    have hLe : μ.prob ω ≤ μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      have hT : μ.prob ω = if ℱ.hist k ω = ℱ.hist k ω then μ.prob ω else 0 := by simp
      rw [hT]; exact Finset.single_le_sum (f := fun ω' => if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
    linarith only [hProb, hLe]
  have hQSlPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
  have hQDenPos : ∀ t, 0 < qDen t := fun t => mul_pos (hQSlPos t c₂) (hQSlPos t B₃.cell)
  have hB0NN : 0 ≤ B0 := mul_nonneg (by norm_num) (egloRScale_pos (le_trans (by decide : 2 ≤ 3) hn3) m).le
  have hBTripNN : 0 ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hΔc2 := hΔLe c₂ (by simp)
  have hΔc3 := hΔLe B₃.cell (by simp)
  have hΔSum1 :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) * Real.log (n : ℝ) +
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell) * Real.log (n : ℝ) ≤ 1 := by
    linarith only [hΔc2, hΔc3, hΔ1]
  have hRat2 := concreteQSlHatGen_prod2_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c₂ B₃.cell hΔSum1
  have hΔ0 : 0 ≤ Δ_max := by linarith only [hRat2.1, hΔc2, hΔc3]
  have hΔEach1 : Δ_max ≤ 1 := by linarith only [hΔ0, hΔ1]
  let ρ1Fn : ℕ → ℝ := fun t => unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) n t c₁ / (n : ℝ)
  have hρSub : ρ1Fn (k + 1) - ρ1Fn k = u1 / ((n : ℝ) ^ 2) := unifiedStepCellDensity_step_sub hn c₁
  have hU10 : 0 ≤ u1 := unifiedStageCellVelGen_nonneg _ _ _ _ _
  have hρCur0 : 0 ≤ ρ1Fn k := div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ n k c₁) hnPos.le
  have hρMono : ρ1Fn k ≤ ρ1Fn (k + 1) := by linarith only [hρSub, div_nonneg hU10 (sq_nonneg (n : ℝ))]
  have hρCurLe : ρ1Fn k ≤ ρ_max / (n : ℝ) := div_le_div_of_nonneg_right hρLe hnPos.le
  have hρDiffLe : ρ1Fn (k + 1) - ρ1Fn k ≤ u_max / ((n : ℝ) ^ 2) := by
    rw [hρSub]; exact div_le_div_of_nonneg_right hU1Le (sq_nonneg _)
  let f2 := fun t => band1SigProbStep M_dir n t c₂
  let f3 := fun t => band1SigProbStep M_dir n t B₃.cell
  let r2 := fun d : PaperBand1DirIdx R0 => band1BlockTargetRate M_dir n k d.1 (c₂.band1Band d)
  let r3 := fun d : PaperBand1DirIdx R0 => band1BlockTargetRate M_dir n k d.1 (B₃.cell.band1Band d)
  have hS2 : (∑ σ : Band1StateSig R0, |f2 k σ|) ≤ 1 := sum_abs_band1SigProbStep_le_one c₂
  have hS3 : (∑ σ : Band1StateSig R0, |f3 k σ|) ≤ 1 := sum_abs_band1SigProbStep_le_one B₃.cell
  have hV2 : (∑ σ : Band1StateSig R0, |f2 (k + 1) σ - f2 k σ|) ≤ varB :=
    sum_abs_band1SigProbStep_step_sub_le hn c₂ hcPos hLPos (hCapNext c₂ (by simp)) (hRateLeL c₂ (by simp)) (hR1BlockLe c₂ (by simp))
  have hV3 : (∑ σ : Band1StateSig R0, |f3 (k + 1) σ - f3 k σ|) ≤ varB :=
    sum_abs_band1SigProbStep_step_sub_le hn B₃.cell hcPos hLPos (hCapNext B₃.cell (by simp)) (hRateLeL B₃.cell (by simp)) (hR1BlockLe B₃.cell (by simp))
  have hE2 : (∑ σ : Band1StateSig R0, |f2 (k + 1) σ - metzlerOp r2 (f2 k) σ|) ≤ card1D * errE :=
    le_trans (Finset.sum_le_sum fun σ _ => band1SigProbStep_euler_err hn c₂ σ hcPos hLPos (hCapNext c₂ (by simp)) (hRateLeL c₂ (by simp)))
      (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  have hE3 : (∑ σ : Band1StateSig R0, |f3 (k + 1) σ - metzlerOp r3 (f3 k) σ|) ≤ card1D * errE :=
    le_trans (Finset.sum_le_sum fun σ _ => band1SigProbStep_euler_err hn B₃.cell σ hcPos hLPos (hCapNext B₃.cell (by simp)) (hRateLeL B₃.cell (by simp)))
      (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  have hErrE0 : 0 ≤ errE := by
    have he10 : 0 ≤ e1 := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hcPos.le
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) he10) (sq_nonneg _)
  have hVarB0 : 0 ≤ varB :=
    add_nonneg (mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) hR1NN)) (mul_nonneg (Nat.cast_nonneg _) hErrE0)
  have hESingle0 : 0 ≤ e_single := by
    have hP1 : 0 ≤ pairCap1 := add_nonneg (div_nonneg zero_le_two hQPos.le) (mul_nonneg (by norm_num) (sq_nonneg _))
    have hLip : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
    have hLog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h1 : 0 ≤ H_sl_max * P_thin_max := mul_nonneg hHslNN hPthinNN
    have h2 : 0 ≤ 2 * ((D1 : ℝ) ^ 3) * pairCap1 := mul_nonneg (mul_nonneg zero_le_two (pow_nonneg (Nat.cast_nonneg _) 3)) hP1
    have h3 : 0 ≤ (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) :=
      mul_nonneg (div_nonneg hLip zero_le_two) (div_nonneg hLog (sq_nonneg _))
    have h4 : 0 ≤ Δ_max ^ 2 := sq_nonneg _
    have h5 : 0 ≤ 2 * Δ_max * (D_card * R1_max) := mul_nonneg (mul_nonneg zero_le_two hΔ0) (mul_nonneg (Nat.cast_nonneg _) hR1NN)
    dsimp only [e_single]; linarith only [h1, h2, h3, h4, h5]
  have h6C0 : 0 ≤ 6 * card1D * e_single := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hESingle0
  have hEu0 : 0 ≤ E_u_hat := mul_nonneg h6C0 hB0NN
  have hRate0 : 0 ≤ 6 * (D_card * R1_max) + 6 * δ_Y :=
    add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hR1NN)) (mul_nonneg (by norm_num) hδY0)
  have hRateB0 : 0 ≤ (6 * (D_card * R1_max) + 6 * δ_Y) * B0 := mul_nonneg hRate0 hB0NN
  have hT3NN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    unfold egloT3; dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg hBTripNN (Nat.cast_nonneg _)
  have hW3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ B0 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]
    rw [egloT3_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃]; exact hBTripLe
  have hW2 : (∑ ij : Fin m × Fin m, |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ B0 := by
    calc _ ≤ ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) :=
          Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_right
            (abs_egloT2Hat_le_egloT2 hn hm a isIm c₁ _ B₃) (Nat.cast_nonneg _)
      _ = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := sum_egloT2_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
      _ ≤ B0 := hBTripLe
  have hO3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ 2 * B0 * qSl k B₃.cell := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]
    calc _ ≤ 128 * egloRScale n m * qSl k B₃.cell := hOpenWt3
      _ = 2 * B0 * qSl k B₃.cell := by dsimp only [B0]; ring
  have hO2 : (∑ ij : Fin m × Fin m, |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ 2 * B0 * qSl k c₂ := by
    calc _ ≤ ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) :=
          Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_right
            (abs_egloT2Hat_le_egloT2 hn hm a isIm c₁ _ B₃) (Nat.cast_nonneg _)
      _ ≤ 128 * egloRScale n m * qSl k c₂ := hOpenWt2
      _ = 2 * B0 * qSl k c₂ := by dsimp only [B0]; ring
  have hU3 := weightedSum_egloWeightedDelta_norm_oneStep_drift hn3 hR0RB2 hk hC0 huMax heta1
    wt hwt false B₃.cell
    (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) (fun _ => microSubCellPts hn R0 M_dir hm B₃)
    (fun _ => microSubCellPts_subset_cell hn R0 M_dir hm B₃) ω hProb hNotAb hNonempty
    (fun v hv => hLiveAll v (Finset.mem_inter.mp hv).1 (Or.inr (Finset.mem_inter.mp hv).2))
    hSlackAll (W_cap := B0) hQPos hR1NN hHslNN hPthinNN hcPos hLPos hΔEach1 hδY0 hQGe (hR1BlockLe B₃.cell (by simp))
    (fun v hv => hSlLe v (Finset.mem_inter.mp hv).1) (hCapNext B₃.cell (by simp)) (hRateLeL B₃.cell (by simp))
    hΔc3 hW3 hO3
    (fun v hv => hDeltaB3 v (Finset.mem_inter.mp hv).1 (Or.inr (Finset.mem_inter.mp hv).2))
  have hU2 := weightedSum_egloWeightedDelta_norm_oneStep_drift hn3 hR0RB2 hk hC0 huMax heta1
    wt hwt false c₂
    (fun ij : Fin m × Fin m => egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩)
    (fun ij => microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) ω hProb hNotAb hNonempty
    (fun v hv => hLiveAll v (Finset.mem_inter.mp hv).1 (Or.inl (Finset.mem_inter.mp hv).2))
    hSlackAll (W_cap := B0) hQPos hR1NN hHslNN hPthinNN hcPos hLPos hΔEach1 hδY0 hQGe (hR1BlockLe c₂ (by simp))
    (fun v hv => hSlLe v (Finset.mem_inter.mp hv).1) (hCapNext c₂ (by simp)) (hRateLeL c₂ (by simp))
    hΔc2 hW2 hO2
    (fun v hv => hDeltaB3 v (Finset.mem_inter.mp hv).1 (Or.inl (Finset.mem_inter.mp hv).2))
  dsimp only at hU3 hU2
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, add_zero] at hU3 hU2
  let wh_cur : ℝ := egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
    (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm
  let wh_next : ℝ := egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
    (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ a isIm
  let F : ℕ → (Fin 2 × PaperBand1DirIdx R0 → Bool) → ℝ := fun t σ =>
    f2 t (fun d => σ (0, d)) * f3 t (fun d => σ (1, d))
  have hP0_base := band1SigProbStep_prod2_sub_metzler hn c₂ B₃.cell hcPos hLPos hR1NN hCapNext hRateLeL hR1BlockLe
  dsimp only at hP0_base
  have hP0 : (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      |(wh_next * F (k + 1) σ - wh_cur * F k σ) -
       ((metzlerOp rVec (fun τ => wh_cur * F k τ) σ - wh_cur * F k σ) + Δwh * F (k + 1) σ)|) ≤
      W_cur * (2 * (card1D * errE) + varB ^ 2) := by
    have hEq : (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
        |(wh_next * F (k + 1) σ - wh_cur * F k σ) -
         ((metzlerOp rVec (fun τ => wh_cur * F k τ) σ - wh_cur * F k σ) + Δwh * F (k + 1) σ)|) =
        |wh_cur| * ∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
          |(F (k + 1) σ - F k σ) - (metzlerOp rVec (F k) σ - F k σ)| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
      rw [metzlerOp_sub_id_const_mul]
      have hId : (wh_next * F (k + 1) σ - wh_cur * F k σ) -
          (wh_cur * (metzlerOp rVec (F k) σ - F k σ) + Δwh * F (k + 1) σ) =
          wh_cur * ((F (k + 1) σ - F k σ) - (metzlerOp rVec (F k) σ - F k σ)) := by
        dsimp only [Δwh, wh_next, wh_cur]; ring
      rw [hId, abs_mul]
    rw [hEq]
    exact mul_le_mul hWhCur hP0_base (Finset.sum_nonneg fun _ _ => abs_nonneg _) hWcur0
  let U3 : ℕ → FullProcessState n (PaperBand1LineIdx n R0) → Band1StateSig R0 → ℝ := fun t s τ =>
    ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
      (weightedStateOpenCount wt s (microSubCellPts hn R0 M_dir hm B₃) τ / qSl t B₃.cell)
  let U2 : ℕ → FullProcessState n (PaperBand1LineIdx n R0) → Band1StateSig R0 → ℝ := fun t s τ =>
    ∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      (weightedStateOpenCount wt s (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) τ / qSl t c₂)
  have hP3_raw := condExp_prod2_fluct_sub_metzler μ ℱ k ω hFib r2 r3 (f2 k) (f2 (k + 1))
    hS2 hV2 hE2 (ρ1Fn k) (ρ1Fn (k + 1)) hρCur0 hρMono
    (fun ω' τ => U3 k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) τ)
    (fun ω' τ => U3 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) τ)
    (fun τ ω' hH => by have hK : ω' ⟨k, Nat.lt_succ_of_le hk.le⟩ = st := congrFun hH ⟨k, by omega⟩; rw [hK])
    δ3 hU3.1 hU3.2.1 hU3.2.2
  have hP2_raw := condExp_prod2_fluct_fst_sub_metzler μ ℱ k ω hFib r2 r3 (f3 k) (f3 (k + 1))
    hS3 hV3 hE3 (ρ1Fn k) (ρ1Fn (k + 1)) hρCur0 hρMono
    (fun ω' τ => U2 k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩) τ)
    (fun ω' τ => U2 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) τ)
    (fun τ ω' hH => by have hK : ω' ⟨k, Nat.lt_succ_of_le hk.le⟩ = st := congrFun hH ⟨k, by omega⟩; rw [hK])
    δ2 hU2.1 hU2.2.1 hU2.2.2
  have hTerm1NN : 0 ≤ E_u_hat + (card1D * errE) * (3 * B0) + varB * (E_u_hat + (6 * (D_card * R1_max) + 6 * δ_Y) * B0) :=
    add_nonneg (add_nonneg hEu0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hErrE0) (mul_nonneg (by norm_num) hB0NN)))
      (mul_nonneg hVarB0 (add_nonneg hEu0 hRateB0))
  have hTerm2NN : 0 ≤ varB * (3 * B0) + (1 + varB) * (E_u_hat + (6 * (D_card * R1_max) + 6 * δ_Y) * B0) :=
    add_nonneg (mul_nonneg hVarB0 (mul_nonneg (by norm_num) hB0NN))
      (mul_nonneg (by linarith only [hVarB0]) (add_nonneg hEu0 hRateB0))
  have hRhsLe :
      ρ1Fn k * (E_u_hat + (card1D * errE) * (3 * B0) + varB * (E_u_hat + (6 * (D_card * R1_max) + 6 * δ_Y) * B0)) +
      (ρ1Fn (k + 1) - ρ1Fn k) * (varB * (3 * B0) + (1 + varB) * (E_u_hat + (6 * (D_card * R1_max) + 6 * δ_Y) * B0)) ≤
      (ρ_max / (n : ℝ)) * (E_u_hat + (card1D * errE) * (3 * B0) + varB * (E_u_hat + (6 * (D_card * R1_max) + 6 * δ_Y) * B0)) +
      (u_max / ((n : ℝ) ^ 2)) * (varB * (3 * B0) + (1 + varB) * (E_u_hat + (6 * (D_card * R1_max) + 6 * δ_Y) * B0)) :=
    add_le_add (mul_le_mul_of_nonneg_right hρCurLe hTerm1NN) (mul_le_mul_of_nonneg_right hρDiffLe hTerm2NN)
  have hP3 : (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      |μ.condExp ℱ k (fun ω' => ρ1Fn (k + 1) * (f2 (k + 1) (fun d => σ (0, d)) * U3 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (1, d))) -
          ρ1Fn k * (f2 k (fun d => σ (0, d)) * U3 k st (fun d => σ (1, d)))) ω -
       ((metzlerOp rVec (fun τ => ρ1Fn k * (f2 k (fun d => τ (0, d)) * U3 k st (fun d => τ (1, d)))) σ -
         ρ1Fn k * (f2 k (fun d => σ (0, d)) * U3 k st (fun d => σ (1, d)))) +
        (ρ1Fn (k + 1) - ρ1Fn k) * (f2 k (fun d => σ (0, d)) * U3 k st (fun d => σ (1, d))) -
        ρ1Fn k * (f2 k (fun d => σ (0, d)) * δ3 (fun d => σ (1, d))))|) ≤
      (ρ_max / (n : ℝ)) * (E_u_hat + (card1D * errE) * (3 * B0) + varB * (E_u_hat + (6 * (D_card * R1_max) + 6 * δ_Y) * B0)) +
      (u_max / ((n : ℝ) ^ 2)) * (varB * (3 * B0) + (1 + varB) * (E_u_hat + (6 * (D_card * R1_max) + 6 * δ_Y) * B0)) :=
    le_trans hP3_raw hRhsLe
  have hP2 : (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      |μ.condExp ℱ k (fun ω' => ρ1Fn (k + 1) * (U2 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (0, d)) * f3 (k + 1) (fun d => σ (1, d))) -
          ρ1Fn k * (U2 k st (fun d => σ (0, d)) * f3 k (fun d => σ (1, d)))) ω -
       ((metzlerOp rVec (fun τ => ρ1Fn k * (U2 k st (fun d => τ (0, d)) * f3 k (fun d => τ (1, d)))) σ -
         ρ1Fn k * (U2 k st (fun d => σ (0, d)) * f3 k (fun d => σ (1, d)))) +
        (ρ1Fn (k + 1) - ρ1Fn k) * (U2 k st (fun d => σ (0, d)) * f3 k (fun d => σ (1, d))) -
        ρ1Fn k * (δ2 (fun d => σ (0, d)) * f3 k (fun d => σ (1, d))))|) ≤
      (ρ_max / (n : ℝ)) * (E_u_hat + (card1D * errE) * (3 * B0) + varB * (E_u_hat + (6 * (D_card * R1_max) + 6 * δ_Y) * B0)) +
      (u_max / ((n : ℝ) ^ 2)) * (varB * (3 * B0) + (1 + varB) * (E_u_hat + (6 * (D_card * R1_max) + 6 * δ_Y) * B0)) :=
    le_trans hP2_raw hRhsLe
  have hU3Eq : ∀ t s σ₃, U3 t s σ₃ = egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
      (egloQHat hn R0 M_dir hm D₀ s B₃ σ₃ a isIm / qSl t B₃.cell) := fun t s σ₃ => by
    dsimp only [U3]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]; rfl
  have hU2Eq : ∀ t s σ₂, U2 t s σ₂ = ∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      (egloQHat hn R0 M_dir hm D₀ s ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm / qSl t c₂) := fun t s σ₂ => by
    dsimp only [U2]; rfl
  have hTSHNormEq : ∀ (t : Fin (N + 1)) (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
      (σ : Fin 2 × PaperBand1DirIdx R0 → Bool),
      TSH t ω' σ / qDen t.1 =
      egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 t (pathPrefix ω' t) c₁ c₂ B₃ a isIm * F t.1 σ +
      ρ1Fn t.1 * (f2 t.1 (fun d => σ (0, d)) * U3 t.1 (ω' t) (fun d => σ (1, d))) +
      ρ1Fn t.1 * (U2 t.1 (ω' t) (fun d => σ (0, d)) * f3 t.1 (fun d => σ (1, d))) := by
    intro t ω' σ
    set σ₂ : Band1StateSig R0 := fun d => σ (0, d)
    set σ₃ : Band1StateSig R0 := fun d => σ (1, d)
    have hU3' : U3 t.1 (ω' t) σ₃ = (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
        egloQHat hn R0 M_dir hm D₀ (ω' t) B₃ σ₃ a isIm) / qSl t.1 B₃.cell := by
      rw [hU3Eq, mul_div_assoc]
    have hU2' : U2 t.1 (ω' t) σ₂ = (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        egloQHat hn R0 M_dir hm D₀ (ω' t) ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm) / qSl t.1 c₂ := by
      rw [hU2Eq, Finset.sum_div]; refine Finset.sum_congr rfl fun ij _ => (mul_div_assoc _ _ _).symm
    rw [hU3', hU2']
    have hLast : pathPrefix ω' t (Fin.last t.1) = ω' t := rfl
    dsimp only [TSH]; unfold egloTSHat; rw [hLast]
    dsimp only [qDen, qSl, F, f2, f3, ρ1Fn]
    set q2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t.1 c₂
    set q3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t.1 B₃.cell
    have hq2 : q2 ≠ 0 := (Real.exp_pos _).ne'
    have hq3 : q3 ≠ 0 := (Real.exp_pos _).ne'
    exact sd_ts_norm_eq_2 hq2 hq3
  have hCreateEq : ∀ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      createTSH σ =
      Δwh * F (k + 1) σ +
      ((ρ1Fn (k + 1) - ρ1Fn k) * (f2 k (fun d => σ (0, d)) * U3 k st (fun d => σ (1, d))) +
       (ρ1Fn (k + 1) - ρ1Fn k) * (U2 k st (fun d => σ (0, d)) * f3 k (fun d => σ (1, d)))) := fun σ => by
    rw [hρSub, hU3Eq, hU2Eq]; dsimp only [createTSH, F, f2, f3]; ring
  have hPt : ∀ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' => TSH ⟨k + 1, Nat.succ_lt_succ hk⟩ ω' σ - TSH ⟨k, Nat.lt_succ_of_lt hk⟩ ω' σ) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * TSH ⟨k, Nat.lt_succ_of_lt hk⟩ ω σ) -
       ((metzlerOp rVec (fun τ => TSH ⟨k, Nat.lt_succ_of_lt hk⟩ ω τ / qDen k) σ - TSH ⟨k, Nat.lt_succ_of_lt hk⟩ ω σ / qDen k) +
        createTSH σ -
        (ρ1 * (f2 k (fun d => σ (0, d)) * δ3 (fun d => σ (1, d))) +
         ρ1 * (δ2 (fun d => σ (0, d)) * f3 k (fun d => σ (1, d)))))| ≤
      |(wh_next * F (k + 1) σ - wh_cur * F k σ) -
       ((metzlerOp rVec (fun τ => wh_cur * F k τ) σ - wh_cur * F k σ) + Δwh * F (k + 1) σ)| +
      |μ.condExp ℱ k (fun ω' => ρ1Fn (k + 1) * (f2 (k + 1) (fun d => σ (0, d)) * U3 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (1, d))) -
          ρ1Fn k * (f2 k (fun d => σ (0, d)) * U3 k st (fun d => σ (1, d)))) ω -
       ((metzlerOp rVec (fun τ => ρ1Fn k * (f2 k (fun d => τ (0, d)) * U3 k st (fun d => τ (1, d)))) σ -
         ρ1Fn k * (f2 k (fun d => σ (0, d)) * U3 k st (fun d => σ (1, d)))) +
        (ρ1Fn (k + 1) - ρ1Fn k) * (f2 k (fun d => σ (0, d)) * U3 k st (fun d => σ (1, d))) -
        ρ1Fn k * (f2 k (fun d => σ (0, d)) * δ3 (fun d => σ (1, d))))| +
      |μ.condExp ℱ k (fun ω' => ρ1Fn (k + 1) * (U2 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (0, d)) * f3 (k + 1) (fun d => σ (1, d))) -
          ρ1Fn k * (U2 k st (fun d => σ (0, d)) * f3 k (fun d => σ (1, d)))) ω -
       ((metzlerOp rVec (fun τ => ρ1Fn k * (U2 k st (fun d => τ (0, d)) * f3 k (fun d => τ (1, d)))) σ -
         ρ1Fn k * (U2 k st (fun d => σ (0, d)) * f3 k (fun d => σ (1, d)))) +
        (ρ1Fn (k + 1) - ρ1Fn k) * (U2 k st (fun d => σ (0, d)) * f3 k (fun d => σ (1, d))) -
        ρ1Fn k * (δ2 (fun d => σ (0, d)) * f3 k (fun d => σ (1, d))))| := by
    intro σ
    have hTSHMeas : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → TSH ⟨k, Nat.lt_succ_of_lt hk⟩ ω' σ = TSH ⟨k, Nat.lt_succ_of_lt hk⟩ ω σ := by
      intro ω' hH
      have hW := egloWhRhoHat_cur_eq_of_hist hn R0 M_dir RB2 D₀ hm C0 uMax eta1 hk c₁ c₂ B₃ a isIm hH
      have hK : ω' ⟨k, Nat.lt_succ_of_lt hk⟩ = ω ⟨k, Nat.lt_succ_of_lt hk⟩ := congrFun hH ⟨k, by omega⟩
      dsimp only [TSH]; unfold egloTSHat
      have hL1 : pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩ (Fin.last k) = ω' ⟨k, Nat.lt_succ_of_lt hk⟩ := rfl
      have hL2 : pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩ (Fin.last k) = ω ⟨k, Nat.lt_succ_of_lt hk⟩ := rfl
      simp only [hL1, hL2, hK, hW]
    have hStep := condExp_norm_step_eq μ ℱ k ω hFib
      (fun ω' => TSH ⟨k, Nat.lt_succ_of_lt hk⟩ ω' σ) (fun ω' => TSH ⟨k + 1, Nat.succ_lt_succ hk⟩ ω' σ)
      hTSHMeas (hQDenPos k).ne' (hQDenPos (k + 1)).ne'
    have hSplitCond : μ.condExp ℱ k (fun ω' => TSH ⟨k + 1, Nat.succ_lt_succ hk⟩ ω' σ / qDen (k + 1) -
          TSH ⟨k, Nat.lt_succ_of_lt hk⟩ ω' σ / qDen k) ω =
        (wh_next * F (k + 1) σ - wh_cur * F k σ) +
        μ.condExp ℱ k (fun ω' => ρ1Fn (k + 1) * (f2 (k + 1) (fun d => σ (0, d)) * U3 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (1, d))) -
          ρ1Fn k * (f2 k (fun d => σ (0, d)) * U3 k st (fun d => σ (1, d)))) ω +
        μ.condExp ℱ k (fun ω' => ρ1Fn (k + 1) * (U2 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (0, d)) * f3 (k + 1) (fun d => σ (1, d))) -
          ρ1Fn k * (U2 k st (fun d => σ (0, d)) * f3 k (fun d => σ (1, d)))) ω := by
      have hCong := sd_condExp_congr_fiber μ ℱ k ω
        (fun ω' => TSH ⟨k + 1, Nat.succ_lt_succ hk⟩ ω' σ / qDen (k + 1) - TSH ⟨k, Nat.lt_succ_of_lt hk⟩ ω' σ / qDen k)
        (fun ω' => (wh_next * F (k + 1) σ - wh_cur * F k σ) +
          (ρ1Fn (k + 1) * (f2 (k + 1) (fun d => σ (0, d)) * U3 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (1, d))) -
            ρ1Fn k * (f2 k (fun d => σ (0, d)) * U3 k st (fun d => σ (1, d)))) +
          (ρ1Fn (k + 1) * (U2 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (0, d)) * f3 (k + 1) (fun d => σ (1, d))) -
            ρ1Fn k * (U2 k st (fun d => σ (0, d)) * f3 k (fun d => σ (1, d)))))
        (fun ω' hH => by
          have hK : ω' ⟨k, Nat.lt_succ_of_lt hk⟩ = st := congrFun hH ⟨k, by omega⟩
          have hW0 := egloWhRhoHat_cur_eq_of_hist hn R0 M_dir RB2 D₀ hm C0 uMax eta1 hk c₁ c₂ B₃ a isIm hH
          have hW1 := egloWhRhoHat_succ_eq_of_hist hn R0 M_dir RB2 D₀ hm C0 uMax eta1 hk c₁ c₂ B₃ a isIm hH
          rw [hTSHNormEq ⟨k + 1, Nat.succ_lt_succ hk⟩ ω' σ, hTSHNormEq ⟨k, Nat.lt_succ_of_lt hk⟩ ω' σ, hK, hW0, hW1]
          dsimp only [wh_cur, wh_next]; ring)
      rw [hCong, μ.condExp_add ℱ k, μ.condExp_add ℱ k, μ.condExp_const ℱ k _ ω hFib]
    have hMet : metzlerOp rVec (fun τ => TSH ⟨k, Nat.lt_succ_of_lt hk⟩ ω τ / qDen k) σ - TSH ⟨k, Nat.lt_succ_of_lt hk⟩ ω σ / qDen k =
        (metzlerOp rVec (fun τ => wh_cur * F k τ) σ - wh_cur * F k σ) +
        (metzlerOp rVec (fun τ => ρ1Fn k * (f2 k (fun d => τ (0, d)) * U3 k st (fun d => τ (1, d)))) σ -
         ρ1Fn k * (f2 k (fun d => σ (0, d)) * U3 k st (fun d => σ (1, d)))) +
        (metzlerOp rVec (fun τ => ρ1Fn k * (U2 k st (fun d => τ (0, d)) * f3 k (fun d => τ (1, d)))) σ -
         ρ1Fn k * (U2 k st (fun d => σ (0, d)) * f3 k (fun d => σ (1, d)))) := by
      have hFun : (fun τ => TSH ⟨k, Nat.lt_succ_of_lt hk⟩ ω τ / qDen k) = fun τ =>
          wh_cur * F k τ +
          ρ1Fn k * (f2 k (fun d => τ (0, d)) * U3 k st (fun d => τ (1, d))) +
          ρ1Fn k * (U2 k st (fun d => τ (0, d)) * f3 k (fun d => τ (1, d))) :=
        funext fun τ => hTSHNormEq ⟨k, Nat.lt_succ_of_lt hk⟩ ω τ
      rw [hFun, hTSHNormEq ⟨k, Nat.lt_succ_of_lt hk⟩ ω σ, metzlerOp_sub_id_add, metzlerOp_sub_id_add]
    rw [hStep, hSplitCond, hMet, hCreateEq σ]; exact sd_tri3_s_split
  calc ∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, _
      ≤ (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, |(wh_next * F (k + 1) σ - wh_cur * F k σ) -
          ((metzlerOp rVec (fun τ => wh_cur * F k τ) σ - wh_cur * F k σ) + Δwh * F (k + 1) σ)|) +
        (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, |μ.condExp ℱ k (fun ω' => ρ1Fn (k + 1) * (f2 (k + 1) (fun d => σ (0, d)) * U3 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (1, d))) -
            ρ1Fn k * (f2 k (fun d => σ (0, d)) * U3 k st (fun d => σ (1, d)))) ω -
         ((metzlerOp rVec (fun τ => ρ1Fn k * (f2 k (fun d => τ (0, d)) * U3 k st (fun d => τ (1, d)))) σ -
           ρ1Fn k * (f2 k (fun d => σ (0, d)) * U3 k st (fun d => σ (1, d)))) +
          (ρ1Fn (k + 1) - ρ1Fn k) * (f2 k (fun d => σ (0, d)) * U3 k st (fun d => σ (1, d))) -
          ρ1Fn k * (f2 k (fun d => σ (0, d)) * δ3 (fun d => σ (1, d))))|) +
        (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, |μ.condExp ℱ k (fun ω' => ρ1Fn (k + 1) * (U2 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) (fun d => σ (0, d)) * f3 (k + 1) (fun d => σ (1, d))) -
            ρ1Fn k * (U2 k st (fun d => σ (0, d)) * f3 k (fun d => σ (1, d)))) ω -
         ((metzlerOp rVec (fun τ => ρ1Fn k * (U2 k st (fun d => τ (0, d)) * f3 k (fun d => τ (1, d)))) σ -
           ρ1Fn k * (U2 k st (fun d => σ (0, d)) * f3 k (fun d => σ (1, d)))) +
          (ρ1Fn (k + 1) - ρ1Fn k) * (U2 k st (fun d => σ (0, d)) * f3 k (fun d => σ (1, d))) -
          ρ1Fn k * (δ2 (fun d => σ (0, d)) * f3 k (fun d => σ (1, d))))|) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun σ _ => hPt σ
    _ ≤ _ := by
        have hS := add_le_add (add_le_add hP0 hP3) hP2
        refine le_trans hS (le_of_eq ?_); ring

/-- **ASSEMBLED 1-STEP NORMALIZED DRIFT BOUND FOR `Ŝ_k = egloSOpenWt (egloCharWeight D₀ a isIm) - egloTSHat`**!
    Directly matches `hStepDrift` in `concretePaperSpecFull_prodMetzler_truncated_firstFailure_tail_var`. -/
theorem egloSHat_stepDrift_le
    {n N k R0 M_dir RB2 D₀ m : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2) (hR0RB2 : R0 ≤ RB2)
    (hm : 0 < m) (hD₀ : 0 < D₀) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hLiveAll : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      (v ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂ ∨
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
    {Q_min p_col_max M_4cyc M_cone R1_max H_sl_max P_thin_max c_cap L Δ_max δ_Y ε_Y ρ_max u_max osc_T3 osc_W : ℝ}
    {W_cur M_wh M_F M_T2 Δ_pick ε_ratio createR_err : ℝ}
    (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max) (hM4NN : 0 ≤ M_4cyc) (hMconeNN : 0 ≤ M_cone)
    (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max)
    (hcPos : 0 < c_cap) (hLPos : 0 < L) (hΔ1 : 2 * Δ_max ≤ 1)
    (hδY0 : 0 ≤ δ_Y) (hεY0 : 0 ≤ ε_Y) (hρMax0 : 0 ≤ ρ_max) (huMax0 : 0 ≤ u_max)
    (hOscT30 : 0 ≤ osc_T3) (hOscW0 : 0 ≤ osc_W)
    (hWcur0 : 0 ≤ W_cur) (hMwh0 : 0 ≤ M_wh) (hMF0 : 0 ≤ M_F) (hMT20 : 0 ≤ M_T2)
    (hΔp0 : 0 ≤ Δ_pick) (hεR0 : 0 ≤ ε_ratio)
    (hWhCur : |egloWhRhoHat (N := N) (sd_pos_of_ge3 hn3) R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
      (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm| ≤ W_cur)
    (hWhStepLe :
      |egloWhRhoHat (N := N) (sd_pos_of_ge3 hn3) R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
          (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ a isIm -
       egloWhRhoHat (N := N) (sd_pos_of_ge3 hn3) R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
          (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm| ≤ M_wh)
    (hρLe : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k c₁ ≤ ρ_max)
    (hU1Le : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₁ ≤ u_max)
    (hRatioDiff :
      let hn : 0 < n := sd_pos_of_ge3 hn3
      let qSl := fun t c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
      let qDen := fun t => qSl t c₂ * qSl t B₃.cell
      (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
        |(qDen k / qDen (k + 1)) * (band1SigProbStep M_dir n k c₂ σ₂ * band1SigProbStep M_dir n k B₃.cell σ₃) -
         band1SigProbStep M_dir n (k + 1) c₂ σ₂ * band1SigProbStep M_dir n (k + 1) B₃.cell σ₃|) ≤ ε_ratio)
    (hPickMatch :
      let hn : 0 < n := sd_pos_of_ge3 hn3
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let qSl := fun t c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
      let qDen := fun t => qSl t c₂ * qSl t B₃.cell
      let pickC1 : ℝ := if c₁ ∈ spec.A_cur k then spec.pCell k c₁ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) else 0
      let qHat1 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁
      let u1 := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n k) c₁
      (paperRefinedCellPts hn R0 M_dir c₁).card ≠ 0 →
      |(qDen k / qDen (k + 1)) * (pickC1 * qHat1) - u1 / ((n : ℝ) ^ 2)| ≤ Δ_pick)
    (hQHat3Le :
      let hn : 0 < n := sd_pos_of_ge3 hn3
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let qSl3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell
      (∑ σ₃ : Band1StateSig R0, |egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm| / qSl3) ≤ M_F)
    (hQHat2Le :
      let hn : 0 < n := sd_pos_of_ge3 hn3
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂
      ∀ ij : Fin m × Fin m,
        (∑ σ₂ : Band1StateSig R0, |egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm| / qSl2) ≤ M_F)
    (hT2SumLe : (∑ ij : Fin m × Fin m, egloT2 (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ≤ M_T2)
    (hCreateRHat :
      let hn : 0 < n := sd_pos_of_ge3 hn3
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let qSl := fun t c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
      let qDen := fun t => qSl t c₂ * qSl t B₃.cell
      let pickC1 : ℝ := if c₁ ∈ spec.A_cur k then spec.pCell k c₁ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) else 0
      (pickC1 / qDen (k + 1)) * (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
        |egloROpenWt hn R0 M_dir RB2 hm (egloCharWeight D₀ a isIm) st c₁ c₂ B₃ σ -
         egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) a isIm|) ≤
        createR_err)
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
    (hR1BlockLe : ∀ c ∈ ({c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c.band1Band d) ≤ R1_max)
    (hSlLe : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      let spec := concretePaperSpecFull (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st u + band3DelProb spec k st u ≤ H_sl_max ∧
      pThinOfState spec k st u ≤ P_thin_max)
    (hCapNext : ∀ c ∈ ({c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1CumLoadStep M_dir n (k + 1) d.1 (c.band1Band d) ≤ 2 - c_cap)
    (hRateLeL : ∀ c ∈ ({c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1TildeLambda M_dir (certStageOfStep n k) d.1 (c.band1Band d) ≤ L)
    (hΔLe : ∀ c ∈ ({c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (hDeltaB3 : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      (u ∈ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂ ∨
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
    (hOpenWt2 : (∑ ij : Fin m × Fin m,
      egloT2 (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hBTripLe : egloBTrip (sd_pos_of_ge3 hn3) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ 64 * egloRScale n m)
    (hStkS3 : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃,
      ∀ σ₂ : Band1StateSig R0,
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      |(band3CollinearPairs RB2 v
          (st.placed ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (stateLabeledOpenSet st (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂) σ₂) : ℝ) -
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 v
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂) : ℝ) *
          (band1SigProbStep M_dir n k c₂ σ₂ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)| ≤
      ε_Y * ((n : ℝ) * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hStkS2Res : ∀ w ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂,
      ∀ σ₃ : Band1StateSig R0, ∀ r : Fin D₀ × Fin D₀,
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      |(band3CollinearPairs RB2 w
          (st.placed ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (residueSubFinset D₀ (stateLabeledOpenSet st (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃) σ₃) r) : ℝ) -
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 w
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (residueSubFinset D₀ (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃) r) : ℝ) *
          (band1SigProbStep M_dir n k B₃.cell σ₃ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)| ≤
      ε_Y * (((band3CollinearPairs RB2 w
          (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁)
          (residueSubFinset D₀ (microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃) r) : ℝ) +
          egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ)) *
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
    (hOsc2Hat : (∑ ij : Fin m × Fin m, ∑ w ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
      |(∑ v ∈ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃,
          band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁) {w} false) -
        egloT2Hat (sd_pos_of_ge3 hn3) R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOscSin2 : (∑ w ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₂,
      |∑ v ∈ microSubCellPts (sd_pos_of_ge3 hn3) R0 M_dir hm B₃,
        band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts (sd_pos_of_ge3 hn3) R0 M_dir c₁) {w} false|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (sd_pos_of_ge3 hn3) R0 M_dir RB2 C0 uMax eta1 k c₂) :
    let hn : 0 < n := sd_pos_of_ge3 hn3
    let wt : (Fin n × Fin n) → ℝ := egloCharWeight D₀ a isIm
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₂ * qSl t B₃.cell
    let rVec := prod2Rates M_dir n k c₂ B₃.cell
    let Z : (t : Fin (N + 1)) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) →
        (Fin 2 × PaperBand1DirIdx R0 → Bool) → ℝ := fun t ω' σ =>
      egloSOpenWt hn R0 M_dir RB2 hm wt (ω' t) c₁ c₂ B₃ σ -
      egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 t (pathPrefix ω' t) c₁ c₂ B₃
        (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm
    let pickC1 : ℝ :=
      if c₁ ∈ spec.A_cur k then spec.pCell k c₁ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) else 0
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
    let D_card : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let card1D : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    let card2 : ℝ := (Fintype.card (Fin 2 × PaperBand1DirIdx R0 → Bool) : ℝ)
    let D1 : ℕ := Fintype.card (PaperBand1DirIdx R0) + 1
    let D2 : ℕ := 2 * Fintype.card (PaperBand1DirIdx R0) + 2
    let pairCap1 : ℝ := 2 / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
    let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
    let e1 : ℝ := 4 * (L / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L / (c_cap * (n : ℝ)) + e1
    let errE : ℝ := D_card * e1 + (D_card * stepB) ^ 2
    let varB : ℝ := 2 * (D_card * R1_max) + card1D * errE
    let e_single : ℝ := H_sl_max * P_thin_max + 2 * ((D1 : ℝ) ^ 3) * pairCap1 +
      (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δ_max ^ 2 + 2 * Δ_max * (D_card * R1_max)
    let B0 : ℝ := 64 * egloRScale n m
    let E_u_hat : ℝ := (6 * card1D * e_single) * B0
    (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' => Z ⟨k + 1, Nat.succ_lt_succ hk⟩ ω' σ - Z ⟨k, Nat.lt_succ_of_lt hk⟩ ω' σ) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * Z ⟨k, Nat.lt_succ_of_lt hk⟩ ω σ) -
       (metzlerOp rVec (fun τ => Z ⟨k, Nat.lt_succ_of_lt hk⟩ ω τ / qDen k) σ - Z ⟨k, Nat.lt_succ_of_lt hk⟩ ω σ / qDen k)|) ≤
      (placedTripCard / qDen (k + 1)) *
        (card2 * (2 * (H_sl_max * P_thin_max) + (2 * ((D2 : ℝ) ^ 3)) * pairCap) +
         certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (2 * Δ_max) ^ 2 +
         8 * Δ_max * (D_card * R1_max)) +
      (card2 / qDen (k + 1)) *
        ((pickC1 * openTripCard) * (2 * D_card * R1_max + 2 * P_thin_max) +
         p_col_max * allPlacedTripCard) +
      W_cur * (2 * (card1D * errE) + varB ^ 2) +
      2 * ((ρ_max / (n : ℝ)) * (E_u_hat + (card1D * errE) * (3 * B0) + varB * (E_u_hat + (6 * (D_card * R1_max) + 6 * δ_Y) * B0)) +
           (u_max / ((n : ℝ) ^ 2)) * (varB * (3 * B0) + (1 + varB) * (E_u_hat + (6 * (D_card * R1_max) + 6 * δ_Y) * B0))) +
      createR_err +
      (M_wh * ε_ratio + Δ_pick * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + M_T2) * M_F) +
      3 * δ_Y * (card1D * ε_Y * (130 + ((D₀ : ℝ) ^ 2) + osc_W) + 2 * ρ_max * (osc_T3 + osc_W)) * egloSScale n m +
      24 * Δ_max * δ_Y * ρ_max * (B0 / (n : ℝ)) := by
  intro hn wt spec μ ℱ st qSl qDen rVec Z pickC1 placedTripCard allPlacedTripCard openTripCard D_card card1D card2 D1 D2 pairCap1 pairCap e1 stepB errE varB e_single B0 E_u_hat
  have hwt : ∀ v, |wt v| ≤ 1 := egloCharWeight_abs_le_one D₀ a isIm
  have hQDenPos : ∀ t, 0 < qDen t := fun t => mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hPick0 : 0 ≤ pickC1 := by
    dsimp only [pickC1]; split_ifs
    · exact div_nonneg (unifiedStagePCell_nonneg R0 M_dir (certStageOfStep n k) c₁) (Nat.cast_nonneg _)
    · exact le_rfl
  set Δsum_raw : ℝ :=
    (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ -
     concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) * Real.log (n : ℝ) +
    (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell -
     concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell) * Real.log (n : ℝ)
  have hΔc2 := hΔLe c₂ (by simp)
  have hΔc3 := hΔLe B₃.cell (by simp)
  have hΔSum1 : Δsum_raw ≤ 1 := by dsimp only [Δsum_raw]; linarith only [hΔc2, hΔc3, hΔ1]
  have hRat2 := concreteQSlHatGen_prod2_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c₂ B₃.cell hΔSum1
  have hΔsumLe : 0 ≤ Δsum_raw ∧ Δsum_raw ≤ 2 * Δ_max :=
    ⟨hRat2.1, by dsimp only [Δsum_raw]; linarith only [hΔc2, hΔc3]⟩
  let ρ1 : ℝ := unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)
  let u1 : ℝ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n k) c₁
  let Δwh : ℝ :=
    egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
      (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ a isIm -
    egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
      (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm
  let deltaB3 : (Fin n × Fin n) → ℝ := fun u =>
    band3DelProb spec k st u -
      concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k u * (Real.log (n : ℝ) / (n : ℝ))
  let δ3 : Band1StateSig R0 → ℝ := fun τ =>
    (1 / qSl (k + 1) B₃.cell) * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
      ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) τ, wt v * deltaB3 v
  let δ2 : Band1StateSig R0 → ℝ := fun τ =>
    (1 / qSl (k + 1) c₂) * ∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) τ, wt w * deltaB3 w
  let createTSH : (Fin 2 × PaperBand1DirIdx R0 → Bool) → ℝ := fun σ =>
    let σ₂ : Band1StateSig R0 := fun d => σ (0, d)
    let σ₃ : Band1StateSig R0 := fun d => σ (1, d)
    Δwh * (band1SigProbStep M_dir n (k + 1) c₂ σ₂ * band1SigProbStep M_dir n (k + 1) B₃.cell σ₃) +
    (u1 / ((n : ℝ) ^ 2)) *
      (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
          (egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm / qSl k B₃.cell) *
          band1SigProbStep M_dir n k c₂ σ₂ +
        (∑ ij : Fin m × Fin m,
          egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            (egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm / qSl k c₂)) *
          band1SigProbStep M_dir n k B₃.cell σ₃)
  have hRaw := egloSOpenWt_norm_drift_core hn3 hR0RB2 hk hC0 huMax heta1 hm wt hwt
    c₁ c₂ B₃ ω hProb hNotAb hNonempty
    (fun v hv hvIn => hLiveAll v hv (by rcases hvIn with h | h; exact Or.inl h; exact Or.inr (microSubCellPts_subset_cell hn R0 M_dir hm B₃ h)))
    hSlackAll hQPos hColNN hM4NN hMconeNN hR1NN hHslNN hPthinNN
    hQGe hColHit hM4 hCone hR1Le hR1BlockLe hSlLe hΔSum1
  have hRaw' :
      (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
        |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' =>
              egloSOpenWt hn R0 M_dir RB2 hm wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ -
              egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) ω +
          (1 / qDen (k + 1) - 1 / qDen k) * egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) -
         ((metzlerOp rVec (fun τ => egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ τ / qDen k) σ -
           egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ / qDen k) +
          (1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
            egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, fun d => σ (0, d), fun d => σ (1, d)))) -
          (1 / qDen (k + 1)) *
            ((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (1, d)),
                wt v * deltaB3 v *
                  (band3CollinearPairs RB2 v
                    (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                    (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (0, d))) : ℝ)) +
             (∑ w ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (0, d)),
                deltaB3 w * egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ (fun d => σ (1, d)) w)))|) ≤
        (placedTripCard / qDen (k + 1)) *
          (card2 * (2 * (H_sl_max * P_thin_max) + (2 * ((D2 : ℝ) ^ 3)) * pairCap) +
           certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (2 * Δ_max) ^ 2 +
           8 * Δ_max * (D_card * R1_max)) +
        (card2 / qDen (k + 1)) *
          ((pickC1 * openTripCard) * (2 * D_card * R1_max + 2 * P_thin_max) +
           p_col_max * allPlacedTripCard) := by
    refine le_trans hRaw (add_le_add (mul_le_mul_of_nonneg_left ?_ (div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (hQDenPos (k + 1)).le)) le_rfl)
    have hSq : Δsum_raw ^ 2 ≤ (2 * Δ_max) ^ 2 := sq_le_sq' (by linarith only [hΔsumLe.1, hΔsumLe.2]) hΔsumLe.2
    have hLin : 4 * Δsum_raw * (D_card * R1_max) ≤ 8 * Δ_max * (D_card * R1_max) :=
      mul_le_mul_of_nonneg_right (by linarith only [hΔsumLe.2]) (mul_nonneg (Nat.cast_nonneg _) hR1NN)
    linarith only [hSq, hLin]
  have hTSH := egloTSHat_norm_step_drift_le hn3 hR0RB2 hm hk hC0 huMax heta1 c₁ c₂ B₃ a isIm ω
    hProb hNotAb hNonempty hLiveAll hSlackAll hQPos hR1NN hHslNN hPthinNN hcPos hLPos hΔ1 hδY0
    hWcur0 hρMax0 huMax0 hWhCur hρLe hU1Le hQGe hR1BlockLe hSlLe hCapNext hRateLeL hΔLe hDeltaB3
    hBTripLe hOpenWt3 hOpenWt2
  have hCR :
      (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
        |(1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
            egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, fun d => σ (0, d), fun d => σ (1, d)))) -
         (1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
            egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm)|) ≤
      createR_err := by
    have hEach : ∀ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
        |(1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
            egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, fun d => σ (0, d), fun d => σ (1, d)))) -
         (1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
            egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm)| ≤
        (pickC1 / qDen (k + 1)) * ∑ σ₁ : Band1StateSig R0,
          |egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, fun d => σ (0, d), fun d => σ (1, d))) -
           egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm| := fun σ => by
      have hId : (1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
            egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, fun d => σ (0, d), fun d => σ (1, d)))) -
          (1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
            egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm) =
          (pickC1 / qDen (k + 1)) * ∑ σ₁ : Band1StateSig R0,
            (egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, fun d => σ (0, d), fun d => σ (1, d))) -
             egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hId, abs_mul, abs_of_nonneg (div_nonneg hPick0 (hQDenPos (k + 1)).le)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (div_nonneg hPick0 (hQDenPos (k + 1)).le)
    have hSumEq : (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, ∑ σ₁ : Band1StateSig R0,
          |egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, fun d => σ (0, d), fun d => σ (1, d))) -
           egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm|) =
        ∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
          |egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ -
           egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) a isIm| := by
      rw [← Equiv.sum_comp (prod2SigEquiv R0), ← Equiv.sum_comp (prod3SigEquiv R0)]
      simp only [Fintype.sum_prod_type, sd_prod2_0, sd_prod2_1, sd_prod3_0, sd_prod3_1, sd_prod3_2]
      trans (∑ σ₂ : Band1StateSig R0, ∑ σ₁ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
        |egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, σ₂, σ₃)) -
         egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm|)
      · refine Finset.sum_congr rfl fun σ₂ _ => Finset.sum_comm
      · exact Finset.sum_comm
    calc _ ≤ ∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, (pickC1 / qDen (k + 1)) * ∑ σ₁ : Band1StateSig R0,
              |egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, fun d => σ (0, d), fun d => σ (1, d))) -
               egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm| :=
          Finset.sum_le_sum fun σ _ => hEach σ
      _ = (pickC1 / qDen (k + 1)) * ∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
              |egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ -
               egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) a isIm| := by
          rw [← Finset.mul_sum, hSumEq]
      _ ≤ createR_err := hCreateRHat
  have hCreateCan :
      (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
        |(1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
            egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm) -
         createTSH σ|) ≤
      M_wh * ε_ratio + Δ_pick * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + M_T2) * M_F := by
    rw [← Equiv.sum_comp (prod2SigEquiv R0)]
    simp only [Fintype.sum_prod_type]
    dsimp only [createTSH]
    simp only [sd_prod2_0, sd_prod2_1]
    exact egloSHat_creation_cancel_le (le_trans (by decide : 2 ≤ 3) hn3) hM hRB2 hm hk C0 uMax eta1 ω c₁ c₂ B₃ a isIm
      hMwh0 hMF0 hMT20 hΔp0 hεR0 (fun hA => hNonempty c₁ hA) hWhStepLe hRatioDiff hPickMatch hQHat3Le hQHat2Le hT2SumLe
  have hDelCan := egloSHat_deltaB3_cancel_norm_le hn3 hm hD₀ hC0 huMax heta1 st c₁ c₂ B₃ a isIm deltaB3
    hΔ1 hδY0 hεY0 hρMax0 hOscT30 hOscW0 hρLe hΔLe hDeltaB3 hOpenB3 hOpenWt3 hOpenC2 hOpenWt2
    hBTripLe hStkS3 hStkS2Res hOsc3 hOsc2 hOsc2Hat hOscSin2
  have hPt : ∀ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' => Z ⟨k + 1, Nat.succ_lt_succ hk⟩ ω' σ - Z ⟨k, Nat.lt_succ_of_lt hk⟩ ω' σ) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * Z ⟨k, Nat.lt_succ_of_lt hk⟩ ω σ) -
       (metzlerOp rVec (fun τ => Z ⟨k, Nat.lt_succ_of_lt hk⟩ ω τ / qDen k) σ - Z ⟨k, Nat.lt_succ_of_lt hk⟩ ω σ / qDen k)| ≤
      |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' =>
            egloSOpenWt hn R0 M_dir RB2 hm wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ -
            egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) -
       ((metzlerOp rVec (fun τ => egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ τ / qDen k) σ -
         egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ / qDen k) +
        (1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
          egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, fun d => σ (0, d), fun d => σ (1, d)))) -
        (1 / qDen (k + 1)) *
          ((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (1, d)),
              wt v * deltaB3 v *
                (band3CollinearPairs RB2 v
                  (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (0, d))) : ℝ)) +
           (∑ w ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (0, d)),
              deltaB3 w * egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ (fun d => σ (1, d)) w)))| +
      |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' =>
            egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm -
            egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm) -
       ((metzlerOp rVec (fun τ => egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ (fun d => τ (0, d)) (fun d => τ (1, d)) a isIm / qDen k) σ -
         egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm / qDen k) +
        createTSH σ -
        (ρ1 * (band1SigProbStep M_dir n k c₂ (fun d => σ (0, d)) * δ3 (fun d => σ (1, d))) +
         ρ1 * (δ2 (fun d => σ (0, d)) * band1SigProbStep M_dir n k B₃.cell (fun d => σ (1, d)))))| +
      |(1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
          egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, fun d => σ (0, d), fun d => σ (1, d)))) -
       (1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
          egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm)| +
      |(1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
          egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm) -
       createTSH σ| +
      |(1 / qDen (k + 1)) *
        ((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (1, d)),
            wt v * deltaB3 v *
              (band3CollinearPairs RB2 v
                (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (0, d))) : ℝ)) +
         (∑ w ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (0, d)),
            deltaB3 w * egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ (fun d => σ (1, d)) w)) -
       (ρ1 * (band1SigProbStep M_dir n k c₂ (fun d => σ (0, d)) * δ3 (fun d => σ (1, d))) +
        ρ1 * (δ2 (fun d => σ (0, d)) * band1SigProbStep M_dir n k B₃.cell (fun d => σ (1, d))))| := by
    intro σ
    have hCondZ : μ.condExp ℱ k (fun ω' => Z ⟨k + 1, Nat.succ_lt_succ hk⟩ ω' σ - Z ⟨k, Nat.lt_succ_of_lt hk⟩ ω' σ) ω =
        μ.condExp ℱ k (fun ω' => egloSOpenWt hn R0 M_dir RB2 hm wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ -
            egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) ω -
        μ.condExp ℱ k (fun ω' =>
            egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm -
            egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm) ω := by
      have h1 := sd_condExp_congr_fiber μ ℱ k ω
        (fun ω' => Z ⟨k + 1, Nat.succ_lt_succ hk⟩ ω' σ - Z ⟨k, Nat.lt_succ_of_lt hk⟩ ω' σ)
        (fun ω' => (egloSOpenWt hn R0 M_dir RB2 hm wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ -
            egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) -
          (egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm -
            egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm))
        (fun ω' hH => by have hK : ω' ⟨k, Nat.lt_succ_of_lt hk⟩ = st := congrFun hH ⟨k, by omega⟩; dsimp only [Z]; rw [hK]; ring)
      rw [h1, sd_condExp_sub μ ℱ k]
    have hMetZ : metzlerOp rVec (fun τ => Z ⟨k, Nat.lt_succ_of_lt hk⟩ ω τ / qDen k) σ - Z ⟨k, Nat.lt_succ_of_lt hk⟩ ω σ / qDen k =
        (metzlerOp rVec (fun τ => egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ τ / qDen k) σ -
         egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ / qDen k) -
        (metzlerOp rVec (fun τ => egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ (fun d => τ (0, d)) (fun d => τ (1, d)) a isIm / qDen k) σ -
         egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm / qDen k) := by
      have hFun : (fun τ => Z ⟨k, Nat.lt_succ_of_lt hk⟩ ω τ / qDen k) = fun τ =>
          egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ τ / qDen k -
          egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ (fun d => τ (0, d)) (fun d => τ (1, d)) a isIm / qDen k :=
        funext fun τ => sub_div _ _ _
      rw [hFun, show Z ⟨k, Nat.lt_succ_of_lt hk⟩ ω σ / qDen k = _ from sub_div _ _ _, metzlerOp_sub_id_sub]
    have hZAt : Z ⟨k, Nat.lt_succ_of_lt hk⟩ ω σ =
        egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ -
        egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm := rfl
    rw [hCondZ, hMetZ, hZAt, sd_lin_sub]
    exact sd_tri5_s_diff
  calc ∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, _
      ≤ (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' =>
            egloSOpenWt hn R0 M_dir RB2 hm wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ -
            egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ) -
       ((metzlerOp rVec (fun τ => egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ τ / qDen k) σ -
         egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ / qDen k) +
        (1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
          egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, fun d => σ (0, d), fun d => σ (1, d)))) -
        (1 / qDen (k + 1)) *
          ((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (1, d)),
              wt v * deltaB3 v *
                (band3CollinearPairs RB2 v
                  (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (0, d))) : ℝ)) +
           (∑ w ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (0, d)),
              deltaB3 w * egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ (fun d => σ (1, d)) w)))|) +
        (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' =>
            egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm -
            egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm) -
       ((metzlerOp rVec (fun τ => egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ (fun d => τ (0, d)) (fun d => τ (1, d)) a isIm / qDen k) σ -
         egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm / qDen k) +
        createTSH σ -
        (ρ1 * (band1SigProbStep M_dir n k c₂ (fun d => σ (0, d)) * δ3 (fun d => σ (1, d))) +
         ρ1 * (δ2 (fun d => σ (0, d)) * band1SigProbStep M_dir n k B₃.cell (fun d => σ (1, d)))))|) +
        (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, |(1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
          egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, fun d => σ (0, d), fun d => σ (1, d)))) -
         (1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
          egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm)|) +
        (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, |(1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
          egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ (fun d => σ (0, d)) (fun d => σ (1, d)) a isIm) -
         createTSH σ|) +
        (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, |(1 / qDen (k + 1)) *
        ((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (1, d)),
            wt v * deltaB3 v *
              (band3CollinearPairs RB2 v
                (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (0, d))) : ℝ)) +
         (∑ w ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) (fun d => σ (0, d)),
            deltaB3 w * egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ (fun d => σ (1, d)) w)) -
       (ρ1 * (band1SigProbStep M_dir n k c₂ (fun d => σ (0, d)) * δ3 (fun d => σ (1, d))) +
        ρ1 * (δ2 (fun d => σ (0, d)) * band1SigProbStep M_dir n k B₃.cell (fun d => σ (1, d))))|) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun σ _ => hPt σ
    _ ≤ _ := by
        have hS := add_le_add (add_le_add (add_le_add (add_le_add hRaw' hTSH) hCR) hCreateCan) hDelCan
        refine le_trans hS (le_of_eq ?_); ring

end NoThreeInLine.Closure
