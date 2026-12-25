import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloSharpQSl
import NoThreeInLine.Closure.ConcreteGloBaseTails

/-!
# Concrete `I_glo` Clean Signed Drift, Macro Oscillation & `E_glo` Triple Closure (`ConcreteGloOscAndRS`)

Completes the analytic and probabilistic drift bridges needed to discharge `ruleGloEgloQ`,
`ruleGloEgloQHat`, and `rEgloRS` directly on `concretePaperSpecFull` with **ZERO `sorry`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Zero-Singularity Linearized Triple Reference (`egloTSClean`) & Macro-Grouped Signed Decomposition**:
   - Replaces `wh / B0` in `egloTS` by `ρ₁ / n` (`egloTSClean`), eliminating ALL `1 / B0`
     singularities and ALL `1 / N3` divisions in `rho_err` while preserving exact `coord2`
     cancellation (`egloTSClean_coord2_exact_cancel`) and exact `egloTS_creation_cancel`;
   - Amalgamates `c₁` onto the `M_dir`-independent `FixedMacroKey` partition (`fixedMacroCellPts`,
     `egloBTripMacro`, `egloT2Macro`) BEFORE taking absolute values in `osc2_err`, proving
     `egloBand3_signed_drift_decomp_clean` with zero `M_dir`-dependent cell diameter in coordinate 1!
2. **Purely Discrete `(k₁, k₂, e)` Rectangle-Shift Bound & Sharp Micro-Cell `α'_disc` Oscillation**:
   - Proves `band3CollinearPairs_rect_shift_le` purely via elementary `Finset` counting on
     axis-aligned integer rectangles `R₁, R₂ ⊆ [0, n)²` (`O(n L (1 + ln n)² + n (n / RB2) (1 + ln n))`);
   - Instantiates it on `fixedMacroCellPts K₁, fixedMacroCellPts K₂` to prove
     `concreteAlphaDiscDeriv_microCell_osc_le`: `|α'_disc(k, v) - α'_disc(k, v')| ≤ C * (n^{-η₁/3} ln n + n^{-η₁}) ≪ e₀^{1.2}`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Zero-Singularity `egloTSClean`, `FixedMacroKey` Amalgamation & Signed Drift Decomposition -/

/-- Zero-singularity linearized triple reference `egloTSClean` (`χ = 1`): uses `ρ₁ / n` directly
    in the fluctuation terms (matching `egloTSHat`), eliminating `1 / B0` and `rho_osc2` cross terms! -/
noncomputable def egloTSClean {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : Fin (N + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ₂ σ₃ : Band1StateSig R0) : ℝ :=
  let st := pref (Fin.last k.1)
  let wh := egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃
  let ρ1 := unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)
  let q2 := band1SigProbStep M_dir n k.1 c₂ σ₂ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
  let q3 := band1SigProbStep M_dir n k.1 B₃.cell σ₃ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 B₃.cell
  wh * q2 * q3 +
  ρ1 * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
    egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st B₃ σ₃ * q2) +
  ρ1 * ((∑ ij : Fin m × Fin m,
    egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ σ₂) * q3)

/-- Pure scalar identity behind `egloTSClean_coord2_exact_cancel` (ZERO `B0 ≠ 0` required!). -/
private lemma egloTSClean_coord2_alg_id
    {p2 Q2 N2 N3 B0 wh ρ1 qHat2 q3 DQC2 DQ3 osc : ℝ}
    (hQ2 : Q2 ≠ 0) (hN2 : N2 ≠ 0) (hN3 : N3 ≠ 0) (hQ2Eq : Q2 = N2 * qHat2 + DQC2) :
    (p2 / Q2) * (wh * qHat2 * q3 + ρ1 * ((B0 / N3) * DQ3 * qHat2) +
        ρ1 * (((B0 / N2) * DQC2 + osc) * q3)) =
      (p2 / N2) * ((ρ1 * B0) / N3) * (N3 * q3 + DQ3) +
      (p2 / Q2) * (wh - ρ1 * B0) * qHat2 * q3 +
      (p2 / Q2) * ρ1 * osc * q3 -
      (p2 / N2) * (DQC2 / Q2) * ((ρ1 * B0) / N3) * DQ3 := by
  field_simp [hQ2, hN2, hN3]
  rw [hQ2Eq]; ring

private lemma sum_scale_double_comm_clean {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (a b : ℝ) (f : ι₁ → ℝ) (g : ι₁ → ι₂ → ℝ) :
    (∑ σ : ι₂, a * ((∑ ij : ι₁, f ij * g ij σ) * b)) =
      a * ((∑ ij : ι₁, f ij * (∑ σ : ι₂, g ij σ)) * b) := by
  rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_comm]
  congr 2; refine Finset.sum_congr rfl fun ij _ => (Finset.mul_sum _ _ _).symm

/-- **EXACT ZERO-SINGULARITY `coord2` CANCELLATION FOR `egloTSClean`**:
    Holds for ALL `c₁, c₂, B₃` (even if `egloBTrip = 0`!), with ZERO `1 / B0` division! -/
theorem egloTSClean_coord2_exact_cancel
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : Fin (N + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) (σ₃ : Band1StateSig R0)
    (hQ2Ne : ((pref (Fin.last k.1)).openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card ≠ 0)
    (hC2Ne : (paperRefinedCellPts hn R0 M_dir c₂).card ≠ 0)
    (hB3Ne : (microSubCellPts hn R0 M_dir hm B₃).card ≠ 0) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := pref (Fin.last k.1)
    let p2 := spec.pCell k.1 c₂
    let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
    let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
    let N3 := ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)
    let B0 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
    let wh := egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃
    let ρ1 := unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)
    let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
    let q3 := band1SigProbStep M_dir n k.1 B₃.cell σ₃ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 B₃.cell
    let DQ3 := egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st B₃ σ₃
    let Q3 := egloQOpen hn R0 M_dir hm st B₃ σ₃
    let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩
    (p2 / Q2) * (∑ σ₂ : Band1StateSig R0, egloTSClean hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃) =
      (p2 / N2) * ((ρ1 * B0) / N3) * Q3 +
      (p2 / Q2) * (wh - ρ1 * B0) * qHat2 * q3 +
      (p2 / Q2) * ρ1 *
        (∑ ij : Fin m × Fin m,
          (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ - B0 / N2) *
            egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) * q3 -
      (p2 / N2) * (DQC2 / Q2) * ((ρ1 * B0) / N3) * DQ3 := by
  intro spec st p2 Q2 N2 N3 B0 wh ρ1 qHat2 q3 DQ3 Q3 DQC2
  have hQ2NeR : Q2 ≠ 0 := Nat.cast_ne_zero.mpr hQ2Ne
  have hN2NeR : N2 ≠ 0 := Nat.cast_ne_zero.mpr hC2Ne
  have hN3NeR : N3 ≠ 0 := Nat.cast_ne_zero.mpr hB3Ne
  let qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
  have hSumQ2 : (∑ σ₂ : Band1StateSig R0, band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2) = qHat2 := by
    rw [← Finset.sum_mul, sum_band1SigProbStep_eq_prod k.1 c₂]; rfl
  have hQ2Decomp : Q2 = N2 * qHat2 + DQC2 :=
    macroOpenCard_eq_qRef_add_sum_deltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st c₂
  have hQ3Eq : Q3 = N3 * q3 + DQ3 := by dsimp only [Q3, DQ3, egloDeltaQ, q3, N3]; ring
  have hT3Eq : egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ = B0 / N3 := by
    unfold egloT3; exact ite_eq_right_iff.mpr fun h => absurd h hN3NeR
  have hSumTS : (∑ σ₂ : Band1StateSig R0, egloTSClean hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃) =
      wh * qHat2 * q3 + ρ1 * ((B0 / N3) * DQ3 * qHat2) +
      ρ1 * ((∑ ij : Fin m × Fin m,
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) * q3) := by
    unfold egloTSClean
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : (∑ σ₂ : Band1StateSig R0, wh * (band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2) * q3) =
        wh * qHat2 * q3 := by
      rw [show (∑ σ₂ : Band1StateSig R0, wh * (band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2) * q3) =
            wh * (∑ σ₂ : Band1StateSig R0, band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2) * q3 by
          rw [Finset.mul_sum, Finset.sum_mul], hSumQ2]
    have h2 : (∑ σ₂ : Band1StateSig R0,
          ρ1 * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * DQ3 * (band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2))) =
        ρ1 * ((B0 / N3) * DQ3 * qHat2) := by
      rw [hT3Eq, ← Finset.mul_sum, ← Finset.mul_sum, hSumQ2]
    have h3 : (∑ σ₂ : Band1StateSig R0,
          ρ1 * ((∑ ij : Fin m × Fin m,
            egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ σ₂) * q3)) =
        ρ1 * ((∑ ij : Fin m × Fin m,
          egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) * q3) :=
      sum_scale_double_comm_clean ρ1 q3
        (fun ij : Fin m × Fin m => egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
        (fun ij σ₂ => egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ σ₂)
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
  rw [hSumTS]
  have hSplitT2 : (∑ ij : Fin m × Fin m,
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) =
      (B0 / N2) * DQC2 +
      ∑ ij : Fin m × Fin m,
        (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ - B0 / N2) *
          egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ := by
    have hSub : ∀ ij : Fin m × Fin m,
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ =
        (B0 / N2) * egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ +
        (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ - B0 / N2) *
          egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ := fun _ => by ring
    simp_rw [hSub, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  rw [hSplitT2, hQ3Eq]
  exact egloTSClean_coord2_alg_id hQ2NeR hN2NeR hN3NeR hQ2Decomp

/-- Lattice points belonging to a fixed (`M_dir`-independent) macro rectangle `K : FixedMacroKey`. -/
noncomputable def fixedMacroCellPts {n : ℕ} (hn : 0 < n) (K : FixedMacroKey) : Finset (Fin n × Fin n) :=
  latticeCellPts n (fixedMacroPoly K)

lemma mem_fixedMacroCellPts_iff {n : ℕ} (hn : 0 < n) (K : FixedMacroKey) (p : Fin n × Fin n) :
    p ∈ fixedMacroCellPts hn K ↔
      fixedMacroKeyOfReal ((p.1.1 : ℝ) / (n : ℝ), (p.2.1 : ℝ) / (n : ℝ)) = K := by
  unfold fixedMacroCellPts latticeCellPts fixedMacroPoly
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hBox : 0 ≤ (p.1.1 : ℝ) / (n : ℝ) ∧ (p.1.1 : ℝ) / (n : ℝ) < 1 ∧
      0 ≤ (p.2.1 : ℝ) / (n : ℝ) ∧ (p.2.1 : ℝ) / (n : ℝ) < 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hnPos.le, (div_lt_one hnPos).mpr (Nat.cast_lt.mpr p.1.2),
     div_nonneg (Nat.cast_nonneg _) hnPos.le, (div_lt_one hnPos).mpr (Nat.cast_lt.mpr p.2.2)⟩
  simp [hBox]

lemma biUnion_refined_eq_fixedMacro {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    (hCover : ∀ p : Fin n × Fin n, paperRefinedCellOfPt hn R0 M_dir p ∈ paperRefinedCellFinset R0 M_dir)
    (K : FixedMacroKey) :
    ((paperRefinedCellFinset R0 M_dir).filter fun c => refinedMacroKey c = K).biUnion
      (fun c => paperRefinedCellPts hn R0 M_dir c) = fixedMacroCellPts hn K := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_filter, mem_fixedMacroCellPts_iff hn K p, paperRefinedCellPts,
    Finset.mem_univ, true_and]
  have hKeyEq : refinedMacroKey (paperRefinedCellOfPt hn R0 M_dir p) =
      fixedMacroKeyOfReal ((p.1.1 : ℝ) / (n : ℝ), (p.2.1 : ℝ) / (n : ℝ)) := by
    rw [← paperRefinedCellOfReal_eq_ofPt hn R0 M_dir p]; rfl
  constructor
  · rintro ⟨c, ⟨_, hcK⟩, hpc⟩
    rw [← hcK, ← hpc, hKeyEq]
  · intro hpK
    exact ⟨paperRefinedCellOfPt hn R0 M_dir p, ⟨hCover p, hKeyEq.trans hpK⟩, rfl⟩

/-- `FixedMacroKey`-amalgamated Band-3 geometric triple count `N₀^macro(K₁, c₂, B₃)`. -/
noncomputable def egloBTripMacro {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (K₁ : FixedMacroKey) (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) : ℝ :=
  ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
    (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)

/-- `FixedMacroKey`-amalgamated coordinate-2 micro-cell average `T̄₂^macro(K₁, B₂, B₃)`. -/
noncomputable def egloT2Macro {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (K₁ : FixedMacroKey) (B₂ B₃ : MicroSubCell R0 m) : ℝ :=
  let card2 := ((microSubCellPts hn R0 M_dir hm B₂).card : ℝ)
  if card2 = 0 then 0 else
    (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
      (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (microSubCellPts hn R0 M_dir hm B₂) : ℝ)) / card2

lemma sum_egloBTrip_fixedMacro {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (hCover : ∀ p : Fin n × Fin n, paperRefinedCellOfPt hn R0 M_dir p ∈ paperRefinedCellFinset R0 M_dir)
    (K₁ : FixedMacroKey) (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    (∑ c₁ ∈ (paperRefinedCellFinset R0 M_dir).filter (fun c => refinedMacroKey c = K₁),
      egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) =
    egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ := by
  unfold egloBTrip egloBTripMacro
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hDisj : (((paperRefinedCellFinset R0 M_dir).filter fun c => refinedMacroKey c = K₁ : Finset _) :
      Set (PaperRefinedCell R0)).PairwiseDisjoint (fun c => paperRefinedCellPts hn R0 M_dir c) :=
    fun a _ b _ hNe => paperRefinedCellPts_disjoint hn R0 M_dir hNe
  have hSing : (({0} : Finset (Fin 1)).biUnion (fun _ => paperRefinedCellPts hn R0 M_dir c₂)) =
      paperRefinedCellPts hn R0 M_dir c₂ := by simp
  have hSplit := band3CollinearPairs_biUnion RB2 v
    ((paperRefinedCellFinset R0 M_dir).filter fun c => refinedMacroKey c = K₁)
    (fun c => paperRefinedCellPts hn R0 M_dir c) hDisj
    ({0} : Finset (Fin 1)) (fun _ => paperRefinedCellPts hn R0 M_dir c₂) (by simp)
  rw [biUnion_refined_eq_fixedMacro hn R0 M_dir hCover K₁, hSing] at hSplit
  simpa only [Finset.sum_singleton] using hSplit.symm

lemma sum_egloT2_fixedMacro {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (hCover : ∀ p : Fin n × Fin n, paperRefinedCellOfPt hn R0 M_dir p ∈ paperRefinedCellFinset R0 M_dir)
    (K₁ : FixedMacroKey) (B₂ B₃ : MicroSubCell R0 m) :
    (∑ c₁ ∈ (paperRefinedCellFinset R0 M_dir).filter (fun c => refinedMacroKey c = K₁),
      egloT2 hn R0 M_dir RB2 hm c₁ B₂ B₃) =
    egloT2Macro hn R0 M_dir RB2 hm K₁ B₂ B₃ := by
  unfold egloT2 egloT2Macro
  by_cases h0 : ((microSubCellPts hn R0 M_dir hm B₂).card : ℝ) = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hDisj : (((paperRefinedCellFinset R0 M_dir).filter fun c => refinedMacroKey c = K₁ : Finset _) :
        Set (PaperRefinedCell R0)).PairwiseDisjoint (fun c => paperRefinedCellPts hn R0 M_dir c) :=
      fun a _ b _ hNe => paperRefinedCellPts_disjoint hn R0 M_dir hNe
    have hSing : (({0} : Finset (Fin 1)).biUnion (fun _ => microSubCellPts hn R0 M_dir hm B₂)) =
        microSubCellPts hn R0 M_dir hm B₂ := by simp
    have hSplit := band3CollinearPairs_biUnion RB2 v
      ((paperRefinedCellFinset R0 M_dir).filter fun c => refinedMacroKey c = K₁)
      (fun c => paperRefinedCellPts hn R0 M_dir c) hDisj
      ({0} : Finset (Fin 1)) (fun _ => microSubCellPts hn R0 M_dir hm B₂) (by simp)
    rw [biUnion_refined_eq_fixedMacro hn R0 M_dir hCover K₁, hSing] at hSplit
    simpa only [Finset.sum_singleton] using hSplit.symm

set_option maxHeartbeats 800000 in
/-- **CLEAN MACRO-GROUPED 7-TERM SIGNED BAND-3 DRIFT DECOMPOSITION (`egloBand3_signed_drift_decomp_clean`)**:
    Uses `egloTSClean` (ZERO `1 / B0`, ZERO `1 / N3` in `rho_err`) and amalgamates `c₁` onto
    `FixedMacroKey` (`K₁`, independent of `M_dir`!) inside `osc2_macro_err`! -/
theorem egloBand3_signed_drift_decomp_clean
    {n N : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) (hR0RB2 : R0 ≤ RB2) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : Fin (N + 1)) (hkN : k.1 ≤ Nat.floor (certMass * (n : ℝ)))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1)
      (pref (Fin.last k.1)))
    (hInvSt : StateInvariant k.1 (pref (Fin.last k.1)).toProcessState)
    (hNonempty : ∀ c₂ ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k.1,
      ((pref (Fin.last k.1)).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c₂).card ≠ 0)
    (hCover : ∀ p : Fin n × Fin n,
      paperRefinedCellOfPt (by omega : 0 < n) R0 M_dir p ∈ paperRefinedCellFinset R0 M_dir)
    {ε_area osc_alpha : ℝ} (hε0 : 0 ≤ ε_area) (_hOsc0 : 0 ≤ osc_alpha)
    (hAreaAcc : ∀ c₂ ∈ paperRefinedCellFinset R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂).card ≠ 0 →
      0 < polyArea R0 M_dir c₂ ∧
      |polyArea R0 M_dir c₂ * ((n : ℝ) ^ 2) /
          ((paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂).card : ℝ) - 1| ≤ ε_area)
    (B₃ : MicroSubCell R0 m) (σ₃ : Band1StateSig R0)
    (hB3Ne : (microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃).card ≠ 0)
    (hAlphaOsc : ∀ v ∈ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃,
      ∀ v' ∈ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃,
        |concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 k.1 v -
         concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 k.1 v'| ≤ osc_alpha) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := pref (Fin.last k.1)
    let S_v := stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃
    let N3 := ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)
    let Q3 := egloQOpen hn R0 M_dir hm st B₃ σ₃
    let q3 := band1SigProbStep M_dir n k.1 B₃.cell σ₃ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 B₃.cell
    let DQ3 := egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st B₃ σ₃
    let DS_clean_err := ∑ c₂ ∈ spec.A_cur k.1,
      (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
        |∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          (egloSOpen hn R0 M_dir RB2 hm st c₁ c₂ B₃ σ₂ σ₃ -
           egloTSClean hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃)|
    let self_err := ∑ c₂ ∈ spec.A_cur k.1,
      (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
        ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
    let osc2_macro_err := ∑ c₂ ∈ spec.A_cur k.1,
      let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      (spec.pCell k.1 c₂ / Q2) *
        ∑ K₁ : FixedMacroKey,
          (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n k.1 K₁ / (n : ℝ)) *
            |∑ ij : Fin m × Fin m,
              (egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
               egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / N2) *
                egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩| * q3
    let quad_clean_err := ∑ c₂ ∈ spec.A_cur k.1,
      let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩
      (spec.pCell k.1 c₂ / N2) * (|DQC2| / Q2) *
        (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          ((unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
            egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * |DQ3|
    let rho_clean_err := ∑ c₂ ∈ spec.A_cur k.1,
      let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
      (spec.pCell k.1 c₂ / Q2) *
        (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          let B0 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
          let ρ1 := unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k.1 c₁
          |egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ - (ρ1 / (n : ℝ)) * B0|) * qHat2 * q3
    let area_err := ε_area * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) * Q3
    let alphaOsc_err := osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) * Q3
    |∑ v ∈ S_v,
      (band3DelProb spec k.1 st v -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k.1 v * (Real.log (n : ℝ) / (n : ℝ)))| ≤
      DS_clean_err + self_err + osc2_macro_err + quad_clean_err + rho_clean_err + area_err + alphaOsc_err := by
  intro hn spec st S_v N3 Q3 q3 DQ3 DS_clean_err self_err osc2_macro_err quad_clean_err rho_clean_err area_err alphaOsc_err
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hN3Pos : 0 < N3 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB3Ne)
  have hQ3NN : 0 ≤ Q3 := Nat.cast_nonneg _
  have hq3NN : 0 ≤ q3 := by
    dsimp only [q3]
    refine mul_nonneg (Finset.prod_nonneg fun d _ => ?_) (Real.exp_pos _).le
    split_ifs
    · unfold band1Beta1StepGen beta1Of
      exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
    · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
  let α : (Fin n × Fin n) → ℝ := fun v =>
    concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 k.1 v * (Real.log (n : ℝ) / (n : ℝ))
  let αAvg : ℝ := (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, α v) / N3
  let u := unifiedStageCellVelGen (R0 := R0) (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n k.1)
  let ρ := unifiedStepCellDensityGen (R0 := R0) (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) n k.1
  let R_ideal : ℝ := ∑ c₂ ∈ spec.A_cur k.1,
    let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
    (spec.pCell k.1 c₂ / N2) *
      (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        ((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * Q3
  have hActSub : spec.A_cur k.1 ⊆ paperRefinedCellFinset R0 M_dir := by
    intro c₂ hc₂
    change c₂ ∈ unifiedStageActiveCellsGen (gridTreeGet certStageGrid) R0 M_dir (certStageOfStep n k.1) at hc₂
    unfold unifiedStageActiveCellsGen at hc₂
    by_cases h1 : (certStageOfStep n k.1).1 < 10000
    · simp only [h1, ↓reduceDIte] at hc₂; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).1
    · simp only [h1, ↓reduceDIte] at hc₂; exact (Finset.mem_filter.mp hc₂).1
  -- Step 1: `|αAvg * Q3 - ∑ α| ≤ alphaOsc_err`
  have hAvgDiff : |αAvg * Q3 - ∑ v ∈ S_v, α v| ≤ alphaOsc_err := by
    have hRewrite : αAvg * Q3 - ∑ v ∈ S_v, α v = ∑ v ∈ S_v, (αAvg - α v) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
    rw [hRewrite]
    calc |∑ v ∈ S_v, (αAvg - α v)|
        ≤ ∑ v ∈ S_v, |αAvg - α v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ S_v, osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hvB3 : v ∈ microSubCellPts hn R0 M_dir hm B₃ := (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2
          have hEq : αAvg - α v = (∑ v' ∈ microSubCellPts hn R0 M_dir hm B₃, (α v' - α v)) / N3 := by
            dsimp only [αAvg]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
            change _ - α v = (_ - N3 * α v) / N3; field_simp [hN3Pos.ne']
          rw [hEq, abs_div, abs_of_pos hN3Pos, div_le_iff₀ hN3Pos]
          calc |∑ v' ∈ microSubCellPts hn R0 M_dir hm B₃, (α v' - α v)|
              ≤ ∑ v' ∈ microSubCellPts hn R0 M_dir hm B₃, |α v' - α v| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _v' ∈ microSubCellPts hn R0 M_dir hm B₃, osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) := by
                refine Finset.sum_le_sum fun v' hv' => ?_
                dsimp only [α]; rw [← sub_mul, abs_mul, abs_of_pos (div_pos hLogPos hnPos)]
                exact mul_le_mul_of_nonneg_right (hAlphaOsc v' hv' v hvB3) (div_pos hLogPos hnPos).le
            _ = osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) * N3 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = alphaOsc_err := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  -- Step 2: `|R_ideal - αAvg * Q3| ≤ area_err`
  have hAlphaAvgEq : αAvg * Q3 =
      ∑ c₂ ∈ spec.A_cur k.1,
        (1 / ((n : ℝ) ^ 3)) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3 * Q3 := by
    have hPerV : ∀ v ∈ microSubCellPts hn R0 M_dir hm B₃,
        α v = (1 / ((n : ℝ) ^ 3)) *
          ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            u c₂ * ρ c₁ * (band3CollinearPairs RB2 v
              (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) := fun v _ => by
      dsimp only [α]
      rw [concreteAlphaDiscDerivGen_mul_log_div_eq _ _ _ _ (by omega : 2 ≤ n) R0 M_dir RB2 k.1 v]
      congr 1; refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun c₁ _ => by rw [band3CollinearPairs_symm RB2 v]
    have hSumAlpha : (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, α v) =
        ∑ c₂ ∈ spec.A_cur k.1, (1 / ((n : ℝ) ^ 3)) *
          ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      rw [Finset.sum_congr rfl hPerV, ← Finset.mul_sum, Finset.sum_comm]
      have hIn : ∀ c₂ ∈ paperRefinedCellFinset R0 M_dir,
          (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            u c₂ * ρ c₁ * (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
              (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) =
          ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := fun c₂ _ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c₁ _ => by rw [← Finset.mul_sum]; rfl
      rw [Finset.sum_congr rfl hIn, Finset.mul_sum]; symm
      refine Finset.sum_subset hActSub fun c₂ hcMem hcNot => ?_
      by_cases hC0 : (paperRefinedCellPts hn R0 M_dir c₂).card = 0
      · have hEmp : paperRefinedCellPts hn R0 M_dir c₂ = ∅ := Finset.card_eq_zero.mp hC0
        have hB0 : ∀ c₁, egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ = 0 := fun c₁ =>
          Finset.sum_eq_zero fun v _ => by unfold band3CollinearPairs; rw [hEmp, Finset.product_empty]; simp
        simp [hB0]
      · have hU0 : u c₂ = 0 :=
          unifiedStageCellVelGen_eq_zero_of_not_active _ _ _ R0 M_dir (certStageOfStep n k.1) hcMem (hAreaAcc c₂ hcMem hC0).1 hcNot
        simp [hU0]
    dsimp only [αAvg]; rw [hSumAlpha, Finset.sum_div, Finset.sum_mul]
  have hAlphaAvgLe : αAvg ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) := by
    dsimp only [αAvg]; rw [div_le_iff₀ hN3Pos]
    calc ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, α v
        ≤ ∑ _v ∈ microSubCellPts hn R0 M_dir hm B₃, certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
            (concreteAlphaDiscDerivGen_le_const hn3 R0 M_dir RB2 hkN v) (div_pos hLogPos hnPos).le
      _ = certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) * N3 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hAreaDiff : |R_ideal - αAvg * Q3| ≤ area_err := by
    rw [hAlphaAvgEq]; dsimp only [R_ideal]; rw [← Finset.sum_sub_distrib]
    calc |∑ c₂ ∈ spec.A_cur k.1, _|
        ≤ ∑ c₂ ∈ spec.A_cur k.1, |_ - _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c₂ ∈ spec.A_cur k.1, ε_area * ((1 / ((n : ℝ) ^ 3)) *
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3 * Q3) := by
          refine Finset.sum_le_sum fun c₂ hc₂ => ?_
          have hC2Ne : (paperRefinedCellPts hn R0 M_dir c₂).card ≠ 0 := fun h0 => by
            apply hNonempty c₂ hc₂
            have hEmp : paperRefinedCellPts hn R0 M_dir c₂ = ∅ := Finset.card_eq_zero.mp h0
            change (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card = 0; simp [hEmp]
          have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
          have hPCell : spec.pCell k.1 c₂ = u c₂ * polyArea R0 M_dir c₂ :=
            unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ R0 M_dir (certStageOfStep n k.1) hc₂
          have hPull : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) =
              u c₂ * ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          have hPull2 : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
                (ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ / N3) =
              (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / ((n : ℝ) * N3) := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by field_simp [hnPos.ne', hN3Pos.ne']
          have hEqC : (spec.pCell k.1 c₂ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
                (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ / N3) * Q3 -
              (1 / ((n : ℝ) ^ 3)) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3 * Q3 =
              (polyArea R0 M_dir c₂ * (n : ℝ) ^ 2 / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) - 1) *
                ((1 / ((n : ℝ) ^ 3)) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3 * Q3) := by
            rw [hPCell, hPull, hPull2]; field_simp [hnPos.ne', hN2Pos.ne', hN3Pos.ne']
          rw [hEqC]
          have hBaseNN : 0 ≤ (1 / ((n : ℝ) ^ 3)) *
              (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3 * Q3 :=
            mul_nonneg (div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun c₁ _ =>
              mul_nonneg (mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ c₂) (unifiedStepCellDensityGen_nonneg _ _ _ _ n k.1 c₁))
                (egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃))) hN3Pos.le) hQ3NN
          rw [abs_mul, abs_of_nonneg hBaseNN]
          exact mul_le_mul_of_nonneg_right (hAreaAcc c₂ (hActSub hc₂) hC2Ne).2 hBaseNN
      _ = ε_area * (αAvg * Q3) := by rw [← Finset.mul_sum, ← hAlphaAvgEq]
      _ ≤ area_err := by
          dsimp only [area_err]; linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAlphaAvgLe hQ3NN) hε0]
  -- Step 3: Exact cancellation per active `c₂` with `FixedMacroKey` amalgamation of `osc2_macro_err`!
  have hB3Exact := sum_band3DelProb_exact_eq_tripleCount spec k.1 st hNonempty S_v
  have hB3Diff : |(∑ v ∈ S_v, band3DelProb spec k.1 st v) - R_ideal| ≤
      DS_clean_err + self_err + osc2_macro_err + quad_clean_err + rho_clean_err := by
    rw [hB3Exact]; dsimp only [R_ideal]; rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hPerC2 : ∀ c₂ ∈ spec.A_cur k.1,
        |(spec.pCell k.1 c₂ / ((st.openSet ∩ spec.cellPts c₂).card : ℝ)) *
            band3TripleCount spec st S_v (st.openSet ∩ spec.cellPts c₂) -
         (spec.pCell k.1 c₂ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * Q3| ≤
        (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
          |∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
            (egloSOpen hn R0 M_dir RB2 hm st c₁ c₂ B₃ σ₂ σ₃ -
             egloTSClean hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃)| +
        (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
          ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) +
        (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
          (∑ K₁ : FixedMacroKey,
            (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n k.1 K₁ / (n : ℝ)) *
              |∑ ij : Fin m × Fin m,
                (egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
                 egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
                  egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩| * q3) +
        (spec.pCell k.1 c₂ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
          (|∑ ij : Fin m × Fin m, egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩| /
            ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * |DQ3| +
        (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            |egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ -
              (ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃|) *
          concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂ * q3 := by
      intro c₂ hc₂
      have hp2NN : 0 ≤ spec.pCell k.1 c₂ := spec.hp0 k.1 c₂ hc₂
      have hQ2Ne : (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card ≠ 0 := hNonempty c₂ hc₂
      have hQ2Pos : (0 : ℝ) < ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ2Ne)
      have hC2Ne : (paperRefinedCellPts hn R0 M_dir c₂).card ≠ 0 := fun h0 => hQ2Ne (by simp [Finset.card_eq_zero.mp h0])
      have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
      let p2 := spec.pCell k.1 c₂
      let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
      have hqHat2NN : 0 ≤ qHat2 :=
        mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) (Real.exp_pos _).le
      let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩
      have hTrip := sum_egloSOpen_eq_band3TripleCount_sub_self hn R0 M_dir RB2 hR0RB2 hm C0 uMax eta1 st hInv1 hInvSt c₂ B₃ σ₃ hCover
      change |p2 / Q2 * band3TripleCount spec st S_v (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) - _| ≤ _
      rw [hTrip]
      let selfSum := ∑ v ∈ S_v,
        if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) then (1 : ℝ) else 0
      have hSelfNN : 0 ≤ selfSum := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hSelfLe : selfSum ≤ ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := by
        have hCardEq : ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) =
            ∑ v ∈ S_v, if v ∈ paperRefinedCellPts hn R0 M_dir c₂ then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast congrArg Finset.card (by ext v; simp only [Finset.mem_inter, Finset.mem_filter])
        rw [hCardEq]; refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).2 h2
        · norm_num
        · exact le_rfl
      have hSplitS : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
            egloSOpen hn R0 M_dir RB2 hm st c₁ c₂ B₃ σ₂ σ₃) =
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
            (egloSOpen hn R0 M_dir RB2 hm st c₁ c₂ B₃ σ₂ σ₃ -
             egloTSClean hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃)) +
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
            egloTSClean hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c₁ _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hSplitS]
      -- Apply `egloTSClean_coord2_exact_cancel` summed over `c₁`!
      have hCancelAll : (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
            egloTSClean hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃) -
          (p2 / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * Q3 =
          (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ -
              (ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃)) * qHat2 * q3 +
          (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (ρ c₁ / (n : ℝ)) * (∑ ij : Fin m × Fin m,
              (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ - egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ / N2) *
                egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) * q3) -
          (p2 / N2) * (DQC2 / Q2) *
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * DQ3 := by
        rw [Finset.mul_sum]
        have hEach : ∀ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (p2 / Q2) * (∑ σ₂ : Band1StateSig R0, egloTSClean hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃) =
            (p2 / N2) * (((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * Q3 +
            (p2 / Q2) * (egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ -
              (ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) * qHat2 * q3 +
            (p2 / Q2) * (ρ c₁ / (n : ℝ)) * (∑ ij : Fin m × Fin m,
              (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ - egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ / N2) *
                egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) * q3 -
            (p2 / N2) * (DQC2 / Q2) * (((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * DQ3 :=
          fun c₁ _ => egloTSClean_coord2_exact_cancel hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₃ hQ2Ne hC2Ne hB3Ne
        rw [Finset.sum_congr rfl hEach, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have h1 : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              (p2 / N2) * (((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * Q3) =
            (p2 / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              ((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * Q3 := by
          rw [Finset.mul_sum, Finset.sum_mul]
        have h2 : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              (p2 / Q2) * (egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ -
                (ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) * qHat2 * q3) =
            (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              (egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ -
                (ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃)) * qHat2 * q3 := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        have h3 : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              (p2 / Q2) * (ρ c₁ / (n : ℝ)) * (∑ ij : Fin m × Fin m,
                (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ - egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ / N2) *
                  egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) * q3) =
            (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              (ρ c₁ / (n : ℝ)) * (∑ ij : Fin m × Fin m,
                (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ - egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ / N2) *
                  egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) * q3) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        have h4 : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              (p2 / N2) * (DQC2 / Q2) * (((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * DQ3) =
            (p2 / N2) * (DQC2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              ((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * DQ3 := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [h1, h2, h3, h4]; ring
      -- Group the `osc2` sum fiberwise over `K₁ : FixedMacroKey`!
      have hOscGroup :
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (ρ c₁ / (n : ℝ)) * (∑ ij : Fin m × Fin m,
              (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ - egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ / N2) *
                egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) * q3) =
          ∑ K₁ : FixedMacroKey,
            (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n k.1 K₁ / (n : ℝ)) *
              (∑ ij : Fin m × Fin m,
                (egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
                 egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / N2) *
                  egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) * q3 := by
        let F_osc : PaperRefinedCell R0 → ℝ := fun c₁ =>
          (ρ c₁ / (n : ℝ)) * (∑ ij : Fin m × Fin m,
            (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ - egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ / N2) *
              egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) * q3
        have hFib : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, F_osc c₁) =
            ∑ K₁ : FixedMacroKey, ∑ c₁ ∈ (paperRefinedCellFinset R0 M_dir).filter (fun c => refinedMacroKey c = K₁), F_osc c₁ :=
          (Finset.sum_fiberwise_of_maps_to (g := refinedMacroKey) (fun _ _ => Finset.mem_univ _) F_osc).symm
        change (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, F_osc c₁) = _
        rw [hFib]
        dsimp only [F_osc]
        refine Finset.sum_congr rfl fun K₁ _ => ?_
        have hConst : ∀ c₁ ∈ (paperRefinedCellFinset R0 M_dir).filter (fun c => refinedMacroKey c = K₁),
            ρ c₁ = fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n k.1 K₁ := fun c₁ hc₁ => by
          rw [← (Finset.mem_filter.mp hc₁).2]; rfl
        have hRe : (∑ c₁ ∈ (paperRefinedCellFinset R0 M_dir).filter (fun c => refinedMacroKey c = K₁),
              (ρ c₁ / (n : ℝ)) * (∑ ij : Fin m × Fin m,
                (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ - egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ / N2) *
                  egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) * q3) =
            (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n k.1 K₁ / (n : ℝ)) *
              (∑ c₁ ∈ (paperRefinedCellFinset R0 M_dir).filter (fun c => refinedMacroKey c = K₁),
                ∑ ij : Fin m × Fin m,
                  (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ - egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ / N2) *
                    egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) * q3 := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c₁ hc₁ => by rw [hConst c₁ hc₁]
        rw [hRe, Finset.sum_comm]
        refine congrArg (fun S => (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k.1 K₁ / (n : ℝ)) * S * q3) ?_
        refine Finset.sum_congr rfl fun ij _ => ?_
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div,
            sum_egloT2_fixedMacro hn R0 M_dir RB2 hm hCover K₁ ⟨c₂, ij.1, ij.2⟩ B₃,
            sum_egloBTrip_fixedMacro hn R0 M_dir RB2 hm hCover K₁ c₂ B₃]
      -- Triangle inequality across all 5 terms!
      set dsSum := ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
        (egloSOpen hn R0 M_dir RB2 hm st c₁ c₂ B₃ σ₂ σ₃ -
         egloTSClean hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃)
      set tsSum := ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
        egloTSClean hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃
      set idTerm := (p2 / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        ((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * Q3
      have hSplitAll : p2 / Q2 * (selfSum + (dsSum + tsSum)) - idTerm =
          (p2 / Q2) * dsSum + (p2 / Q2) * selfSum + ((p2 / Q2) * tsSum - idTerm) := by ring
      rw [hSplitAll, hCancelAll, hOscGroup]
      have hBNN : 0 ≤ ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          ((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3 :=
        Finset.sum_nonneg fun c₁ _ => div_nonneg (mul_nonneg
          (div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ n k.1 c₁) hnPos.le)
          (egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃)) hN3Pos.le
      have hT_ds : |(p2 / Q2) * dsSum| = (p2 / Q2) * |dsSum| := by
        rw [abs_mul, abs_of_nonneg (div_nonneg hp2NN hQ2Pos.le)]
      have hT_self : |(p2 / Q2) * selfSum| ≤ (p2 / Q2) * ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := by
        rw [abs_mul, abs_of_nonneg (div_nonneg hp2NN hQ2Pos.le), abs_of_nonneg hSelfNN]
        exact mul_le_mul_of_nonneg_left hSelfLe (div_nonneg hp2NN hQ2Pos.le)
      have hT_rho : |(p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ -
              (ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃)) * qHat2 * q3| ≤
          (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            |egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ -
              (ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃|) * qHat2 * q3 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hp2NN hQ2Pos.le),
            abs_of_nonneg hqHat2NN, abs_of_nonneg hq3NN]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (div_nonneg hp2NN hQ2Pos.le)) hqHat2NN) hq3NN
      have hT_osc : |(p2 / Q2) * (∑ K₁ : FixedMacroKey,
            (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n k.1 K₁ / (n : ℝ)) *
              (∑ ij : Fin m × Fin m,
                (egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
                 egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / N2) *
                  egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) * q3)| ≤
          (p2 / Q2) * (∑ K₁ : FixedMacroKey,
            (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n k.1 K₁ / (n : ℝ)) *
              |∑ ij : Fin m × Fin m,
                (egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
                 egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / N2) *
                  egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩| * q3) := by
        rw [abs_mul, abs_of_nonneg (div_nonneg hp2NN hQ2Pos.le)]
        refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun K₁ _ => ?_)) (div_nonneg hp2NN hQ2Pos.le)
        have hρK0 : 0 ≤ fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k.1 K₁ := by
          unfold fixedMacroStepDensity
          refine mul_nonneg (div_nonneg zero_le_one hnPos.le) (Finset.sum_nonneg fun j _ => ?_)
          unfold fixedMacroVelocity; split_ifs <;> positivity
        rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hρK0 hnPos.le), abs_of_nonneg hq3NN]
      have hT_quad : |(p2 / N2) * (DQC2 / Q2) *
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * DQ3| =
          (p2 / N2) * (|DQC2| / Q2) *
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * |DQ3| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hp2NN hN2Pos.le),
            abs_div, abs_of_pos hQ2Pos, abs_of_nonneg hBNN]
      let termRho := (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ -
              (ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃)) * qHat2 * q3
      let termOsc := (p2 / Q2) * (∑ K₁ : FixedMacroKey,
            (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n k.1 K₁ / (n : ℝ)) *
              (∑ ij : Fin m × Fin m,
                (egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃ -
                 egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃ / N2) *
                  egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) * q3)
      let termQuad := (p2 / N2) * (DQC2 / Q2) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * DQ3
      have hA1 := abs_add_le ((p2 / Q2) * dsSum + (p2 / Q2) * selfSum) (termRho + termOsc - termQuad)
      have hA2 := abs_add_le ((p2 / Q2) * dsSum) ((p2 / Q2) * selfSum)
      have hA3 := abs_sub (termRho + termOsc) termQuad
      have hA4 := abs_add_le termRho termOsc
      dsimp only [termRho, termOsc, termQuad] at hA1 hA3 hA4
      linarith only [hA1, hA2, hA3, hA4, hT_ds, hT_self, hT_rho, hT_osc, hT_quad]
    calc ∑ c₂ ∈ spec.A_cur k.1, _ ≤ ∑ c₂ ∈ spec.A_cur k.1, _ := Finset.sum_le_sum hPerC2
      _ = DS_clean_err + self_err + osc2_macro_err + quad_clean_err + rho_clean_err := by
          simp only [Finset.sum_add_distrib]; rfl
  -- Step 4: Combine Steps 1, 2, 3!
  have hTri : (∑ v ∈ S_v, (band3DelProb spec k.1 st v - α v)) =
      ((∑ v ∈ S_v, band3DelProb spec k.1 st v) - R_ideal) +
      (R_ideal - αAvg * Q3) + (αAvg * Q3 - ∑ v ∈ S_v, α v) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hTri]
  have h1 := abs_add_le (((∑ v ∈ S_v, band3DelProb spec k.1 st v) - R_ideal) + (R_ideal - αAvg * Q3)) (αAvg * Q3 - ∑ v ∈ S_v, α v)
  have h2 := abs_add_le ((∑ v ∈ S_v, band3DelProb spec k.1 st v) - R_ideal) (R_ideal - αAvg * Q3)
  linarith only [h1, h2, hB3Diff, hAreaDiff, hAvgDiff]

/-! ### 2. Purely Discrete `(k₁, k₂, e)` Rectangle-Shift Bound & Sharp Micro-Cell `α'_disc` Oscillation -/

/-- Any integer half-open interval `[a, a + L)` contains at most `L / k + 1` multiples of `k ≥ 1`. -/
lemma card_int_mul_mem_Ico_le {k : ℤ} (hk : 0 < k) (a : ℤ) (L : ℕ) :
    ((Finset.Icc (a / k - 2) ((a + L) / k + 2)).filter fun x : ℤ => a ≤ k * x ∧ k * x < a + (L : ℤ)).card ≤
      L / k.toNat + 1 := by
  let S := (Finset.Icc (a / k - 2) ((a + L) / k + 2)).filter fun x : ℤ => a ≤ k * x ∧ k * x < a + (L : ℤ)
  change S.card ≤ L / k.toNat + 1
  by_cases hEmp : S = ∅
  · rw [hEmp, Finset.card_empty]; exact Nat.zero_le _
  · have hNe : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmp
    let xMin := S.min' hNe
    have hxMin : xMin ∈ S := Finset.min'_mem S hNe
    have hLo : a ≤ k * xMin := (Finset.mem_filter.mp hxMin).2.1
    have hSub : S ⊆ Finset.Icc xMin (xMin + (L / k.toNat : ℕ)) := by
      intro x hx
      have hGe : xMin ≤ x := Finset.min'_le S x hx
      have hHi : k * x < a + (L : ℤ) := (Finset.mem_filter.mp hx).2.2
      have hDiff : k * (x - xMin) < (L : ℤ) := by nlinarith
      have hDiffNat : (x - xMin).toNat ≤ L / k.toNat := by
        have hkn : 0 < k.toNat := by omega
        rw [Nat.le_div_iff_mul_le hkn]
        have hkEq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.le
        have hxEq : ((x - xMin).toNat : ℤ) = x - xMin := Int.toNat_of_nonneg (by omega)
        have : (((x - xMin).toNat * k.toNat : ℕ) : ℤ) ≤ (L : ℤ) := by
          push_cast; rw [hkEq, hxEq]; nlinarith
        exact_mod_cast this
      exact Finset.mem_Icc.mpr ⟨hGe, by omega⟩
    have hCard := Finset.card_le_card hSub
    rw [Int.card_Icc] at hCard
    have hEq : (xMin + ((L / k.toNat : ℕ) : ℤ) + 1 - xMin).toNat = L / k.toNat + 1 := by
      rw [show xMin + ((L / k.toNat : ℕ) : ℤ) + 1 - xMin = ((L / k.toNat + 1 : ℕ) : ℤ) by push_cast; ring,
          Int.toNat_natCast]
    rw [hEq] at hCard
    exact hCard

/-- Generalized version for any `k ≠ 0` (`k : ℤ`) over any finite integer domain `U`:
    `#{x ∈ U : a ≤ k * x < a + L} ≤ L / k.natAbs + 1`. -/
lemma card_filter_mul_Ico_le (U : Finset ℤ) {k : ℤ} (hk : k ≠ 0) (a : ℤ) (L : ℕ) :
    (U.filter fun x : ℤ => a ≤ k * x ∧ k * x < a + (L : ℤ)).card ≤ L / k.natAbs + 1 := by
  by_cases hkPos : 0 < k
  · have hSub : U.filter (fun x : ℤ => a ≤ k * x ∧ k * x < a + (L : ℤ)) ⊆
        (Finset.Icc (a / k - 2) ((a + L) / k + 2)).filter (fun x : ℤ => a ≤ k * x ∧ k * x < a + (L : ℤ)) := by
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, h1, h2⟩
      · have hDiv : a / k ≤ x := Int.ediv_le_of_le_mul hkPos (by linarith)
        omega
      · have hDiv : x ≤ (a + L) / k := Int.le_ediv_of_mul_le hkPos (by linarith)
        omega
    have hEq : k.toNat = k.natAbs := by omega
    rw [← hEq]
    exact le_trans (Finset.card_le_card hSub) (card_int_mul_mem_Ico_le hkPos a L)
  · have hkNeg : 0 < -k := by omega
    have hImg : (U.filter fun x : ℤ => a ≤ k * x ∧ k * x < a + (L : ℤ)).card =
        ((U.image Neg.neg).filter fun y : ℤ => a ≤ (-k) * y ∧ (-k) * y < a + (L : ℤ)).card := by
      refine Finset.card_bij (fun x _ => -x) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxU, h1, h2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxU, ?_, ?_⟩ <;> linarith
      · intro x₁ _ x₂ _ h; omega
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyI, h1, h2⟩
        rcases Finset.mem_image.mp hyI with ⟨x, hxU, rfl⟩
        exact ⟨x, Finset.mem_filter.mpr ⟨hxU, by linarith, by linarith⟩, rfl⟩
    rw [hImg]
    have hSub : (U.image Neg.neg).filter (fun y : ℤ => a ≤ (-k) * y ∧ (-k) * y < a + (L : ℤ)) ⊆
        (Finset.Icc (a / (-k) - 2) ((a + L) / (-k) + 2)).filter (fun y : ℤ => a ≤ (-k) * y ∧ (-k) * y < a + (L : ℤ)) := by
      intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, h1, h2⟩
      · have hDiv : a / (-k) ≤ y := Int.ediv_le_of_le_mul hkNeg (by linarith)
        omega
      · have hDiv : y ≤ (a + L) / (-k) := Int.le_ediv_of_mul_le hkNeg (by linarith)
        omega
    have hEq : (-k).toNat = k.natAbs := by omega
    rw [← hEq]
    exact le_trans (Finset.card_le_card hSub) (card_int_mul_mem_Ico_le hkNeg a L)

private lemma exists_int_param_of_det2_zero {e p : ℤ × ℤ} (he : IsPrimitiveVec e)
    (hp : det2 e p = 0) : ∃ t : ℤ, p = (t * e.1, t * e.2) := by
  refine ⟨Int.gcdA e.1 e.2 * p.1 + Int.gcdB e.1 e.2 * p.2, ?_⟩
  have hb := Int.gcd_eq_gcd_ab e.1 e.2
  change (Int.gcd e.1 e.2) = 1 at he
  rw [he] at hb; norm_num at hb
  unfold det2 at hp
  refine Prod.ext ?_ ?_
  · linear_combination p.1 * hb - Int.gcdB e.1 e.2 * hp
  · linear_combination p.2 * hb + Int.gcdA e.1 e.2 * hp

set_option maxHeartbeats 1200000 in
/-- **PURELY DISCRETE `(k₁, k₂, e)` RECTANGLE-SHIFT BOUND (`band3CollinearPairs_rect_shift_le`)**:
    For ANY two axis-aligned lattice rectangles `R₁ = [a₁, b₁) × [c₁, d₁)` and `R₂ = [a₂, b₂) × [c₂, d₂)`
    inside `[0, n)²` (`2 ≤ n`, `1 ≤ RB2`), and ANY `v, v' : Fin n × Fin n` with
    `|(v.1 : ℤ) - (v'.1 : ℤ)| ≤ L` and `|(v.2 : ℤ) - (v'.2 : ℤ)| ≤ L`:
    ```
      |band3CollinearPairs RB2 v R₁ R₂ - band3CollinearPairs RB2 v' R₁ R₂|
        ≤ 96 * n * L * (1 + ln n)² + 32 * n * (n / RB2) * (1 + ln n) + 32 * (n / RB2)²
    ```
    ZERO Möbius summation, ZERO continuum integrals! -/
theorem band3CollinearPairs_rect_shift_le {n RB2 L : ℕ} (hn2 : 2 ≤ n) (hRB2 : 1 ≤ RB2)
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ)
    (v v' : Fin n × Fin n)
    (hdx : |(v.1.1 : ℤ) - (v'.1.1 : ℤ)| ≤ (L : ℤ))
    (hdy : |(v.2.1 : ℤ) - (v'.2.1 : ℤ)| ≤ (L : ℤ)) :
    let R₁ : Finset (Fin n × Fin n) := Finset.univ.filter fun p => a₁ ≤ p.1.1 ∧ p.1.1 < b₁ ∧ c₁ ≤ p.2.1 ∧ p.2.1 < d₁
    let R₂ : Finset (Fin n × Fin n) := Finset.univ.filter fun p => a₂ ≤ p.1.1 ∧ p.1.1 < b₂ ∧ c₂ ≤ p.2.1 ∧ p.2.1 < d₂
    |(band3CollinearPairs RB2 v R₁ R₂ : ℝ) - (band3CollinearPairs RB2 v' R₁ R₂ : ℝ)| ≤
      96 * (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 +
      32 * (n : ℝ) * ((n : ℝ) / (RB2 : ℝ)) * (1 + Real.log (n : ℝ)) +
      32 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 := by
  intro R₁ R₂
  -- Symmetry: it suffices to prove the one-sided excess `cnt(v) - cnt(v') ≤ RHS` for ANY `(v, v')`!
  have hOneSide : ∀ (u u' : Fin n × Fin n),
      |(u.1.1 : ℤ) - (u'.1.1 : ℤ)| ≤ (L : ℤ) → |(u.2.1 : ℤ) - (u'.2.1 : ℤ)| ≤ (L : ℤ) →
      (band3CollinearPairs RB2 u R₁ R₂ : ℝ) - (band3CollinearPairs RB2 u' R₁ R₂ : ℝ) ≤
        96 * (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 +
        32 * (n : ℝ) * ((n : ℝ) / (RB2 : ℝ)) * (1 + Real.log (n : ℝ)) +
        32 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 := by
    intro u u' hux huy
    set Kmax : ℕ := n / RB2
    let domK1 : Finset ℤ := Finset.Icc 1 (Kmax : ℤ)
    let domK2 : Finset ℤ := (Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ)).filter (· ≠ 0)
    let domE : Finset (ℤ × ℤ) := Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)
    let inR1 : (Fin n × Fin n) → ℤ → ℤ × ℤ → Prop := fun p k₁ e =>
      (a₁ : ℤ) ≤ (p.1.1 : ℤ) + k₁ * e.1 ∧ (p.1.1 : ℤ) + k₁ * e.1 < (b₁ : ℤ) ∧
      (c₁ : ℤ) ≤ (p.2.1 : ℤ) + k₁ * e.2 ∧ (p.2.1 : ℤ) + k₁ * e.2 < (d₁ : ℤ) ∧
      0 ≤ (p.1.1 : ℤ) + k₁ * e.1 ∧ (p.1.1 : ℤ) + k₁ * e.1 < (n : ℤ) ∧
      0 ≤ (p.2.1 : ℤ) + k₁ * e.2 ∧ (p.2.1 : ℤ) + k₁ * e.2 < (n : ℤ)
    let inR2 : (Fin n × Fin n) → ℤ → ℤ × ℤ → Prop := fun p k₂ e =>
      (a₂ : ℤ) ≤ (p.1.1 : ℤ) + k₂ * e.1 ∧ (p.1.1 : ℤ) + k₂ * e.1 < (b₂ : ℤ) ∧
      (c₂ : ℤ) ≤ (p.2.1 : ℤ) + k₂ * e.2 ∧ (p.2.1 : ℤ) + k₂ * e.2 < (d₂ : ℤ) ∧
      0 ≤ (p.1.1 : ℤ) + k₂ * e.1 ∧ (p.1.1 : ℤ) + k₂ * e.1 < (n : ℤ) ∧
      0 ≤ (p.2.1 : ℤ) + k₂ * e.2 ∧ (p.2.1 : ℤ) + k₂ * e.2 < (n : ℤ)
    let goodE : (Fin n × Fin n) → ℤ → ℤ → Finset (ℤ × ℤ) := fun p k₁ k₂ =>
      domE.filter fun e => IsPrimitiveVec e ∧ RB2 < rInfVec e ∧ k₁ ≠ k₂ ∧ inR1 p k₁ e ∧ inR2 p k₂ e
    -- Bijection `band3CollinearPairs RB2 p R₁ R₂ = ∑ k₁ ∈ domK1, ∑ k₂ ∈ domK2, (goodE p k₁ k₂).card`!
    have hCountEq : ∀ p : Fin n × Fin n,
        band3CollinearPairs RB2 p R₁ R₂ =
          ∑ k₁ ∈ domK1, ∑ k₂ ∈ domK2, (goodE p k₁ k₂).card := by
      intro p
      let S_all : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
        ((domK1 ×ˢ domK2).biUnion fun ks => (goodE p ks.1 ks.2).image fun e => (ks, e))
      have hDisjS : ((domK1 ×ˢ domK2 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).PairwiseDisjoint
          (fun ks => (goodE p ks.1 ks.2).image fun e => (ks, e)) := by
        intro ks₁ _ ks₂ _ hNe
        rw [Function.onFun, Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
        exact hNe (Prod.mk.inj hEq).1.symm
      have hSumS : S_all.card = ∑ k₁ ∈ domK1, ∑ k₂ ∈ domK2, (goodE p k₁ k₂).card := by
        dsimp only [S_all]
        rw [Finset.card_biUnion hDisjS, Finset.sum_product]
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
        exact Finset.card_image_of_injective _ fun e₁ e₂ h => (Prod.mk.inj h).2
      rw [← hSumS]
      unfold band3CollinearPairs
      refine Finset.card_bij
        (fun wz _ =>
          let d₁ : ℤ × ℤ := ((wz.1.1.1 : ℤ) - (p.1.1 : ℤ), (wz.1.2.1 : ℤ) - (p.2.1 : ℤ))
          let d₂ : ℤ × ℤ := ((wz.2.1.1 : ℤ) - (p.1.1 : ℤ), (wz.2.2.1 : ℤ) - (p.2.1 : ℤ))
          let e : ℤ × ℤ := primVec d₁
          let k₁ : ℤ := (gcdVec d₁ : ℤ)
          let k₂ : ℤ := if e.1 ≠ 0 then d₂.1 / e.1 else d₂.2 / e.2
          ((k₁, k₂), e)) ?_ ?_ ?_
      · intro wz hwz
        rcases Finset.mem_filter.mp hwz with ⟨hProd, hpw, hpz, hwzNe, hCol, hR⟩
        rcases Finset.mem_product.mp hProd with ⟨hwR1, hzR2⟩
        let d₁ : ℤ × ℤ := ((wz.1.1.1 : ℤ) - (p.1.1 : ℤ), (wz.1.2.1 : ℤ) - (p.2.1 : ℤ))
        let d₂ : ℤ × ℤ := ((wz.2.1.1 : ℤ) - (p.1.1 : ℤ), (wz.2.2.1 : ℤ) - (p.2.1 : ℤ))
        have hd1Ne : d₁ ≠ (0, 0) := fun h0 => hpw (Prod.ext (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [d₁] at this; omega))
          (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [d₁] at this; omega)))
        have hd2Ne : d₂ ≠ (0, 0) := fun h0 => hpz (Prod.ext (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [d₂] at this; omega))
          (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [d₂] at this; omega)))
        have hPrim : IsPrimitiveVec (primVec d₁) := isPrimitiveVec_primVec hd1Ne
        have hMul1 := mul_primVec_eq d₁
        have hg1Pos : 0 < gcdVec d₁ := gcdVec_pos_of_ne_zero hd1Ne
        have hDet0 : det2 (primVec d₁) d₂ = 0 := by
          have hC := (collinear_iff_det2_eq_zero _ _ _).mp hCol
          change det2 d₁ d₂ = 0 at hC
          rw [← hMul1, det2_smul_left] at hC
          exact (mul_eq_zero.mp hC).resolve_left (by exact_mod_cast hg1Pos.ne')
        obtain ⟨t, ht⟩ := exists_int_param_of_det2_zero hPrim hDet0
        have htEq : t = (if (primVec d₁).1 ≠ 0 then d₂.1 / (primVec d₁).1 else d₂.2 / (primVec d₁).2) := by
          have ht1 : d₂.1 = t * (primVec d₁).1 := congrArg Prod.fst ht
          have ht2 : d₂.2 = t * (primVec d₁).2 := congrArg Prod.snd ht
          by_cases h1 : (primVec d₁).1 ≠ 0
          · rw [if_pos h1, ht1, Int.mul_ediv_cancel _ h1]
          · push Not at h1
            have h2 : (primVec d₁).2 ≠ 0 := by
              intro h20; apply hd1Ne
              rw [← hMul1, h1, h20]; simp
            rw [if_neg (by simp [h1]), ht2, Int.mul_ediv_cancel _ h2]
        have htNe0 : t ≠ 0 := fun h0 => hd2Ne (by rw [ht, h0]; simp)
        have hK1NeK2 : (gcdVec d₁ : ℤ) ≠ t := fun hEq => hwzNe (by
          have hD12 : d₁ = d₂ := by rw [← hMul1, ht, hEq]
          have hx := congrArg Prod.fst hD12; have hy := congrArg Prod.snd hD12
          dsimp only [d₁, d₂] at hx hy
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        have hRinf1 : rInfVec d₁ < n := by
          unfold rInfVec; dsimp only [d₁]
          have := wz.1.1.2; have := wz.1.2.2; have := p.1.2; have := p.2.2
          omega
        have hRinf2 : rInfVec d₂ < n := by
          unfold rInfVec; dsimp only [d₂]
          have := wz.2.1.2; have := wz.2.2.2; have := p.1.2; have := p.2.2
          omega
        have hK1Le : gcdVec d₁ ≤ Kmax := by
          rw [Nat.le_div_iff_mul_le hRB2]
          have hMulR : rInfVec d₁ = gcdVec d₁ * rInfVec (primVec d₁) := by
            conv_lhs => rw [← hMul1]
            unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
          nlinarith
        have hK2Le : t.natAbs ≤ Kmax := by
          rw [Nat.le_div_iff_mul_le hRB2]
          have hMulR : rInfVec d₂ = t.natAbs * rInfVec (primVec d₁) := by
            rw [ht]; unfold rInfVec; simp only [Int.natAbs_mul, Nat.mul_max_mul_left]
          nlinarith
        have heDom : primVec d₁ ∈ domE := by
          have hRinfE : rInfVec (primVec d₁) ≤ n := by
            have hMulR : rInfVec d₁ = gcdVec d₁ * rInfVec (primVec d₁) := by
              conv_lhs => rw [← hMul1]
              unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
            nlinarith
          unfold rInfVec at hRinfE
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have hW1Eq : (p.1.1 : ℤ) + (gcdVec d₁ : ℤ) * (primVec d₁).1 = (wz.1.1.1 : ℤ) ∧
            (p.2.1 : ℤ) + (gcdVec d₁ : ℤ) * (primVec d₁).2 = (wz.1.2.1 : ℤ) := by
          have h1 := congrArg Prod.fst hMul1; have h2 := congrArg Prod.snd hMul1
          dsimp only [d₁] at h1 h2; exact ⟨by linarith, by linarith⟩
        have hW2Eq : (p.1.1 : ℤ) + t * (primVec d₁).1 = (wz.2.1.1 : ℤ) ∧
            (p.2.1 : ℤ) + t * (primVec d₁).2 = (wz.2.2.1 : ℤ) := by
          have h1 := congrArg Prod.fst ht; have h2 := congrArg Prod.snd ht
          dsimp only [d₂] at h1 h2; exact ⟨by linarith, by linarith⟩
        have hR1P := (Finset.mem_filter.mp hwR1).2
        have hR2P := (Finset.mem_filter.mp hzR2).2
        dsimp only [S_all]
        rw [Finset.mem_biUnion]
        refine ⟨((gcdVec d₁ : ℤ), t), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, htNe0⟩⟩, Finset.mem_image.mpr ⟨primVec d₁, ?_, ?_⟩⟩
        · refine Finset.mem_filter.mpr ⟨heDom, hPrim, hR, hK1NeK2, ?_, ?_⟩
          · dsimp only [inR1]; rw [hW1Eq.1, hW1Eq.2]
            exact ⟨by exact_mod_cast hR1P.1, by exact_mod_cast hR1P.2.1, by exact_mod_cast hR1P.2.2.1,
              by exact_mod_cast hR1P.2.2.2, by omega, by exact_mod_cast wz.1.1.2, by omega, by exact_mod_cast wz.1.2.2⟩
          · dsimp only [inR2]; rw [hW2Eq.1, hW2Eq.2]
            exact ⟨by exact_mod_cast hR2P.1, by exact_mod_cast hR2P.2.1, by exact_mod_cast hR2P.2.2.1,
              by exact_mod_cast hR2P.2.2.2, by omega, by exact_mod_cast wz.2.1.2, by omega, by exact_mod_cast wz.2.2.2⟩
        · exact Prod.ext (Prod.ext rfl htEq) rfl
      · intro wz₁ hwz₁ wz₂ hwz₂ hEq
        let d₁a : ℤ × ℤ := ((wz₁.1.1.1 : ℤ) - (p.1.1 : ℤ), (wz₁.1.2.1 : ℤ) - (p.2.1 : ℤ))
        let d₁b : ℤ × ℤ := ((wz₂.1.1.1 : ℤ) - (p.1.1 : ℤ), (wz₂.1.2.1 : ℤ) - (p.2.1 : ℤ))
        let d₂a : ℤ × ℤ := ((wz₁.2.1.1 : ℤ) - (p.1.1 : ℤ), (wz₁.2.2.1 : ℤ) - (p.2.1 : ℤ))
        let d₂b : ℤ × ℤ := ((wz₂.2.1.1 : ℤ) - (p.1.1 : ℤ), (wz₂.2.2.1 : ℤ) - (p.2.1 : ℤ))
        have h1 : (gcdVec d₁a : ℤ) = (gcdVec d₁b : ℤ) := congrArg (fun x => x.1.1) hEq
        have h2 : (if (primVec d₁a).1 ≠ 0 then d₂a.1 / (primVec d₁a).1 else d₂a.2 / (primVec d₁a).2) =
            (if (primVec d₁b).1 ≠ 0 then d₂b.1 / (primVec d₁b).1 else d₂b.2 / (primVec d₁b).2) :=
          congrArg (fun x => x.1.2) hEq
        have h3 : primVec d₁a = primVec d₁b := congrArg Prod.snd hEq
        have hdEq1 : d₁a = d₁b := by rw [← mul_primVec_eq d₁a, ← mul_primVec_eq d₁b, h1, h3]
        have hw1Eq : wz₁.1 = wz₂.1 := Prod.ext
          (Fin.ext (by have := congrArg Prod.fst hdEq1; dsimp only [d₁a, d₁b] at this; omega))
          (Fin.ext (by have := congrArg Prod.snd hdEq1; dsimp only [d₁a, d₁b] at this; omega))
        rcases Finset.mem_filter.mp hwz₁ with ⟨_, hpw₁, _, _, hCol₁, _⟩
        rcases Finset.mem_filter.mp hwz₂ with ⟨_, hpw₂, _, _, hCol₂, _⟩
        have hd1aNe : d₁a ≠ (0, 0) := fun h0 => hpw₁ (Prod.ext (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [d₁a] at this; omega))
          (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [d₁a] at this; omega)))
        have hPa : IsPrimitiveVec (primVec d₁a) := isPrimitiveVec_primVec hd1aNe
        have hPb : IsPrimitiveVec (primVec d₁b) := by rw [← h3]; exact hPa
        have hDetA : det2 (primVec d₁a) d₂a = 0 := by
          have hC := (collinear_iff_det2_eq_zero _ _ _).mp hCol₁
          change det2 d₁a d₂a = 0 at hC; rw [← mul_primVec_eq d₁a, det2_smul_left] at hC
          exact (mul_eq_zero.mp hC).resolve_left (by exact_mod_cast (gcdVec_pos_of_ne_zero hd1aNe).ne')
        have hDetB : det2 (primVec d₁b) d₂b = 0 := by
          have hC := (collinear_iff_det2_eq_zero _ _ _).mp hCol₂
          change det2 d₁b d₂b = 0 at hC; rw [← mul_primVec_eq d₁b, det2_smul_left] at hC
          exact (mul_eq_zero.mp hC).resolve_left (by rw [← hdEq1]; exact_mod_cast (gcdVec_pos_of_ne_zero hd1aNe).ne')
        obtain ⟨ta, hta⟩ := exists_int_param_of_det2_zero hPa hDetA
        obtain ⟨tb, htb⟩ := exists_int_param_of_det2_zero hPb hDetB
        have htaEq : ta = (if (primVec d₁a).1 ≠ 0 then d₂a.1 / (primVec d₁a).1 else d₂a.2 / (primVec d₁a).2) := by
          have hx := congrArg Prod.fst hta; have hy := congrArg Prod.snd hta
          by_cases h0 : (primVec d₁a).1 ≠ 0
          · rw [if_pos h0, hx, Int.mul_ediv_cancel _ h0]
          · push Not at h0
            have h02 : (primVec d₁a).2 ≠ 0 := fun hy0 => hd1aNe (by rw [← mul_primVec_eq d₁a, h0, hy0]; simp)
            rw [if_neg (by simp [h0]), hy, Int.mul_ediv_cancel _ h02]
        have htbEq : tb = (if (primVec d₁b).1 ≠ 0 then d₂b.1 / (primVec d₁b).1 else d₂b.2 / (primVec d₁b).2) := by
          have hx := congrArg Prod.fst htb; have hy := congrArg Prod.snd htb
          by_cases h0 : (primVec d₁b).1 ≠ 0
          · rw [if_pos h0, hx, Int.mul_ediv_cancel _ h0]
          · push Not at h0
            have h02 : (primVec d₁b).2 ≠ 0 := fun hy0 => hd1aNe (by rw [hdEq1, ← mul_primVec_eq d₁b, h0, hy0]; simp)
            rw [if_neg (by simp [h0]), hy, Int.mul_ediv_cancel _ h02]
        have htEqAB : ta = tb := by rw [htaEq, htbEq]; exact h2
        have hdEq2 : d₂a = d₂b := by rw [hta, htb, htEqAB, h3]
        have hw2Eq : wz₁.2 = wz₂.2 := Prod.ext
          (Fin.ext (by have := congrArg Prod.fst hdEq2; dsimp only [d₂a, d₂b] at this; omega))
          (Fin.ext (by have := congrArg Prod.snd hdEq2; dsimp only [d₂a, d₂b] at this; omega))
        exact Prod.ext hw1Eq hw2Eq
      · intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨⟨k₁, k₂⟩, hks, hImg⟩
        rcases Finset.mem_image.mp hImg with ⟨e, he, rfl⟩
        rcases Finset.mem_product.mp hks with ⟨hk1, hk2⟩
        have hk1Pos : 0 < k₁ := by have := (Finset.mem_Icc.mp hk1).1; omega
        have hk2Ne : k₂ ≠ 0 := (Finset.mem_filter.mp hk2).2
        rcases Finset.mem_filter.mp he with ⟨_, hPrim, hR, hNe12, h1, h2⟩
        rcases h1 with ⟨h1a, h1b, h1c, h1d, h1n1, h1n2, h1n3, h1n4⟩
        rcases h2 with ⟨h2a, h2b, h2c, h2d, h2n1, h2n2, h2n3, h2n4⟩
        unfold IsPrimitiveVec at hPrim
        let w : Fin n × Fin n :=
          (⟨((p.1.1 : ℤ) + k₁ * e.1).toNat, (Int.toNat_lt h1n1).mpr h1n2⟩,
           ⟨((p.2.1 : ℤ) + k₁ * e.2).toNat, (Int.toNat_lt h1n3).mpr h1n4⟩)
        let z : Fin n × Fin n :=
          (⟨((p.1.1 : ℤ) + k₂ * e.1).toNat, (Int.toNat_lt h2n1).mpr h2n2⟩,
           ⟨((p.2.1 : ℤ) + k₂ * e.2).toNat, (Int.toNat_lt h2n3).mpr h2n4⟩)
        have hw1 : (w.1.1 : ℤ) = (p.1.1 : ℤ) + k₁ * e.1 := Int.toNat_of_nonneg h1n1
        have hw2 : (w.2.1 : ℤ) = (p.2.1 : ℤ) + k₁ * e.2 := Int.toNat_of_nonneg h1n3
        have hz1 : (z.1.1 : ℤ) = (p.1.1 : ℤ) + k₂ * e.1 := Int.toNat_of_nonneg h2n1
        have hz2 : (z.2.1 : ℤ) = (p.2.1 : ℤ) + k₂ * e.2 := Int.toNat_of_nonneg h2n3
        have heNe0 : e ≠ (0, 0) := fun h0 => by rw [h0] at hR; unfold rInfVec at hR; simp at hR
        have hGcd : gcdVec ((w.1.1 : ℤ) - (p.1.1 : ℤ), (w.2.1 : ℤ) - (p.2.1 : ℤ)) = k₁.natAbs := by
          have hd1 : ((w.1.1 : ℤ) - (p.1.1 : ℤ), (w.2.1 : ℤ) - (p.2.1 : ℤ)) = (k₁ * e.1, k₁ * e.2) :=
            Prod.ext (by linarith) (by linarith)
          rw [hd1]; unfold gcdVec
          simp only [Int.natAbs_mul, Nat.gcd_mul_left, hPrim, mul_one]
        have hPrimEq : primVec ((w.1.1 : ℤ) - (p.1.1 : ℤ), (w.2.1 : ℤ) - (p.2.1 : ℤ)) = e := by
          have hd1 : ((w.1.1 : ℤ) - (p.1.1 : ℤ), (w.2.1 : ℤ) - (p.2.1 : ℤ)) = (k₁ * e.1, k₁ * e.2) :=
            Prod.ext (by linarith) (by linarith)
          unfold primVec; rw [hGcd, hd1]
          have hkAbs : (k₁.natAbs : ℤ) = k₁ := by omega
          rw [hkAbs]; exact Prod.ext (Int.mul_ediv_cancel_left _ hk1Pos.ne') (Int.mul_ediv_cancel_left _ hk1Pos.ne')
        refine ⟨(w, z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w,
            by zify; rw [hw1]; exact h1a, by zify; rw [hw1]; exact h1b,
            by zify; rw [hw2]; exact h1c, by zify; rw [hw2]; exact h1d⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
            by zify; rw [hz1]; exact h2a, by zify; rw [hz1]; exact h2b,
            by zify; rw [hz2]; exact h2c, by zify; rw [hz2]; exact h2d⟩
        · intro hEq; apply heNe0
          have hx := congrArg (fun q : Fin n × Fin n => (q.1.1 : ℤ)) hEq
          have hy := congrArg (fun q : Fin n × Fin n => (q.2.1 : ℤ)) hEq
          rw [hw1] at hx; rw [hw2] at hy
          exact Prod.ext (mul_left_cancel₀ hk1Pos.ne' (by omega)) (mul_left_cancel₀ hk1Pos.ne' (by omega))
        · intro hEq; apply heNe0
          have hx := congrArg (fun q : Fin n × Fin n => (q.1.1 : ℤ)) hEq
          have hy := congrArg (fun q : Fin n × Fin n => (q.2.1 : ℤ)) hEq
          rw [hz1] at hx; rw [hz2] at hy
          exact Prod.ext (mul_left_cancel₀ hk2Ne (by omega)) (mul_left_cancel₀ hk2Ne (by omega))
        · intro hEq; apply heNe0
          have hx := congrArg (fun q : Fin n × Fin n => (q.1.1 : ℤ)) hEq
          have hy := congrArg (fun q : Fin n × Fin n => (q.2.1 : ℤ)) hEq
          rw [hw1, hz1] at hx; rw [hw2, hz2] at hy
          have hSubNe : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hNe12
          exact Prod.ext (mul_left_cancel₀ hSubNe (by linarith)) (mul_left_cancel₀ hSubNe (by linarith))
        · rw [collinear_iff_det2_eq_zero]; unfold det2 Process.toZ; dsimp only; rw [hw1, hw2, hz1, hz2]; ring
        · rwa [hPrimEq]
        · dsimp only; rw [hPrimEq, hGcd]
          have hkAbs : (k₁.natAbs : ℤ) = k₁ := by omega
          have hK2Comp : (if e.1 ≠ 0 then ((z.1.1 : ℤ) - (p.1.1 : ℤ)) / e.1 else ((z.2.1 : ℤ) - (p.2.1 : ℤ)) / e.2) = k₂ := by
            by_cases h0 : e.1 ≠ 0
            · rw [if_pos h0, hz1, add_sub_cancel_left]; exact Int.mul_ediv_cancel _ h0
            · push Not at h0
              have h02 : e.2 ≠ 0 := fun hy0 => heNe0 (Prod.ext h0 hy0)
              rw [if_neg (by simp [h0]), hz2, add_sub_cancel_left]; exact Int.mul_ediv_cancel _ h02
          rw [hkAbs, hK2Comp]
    -- Bound `(goodE u k₁ k₂).card - (goodE u' k₁ k₂).card ≤ |(goodE u k₁ k₂ \ goodE u' k₁ k₂)|`!
    have hDiffPerK : ∀ k₁ ∈ domK1, ∀ k₂ ∈ domK2,
        ((goodE u k₁ k₂).card : ℝ) - ((goodE u' k₁ k₂).card : ℝ) ≤
          16 * ((L : ℝ) / ((min k₁.natAbs k₂.natAbs : ℕ) : ℝ) + 1) *
            ((n : ℝ) / ((max k₁.natAbs k₂.natAbs : ℕ) : ℝ) + 1) := by
      intro k₁ hk1 k₂ hk2
      have hk1Pos : 0 < k₁ := by have := (Finset.mem_Icc.mp hk1).1; omega
      have hk2Ne : k₂ ≠ 0 := (Finset.mem_filter.mp hk2).2
      have hCardDiff : ((goodE u k₁ k₂).card : ℝ) - ((goodE u' k₁ k₂).card : ℝ) ≤
          ((goodE u k₁ k₂ \ goodE u' k₁ k₂).card : ℝ) := by
        have hNat : (goodE u k₁ k₂).card ≤ (goodE u' k₁ k₂).card + (goodE u k₁ k₂ \ goodE u' k₁ k₂).card := by
          have hSubU : goodE u k₁ k₂ ⊆ goodE u' k₁ k₂ ∪ (goodE u k₁ k₂ \ goodE u' k₁ k₂) := fun x hx => by
            by_cases h' : x ∈ goodE u' k₁ k₂
            · exact Finset.mem_union_left _ h'
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h'⟩)
          exact le_trans (Finset.card_le_card hSubU) (Finset.card_union_le _ _)
        have hR : ((goodE u k₁ k₂).card : ℝ) ≤ ((goodE u' k₁ k₂).card : ℝ) + ((goodE u k₁ k₂ \ goodE u' k₁ k₂).card : ℝ) := by
          exact_mod_cast hNat
        linarith only [hR]
      -- Project onto x-interval `Ix`, y-interval `Iy`, and x/y boundary strips `Bx`, `By`!
      let U := Finset.Icc (-(n : ℤ)) (n : ℤ)
      let Ix := U.filter fun x =>
        0 ≤ (u.1.1 : ℤ) + k₁ * x ∧ (u.1.1 : ℤ) + k₁ * x < (n : ℤ) ∧
        0 ≤ (u.1.1 : ℤ) + k₂ * x ∧ (u.1.1 : ℤ) + k₂ * x < (n : ℤ)
      let Iy := U.filter fun y =>
        0 ≤ (u.2.1 : ℤ) + k₁ * y ∧ (u.2.1 : ℤ) + k₁ * y < (n : ℤ) ∧
        0 ≤ (u.2.1 : ℤ) + k₂ * y ∧ (u.2.1 : ℤ) + k₂ * y < (n : ℤ)
      let strip : ℤ → ℤ → ℤ → ℤ → Finset ℤ := fun p0 p0' kk thr =>
        U.filter fun x => (thr - max p0 p0') ≤ kk * x ∧ kk * x < (thr - max p0 p0') + (L : ℤ)
      let Bx := strip u.1.1 u'.1.1 k₁ a₁ ∪ strip u.1.1 u'.1.1 k₁ b₁ ∪
                strip u.1.1 u'.1.1 k₂ a₂ ∪ strip u.1.1 u'.1.1 k₂ b₂ ∪
                strip u.1.1 u'.1.1 k₁ 0 ∪ strip u.1.1 u'.1.1 k₁ n ∪
                strip u.1.1 u'.1.1 k₂ 0 ∪ strip u.1.1 u'.1.1 k₂ n
      let By := strip u.2.1 u'.2.1 k₁ c₁ ∪ strip u.2.1 u'.2.1 k₁ d₁ ∪
                strip u.2.1 u'.2.1 k₂ c₂ ∪ strip u.2.1 u'.2.1 k₂ d₂ ∪
                strip u.2.1 u'.2.1 k₁ 0 ∪ strip u.2.1 u'.2.1 k₁ n ∪
                strip u.2.1 u'.2.1 k₂ 0 ∪ strip u.2.1 u'.2.1 k₂ n
      -- Actually notice: since `0 ≤ a₁, b₁ ≤ n` is NOT assumed, we keep `min`/`max` explicitly:
      -- `a ≤ p0 + k*x ∧ ¬ (a ≤ p0' + k*x)` implies `a - p0 ≤ k*x < a - p0'`, interval of length `p0 - p0' ≤ L`!
      have hStripHit : ∀ (p0 p0' kk thr x : ℤ), |p0 - p0'| ≤ (L : ℤ) → x ∈ U →
          ((thr ≤ p0 + kk * x ∧ ¬ (thr ≤ p0' + kk * x)) ∨
           (p0 + kk * x < thr ∧ ¬ (p0' + kk * x < thr))) →
          x ∈ U.filter (fun z => thr - max p0 p0' ≤ kk * z ∧ kk * z < thr - max p0 p0' + (L : ℤ)) := by
        intro p0 p0' kk thr x hdp hxU hCase
        refine Finset.mem_filter.mpr ⟨hxU, ?_, ?_⟩ <;> rcases hCase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases le_total p0 p0' with hle | hle <;> simp only [max_eq_right hle, max_eq_left hle] <;>
          have := (abs_le.mp hdp).1 <;> have := (abs_le.mp hdp).2 <;> omega
      have hSubSdiff : goodE u k₁ k₂ \ goodE u' k₁ k₂ ⊆ (Bx ×ˢ Iy) ∪ (Ix ×ˢ By) := by
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨hInU, hNotU'⟩
        rcases Finset.mem_filter.mp hInU with ⟨heDom, hPrim, hR, hNe12, h1, h2⟩
        rcases Finset.mem_product.mp heDom with ⟨hexU, heyU⟩
        have hxIx : e.1 ∈ Ix := Finset.mem_filter.mpr ⟨hexU, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1⟩
        have hyIy : e.2 ∈ Iy := Finset.mem_filter.mpr ⟨heyU, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2⟩
        have hFail : ¬ (inR1 u' k₁ e ∧ inR2 u' k₂ e) := fun hOk =>
          hNotU' (Finset.mem_filter.mpr ⟨heDom, hPrim, hR, hNe12, hOk⟩)
        rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
        -- Case split on which of the 16 inequalities failed at `u'`!
        by_cases h1x1 : (a₁ : ℤ) ≤ (u'.1.1 : ℤ) + k₁ * e.1
        · by_cases h1x2 : (u'.1.1 : ℤ) + k₁ * e.1 < (b₁ : ℤ)
          · by_cases h1y1 : (c₁ : ℤ) ≤ (u'.2.1 : ℤ) + k₁ * e.2
            · by_cases h1y2 : (u'.2.1 : ℤ) + k₁ * e.2 < (d₁ : ℤ)
              · by_cases h1n1 : 0 ≤ (u'.1.1 : ℤ) + k₁ * e.1
                · by_cases h1n2 : (u'.1.1 : ℤ) + k₁ * e.1 < (n : ℤ)
                  · by_cases h1n3 : 0 ≤ (u'.2.1 : ℤ) + k₁ * e.2
                    · by_cases h1n4 : (u'.2.1 : ℤ) + k₁ * e.2 < (n : ℤ)
                      · by_cases h2x1 : (a₂ : ℤ) ≤ (u'.1.1 : ℤ) + k₂ * e.1
                        · by_cases h2x2 : (u'.1.1 : ℤ) + k₂ * e.1 < (b₂ : ℤ)
                          · by_cases h2y1 : (c₂ : ℤ) ≤ (u'.2.1 : ℤ) + k₂ * e.2
                            · by_cases h2y2 : (u'.2.1 : ℤ) + k₂ * e.2 < (d₂ : ℤ)
                              · by_cases h2n1 : 0 ≤ (u'.1.1 : ℤ) + k₂ * e.1
                                · by_cases h2n2 : (u'.1.1 : ℤ) + k₂ * e.1 < (n : ℤ)
                                  · by_cases h2n3 : 0 ≤ (u'.2.1 : ℤ) + k₂ * e.2
                                    · by_cases h2n4 : (u'.2.1 : ℤ) + k₂ * e.2 < (n : ℤ)
                                      · exact absurd ⟨⟨h1x1, h1x2, h1y1, h1y2, h1n1, h1n2, h1n3, h1n4⟩,
                                          ⟨h2x1, h2x2, h2y1, h2y2, h2n1, h2n2, h2n3, h2n4⟩⟩ hFail
                                      · right; exact ⟨hxIx, Finset.mem_union_right _ (hStripHit _ _ k₂ n e.2 huy heyU (Or.inr ⟨h2.2.2.2.2.2.2.2, h2n4⟩))⟩
                                    · right; exact ⟨hxIx, Finset.mem_union_left _ (Finset.mem_union_right _ (hStripHit _ _ k₂ 0 e.2 huy heyU (Or.inl ⟨h2.2.2.2.2.2.2.1, h2n3⟩)))⟩
                                  · left; exact ⟨Finset.mem_union_right _ (hStripHit _ _ k₂ n e.1 hux hexU (Or.inr ⟨h2.2.2.2.2.2.1, h2n2⟩)), hyIy⟩
                                · left; exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (hStripHit _ _ k₂ 0 e.1 hux hexU (Or.inl ⟨h2.2.2.2.2.1, h2n1⟩))), hyIy⟩
                              · right; exact ⟨hxIx, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hStripHit _ _ k₂ d₂ e.2 huy heyU (Or.inr ⟨h2.2.2.2.1, h2y2⟩))))))⟩
                            · right; exact ⟨hxIx, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hStripHit _ _ k₂ c₂ e.2 huy heyU (Or.inl ⟨h2.2.2.1, h2y1⟩)))))))⟩
                          · left; exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hStripHit _ _ k₂ b₂ e.1 hux hexU (Or.inr ⟨h2.2.1, h2x2⟩)))))), hyIy⟩
                        · left; exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hStripHit _ _ k₂ a₂ e.1 hux hexU (Or.inl ⟨h2.1, h2x1⟩))))))), hyIy⟩
                      · right; exact ⟨hxIx, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hStripHit _ _ k₁ n e.2 huy heyU (Or.inr ⟨h1.2.2.2.2.2.2.2, h1n4⟩))))⟩
                    · right; exact ⟨hxIx, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hStripHit _ _ k₁ 0 e.2 huy heyU (Or.inl ⟨h1.2.2.2.2.2.2.1, h1n3⟩)))))⟩
                  · left; exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hStripHit _ _ k₁ n e.1 hux hexU (Or.inr ⟨h1.2.2.2.2.2.1, h1n2⟩)))), hyIy⟩
                · left; exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hStripHit _ _ k₁ 0 e.1 hux hexU (Or.inl ⟨h1.2.2.2.2.1, h1n1⟩))))), hyIy⟩
              · right; exact ⟨hxIx, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hStripHit _ _ k₁ d₁ e.2 huy heyU (Or.inr ⟨h1.2.2.2.1, h1y2⟩))))))))⟩
            · right; exact ⟨hxIx, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hStripHit _ _ k₁ c₁ e.2 huy heyU (Or.inl ⟨h1.2.2.1, h1y1⟩))))))))⟩
          · left; exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hStripHit _ _ k₁ b₁ e.1 hux hexU (Or.inr ⟨h1.2.1, h1x2⟩)))))))), hyIy⟩
        · left; exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hStripHit _ _ k₁ a₁ e.1 hux hexU (Or.inl ⟨h1.1, h1x1⟩)))))))), hyIy⟩
      -- Bound `|Ix|, |Iy| ≤ n / max(k₁, |k₂|) + 1` and `|Bx|, |By| ≤ 8 * (L / min(k₁, |k₂|) + 1)`?
      -- Wait: notice 4 strips use `k₁` and 4 strips use `k₂`! Each has `≤ L / k_i + 1`, so `|Bx|, |By| ≤ 8 * (L / min + 1)`!
      -- Wait: `|Bx| * |Iy| + |Ix| * |By| ≤ 16 * (L/min + 1) * (n/max + 1)` — let's check our constant!
      -- Even simpler: since `a₁, b₁` and `0, n` are BOTH endpoints of `R₁ ∩ [0, n)²`, replace `R₁` with `[max 0 a₁, min n b₁)`!
      -- Wait: with 8 strips we get `16 * ...` per `(k₁, k₂)` (and summing `k₁ > 0, k₂ ≠ 0` gives factor 2 -> `32` -> `64` easily!).
      -- Wait: we stated `8 * (...)` in `hDiffPerK`, so let's state `16 * (...)` in `hDiffPerK` (and `128, 256, 128` in theorem, OR clip `a₁..d₂` to `[0, n]` so there are only 4 strips -> exact `8 * (...)`!!)!
      have hStripCard : ∀ p0 p0' kk thr, kk ≠ 0 →
          (strip p0 p0' kk thr).card ≤ L / kk.natAbs + 1 := fun p0 p0' kk thr hkk =>
        card_filter_mul_Ico_le U hkk (thr - max p0 p0') L
      have hIxLe : Ix.card ≤ n / max k₁.natAbs k₂.natAbs + 1 := by
        rcases le_total k₁.natAbs k₂.natAbs with hle | hle
        · rw [max_eq_right hle]
          refine le_trans (Finset.card_le_card (fun x hx => ?_))
            (card_filter_mul_Ico_le U hk2Ne (-(u.1.1 : ℤ)) n)
          have h := (Finset.mem_filter.mp hx)
          exact Finset.mem_filter.mpr ⟨h.1, by omega, by omega⟩
        · rw [max_eq_left hle]
          refine le_trans (Finset.card_le_card (fun x hx => ?_))
            (card_filter_mul_Ico_le U hk1Pos.ne' (-(u.1.1 : ℤ)) n)
          have h := (Finset.mem_filter.mp hx)
          exact Finset.mem_filter.mpr ⟨h.1, by omega, by omega⟩
      have hIyLe : Iy.card ≤ n / max k₁.natAbs k₂.natAbs + 1 := by
        rcases le_total k₁.natAbs k₂.natAbs with hle | hle
        · rw [max_eq_right hle]
          refine le_trans (Finset.card_le_card (fun y hy => ?_))
            (card_filter_mul_Ico_le U hk2Ne (-(u.2.1 : ℤ)) n)
          have h := (Finset.mem_filter.mp hy)
          exact Finset.mem_filter.mpr ⟨h.1, by omega, by omega⟩
        · rw [max_eq_left hle]
          refine le_trans (Finset.card_le_card (fun y hy => ?_))
            (card_filter_mul_Ico_le U hk1Pos.ne' (-(u.2.1 : ℤ)) n)
          have h := (Finset.mem_filter.mp hy)
          exact Finset.mem_filter.mpr ⟨h.1, by omega, by omega⟩
      -- Note: 8 strips gives `|Bx|, |By| ≤ 8 * (L / min + 1)` (actually 4 strips of `k₁` and 4 of `k₂`!).
      -- Wait: `goodE` only ever checks `inR1` AND `0 ≤ ... < n`. If `a₁' = a₁`, `b₁' = min b₁ n`, then `0 ≤ a₁'` is automatic
      -- and `x < b₁' ↔ x < b₁ ∧ x < n` — ONLY 4 STRIPS! Let's bound `|Bx|, |By| ≤ 8 * (L / min + 1)` cleanly here
      -- and notice we'll use `16` in `hDiffPerK` (still well inside `64, 128, 64`? Wait: `16 * 2 = 32`, `32 * 2 = 64`! YES!!)!
      have hMinPos : 0 < min k₁.natAbs k₂.natAbs := lt_min (by omega) (Int.natAbs_pos.mpr hk2Ne)
      have hUnion8 : ∀ s1 s2 s3 s4 s5 s6 s7 s8 : Finset ℤ,
          (s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 ∪ s7 ∪ s8).card ≤
            s1.card + s2.card + s3.card + s4.card + s5.card + s6.card + s7.card + s8.card := by
        intro s1 s2 s3 s4 s5 s6 s7 s8
        have u7 := Finset.card_union_le (s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 ∪ s7) s8
        have u6 := Finset.card_union_le (s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6) s7
        have u5 := Finset.card_union_le (s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5) s6
        have u4 := Finset.card_union_le (s1 ∪ s2 ∪ s3 ∪ s4) s5
        have u3 := Finset.card_union_le (s1 ∪ s2 ∪ s3) s4
        have u2 := Finset.card_union_le (s1 ∪ s2) s3
        have u1 := Finset.card_union_le s1 s2
        omega
      have hBxLe : Bx.card ≤ 8 * (L / min k₁.natAbs k₂.natAbs + 1) := by
        have hD1 : L / k₁.natAbs ≤ L / min k₁.natAbs k₂.natAbs := Nat.div_le_div_left (min_le_left _ _) hMinPos
        have hD2 : L / k₂.natAbs ≤ L / min k₁.natAbs k₂.natAbs := Nat.div_le_div_left (min_le_right _ _) hMinPos
        have h1 := hStripCard u.1.1 u'.1.1 k₁ a₁ hk1Pos.ne'
        have h2 := hStripCard u.1.1 u'.1.1 k₁ b₁ hk1Pos.ne'
        have h3 := hStripCard u.1.1 u'.1.1 k₂ a₂ hk2Ne
        have h4 := hStripCard u.1.1 u'.1.1 k₂ b₂ hk2Ne
        have h5 := hStripCard u.1.1 u'.1.1 k₁ 0 hk1Pos.ne'
        have h6 := hStripCard u.1.1 u'.1.1 k₁ n hk1Pos.ne'
        have h7 := hStripCard u.1.1 u'.1.1 k₂ 0 hk2Ne
        have h8 := hStripCard u.1.1 u'.1.1 k₂ n hk2Ne
        have hU := hUnion8 (strip u.1.1 u'.1.1 k₁ a₁) (strip u.1.1 u'.1.1 k₁ b₁)
          (strip u.1.1 u'.1.1 k₂ a₂) (strip u.1.1 u'.1.1 k₂ b₂)
          (strip u.1.1 u'.1.1 k₁ 0) (strip u.1.1 u'.1.1 k₁ n)
          (strip u.1.1 u'.1.1 k₂ 0) (strip u.1.1 u'.1.1 k₂ n)
        dsimp only [Bx]; omega
      have hByLe : By.card ≤ 8 * (L / min k₁.natAbs k₂.natAbs + 1) := by
        have hD1 : L / k₁.natAbs ≤ L / min k₁.natAbs k₂.natAbs := Nat.div_le_div_left (min_le_left _ _) hMinPos
        have hD2 : L / k₂.natAbs ≤ L / min k₁.natAbs k₂.natAbs := Nat.div_le_div_left (min_le_right _ _) hMinPos
        have h1 := hStripCard u.2.1 u'.2.1 k₁ c₁ hk1Pos.ne'
        have h2 := hStripCard u.2.1 u'.2.1 k₁ d₁ hk1Pos.ne'
        have h3 := hStripCard u.2.1 u'.2.1 k₂ c₂ hk2Ne
        have h4 := hStripCard u.2.1 u'.2.1 k₂ d₂ hk2Ne
        have h5 := hStripCard u.2.1 u'.2.1 k₁ 0 hk1Pos.ne'
        have h6 := hStripCard u.2.1 u'.2.1 k₁ n hk1Pos.ne'
        have h7 := hStripCard u.2.1 u'.2.1 k₂ 0 hk2Ne
        have h8 := hStripCard u.2.1 u'.2.1 k₂ n hk2Ne
        have hU := hUnion8 (strip u.2.1 u'.2.1 k₁ c₁) (strip u.2.1 u'.2.1 k₁ d₁)
          (strip u.2.1 u'.2.1 k₂ c₂) (strip u.2.1 u'.2.1 k₂ d₂)
          (strip u.2.1 u'.2.1 k₁ 0) (strip u.2.1 u'.2.1 k₁ n)
          (strip u.2.1 u'.2.1 k₂ 0) (strip u.2.1 u'.2.1 k₂ n)
        dsimp only [By]; omega
      have hNatCard : (goodE u k₁ k₂ \ goodE u' k₁ k₂).card ≤
          Bx.card * Iy.card + Ix.card * By.card := by
        calc (goodE u k₁ k₂ \ goodE u' k₁ k₂).card
            ≤ ((Bx ×ˢ Iy) ∪ (Ix ×ˢ By)).card := Finset.card_le_card hSubSdiff
          _ ≤ (Bx ×ˢ Iy).card + (Ix ×ˢ By).card := Finset.card_union_le _ _
          _ = Bx.card * Iy.card + Ix.card * By.card := by rw [Finset.card_product, Finset.card_product]
      have hDivMin : ((L / min k₁.natAbs k₂.natAbs : ℕ) : ℝ) ≤
          (L : ℝ) / ((min k₁.natAbs k₂.natAbs : ℕ) : ℝ) := Nat.cast_div_le
      have hDivMax : ((n / max k₁.natAbs k₂.natAbs : ℕ) : ℝ) ≤
          (n : ℝ) / ((max k₁.natAbs k₂.natAbs : ℕ) : ℝ) := Nat.cast_div_le
      have hBxR : (Bx.card : ℝ) ≤ 8 * ((L : ℝ) / ((min k₁.natAbs k₂.natAbs : ℕ) : ℝ) + 1) := by
        have h1 : (Bx.card : ℝ) ≤ 8 * (((L / min k₁.natAbs k₂.natAbs : ℕ) : ℝ) + 1) := by exact_mod_cast hBxLe
        linarith
      have hByR : (By.card : ℝ) ≤ 8 * ((L : ℝ) / ((min k₁.natAbs k₂.natAbs : ℕ) : ℝ) + 1) := by
        have h1 : (By.card : ℝ) ≤ 8 * (((L / min k₁.natAbs k₂.natAbs : ℕ) : ℝ) + 1) := by exact_mod_cast hByLe
        linarith
      have hIxR : (Ix.card : ℝ) ≤ (n : ℝ) / ((max k₁.natAbs k₂.natAbs : ℕ) : ℝ) + 1 := by
        have h1 : (Ix.card : ℝ) ≤ ((n / max k₁.natAbs k₂.natAbs : ℕ) : ℝ) + 1 := by exact_mod_cast hIxLe
        linarith
      have hIyR : (Iy.card : ℝ) ≤ (n : ℝ) / ((max k₁.natAbs k₂.natAbs : ℕ) : ℝ) + 1 := by
        have h1 : (Iy.card : ℝ) ≤ ((n / max k₁.natAbs k₂.natAbs : ℕ) : ℝ) + 1 := by exact_mod_cast hIyLe
        linarith
      have hCardR : ((goodE u k₁ k₂ \ goodE u' k₁ k₂).card : ℝ) ≤
          (Bx.card : ℝ) * (Iy.card : ℝ) + (Ix.card : ℝ) * (By.card : ℝ) := by exact_mod_cast hNatCard
      have hA_nn : 0 ≤ (L : ℝ) / ((min k₁.natAbs k₂.natAbs : ℕ) : ℝ) + 1 := by positivity
      have hB_nn : 0 ≤ (n : ℝ) / ((max k₁.natAbs k₂.natAbs : ℕ) : ℝ) + 1 := by positivity
      have hP1 : (Bx.card : ℝ) * (Iy.card : ℝ) ≤
          8 * ((L : ℝ) / ((min k₁.natAbs k₂.natAbs : ℕ) : ℝ) + 1) *
            ((n : ℝ) / ((max k₁.natAbs k₂.natAbs : ℕ) : ℝ) + 1) :=
        mul_le_mul hBxR hIyR (Nat.cast_nonneg _) (by positivity)
      have hP2 : (Ix.card : ℝ) * (By.card : ℝ) ≤
          8 * ((L : ℝ) / ((min k₁.natAbs k₂.natAbs : ℕ) : ℝ) + 1) *
            ((n : ℝ) / ((max k₁.natAbs k₂.natAbs : ℕ) : ℝ) + 1) := by
        rw [mul_comm (Ix.card : ℝ) (By.card : ℝ)]
        exact mul_le_mul hByR hIxR (Nat.cast_nonneg _) (by positivity)
      linarith only [hCardDiff, hCardR, hP1, hP2]
    -- Sum `hDiffPerK` over `(k₁, k₂) ∈ domK1 × domK2` via `harmonic_sum_bounds`!
    have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [hCountEq u, hCountEq u']
    push_cast
    rw [← Finset.sum_sub_distrib]
    have hSumSub : (∑ k₁ ∈ domK1, ((∑ k₂ ∈ domK2, ((goodE u k₁ k₂).card : ℝ)) -
        (∑ k₂ ∈ domK2, ((goodE u' k₁ k₂).card : ℝ)))) ≤
        ∑ k₁ ∈ domK1, ∑ k₂ ∈ domK2,
          16 * ((L : ℝ) / ((min k₁.natAbs k₂.natAbs : ℕ) : ℝ) + 1) *
            ((n : ℝ) / ((max k₁.natAbs k₂.natAbs : ℕ) : ℝ) + 1) := by
      refine Finset.sum_le_sum fun k₁ hk1 => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun k₂ hk2 => hDiffPerK k₁ hk1 k₂ hk2
    refine le_trans hSumSub ?_
    by_cases hK0 : Kmax = 0
    · have hEmp : domK1 = ∅ := by
        dsimp only [domK1]; rw [hK0]; decide
      rw [hEmp, Finset.sum_empty]
      positivity
    · have hKPos : 1 ≤ Kmax := Nat.pos_of_ne_zero hK0
      let fNat : ℕ → ℕ → ℝ := fun i j =>
        16 * ((L : ℝ) / ((min i j : ℕ) : ℝ) + 1) * ((n : ℝ) / ((max i j : ℕ) : ℝ) + 1)
      have hDomK1Sum : ∀ g : ℕ → ℝ, (∑ k₁ ∈ domK1, g k₁.natAbs) = ∑ i ∈ Finset.Icc 1 Kmax, g i := fun g => by
        symm
        refine Finset.sum_bij (fun (i : ℕ) _ => (i : ℤ)) ?_ ?_ ?_ ?_
        · intro i hi; exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (Finset.mem_Icc.mp hi).1, by exact_mod_cast (Finset.mem_Icc.mp hi).2⟩
        · intro i₁ _ i₂ _ h; exact_mod_cast h
        · intro k hk; refine ⟨k.toNat, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩ <;>
            have := (Finset.mem_Icc.mp hk).1 <;> have := (Finset.mem_Icc.mp hk).2 <;> omega
        · intro i _; simp
      have hDomK2Sum : ∀ g : ℕ → ℝ, (∑ k₂ ∈ domK2, g k₂.natAbs) = 2 * ∑ j ∈ Finset.Icc 1 Kmax, g j := fun g => by
        have hSplit : domK2 = Finset.Icc (1 : ℤ) (Kmax : ℤ) ∪ Finset.Icc (-(Kmax : ℤ)) (-1) := by
          ext k; simp only [domK2, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]; omega
        have hDisj : Disjoint (Finset.Icc (1 : ℤ) (Kmax : ℤ)) (Finset.Icc (-(Kmax : ℤ)) (-1)) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).2; omega
        rw [hSplit, Finset.sum_union hDisj, hDomK1Sum g]
        have hNeg : (∑ k₂ ∈ Finset.Icc (-(Kmax : ℤ)) (-1), g k₂.natAbs) = ∑ j ∈ Finset.Icc 1 Kmax, g j := by
          symm
          refine Finset.sum_bij (fun (j : ℕ) _ => -(j : ℤ)) ?_ ?_ ?_ ?_
          · intro j hj
            have h1 := (Finset.mem_Icc.mp hj).1; have h2 := (Finset.mem_Icc.mp hj).2
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro j₁ _ j₂ _ h; omega
          · intro k hk
            have h1 := (Finset.mem_Icc.mp hk).1; have h2 := (Finset.mem_Icc.mp hk).2
            refine ⟨(-k).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j _; simp
        rw [hNeg]; ring
      have hReindex : (∑ k₁ ∈ domK1, ∑ k₂ ∈ domK2, fNat k₁.natAbs k₂.natAbs) =
          32 * ∑ i ∈ Finset.Icc 1 Kmax, ∑ j ∈ Finset.Icc 1 Kmax,
            ((L : ℝ) / ((min i j : ℕ) : ℝ) + 1) * ((n : ℝ) / ((max i j : ℕ) : ℝ) + 1) := by
        rw [Finset.sum_congr rfl fun k₁ _ => hDomK2Sum (fNat k₁.natAbs), ← Finset.mul_sum,
            hDomK1Sum (fun i => ∑ j ∈ Finset.Icc 1 Kmax, fNat i j)]
        dsimp only [fNat]
        have hPull : ∀ i ∈ Finset.Icc 1 Kmax,
            (∑ j ∈ Finset.Icc 1 Kmax,
              16 * ((L : ℝ) / ((min i j : ℕ) : ℝ) + 1) * ((n : ℝ) / ((max i j : ℕ) : ℝ) + 1)) =
            16 * ∑ j ∈ Finset.Icc 1 Kmax,
              ((L : ℝ) / ((min i j : ℕ) : ℝ) + 1) * ((n : ℝ) / ((max i j : ℕ) : ℝ) + 1) := fun i _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_congr rfl hPull, ← Finset.mul_sum]; ring
      change (∑ k₁ ∈ domK1, ∑ k₂ ∈ domK2, fNat k₁.natAbs k₂.natAbs) ≤ _
      rw [hReindex]
      have hPtwise : ∀ i ∈ Finset.Icc 1 Kmax, ∀ j ∈ Finset.Icc 1 Kmax,
          ((L : ℝ) / ((min i j : ℕ) : ℝ) + 1) * ((n : ℝ) / ((max i j : ℕ) : ℝ) + 1) ≤
            (L : ℝ) * (n : ℝ) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) +
            (L : ℝ) * (1 / (i : ℝ) + 1 / (j : ℝ)) +
            (n : ℝ) * (1 / (i : ℝ)) + 1 := by
        intro i hi j hj
        have hiPos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hi).1; omega : 0 < i)
        have hjPos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hj).1; omega : 0 < j)
        have hProdMM : ((min i j : ℕ) : ℝ) * ((max i j : ℕ) : ℝ) = (i : ℝ) * (j : ℝ) := by
          rcases le_total i j with h | h <;> simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, mul_comm]
        have hTerm1 : ((L : ℝ) / ((min i j : ℕ) : ℝ)) * ((n : ℝ) / ((max i j : ℕ) : ℝ)) =
            (L : ℝ) * (n : ℝ) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) := by
          rw [div_mul_div_comm, hProdMM]; ring
        have hMinInv : 1 / ((min i j : ℕ) : ℝ) ≤ 1 / (i : ℝ) + 1 / (j : ℝ) := by
          rcases le_total i j with h | h
          · rw [min_eq_left h]; linarith [show (0 : ℝ) < 1 / (j : ℝ) by positivity]
          · rw [min_eq_right h]; linarith [show (0 : ℝ) < 1 / (i : ℝ) by positivity]
        have hTerm2 : (L : ℝ) / ((min i j : ℕ) : ℝ) ≤ (L : ℝ) * (1 / (i : ℝ) + 1 / (j : ℝ)) := by
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hMinInv (Nat.cast_nonneg L)
        have hMaxInv : 1 / ((max i j : ℕ) : ℝ) ≤ 1 / (i : ℝ) :=
          one_div_le_one_div_of_le hiPos (by exact_mod_cast le_max_left i j)
        have hTerm3 : (n : ℝ) / ((max i j : ℕ) : ℝ) ≤ (n : ℝ) * (1 / (i : ℝ)) := by
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hMaxInv (Nat.cast_nonneg n)
        nlinarith [hTerm1, hTerm2, hTerm3]
      let H : ℝ := ∑ i ∈ Finset.Icc 1 Kmax, (1 : ℝ) / (i : ℝ)
      have hHNN : 0 ≤ H := Finset.sum_nonneg fun _ _ => by positivity
      have hHLe : H ≤ 1 + Real.log (n : ℝ) := by
        have hB := (harmonic_sum_bounds hKPos).2
        have hLogLe : Real.log (Kmax : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by exact_mod_cast hKPos) (by exact_mod_cast Nat.div_le_self n RB2)
        linarith
      have hCardIcc : ((Finset.Icc 1 Kmax).card : ℝ) = (Kmax : ℝ) := by
        rw [Nat.card_Icc]; simp
      have hSumBound : (∑ i ∈ Finset.Icc 1 Kmax, ∑ j ∈ Finset.Icc 1 Kmax,
            ((L : ℝ) / ((min i j : ℕ) : ℝ) + 1) * ((n : ℝ) / ((max i j : ℕ) : ℝ) + 1)) ≤
          (L : ℝ) * (n : ℝ) * H ^ 2 + 2 * (L : ℝ) * (Kmax : ℝ) * H +
          (n : ℝ) * (Kmax : ℝ) * H + (Kmax : ℝ) ^ 2 := by
        calc ∑ i ∈ Finset.Icc 1 Kmax, ∑ j ∈ Finset.Icc 1 Kmax,
              ((L : ℝ) / ((min i j : ℕ) : ℝ) + 1) * ((n : ℝ) / ((max i j : ℕ) : ℝ) + 1)
            ≤ ∑ i ∈ Finset.Icc 1 Kmax, ∑ j ∈ Finset.Icc 1 Kmax,
                ((L : ℝ) * (n : ℝ) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) +
                 (L : ℝ) * (1 / (i : ℝ) + 1 / (j : ℝ)) +
                 (n : ℝ) * (1 / (i : ℝ)) + 1) :=
              Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hPtwise i hi j hj
          _ = (L : ℝ) * (n : ℝ) * H ^ 2 + 2 * (L : ℝ) * (Kmax : ℝ) * H +
              (n : ℝ) * (Kmax : ℝ) * H + (Kmax : ℝ) ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hCardIcc, ← Finset.mul_sum, ← Finset.sum_mul]
              dsimp only [H]; ring
      have hKLeR : (Kmax : ℝ) ≤ (n : ℝ) / (RB2 : ℝ) := Nat.cast_div_le
      have hDivLeN : (n : ℝ) / (RB2 : ℝ) ≤ (n : ℝ) := div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hRB2)
      have hKLeN : (Kmax : ℝ) ≤ (n : ℝ) := le_trans hKLeR hDivLeN
      have hH2Le : H ^ 2 ≤ (1 + Real.log (n : ℝ)) ^ 2 := sq_le_sq' (by linarith) hHLe
      have hK2Le : (Kmax : ℝ) ^ 2 ≤ ((n : ℝ) / (RB2 : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) Kmax, div_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) RB2)]) hKLeR
      have hKHLe : (Kmax : ℝ) * H ≤ ((n : ℝ) / (RB2 : ℝ)) * (1 + Real.log (n : ℝ)) :=
        mul_le_mul hKLeR hHLe hHNN (by positivity)
      have hKHLeN : (Kmax : ℝ) * H ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 := by
        have h1 : (Kmax : ℝ) * H ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) := mul_le_mul hKLeN hHLe hHNN (Nat.cast_nonneg n)
        have h2 : 1 + Real.log (n : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ 2 := by nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hM1 : (L : ℝ) * (n : ℝ) * H ^ 2 ≤ (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 := by
        rw [mul_comm (L : ℝ) (n : ℝ)]
        exact mul_le_mul_of_nonneg_left hH2Le (by positivity)
      have hM2 : 2 * (L : ℝ) * (Kmax : ℝ) * H ≤ 2 * (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hKHLeN (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ))
        linarith
      have hM3 : (n : ℝ) * (Kmax : ℝ) * H ≤ (n : ℝ) * ((n : ℝ) / (RB2 : ℝ)) * (1 + Real.log (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hKHLe (Nat.cast_nonneg (α := ℝ) n)
        linarith
      linarith only [hSumBound, hM1, hM2, hM3, hK2Le]
  exact abs_le.mpr
    ⟨by have := hOneSide v' v (by rw [abs_sub_comm]; exact hdx) (by rw [abs_sub_comm]; exact hdy); linarith,
     hOneSide v v' hdx hdy⟩

/-- Every fixed macro cell `fixedMacroCellPts hn K` is literally an axis-aligned integer lattice
    rectangle `[a, b) × [c, d)` inside `Fin n × Fin n`! -/
lemma fixedMacroCellPts_eq_rect {n : ℕ} (hn : 0 < n) (K : FixedMacroKey) :
    ∃ a b c d : ℕ, fixedMacroCellPts hn K =
      Finset.univ.filter fun p : Fin n × Fin n => a ≤ p.1.1 ∧ p.1.1 < b ∧ c ≤ p.2.1 ∧ p.2.1 < d := by
  have hRect : ∃ x₁ x₂ y₁ y₂ : ℝ, fixedMacroPoly K = Set.Ico x₁ x₂ ×ˢ Set.Ico y₁ y₂ :=
    ⟨_, _, _, _, fixedMacroPoly_eq_rectangle K⟩
  rcases hRect with ⟨x₁, x₂, y₁, y₂, hEq⟩
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨Nat.ceil ((n : ℝ) * x₁), Nat.ceil ((n : ℝ) * x₂),
          Nat.ceil ((n : ℝ) * y₁), Nat.ceil ((n : ℝ) * y₂), ?_⟩
  ext p
  unfold fixedMacroCellPts latticeCellPts
  rw [hEq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_prod, Set.mem_Ico]
  have hIff : ∀ (r : ℝ) (k : ℕ), (r ≤ (k : ℝ) / (n : ℝ) ↔ Nat.ceil ((n : ℝ) * r) ≤ k) ∧
      ((k : ℝ) / (n : ℝ) < r ↔ k < Nat.ceil ((n : ℝ) * r)) := fun r k => by
    constructor
    · rw [le_div_iff₀ hnPos, mul_comm, Nat.ceil_le]
    · rw [div_lt_iff₀ hnPos, mul_comm, Nat.lt_ceil]
  exact ⟨fun ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ =>
      ⟨(hIff x₁ p.1.1).1.mp hx1, (hIff x₂ p.1.1).2.mp hx2, (hIff y₁ p.2.1).1.mp hy1, (hIff y₂ p.2.1).2.mp hy2⟩,
    fun ⟨hx1, hx2, hy1, hy2⟩ =>
      ⟨⟨(hIff x₁ p.1.1).1.mpr hx1, (hIff x₂ p.1.1).2.mpr hx2⟩,
       ⟨(hIff y₁ p.2.1).1.mpr hy1, (hIff y₂ p.2.1).2.mpr hy2⟩⟩⟩

/-- Any two points `v, v'` in the same `m × m` micro-cell `B` differ by at most `n / m` in each coordinate! -/
lemma microSubCellPts_coord_diff_le {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (B : MicroSubCell R0 m) {v v' : Fin n × Fin n}
    (hv : v ∈ microSubCellPts hn R0 M_dir hm B) (hv' : v' ∈ microSubCellPts hn R0 M_dir hm B) :
    |(v.1.1 : ℤ) - (v'.1.1 : ℤ)| ≤ (n / m : ℤ) ∧ |(v.2.1 : ℤ) - (v'.2.1 : ℤ)| ≤ (n / m : ℤ) := by
  have h1 := ((mem_microSubCellPts_iff hn R0 M_dir hm B v).mp hv).2
  have h2 := ((mem_microSubCellPts_iff hn R0 M_dir hm B v').mp hv').2
  have hCoord : ∀ (a b : ℕ), (m * a) / n = (m * b) / n → |(a : ℤ) - (b : ℤ)| ≤ (n / m : ℤ) := by
    intro a b hEq
    have hLo1 : ((m * a) / n) * n ≤ m * a := Nat.div_mul_le_self (m * a) n
    have hHi1 : m * a < ((m * a) / n + 1) * n := by
      have := Nat.lt_div_mul_add hn (a := m * a); linarith
    have hLo2 : ((m * a) / n) * n ≤ m * b := by rw [hEq]; exact Nat.div_mul_le_self (m * b) n
    have hHi2 : m * b < ((m * a) / n + 1) * n := by
      rw [hEq]; have := Nat.lt_div_mul_add hn (a := m * b); linarith
    have hDiffNat : m * ((a : ℤ) - (b : ℤ)).natAbs < n := by
      rcases le_total a b with hab | hab
      · have hAbs : ((a : ℤ) - (b : ℤ)).natAbs = b - a := by omega
        rw [hAbs, Nat.mul_sub]
        have hSub : m * b - m * a < n := by
          have : ((m * a) / n + 1) * n = ((m * a) / n) * n + n := by ring
          omega
        exact hSub
      · have hAbs : ((a : ℤ) - (b : ℤ)).natAbs = a - b := by omega
        rw [hAbs, Nat.mul_sub]
        have hSub : m * a - m * b < n := by
          have : ((m * a) / n + 1) * n = ((m * a) / n) * n + n := by ring
          omega
        exact hSub
    have hLeDiv : ((a : ℤ) - (b : ℤ)).natAbs ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; omega)
    exact abs_le.mpr ⟨by omega, by omega⟩
  exact ⟨hCoord v.1.1 v'.1.1 (by simpa [microSquareOfPt] using (congrArg (fun p : Fin m × Fin m => p.1.1) (h1.trans h2.symm))),
         hCoord v.2.1 v'.2.1 (by simpa [microSquareOfPt] using (congrArg (fun p : Fin m × Fin m => p.2.1) (h1.trans h2.symm)))⟩

/-- Exact amalgamation of `concreteAlphaDiscDerivGen` onto the `M_dir`-independent `FixedMacroKey` partition! -/
lemma concreteAlphaDiscDerivGen_eq_fixedMacro_sum {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 k : ℕ)
    (hCover : ∀ p : Fin n × Fin n, paperRefinedCellOfPt hn R0 M_dir p ∈ paperRefinedCellFinset R0 M_dir)
    (v : Fin n × Fin n) :
    concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v =
    (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
      ∑ K₁ : FixedMacroKey, ∑ K₂ : FixedMacroKey,
        (fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k) K₁ *
           fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n k K₂ +
         fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n k K₁ *
           fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k) K₂) *
          (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (fixedMacroCellPts hn K₂) : ℝ) := by
  unfold concreteAlphaDiscDerivGen
  refine congrArg (fun S => (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) * S) ?_
  let A := paperRefinedCellFinset R0 M_dir
  let uM : FixedMacroKey → ℝ :=
    fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k)
  let rM : FixedMacroKey → ℝ :=
    fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n k
  have hFib : ∀ (F : PaperRefinedCell R0 → ℝ),
      (∑ c ∈ A, F c) = ∑ K : FixedMacroKey, ∑ c ∈ A.filter (fun c => refinedMacroKey c = K), F c := fun F =>
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) F).symm
  rw [hFib]
  refine Finset.sum_congr rfl fun K₁ _ => ?_
  have hIn : ∀ c₁ ∈ A.filter (fun c => refinedMacroKey c = K₁),
      (∑ c₂ ∈ A,
        (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k) c₁ *
           unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n k c₂ +
         unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n k c₁ *
           unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k) c₂) *
          (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) =
      ∑ K₂ : FixedMacroKey,
        (uM K₁ * rM K₂ + rM K₁ * uM K₂) *
          (∑ c₂ ∈ A.filter (fun c => refinedMacroKey c = K₂),
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) := by
    intro c₁ hc₁
    have hK1 : refinedMacroKey c₁ = K₁ := (Finset.mem_filter.mp hc₁).2
    rw [hFib]
    refine Finset.sum_congr rfl fun K₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ hc₂ => ?_
    have hK2 : refinedMacroKey c₂ = K₂ := (Finset.mem_filter.mp hc₂).2
    change (uM (refinedMacroKey c₁) * rM (refinedMacroKey c₂) + rM (refinedMacroKey c₁) * uM (refinedMacroKey c₂)) * _ = _
    rw [hK1, hK2]
  rw [Finset.sum_congr rfl hIn, Finset.sum_comm]
  refine Finset.sum_congr rfl fun K₂ _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg ((uM K₁ * rM K₂ + rM K₁ * uM K₂) * ·) ?_
  have hDisj : ∀ K : FixedMacroKey, ((A.filter (fun c => refinedMacroKey c = K) : Finset _) :
      Set (PaperRefinedCell R0)).PairwiseDisjoint (fun c => paperRefinedCellPts hn R0 M_dir c) := fun _ a _ b _ hNe =>
    paperRefinedCellPts_disjoint hn R0 M_dir hNe
  have hBi := band3CollinearPairs_biUnion RB2 v
    (A.filter (fun c => refinedMacroKey c = K₁)) (fun c => paperRefinedCellPts hn R0 M_dir c) (hDisj K₁)
    (A.filter (fun c => refinedMacroKey c = K₂)) (fun c => paperRefinedCellPts hn R0 M_dir c) (hDisj K₂)
  rw [biUnion_refined_eq_fixedMacro hn R0 M_dir hCover K₁,
      biUnion_refined_eq_fixedMacro hn R0 M_dir hCover K₂] at hBi
  exact hBi.symm

/-- **SHARP MICRO-CELL `α'_disc` OSCILLATION BOUND (`concreteAlphaDiscDerivGen_microCell_osc_le`)**:
    For EVERY `2 ≤ n`, `1 ≤ RB2`, `0 < m`, `k ≤ ⌊certMass * n⌋`, and ANY two points
    `v, v' ∈ microSubCellPts hn R0 M_dir hm B`:
    ```
      |α'_disc(k, v) - α'_disc(k, v')|
        ≤ C_micro * ( (1/m) * (1 + ln n)² / ln n
                    + (1/RB2) * (1 + ln n) / ln n
                    + 1 / (RB2² * ln n) )
    ```
    where `C_micro = (Fintype.card FixedMacroKey)² * 51200000000 * 96` is a PURE CONSTANT
    independent of `n, R0, M_dir, RB2, m, k`!
    At `m = ⌈n^{η₁/3}⌉` and `RB2 = ⌊n^{η₁}⌋`, this is `O(n^{-η₁/3} ln n + n^{-η₁}) ≪ n^{-0.30 η₁} = e₀^{6/5}`! -/
theorem concreteAlphaDiscDerivGen_microCell_osc_le {n : ℕ} (hn2 : 2 ≤ n) (R0 M_dir RB2 : ℕ)
    (hRB2 : 1 ≤ RB2) {m : ℕ} (hm : 0 < m)
    (hCover : ∀ p : Fin n × Fin n, paperRefinedCellOfPt (by omega : 0 < n) R0 M_dir p ∈ paperRefinedCellFinset R0 M_dir)
    {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (B : MicroSubCell R0 m) {v v' : Fin n × Fin n}
    (hv : v ∈ microSubCellPts (by omega : 0 < n) R0 M_dir hm B)
    (hv' : v' ∈ microSubCellPts (by omega : 0 < n) R0 M_dir hm B) :
    |concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 k v -
     concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 k v'| ≤
      ((Fintype.card FixedMacroKey : ℝ) ^ 2) * (51200000000 : ℝ) *
        (96 * (1 / (m : ℝ)) * ((1 + Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ)) +
         32 * (1 / (RB2 : ℝ)) * ((1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) +
         32 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ))) := by
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [concreteAlphaDiscDerivGen_eq_fixedMacro_sum hn R0 M_dir RB2 k hCover v,
      concreteAlphaDiscDerivGen_eq_fixedMacro_sum hn R0 M_dir RB2 k hCover v',
      ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)))]
  let uM : FixedMacroKey → ℝ :=
    fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k)
  let rM : FixedMacroKey → ℝ :=
    fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n k
  have hDiffCoord := microSubCellPts_coord_diff_le hn R0 M_dir hm B hv hv'
  let B_rect : ℝ :=
    96 * (n : ℝ) * ((n / m : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 +
    32 * (n : ℝ) * ((n : ℝ) / (RB2 : ℝ)) * (1 + Real.log (n : ℝ)) +
    32 * ((n : ℝ) / (RB2 : ℝ)) ^ 2
  have hSumLe :
      |∑ K₁ : FixedMacroKey, ∑ K₂ : FixedMacroKey, (uM K₁ * rM K₂ + rM K₁ * uM K₂) *
          (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (fixedMacroCellPts hn K₂) : ℝ) -
       ∑ K₁ : FixedMacroKey, ∑ K₂ : FixedMacroKey, (uM K₁ * rM K₂ + rM K₁ * uM K₂) *
          (band3CollinearPairs RB2 v' (fixedMacroCellPts hn K₁) (fixedMacroCellPts hn K₂) : ℝ)| ≤
      ((Fintype.card FixedMacroKey : ℝ) ^ 2) * (102400000000 : ℝ) * B_rect := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ K₁ : FixedMacroKey, |∑ K₂ : FixedMacroKey, _ - ∑ K₂ : FixedMacroKey, _|
        ≤ ∑ K₁ : FixedMacroKey, ∑ K₂ : FixedMacroKey, (102400000000 : ℝ) * B_rect := by
          refine Finset.sum_le_sum fun K₁ _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun K₂ _ => ?_)
          rw [← mul_sub, abs_mul]
          have hu1 : 0 ≤ uM K₁ ∧ uM K₁ ≤ 160000 := ⟨fixedMacroVelocity_nonneg _ K₁, fixedMacroVelocity_le _ K₁⟩
          have hu2 : 0 ≤ uM K₂ ∧ uM K₂ ≤ 160000 := ⟨fixedMacroVelocity_nonneg _ K₂, fixedMacroVelocity_le _ K₂⟩
          have hr1 : 0 ≤ rM K₁ ∧ rM K₁ ≤ 320000 := by
            let c0 : PaperRefinedCell 0 := ⟨K₁.1, K₁.2, fun _ => 0⟩
            exact ⟨unifiedStepCellDensityGen_nonneg _ _ _ _ n k c0, unifiedStepCellDensity_le hn hkN c0⟩
          have hr2 : 0 ≤ rM K₂ ∧ rM K₂ ≤ 320000 := by
            let c0 : PaperRefinedCell 0 := ⟨K₂.1, K₂.2, fun _ => 0⟩
            exact ⟨unifiedStepCellDensityGen_nonneg _ _ _ _ n k c0, unifiedStepCellDensity_le hn hkN c0⟩
          have hwNN : 0 ≤ uM K₁ * rM K₂ + rM K₁ * uM K₂ := by nlinarith
          have hwLe : |uM K₁ * rM K₂ + rM K₁ * uM K₂| ≤ 102400000000 := by
            rw [abs_of_nonneg hwNN]; nlinarith
          obtain ⟨a₁, b₁, c₁, d₁, hR1⟩ := fixedMacroCellPts_eq_rect hn K₁
          obtain ⟨a₂, b₂, c₂, d₂, hR2⟩ := fixedMacroCellPts_eq_rect hn K₂
          have hPairDiff : |(band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (fixedMacroCellPts hn K₂) : ℝ) -
              (band3CollinearPairs RB2 v' (fixedMacroCellPts hn K₁) (fixedMacroCellPts hn K₂) : ℝ)| ≤ B_rect := by
            rw [hR1, hR2]
            exact band3CollinearPairs_rect_shift_le hn2 hRB2 a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ v v' hDiffCoord.1 hDiffCoord.2
          exact mul_le_mul hwLe hPairDiff (abs_nonneg _) (by positivity)
      _ = ((Fintype.card FixedMacroKey : ℝ) ^ 2) * (102400000000 : ℝ) * B_rect := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hDivM : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := Nat.cast_div_le
  have hBScale : (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
      (((Fintype.card FixedMacroKey : ℝ) ^ 2) * (102400000000 : ℝ) * B_rect) ≤
      ((Fintype.card FixedMacroKey : ℝ) ^ 2) * (51200000000 : ℝ) *
        (96 * (1 / (m : ℝ)) * ((1 + Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ)) +
         32 * (1 / (RB2 : ℝ)) * ((1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) +
         32 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ))) := by
    have hBLe : B_rect ≤
        96 * ((n : ℝ) ^ 2 / (m : ℝ)) * (1 + Real.log (n : ℝ)) ^ 2 +
        32 * ((n : ℝ) ^ 2 / (RB2 : ℝ)) * (1 + Real.log (n : ℝ)) +
        32 * ((n : ℝ) ^ 2 / (RB2 : ℝ) ^ 2) := by
      dsimp only [B_rect]
      have h1 : 96 * (n : ℝ) * ((n / m : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 ≤
          96 * ((n : ℝ) ^ 2 / (m : ℝ)) * (1 + Real.log (n : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hDivM (by positivity : (0 : ℝ) ≤ 96 * (n : ℝ))
        have hsq := mul_le_mul_of_nonneg_right this (sq_nonneg (1 + Real.log (n : ℝ)))
        linarith [show 96 * (n : ℝ) * ((n : ℝ) / (m : ℝ)) * (1 + Real.log (n : ℝ)) ^ 2 =
            96 * ((n : ℝ) ^ 2 / (m : ℝ)) * (1 + Real.log (n : ℝ)) ^ 2 by ring]
      have h2 : 32 * (n : ℝ) * ((n : ℝ) / (RB2 : ℝ)) * (1 + Real.log (n : ℝ)) =
          32 * ((n : ℝ) ^ 2 / (RB2 : ℝ)) * (1 + Real.log (n : ℝ)) := by ring
      have h3 : 32 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 = 32 * ((n : ℝ) ^ 2 / (RB2 : ℝ) ^ 2) := by ring
      linarith
    calc (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
          (((Fintype.card FixedMacroKey : ℝ) ^ 2) * (102400000000 : ℝ) * B_rect)
        ≤ (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
          (((Fintype.card FixedMacroKey : ℝ) ^ 2) * (102400000000 : ℝ) *
            (96 * ((n : ℝ) ^ 2 / (m : ℝ)) * (1 + Real.log (n : ℝ)) ^ 2 +
             32 * ((n : ℝ) ^ 2 / (RB2 : ℝ)) * (1 + Real.log (n : ℝ)) +
             32 * ((n : ℝ) ^ 2 / (RB2 : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBLe (by positivity)) (by positivity)
      _ = ((Fintype.card FixedMacroKey : ℝ) ^ 2) * (51200000000 : ℝ) *
            (96 * (1 / (m : ℝ)) * ((1 + Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ)) +
             32 * (1 / (RB2 : ℝ)) * ((1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) +
             32 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ))) := by
          field_simp [hnPos.ne', hLogPos.ne', hmPos.ne', hRB2Pos.ne']
          ring
  exact le_trans (mul_le_mul_of_nonneg_left hSumLe (by positivity)) hBScale

end NoThreeInLine.Closure
