import NoThreeInLine.Continuum.TightestLeaf.Transpose
import NoThreeInLine.Continuum.TightestLeaf.Chunk0
import NoThreeInLine.Continuum.TightestLeaf.Chunk1
import NoThreeInLine.Continuum.TightestLeaf.Chunk2
import NoThreeInLine.Continuum.TightestLeaf.Chunk3
import NoThreeInLine.Continuum.TightestLeaf.Chunk4
import NoThreeInLine.Continuum.TightestLeaf.Chunk5
import NoThreeInLine.Continuum.TightestLeaf.Chunk6
import NoThreeInLine.Continuum.TightestLeaf.Chunk7
import NoThreeInLine.Continuum.TightestLeaf.Chunk8
import NoThreeInLine.Continuum.TightestLeaf.Chunk9
import NoThreeInLine.Continuum.TightestLeaf.Chunk10
import NoThreeInLine.Continuum.TightestLeaf.Chunk11
import NoThreeInLine.Continuum.TightestLeaf.Chunk12
import NoThreeInLine.Continuum.TightestLeaf.Chunk13
import NoThreeInLine.Continuum.TightestLeaf.Chunk14
import NoThreeInLine.Continuum.TightestLeaf.Chunk15
import NoThreeInLine.Continuum.TightestLeaf.Chunk16
import NoThreeInLine.Continuum.TightestLeaf.Chunk17
import NoThreeInLine.Continuum.TightestLeaf.Chunk18
import NoThreeInLine.Continuum.TightestLeaf.Chunk19
import NoThreeInLine.Continuum.TightestLeaf.Chunk20
import NoThreeInLine.Continuum.TightestLeaf.Chunk21
import NoThreeInLine.Continuum.TightestLeaf.Chunk22
import NoThreeInLine.Continuum.TightestLeaf.Chunk23
import NoThreeInLine.Continuum.TightestLeaf.Chunk24
import NoThreeInLine.Continuum.TightestLeaf.Chunk25
import NoThreeInLine.Continuum.TightestLeaf.Chunk26
import NoThreeInLine.Continuum.TightestLeaf.Chunk27
import NoThreeInLine.Continuum.TightestLeaf.Chunk28
import NoThreeInLine.Continuum.TightestLeaf.Chunk29
import NoThreeInLine.Continuum.TightestLeaf.Chunk30
import NoThreeInLine.Continuum.TightestLeaf.Chunk31
import NoThreeInLine.Continuum.Phase1Analytic
import NoThreeInLine.Continuum.CertM400PureDirCap
import NoThreeInLine.Continuum.CertM400Grid370StageLink
import NoThreeInLine.Continuum.CanonicalPhase2Grid
import NoThreeInLine.Closure.MainTheorem

/-!
# 100% Pure-Kernel Globally Tightest Leaf & Pure `AdmissibleContinuumSchedule` (ZERO `native_decide`)

**ZERO `native_decide`, ZERO `Lean.ofReduceBool`, ZERO `sorry`!**
Combines all 32 parallel pure-kernel slope chunks (`m = 0..1023`, `H + V = 1684412402000684`)
on the stage-370 grid `g370Tree` (`q = 2, nS = 1024`, dyadic subcell `(742, 729)`) and bridges
directly to real-analytic Radon subcriticality `alphaRho < 1 - certEps0`, constructing
**`certM400SchedulePure : AdmissibleContinuumSchedule`** with ZERO `native_decide` anywhere in its
entire transitive dependency cone!
-/

namespace NoThreeInLine.Continuum

open NoThreeInLine NoThreeInLineCert NoThreeInLine.Closure

noncomputable def rhoTildeStage370Tree (p : ℝ × ℝ) : ℝ :=
  ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * gridDensity 400 10000 g370Array p

/-- Canonical Phase-2 stage-370 continuum density built directly from `certStageGrid` and
    `certValGrid` (batches `1..371`), rather than an isolated grid literal. -/
noncomputable def rhoTildeStage370Actual (p : ℝ × ℝ) : ℝ :=
  ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
    gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid 370)) p

theorem stageCell_370_eq_stage370CellWeight {u v : ℕ} (hu : u < 400) (hv : v < 400) :
    CanonicalPhase2Grid.stageCell 370 u v = stage370CellWeight u v := by
  simp only [CanonicalPhase2Grid.stageCell, stage370CellWeight, hu, hv, and_self, ↓reduceIte]

/-- Pure-kernel source-link identity: `rhoTildeStage370Tree` (literal `g370Tree`) equals the
    actual batch-371 schedule density `rhoTildeStage370Actual` (from `certStageGrid`/`certValGrid`)
    at EVERY point `p ∈ ℝ²`! -/
theorem rhoTildeStage370Tree_eq_stage370Actual :
    rhoTildeStage370Tree = rhoTildeStage370Actual := by
  funext p
  unfold rhoTildeStage370Tree rhoTildeStage370Actual gridDensity
  by_cases h : 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1
  · rw [if_pos h, if_pos h]
    set u := Nat.floor (p.1 * ((400 : ℕ) : ℝ))
    set v := Nat.floor (p.2 * ((400 : ℕ) : ℝ))
    have hu : u < 400 :=
      (Nat.floor_lt (mul_nonneg h.1 (Nat.cast_nonneg 400))).mpr (by push_cast; linarith [h.2.1])
    have hv : v < 400 :=
      (Nat.floor_lt (mul_nonneg h.2.2.1 (Nat.cast_nonneg 400))).mpr (by push_cast; linarith [h.2.2.2])
    have hEntry : g370Array[u * 400 + v]! =
        (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid 370))[u * 400 + v]! := by
      unfold g370Array
      rw [gridTreeToArray_get g370Tree hu hv,
          gridTreeToArray_get (CanonicalPhase2Grid.stageGrid 370) hu hv,
          g370Tree_get_eq_stage370CellWeight u v hu hv,
          CanonicalPhase2Grid.stageGrid_get 370 u v (by omega) (by omega),
          stageCell_370_eq_stage370CellWeight hu hv]
    rw [hEntry]
  · rw [if_neg h, if_neg h]

private theorem slopeBinSumFast_H_1024_eq :
    slopeBinSumFast true g370Tree 10000 2 1024 742 729 10 0 = 1426884252299019 := by
  have hUnfold : ∀ (useP1 : Bool) (g : Vec8 (Vec8 ℕ)) (a b : ℕ),
      slopeBinSumFast useP1 g 10000 2 1024 a b 10 0 =
        ((((slopeBinSumFast useP1 g 10000 2 1024 a b 5 0 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 32) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 64 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 96)) +
          ((slopeBinSumFast useP1 g 10000 2 1024 a b 5 128 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 160) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 192 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 224))) +
         (((slopeBinSumFast useP1 g 10000 2 1024 a b 5 256 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 288) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 320 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 352)) +
          ((slopeBinSumFast useP1 g 10000 2 1024 a b 5 384 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 416) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 448 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 480)))) +
        ((((slopeBinSumFast useP1 g 10000 2 1024 a b 5 512 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 544) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 576 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 608)) +
          ((slopeBinSumFast useP1 g 10000 2 1024 a b 5 640 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 672) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 704 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 736))) +
         (((slopeBinSumFast useP1 g 10000 2 1024 a b 5 768 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 800) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 832 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 864)) +
          ((slopeBinSumFast useP1 g 10000 2 1024 a b 5 896 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 928) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 960 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 992)))) :=
    fun _ _ _ _ => rfl
  rw [hUnfold, g370_chunkH_0_eq, g370_chunkH_1_eq, g370_chunkH_2_eq, g370_chunkH_3_eq, g370_chunkH_4_eq, g370_chunkH_5_eq, g370_chunkH_6_eq, g370_chunkH_7_eq, g370_chunkH_8_eq, g370_chunkH_9_eq, g370_chunkH_10_eq, g370_chunkH_11_eq, g370_chunkH_12_eq, g370_chunkH_13_eq, g370_chunkH_14_eq, g370_chunkH_15_eq, g370_chunkH_16_eq, g370_chunkH_17_eq, g370_chunkH_18_eq, g370_chunkH_19_eq, g370_chunkH_20_eq, g370_chunkH_21_eq, g370_chunkH_22_eq, g370_chunkH_23_eq, g370_chunkH_24_eq, g370_chunkH_25_eq, g370_chunkH_26_eq, g370_chunkH_27_eq, g370_chunkH_28_eq, g370_chunkH_29_eq, g370_chunkH_30_eq, g370_chunkH_31_eq]

private theorem slopeBinSumFast_V_1024_eq :
    slopeBinSumFast false g370TreeT 10000 2 1024 729 742 10 0 = 257528149701665 := by
  have hUnfold : ∀ (useP1 : Bool) (g : Vec8 (Vec8 ℕ)) (a b : ℕ),
      slopeBinSumFast useP1 g 10000 2 1024 a b 10 0 =
        ((((slopeBinSumFast useP1 g 10000 2 1024 a b 5 0 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 32) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 64 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 96)) +
          ((slopeBinSumFast useP1 g 10000 2 1024 a b 5 128 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 160) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 192 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 224))) +
         (((slopeBinSumFast useP1 g 10000 2 1024 a b 5 256 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 288) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 320 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 352)) +
          ((slopeBinSumFast useP1 g 10000 2 1024 a b 5 384 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 416) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 448 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 480)))) +
        ((((slopeBinSumFast useP1 g 10000 2 1024 a b 5 512 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 544) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 576 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 608)) +
          ((slopeBinSumFast useP1 g 10000 2 1024 a b 5 640 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 672) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 704 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 736))) +
         (((slopeBinSumFast useP1 g 10000 2 1024 a b 5 768 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 800) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 832 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 864)) +
          ((slopeBinSumFast useP1 g 10000 2 1024 a b 5 896 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 928) +
           (slopeBinSumFast useP1 g 10000 2 1024 a b 5 960 + slopeBinSumFast useP1 g 10000 2 1024 a b 5 992)))) :=
    fun _ _ _ _ => rfl
  rw [hUnfold, g370_chunkV_0_eq, g370_chunkV_1_eq, g370_chunkV_2_eq, g370_chunkV_3_eq, g370_chunkV_4_eq, g370_chunkV_5_eq, g370_chunkV_6_eq, g370_chunkV_7_eq, g370_chunkV_8_eq, g370_chunkV_9_eq, g370_chunkV_10_eq, g370_chunkV_11_eq, g370_chunkV_12_eq, g370_chunkV_13_eq, g370_chunkV_14_eq, g370_chunkV_15_eq, g370_chunkV_16_eq, g370_chunkV_17_eq, g370_chunkV_18_eq, g370_chunkV_19_eq, g370_chunkV_20_eq, g370_chunkV_21_eq, g370_chunkV_22_eq, g370_chunkV_23_eq, g370_chunkV_24_eq, g370_chunkV_25_eq, g370_chunkV_26_eq, g370_chunkV_27_eq, g370_chunkV_28_eq, g370_chunkV_29_eq, g370_chunkV_30_eq, g370_chunkV_31_eq]

/-- **Globally Tightest Quadtree Leaf — 100% PURE KERNEL (ZERO `native_decide`, ZERO `Lean.ofReduceBool`)!** -/
theorem certM400_tightest_leaf_subcritical_pure :
    ∀ {x y : ℝ}, InRealDyadicBox 400 2 742 729 x y →
      alphaRho rhoTildeStage370Tree x y < 1 - certEps0 := by
  intro x y hBox
  have hSum : slopeBinSumFast true g370Tree 10000 2 1024 742 729 10 0 +
      slopeBinSumFast false g370TreeT 10000 2 1024 729 742 10 0 ≤ 1684412402000684 := by
    rw [slopeBinSumFast_H_1024_eq, slopeBinSumFast_V_1024_eq]
  exact alphaRho_scaled_lt_one_sub_certEps0_of_fastLeaf
    g370Tree g370TreeT g370Tree_hasDepth2 g370TreeT_hasDepth2
    g370Array_isTranspose_pure g370Tree_phase1_pure
    (by omega) (by omega) hSum tightest_leaf_M400_kernel_verified hBox

/-- **Actual Schedule Stage-370 Tightest Quadtree Leaf — 100% PURE KERNEL (ZERO `native_decide`)**:
    Bridges `certM400_tightest_leaf_subcritical_pure` via `g370Tree_get_eq_stage370CellWeight`
    directly onto the actual batch-371 schedule density `rhoTildeStage370Actual` generated from
    `certStageGrid` and `certValGrid`! -/
theorem certM400_stage370_tightest_leaf_subcritical_pure :
    ∀ {x y : ℝ}, InRealDyadicBox 400 2 742 729 x y →
      alphaRho rhoTildeStage370Actual x y < 1 - certEps0 := by
  intro x y hBox
  rw [← rhoTildeStage370Tree_eq_stage370Actual]
  exact certM400_tightest_leaf_subcritical_pure hBox

/-- **100% Pure-Kernel `AdmissibleContinuumSchedule` (`certM400SchedulePure`)**:
    Replaces `certM400Schedule` with ZERO `native_decide` and ZERO `Lean.ofReduceBool`,
    using the source-linked actual batch-371 density `rhoTildeStage370Actual`! -/
noncomputable def certM400SchedulePure : AdmissibleContinuumSchedule where
  ρ_final := rhoTildeM400Tree
  ρ_phase1 := fun j p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
    phase1Density ((19960 : ℝ) / 10000) ((j : ℝ) * (((150 : ℝ) / 400) / 10000)) p
  ρ_tightest := rhoTildeStage370Actual
  mass := certMass
  eps0 := certEps0
  epsDir := certEpsDir
  hEps0 := by unfold certEps0; norm_num
  hEpsDir := by unfold certEpsDir; norm_num
  hMassPos := by unfold certMass; norm_num
  hMassEq := certM400_total_mass_pure.1
  hDirCap := certM400_all_directions_pure
  hPhase1Subcrit := fun _ hj1 hjK _ _ hx0 hx1 hyLo hyHi =>
    (phase1_M400_complete hj1 hjK hx0 hx1 hyLo hyHi).2
  hTightestSubcrit := fun _ _ hBox =>
    certM400_stage370_tightest_leaf_subcritical_pure (by
      unfold InRealDyadicBox
      norm_num at hBox ⊢
      exact hBox)

end NoThreeInLine.Continuum
