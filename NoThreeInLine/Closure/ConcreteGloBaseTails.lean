import NoThreeInLine.Closure.ConcreteExtFinalDischarge
import NoThreeInLine.Closure.ConcreteGloBand1LineTrack
import NoThreeInLine.Closure.ConcreteGloEgloInst
import NoThreeInLine.Closure.ConcreteGloRSAndDrift

/-!
# Concrete Zero-Parameter Base Discharges for `I_glo` (`ConcreteGloBaseTails`)

Discharges the first two of the five actual `ruleGloActual` first-failure sub-tails plus the
shared micro-cell geometry, `n`-independent `DEMParams`, and `not_ruleGloCore_of_not_gloActual`
calibrations directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`:
1. `paperDEMParamsGen`: `n`-independent `p.DEMParams` for any `p : ScheduleBase` and fixed `M_dir`;
2. `card_microCell_geomBlocked_le_of_not_coneJump`: exact row-by-row geometric jump bound
   `≤ (n / m + 1) * (1 + n^{0.014 ε₀})` on every micro-subcell `B` from `¬ ruleExtConeJump`;
3. `exists_N_band1ODE_tail_gen` + `tendsto_band1ODETailBound_zero`: complete `ruleGloBand1ODE`
   first-failure tail at `a_ode = n^{3/4}`;
4. `exists_N_band1LineOpenTrack_tail_gen` + `tendsto_band1LineOpenTailBound_zero`: complete
   `Band1LineSubstParamsValid` and `ruleGloBand1LineOpenTrack` first-failure tail;
5. `exists_N_gloCore_calibration_gen`: all three calibrations (`hScaleSum`, `hBetaLo`, `hTolCal`)
   linking `¬ ruleGloActual` deterministically to `¬ ruleGloCore`.

**ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`!**
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. `n`-Independent `DEMParams` & `PaperBand1LineIdx` Cardinality Bound -/

/-- `n`-independent `p.DEMParams` with `D = |paperBand1DirFinset p.R0|` and
    `numCells = |paperRefinedCellFinset p.R0 M_dir|`. -/
noncomputable def paperDEMParamsGen (p : ScheduleBase) (M_dir : ℕ) (_hM : 0 < M_dir)
    (Cgeo : ℝ) (hCgeo : 1 ≤ Cgeo) : p.DEMParams where
  D := (paperBand1DirFinset p.R0).card
  numCells := max 1 (paperRefinedCellFinset p.R0 M_dir).card
  Cgeo := Cgeo
  hD_pos := paperBand1DirFinset_card_pos p.R0_pos
  hCells_pos := le_max_left 1 _
  hCgeo_ge1 := hCgeo

lemma card_paperBand1LineIdx_le (n R0 : ℕ) :
    (Fintype.card (PaperBand1LineIdx n R0) : ℝ) ≤
      (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (4 * (R0 : ℝ) * (n : ℝ) + 1) := by
  have hEq : Fintype.card (PaperBand1LineIdx n R0) = (paperBand1LineFinset n R0).card :=
    Fintype.card_coe _
  have hDirEq : Fintype.card (PaperBand1DirIdx R0) = (paperBand1DirFinset R0).card :=
    Fintype.card_coe _
  rw [hEq, hDirEq]
  unfold paperBand1LineFinset
  rw [Finset.card_product, Int.card_Icc]
  have hToNat : ((2 * (R0 : ℤ) * (n : ℤ) + 1 - -(2 * (R0 : ℤ) * (n : ℤ))).toNat : ℝ) =
      4 * (R0 : ℝ) * (n : ℝ) + 1 := by
    have hZ : 2 * (R0 : ℤ) * (n : ℤ) + 1 - -(2 * (R0 : ℤ) * (n : ℤ)) =
        ((4 * R0 * n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hZ, Int.toNat_natCast]
    push_cast; ring
  rw [Nat.cast_mul, hToNat]

private lemma detSiteDriftErrBudget_nonneg_glo {D p_site R1 H_low B3_rate P_sub twoPowD : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p_site) (hR1 : 0 ≤ R1) (hH : 0 ≤ H_low)
    (hB3 : 0 ≤ B3_rate) (hP : 0 ≤ P_sub) (h2D : 0 ≤ twoPowD) :
    0 ≤ detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD := by
  unfold detSiteDriftErrBudget
  have h1 : 0 ≤ D * p_site := mul_nonneg hD hp
  have h2 : 0 ≤ (H_low + B3_rate) * (D * R1) := mul_nonneg (add_nonneg hH hB3) (mul_nonneg hD hR1)
  have h3 : 0 ≤ D * D * (p_site + 3 * R1 ^ 2) :=
    mul_nonneg (mul_nonneg hD hD) (add_nonneg hp (mul_nonneg (by norm_num) (sq_nonneg R1)))
  have h4 : 0 ≤ (H_low + P_sub) * (D * R1 + H_low + B3_rate) :=
    mul_nonneg (add_nonneg hH hP) (add_nonneg (add_nonneg (mul_nonneg hD hR1) hH) hB3)
  have h5 : 0 ≤ D * (p_site + (3 * H_low + B3_rate + 3 * D * R1 + 2 * P_sub) * R1) :=
    mul_nonneg hD (add_nonneg hp (mul_nonneg
      (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hH) hB3)
        (mul_nonneg (mul_nonneg (by norm_num) hD) hR1)) (mul_nonneg (by norm_num) hP)) hR1))
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4)
    (mul_nonneg h2D (add_nonneg h5 h3))

/-! ### 2. Row-by-Row Micro-Subcell Geometric Jump Bound (`card_microCell_geomBlocked_le_of_not_coneJump`) -/

/-- **EXACT ROW-BY-ROW MICRO-CELL GEOMETRIC JUMP BOUND**:
    On any micro-subcell `B : MicroSubCell R0 m`, slicing `A = microSubCellPts B` into at most
    `n / m + 1` horizontal rows `L_y = latticeLinePts (1, 0) y`:
    - `w`'s own row has at most `n / m + 1` points of `A`,
    - every other row `y ≠ w.2` satisfies `w ∉ L_y` and therefore has at most
      `1 + n^{0.014 ε₀}` geometrically blocked open sites by `card_line_geomBlocked_le_of_not_coneJump`.
    Hence `|((st.openSet ∩ A) ∩ geometricBlocked st.placed w)| ≤ (n / m + 1) * (2 + n^{0.014 ε₀})`! -/
theorem card_microCell_geomBlocked_le_of_not_coneJump {n R0 M_dir m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    {k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)}
    {pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)}
    (hNotJump : ¬ ruleExtConeJump R0 k pref)
    (B : MicroSubCell R0 m)
    {w : Fin n × Fin n} (hwO : w ∈ (pref (Fin.last k.1)).openSet) :
    let st := pref (Fin.last k.1)
    let A := microSubCellPts hn R0 M_dir hm B
    (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤
      ((n / m + 1 : ℕ) : ℝ) * (2 + ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))) := by
  intro st A
  let Ys : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun y =>
    (m * y.1) / n = B.iy.1
  let Xs : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun x =>
    (m * x.1) / n = B.ix.1
  have hYsCard : Ys.card ≤ n / m + 1 := (microCoord_card_bounds hn hm B.iy).2
  have hXsCard : Xs.card ≤ n / m + 1 := (microCoord_card_bounds hn hm B.ix).2
  have hSubBi : (st.openSet ∩ A) ∩ geometricBlocked st.placed w ⊆
      Ys.biUnion fun y => ((st.openSet ∩ (A ∩ latticeLinePts (1, 0) (y.1 : ℤ))) ∩ geometricBlocked st.placed w) := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huOA, huG⟩
    rcases Finset.mem_inter.mp huOA with ⟨huO, huA⟩
    have huSq : u ∈ microSquarePts hn hm B.ix B.iy := microSubCellPts_subset_square hn R0 M_dir hm B huA
    have huY : u.2 ∈ Ys := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hSq := (Finset.mem_filter.mp huSq).2
      exact congrArg (fun p : Fin m × Fin m => p.2.1) hSq
    refine Finset.mem_biUnion.mpr ⟨u.2, huY, ?_⟩
    refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨huO, Finset.mem_inter.mpr ⟨huA, ?_⟩⟩, huG⟩
    unfold latticeLinePts
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    ring
  have hSumLe : (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤
      ∑ y ∈ Ys, ((((st.openSet ∩ (A ∩ latticeLinePts (1, 0) (y.1 : ℤ))) ∩ geometricBlocked st.placed w).card : ℝ)) := by
    have hNat : ((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card ≤
        ∑ y ∈ Ys, ((st.openSet ∩ (A ∩ latticeLinePts (1, 0) (y.1 : ℤ))) ∩ geometricBlocked st.placed w).card :=
      le_trans (Finset.card_le_card hSubBi) Finset.card_biUnion_le
    exact_mod_cast hNat
  have hRowOther : ∀ y ∈ Ys, y ≠ w.2 →
      (((st.openSet ∩ (A ∩ latticeLinePts (1, 0) (y.1 : ℤ))) ∩ geometricBlocked st.placed w).card : ℝ) ≤
        1 + ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) := by
    intro y _ hyNe
    have hwNotL : w ∉ latticeLinePts (1, 0) (y.1 : ℤ) := by
      intro hwL
      have hEq : (1 : ℤ) * (w.2.1 : ℤ) - 0 * (w.1.1 : ℤ) = (y.1 : ℤ) := (Finset.mem_filter.mp hwL).2
      have hVal : w.2.1 = y.1 := by omega
      exact hyNe (Fin.ext hVal.symm)
    exact card_line_geomBlocked_le_of_not_coneJump (by decide : ((1 : ℤ), (0 : ℤ)) ≠ (0, 0))
      (y.1 : ℤ) Finset.inter_subset_right hNotJump hwO (Or.inl hwNotL)
  have hRowSelf : ∀ y ∈ Ys,
      (((st.openSet ∩ (A ∩ latticeLinePts (1, 0) (y.1 : ℤ))) ∩ geometricBlocked st.placed w).card : ℝ) ≤
        ((n / m + 1 : ℕ) : ℝ) := by
    intro y _
    have hSubRow : (st.openSet ∩ (A ∩ latticeLinePts (1, 0) (y.1 : ℤ))) ∩ geometricBlocked st.placed w ⊆
        Xs.image (fun x => (x, y)) := by
      intro u hu
      have huA : u ∈ A := (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).2).1
      have huL : u ∈ latticeLinePts (1, 0) (y.1 : ℤ) :=
        (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).2).2
      have hEqY : u.2 = y := by
        have hEq : (1 : ℤ) * (u.2.1 : ℤ) - 0 * (u.1.1 : ℤ) = (y.1 : ℤ) := (Finset.mem_filter.mp huL).2
        exact Fin.ext (by omega)
      have huSq : u ∈ microSquarePts hn hm B.ix B.iy := microSubCellPts_subset_square hn R0 M_dir hm B huA
      have huX : u.1 ∈ Xs := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hSq := (Finset.mem_filter.mp huSq).2
        exact congrArg (fun p : Fin m × Fin m => p.1.1) hSq
      refine Finset.mem_image.mpr ⟨u.1, huX, Prod.ext rfl hEqY.symm⟩
    have hNat : ((st.openSet ∩ (A ∩ latticeLinePts (1, 0) (y.1 : ℤ))) ∩ geometricBlocked st.placed w).card ≤
        n / m + 1 :=
      le_trans (Finset.card_le_card hSubRow) (le_trans Finset.card_image_le hXsCard)
    exact_mod_cast hNat
  have hSplitSum : (∑ y ∈ Ys,
        (((st.openSet ∩ (A ∩ latticeLinePts (1, 0) (y.1 : ℤ))) ∩ geometricBlocked st.placed w).card : ℝ)) ≤
      (Ys.card : ℝ) * (1 + ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))) + ((n / m + 1 : ℕ) : ℝ) := by
    have hTerm : ∀ y ∈ Ys,
        (((st.openSet ∩ (A ∩ latticeLinePts (1, 0) (y.1 : ℤ))) ∩ geometricBlocked st.placed w).card : ℝ) ≤
          (1 + ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))) +
          (if y = w.2 then ((n / m + 1 : ℕ) : ℝ) else 0) := by
      intro y hy
      by_cases hEq : y = w.2
      · have hRS := hRowSelf y hy
        rw [hEq] at hRS
        simp only [hEq, ↓reduceIte]
        have hP : 0 ≤ 1 + ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) :=
          add_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        linarith only [hRS, hP]
      · simp only [hEq, ↓reduceIte, add_zero]; exact hRowOther y hy hEq
    calc _ ≤ ∑ y ∈ Ys, ((1 + ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))) +
            (if y = w.2 then ((n / m + 1 : ℕ) : ℝ) else 0)) := Finset.sum_le_sum hTerm
      _ = (Ys.card : ℝ) * (1 + ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))) +
          ∑ y ∈ Ys, (if y = w.2 then ((n / m + 1 : ℕ) : ℝ) else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Ys.card : ℝ) * (1 + ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))) + ((n / m + 1 : ℕ) : ℝ) := by
            gcongr
            by_cases hwY : w.2 ∈ Ys
            · simp only [Finset.sum_ite_eq' Ys w.2, hwY, ↓reduceIte, le_rfl]
            · simp only [Finset.sum_ite_eq' Ys w.2, hwY, ↓reduceIte]; exact Nat.cast_nonneg _
  have hYsR : (Ys.card : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) := by exact_mod_cast hYsCard
  have h1pNN : 0 ≤ 1 + ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) :=
    add_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hMul := mul_le_mul_of_nonneg_right hYsR h1pNN
  linarith only [hSumLe, hSplitSum, hMul]

/-! ### 3. Zero-Parameter `ruleGloBand1ODE` First-Failure Tail (`a_ode = n^{3/4}`) -/

/-- Explicit vanishing upper bound on the actual `ruleGloBand1ODE` first-failure tail at `a_ode = n^{3/4}`. -/
noncomputable def band1ODETailBound (R0 M_dir n : ℕ) : ℝ :=
  4 * (Fintype.card (Band1BlockIdx R0 M_dir) : ℝ) * Real.exp (-((n : ℝ) ^ ((1 / 4 : ℝ))))

lemma band1ODETailBound_nonneg (R0 M_dir n : ℕ) : 0 ≤ band1ODETailBound R0 M_dir n :=
  mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.exp_pos _).le

/-- `band1ODETailBound R0 M_dir n → 0` as `n → ∞`. -/
theorem tendsto_band1ODETailBound_zero (R0 M_dir : ℕ) :
    Tendsto (band1ODETailBound R0 M_dir) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : ℝ := 4 * (Fintype.card (Band1BlockIdx R0 M_dir) : ℝ)
  have hK0 : 0 ≤ K := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  let L0 : ℝ := max 1 (Real.log ((K + 1) / ε) + 1)
  obtain ⟨N₀, _, hN₀⟩ := exists_N_const_le_rpow (C := L0) (δ := (1 / 4 : ℝ)) (by norm_num)
  refine ⟨max 3 N₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (band1ODETailBound_nonneg R0 M_dir n)]
  have hGeL : L0 ≤ (n : ℝ) ^ ((1 / 4 : ℝ)) := hN₀ n (le_trans (le_max_right _ _) hn)
  have hLogLe : Real.log ((K + 1) / ε) < (n : ℝ) ^ ((1 / 4 : ℝ)) := by
    have h1 : Real.log ((K + 1) / ε) + 1 ≤ L0 := le_max_right _ _
    linarith only [h1, hGeL]
  have hExpGt : (K + 1) / ε < Real.exp ((n : ℝ) ^ ((1 / 4 : ℝ))) := by
    rwa [Real.log_lt_iff_lt_exp (div_pos (by linarith only [hK0]) hε)] at hLogLe
  have hExpInv : Real.exp (-((n : ℝ) ^ ((1 / 4 : ℝ)))) < ε / (K + 1) := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) (by linarith only [hK0])]
    have hMul := (div_lt_iff₀ hε).mp hExpGt
    linarith only [hMul]
  unfold band1ODETailBound
  calc K * Real.exp (-((n : ℝ) ^ ((1 / 4 : ℝ))))
      ≤ (K + 1) * Real.exp (-((n : ℝ) ^ ((1 / 4 : ℝ)))) := by
        have hE := (Real.exp_pos (-((n : ℝ) ^ ((1 / 4 : ℝ))))).le
        linarith only [hE]
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hExpInv (by linarith only [hK0])
    _ = ε := mul_div_cancel₀ ε (by linarith only [hK0])

/-- **COMPLETE ZERO-PARAMETER DISCHARGE OF `ruleGloBand1ODE`** at `a_ode = n^{3/4}`:
    For any opaque `p : ScheduleBase` and fixed `M_dir`, discharges `ruleGloBand1ODE` with
    explicit vanishing tail `band1ODETailBound p.R0 M_dir n`. -/
theorem exists_N_band1ODE_tail_gen (p : ScheduleBase)
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ)) :
    ∃ N_ode : ℕ, 3 ≤ N_ode ∧ ∀ n ≥ N_ode, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      ∀ (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloOpenLower spec concreteEmptyThresh k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloBand1Slack spec k pref) →
        μ.probOf (fun ω =>
            prefixStop (ruleGloBand1ODE n p.R0 M_dir ((n : ℝ) ^ ((3 / 4 : ℝ)))) ω ≤ N ∧
            prefixStop (ruleGloBand1ODE n p.R0 M_dir ((n : ℝ) ^ ((3 / 4 : ℝ)))) ω ≤ prefixStop rStop ω) ≤
          band1ODETailBound p.R0 M_dir n := by
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  let c : ℝ := (45 / 100 : ℝ) * certEpsDir
  have hcPos : 0 < c := mul_pos (by norm_num) hEpsDirPos
  let L : ℝ := certMaxStageRate
  have hLPos : 0 < L := certMaxStageRate_pos
  let C_V : ℝ := 2 * ((4 * p.R0 + 1 : ℕ) : ℝ) * (2 * L / c) + 1
  have hCVPos : 0 < C_V := add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (div_nonneg (mul_nonneg (by norm_num) hLPos.le) hcPos.le))
    one_pos
  let N_sz : ℕ := Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) + 1
  obtain ⟨N_exp, _, hNexp⟩ := exists_N_const_le_rpow (C := 2 * C_V) (δ := (1 / 4 : ℝ)) (by norm_num)
  refine ⟨max 3 (max N_sz N_exp), le_max_left _ _, fun n hnGe hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hnGe
  have hnSz : N_sz ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)
  have hnExp : N_exp ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have h1 : (10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnSz)
    have hD : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir := mul_pos (by norm_num) hEpsDirPos
    have h2 := (div_le_iff₀ hD).mp h1
    linarith only [h2]
  have hNPos : 0 < Nat.floor (certMass * (n : ℝ)) := by
    apply Nat.floor_pos.mpr
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    unfold certMass; linarith
  have hNLe2n : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ 2 * (n : ℝ) :=
    le_trans (Nat.floor_le (mul_nonneg (by unfold certMass; norm_num) hnPos.le))
      (by have hM2 : certMass ≤ 2 := by unfold certMass; norm_num
          nlinarith only [hM2, hnPos])
  intro N RB2 spec μ rStop hCovE hCovS
  have hBase := concretePaperSpecFull_band1ODE_firstFailure_tail hn hM hDiv80k RB2 p.C0 p.uMax p.eta1
    hDirCap hMSize hnSize hNPos rStop hCovE hCovS (Real.rpow_pos_of_pos hnPos (3 / 4 : ℝ))
  dsimp only at hBase
  refine le_trans hBase ?_
  unfold band1ODETailBound
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  set a : ℝ := (n : ℝ) ^ ((3 / 4 : ℝ))
  set mMax : ℝ := ((4 * p.R0 + 1 : ℕ) : ℝ) * (n : ℝ)
  set Q : ℝ := (2 * L / c) / (n : ℝ)
  set V : ℝ := (N : ℝ) * mMax * Q
  have haPos : 0 < a := Real.rpow_pos_of_pos hnPos _
  have hVLe : V ≤ (2 * ((4 * p.R0 + 1 : ℕ) : ℝ) * (2 * L / c)) * (n : ℝ) := by
    have hMQ : mMax * Q = ((4 * p.R0 + 1 : ℕ) : ℝ) * (2 * L / c) := by
      dsimp only [mMax, Q]; field_simp [hnPos.ne']
    dsimp only [V]
    rw [mul_assoc, hMQ]
    have hCoeffNN : 0 ≤ ((4 * p.R0 + 1 : ℕ) : ℝ) * (2 * L / c) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (by norm_num) hLPos.le) hcPos.le)
    have hMul := mul_le_mul_of_nonneg_right hNLe2n hCoeffNN
    linarith only [hMul]
  have haLeN : a ≤ (n : ℝ) := by
    calc (n : ℝ) ^ ((3 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  have hDenLe : 2 * (V + a / 3) ≤ 2 * C_V * (n : ℝ) := by
    dsimp only [C_V]; nlinarith only [hVLe, haLeN, haPos]
  have hDenPos : 0 < 2 * (V + a / 3) := by
    have hV0 : 0 ≤ V := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hnPos.le))
      (div_nonneg (div_nonneg (mul_nonneg (by norm_num) hLPos.le) hcPos.le) hnPos.le)
    linarith only [hV0, haPos]
  have haSq : a ^ 2 = (n : ℝ) ^ ((3 / 2 : ℝ)) := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]; norm_num
  have hPowSplit : (n : ℝ) ^ ((3 / 2 : ℝ)) = (n : ℝ) ^ ((1 / 4 : ℝ)) * ((n : ℝ) ^ ((1 / 4 : ℝ)) * (n : ℝ)) := by
    rw [← Real.rpow_add_one hnPos.ne', ← Real.rpow_add hnPos]; norm_num
  have hGeCV : 2 * C_V ≤ (n : ℝ) ^ ((1 / 4 : ℝ)) := hNexp n hnExp
  rw [le_div_iff₀ hDenPos, haSq, hPowSplit]
  have hMul1 := mul_le_mul_of_nonneg_right hGeCV hnPos.le
  have hMul2 := mul_le_mul_of_nonneg_left (le_trans hDenLe hMul1) (Real.rpow_pos_of_pos hnPos (1 / 4 : ℝ)).le
  linarith only [hMul2]

/-! ### 4. Zero-Parameter `ruleGloBand1LineOpenTrack` First-Failure Tail -/

/-- Explicit vanishing upper bound on the actual `ruleGloBand1LineOpenTrack` first-failure tail. -/
noncomputable def band1LineOpenTailBound (R0 M_dir n : ℕ) : ℝ :=
  let N := Nat.floor (certMass * (n : ℝ))
  let s := extMomentOrder n
  let L_ch := (Real.log (n : ℝ)) ^ 2
  let R_F := (n : ℝ) ^ ((8 / 10 : ℝ) * certEps0)
  ((N : ℝ) * (Fintype.card (PaperBand1LineIdx n R0) : ℝ) *
    ((paperRefinedCellFinset R0 M_dir).card : ℝ) * Real.exp 1) * ((1 / 4 : ℝ) ^ s) +
  ((Fintype.card (PaperBand1LineIdx n R0) : ℝ) * ((paperRefinedCellFinset R0 M_dir).card : ℝ)) *
    (2 * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
     (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * (2 * Real.exp (-L_ch))))

lemma band1LineOpenTailBound_nonneg (R0 M_dir n : ℕ) : 0 ≤ band1LineOpenTailBound R0 M_dir n := by
  unfold band1LineOpenTailBound
  have h1 : 0 ≤ ((Nat.floor (certMass * (n : ℝ)) : ℝ) * (Fintype.card (PaperBand1LineIdx n R0) : ℝ) *
      ((paperRefinedCellFinset R0 M_dir).card : ℝ) * Real.exp 1) * ((1 / 4 : ℝ) ^ extMomentOrder n) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Real.exp_pos 1).le)
      (pow_nonneg (by norm_num) _)
  have h2 : 0 ≤ ((Fintype.card (PaperBand1LineIdx n R0) : ℝ) * ((paperRefinedCellFinset R0 M_dir).card : ℝ)) *
      (2 * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0))) +
       (Fintype.card (Band1StateSig R0) : ℝ) * ((Nat.floor (certMass * (n : ℝ)) : ℝ) * (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2))))) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.exp_pos _).le)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.exp_pos _).le))))
  exact add_nonneg h1 h2

/-- `band1LineOpenTailBound R0 M_dir n → 0` as `n → ∞`. -/
theorem tendsto_band1LineOpenTailBound_zero (R0 M_dir : ℕ) :
    Tendsto (band1LineOpenTailBound R0 M_dir) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  let K_cell : ℝ := ((paperRefinedCellFinset R0 M_dir).card : ℝ)
  let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
  let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
  let K_line : ℝ := D * (4 * (R0 : ℝ) + 1)
  let C_sq : ℝ := 2 * K_line * K_cell * Real.exp 1 + 6 * K_line * K_cell * twoPowD + 1
  have hCsqPos : 0 < C_sq := by
    have h1 : 0 ≤ 2 * K_line * K_cell * Real.exp 1 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (by positivity))) (Nat.cast_nonneg _))
        (Real.exp_pos 1).le
    have h2 : 0 ≤ 6 * K_line * K_cell * twoPowD :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (by positivity))) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    linarith only [h1, h2]
  obtain ⟨N_sq, hNsq3, hNsq⟩ := exists_N_poly_mul_exp_neg_sqLog_lt
    (C := C_sq) (p := 3) (c := 1) (ε := ε) hCsqPos.le (by norm_num) one_pos hε
  obtain ⟨N_rf, _, hNrf⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 1) (δ := (8 / 10 : ℝ) * certEps0) (mul_pos (by norm_num) hEpsPos) 2
  refine ⟨max N_sq N_rf, fun n hnGe => ?_⟩
  have hnSq : N_sq ≤ n := le_trans (le_max_left _ _) hnGe
  have hnRf : N_rf ≤ n := le_trans (le_max_right _ _) hnGe
  have hn3 : 3 ≤ n := le_trans hNsq3 hnSq
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (band1LineOpenTailBound_nonneg R0 M_dir n)]
  have hNLe2n : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ 2 * (n : ℝ) :=
    le_trans (Nat.floor_le (mul_nonneg (by unfold certMass; norm_num) hnPos.le))
      (by have hM2 : certMass ≤ 2 := by unfold certMass; norm_num
          nlinarith only [hM2, hnPos])
  have hLineLe : (Fintype.card (PaperBand1LineIdx n R0) : ℝ) ≤ K_line * (n : ℝ) := by
    have h1 := card_paperBand1LineIdx_le n R0
    have h2 : 4 * (R0 : ℝ) * (n : ℝ) + 1 ≤ (4 * (R0 : ℝ) + 1) * (n : ℝ) := by nlinarith only [hn1]
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Fintype.card (PaperBand1DirIdx R0)))
    dsimp only [K_line, D]; linarith only [h1, h3]
  have hQuarterExp : ((1 / 4 : ℝ) ^ (extMomentOrder n)) ≤ Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
    have hGe : (Real.log (n : ℝ)) ^ 2 ≤ (extMomentOrder n : ℝ) := extMomentOrder_ge_sq_log
    have h14 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_three])
    calc ((1 / 4 : ℝ) ^ (extMomentOrder n))
        ≤ (Real.exp (-1)) ^ (extMomentOrder n) := pow_le_pow_left₀ (by norm_num) h14 _
      _ = Real.exp (-(extMomentOrder n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := Real.exp_le_exp.mpr (by linarith only [hGe])
  have hRfExp : Real.exp (-((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0))) ≤ Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
    apply Real.exp_le_exp.mpr; have := hNrf n hnRf; linarith only [this]
  have hNSqLeCube : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith only [hn1]
  have hNLeCube : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith only [hn1, hNSqLeCube]
  have hCast3 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 := Real.rpow_natCast (n : ℝ) 3
  have hExpPos : 0 < Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := Real.exp_pos _
  have hTerm1 : ((Nat.floor (certMass * (n : ℝ)) : ℝ) * (Fintype.card (PaperBand1LineIdx n R0) : ℝ) *
        K_cell * Real.exp 1) * ((1 / 4 : ℝ) ^ extMomentOrder n) ≤
      (2 * K_line * K_cell * Real.exp 1) * ((n : ℝ) ^ 3) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
    have hC1 : (Nat.floor (certMass * (n : ℝ)) : ℝ) * (Fintype.card (PaperBand1LineIdx n R0) : ℝ) *
        K_cell * Real.exp 1 ≤ (2 * K_line * K_cell * Real.exp 1) * (n : ℝ) ^ 3 := by
      have hMul1 := mul_le_mul hNLe2n hLineLe (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hnPos.le)
      have hMul2 := mul_le_mul_of_nonneg_right hMul1
        (mul_nonneg (Nat.cast_nonneg (paperRefinedCellFinset R0 M_dir).card) (Real.exp_pos 1).le)
      have hA : (2 * (n : ℝ)) * (K_line * (n : ℝ)) * (K_cell * Real.exp 1) =
          (2 * K_line * K_cell * Real.exp 1) * (n : ℝ) ^ 2 := by ring
      have hC0 : 0 ≤ 2 * K_line * K_cell * Real.exp 1 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (by positivity))) (Nat.cast_nonneg _))
          (Real.exp_pos 1).le
      have hMul3 := mul_le_mul_of_nonneg_left hNSqLeCube hC0
      dsimp only [K_cell] at hA hC0 hMul3 ⊢
      linarith only [hMul2, hA, hMul3]
    exact mul_le_mul hC1 hQuarterExp (pow_nonneg (by norm_num) _)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (by positivity))) (Nat.cast_nonneg _)) (Real.exp_pos 1).le) (pow_nonneg hnPos.le 3))
  have hTerm2 : ((Fintype.card (PaperBand1LineIdx n R0) : ℝ) * K_cell) *
        (2 * twoPowD * Real.exp (-((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0))) +
         twoPowD * ((Nat.floor (certMass * (n : ℝ)) : ℝ) * (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2))))) ≤
      (6 * K_line * K_cell * twoPowD) * ((n : ℝ) ^ 3) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
    have hIn : 2 * twoPowD * Real.exp (-((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0))) +
        twoPowD * ((Nat.floor (certMass * (n : ℝ)) : ℝ) * (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2)))) ≤
        (6 * twoPowD * (n : ℝ)) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
      have hA := mul_le_mul_of_nonneg_left hRfExp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg (Fintype.card (Band1StateSig R0))))
      have hB : 2 * twoPowD * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) ≤
          2 * twoPowD * (n : ℝ) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
        have h1 := mul_le_mul_of_nonneg_left hn1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg (Fintype.card (Band1StateSig R0))))
        have h2 := mul_le_mul_of_nonneg_right h1 hExpPos.le
        dsimp only [twoPowD]; linarith only [h2]
      have hC : twoPowD * ((Nat.floor (certMass * (n : ℝ)) : ℝ) * (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2)))) ≤
          4 * twoPowD * (n : ℝ) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
        rw [show -((Real.log (n : ℝ)) ^ 2) = -(1 * (Real.log (n : ℝ)) ^ 2) by ring]
        have h1 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hNLe2n (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hExpPos.le))
          (Nat.cast_nonneg (Fintype.card (Band1StateSig R0)))
        dsimp only [twoPowD]; linarith only [h1]
      dsimp only [twoPowD] at hB hC ⊢; linarith only [hA, hB, hC]
    have hOut : (Fintype.card (PaperBand1LineIdx n R0) : ℝ) * K_cell ≤ K_line * K_cell * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hLineLe (Nat.cast_nonneg (paperRefinedCellFinset R0 M_dir).card)
      linarith only [this]
    have hMul := mul_le_mul hOut hIn
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.exp_pos _).le)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.exp_pos _).le))))
      (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)) hnPos.le)
    have hAlg : (K_line * K_cell * (n : ℝ)) * ((6 * twoPowD * (n : ℝ)) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2))) =
        (6 * K_line * K_cell * twoPowD) * (n : ℝ) ^ 2 * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by ring
    have h6NN : 0 ≤ 6 * K_line * K_cell * twoPowD :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (by positivity))) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    have hSq3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNSqLeCube h6NN) hExpPos.le
    linarith only [hMul, hAlg, hSq3]
  have hTot : band1LineOpenTailBound R0 M_dir n ≤ C_sq * ((n : ℝ) ^ (3 : ℝ)) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
    unfold band1LineOpenTailBound
    rw [hCast3]
    have hPad : 0 ≤ (n : ℝ) ^ 3 * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) :=
      mul_nonneg (pow_nonneg hnPos.le 3) hExpPos.le
    dsimp only [C_sq]
    linarith only [hTerm1, hTerm2, hPad]
  exact lt_of_le_of_lt hTot (hNsq n hnSq)

/-- Auxiliary failure rule detecting violation of `FullBand1Invariant ∧ StateInvariant` (never fires
    on any positive-probability path of `fullThreeBandKernel`, so joining it with `rStop` leaves
    `prefixStop` identically unchanged on `0 < μ.prob ω`). -/
def ruleNotBand1Inv {n N R0 M_dir RB2 : ℕ} (hn : 0 < n) (C0 uMax eta1 : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
  fun k pref =>
    ¬ (FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) (pref (Fin.last k.1)) ∧
      StateInvariant k.1 (pref (Fin.last k.1)).toProcessState)

theorem prefixStop_or_ruleAbortedOrNotInv_eq_of_prob_pos {n N R0 M_dir RB2 : ℕ}
    (hn : 0 < n) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    (hCovEmpty : ∀ (k : Fin (N + 1)) (pref), ¬ rStop k pref →
      ¬ ruleGloOpenLower (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) concreteEmptyThresh k pref)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
        (initFullState n (PaperBand1LineIdx n R0)) N).prob ω) :
    prefixStop (orFailureRule rStop (orFailureRule ruleStateAborted (ruleNotBand1Inv hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1))) ω =
      prefixStop rStop ω := by
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  have hInvAll : ∀ j : Fin (N + 1), FullBand1Invariant spec (ω j) := fun j =>
    fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hPos j.1 (Nat.le_of_lt_succ j.2)
  have hStInvAll : ∀ j : Fin (N + 1), StateInvariant j.1 (ω j).toProcessState := fun j =>
    (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hPos).2.2 j.1 (Nat.le_of_lt_succ j.2)
  have hNoInv : ∀ j : Fin (N + 1), ¬ ruleNotBand1Inv hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 j (pathPrefix ω j) := by
    intro j hFail
    apply hFail
    have hPt : pathPrefix ω j (Fin.last j.1) = ω j := by unfold pathPrefix; congr 1
    rw [hPt]; exact ⟨hInvAll j, hStInvAll j⟩
  have hEq1 : prefixStop (orFailureRule rStop (orFailureRule ruleStateAborted (ruleNotBand1Inv hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1))) ω =
      prefixStop (orFailureRule rStop ruleStateAborted) ω := by
    unfold prefixStop
    congr 1; ext j
    unfold orFailureRule
    exact ⟨fun h => by rcases h with h1 | h2 | h3; exact Or.inl h1; exact Or.inr h2; exact absurd h3 (hNoInv j),
      fun h => by rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)⟩
  rw [hEq1]
  exact prefixStop_or_ruleStateAborted_eq_of_prob_pos spec rStop hCovEmpty ω hPos

/-- Live-window substantial Band-1 line-cell upper tracking rule: fires at `k < N` whenever any open
    Band-1 line `l` and live substantial refined cell `(l, c)` (`k ≤ exitTick c`) exceed the
    `(1 + certGloCoreRelTol)` reference bound. Included in `rGloTrack` so `Band1LineSubstParamsValid`
    holds across the entire live window `j ≤ exitTick c`, not only while `c ∈ A_cur j`! -/
def ruleGloBand1LiveSubstOpen {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))) :=
  fun k pref =>
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := pref (Fin.last k.1)
    k.1 < Nat.floor (certMass * (n : ℝ)) ∧
      ∃ l : PaperBand1LineIdx n R0, (st.lineState l).1 < 2 ∧
        ∃ c ∈ paperRefinedCellFinset R0 M_dir,
          paperRefinedCellIsLive R0 c ∧ k.1 ≤ paperRefinedCellExitTick n R0 c ∧
          isBand1SubstCell hn R0 M_dir l c ∧
          let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
          let β : ℝ := band1BetaTotStep M_dir n k.1 l.dir b
          let qRef := concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c
          (1 + certGloCoreRelTol) *
              (((spec.cellPts c ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c).card : ℝ)) *
              (qRef / β) <
            ((st.openSet ∩ spec.cellPts c ∩ spec.linePts l).card : ℝ)

set_option maxHeartbeats 6000000 in
/-- **COMPLETE ZERO-PARAMETER DISCHARGE OF `Band1LineSubstParamsValid`**:
    Discharges `Band1LineSubstParamsValid` at `L_ch = (ln n)²`, `R_F = n^{0.80 ε₀}` for any
    opaque `p : ScheduleBase` and fixed `M_dir`, given live-window `qSl ≥ n^{-(1 - 0.96 ε₀)}`,
    a stopping rule covering `ruleStateAborted`, `ruleNotBand1Inv`, `ruleGloCore`,
    `ruleGloBand1LiveSubstOpen`, `ruleExtBand2Hazard`, `ruleExtConeJump`,
    `ruleExtBand2CornerGrazing`, `ruleExtBand2SubstOpen`,
    and pointwise Band-3 tracking `≤ δ_Y` (`n * δ_Y ≤ 1 / (ln n)²`). -/
theorem exists_N_band1LineSubstParamsValid_of_pointwiseY_gen
    (p : ScheduleBase) (hpEps : p.eps0 = certEps0) (hpUMax : p.uMax = 165000)
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    {c_cell c_qRef : ℝ} (hcCell : 0 < c_cell) (hcRef : 0 < c_qRef)
    {N_base : ℕ} (hNbase3 : 3 ≤ N_base)
    (hBaseAll : ∀ n ≥ N_base, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1
      (∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
          ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ c ∈ spec.A_cur k,
        c_cell * ((n : ℝ) ^ 2) ≤
          ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
          ∏ d : PaperBand1DirIdx p.R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d.1 (c.band1Band d) ∧
        c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c ∧
        2 ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n p.R0,
        spec.targetRate k l < 1) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n p.R0,
        let st := certStageOfStep n k
        let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
        (∑ c ∈ unifiedStageActiveCells p.R0 M_dir st,
          unifiedStagePCell p.R0 M_dir st c *
            (((paperRefinedCellPts hn p.R0 M_dir c ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
             ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ))) ≤
          (band1BarLambda M_dir st l.dir b + (2 / 1000 : ℝ) * certEpsDir) / (n : ℝ)) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)),
        ∀ {d : ℤ × ℤ}, IsPrimitiveVec d → d ≠ (0, 0) → ∀ v : Fin n × Fin n,
          let lamC : PaperRefinedCell p.R0 → ℝ := fun c =>
            (165000 : ℝ) * lambdaLine (Set.indicator (paperRefinedPoly p.R0 M_dir c) (fun _ => (1 : ℝ)))
              d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
          (∀ c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k), 0 ≤ lamC c) ∧
          (∑ c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k), lamC c ≤
            (165000 : ℝ) / (rInfVec d : ℝ)) ∧
          (∀ c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k),
            isBand2SubstCell hn p.R0 M_dir (lineThroughPt d v) c →
            unifiedStagePCell p.R0 M_dir (certStageOfStep n k) c *
              (((lineThroughPt d v ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) /
                ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) ≤ lamC c / (n : ℝ)))) :
    ∃ N_sub : ℕ, N_base ≤ N_sub ∧ ∀ n ≥ N_sub, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      ∀ (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))))
        (δ_Y : ℝ),
        0 ≤ δ_Y → (n : ℝ) * δ_Y ≤ 1 / (Real.log (n : ℝ)) ^ 2 →
        (∀ k pref, ¬ rStop k pref → ¬ ruleStateAborted k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleNotBand1Inv hn (M_dir := M_dir) (RB2 := RB2) p.C0 165000 p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloBand1LiveSubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtConeJump p.R0 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtBand2CornerGrazing hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtBand2SubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref) →
        (∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))) (ω), j < prefixStop rStop ω →
          let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1
          let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
          ∀ u ∈ st.openSet,
            |band3DelProb spec j st u -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_Y) →
        Band1LineSubstParamsValid hn (R0 := p.R0) (M_dir := M_dir) (RB2 := RB2)
          p.C0 165000 p.eta1 rStop ((Real.log (n : ℝ)) ^ 2) ((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0)) := by
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hR0Pos : 0 < p.R0 := p.R0_pos
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  let D_nat : ℕ := Fintype.card (PaperBand1DirIdx p.R0)
  let D : ℝ := (D_nat : ℝ)
  let twoPowD : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
  have hTwoPowPos : 0 < twoPowD := Nat.cast_pos.mpr Fintype.card_pos
  let c_cap : ℝ := (45 / 100 : ℝ) * certEpsDir
  have hcCapPos : 0 < c_cap := mul_pos (by norm_num) hEpsDirPos
  let L_rate : ℝ := certMaxStageRate
  have hLratePos : 0 < L_rate := certMaxStageRate_pos
  let R1_c : ℝ := certBand1RateConst
  have hR1cPos : 0 < R1_c := certBand1RateConst_pos
  let K_h : ℝ := 20 * p.C0 * 165000 * p.eta1
  have hKh0 : 0 ≤ K_h := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0Pos.le) (by norm_num)) hEtaPos.le
  have hADPos : 0 < certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; norm_num
  have hKhADPos : 0 < K_h + certAlphaDiscDerivMax := by linarith only [hKh0, hADPos]
  let K_Δ : ℝ := K_h + certAlphaDiscDerivMax + certAlphaDiscStepLip
  have hKΔPos : 0 < K_Δ := by
    have h2 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
    linarith only [hKhADPos, h2]
  let c_beta : ℝ := (0.225 * certEpsDir) ^ D_nat
  have hcBetaPos : 0 < c_beta := pow_pos (mul_pos (by norm_num) hEpsDirPos) D_nat
  let R_tot : ℝ := certMass * D * R1_c
  have hRtot0 : 0 ≤ R_tot := mul_nonneg (mul_nonneg (by unfold certMass; norm_num) (Nat.cast_nonneg _)) hR1cPos.le
  let tol_c : ℝ := certGloCoreRelTol * c_beta
  have hTolPos : 0 < tol_c := mul_pos certGloCoreRelTol_pos hcBetaPos
  -- Target martingale parameter `lam = α_lam * |A|`, `E_drift = (tol_c / 2) * |A|`
  let α_lam : ℝ := tol_c / (8 * (1 + 2 * R_tot) * twoPowD)
  have hAlphaLamPos : 0 < α_lam := div_pos hTolPos (mul_pos (mul_pos (by norm_num) (by linarith only [hRtot0])) hTwoPowPos)
  -- Rate constants for `detSiteDriftErrBudget`, `B_raw`, `V_max`
  let K_step : ℝ := D * R1_c + K_h + 2 * certAlphaDiscDerivMax + 1
  have hKstepPos : 0 < K_step := by
    have h1 : 0 ≤ D * R1_c := mul_nonneg (Nat.cast_nonneg _) hR1cPos.le
    linarith only [h1, hKh0, hADPos]
  let K_braw : ℝ := 2 + D + 2 * D * R1_c + 2 * (K_h + certAlphaDiscDerivMax) + 4
  have hKbrawPos : 0 < K_braw := by
    have h1 : 0 ≤ D := Nat.cast_nonneg _
    have h2 : 0 ≤ 2 * D * R1_c := mul_nonneg (mul_nonneg (by norm_num) h1) hR1cPos.le
    linarith only [h1, h2, hKhADPos]
  let C_psite : ℝ := 12 * (D + D * D + twoPowD * (D + D * D)) * (4 / (3 * c_cell))
  let H_c : ℝ := K_h
  let B3_c : ℝ := certAlphaDiscDerivMax + 1
  let P_c : ℝ := certAlphaDiscDerivMax
  let C_quad : ℝ := 12 * ((H_c + B3_c) * (D * R1_c) + 3 * D * D * R1_c ^ 2 +
      (H_c + P_c) * (D * R1_c + H_c + B3_c) +
      twoPowD * (D * (3 * H_c + B3_c + 3 * D * R1_c + 2 * P_c) * R1_c + 3 * D * D * R1_c ^ 2) +
      K_Δ ^ 2 + certAlphaDiscStepLip / 2 + 4 * K_Δ * (D * R1_c))
  let C_eul : ℝ := 6 * twoPowD * (D * (4 * L_rate ^ 2 / c_cap) +
      (D * (2 * L_rate / c_cap + 4 * L_rate ^ 2 / c_cap)) ^ 2)
  let K_V : ℝ := 4 * (K_braw + 6 * K_Δ) * (6 * K_step + 6 * K_Δ)
  let K_M : ℝ := (4 / 3 : ℝ) * (K_braw + 6 * K_Δ) * α_lam
  -- Thresholds `N_1 .. N_13`
  let N_sz : ℕ := Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) + 1
  let N_log : ℕ := max 10 (Nat.ceil (Real.exp (Real.sqrt (36 / tol_c))) + 1)
  obtain ⟨N_Δ, _, hNΔ⟩ := exists_N_const_mul_log_pow_le_rpow (C := 4 * K_Δ) (δ := 1) one_pos 1
  obtain ⟨N_br, _, hNbr⟩ := exists_N_const_mul_log_pow_le_rpow (C := 1) (δ := (14 / 1000 : ℝ) * certEps0) (mul_pos (by norm_num) hEpsPos) 2
  obtain ⟨N_v, _, hNv⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 2 * (K_V + K_M) / (α_lam ^ 2)) (δ := (46 / 1000 : ℝ) * certEps0) (mul_pos (by norm_num) hEpsPos) 2
  obtain ⟨N_ps, _, hNps⟩ := exists_N_const_le_rpow
    (C := C_psite / (tol_c / 6)) (δ := (96 / 100 : ℝ) * certEps0) (mul_pos (by norm_num) hEpsPos)
  obtain ⟨N_qd, _, hNqd⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_quad / (tol_c / 6)) (δ := 1) one_pos 2
  let N_eul : ℕ := Nat.ceil (C_eul / (tol_c / 6)) + 1
  obtain ⟨N_bias, _, hNbias⟩ := exists_N_poly_mul_exp_neg_sqLog_lt
    (C := 8) (p := 2) (c := 1) (ε := α_lam) (by norm_num) (by norm_num) one_pos hAlphaLamPos
  obtain ⟨N_g1, _, hNg1⟩ := exists_N_const_le_rpow
    (C := 48 / ((1 - certGloCoreRelTol) * c_cell)) (δ := (9 / 100000 : ℝ) * certEps0) (mul_pos (by norm_num) hEpsPos)
  obtain ⟨N_g2, _, hNg2⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 48 / ((1 - certGloCoreRelTol) * c_qRef)) (δ := (8601 / 10000 : ℝ) * certEps0) (mul_pos (by norm_num) hEpsPos) 2
  have hEtaDiffPos : 0 < (999 / 10000 : ℝ) * certEps0 - p.eta1 := by
    have h1 : p.eta1 < 0.0001 * p.eps0 := p.eta1_lt_eps0_div_10000
    rw [hpEps] at h1; linarith only [h1, hEpsPos]
  obtain ⟨N_g3, _, hNg3⟩ := exists_N_const_le_rpow
    (C := (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) / 0.40)
    (δ := (999 / 10000 : ℝ) * certEps0 - p.eta1) hEtaDiffPos
  let N_graz : ℕ := max N_g1 (max N_g2 N_g3)
  let N_sub : ℕ :=
    max (max (max N_base N_sz) (max N_log N_Δ))
        (max (max N_br N_v) (max (max N_ps N_qd) (max (max N_eul N_bias) N_graz)))
  refine ⟨N_sub, le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun n hnGe hn => ?_⟩
  have hnBase : N_base ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe))
  have hnSz : N_sz ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe))
  have hnLog : N_log ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe))
  have hnΔ : N_Δ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe))
  have hnBr : N_br ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe))
  have hnV : N_v ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe))
  have hnPs : N_ps ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnQd : N_qd ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnEul : N_eul ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))))
  have hnBias : N_bias ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))))
  have hnGraz : N_graz ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnG1 : N_g1 ≤ n := le_trans (le_max_left _ _) hnGraz
  have hnG2 : N_g2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGraz)
  have hnG3 : N_g3 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGraz)
  have hn3 : 3 ≤ n := le_trans hNbase3 hnBase
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnPos]
    have h3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith only [Real.exp_one_lt_three, h3R]
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith only [hLogGe1]
  have hLogSqGe1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe1]
  have hNPos : 0 < Nat.floor (certMass * (n : ℝ)) := by
    apply Nat.floor_pos.mpr
    have h3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    unfold certMass; linarith
  have hNLe2n : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ 2 * (n : ℝ) :=
    le_trans (Nat.floor_le (mul_nonneg (by unfold certMass; norm_num) hnPos.le))
      (by have hM2 : certMass ≤ 2 := by unfold certMass; norm_num
          nlinarith only [hM2, hnPos])
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have h1 : (10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnSz)
    have h2 := (div_le_iff₀ (mul_pos (by norm_num) hEpsDirPos)).mp h1
    linarith only [h2]
  intro RB2 rStop δ_Y hδ0 hδSmall hCovAb hCovInv hCovCore hCovLiveSubst hCovHaz hCovCone hCovGrz hCovSub hB3Pt
  rcases hBaseAll n hnBase hn with ⟨hQSlLive, hActBase, hTgtLt1, hLineSum, hGeomAll⟩
  have hCalGraz :
      48 / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((9 / 100000 : ℝ) * certEps0) ∧
      16 * (extMomentOrder n : ℝ) / ((1 - certGloCoreRelTol) * c_qRef) ≤
        (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) ∧
      (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) * (RB2 : ℝ) *
        ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) ≤ 0.40 := by
    have h1mPos : 0 < 1 - certGloCoreRelTol := by linarith only [certGloCoreRelTol_le_quarter]
    refine ⟨hNg1 n hnG1, ?_, ?_⟩
    · have hsLe : (extMomentOrder n : ℝ) ≤ 3 * (Real.log (n : ℝ)) ^ 2 := by
        have h0 := extMomentOrder_le_sq_log_add_two hn3; nlinarith only [h0, hLogGe1]
      calc 16 * (extMomentOrder n : ℝ) / ((1 - certGloCoreRelTol) * c_qRef)
          ≤ 16 * (3 * (Real.log (n : ℝ)) ^ 2) / ((1 - certGloCoreRelTol) * c_qRef) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsLe (by norm_num)) (mul_pos h1mPos hcRef).le
        _ = (48 / ((1 - certGloCoreRelTol) * c_qRef)) * (Real.log (n : ℝ)) ^ 2 := by ring
        _ ≤ (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) := hNg2 n hnG2
    · have hRB2Le : (RB2 : ℝ) ≤ (n : ℝ) ^ p.eta1 := Nat.floor_le (Real.rpow_nonneg hnPos.le _)
      have hMul : (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) ≤
          0.40 * ((n : ℝ) ^ ((999 / 10000 : ℝ) * certEps0 - p.eta1)) := by
        have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.40)).mp (hNg3 n hnG3); linarith only [this]
      calc (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) * (RB2 : ℝ) *
            ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0))
          ≤ (0.40 * ((n : ℝ) ^ ((999 / 10000 : ℝ) * certEps0 - p.eta1))) * ((n : ℝ) ^ p.eta1) *
            ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) := by
            have h1 := mul_le_mul hMul hRB2Le (Nat.cast_nonneg _)
              (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hnPos _).le)
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPos.le _)
        _ = 0.40 * (((n : ℝ) ^ ((999 / 10000 : ℝ) * certEps0 - p.eta1) * (n : ℝ) ^ p.eta1) *
            (n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) := by ring
        _ = 0.40 := by
            rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
            have hE0 : (999 / 10000 : ℝ) * certEps0 - p.eta1 + p.eta1 + -(999 / 10000 : ℝ) * certEps0 = 0 := by ring
            rw [hE0, Real.rpow_zero, mul_one]
  have hQCellAll : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1).A_cur k,
        c_cell * ((n : ℝ) ^ 2) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c ≤
          concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c ∧
        c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c := fun k hk c hc => by
    refine ⟨?_, (hActBase k hk c hc).2.1⟩
    have hEq : concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c =
        (((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
          ∏ d' : PaperBand1DirIdx p.R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d'.1 (c.band1Band d')) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c := by
      unfold concreteQRef concreteQRefGen concreteQHatGen; ring
    rw [hEq]; exact mul_le_mul_of_nonneg_right (hActBase k hk c hc).1 (Real.exp_pos _).le
  -- Invoke `concretePaperSpecFull_band1LineSubstParamsValid_of_pointwiseY`!
  refine concretePaperSpecFull_band1LineSubstParamsValid_of_pointwiseY hn3 hM hDiv80k
    hC0Pos.le (by norm_num) hEtaPos.le hDirCap hMSize hnSize rStop ?_
  intro l c hcMem hcLive hcSubst
  set A := latticeLinePts l.dir l.toLatticeIntercept ∩ paperRefinedCellPts hn p.R0 M_dir c
  have hACardGe : (n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0) ≤ (A.card : ℝ) := hcSubst
  have hACardPos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hnPos _) hACardGe
  have hANE : A.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hACardPos)
  have hCellNE : (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 := by
    intro h0
    have hEmp : paperRefinedCellPts hn p.R0 M_dir c = ∅ := Finset.card_eq_zero.mp h0
    have hAEmp : A = ∅ := by dsimp only [A]; rw [hEmp, Finset.inter_empty]
    exact hANE.ne_empty hAEmp
  have hACardLeN : (A.card : ℝ) ≤ (n : ℝ) := by
    have h1 : A.card ≤ n := by
      calc A.card ≤ (latticeLinePts l.dir l.toLatticeIntercept).card :=
            Finset.card_le_card Finset.inter_subset_left
        _ ≤ n := card_latticeLinePts_le_n l.dir_ne_zero l.toLatticeIntercept
    exact_mod_cast h1
  refine ⟨hCellNE, hANE, ?_⟩
  -- Define all 14 scalar witnesses for `(l, c)`!
  let L_ch : ℝ := (Real.log (n : ℝ)) ^ 2
  let R_F : ℝ := (n : ℝ) ^ ((8 / 10 : ℝ) * certEps0)
  let B_geom : ℝ := 1 + (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)
  let M_v : ℝ := D * (A.card : ℝ) * (R1_c / (n : ℝ))
  let M_t : ℝ := (A.card : ℝ) * ((K_h + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)))
  let B_raw : ℝ := B_geom + D + (2 * M_v + L_ch) + (2 * M_t + L_ch)
  let Δ_max : ℝ := K_Δ * (Real.log (n : ℝ) / (n : ℝ))
  let U_open : ℝ := 3 * (A.card : ℝ)
  let B_scale : ℝ := U_open * Δ_max
  let qSl_min : ℝ := (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))
  let A_max : ℝ := (A.card : ℝ)
  let B3_rate : ℝ := B3_c * (Real.log (n : ℝ) / (n : ℝ))
  let stepRate : ℝ := D * (R1_c / (n : ℝ)) + (K_h + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
  let V_max : ℝ := (2 * (n : ℝ)) * ((B_raw / qSl_min + B_scale) * (2 * U_open * stepRate + B_scale))
  let lam : ℝ := α_lam * (A.card : ℝ)
  let E_drift : ℝ := (tol_c / 2) * (A.card : ℝ)
  let p_site : ℝ := (4 / (3 * c_cell)) / (((n : ℝ) ^ 2) * qSl_min)
  let E_b3_sum : ℝ := δ_Y
  -- Positivity & basic bounds
  have hQSlMinPos : 0 < qSl_min := Real.rpow_pos_of_pos hnPos _
  have hΔMaxPos : 0 < Δ_max := mul_pos hKΔPos (div_pos hLogPos hnPos)
  have hΔMaxLeQ : Δ_max ≤ 1 / 4 := by
    have h1 := hNΔ n hnΔ; rw [Real.rpow_one] at h1
    dsimp only [Δ_max]; rw [show K_Δ * (Real.log (n : ℝ) / (n : ℝ)) = (K_Δ * Real.log (n : ℝ)) / (n : ℝ) by ring]
    rw [div_le_iff₀ hnPos]; linarith only [h1]
  have hMv0 : 0 ≤ M_v := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hACardPos.le) (div_nonneg hR1cPos.le hnPos.le)
  have hMt0 : 0 ≤ M_t := mul_nonneg hACardPos.le (mul_nonneg hKhADPos.le (div_nonneg hLogPos.le hnPos.le))
  have hBrawPos : 0 < B_raw := by
    have hBg : 0 < B_geom := add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hnPos.le _)
    have hD0 : 0 ≤ D := Nat.cast_nonneg _
    have hL0 : 0 ≤ L_ch := sq_nonneg _
    dsimp only [B_raw]; linarith only [hBg, hD0, hMv0, hMt0, hL0]
  have hBscNN : 0 ≤ B_scale := mul_nonneg (mul_nonneg (by norm_num) hACardPos.le) hΔMaxPos.le
  have hB3NN : 0 ≤ B3_rate := mul_nonneg (by dsimp only [B3_c]; unfold certAlphaDiscDerivMax; norm_num) (div_nonneg hLogPos.le hnPos.le)
  have hUNN : 0 ≤ U_open := mul_nonneg (by norm_num) hACardPos.le
  have hStepRatePos : 0 < stepRate := by
    have h1 : 0 ≤ D * (R1_c / (n : ℝ)) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hR1cPos.le hnPos.le)
    have h2 : 0 < (K_h + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) :=
      mul_pos hKhADPos (div_pos hLogPos hnPos)
    dsimp only [stepRate]; linarith only [h1, h2, hB3NN]
  have hVPos : 0 < V_max := mul_pos (mul_pos (by norm_num) hnPos)
    (mul_pos (add_pos_of_pos_of_nonneg (div_pos hBrawPos hQSlMinPos) hBscNN)
      (add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) (mul_pos (by norm_num) hACardPos)) hStepRatePos) hBscNN))
  have hLamPos : 0 < lam := mul_pos hAlphaLamPos hACardPos
  have hpSite0 : 0 ≤ p_site := div_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hcCell.le))
    (mul_nonneg (sq_nonneg _) hQSlMinPos.le)
  have hEdrift0 : 0 ≤ E_drift := mul_nonneg (div_nonneg hTolPos.le (by norm_num)) hACardPos.le
  -- Bound `B_raw / qSl_min + B_scale ≤ (K_braw + 6 K_Δ) * n^{1 - 0.946 ε₀}` and `V_max` for Freedman `hRatio`!
  have hPowGe1 : (1 : ℝ) ≤ (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) :=
    Real.one_le_rpow hn1 (mul_nonneg (by norm_num) hEpsPos.le)
  have hLog2Le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) := by
    have := hNbr n hnBr; rwa [one_mul] at this
  have hLogLe : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) :=
    le_trans (by nlinarith only [hLogGe1]) hLog2Le
  have hBrawLe : B_raw ≤ K_braw * ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) := by
    have hMvLe : M_v ≤ D * R1_c := by
      dsimp only [M_v]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hACardLeN (div_nonneg hR1cPos.le hnPos.le)) (Nat.cast_nonneg D_nat)
      have h2 : D * ((n : ℝ) * (R1_c / (n : ℝ))) = D * R1_c := by field_simp [hnPos.ne']
      linarith only [h1, h2]
    have hMtLe : M_t ≤ (K_h + certAlphaDiscDerivMax) * Real.log (n : ℝ) := by
      dsimp only [M_t]
      have h1 := mul_le_mul_of_nonneg_right hACardLeN
        (mul_nonneg hKhADPos.le (div_nonneg hLogPos.le hnPos.le))
      have h2 : (n : ℝ) * ((K_h + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) =
          (K_h + certAlphaDiscDerivMax) * Real.log (n : ℝ) := by field_simp [hnPos.ne']
      linarith only [h1, h2]
    have h1 := mul_le_mul_of_nonneg_left hPowGe1 (Nat.cast_nonneg D_nat)
    have h2 := mul_le_mul_of_nonneg_left hPowGe1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg D_nat)) hR1cPos.le)
    have h3 := mul_le_mul_of_nonneg_left hLogLe (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hKhADPos.le)
    dsimp only [B_raw, B_geom, L_ch, K_braw]
    linarith only [hPowGe1, hLog2Le, hMvLe, hMtLe, h1, h2, h3]
  have hBnormLe : B_raw / qSl_min + B_scale ≤ (K_braw + 6 * K_Δ) * ((n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) := by
    have hDiv : B_raw / qSl_min ≤ K_braw * ((n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) := by
      dsimp only [qSl_min]; rw [div_eq_mul_inv, ← Real.rpow_neg hnPos.le, neg_neg]
      have h1 := mul_le_mul_of_nonneg_right hBrawLe (Real.rpow_pos_of_pos hnPos (1 - (96 / 100 : ℝ) * certEps0)).le
      rw [mul_assoc, ← Real.rpow_add hnPos] at h1
      have hExpEq : (14 / 1000 : ℝ) * certEps0 + (1 - (96 / 100 : ℝ) * certEps0) =
          1 - (946 / 1000 : ℝ) * certEps0 := by ring
      rwa [hExpEq] at h1
    have hBscLe : B_scale ≤ 6 * K_Δ * ((n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) := by
      have h1 : B_scale ≤ 3 * K_Δ * Real.log (n : ℝ) := by
        dsimp only [B_scale, U_open, Δ_max]
        have hA := mul_le_mul_of_nonneg_right hACardLeN (div_nonneg hLogPos.le hnPos.le)
        have hEq : (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) = Real.log (n : ℝ) := by field_simp [hnPos.ne']
        have hA' : (A.card : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ≤ Real.log (n : ℝ) := by linarith only [hA, hEq]
        have hM3 := mul_le_mul_of_nonneg_left hA' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hKΔPos.le)
        linarith only [hM3]
      have hLogLt : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) :=
        le_trans hLogLe (Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num))
      have h3 := mul_le_mul_of_nonneg_left hLogLt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hKΔPos.le)
      have hP0 : 0 ≤ 3 * K_Δ * ((n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) :=
        mul_nonneg (mul_nonneg (by norm_num) hKΔPos.le) (Real.rpow_pos_of_pos hnPos _).le
      linarith only [h1, h3, hP0]
    linarith only [hDiv, hBscLe]
  -- Discharge Freedman `hRatio`!
  have hRatio : R_F * (2 * (V_max + 2 * (B_raw / qSl_min + B_scale) * lam / 3)) ≤ lam ^ 2 := by
    have hStepLe : stepRate ≤ K_step * (Real.log (n : ℝ) / (n : ℝ)) := by
      have hInv : (1 : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right hLogGe1 hnPos.le
      have hDR1 : D * (R1_c / (n : ℝ)) ≤ D * R1_c * (Real.log (n : ℝ) / (n : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hInv (mul_nonneg (Nat.cast_nonneg D_nat) hR1cPos.le)
        have hEq : D * R1_c * ((1 : ℝ) / (n : ℝ)) = D * (R1_c / (n : ℝ)) := by ring
        linarith only [h1, hEq]
      dsimp only [stepRate, B3_rate, B3_c, K_step]
      linarith only [hDR1]
    have hInnerLe : 2 * U_open * stepRate + B_scale ≤
        (6 * K_step + 6 * K_Δ) * (A.card : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hStepLe (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hUNN)
      dsimp only [U_open, B_scale, Δ_max]
      have h3NN : 0 ≤ 3 * K_Δ * (A.card : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKΔPos.le) hACardPos.le) (div_nonneg hLogPos.le hnPos.le)
      linarith only [h1, h3NN]
    have hVLe : V_max ≤ K_V * (A.card : ℝ) * ((n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) * Real.log (n : ℝ) := by
      have hMul := mul_le_mul hBnormLe hInnerLe
        (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hUNN) hStepRatePos.le) hBscNN)
        (mul_nonneg (by linarith only [hKbrawPos, hKΔPos] : 0 ≤ K_braw + 6 * K_Δ) (Real.rpow_pos_of_pos hnPos _).le)
      have hMul2 := mul_le_mul_of_nonneg_left hMul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hnPos.le)
      have hAlg : (2 * (n : ℝ)) * (((K_braw + 6 * K_Δ) * (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) *
          ((6 * K_step + 6 * K_Δ) * (A.card : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))) =
          (K_V / 2) * (A.card : ℝ) * ((n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) * Real.log (n : ℝ) := by
        dsimp only [K_V]; field_simp [hnPos.ne']; ring
      have hHalf : 0 ≤ (K_V / 2) * (A.card : ℝ) * ((n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) * Real.log (n : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hKbrawPos, hKΔPos] : 0 ≤ K_braw + 6 * K_Δ)) (by linarith only [hKstepPos, hKΔPos] : 0 ≤ 6 * K_step + 6 * K_Δ)) (by norm_num)) hACardPos.le) (Real.rpow_pos_of_pos hnPos _).le) hLogPos.le
      dsimp only [V_max]; linarith only [hMul2, hAlg, hHalf]
    have hMLe : 2 * (B_raw / qSl_min + B_scale) * lam / 3 ≤
        K_M * (A.card : ℝ) * ((n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) * Real.log (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hBnormLe hLamPos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have hCoef0 : 0 ≤ (4 / 3 : ℝ) * (K_braw + 6 * K_Δ) * α_lam * ((A.card : ℝ) * (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hKbrawPos, hKΔPos] : 0 ≤ K_braw + 6 * K_Δ)) hAlphaLamPos.le)
          (mul_nonneg hACardPos.le (Real.rpow_pos_of_pos hnPos _).le)
      have h3 := mul_le_mul_of_nonneg_left hLogGe1 hCoef0
      have hPos23 : 0 ≤ (2 / 3 : ℝ) * (K_braw + 6 * K_Δ) * α_lam * ((A.card : ℝ) * (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hKbrawPos, hKΔPos] : 0 ≤ K_braw + 6 * K_Δ)) hAlphaLamPos.le)
          (mul_nonneg hACardPos.le (Real.rpow_pos_of_pos hnPos _).le)
      dsimp only [K_M, lam]; linarith only [h2, h3, hPos23]
    have hSumVM : 2 * (V_max + 2 * (B_raw / qSl_min + B_scale) * lam / 3) ≤
        2 * (K_V + K_M) * (A.card : ℝ) * ((n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) * Real.log (n : ℝ) := by
      linarith only [hVLe, hMLe]
    have hRFLHS := mul_le_mul_of_nonneg_left hSumVM (Real.rpow_pos_of_pos hnPos ((8 / 10 : ℝ) * certEps0)).le
    have hN1 : 2 * (K_V + K_M) / (α_lam ^ 2) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ ((46 / 1000 : ℝ) * certEps0) :=
      hNv n hnV
    have hN2 : 2 * (K_V + K_M) * Real.log (n : ℝ) ≤ α_lam ^ 2 * ((n : ℝ) ^ ((46 / 1000 : ℝ) * certEps0)) := by
      have hLog1 : 2 * (K_V + K_M) * Real.log (n : ℝ) ≤ 2 * (K_V + K_M) * (Real.log (n : ℝ)) ^ 2 := by
        have hKVM : 0 ≤ 2 * (K_V + K_M) := by
          have h1 : 0 ≤ K_V := mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hKbrawPos, hKΔPos])) (by linarith only [hKstepPos, hKΔPos])
          have h2 : 0 ≤ K_M := mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hKbrawPos, hKΔPos])) hAlphaLamPos.le
          linarith only [h1, h2]
        exact mul_le_mul_of_nonneg_left (by nlinarith only [hLogGe1]) hKVM
      have hM := mul_le_mul_of_nonneg_right hN1 (sq_pos_of_pos hAlphaLamPos).le
      have hCancel : 2 * (K_V + K_M) / α_lam ^ 2 * (Real.log (n : ℝ)) ^ 2 * α_lam ^ 2 =
          2 * (K_V + K_M) * (Real.log (n : ℝ)) ^ 2 := by field_simp [(sq_pos_of_pos hAlphaLamPos).ne']
      linarith only [hLog1, hM, hCancel]
    have hPowComb : (n : ℝ) ^ ((8 / 10 : ℝ) * certEps0) * (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) *
        (n : ℝ) ^ ((46 / 1000 : ℝ) * certEps0) = (n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0) := by
      rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
    have hMulA := mul_le_mul_of_nonneg_right hN2
      (mul_nonneg hACardPos.le (mul_nonneg (Real.rpow_pos_of_pos hnPos ((8 / 10 : ℝ) * certEps0)).le
        (Real.rpow_pos_of_pos hnPos (1 - (946 / 1000 : ℝ) * certEps0)).le))
    have hAlg1 : R_F * (2 * (K_V + K_M) * (A.card : ℝ) * ((n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) * Real.log (n : ℝ)) =
        2 * (K_V + K_M) * Real.log (n : ℝ) * ((A.card : ℝ) * ((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0) *
          (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0))) := by dsimp only [R_F]; ring
    have hAlg2 : α_lam ^ 2 * (n : ℝ) ^ ((46 / 1000 : ℝ) * certEps0) * ((A.card : ℝ) *
        ((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0) * (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0))) =
        α_lam ^ 2 * (A.card : ℝ) * ((n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0)) := by
      rw [← hPowComb]; ring
    have hEnd := mul_le_mul_of_nonneg_left hACardGe (mul_nonneg (sq_pos_of_pos hAlphaLamPos).le hACardPos.le)
    have hLamSq : α_lam ^ 2 * (A.card : ℝ) * (A.card : ℝ) = lam ^ 2 := by dsimp only [lam]; ring
    dsimp only [R_F] at hAlg1 ⊢
    linarith only [hRFLHS, hAlg1, hMulA, hAlg2, hEnd, hLamSq]
  -- Assemble all 14 witnesses into `hPerLC`!
  refine ⟨B_geom, M_v, M_t, B_raw, B_scale, qSl_min, A_max, B3_rate, U_open, V_max, lam, E_drift, p_site, E_b3_sum,
    hBrawPos, hBscNN, hQSlMinPos, hB3NN, hUNN, hVPos, hLamPos, hpSite0, hEdrift0, hδ0,
    ?_, hRatio, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- `hQSlLo`
    intro j hj hjEx; exact hQSlLive c hcLive (j + 1) (Nat.succ_le_of_lt hj) hjEx
  · -- `hBrawGe`
    have hCardO : (Fintype.card (OtherDir l.dirIdx) : ℝ) ≤ D := by
      dsimp only [D, D_nat]; exact_mod_cast Fintype.card_subtype_le _
    dsimp only [B_raw]; linarith only [hCardO]
  · -- `hMv`
    have hCard := card_otherBand1LinesMeeting_le l.dirIdx A
    have hCast : ((otherBand1LinesMeeting l.dirIdx A).card : ℝ) ≤ D * (A.card : ℝ) := by
      dsimp only [D, D_nat]; exact_mod_cast hCard
    exact mul_le_mul_of_nonneg_right hCast (div_nonneg hR1cPos.le hnPos.le)
  · -- `hVarBudget`
    dsimp only [V_max]
    exact mul_le_mul_of_nonneg_right hNLe2n
      (mul_nonneg (add_nonneg (div_nonneg hBrawPos.le hQSlMinPos.le) hBscNN)
        (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hUNN) hStepRatePos.le) hBscNN))
  · -- `hGoodState`
    intro j hj hjEx ω hjI _ spec st
    have hNotStop : ∀ m : Fin (Nat.floor (certMass * (n : ℝ)) + 1), m.1 ≤ j → ¬ rStop m (pathPrefix ω m) :=
      fun m hm hF => by
        have hLe : prefixStop rStop ω ≤ m.1 :=
          (firstFailure_le_iff (fun t => rStop t (pathPrefix ω t)) m).mpr ⟨m, le_rfl, hF⟩
        omega
    let jF : Fin (Nat.floor (certMass * (n : ℝ)) + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
    have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
    have hNotCoreJ : ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
      hCovCore jF (pathPrefix ω jF) (hNotStop jF le_rfl)
    have hNotMacroJ : ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
      fun h => hNotCoreJ (Or.inl h)
    have hNotLiveSubstJ : ¬ ruleGloBand1LiveSubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
      hCovLiveSubst jF (pathPrefix ω jF) (hNotStop jF le_rfl)
    have hNotHazJ : ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 jF (pathPrefix ω jF) :=
      hCovHaz jF (pathPrefix ω jF) (hNotStop jF le_rfl)
    have hNotConeJ : ¬ ruleExtConeJump p.R0 jF (pathPrefix ω jF) :=
      hCovCone jF (pathPrefix ω jF) (hNotStop jF le_rfl)
    have hNotGrzJ : ¬ ruleExtBand2CornerGrazing hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
      hCovGrz jF (pathPrefix ω jF) (hNotStop jF le_rfl)
    have hNotSubJ : ¬ ruleExtBand2SubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
      hCovSub jF (pathPrefix ω jF) (hNotStop jF le_rfl)
    have hNotB2LineJ : ¬ ruleExtBand2LineBound spec p.R0 RB2 ((21 / 10 : ℝ) * 165000) jF (pathPrefix ω jF) :=
      not_ruleExtBand2Parts_implies_not_ruleExtBand2LineBound hn3 p.R0 M_dir RB2 hR0Pos hcCell hcRef
        hCalGraz hGeomAll hQCellAll hNotMacroJ hNotGrzJ hNotSubJ
    have hNotEmptyJ : ¬ ruleGloOpenLower spec concreteEmptyThresh jF (pathPrefix ω jF) :=
      not_ruleGloOpenLower_of_not_gloCore hn p.R0 M_dir RB2 p.C0 165000 p.eta1
        (fun k hk c' hc' => (hActBase k hk c' hc').2.2) jF (pathPrefix ω jF) hNotCoreJ
    have hNotSlackJ : ¬ ruleGloBand1Slack spec jF (pathPrefix ω jF) :=
      not_ruleGloBand1Slack_of_not_gloCore hn p.R0 M_dir RB2 p.C0 165000 p.eta1
        (fun k hk c' hc' => (hActBase k hk c' hc').2.2)
        hTgtLt1 hLineSum jF (pathPrefix ω jF) hNotCoreJ
    have hAbFalse : st.aborted = false := by
      have hNotAb : ¬ ruleStateAborted jF (pathPrefix ω jF) := hCovAb jF (pathPrefix ω jF) (hNotStop jF le_rfl)
      unfold ruleStateAborted at hNotAb; rw [hPtJ] at hNotAb; exact Bool.eq_false_iff.mpr hNotAb
    have hInvJ : FullBand1Invariant spec st := by
      have hNotInv : ¬ ruleNotBand1Inv hn (M_dir := M_dir) (RB2 := RB2) p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
        hCovInv jF (pathPrefix ω jF) (hNotStop jF le_rfl)
      unfold ruleNotBand1Inv at hNotInv; rw [hPtJ] at hNotInv; exact (not_not.mp hNotInv).1
    have hNonemptyJ : ∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0 := by
      intro c' hc' h0; apply hNotEmptyJ
      refine ⟨hj, c', hc', ?_⟩; rw [hPtJ, h0, Nat.cast_zero]; unfold concreteEmptyThresh; norm_num
    -- Pre-closure geometric jump bound `≤ B_geom`:
    have hGeomJ : ∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
        w ∉ latticeLinePts l.dir l.toLatticeIntercept ∨ st.lineState l = 0 →
        (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤ B_geom := by
      intro c' _ w hw hNoCl
      have hwO : w ∈ st.openSet := (Finset.mem_inter.mp hw).1
      have hDisj : w ∉ latticeLinePts l.dir l.toLatticeIntercept ∨
          st.placed ∩ latticeLinePts l.dir l.toLatticeIntercept = ∅ := by
        rcases hNoCl with hNotL | hState0
        · exact Or.inl hNotL
        · right
          exact Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
            rcases Finset.mem_inter.mp hp with ⟨hpPl, hpL⟩
            have h1 := hInvJ.2 l p hpPl hpL
            rw [hState0] at h1
            exact absurd h1 (by decide)
      have hG := card_line_geomBlocked_le_of_not_coneJump (A := A) l.dir_ne_zero l.toLatticeIntercept
        Finset.inter_subset_left hNotConeJ (by rw [hPtJ]; exact hwO) (by rw [hPtJ]; exact hDisj)
      dsimp only at hG; rw [hPtJ] at hG; exact hG
    -- Thinning expectation cap `≤ M_t`:
    have hMtJ : ((st.openSet ∩ A).card : ℝ) *
        ((20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) ≤ M_t :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
        (mul_nonneg hKhADPos.le (div_nonneg hLogPos.le hnPos.le))
    -- Exact intercept-band equality `b = c.band1Band l.dirIdx`:
    have hbEq : Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ) = c.band1Band l.dirIdx := by
      rcases hANE with ⟨u₀, hu₀⟩
      have hu₀L : paperBand1InterceptInt l.dir (u₀.1.1 : ℤ) (u₀.2.1 : ℤ) = l.paperIntercept :=
        (paperBand1Line_mem_iff l u₀).mp (Finset.mem_inter.mp hu₀).1
      have hu₀C : Int.ediv (paperBand1InterceptInt l.dir (u₀.1.1 : ℤ) (u₀.2.1 : ℤ) * (M_dir : ℤ)) (n : ℤ) =
          c.band1Band l.dirIdx :=
        congrFun (congrArg PaperRefinedCell.band1Band (Finset.mem_filter.mp (Finset.mem_inter.mp hu₀).2).2) l.dirIdx
      rw [← hu₀L]; exact hu₀C
    set q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 j c
    set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 (j + 1) c
    have hq0Pos : 0 < q0 := Real.exp_pos _
    have hq1Pos : 0 < q1 := Real.exp_pos _
    set Δex :=
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 j c) * Real.log (n : ℝ)
    have hΔexBounds : 0 ≤ Δex ∧ Δex ≤ Δ_max := by
      have hQ := concreteAlphaTotGen_step_sub_left_le hn3 p.R0 M_dir RB2 (C0 := p.C0) (uMax := 165000) (eta1 := p.eta1) j c
      have hKhEq : concreteHLowMax p.C0 165000 p.eta1 n j = K_h * (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold concreteHLowMax; dsimp only [K_h]; ring
      have hBarLe : concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c ≤ certAlphaDiscDerivMax := by
        unfold concreteAlphaDiscDerivBarGen finsetMaxReal
        split_ifs with hNe
        · exact Finset.sup'_le hNe _ fun v' _ => concreteAlphaDiscDerivGen_le_const hn3 p.R0 M_dir RB2 hj.le v'
        · unfold certAlphaDiscDerivMax; norm_num
      have hBarNN := concreteAlphaDiscDerivBarGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c
      have hLipLe : (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) ≤
          certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) := by
        have hSq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
        have h1 : Real.log (n : ℝ) / ((n : ℝ) ^ 2) ≤ Real.log (n : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_left hLogPos.le hnPos hSq
        have hL0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
        nlinarith only [h1, hL0, div_nonneg hLogPos.le hnPos.le]
      have hLoNN : 0 ≤ concreteHLowMax p.C0 165000 p.eta1 n j := by rw [hKhEq]; exact mul_nonneg hKh0 (div_nonneg hLogPos.le hnPos.le)
      have hBNN : 0 ≤ concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ)) :=
        mul_nonneg hBarNN (div_nonneg hLogPos.le hnPos.le)
      have hBUp := mul_le_mul_of_nonneg_right hBarLe (div_nonneg hLogPos.le hnPos.le)
      constructor
      · linarith only [hQ.1, hLoNN, hBNN]
      · dsimp only [Δ_max, K_Δ]; rw [hKhEq] at hQ; linarith only [hQ.2, hBUp, hLipLe]
    have hq0Eq : q0 = q1 * Real.exp Δex := by
      dsimp only [q0, q1, Δex]; unfold concreteQSlHatGen; rw [← Real.exp_add]; congr 1; ring
    have hq1Eq : q1 = q0 * Real.exp (-Δex) := by
      dsimp only [q0, q1, Δex]; unfold concreteQSlHatGen; rw [← Real.exp_add]; congr 1; ring
    have hExpΔLe : Real.exp Δex ≤ 3 / 2 := by
      have hB := Real.exp_bound (x := Δex) (n := 2) (by rw [abs_of_nonneg hΔexBounds.1]; linarith only [hΔexBounds.2, hΔMaxLeQ]) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hB
      have hU := (abs_le.mp hB).2; rw [abs_of_nonneg hΔexBounds.1] at hU
      have hΔQ : Δex ≤ 1 / 4 := le_trans hΔexBounds.2 hΔMaxLeQ
      nlinarith only [hU, hΔexBounds.1, hΔQ]
    -- Open-count cap `|(st.openSet ∩ A)| ≤ U_open * q1`:
    have hOpenLeU : ((st.openSet ∩ A).card : ℝ) ≤ U_open * q1 := by
      by_cases hOpenLine : (st.lineState l).1 < 2
      · have hNotGt : ¬ ((1 + certGloCoreRelTol) *
            (((spec.cellPts c ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c).card : ℝ)) *
            (concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 j c /
              band1BetaTotStep M_dir n j l.dir (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ))) <
            ((st.openSet ∩ spec.cellPts c ∩ spec.linePts l).card : ℝ)) := by
          intro hGt; apply hNotLiveSubstJ
          exact ⟨hj, l, by rw [hPtJ]; exact hOpenLine, c, hcMem, hcLive, hjEx, hcSubst, by rw [hPtJ]; exact hGt⟩
        push Not at hNotGt
        have hSetEq : st.openSet ∩ A = st.openSet ∩ spec.cellPts c ∩ spec.linePts l := by
          dsimp only [A]; change st.openSet ∩ (spec.linePts l ∩ spec.cellPts c) = _; ext u; simp only [Finset.mem_inter]; tauto
        have hAEq : spec.cellPts c ∩ spec.linePts l = A := Finset.inter_comm _ _
        have hProdDivLe1 : (∏ d' : PaperBand1DirIdx p.R0,
              band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                (certStageOfStep n) M_dir n j d'.1 (c.band1Band d')) /
            band1BetaTotStep M_dir n j l.dir (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)) ≤ 1 := by
          rw [hbEq]
          have hSplit := Finset.mul_prod_erase (Finset.univ : Finset (PaperBand1DirIdx p.R0))
            (fun d' => band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n j d'.1 (c.band1Band d')) (Finset.mem_univ l.dirIdx)
          have hβPos : 0 < band1BetaTotStep M_dir n j l.dir (c.band1Band l.dirIdx) :=
            betaTotOf_band1ParamOfLoad_pos _
          have hRestLe1 : (∏ d' ∈ Finset.univ.erase l.dirIdx,
              band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                (certStageOfStep n) M_dir n j d'.1 (c.band1Band d')) ≤ 1 :=
            Finset.prod_le_one₀ (fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le)
              (fun _ _ => betaTotOf_band1ParamOfLoad_le_one _)
          rw [← hSplit]; change (band1BetaTotStep M_dir n j l.dir (c.band1Band l.dirIdx) * _) / _ ≤ 1
          rw [mul_div_cancel_left₀ _ hβPos.ne']; exact hRestLe1
        have hCellPos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hCellNE)
        have hRefSimpl : (((spec.cellPts c ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c).card : ℝ)) *
            (concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 j c /
              band1BetaTotStep M_dir n j l.dir (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ))) ≤
            (A.card : ℝ) * q0 := by
          rw [hAEq]
          change ((A.card : ℝ) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) * _ ≤ _
          set β : ℝ := band1BetaTotStep M_dir n j l.dir (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ))
          have hβPos : 0 < β := betaTotOf_band1ParamOfLoad_pos _
          unfold concreteQRef concreteQRefGen concreteQHatGen
          set N_c : ℝ := ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)
          have hNcNe : N_c ≠ 0 := hCellPos.ne'
          set P_b : ℝ := ∏ d' : PaperBand1DirIdx p.R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n j d'.1 (c.band1Band d')
          have hEq : ((A.card : ℝ) / N_c) * ((N_c * (P_b * q0)) / β) =
              (A.card : ℝ) * ((P_b / β) * q0) := by
            field_simp [hNcNe, hβPos.ne']
          rw [hEq]
          exact mul_le_mul_of_nonneg_left (by have := mul_le_mul_of_nonneg_right hProdDivLe1 hq0Pos.le; rwa [one_mul] at this) hACardPos.le
        have hTolLe2 : 1 + certGloCoreRelTol ≤ 2 := by linarith only [certGloCoreRelTol_le_quarter]
        have h1 : ((st.openSet ∩ A).card : ℝ) ≤ 2 * ((A.card : ℝ) * q0) := by
          rw [hSetEq]
          have hT0 : 0 ≤ 1 + certGloCoreRelTol := by linarith only [certGloCoreRelTol_pos]
          calc ((st.openSet ∩ spec.cellPts c ∩ spec.linePts l).card : ℝ)
              ≤ (1 + certGloCoreRelTol) * ((A.card : ℝ) * q0) := by
                rw [mul_assoc] at hNotGt
                exact le_trans hNotGt (mul_le_mul_of_nonneg_left hRefSimpl hT0)
            _ ≤ 2 * ((A.card : ℝ) * q0) := mul_le_mul_of_nonneg_right hTolLe2 (mul_nonneg hACardPos.le hq0Pos.le)
        calc ((st.openSet ∩ A).card : ℝ)
            ≤ 2 * ((A.card : ℝ) * (q1 * Real.exp Δex)) := by rw [← hq0Eq]; exact h1
          _ ≤ 2 * ((A.card : ℝ) * (q1 * (3 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExpΔLe hq1Pos.le) hACardPos.le) (by norm_num)
          _ = U_open * q1 := by dsimp only [U_open]; ring
      · have hEq2 : st.lineState l = 2 := by
          have hLe2 : (st.lineState l).1 ≤ 2 := Nat.le_of_lt_succ (st.lineState l).2
          exact Fin.ext (by omega)
        have hEmp : st.openSet ∩ A = ∅ := by
          ext u; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
          rintro ⟨huO, huA⟩
          exact Finset.disjoint_left.mp (hInvJ.1 l hEq2) huO (Finset.mem_inter.mp huA).1
        rw [hEmp, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg hUNN hq1Pos.le
    -- Scale-jump bound `≤ B_scale`:
    have hScaleJ : ∀ σ' : OtherSig l.dirIdx,
        |1 / q1 - 1 / q0| * ((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ) ≤ B_scale := by
      intro σ'
      have hInv : |1 / q1 - 1 / q0| ≤ Δex / q1 := by
        have hId : 1 / q1 - 1 / q0 = (1 - Real.exp (-Δex)) / q1 := by
          rw [hq1Eq]; have hENe : Real.exp (-Δex) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hq0Pos.ne', hENe]
        rw [hId, abs_div, abs_of_pos hq1Pos]
        have hExpLo : 1 - Δex ≤ Real.exp (-Δex) := by linarith only [Real.add_one_le_exp (-Δex)]
        have hExpHi : Real.exp (-Δex) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hΔexBounds.1])
        have hAbs : |1 - Real.exp (-Δex)| ≤ Δex :=
          abs_le.mpr ⟨by linarith only [hExpHi, hΔexBounds.1], by linarith only [hExpLo]⟩
        exact div_le_div_of_nonneg_right hAbs hq1Pos.le
      have hSubCard : ((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ) ≤ U_open * q1 :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) hOpenLeU
      calc |1 / q1 - 1 / q0| * ((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ)
          ≤ (Δex / q1) * (U_open * q1) := mul_le_mul hInv hSubCard (Nat.cast_nonneg _) (div_nonneg hΔexBounds.1 hq1Pos.le)
        _ = U_open * Δex := by field_simp [hq1Pos.ne']
        _ ≤ U_open * Δ_max := mul_le_mul_of_nonneg_left hΔexBounds.2 hUNN
        _ = B_scale := rfl
    -- Per-site Band-2, thinning, Band-3, `p_site`, and `δ_Y` bounds:
    have hSiteRatesJ : ∀ u ∈ st.openSet ∩ A,
        band2DelProb spec j st u ≤ spec.hLowMax j ∧
        (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
        band3DelProb spec j st u ≤ B3_rate ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') {u} ≤ p_site ∧
        |band3DelProb spec j st u -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ))| ≤ E_b3_sum := by
      intro u hu
      have huO : u ∈ st.openSet := (Finset.mem_inter.mp hu).1
      have hB2Lt := not_ruleExtBand2_implies_band2DelProb_lt_hLowMax (by omega) p.R0 M_dir RB2
        hC0Pos (by norm_num) hEtaPos jF hj (pathPrefix ω jF) hNotB2LineJ hNotHazJ u
      dsimp only at hB2Lt; rw [hPtJ] at hB2Lt
      have hB2NN : 0 ≤ band2DelProb spec j st u :=
        (realHitProb_bounds (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c')
          (band2KillerSet spec st u) (spec.hp0 j) (spec.hpSum j).le).1
      have hPSubLe := concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le u
      have hSumLe1 : spec.hLowMax j + spec.pSub j u ≤ 1 := by
        have hKhEq : concreteHLowMax p.C0 165000 p.eta1 n j = K_h * (Real.log (n : ℝ) / (n : ℝ)) := by
          unfold concreteHLowMax; dsimp only [K_h]; ring
        have h1 : spec.hLowMax j + spec.pSub j u ≤ Δ_max := by
          change concreteHLowMax p.C0 165000 p.eta1 n j + concretePSub hn p.R0 M_dir RB2 j u ≤ _
          rw [hKhEq]; dsimp only [Δ_max, K_Δ]
          have hL0 : 0 ≤ certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) :=
            mul_nonneg (by unfold certAlphaDiscStepLip; norm_num) (div_nonneg hLogPos.le hnPos.le)
          linarith only [hPSubLe, hL0]
        linarith only [h1, hΔMaxLeQ]
      have hB3Diff := hB3Pt j hj ω hjI u huO
      have hB3Le : band3DelProb spec j st u ≤ B3_rate := by
        have hHi := (abs_le.mp hB3Diff).2
        have hAD := concreteAlphaDiscDerivGen_le_const hn3 p.R0 M_dir RB2 hj.le u
        have hδLe : δ_Y ≤ Real.log (n : ℝ) / (n : ℝ) := by
          have h1 : δ_Y ≤ 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
            rw [le_div_iff₀ (mul_pos hnPos (sq_pos_of_pos hLogPos))]
            have := mul_le_mul_of_nonneg_right hδSmall (sq_nonneg (Real.log (n : ℝ)))
            rw [one_div_mul_cancel (sq_pos_of_pos hLogPos).ne'] at this
            linarith only [this]
          have h2 : 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤ Real.log (n : ℝ) / (n : ℝ) := by
            rw [div_le_div_iff₀ (mul_pos hnPos (sq_pos_of_pos hLogPos)) hnPos]
            have hL3 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hLogGe1, hLogSqGe1]
            nlinarith only [hL3, hnPos]
          linarith only [h1, h2]
        have hMul := mul_le_mul_of_nonneg_right hAD (div_nonneg hLogPos.le hnPos.le)
        dsimp only [B3_rate, B3_c]; linarith only [hHi, hMul, hδLe]
      have hSiteLe : realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') {u} ≤ p_site := by
        have hEqSing : realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') {u} =
            ∑ c' ∈ spec.A_cur j,
              if u ∈ st.openSet ∩ spec.cellPts c' then
                spec.pCell j c' / ((st.openSet ∩ spec.cellPts c').card : ℝ)
              else 0 := by
          unfold realHitProb
          refine Finset.sum_congr rfl fun c' hc' => ?_
          rw [if_neg (hNonemptyJ c' hc')]
          by_cases huIn : u ∈ st.openSet ∩ spec.cellPts c'
          · rw [if_pos huIn]
            have hInter : ({u} : Finset (Fin n × Fin n)) ∩ (st.openSet ∩ spec.cellPts c') = {u} :=
              Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr huIn)
            rw [hInter, Finset.card_singleton, Nat.cast_one]; ring
          · rw [if_neg huIn]
            have hInter : ({u} : Finset (Fin n × Fin n)) ∩ (st.openSet ∩ spec.cellPts c') = ∅ :=
              Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr huIn)
            rw [hInter, Finset.card_empty, Nat.cast_zero, zero_div, mul_zero]
        rw [hEqSing]
        have hExt := not_ruleGloCore_implies_sitePlaceProb_le_extPStep hn p.R0 M_dir RB2 p.C0 165000 p.eta1
          hcCell jF hj (pathPrefix ω jF) hNotCoreJ (fun c' hc' => (hActBase j hj c' hc').1) u
        dsimp only at hExt; rw [hPtJ] at hExt
        refine le_trans hExt ?_
        unfold extPStep
        split_ifs with hEx
        · let c₀ := Classical.choose hEx
          have hc₀P := paperRefinedCell_active_properties hj (Classical.choose_spec hEx).1
          have hQGe := hQSlLive c₀ hc₀P.2.2.1 j hj.le hc₀P.2.2.2
          exact div_le_div_of_nonneg_left (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hcCell.le))
            (mul_pos (sq_pos_of_pos hnPos) hQSlMinPos)
            (mul_le_mul_of_nonneg_left hQGe (sq_nonneg _))
        · exact hpSite0
      exact ⟨hB2Lt.le, by linarith only [hB2NN, hSumLe1], hB3Le, hSiteLe, hB3Diff⟩
    -- Band-1 slack on open lines:
    have hSlackJ : ∀ l' : PaperBand1LineIdx n p.R0, (st.lineState l').1 < 2 →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l') ≤
          spec.targetRate j l' ∧
        spec.targetRate j l' ≤ 1 ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l') < 1 := by
      intro l' hlOpen
      have hTgt := hTgtLt1 j hj l'
      have hNotBad : ¬ (spec.targetRate j l' <
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l') ∨
          1 ≤ realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l')) :=
        fun hBad => hNotSlackJ ⟨hj, l', by rw [hPtJ]; exact hlOpen, by rw [hPtJ]; exact hBad⟩
      push Not at hNotBad
      exact ⟨hNotBad.1, hTgt.le, hNotBad.2⟩
    exact ⟨hAbFalse, hNonemptyJ, hGeomJ, hMtJ, hOpenLeU, hScaleJ, hSiteRatesJ, hSlackJ⟩
  · -- `hDriftBud`: `(N : ℝ) * (U_open * (E_b3_sum + detSite + Δ² + stepLip) + 4*Δ*D*R1*U_open + (2^{D-1}+2*2^D)*|A|*(D*e1+(D*stepB)²)) ≤ E_drift`!
    dsimp only
    set Δ_c : ℝ := (20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) *
      (Real.log (n : ℝ) / (n : ℝ))
    have hΔcLe : Δ_c ≤ Δ_max := by
      have hLipDiv : certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ certAlphaDiscStepLip := by
        have hL0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
        exact div_le_self hL0 (by nlinarith only [hn1])
      have hSum : 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ K_Δ := by
        dsimp only [K_Δ, K_h]; linarith only [hLipDiv]
      exact mul_le_mul_of_nonneg_right hSum (div_nonneg hLogPos.le hnPos.le)
    refine ⟨hNPos, le_trans hΔcLe (by linarith only [hΔMaxLeQ]), ?_⟩
    have hTol6Pos : (0 : ℝ) < tol_c / 6 := div_pos hTolPos (by norm_num)
    -- Bound 1: `2 * n * (U_open * δ_Y) ≤ (tol_c / 6) * |A|`
    have hPart1 : 2 * (n : ℝ) * (U_open * δ_Y) ≤ (tol_c / 6) * (A.card : ℝ) := by
      have hLogBig : 36 / tol_c ≤ (Real.log (n : ℝ)) ^ 2 := by
        have hCeil : Real.exp (Real.sqrt (36 / tol_c)) ≤ (n : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right 10 _) hnLog))
        have hSqrtLe : Real.sqrt (36 / tol_c) ≤ Real.log (n : ℝ) := by
          calc Real.sqrt (36 / tol_c) = Real.log (Real.exp (Real.sqrt (36 / tol_c))) := (Real.log_exp _).symm
            _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hCeil
        have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hSqrtLe 2
        rwa [Real.sq_sqrt (div_nonneg (by norm_num) hTolPos.le)] at hSq
      have hδBud : 6 * (n : ℝ) * δ_Y ≤ tol_c / 6 := by
        have h1 : 1 / (Real.log (n : ℝ)) ^ 2 ≤ tol_c / 36 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hLogPos) (by norm_num)]
          have := (div_le_iff₀ hTolPos).mp hLogBig; linarith only [this]
        linarith only [hδSmall, h1]
      have hMul := mul_le_mul_of_nonneg_right hδBud hACardPos.le
      dsimp only [U_open]; linarith only [hMul]
    -- Bound 2: `2 * n * (U_open * (detSite + Δ_c² + stepLip + 4 * Δ_c * D * R1)) ≤ (tol_c / 3) * |A|`
    set sL : ℝ := Real.log (n : ℝ) / (n : ℝ)
    have hsLPos : 0 < sL := div_pos hLogPos hnPos
    have hRateSplit :
        detSiteDriftErrBudget D p_site (R1_c / (n : ℝ)) (H_c * sL) B3_rate (P_c * sL) twoPowD +
        Δ_c ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) +
        4 * Δ_c * (D * (R1_c / (n : ℝ))) ≤
        (D + D * D + twoPowD * (D + D * D)) * p_site + (C_quad / 12) * sL ^ 2 := by
      have hInvLeLog : (1 : ℝ) / (n : ℝ) ≤ sL := div_le_div_of_nonneg_right hLogGe1 hnPos.le
      have hR1Le : R1_c / (n : ℝ) ≤ R1_c * sL := by
        have h1 := mul_le_mul_of_nonneg_left hInvLeLog hR1cPos.le
        have hEq : R1_c / (n : ℝ) = R1_c * ((1 : ℝ) / (n : ℝ)) := by ring
        rw [hEq]; exact h1
      have hDetMono :
          detSiteDriftErrBudget D p_site (R1_c / (n : ℝ)) (H_c * sL) (B3_c * sL) (P_c * sL) twoPowD ≤
          detSiteDriftErrBudget D p_site (R1_c * sL) (H_c * sL) (B3_c * sL) (P_c * sL) twoPowD := by
        unfold detSiteDriftErrBudget
        have hR10 : 0 ≤ R1_c / (n : ℝ) := div_nonneg hR1cPos.le hnPos.le
        have hR1Sq : (R1_c / (n : ℝ)) ^ 2 ≤ (R1_c * sL) ^ 2 := pow_le_pow_left₀ hR10 hR1Le 2
        have hH0 : 0 ≤ H_c * sL := mul_nonneg hKh0 hsLPos.le
        have hB30' : 0 ≤ B3_c * sL := mul_nonneg (by dsimp only [B3_c]; unfold certAlphaDiscDerivMax; norm_num) hsLPos.le
        have hP0 : 0 ≤ P_c * sL := mul_nonneg (by dsimp only [P_c]; unfold certAlphaDiscDerivMax; norm_num) hsLPos.le
        have hD0 : 0 ≤ D := Nat.cast_nonneg _
        have h1 : (H_c * sL + B3_c * sL) * (D * (R1_c / (n : ℝ))) ≤ (H_c * sL + B3_c * sL) * (D * (R1_c * sL)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR1Le hD0) (by linarith only [hH0, hB30'])
        have h2 : (H_c * sL + P_c * sL) * (D * (R1_c / (n : ℝ)) + H_c * sL + B3_c * sL) ≤
            (H_c * sL + P_c * sL) * (D * (R1_c * sL) + H_c * sL + B3_c * sL) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hD0, hR1Le]) (by linarith only [hH0, hP0])
        have h3 : (3 * (H_c * sL) + B3_c * sL + 3 * D * (R1_c / (n : ℝ)) + 2 * (P_c * sL)) * (R1_c / (n : ℝ)) ≤
            (3 * (H_c * sL) + B3_c * sL + 3 * D * (R1_c * sL) + 2 * (P_c * sL)) * (R1_c * sL) :=
          mul_le_mul (by nlinarith only [hD0, hR1Le]) hR1Le hR10 (by nlinarith only [hH0, hB30', hP0, hD0, hR10, hR1Le])
        have h4 : D * (p_site + (3 * (H_c * sL) + B3_c * sL + 3 * D * (R1_c / (n : ℝ)) + 2 * (P_c * sL)) * (R1_c / (n : ℝ))) +
            D * D * (p_site + 3 * (R1_c / (n : ℝ)) ^ 2) ≤
            D * (p_site + (3 * (H_c * sL) + B3_c * sL + 3 * D * (R1_c * sL) + 2 * (P_c * sL)) * (R1_c * sL)) +
            D * D * (p_site + 3 * (R1_c * sL) ^ 2) := by nlinarith only [hD0, h3, hR1Sq]
        have h5 := mul_le_mul_of_nonneg_left h4 hTwoPowPos.le
        nlinarith only [hD0, h1, h2, hR1Sq, h5]
      have hΔc0 : 0 ≤ Δ_c := mul_nonneg (by
        have h1 : 0 < certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; norm_num
        have h2 : 0 ≤ certAlphaDiscStepLip / (2 * (n : ℝ)) := div_nonneg (by unfold certAlphaDiscStepLip; norm_num) (mul_nonneg (by norm_num) hnPos.le)
        linarith only [hKh0, h1, h2]) hsLPos.le
      have hΔSq : Δ_c ^ 2 ≤ (K_Δ * sL) ^ 2 := pow_le_pow_left₀ hΔc0 hΔcLe 2
      have hLip : (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) ≤ (certAlphaDiscStepLip / 2) * sL ^ 2 := by
        have h1 : Real.log (n : ℝ) / ((n : ℝ) ^ 2) ≤ (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (by nlinarith only [hLogGe1]) (sq_nonneg _)
        rw [show sL ^ 2 = (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2) by dsimp only [sL]; ring]
        exact mul_le_mul_of_nonneg_left h1 (by unfold certAlphaDiscStepLip; norm_num)
      have hExt4 : 4 * Δ_c * (D * (R1_c / (n : ℝ))) ≤ 4 * K_Δ * (D * R1_c) * sL ^ 2 := by
        have h1 : 4 * Δ_c ≤ 4 * (K_Δ * sL) := by linarith only [hΔcLe]
        have h2 : D * (R1_c / (n : ℝ)) ≤ D * (R1_c * sL) := mul_le_mul_of_nonneg_left hR1Le (Nat.cast_nonneg _)
        have hMul := mul_le_mul h1 h2 (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hR1cPos.le hnPos.le))
          (mul_nonneg (by norm_num) (mul_nonneg hKΔPos.le hsLPos.le))
        have hEq : (4 * (K_Δ * sL)) * (D * (R1_c * sL)) = 4 * K_Δ * (D * R1_c) * sL ^ 2 := by ring
        linarith only [hMul, hEq]
      have hAlg : detSiteDriftErrBudget D p_site (R1_c * sL) (H_c * sL) (B3_c * sL) (P_c * sL) twoPowD +
          (K_Δ * sL) ^ 2 + (certAlphaDiscStepLip / 2) * sL ^ 2 + 4 * K_Δ * (D * R1_c) * sL ^ 2 =
          (D + D * D + twoPowD * (D + D * D)) * p_site + (C_quad / 12) * sL ^ 2 := by
        unfold detSiteDriftErrBudget; dsimp only [C_quad]; ring
      dsimp only [B3_rate]
      linarith only [hDetMono, hΔSq, hLip, hExt4, hAlg]
    have hPart2 : 2 * (n : ℝ) * (U_open *
          (detSiteDriftErrBudget D p_site (R1_c / (n : ℝ)) (H_c * sL) B3_rate (P_c * sL) twoPowD +
            Δ_c ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
          (4 * Δ_c * (D * (R1_c / (n : ℝ)))) * U_open) ≤ (tol_c / 6) * (A.card : ℝ) := by
      have hPsitePart : 6 * (n : ℝ) * ((D + D * D + twoPowD * (D + D * D)) * p_site) ≤ tol_c / 12 := by
        have hEq : 6 * (n : ℝ) * ((D + D * D + twoPowD * (D + D * D)) * p_site) =
            (C_psite / 2) / ((n : ℝ) ^ ((96 / 100 : ℝ) * certEps0)) := by
          dsimp only [C_psite, p_site, qSl_min]
          rw [Real.rpow_neg hnPos.le, Real.rpow_sub hnPos, Real.rpow_one]
          field_simp [hnPos.ne', (Real.rpow_pos_of_pos hnPos ((96 / 100 : ℝ) * certEps0)).ne']; ring
        rw [hEq, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
        have hPs := hNps n hnPs
        have h1 := (div_le_iff₀ hTol6Pos).mp hPs
        linarith only [h1]
      have hQuadPart : 6 * (n : ℝ) * ((C_quad / 12) * sL ^ 2) ≤ tol_c / 12 := by
        have hQd := hNqd n hnQd; rw [Real.rpow_one] at hQd
        have hEq : 6 * (n : ℝ) * ((C_quad / 12) * sL ^ 2) = ((C_quad / 2) * (Real.log (n : ℝ)) ^ 2) / (n : ℝ) := by
          dsimp only [sL]; field_simp [hnPos.ne']; ring
        rw [hEq, div_le_iff₀ hnPos]
        have hQd' : C_quad * (Real.log (n : ℝ)) ^ 2 / (tol_c / 6) ≤ (n : ℝ) := by
          simpa only [div_mul_eq_mul_div] using hQd
        have h1 := (div_le_iff₀ hTol6Pos).mp hQd'
        linarith only [h1]
      have hMul := mul_le_mul_of_nonneg_left hRateSplit (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (mul_nonneg hnPos.le hACardPos.le))
      have hAlgL : 2 * (n : ℝ) * (U_open *
            (detSiteDriftErrBudget D p_site (R1_c / (n : ℝ)) (H_c * sL) B3_rate (P_c * sL) twoPowD +
              Δ_c ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
            (4 * Δ_c * (D * (R1_c / (n : ℝ)))) * U_open) =
          6 * (n : ℝ) * (A.card : ℝ) *
            (detSiteDriftErrBudget D p_site (R1_c / (n : ℝ)) (H_c * sL) B3_rate (P_c * sL) twoPowD +
              Δ_c ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) +
              4 * Δ_c * (D * (R1_c / (n : ℝ)))) := by dsimp only [U_open]; ring
      have hBud : 6 * (n : ℝ) * ((D + D * D + twoPowD * (D + D * D)) * p_site + (C_quad / 12) * sL ^ 2) ≤ tol_c / 6 := by
        linarith only [hPsitePart, hQuadPart]
      have hBudA := mul_le_mul_of_nonneg_right hBud hACardPos.le
      have hAlgR : 6 * (n : ℝ) * (A.card : ℝ) * ((D + D * D + twoPowD * (D + D * D)) * p_site + (C_quad / 12) * sL ^ 2) =
          6 * (n : ℝ) * ((D + D * D + twoPowD * (D + D * D)) * p_site + (C_quad / 12) * sL ^ 2) * (A.card : ℝ) := by ring
      linarith only [hMul, hAlgL, hBudA, hAlgR]
    -- Bound 3: `2 * n * ((2^{D-1} + 2*2^D) * |A| * (D*e1 + (D*stepB)²)) ≤ (tol_c / 6) * |A|`
    let e1 : ℝ := 4 * (L_rate / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L_rate / (c_cap * (n : ℝ)) + e1
    have hPart3 : 2 * (n : ℝ) * (((Fintype.card (OtherSig l.dirIdx) : ℝ) + 2 * twoPowD) * (A.card : ℝ) *
          (D * e1 + (D * stepB) ^ 2)) ≤ (tol_c / 6) * (A.card : ℝ) := by
      have hDm1Le : (Fintype.card (OtherSig l.dirIdx) : ℝ) ≤ twoPowD := by
        have hCard : Fintype.card (OtherSig l.dirIdx) ≤ Fintype.card (Band1StateSig p.R0) := by
          unfold OtherSig Band1StateSig
          simp only [Fintype.card_fun, Fintype.card_bool]
          exact Nat.pow_le_pow_right (by decide) (Fintype.card_subtype_le _)
        dsimp only [twoPowD]; exact_mod_cast hCard
      have he1Eq : e1 = (4 * L_rate ^ 2 / c_cap) / ((n : ℝ) ^ 2) := by dsimp only [e1]; ring
      have h4L2NN : 0 ≤ 4 * L_rate ^ 2 / c_cap := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hcCapPos.le
      have he1Le : e1 ≤ (4 * L_rate ^ 2 / c_cap) / (n : ℝ) := by
        rw [he1Eq]; exact div_le_div_of_nonneg_left h4L2NN hnPos (by nlinarith only [hn1])
      have hStepLe : stepB ≤ (2 * L_rate / c_cap + 4 * L_rate ^ 2 / c_cap) / (n : ℝ) := by
        dsimp only [stepB]; rw [show 2 * L_rate / (c_cap * (n : ℝ)) = (2 * L_rate / c_cap) / (n : ℝ) by ring, add_div]
        linarith only [he1Le]
      have hStepSq : (D * stepB) ^ 2 ≤ ((D * (2 * L_rate / c_cap + 4 * L_rate ^ 2 / c_cap)) ^ 2) / ((n : ℝ) ^ 2) := by
        have h1 : D * stepB ≤ (D * (2 * L_rate / c_cap + 4 * L_rate ^ 2 / c_cap)) / (n : ℝ) :=
          calc D * stepB ≤ D * ((2 * L_rate / c_cap + 4 * L_rate ^ 2 / c_cap) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hStepLe (Nat.cast_nonneg D_nat)
            _ = _ := by ring
        have he1NN : 0 ≤ e1 := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hcCapPos.le
        have hStepNN : 0 ≤ stepB := add_nonneg (div_nonneg (mul_nonneg (by norm_num) hLratePos.le) (mul_nonneg hcCapPos.le hnPos.le)) he1NN
        have hSq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hStepNN) h1 2
        rwa [div_pow] at hSq
      have hInner : D * e1 + (D * stepB) ^ 2 ≤
          (D * (4 * L_rate ^ 2 / c_cap) + (D * (2 * L_rate / c_cap + 4 * L_rate ^ 2 / c_cap)) ^ 2) / ((n : ℝ) ^ 2) := by
        rw [add_div, he1Eq, show D * ((4 * L_rate ^ 2 / c_cap) / ((n : ℝ) ^ 2)) = (D * (4 * L_rate ^ 2 / c_cap)) / ((n : ℝ) ^ 2) by ring]
        exact add_le_add le_rfl hStepSq
      have hInnerNN : 0 ≤ D * e1 + (D * stepB) ^ 2 :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hcCapPos.le)) (sq_nonneg _)
      have hCoef : 2 * (n : ℝ) * (((Fintype.card (OtherSig l.dirIdx) : ℝ) + 2 * twoPowD) * (A.card : ℝ)) ≤
          6 * (n : ℝ) * twoPowD * (A.card : ℝ) := by
        have h1 : (Fintype.card (OtherSig l.dirIdx) : ℝ) + 2 * twoPowD ≤ 3 * twoPowD := by linarith only [hDm1Le]
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hACardPos.le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hnPos.le)
        linarith only [h2]
      have hStep1 := mul_le_mul hCoef hInner hInnerNN (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hnPos.le) hTwoPowPos.le) hACardPos.le)
      have hAlg : 6 * (n : ℝ) * twoPowD * (A.card : ℝ) *
          ((D * (4 * L_rate ^ 2 / c_cap) + (D * (2 * L_rate / c_cap + 4 * L_rate ^ 2 / c_cap)) ^ 2) / ((n : ℝ) ^ 2)) =
          (C_eul / (n : ℝ)) * (A.card : ℝ) := by dsimp only [C_eul]; field_simp [hnPos.ne']
      have hCeil : C_eul / (tol_c / 6) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnEul)
      have hCLe : C_eul / (n : ℝ) ≤ tol_c / 6 := by
        rw [div_le_iff₀ hnPos]
        have := (div_le_iff₀ hTol6Pos).mp hCeil; linarith only [this]
      have hMulA := mul_le_mul_of_nonneg_right hCLe hACardPos.le
      have hLHS : 2 * (n : ℝ) * (((Fintype.card (OtherSig l.dirIdx) : ℝ) + 2 * twoPowD) * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2)) =
          (2 * (n : ℝ) * (((Fintype.card (OtherSig l.dirIdx) : ℝ) + 2 * twoPowD) * (A.card : ℝ))) * (D * e1 + (D * stepB) ^ 2) := by ring
      linarith only [hLHS, hStep1, hAlg, hMulA]
    -- Combine `N ≤ 2 * n` with `hPart1`, `hPart2`, `hPart3`!
    have hBodyNN : 0 ≤ U_open * (E_b3_sum + detSiteDriftErrBudget D p_site (R1_c / (n : ℝ)) (H_c * sL) B3_rate (P_c * sL) twoPowD +
          Δ_c ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
        4 * Δ_c * (D * (R1_c / (n : ℝ))) * U_open +
        ((Fintype.card (OtherSig l.dirIdx) : ℝ) + 2 * twoPowD) * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := by
      have hDet0 := detSiteDriftErrBudget_nonneg_glo (Nat.cast_nonneg D_nat) hpSite0 (div_nonneg hR1cPos.le hnPos.le)
        (mul_nonneg hKh0 hsLPos.le) hB3NN (mul_nonneg hADPos.le hsLPos.le) hTwoPowPos.le
      have hΔc0 : 0 ≤ Δ_c := mul_nonneg (by
        have h2 : 0 ≤ certAlphaDiscStepLip / (2 * (n : ℝ)) := div_nonneg (by unfold certAlphaDiscStepLip; norm_num) (mul_nonneg (by norm_num) hnPos.le)
        linarith only [hKhADPos, h2]) hsLPos.le
      have h1 : 0 ≤ U_open * (E_b3_sum + detSiteDriftErrBudget D p_site (R1_c / (n : ℝ)) (H_c * sL) B3_rate (P_c * sL) twoPowD +
          Δ_c ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) :=
        mul_nonneg hUNN (add_nonneg (add_nonneg (add_nonneg hδ0 hDet0) (sq_nonneg _))
          (mul_nonneg (by unfold certAlphaDiscStepLip; norm_num) (div_nonneg hLogPos.le (sq_nonneg _))))
      have h2 : 0 ≤ 4 * Δ_c * (D * (R1_c / (n : ℝ))) * U_open :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΔc0) (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hR1cPos.le hnPos.le))) hUNN
      have h3 : 0 ≤ ((Fintype.card (OtherSig l.dirIdx) : ℝ) + 2 * twoPowD) * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) :=
        mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hTwoPowPos.le)) hACardPos.le)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hcCapPos.le)) (sq_nonneg _))
      linarith only [h1, h2, h3]
    have hNMul := mul_le_mul_of_nonneg_right hNLe2n hBodyNN
    change (Nat.floor (certMass * (n : ℝ)) : ℝ) *
        (U_open * (E_b3_sum + detSiteDriftErrBudget D p_site (R1_c / (n : ℝ)) (H_c * sL) B3_rate (P_c * sL) twoPowD +
            Δ_c ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
          4 * Δ_c * (D * (R1_c / (n : ℝ))) * U_open +
          ((Fintype.card (OtherSig l.dirIdx) : ℝ) + 2 * twoPowD) * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2)) ≤ E_drift
    dsimp only [E_drift, E_b3_sum] at hNMul ⊢
    have hDist2n : 2 * (n : ℝ) *
        (U_open * (δ_Y + detSiteDriftErrBudget D p_site (R1_c / (n : ℝ)) (H_c * sL) B3_rate (P_c * sL) twoPowD +
            Δ_c ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
          4 * Δ_c * (D * (R1_c / (n : ℝ))) * U_open +
          ((Fintype.card (OtherSig l.dirIdx) : ℝ) + 2 * twoPowD) * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2)) =
        2 * (n : ℝ) * (U_open * δ_Y) +
        2 * (n : ℝ) * (U_open *
          (detSiteDriftErrBudget D p_site (R1_c / (n : ℝ)) (H_c * sL) B3_rate (P_c * sL) twoPowD +
            Δ_c ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
          (4 * Δ_c * (D * (R1_c / (n : ℝ)))) * U_open) +
        2 * (n : ℝ) * (((Fintype.card (OtherSig l.dirIdx) : ℝ) + 2 * twoPowD) * (A.card : ℝ) *
          (D * e1 + (D * stepB) ^ 2)) := by ring
    linarith only [hNMul, hDist2n, hPart1, hPart2, hPart3]
  · -- `hBarrierAbsorb`
    intro k hkN _
    set N := Nat.floor (certMass * (n : ℝ))
    set p_bad : ℝ := 2 * Real.exp (-L_ch)
    set bias : ℝ := (N : ℝ) * (A_max / qSl_min + B_scale) * p_bad
    set M_max : ℝ := (Fintype.card (OtherSig l.dirIdx) : ℝ) * (lam + bias)
    set B_tot : ℝ := (1 + 2 * R_tot) * M_max + E_drift
    have hBiasLe : bias ≤ lam := by
      have hInvQ : 1 / qSl_min ≤ (n : ℝ) := by
        dsimp only [qSl_min]; rw [one_div, ← Real.rpow_neg hnPos.le, neg_neg]
        calc (n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      have hBscLeAN : B_scale ≤ (A.card : ℝ) * (n : ℝ) := by
        dsimp only [B_scale, U_open]
        have h1 : 3 * Δ_max ≤ (n : ℝ) := by linarith only [hΔMaxLeQ, hn1]
        have hMul := mul_le_mul_of_nonneg_left h1 hACardPos.le
        linarith only [hMul]
      have hSumLe : A_max / qSl_min + B_scale ≤ 2 * (A.card : ℝ) * (n : ℝ) := by
        have h1 : A_max / qSl_min ≤ (A.card : ℝ) * (n : ℝ) := by
          dsimp only [A_max]; rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hInvQ hACardPos.le
        linarith only [h1, hBscLeAN]
      have hNb := hNbias n hnBias; rw [Real.rpow_two] at hNb
      calc bias ≤ (2 * (n : ℝ)) * (2 * (A.card : ℝ) * (n : ℝ)) * p_bad := by
            dsimp only [bias]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hNLe2n hSumLe (add_nonneg (div_nonneg hACardPos.le hQSlMinPos.le) hBscNN)
                (mul_nonneg (by norm_num) hnPos.le))
              (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        _ = (8 * ((n : ℝ) ^ 2) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2))) * (A.card : ℝ) := by
            dsimp only [p_bad, L_ch]; ring
        _ ≤ α_lam * (A.card : ℝ) := mul_le_mul_of_nonneg_right hNb.le hACardPos.le
        _ = lam := rfl
    have hBtotLe : B_tot ≤ tol_c * (A.card : ℝ) := by
      have hDm1Le : (Fintype.card (OtherSig l.dirIdx) : ℝ) ≤ twoPowD := by
        have hCard : Fintype.card (OtherSig l.dirIdx) ≤ Fintype.card (Band1StateSig p.R0) := by
          unfold OtherSig Band1StateSig; simp only [Fintype.card_fun, Fintype.card_bool]
          exact Nat.pow_le_pow_right (by decide) (Fintype.card_subtype_le _)
        dsimp only [twoPowD]; exact_mod_cast hCard
      have hR1Pos : 0 < 1 + 2 * R_tot := by linarith only [hRtot0]
      have hMmaxLe : M_max ≤ twoPowD * (2 * lam) :=
        mul_le_mul hDm1Le (by linarith only [hBiasLe]) (add_nonneg hLamPos.le (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (div_nonneg hACardPos.le hQSlMinPos.le) hBscNN)) (mul_nonneg (by norm_num) (Real.exp_pos _).le))) hTwoPowPos.le
      have h1 := mul_le_mul_of_nonneg_left hMmaxLe hR1Pos.le
      have hSimp : (1 + 2 * R_tot) * (twoPowD * (2 * lam)) = (tol_c / 4) * (A.card : ℝ) := by
        dsimp only [lam, α_lam]; field_simp [hR1Pos.ne', hTwoPowPos.ne']; ring
      dsimp only [B_tot, E_drift]; linarith only [h1, hSimp, mul_nonneg hTolPos.le hACardPos.le]
    have hProdBetaGe : c_beta ≤ ∏ d' : PaperBand1DirIdx p.R0,
        band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          (certStageOfStep n) M_dir n k d'.1 (c.band1Band d') := by
      have hEach : ∀ d' : PaperBand1DirIdx p.R0,
          (0.225 * certEpsDir : ℝ) ≤ band1BetaTotStepGen (gridTreeGet certStageGrid)
            (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d'.1 (c.band1Band d') := fun d' => by
        unfold band1BetaTotStepGen
        apply betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _)
        have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize d' (c.band1Band d')
        have hMono : band1CumLoadStep M_dir n k d'.1 (c.band1Band d') ≤
            band1CumLoadStep M_dir n N d'.1 (c.band1Band d') := by
          unfold band1CumLoadStep band1CumLoadStepGen
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN.le)
              fun i _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (div_nonneg zero_le_one hnPos.le)
        rw [show (45 / 100 : ℝ) = (0.45 : ℝ) by norm_num] at hEnd
        exact le_trans hMono hEnd
      have hP := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (PaperBand1DirIdx p.R0)))
        (fun _ _ => by unfold certEpsDir; norm_num) (fun d' _ => hEach d')
      rw [Finset.prod_const, Finset.card_univ] at hP; exact hP
    set qSlK := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c
    have hqSlKPos : 0 < qSlK := Real.exp_pos _
    set β : ℝ := band1BetaTotStep M_dir n k l.dir (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ))
    have hβPos : 0 < β := betaTotOf_band1ParamOfLoad_pos _
    have hβLe1 : β ≤ 1 := betaTotOf_band1ParamOfLoad_le_one _
    have hCellPos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hCellNE)
    have hRefDivGe : c_beta * (A.card : ℝ) * qSlK ≤
        ((A.card : ℝ) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) *
          (concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c / β) := by
      unfold concreteQRef concreteQRefGen concreteQHatGen
      have hCancel : ((A.card : ℝ) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) *
          ((((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
            ((∏ d' : PaperBand1DirIdx p.R0,
                band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  (certStageOfStep n) M_dir n k d'.1 (c.band1Band d')) * qSlK)) / β) =
          (A.card : ℝ) * ((∏ d' : PaperBand1DirIdx p.R0,
              band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                (certStageOfStep n) M_dir n k d'.1 (c.band1Band d')) * qSlK) / β := by
        field_simp [hCellPos.ne', hβPos.ne']
      rw [hCancel]
      have hNumGe : c_beta * (A.card : ℝ) * qSlK ≤ (A.card : ℝ) * ((∏ d' : PaperBand1DirIdx p.R0,
          band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            (certStageOfStep n) M_dir n k d'.1 (c.band1Band d')) * qSlK) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hProdBetaGe hACardPos.le) hqSlKPos.le
        linarith only [this]
      exact le_trans hNumGe ((le_div_iff₀ hβPos).mpr (mul_le_of_le_one_right
        (mul_nonneg hACardPos.le (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) hqSlKPos.le)) hβLe1))
    have hMul1 := mul_le_mul_of_nonneg_left hBtotLe hqSlKPos.le
    have hMul2 := mul_le_mul_of_nonneg_left hRefDivGe certGloCoreRelTol_pos.le
    have hEqT : qSlK * (tol_c * (A.card : ℝ)) = certGloCoreRelTol * (c_beta * (A.card : ℝ) * qSlK) := by
      dsimp only [tol_c]; ring
    linarith only [hMul1, hMul2, hEqT]

/-- Shared deterministic base invariants for `concretePaperSpecFull` at `uMax = 165000`
    (lower-bounding active cell cardinality, `concreteQRef`, `targetRate < 1`, line intersection
    sums, and Band-2 substantial-cell geometry). -/
theorem exists_N_band2_base_invariants (R0 M_dir : ℕ) (hR0 : 0 < R0) (hM : 0 < M_dir)
    (hDiv80k : 80000 ∣ M_dir) (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    {C0 eta1 : ℝ} (_hC0 : 0 ≤ C0) (_hEta : 0 ≤ eta1)
    {N_qSl : ℕ} (hNqSl3 : 3 ≤ N_qSl)
    (hQSlLive : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ eta1)
      ∀ c : PaperRefinedCell R0, paperRefinedCellIsLive R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n R0 c →
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 165000 eta1 k c) :
    ∃ (c_cell : ℝ) (hcCellPos : 0 < c_cell) (N_base : ℕ), 3 ≤ N_base ∧
      ∀ n ≥ N_base, ∀ (hn : 0 < n),
        let RB2 : ℕ := Nat.floor ((n : ℝ) ^ eta1)
        let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 165000 eta1
        (∀ c : PaperRefinedCell R0, paperRefinedCellIsLive R0 c →
          ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n R0 c →
            Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 165000 eta1 k c) ∧
        (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ c ∈ spec.A_cur k,
          c_cell * ((n : ℝ) ^ 2) ≤
            ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) *
            ∏ d : PaperBand1DirIdx R0,
              band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                (certStageOfStep n) M_dir n k d.1 (c.band1Band d) ∧
          c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
            concreteQRef hn R0 M_dir RB2 C0 165000 eta1 k c ∧
          2 ≤ concreteQRef hn R0 M_dir RB2 C0 165000 eta1 k c) ∧
        (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n R0, spec.targetRate k l < 1) ∧
        (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n R0,
          let st := certStageOfStep n k
          let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
          (∑ c ∈ unifiedStageActiveCells R0 M_dir st,
            unifiedStagePCell R0 M_dir st c *
              (((paperRefinedCellPts hn R0 M_dir c ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
               ((paperRefinedCellPts hn R0 M_dir c).card : ℝ))) ≤
            (band1BarLambda M_dir st l.dir b + (2 / 1000 : ℝ) * certEpsDir) / (n : ℝ)) ∧
        (∀ k < Nat.floor (certMass * (n : ℝ)),
          ∀ {d : ℤ × ℤ}, IsPrimitiveVec d → d ≠ (0, 0) → ∀ v : Fin n × Fin n,
            let lamC : PaperRefinedCell R0 → ℝ := fun c =>
              (165000 : ℝ) * lambdaLine (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
                d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
            (∀ c ∈ unifiedStageActiveCells R0 M_dir (certStageOfStep n k), 0 ≤ lamC c) ∧
            (∑ c ∈ unifiedStageActiveCells R0 M_dir (certStageOfStep n k), lamC c ≤ (165000 : ℝ) / (rInfVec d : ℝ)) ∧
            (∀ c ∈ unifiedStageActiveCells R0 M_dir (certStageOfStep n k),
              isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c →
              unifiedStagePCell R0 M_dir (certStageOfStep n k) c *
                (((lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) /
                  ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) ≤ lamC c / (n : ℝ))) := by
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  obtain ⟨a_min, haPos, haLe⟩ := exists_min_pos_polyArea R0 M_dir
  let D_nat : ℕ := Fintype.card (PaperBand1DirIdx R0)
  let c_beta : ℝ := (0.225 * certEpsDir) ^ D_nat
  have hcBetaPos : 0 < c_beta := pow_pos (mul_pos (by norm_num) hEpsDirPos) D_nat
  let c_cell : ℝ := (a_min / (3 / 2 : ℝ)) * c_beta
  have hcCellPos : 0 < c_cell := mul_pos (div_pos haPos (by norm_num)) hcBetaPos
  obtain ⟨N_ne, _, hNEBound⟩ := exists_N_pos_area_cell_nonempty R0 M_dir hM
  obtain ⟨N_area, hAreaBound⟩ := exists_N_areaAcc (R0 := R0) (M_dir := M_dir) hM (ε_area := 1 / 2) (by norm_num)
  obtain ⟨N_lt1, hLt1Bound⟩ := exists_N_targetRate_lt_one (R0 := R0) hM hDiv80k hDirCap hMSize
  obtain ⟨N_line, _, hLineBound⟩ := exists_N_sum_pCell_lineInter_le_barLambda (R0 := R0) hM
  obtain ⟨N_b2g, _, hGeomBound⟩ := exists_N_band2_subst_geom_and_lamSum (R0 := R0) hM
  let N_sn : ℕ := Nat.ceil (((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir)) + 1
  let N_two : ℕ := Nat.ceil (2 / c_cell) + 1
  let N_base : ℕ := max (max (max N_qSl N_ne) (max N_area N_lt1)) (max (max N_line N_b2g) (max N_sn N_two))
  refine ⟨c_cell, hcCellPos, N_base,
    le_trans hNqSl3 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
    fun n hnGe hn => ?_⟩
  intro RB2 spec
  have hnQSl : N_qSl ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hnGe)
  have hnNe : N_ne ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hnGe)
  have hnArea : N_area ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hnGe)
  have hnLt1 : N_lt1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hnGe)
  have hnLine : N_line ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hnGe)
  have hnB2g : N_b2g ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hnGe)
  have hnSn : N_sn ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hnTwo : N_two ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have hCeil : ((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnSn)
    have h2 := (div_le_iff₀ (mul_pos (by norm_num) hEpsDirPos)).mp hCeil
    linarith only [h2]
  have hQSlPow : ∀ c : PaperRefinedCell R0, paperRefinedCellIsLive R0 c →
      ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n R0 c →
        ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ≤
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 165000 eta1 k c := fun c hcL k hkN hkEx => by
    have h1 := hQSlLive n hnQSl hn c hcL k hkN hkEx
    have hEq : Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) =
        (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
      rw [Real.rpow_def_of_pos hnPos]; congr 1; ring
    rwa [hEq] at h1
  refine ⟨hQSlLive n hnQSl hn, ?_, fun k hk l => hLt1Bound n hnLt1 hn RB2 C0 165000 eta1 k hk.le l,
    fun k hk l => hLineBound n hnLine hn k hk l, hGeomBound n hnB2g hn⟩
  intro k hk c hc
  have hcP := paperRefinedCell_active_properties hk hc
  have hCardNE := hNEBound n hnNe hn c hcP.1 hcP.2.1
  have hAcc := (hAreaBound n hnArea hn c hcP.1 hCardNE).2
  have hCardGe : (a_min / (3 / 2 : ℝ)) * ((n : ℝ) ^ 2) ≤ ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
    have h1 := cellPts_card_ge_of_areaAcc hn (by norm_num : (0 : ℝ) ≤ 1 / 2) hCardNE hAcc
    have h2 := haLe c hcP.1 hcP.2.1
    have h3 : (a_min / (3 / 2 : ℝ)) * ((n : ℝ) ^ 2) = a_min * ((n : ℝ) ^ 2) / (1 + 1 / 2) := by ring
    rw [h3]
    exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) (by norm_num)) h1
  have hProdBeta : c_beta ≤ ∏ d' : PaperBand1DirIdx R0,
      band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        (certStageOfStep n) M_dir n k d'.1 (c.band1Band d') := by
    have hEach : ∀ d' : PaperBand1DirIdx R0, (0.225 * certEpsDir : ℝ) ≤
        band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          (certStageOfStep n) M_dir n k d'.1 (c.band1Band d') := fun d' => by
      unfold band1BetaTotStepGen
      apply betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _)
      have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize d' (c.band1Band d')
      have hMono : band1CumLoadStep M_dir n k d'.1 (c.band1Band d') ≤
          band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d'.1 (c.band1Band d') := by
        unfold band1CumLoadStep band1CumLoadStepGen
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk.le)
            fun i _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (div_nonneg zero_le_one hnPos.le)
      rw [show (45 / 100 : ℝ) = (0.45 : ℝ) by norm_num] at hEnd
      exact le_trans hMono hEnd
    have hP := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (PaperBand1DirIdx R0)))
      (fun _ _ => by unfold certEpsDir; norm_num) (fun d' _ => hEach d')
    rw [Finset.prod_const, Finset.card_univ] at hP; exact hP
  have hCB : c_cell * ((n : ℝ) ^ 2) ≤ ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) *
      ∏ d' : PaperBand1DirIdx R0,
        band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          (certStageOfStep n) M_dir n k d'.1 (c.band1Band d') := by
    have hM1 := mul_le_mul hCardGe hProdBeta hcBetaPos.le (Nat.cast_nonneg _)
    dsimp only [c_cell]; linarith only [hM1]
  have hQSl := hQSlPow c hcP.2.2.1 k hk.le hcP.2.2.2
  have hPowEq : ((n : ℝ) ^ 2) * ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) =
      (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnPos]; congr 1; push_cast; ring
  have hQRefGe : c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
      concreteQRef hn R0 M_dir RB2 C0 165000 eta1 k c := by
    have hEq : concreteQRef hn R0 M_dir RB2 C0 165000 eta1 k c =
        (((paperRefinedCellPts hn R0 M_dir c).card : ℝ) *
          ∏ d' : PaperBand1DirIdx R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d'.1 (c.band1Band d')) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 165000 eta1 k c := by
      unfold concreteQRef concreteQRefGen concreteQHatGen; ring
    rw [hEq, ← hPowEq]
    have hMul := mul_le_mul hCB hQSl (Real.rpow_nonneg hnPos.le _) (le_trans (mul_nonneg hcCellPos.le (sq_nonneg _)) hCB)
    linarith only [hMul]
  have hGe2 : 2 ≤ concreteQRef hn R0 M_dir RB2 C0 165000 eta1 k c := by
    have hPowN : (n : ℝ) ≤ (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
    have hN2 : 2 / c_cell ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnTwo)
    have h2Le : 2 ≤ c_cell * (n : ℝ) := by have := (div_le_iff₀ hcCellPos).mp hN2; linarith only [this]
    exact le_trans h2Le (le_trans (mul_le_mul_of_nonneg_left hPowN hcCellPos.le) hQRefGe)
  exact ⟨hCB, hQRefGe, hGe2⟩

set_option maxHeartbeats 1200000 in
/-- **COMPLETE ZERO-PARAMETER DISCHARGE OF `ruleGloBand1LineOpenTrack`**:
    Eliminates `ruleStateAborted` and `ruleNotBand1Inv` cleanly via
    `prefixStop_or_ruleAbortedOrNotInv_eq_of_prob_pos` and discharges the entire
    `ruleGloBand1LineOpenTrack` first-failure tail with explicit vanishing bound
    `band1LineOpenTailBound p.R0 M_dir n`! -/
theorem exists_N_band1LineOpenTrack_tail_gen
    (p : ScheduleBase) (hpEps : p.eps0 = certEps0) (hpUMax : p.uMax = 165000)
    (hpBand2 : 20 * p.C0 * 165000 * p.eta1 * certMass ≤ (1 / 100000 : ℝ) * certEps0)
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    {N_qSl : ℕ} (hNqSl3 : 3 ≤ N_qSl)
    (hQSlLive : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c) :
    ∃ N_line : ℕ, 3 ≤ N_line ∧ ∀ n ≥ N_line, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      ∀ (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N) (δ_Y : ℝ),
        0 ≤ δ_Y → (n : ℝ) * δ_Y ≤ 1 / (Real.log (n : ℝ)) ^ 2 →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloBand1LiveSubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtConeJump p.R0 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtBand2CornerGrazing hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtBand2SubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtHighSlopeLineOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtFourCycle p.R0 k pref) →
        (∀ (j : ℕ) (hj : j < N) (ω), j < prefixStop rStop ω →
          let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
          ∀ u ∈ st.openSet,
            |band3DelProb spec j st u -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_Y) →
        μ.probOf (fun ω =>
            prefixStop (ruleGloBand1LineOpenTrack hn p.R0 M_dir RB2 p.C0 165000 p.eta1) ω ≤ N ∧
            prefixStop (ruleGloBand1LineOpenTrack hn p.R0 M_dir RB2 p.C0 165000 p.eta1) ω ≤ prefixStop rStop ω) ≤
          band1LineOpenTailBound p.R0 M_dir n ∧
        μ.probOf (fun ω =>
            prefixStop (ruleGloBand1LiveSubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1) ω ≤ N ∧
            prefixStop (ruleGloBand1LiveSubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1) ω ≤ prefixStop rStop ω) ≤
          band1LineOpenTailBound p.R0 M_dir n := by
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hR0Pos : 0 < p.R0 := p.R0_pos
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  obtain ⟨c_cell, hcCellPos, N_base, hNbase3, hBase0⟩ :=
    exists_N_band2_base_invariants p.R0 M_dir hR0Pos hM hDiv80k hMSize
      hC0Pos.le hEtaPos.le hNqSl3 hQSlLive
  have hBaseAll : ∀ n ≥ N_base, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1
      (∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
          ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ c ∈ spec.A_cur k,
        c_cell * ((n : ℝ) ^ 2) ≤
          ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
          ∏ d : PaperBand1DirIdx p.R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d.1 (c.band1Band d) ∧
        c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c ∧
        2 ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n p.R0, spec.targetRate k l < 1) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n p.R0,
        let st := certStageOfStep n k
        let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
        (∑ c ∈ unifiedStageActiveCells p.R0 M_dir st,
          unifiedStagePCell p.R0 M_dir st c *
            (((paperRefinedCellPts hn p.R0 M_dir c ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
             ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ))) ≤
          (band1BarLambda M_dir st l.dir b + (2 / 1000 : ℝ) * certEpsDir) / (n : ℝ)) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)),
        ∀ {d : ℤ × ℤ}, IsPrimitiveVec d → d ≠ (0, 0) → ∀ v : Fin n × Fin n,
          let lamC : PaperRefinedCell p.R0 → ℝ := fun c =>
            (165000 : ℝ) * lambdaLine (Set.indicator (paperRefinedPoly p.R0 M_dir c) (fun _ => (1 : ℝ)))
              d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
          (∀ c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k), 0 ≤ lamC c) ∧
          (∑ c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k), lamC c ≤ (165000 : ℝ) / (rInfVec d : ℝ)) ∧
          (∀ c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k),
            isBand2SubstCell hn p.R0 M_dir (lineThroughPt d v) c →
            unifiedStagePCell p.R0 M_dir (certStageOfStep n k) c *
              (((lineThroughPt d v ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) /
                ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) ≤ lamC c / (n : ℝ))) := fun n hnGe hn => by
    rcases hBase0 n hnGe hn with ⟨hQ, hAct, hTgt, hLS, hGeo⟩
    refine ⟨fun c hcLive k hkN hkEx => ?_, hAct, hTgt, hLS, hGeo⟩
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Real.rpow_def_of_pos hnPos, mul_comm (Real.log (n : ℝ)), neg_mul]
    exact hQ c hcLive k hkN hkEx
  obtain ⟨N_sub, hNbaseLeSub, hSubstAll⟩ :=
    exists_N_band1LineSubstParamsValid_of_pointwiseY_gen p hpEps hpUMax hM hDiv80k hMSize
      hcCellPos hcCellPos hNbase3 hBaseAll
  let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
  have hcQEffPos : 0 < c_qRef_eff :=
    mul_pos (by linarith only [certGloCoreRelTol_le_quarter]) hcCellPos
  let N_sz : ℕ := Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) + 1
  let N_dir : ℕ := Nat.ceil ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst) + 1
  obtain ⟨N_rb, _, hNrb⟩ := exists_N_const_le_rpow (C := (p.R0 : ℝ) + 1) (δ := p.eta1) hEtaPos
  obtain ⟨N_pair, _, hPairBound⟩ := exists_N_sharp_pairOverlap_le_one hEtaPos hcCellPos hcQEffPos 1
  obtain ⟨N_cal1, _, hNcal1⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 48 / ((25 / 100000 : ℝ) * certEpsDir * c_cell))
    (δ := (96 / 100 : ℝ) * certEps0) (mul_pos (by norm_num) hEpsPos) 2
  obtain ⟨N_cal2, _, hNcal2⟩ := exists_N_const_le_rpow
    (C := 48 / ((25 / 100000 : ℝ) * certEpsDir * c_cell))
    (δ := (9999 / 100000 : ℝ) * certEps0) (mul_pos (by norm_num) hEpsPos)
  obtain ⟨N_lip, _, hNlip⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 2 * (certAlphaDiscStepLip + 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax))
    (δ := 1) one_pos 1
  let N_line : ℕ := max (max (max N_sub N_sz) (max N_dir N_rb)) (max (max N_pair N_cal1) (max N_cal2 (max 100 N_lip)))
  refine ⟨N_line, le_trans hNbase3 (le_trans hNbaseLeSub (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))),
    fun n hnGe hn => ?_⟩
  have hnSub : N_sub ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe))
  have hnBase : N_base ≤ n := le_trans hNbaseLeSub hnSub
  have hnSz : N_sz ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe))
  have hnDirN : N_dir ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe))
  have hnRb : N_rb ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe))
  have hnPair : N_pair ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe))
  have hnCal1 : N_cal1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe))
  have hnCal2 : N_cal2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hn100 : 100 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnLip : N_lip ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hn3 : 3 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnPos]
    have hE2 : Real.exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith only [Real.exp_one_lt_three, Real.exp_pos 1]
    have h100R : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    linarith only [hE2, h100R]
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith only [hLogGe1]
  intro N RB2 spec μ rStop δ_Y hδ0 hδSmall hCovCore hCovLiveSubst hCovHaz hCovCone hCovGrz hCovSub hCovHigh hCov4Cyc hB3Pt
  rcases hBaseAll n hnBase hn with ⟨_, hActBase, _, _, _⟩
  -- Wrap `rStop` with `ruleStateAborted` and `ruleNotBand1Inv` (zero change on `0 < μ.prob ω`!)
  let rStop' : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N :=
    orFailureRule rStop (orFailureRule ruleStateAborted (ruleNotBand1Inv hn (M_dir := M_dir) (RB2 := RB2) p.C0 165000 p.eta1))
  have hCovEmpty : ∀ k pref, ¬ rStop k pref → ¬ ruleGloOpenLower spec concreteEmptyThresh k pref :=
    fun k pref hN => not_ruleGloOpenLower_of_not_gloCore hn p.R0 M_dir RB2 p.C0 165000 p.eta1
      (fun j hj c hc => (hActBase j hj c hc).2.2) k pref (hCovCore k pref hN)
  have hStop'Eq : ∀ ω, 0 < μ.prob ω → prefixStop rStop' ω = prefixStop rStop ω := fun ω hP =>
    prefixStop_or_ruleAbortedOrNotInv_eq_of_prob_pos hn p.C0 165000 p.eta1 rStop hCovEmpty ω hP
  have hStop'Le : ∀ ω, prefixStop rStop' ω ≤ prefixStop rStop ω := fun ω => by
    dsimp only [rStop']; rw [prefixStop_orFailureRule]; exact min_le_left _ _
  have hNotStop'Imp : ∀ k pref, ¬ rStop' k pref →
      ¬ rStop k pref ∧ ¬ ruleStateAborted k pref ∧
      ¬ ruleNotBand1Inv hn (M_dir := M_dir) (RB2 := RB2) p.C0 165000 p.eta1 k pref :=
    fun k pref hN => ⟨fun h => hN (Or.inl h), fun h => hN (Or.inr (Or.inl h)), fun h => hN (Or.inr (Or.inr h))⟩
  have hProbEq : ∀ (rT : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
      μ.probOf (fun ω => prefixStop rT ω ≤ N ∧ prefixStop rT ω ≤ prefixStop rStop ω) =
      μ.probOf (fun ω => prefixStop rT ω ≤ N ∧ prefixStop rT ω ≤ prefixStop rStop' ω) := fun rT => by
    unfold FinProbSpace.probOf
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hP : 0 < μ.prob ω
    · by_cases h1 : prefixStop rT ω ≤ N ∧ prefixStop rT ω ≤ prefixStop rStop ω
      · simp [h1, hStop'Eq ω hP]
      · simp [h1, hStop'Eq ω hP]
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω)
      simp [h0]
  rw [hProbEq, hProbEq]
  -- Check scalar calibrations for `concretePaperSpecFull_band1LineOpenTrack_firstFailure_tail`:
  have hRB2GeR0 : p.R0 ≤ RB2 := by
    have h1 : (p.R0 : ℝ) + 1 ≤ (n : ℝ) ^ p.eta1 := hNrb n hnRb
    have h2 : (p.R0 : ℝ) ≤ (RB2 : ℝ) := by
      have hFl := Nat.lt_floor_add_one ((n : ℝ) ^ p.eta1); linarith only [h1, hFl]
    exact_mod_cast h2
  have hRB2Pos : 0 < RB2 := lt_of_lt_of_le hR0Pos hRB2GeR0
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have h1 : (10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnSz)
    have h2 := (div_le_iff₀ (mul_pos (by norm_num) hEpsDirPos)).mp h1
    linarith only [h2]
  have hnDir : (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnDirN)
  let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
  let p_col_max : ℝ :=
    (64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) +
    (64 / 3) * (extMomentOrder n : ℝ) / Q_min
  let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
  have hQPos : 0 < Q_min := mul_pos hcQEffPos (Real.rpow_pos_of_pos hnPos _)
  have hColNN : 0 ≤ p_col_max :=
    add_nonneg
      (mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hcCellPos.le))
        (add_nonneg (div_nonneg (by norm_num) (mul_nonneg hnPos.le (Nat.cast_nonneg _)))
          (div_nonneg zero_le_one (sq_nonneg _))))
      (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hQPos.le)
  have hM40 : 0 ≤ M_4cyc := (Real.rpow_pos_of_pos hnPos _).le
  have hPairCap1 : (N : ℝ) * (((extMomentOrder n : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min)) ≤ 1 := by
    have hP := (hPairBound n hnPair).2
    simpa only [mul_one] using hP
  have hCalB1Graz :
      16 * (extMomentOrder n : ℝ) ≤
        ((25 / 100000 : ℝ) * certEpsDir * c_cell) * ((n : ℝ) ^ ((96 / 100 : ℝ) * certEps0)) ∧
      48 * ((n : ℝ) ^ (-(9999 / 100000 : ℝ) * certEps0)) ≤ (25 / 100000 : ℝ) * certEpsDir * c_cell := by
    have hDPos : 0 < (25 / 100000 : ℝ) * certEpsDir * c_cell := mul_pos (mul_pos (by norm_num) hEpsDirPos) hcCellPos
    constructor
    · have hSLe : (extMomentOrder n : ℝ) ≤ 3 * (Real.log (n : ℝ)) ^ 2 := by
        have h1 := extMomentOrder_le_sq_log_add_two hn3
        have hSq4 : (4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe2]
        linarith only [h1, hSq4]
      have hC := hNcal1 n hnCal1
      have hC' : 48 * (Real.log (n : ℝ)) ^ 2 / ((25 / 100000 : ℝ) * certEpsDir * c_cell) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) := by
        simpa only [div_mul_eq_mul_div] using hC
      have hMul := (div_le_iff₀ hDPos).mp hC'
      linarith only [hSLe, hMul]
    · have hC := hNcal2 n hnCal2
      have hMul := (div_le_iff₀ hDPos).mp hC
      rw [neg_mul, Real.rpow_neg hnPos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
      linarith only [hMul]
  have hQCellAll : ∀ k < N, ∀ c ∈ spec.A_cur k,
      c_cell * ((n : ℝ) ^ 2) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c ≤
        concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c ∧
      c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
        concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c := fun k hk c hc => by
    refine ⟨?_, (hActBase k hk c hc).2.1⟩
    have hEq : concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c =
        (((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
          ∏ d' : PaperBand1DirIdx p.R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d'.1 (c.band1Band d')) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c := by
      unfold concreteQRef concreteQRefGen concreteQHatGen; ring
    rw [hEq]; exact mul_le_mul_of_nonneg_right (hActBase k hk c hc).1 (Real.exp_pos _).le
  have hLipSmall : (2 * (certAlphaDiscStepLip + 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax)) *
      (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 := by
    have hL := hNlip n hnLip; rw [Real.rpow_one, pow_one] at hL
    rw [← mul_div_assoc, div_le_one hnPos]; exact hL
  have hLipHalf : certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
    have hC0 : 0 ≤ 20 * p.C0 * 165000 * p.eta1 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0Pos.le) (by norm_num)) hEtaPos.le
    have hAD0 : 0 ≤ certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; norm_num
    nlinarith only [hLipSmall, hC0, hAD0, div_nonneg hLogPos.le hnPos.le]
  have hδHalf : 2 * (n : ℝ) * δ_Y ≤ 1 / 2 := by
    have hSq4 : (4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe2]
    have h1 : 1 / (Real.log (n : ℝ)) ^ 2 ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) hSq4
    linarith only [hδSmall, h1]
  -- Discharge `hGoodStep` for `rStop'`:
  have hGoodStep : ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStop' ω →
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
      (∀ v, spec.hLowMax j + spec.pSub j v ≤ 1) ∧
      (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
        RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
          (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
      (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
        ((fourCycleMidpoints RB2 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc) := by
    intro j hj ω hjI' st
    let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
    have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
    have hNotR' : ¬ rStop' jF (pathPrefix ω jF) := fun hF => by
      have hLe : prefixStop rStop' ω ≤ j :=
        (firstFailure_le_iff (fun t => rStop' t (pathPrefix ω t)) jF).mpr ⟨jF, le_rfl, hF⟩
      omega
    rcases hNotStop'Imp jF (pathPrefix ω jF) hNotR' with ⟨hNotR, hNotAb, hNotInv⟩
    have hAbF : st.aborted = false := by
      unfold ruleStateAborted at hNotAb; rw [hPtJ] at hNotAb; exact Bool.eq_false_iff.mpr hNotAb
    have hStInvJ : StateInvariant j st.toProcessState := by
      unfold ruleNotBand1Inv at hNotInv; rw [hPtJ] at hNotInv; exact (not_not.mp hNotInv).2
    have hNotCoreJ := hCovCore jF (pathPrefix ω jF) hNotR
    have hNotMacro : ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
      fun h => hNotCoreJ (Or.inl h)
    have hQMinAll : ∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ) := by
      intro c hc
      have hNotGt : ¬ (certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 j c <
          |((st.openSet ∩ spec.cellPts c).card : ℝ) - concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 j c|) :=
        fun hGt => hNotMacro ⟨hj, c, hc, by rw [hPtJ]; exact hGt⟩
      push Not at hNotGt
      have hLo := (abs_le.mp hNotGt).1
      have hQRefGe := (hActBase j hj c hc).2.1
      have h1mPos : 0 < 1 - certGloCoreRelTol := by linarith only [certGloCoreRelTol_le_quarter]
      dsimp only [Q_min, c_qRef_eff]
      nlinarith only [hLo, hQRefGe, h1mPos]
    have hSumLe1 : ∀ v, spec.hLowMax j + spec.pSub j v ≤ 1 := fun v => by
      have hP := concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le v
      have hEq : concreteHLowMax p.C0 165000 p.eta1 n j = 20 * p.C0 * 165000 * p.eta1 * (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold concreteHLowMax; ring
      have hL0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
      have hC0 : 0 ≤ 20 * p.C0 * 165000 * p.eta1 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0Pos.le) (by norm_num)) hEtaPos.le
      have hAD0 : 0 ≤ certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; norm_num
      change concreteHLowMax p.C0 165000 p.eta1 n j + concretePSub hn p.R0 M_dir RB2 j v ≤ 1
      rw [hEq]; nlinarith only [hP, hLipSmall, hL0, hC0, hAD0, div_nonneg hLogPos.le hnPos.le]
    have hColAll : ∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
        RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
          (st.openSet ∩ primLinePts u v) ≤ p_col_max := by
      intro u _ v _ huv hGt
      have hC := not_ruleExtHighSlopeLineOpen_implies_colHit_le hn p.R0 M_dir RB2 hRB2Pos p.C0 165000 p.eta1
        hcCellPos hQPos jF hj (pathPrefix ω jF) hNotCoreJ (hCovHigh jF (pathPrefix ω jF) hNotR)
        (fun c hc => (hActBase j hj c hc).1)
        (fun c hc => by
          have h1 := (hActBase j hj c hc).2.1
          have hPowPos := Real.rpow_pos_of_pos hnPos (1 + (96 / 100 : ℝ) * certEps0)
          have hProd0 : 0 ≤ certGloCoreRelTol * c_cell * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) :=
            mul_nonneg (mul_nonneg certGloCoreRelTol_pos.le hcCellPos.le) hPowPos.le
          dsimp only [Q_min, c_qRef_eff, RB2, jF] at h1 ⊢
          linarith only [h1, hProd0])
        huv hGt
      dsimp only at hC; rw [hPtJ] at hC; exact hC
    have hM4All : ∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
        ((fourCycleMidpoints RB2 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc := by
      intro u huO v hvO huv
      have hSub : fourCycleMidpoints RB2 st.placed st.openSet u v ⊆
          allFourCycleMidpoints p.R0 st.placed st.openSet u v :=
        fourCycleMidpoints_subset_all hRB2GeR0 hStInvJ.2.1.symm huO hvO
      have hCardLe : ((fourCycleMidpoints RB2 st.placed st.openSet u v).card : ℝ) ≤
          ((allFourCycleMidpoints p.R0 st.placed st.openSet u v).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hSub)
      have hAllLe : ((allFourCycleMidpoints p.R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc := by
        by_contra hBad; push Not at hBad
        exact hCov4Cyc jF (pathPrefix ω jF) hNotR ⟨u, v, huv, by rw [hPtJ]; exact hBad⟩
      exact le_trans hCardLe hAllLe
    exact ⟨hAbF, hQMinAll, hSumLe1, hColAll, hM4All⟩
  -- Invoke `hSubstAll` for `rStop'`:
  have hSubstValid := hSubstAll n hnSub hn rStop' δ_Y hδ0 hδSmall
    (fun k pref hN => (hNotStop'Imp k pref hN).2.1)
    (fun k pref hN => (hNotStop'Imp k pref hN).2.2)
    (fun k pref hN => hCovCore k pref (hNotStop'Imp k pref hN).1)
    (fun k pref hN => hCovLiveSubst k pref (hNotStop'Imp k pref hN).1)
    (fun k pref hN => hCovHaz k pref (hNotStop'Imp k pref hN).1)
    (fun k pref hN => hCovCone k pref (hNotStop'Imp k pref hN).1)
    (fun k pref hN => hCovGrz k pref (hNotStop'Imp k pref hN).1)
    (fun k pref hN => hCovSub k pref (hNotStop'Imp k pref hN).1)
    (fun j hj ω hjI' => hB3Pt j hj ω (lt_of_lt_of_le hjI' (hStop'Le ω)))
  constructor
  · exact concretePaperSpecFull_band1LineOpenTrack_firstFailure_tail hn3 hM hDiv80k hRB2GeR0
      hC0Pos.le (by norm_num) hEtaPos.le hDirCap hMSize hnSize hnDir hpBand2 rStop'
      hcCellPos hcCellPos hQPos hColNN hM40 Real.exp_one_lt_three.le hPairCap1 hCalB1Graz
      hQCellAll hGoodStep
      (extHLo hn p.R0 M_dir RB2 p.C0 165000 p.eta1 δ_Y)
      (fun j _ u => extHLo_nonneg hn p.R0 M_dir RB2 p.C0 165000 p.eta1 δ_Y j u)
      (fun j hj u => extHLo_le_max hn3 p.R0 M_dir RB2 hδ0 hj u)
      (fun j hj ω hjI' u huO => extHLo_le_band3_add_pSubLive hn p.R0 M_dir RB2 j _ u
        (hB3Pt j hj ω (lt_of_lt_of_le hjI' (hStop'Le ω)) u huO))
      (fun j hj c hc z hz => concretePaperSpecFull_hCancel_of_pointwiseY hn3 p.R0 M_dir RB2
        hδHalf hLipHalf j hj c hc z hz)
      hSubstValid
  · -- Tail for `ruleGloBand1LiveSubstOpen` directly via `concretePaperSpecFull_band1LineSubst_single_tail`:
    let Idx := PaperBand1LineIdx n p.R0 × {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}
    let L_ch : ℝ := (Real.log (n : ℝ)) ^ 2
    let R_F : ℝ := (n : ℝ) ^ ((8 / 10 : ℝ) * certEps0)
    let p_bad : ℝ := 2 * Real.exp (-L_ch)
    let EvSubst : Idx → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → Prop := fun q ω =>
      paperRefinedCellIsLive p.R0 q.2.1 ∧ isBand1SubstCell hn p.R0 M_dir q.1 q.2.1 ∧
      ∃ k : Fin N, k.1 ≤ paperRefinedCellExitTick n p.R0 q.2.1 ∧ k.1 ≤ prefixStop rStop' ω ∧
        ((ω ⟨k.1, Nat.lt_succ_of_le k.2.le⟩).lineState q.1).1 < 2 ∧
        let b : ℤ := Int.ediv (q.1.paperIntercept * (M_dir : ℤ)) (n : ℤ)
        let β : ℝ := band1BetaTotStep M_dir n k.1 q.1.dir b
        let qRef := concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k.1 q.2.1
        (1 + certGloCoreRelTol) *
            (((spec.cellPts q.2.1 ∩ spec.linePts q.1).card : ℝ) / ((spec.cellPts q.2.1).card : ℝ)) *
            (qRef / β) <
          (((ω ⟨k.1, Nat.lt_succ_of_le k.2.le⟩).openSet ∩ spec.cellPts q.2.1 ∩ spec.linePts q.1).card : ℝ)
    have hSub : μ.probOf (fun ω =>
          prefixStop (ruleGloBand1LiveSubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1) ω ≤ N ∧
          prefixStop (ruleGloBand1LiveSubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1) ω ≤ prefixStop rStop' ω) ≤
        μ.probOf (fun ω => ∃ q : Idx, EvSubst q ω) := by
      refine μ.probOf_mono ?_
      rintro ω ⟨hLeN, hLeStop⟩
      let k0 := prefixStop (ruleGloBand1LiveSubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1) ω
      have hF : ruleGloBand1LiveSubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 ⟨k0, Nat.lt_succ_of_le hLeN⟩
          (pathPrefix ω ⟨k0, Nat.lt_succ_of_le hLeN⟩) :=
        ((firstFailure_eq_iff (fun j => ruleGloBand1LiveSubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 j (pathPrefix ω j))
          ⟨k0, Nat.lt_succ_of_le hLeN⟩).mp rfl).1
      have hPt : pathPrefix ω ⟨k0, Nat.lt_succ_of_le hLeN⟩ (Fin.last k0) = ω ⟨k0, Nat.lt_succ_of_le hLeN⟩ := by
        unfold pathPrefix; congr 1
      unfold ruleGloBand1LiveSubstOpen at hF; rw [hPt] at hF
      rcases hF with ⟨hk0Lt, l, hlOpen, c, hcMem, hcLive, hk0Ex, hcSubst, hGt⟩
      exact ⟨(l, ⟨c, hcMem⟩), hcLive, hcSubst, ⟨k0, hk0Lt⟩, hk0Ex, hLeStop, hlOpen, hGt⟩
    have hSubstPerQ : ∀ q : Idx, μ.probOf (EvSubst q) ≤
        2 * (Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F) +
        (Fintype.card (Band1StateSig p.R0) : ℝ) * ((N : ℝ) * p_bad) := fun ⟨l, ⟨c, hcMem⟩⟩ => by
      by_cases hCond : paperRefinedCellIsLive p.R0 c ∧ isBand1SubstCell hn p.R0 M_dir l c
      · rcases hSubstValid l c hcMem hCond.1 hCond.2 with
          ⟨hCellNE, B_geom, M_v, M_t, B_raw, B_scale, qSl_min, A_max, B3_rate, U_open, V_max, lam, E_drift,
           hBrawPos, hBsc0, hqSlPos, hB30, hU0, hVpos, hLamPos, hQSlLo, hRatio, hBrawGe, hACard, hMv,
           hVarBudget, hGoodState, hDriftUpper, hBarrierAbsorb⟩
        have hSingle := concretePaperSpecFull_band1LineSubst_single_tail hn3 hM hDiv80k hC0Pos.le (by norm_num) hEtaPos.le
          hDirCap hMSize hnSize hnDir rStop' l c hCond.1 hCellNE hBrawPos hBsc0 hqSlPos hB30 hU0 hVpos hLamPos
          hQSlLo hRatio hBrawGe hACard hMv hVarBudget hGoodState hDriftUpper hBarrierAbsorb
        have hCardLe : (Fintype.card (OtherSig l.dirIdx) : ℝ) ≤ (Fintype.card (Band1StateSig p.R0) : ℝ) := by
          have hInj : Function.Injective (extSig l.dirIdx false) := fun σ₁ σ₂ h =>
            funext fun d' => by have := congrFun h d'.1; rwa [extSig_other, extSig_other] at this
          exact_mod_cast Fintype.card_le_of_injective _ hInj
        have hStep1 : μ.probOf (EvSubst (l, ⟨c, hcMem⟩)) ≤
            2 * (Fintype.card (OtherSig l.dirIdx) : ℝ) * Real.exp (-R_F) +
            (Fintype.card (OtherSig l.dirIdx) : ℝ) * ((N : ℝ) * p_bad) :=
          le_trans (μ.probOf_mono fun _ h => h.2.2) hSingle
        have h1 : 2 * (Fintype.card (OtherSig l.dirIdx) : ℝ) * Real.exp (-R_F) ≤
            2 * (Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCardLe (by norm_num)) (Real.exp_pos _).le
        have h2 : (Fintype.card (OtherSig l.dirIdx) : ℝ) * ((N : ℝ) * p_bad) ≤
            (Fintype.card (Band1StateSig p.R0) : ℝ) * ((N : ℝ) * p_bad) :=
          mul_le_mul_of_nonneg_right hCardLe (by dsimp only [p_bad]; positivity)
        linarith only [hStep1, h1, h2]
      · have h0 : μ.probOf (EvSubst (l, ⟨c, hcMem⟩)) = 0 := by
          unfold FinProbSpace.probOf
          refine Finset.sum_eq_zero fun ω _ => ?_
          split_ifs with h
          · exact absurd ⟨h.1, h.2.1⟩ hCond
          · rfl
        rw [h0]; dsimp only [p_bad]; positivity
    have hUnion : μ.probOf (fun ω => ∃ q : Idx, EvSubst q ω) ≤
        ((Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) *
          (2 * (Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F) +
           (Fintype.card (Band1StateSig p.R0) : ℝ) * ((N : ℝ) * p_bad)) := by
      calc _ ≤ ∑ q : Idx, μ.probOf (EvSubst q) := μ.probOf_exists_univ_le _
        _ ≤ ∑ _q : Idx, (2 * (Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F) +
              (Fintype.card (Band1StateSig p.R0) : ℝ) * ((N : ℝ) * p_bad)) := Finset.sum_le_sum fun q _ => hSubstPerQ q
        _ = (Fintype.card Idx : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = _ := by dsimp only [Idx]; simp only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
    have hTerm1NN : 0 ≤ ((N : ℝ) * (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) *
        ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * Real.exp 1) * ((1 / 4 : ℝ) ^ extMomentOrder n) := by
      positivity
    unfold band1LineOpenTailBound
    dsimp only [N, R_F, p_bad, L_ch] at hSub hUnion hTerm1NN ⊢
    linarith only [hSub, hUnion, hTerm1NN]

/-! ### 5. Deterministic Calibration for `not_ruleGloCore_of_not_gloActual` -/

set_option maxHeartbeats 800000 in
/-- **COMPLETE CALIBRATION FOR `not_ruleGloCore_of_not_gloActual`**:
    Discharges all three scale hypotheses (`hScaleSum`, `hBetaLo`, `hTolCal`) at
    `c_Q = egloCQ p q n` for any opaque `p : ScheduleBase` (`p.T ≤ p.psiT`) and fixed `M_dir`! -/
theorem exists_N_gloCore_calibration_gen
    (p : ScheduleBase) (hpT : p.T = certMass) (hpTPsi : p.T ≤ p.psiT)
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : p.DEMParams) :
    ∃ N_cal : ℕ, 3 ≤ N_cal ∧ ∀ n ≥ N_cal, ∀ (hn : 0 < n),
      (∀ c ∈ paperRefinedCellFinset p.R0 M_dir, 0 < polyArea p.R0 M_dir c →
        let m := egloMicroGridM p n
        let hm : 0 < m := egloMicroGridM_pos p n
        let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
          (microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
        (nonEmptySq.card : ℝ) * egloScaleB n m ≤
          3 * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ c : PaperRefinedCell p.R0,
        ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)) ≤
          ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k d.1 (c.band1Band d)) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)),
        3 * egloCQ p q n * (egloEClock p n k) ^ ((6 : ℝ) / 5) ≤
          certGloCoreRelTol * ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0))) := by
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  obtain ⟨N_sq, hNsq3, hNsq⟩ := exists_N_nonEmptySq_scaleB_le_three_card p hM
  let N_sz : ℕ := Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) + 1
  let c_beta : ℝ := (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)
  have hcBetaPos : 0 < c_beta := pow_pos (mul_pos (by norm_num) hEpsDirPos) _
  let K_cQ : ℝ := 3 * (Nat.ceil (4 * q.Cstate / p.c0) : ℝ)
  have hTolPos : 0 < certGloCoreRelTol * c_beta := mul_pos certGloCoreRelTol_pos hcBetaPos
  obtain ⟨N_tol, _, hNtol⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := K_cQ / (certGloCoreRelTol * c_beta)) (δ := (3 / 20 : ℝ) * p.eta1)
    (mul_pos (by norm_num) p.eta1_pos) 25
  refine ⟨max (max N_sq N_sz) N_tol, le_trans hNsq3 (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun n hnGe hn => ?_⟩
  have hnSq : N_sq ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe)
  have hnSz : N_sz ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe)
  have hnTol : N_tol ≤ n := le_trans (le_max_right _ _) hnGe
  have hn3 : 3 ≤ n := le_trans hNsq3 hnSq
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have h1 : (10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnSz)
    have h2 := (div_le_iff₀ (mul_pos (by norm_num) hEpsDirPos)).mp h1
    linarith only [h2]
  refine ⟨hNsq n hnSq hn, fun k hk c => ?_, fun k hk => ?_⟩
  · -- `hBetaLo`:
    have hEach : ∀ d : PaperBand1DirIdx p.R0,
        (0.225 * certEpsDir : ℝ) ≤ band1BetaTotStep M_dir n k d.1 (c.band1Band d) := fun d => by
      unfold band1BetaTotStep band1BetaTotStepGen
      apply betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _)
      have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize d (c.band1Band d)
      have hMono : band1CumLoadStep M_dir n k d.1 (c.band1Band d) ≤
          band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d.1 (c.band1Band d) := by
        unfold band1CumLoadStep band1CumLoadStepGen
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk.le)
            fun i _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (div_nonneg zero_le_one hnPos.le)
      rw [show (45 / 100 : ℝ) = (0.45 : ℝ) by norm_num] at hEnd
      exact le_trans hMono hEnd
    have hP := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (PaperBand1DirIdx p.R0)))
      (fun _ _ => by unfold certEpsDir; norm_num) (fun d _ => hEach d)
    rwa [Finset.prod_const, Finset.card_univ] at hP
  · -- `hTolCal`:
    have hkT : k ≤ Nat.floor (p.T * (n : ℝ)) := by rw [hpT]; exact hk.le
    have hE := (egloEClock_bounds p (by omega : 1 < n) hpTPsi hkT).2.1
    have hEPow : (egloEClock p n k) ^ ((6 : ℝ) / 5) ≤ (n : ℝ) ^ (-((3 / 20 : ℝ) * p.eta1)) := by
      calc (egloEClock p n k) ^ ((6 : ℝ) / 5)
          ≤ ((n : ℝ) ^ (-(p.eta1 / 8))) ^ ((6 : ℝ) / 5) :=
            Real.rpow_le_rpow (egloEClock_pos p n k).le hE (by norm_num)
        _ = (n : ℝ) ^ (-(p.eta1 / 8) * ((6 : ℝ) / 5)) := (Real.rpow_mul hnPos.le _ _).symm
        _ = (n : ℝ) ^ (-((3 / 20 : ℝ) * p.eta1)) := by congr 1; ring
    have hCQEq : 3 * egloCQ p q n = K_cQ * (Real.log (n : ℝ)) ^ 25 := by
      unfold egloCQ egloCS egloCR
      have hSq : (egloL n) ^ 2 = Real.log (n : ℝ) := egloL_sq_eq_log (by omega)
      have h50 : (egloL n) ^ 10 * (egloL n) ^ 40 = (Real.log (n : ℝ)) ^ 25 := by
        rw [← hSq, ← pow_add, ← pow_mul]
      dsimp only [K_cQ]
      calc 3 * ((egloL n) ^ 10 * ((Nat.ceil (4 * q.Cstate / p.c0) : ℝ) * (egloL n) ^ 40))
          = 3 * (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) * ((egloL n) ^ 10 * (egloL n) ^ 40) := by ring
        _ = 3 * (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) * (Real.log (n : ℝ)) ^ 25 := by rw [h50]
    have hT := hNtol n hnTol
    have hT' : K_cQ * (Real.log (n : ℝ)) ^ 25 / (certGloCoreRelTol * c_beta) ≤ (n : ℝ) ^ ((3 / 20 : ℝ) * p.eta1) := by
      simpa only [div_mul_eq_mul_div] using hT
    have hMul := (div_le_iff₀ hTolPos).mp hT'
    rw [hCQEq]
    calc K_cQ * (Real.log (n : ℝ)) ^ 25 * (egloEClock p n k) ^ ((6 : ℝ) / 5)
        ≤ K_cQ * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-((3 / 20 : ℝ) * p.eta1)) :=
          mul_le_mul_of_nonneg_left hEPow (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg (Real.log_nonneg (by exact_mod_cast hn)) 25))
      _ = K_cQ * (Real.log (n : ℝ)) ^ 25 / (n : ℝ) ^ ((3 / 20 : ℝ) * p.eta1) := by
          rw [Real.rpow_neg hnPos.le, ← div_eq_mul_inv]
      _ ≤ certGloCoreRelTol * c_beta := by
          rw [div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [hMul]

end NoThreeInLine.Closure
