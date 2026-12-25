import NoThreeInLine.DEM.SubLemmas
import NoThreeInLine.Closure.ConcreteStkDriftPart1
import NoThreeInLine.Closure.ConcreteStkDriftPart2

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

set_option maxHeartbeats 10500000 in
/-- **EXACT 2D FOURIER RESIDUE-CLASS SUM BOUND (`stk_fourier_resClass_sum_le`)**:
    For ANY `D₀ > 0`, `S : Finset (Fin n × Fin n)`, `g : Fin n × Fin n → ℝ`, and `r_res : Fin D₀ × Fin D₀`,
    averages the trivial character sum and the `D₀² - 1` nontrivial `egloCharWeight` character sums
    with factor `1 / D₀²` (completely independent of `D₀` once uniform bounds `M₀, M₁` hold!). -/
lemma stk_fourier_resClass_sum_le {n D₀ : ℕ} (hD₀ : 0 < D₀)
    (S : Finset (Fin n × Fin n)) (g : Fin n × Fin n → ℝ) (r_res : Fin D₀ × Fin D₀)
    {M₀ M₁ : ℝ} (hM10 : 0 ≤ M₁) (hM0 : |∑ z ∈ S, g z| ≤ M₀)
    (hM1 : ∀ (a : NonTrivCharIdx D₀) (isIm : Bool), |∑ z ∈ S, egloCharWeight D₀ a isIm z * g z| ≤ M₁) :
    |∑ z ∈ S.filter (fun z => (⟨z.1.1 % D₀, Nat.mod_lt _ hD₀⟩, ⟨z.2.1 % D₀, Nat.mod_lt _ hD₀⟩) = r_res), g z| ≤
      M₀ + 2 * M₁ := by
  have hD0Pos : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr hD₀
  have hD0SqPos : (0 : ℝ) < ((D₀ * D₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hD₀ hD₀)
  have hM0NN : 0 ≤ M₀ := le_trans (abs_nonneg _) hM0
  let zMod : Fin n × Fin n → Fin D₀ × Fin D₀ := fun z => (⟨z.1.1 % D₀, Nat.mod_lt _ hD₀⟩, ⟨z.2.1 % D₀, Nat.mod_lt _ hD₀⟩)
  let δ : Fin D₀ × Fin D₀ → ℂ := fun r => if r = r_res then (1 : ℂ) else 0
  have hDft : ∀ a : Fin D₀ × Fin D₀, dftResidue2D D₀ δ a =
      addChar2D D₀ ((a.1.1 : ℤ), (a.2.1 : ℤ)) (-((r_res.1.1 : ℤ)), -((r_res.2.1 : ℤ))) := fun a => by
    unfold dftResidue2D; rw [Finset.sum_eq_single r_res]
    · simp [δ]
    · intro r _ hne; simp [δ, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hCharMod : ∀ (a : Fin D₀ × Fin D₀) (z : Fin n × Fin n),
      addChar2D D₀ ((a.1.1 : ℤ), (a.2.1 : ℤ)) (((zMod z).1.1 : ℤ), ((zMod z).2.1 : ℤ)) =
      addChar2D D₀ ((a.1.1 : ℤ), (a.2.1 : ℤ)) (toZ z) := fun a z => by
    unfold addChar2D NoThreeInLine.Process.toZ; dsimp only [zMod]
    rw [Complex.exp_eq_exp_iff_exists_int]
    let kZ : ℤ := -((a.1.1 : ℤ) * ((z.1.1 / D₀ : ℕ) : ℤ) + (a.2.1 : ℤ) * ((z.2.1 / D₀ : ℕ) : ℤ))
    refine ⟨kZ, ?_⟩
    have h1 : (z.1.1 : ℤ) = ((z.1.1 / D₀ : ℕ) : ℤ) * (D₀ : ℤ) + ((z.1.1 % D₀ : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod' z.1.1 D₀).symm
    have h2 : (z.2.1 : ℤ) = ((z.2.1 / D₀ : ℕ) : ℤ) * (D₀ : ℤ) + ((z.2.1 % D₀ : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod' z.2.1 D₀).symm
    have hDiffZ : (a.1.1 : ℤ) * ((z.1.1 % D₀ : ℕ) : ℤ) + (a.2.1 : ℤ) * ((z.2.1 % D₀ : ℕ) : ℤ) =
        ((a.1.1 : ℤ) * (z.1.1 : ℤ) + (a.2.1 : ℤ) * (z.2.1 : ℤ)) + kZ * (D₀ : ℤ) := by
      dsimp only [kZ]; rw [h1, h2]; ring
    have hDiffR : (((a.1.1 : ℤ) * ((z.1.1 % D₀ : ℕ) : ℤ) + (a.2.1 : ℤ) * ((z.2.1 % D₀ : ℕ) : ℤ) : ℤ) : ℝ) =
        (((a.1.1 : ℤ) * (z.1.1 : ℤ) + (a.2.1 : ℤ) * (z.2.1 : ℤ) : ℤ) : ℝ) + (kZ : ℝ) * (D₀ : ℝ) := by
      exact_mod_cast hDiffZ
    have hR : 2 * Real.pi * (((a.1.1 : ℤ) * ((z.1.1 % D₀ : ℕ) : ℤ) + (a.2.1 : ℤ) * ((z.2.1 % D₀ : ℕ) : ℤ) : ℤ) : ℝ) / (D₀ : ℝ) =
        2 * Real.pi * (((a.1.1 : ℤ) * (z.1.1 : ℤ) + (a.2.1 : ℤ) * (z.2.1 : ℤ) : ℤ) : ℝ) / (D₀ : ℝ) +
        (kZ : ℝ) * (2 * Real.pi) := by
      rw [hDiffR]; field_simp [hD0Pos.ne']
    rw [hR]; push_cast; ring
  have hSumC : ((∑ z ∈ S.filter (fun z => zMod z = r_res), g z : ℝ) : ℂ) =
      ((1 : ℂ) / ((D₀ * D₀ : ℕ) : ℂ)) * ∑ a : Fin D₀ × Fin D₀,
        addChar2D D₀ ((a.1.1 : ℤ), (a.2.1 : ℤ)) (-((r_res.1.1 : ℤ)), -((r_res.2.1 : ℤ))) *
        (∑ z ∈ S, (g z : ℂ) * addChar2D D₀ ((a.1.1 : ℤ), (a.2.1 : ℤ)) (toZ z)) := by
    rw [Complex.ofReal_sum, Finset.sum_filter]
    have hPt : ∀ z ∈ S, (if zMod z = r_res then (g z : ℂ) else 0) =
        ((1 : ℂ) / ((D₀ * D₀ : ℕ) : ℂ)) * ∑ a : Fin D₀ × Fin D₀,
          addChar2D D₀ ((a.1.1 : ℤ), (a.2.1 : ℤ)) (-((r_res.1.1 : ℤ)), -((r_res.2.1 : ℤ))) *
            ((g z : ℂ) * addChar2D D₀ ((a.1.1 : ℤ), (a.2.1 : ℤ)) (toZ z)) := fun z _ => by
      have hInv := fourier_inversion_residue2D hD₀ δ (zMod z)
      have hL : (if zMod z = r_res then (g z : ℂ) else 0) = (g z : ℂ) * δ (zMod z) := by dsimp [δ]; split_ifs <;> ring
      calc (if zMod z = r_res then (g z : ℂ) else 0)
          = (g z : ℂ) * δ (zMod z) := hL
        _ = (g z : ℂ) * (((1 : ℂ) / ((D₀ * D₀ : ℕ) : ℂ)) * ∑ a : Fin D₀ × Fin D₀,
              dftResidue2D D₀ δ a * addChar2D D₀ ((a.1.1 : ℤ), (a.2.1 : ℤ)) (((zMod z).1.1 : ℤ), ((zMod z).2.1 : ℤ))) := by rw [hInv]
        _ = ((1 : ℂ) / ((D₀ * D₀ : ℕ) : ℂ)) * ((g z : ℂ) * ∑ a : Fin D₀ × Fin D₀,
              dftResidue2D D₀ δ a * addChar2D D₀ ((a.1.1 : ℤ), (a.2.1 : ℤ)) (((zMod z).1.1 : ℤ), ((zMod z).2.1 : ℤ))) := by rw [mul_left_comm]
        _ = ((1 : ℂ) / ((D₀ * D₀ : ℕ) : ℂ)) * ∑ a : Fin D₀ × Fin D₀,
              (g z : ℂ) * (dftResidue2D D₀ δ a * addChar2D D₀ ((a.1.1 : ℤ), (a.2.1 : ℤ)) (((zMod z).1.1 : ℤ), ((zMod z).2.1 : ℤ))) := by rw [Finset.mul_sum]
        _ = _ := congrArg _ (Finset.sum_congr rfl fun a _ => by rw [hDft a, hCharMod a z]; ring)
    rw [Finset.sum_congr rfl hPt, ← Finset.mul_sum, Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
  have hPerA : ∀ a : Fin D₀ × Fin D₀,
      ‖addChar2D D₀ ((a.1.1 : ℤ), (a.2.1 : ℤ)) (-((r_res.1.1 : ℤ)), -((r_res.2.1 : ℤ))) *
        (∑ z ∈ S, (g z : ℂ) * addChar2D D₀ ((a.1.1 : ℤ), (a.2.1 : ℤ)) (toZ z))‖ ≤
      M₀ + 2 * M₁ := fun a => by
    rw [norm_mul, addChar2D_norm, one_mul]
    by_cases ha0 : a = (⟨0, hD₀⟩, ⟨0, hD₀⟩)
    · rw [ha0]
      have h1 : ∀ z : Fin n × Fin n, addChar2D D₀ ((0 : ℤ), (0 : ℤ)) (toZ z) = 1 := fun z => by unfold addChar2D; simp
      dsimp only; simp_rw [Nat.cast_zero, h1, mul_one, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
      linarith
    · let aNT : NonTrivCharIdx D₀ := ⟨(a.1.1, a.2.1), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr a.1.2, Finset.mem_range.mpr a.2.2⟩,
          fun h => ha0 (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))⟩⟩
      have hRe : (∑ z ∈ S, (g z : ℂ) * addChar2D D₀ ((a.1.1 : ℤ), (a.2.1 : ℤ)) (toZ z)).re =
          ∑ z ∈ S, egloCharWeight D₀ aNT false z * g z := by
        rw [Complex.re_sum]; refine Finset.sum_congr rfl fun z _ => ?_
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]; rfl
      have hIm : (∑ z ∈ S, (g z : ℂ) * addChar2D D₀ ((a.1.1 : ℤ), (a.2.1 : ℤ)) (toZ z)).im =
          ∑ z ∈ S, egloCharWeight D₀ aNT true z * g z := by
        rw [Complex.im_sum]; refine Finset.sum_congr rfl fun z _ => ?_
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, mul_comm]; rfl
      have hTri := Complex.norm_le_abs_re_add_abs_im (∑ z ∈ S, (g z : ℂ) * addChar2D D₀ ((a.1.1 : ℤ), (a.2.1 : ℤ)) (toZ z))
      rw [hRe, hIm] at hTri
      linarith [hM1 aNT false, hM1 aNT true]
  have hAbsEq : |∑ z ∈ S.filter (fun z => zMod z = r_res), g z| =
      ‖((∑ z ∈ S.filter (fun z => zMod z = r_res), g z : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hAbsEq, hSumC, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc (1 / ((D₀ * D₀ : ℕ) : ℝ)) * ‖∑ a : Fin D₀ × Fin D₀, _‖
      ≤ (1 / ((D₀ * D₀ : ℕ) : ℝ)) * ∑ a : Fin D₀ × Fin D₀, ‖_‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / ((D₀ * D₀ : ℕ) : ℝ)) * ∑ _a : Fin D₀ × Fin D₀, (M₀ + 2 * M₁) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hPerA a) (by positivity)
    _ = (1 / ((D₀ * D₀ : ℕ) : ℝ)) * (((D₀ * D₀ : ℕ) : ℝ) * (M₀ + 2 * M₁)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    _ = M₀ + 2 * M₁ := by field_simp [hD0SqPos.ne']

private lemma sum_card_filter_fiber_cast {α β : Type*} [Fintype β]
    (s : Finset α) (f : α → β) [∀ b, DecidablePred (fun a => f a = b)] :
    (∑ b : β, ((s.filter (fun a => f a = b)).card : ℝ)) = (s.card : ℝ) := by
  rw [← Nat.cast_sum]
  congr 1
  have hF := (Finset.card_eq_sum_card_fiberwise (f := f) (s := s) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  exact (Finset.sum_congr rfl fun b _ => congrArg Finset.card (Finset.ext fun a => by simp only [Finset.mem_filter])).trans hF

set_option maxHeartbeats 12800000 in
/-- **RESIDUE-REFINED MICRO-CELL BAND-3 DRIFT SUM BOUND (`stkRes_microCell_resClass_b3Res_sum_le`)**:
    Combines `stk_fourier_resClass_sum_le`, `egloBand3_signed_drift_decomp_clean`, `egloBand3_char_drift_decomp`,
    `ds_clean_err_le_of_not_egloS`, `ds_hat_abs_err_le_of_not_egloSHat`, `eglo_rho_clean_err_le`,
    `egloWhRhoHat_sum_err_le`, `egloT2_le_div_microGridDist` + `sum_inv_sq_max_one_microGridDist_le`,
    and `concreteAlphaDiscDerivGen_microCell_osc_le` to bound `|∑_{z ∈ S_v, z ≡ r_res (mod D₀)} Δ_B3(z)|`
    by `Err_fourier * egloScaleB n m * qSl3` — with EVERY term carrying `e(j)^{6/5}` or `n^{-η₁/3}`! -/
theorem stkRes_microCell_resClass_b3Res_sum_le
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    {n RB2 D₀ j : ℕ} (hn3 : 3 ≤ n) (hD₀ : 0 < D₀)
    (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2) (hRB2 : 1 ≤ RB2)
    (hmn : egloMicroGridM certScheduleBaseActual n ≤ n)
    (hRB2Ratio : (n : ℝ) / (RB2 : ℝ) ≤ ((n / egloMicroGridM certScheduleBaseActual n + 1 : ℕ) : ℝ))
    (hScaleRatio : egloScaleB n (egloMicroGridM certScheduleBaseActual n) ≤
      2 * (((n / egloMicroGridM certScheduleBaseActual n) ^ 2 : ℕ) : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    {c_Q c_S ε_area : ℝ} (hcQ0 : 0 ≤ c_Q) (hcS0 : 0 ≤ c_S) (hε0 : 0 ≤ ε_area) (hεHalf : ε_area ≤ 1 / 2)
    (hTolAll : ∀ t ≤ j, 3 * c_Q * (egloEClock certScheduleBaseActual n t) ^ ((6 : ℝ) / 5) ≤
      (1 / 2 : ℝ) * (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0))
    (hCover : ∀ u : Fin n × Fin n, paperRefinedCellOfPt (by omega : 0 < n) certScheduleBaseActual.R0 M_dir u ∈
      paperRefinedCellFinset certScheduleBaseActual.R0 M_dir)
    (hScaleSum : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir, 0 < polyArea certScheduleBaseActual.R0 M_dir c →
      let m := egloMicroGridM certScheduleBaseActual n
      let hm' : 0 < m := egloMicroGridM_pos certScheduleBaseActual n
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir hm' ⟨c, ij.1, ij.2⟩).Nonempty
      (nonEmptySq.card : ℝ) * egloScaleB n m ≤
        3 * ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (hAreaAll : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0 →
      0 < polyArea certScheduleBaseActual.R0 M_dir c ∧
      |polyArea certScheduleBaseActual.R0 M_dir c * ((n : ℝ) ^ 2) /
        ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) - 1| ≤ ε_area)
    (hPosAreaNE : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      0 < polyArea certScheduleBaseActual.R0 M_dir c →
      (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    {pref : Fin (j + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv1 : FullBand1Invariant (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) (pref (Fin.last j)))
    (hInvSt : StateInvariant j (pref (Fin.last j)).toProcessState)
    (hNotQAll : ∀ t : Fin (j + 1), ¬ ruleGloEgloQ certScheduleBaseActual (by omega : 0 < n) M_dir RB2 c_Q
      ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩ (restrictPref pref (Nat.le_of_lt_succ t.2)))
    (hNotQHatAll : ∀ t : Fin (j + 1), ¬ ruleGloEgloQHat certScheduleBaseActual (by omega : 0 < n) M_dir RB2 D₀ c_Q
      ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩ (restrictPref pref (Nat.le_of_lt_succ t.2)))
    (hNotS : ¬ ruleGloEgloS certScheduleBaseActual (by omega : 0 < n) M_dir RB2 c_S ⟨j, Nat.lt_succ_of_le hj.le⟩ pref)
    (hNotSHat : ¬ ruleGloEgloSHat certScheduleBaseActual (by omega : 0 < n) M_dir RB2 D₀ c_S ⟨j, Nat.lt_succ_of_le hj.le⟩ pref)
    (B₃ : LiveMicroCellIdx certScheduleBaseActual.R0 M_dir (egloMicroGridM certScheduleBaseActual n))
    (hkEx3 : j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 B₃.1.cell)
    (σ₃ : Band1StateSig certScheduleBaseActual.R0) (r_res : Fin D₀ × Fin D₀) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st := pref (Fin.last j)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
    let K_bdy : ℕ := 35 + 2 * D * (4 * max 1 p.R0 + 1)
    let c_beta : ℝ := (0.225 * certEpsDir) ^ D
    let osc_alpha : ℝ := ((Fintype.card FixedMacroKey : ℝ) ^ 2) * (51200000000 : ℝ) *
      (96 * (1 / (m : ℝ)) * ((1 + Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ)) +
       32 * (1 / (RB2 : ℝ)) * ((1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) +
       32 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ)))
    let C_F0 : ℝ := 3 * K_ref ^ 2 * (640000 / c_beta) * c_S +
      3 * K_ref * (640000 / c_beta) * 2 +
      3 * (K_ref ^ 2 * (640000 / c_beta) * 5 * (48 * 26 + 72) * c_Q) +
      3 * (K_ref ^ 2 * 320000 * (6 / c_beta) * 120 * c_Q ^ 2) +
      3 * (((c_Q / c_beta) / ((6 / 5 : ℝ) * p.c0)) * (640000 : ℝ) ^ 2 * (64 * K_ref ^ 2 * (K_bdy : ℝ))) +
      10 * certAlphaDiscDerivMax
    let Err_fourier : ℝ :=
      C_F0 * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) +
      6 * (K_ref * (640000 / c_beta)) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) +
      (12 * certAlphaDiscDerivMax * ε_area + 6 * osc_alpha) * (Real.log (n : ℝ) / (n : ℝ))
    |∑ z ∈ (stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃.1) σ₃).filter
        (fun z => (⟨z.1.1 % D₀, Nat.mod_lt _ hD₀⟩, ⟨z.2.1 % D₀, Nat.mod_lt _ hD₀⟩) = r_res),
      (band3DelProb spec j st z -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j z * (Real.log (n : ℝ) / (n : ℝ)))| ≤
      Err_fourier * egloScaleB n m * concreteQSlCell hn M_dir RB2 j B₃.1.cell := by
  intro p hn m hm spec st D K_ref K_bdy c_beta osc_alpha C_F0 Err_fourier
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hcBetaPos : 0 < c_beta := by dsimp [c_beta]; unfold certEpsDir; positivity
  have hBscPos : 0 < egloScaleB n m := egloScaleB_pos n m
  set qSl3 := concreteQSlCell hn M_dir RB2 j B₃.1.cell
  have hqSl3Pos : 0 < qSl3 := Real.exp_pos _
  have hOscNN : 0 ≤ osc_alpha := by dsimp [osc_alpha]; positivity
  -- Helper: `β_tot ≥ c_beta`, `Q_t(c) ≥ (1/2) N_c qHat_t(c)` and `≠ 0`, and `|ΔQ_t| ≤ c_Q e^{6/5} B_sc qSl` for all `t ≤ j`!
  have hBetaLoAll : ∀ (t : Fin (j + 1)) (c : PaperRefinedCell p.R0),
      c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n t.1 d.1 (c.band1Band d) := fun t c => by
    dsimp [c_beta]; rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
    exact Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; positivity) fun d _ =>
      (band1BetaTotStep_bounds_all hn hM hDiv80k hMSize hnSize (le_trans (Nat.le_of_lt_succ t.2) hj.le) d _).1
  have hOpenLoAll : ∀ (t : Fin (j + 1)), ∀ c ∈ spec.A_cur t.1,
      (1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n)
          hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c ≤
      (((pref t).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ∧
      ((pref t).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 := fun t c hc => by
    have htLt : t.1 < Nat.floor (certMass * (n : ℝ)) := lt_of_le_of_lt (Nat.le_of_lt_succ t.2) hj
    have hProp := paperRefinedCell_active_properties htLt hc
    have hCNE : (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 := hPosAreaNE c hProp.1 hProp.2.1
    have hArea := hAreaAll c hProp.1 hCNE
    let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      (microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
    set N_c : ℝ := ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)
    set Q_c : ℝ := (((pref t).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)
    set qSl_c := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c
    set qHat_c := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c
    have hOpenEq : Q_c = ∑ ij ∈ nonEmptySq, ∑ σ : Band1StateSig p.R0, egloQOpen hn p.R0 M_dir hm (pref t) ⟨c, ij.1, ij.2⟩ σ := by
      have h1 : Q_c = ∑ ij : Fin m × Fin m, (((pref t).openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) := by
        dsimp [Q_c]; exact_mod_cast (sum_inter_microSubCellPts_card hn p.R0 M_dir hm c (pref t).openSet).symm
      calc Q_c = ∑ ij : Fin m × Fin m, (((pref t).openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) := h1
        _ = ∑ ij ∈ nonEmptySq, (((pref t).openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) :=
          (Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hNot => by
            have hE : microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩ = ∅ :=
              Finset.not_nonempty_iff_eq_empty.mp fun hNE => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNE⟩)
            rw [hE, Finset.inter_empty, Finset.card_empty, Nat.cast_zero]).symm
        _ = _ := Finset.sum_congr rfl fun ij _ => by
          unfold egloQOpen; exact_mod_cast (sum_stateLabeledOpenSet_card (pref t) (microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩)).symm
    have hRefEq : N_c * qHat_c = ∑ ij ∈ nonEmptySq, ∑ σ : Band1StateSig p.R0,
        ((microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) * band1SigProbStep M_dir n t.1 c σ * qSl_c := by
      have hC : N_c = ∑ ij ∈ nonEmptySq, ((microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) := by
        have h1 := sum_inter_microSubCellPts_card hn p.R0 M_dir hm c Finset.univ; simp only [Finset.univ_inter] at h1
        have h1R : N_c = ∑ ij : Fin m × Fin m, ((microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) := by dsimp [N_c]; exact_mod_cast h1.symm
        rw [h1R]; symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hNot => by
          rw [Finset.not_nonempty_iff_eq_empty.mp fun hNE => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNE⟩), Finset.card_empty, Nat.cast_zero]
      have hProdEq : (∑ σ : Band1StateSig p.R0, band1SigProbStep M_dir n t.1 c σ) * qSl_c = qHat_c := by
        rw [sum_band1SigProbStep_eq_prod t.1 c]; rfl
      rw [hC, Finset.sum_mul]; refine Finset.sum_congr rfl fun ij _ => ?_
      rw [← hProdEq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hNotQt := hNotQAll t
    have hAbsD : |Q_c - N_c * qHat_c| ≤ 3 * c_Q * (egloEClock p n t.1) ^ ((6 : ℝ) / 5) * N_c * qSl_c := by
      rw [hOpenEq, hRefEq, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ ij ∈ nonEmptySq, ∑ σ : Band1StateSig p.R0, |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 t.1 (pref t) ⟨c, ij.1, ij.2⟩ σ| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => by rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _ij ∈ nonEmptySq, (qSl_c * (c_Q * (egloEClock p n t.1) ^ ((6 : ℝ) / 5) * egloScaleB n m)) :=
            Finset.sum_le_sum fun ij _ => by
              exact eglo_not_egloQ_micro_le p hn M_dir RB2 ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩
                (restrictPref pref (Nat.le_of_lt_succ t.2)) hNotQt c hProp.1 hProp.2.2.1 hProp.2.2.2 ij.1 ij.2
        _ = (c_Q * (egloEClock p n t.1) ^ ((6 : ℝ) / 5)) * ((nonEmptySq.card : ℝ) * egloScaleB n m) * qSl_c := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (c_Q * (egloEClock p n t.1) ^ ((6 : ℝ) / 5)) * (3 * N_c) * qSl_c :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hScaleSum c hProp.1 hArea.1) (by have := egloEClock_pos p n t.1; positivity)) (Real.exp_pos _).le
        _ = _ := by ring
    have hTol' : 3 * c_Q * (egloEClock p n t.1) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * c_beta := hTolAll t.1 (Nat.le_of_lt_succ t.2)
    have hQHatGe : c_beta * qSl_c ≤ qHat_c := mul_le_mul_of_nonneg_right (hBetaLoAll t c) (Real.exp_pos _).le
    have hErrHalf : 3 * c_Q * (egloEClock p n t.1) ^ ((6 : ℝ) / 5) * N_c * qSl_c ≤ (1 / 2 : ℝ) * (N_c * qHat_c) := by
      have hN0 : 0 ≤ N_c := Nat.cast_nonneg _
      calc 3 * c_Q * (egloEClock p n t.1) ^ ((6 : ℝ) / 5) * N_c * qSl_c
          = (3 * c_Q * (egloEClock p n t.1) ^ ((6 : ℝ) / 5)) * (N_c * qSl_c) := by ring
        _ ≤ ((1 / 2 : ℝ) * c_beta) * (N_c * qSl_c) :=
            mul_le_mul_of_nonneg_right hTol' (mul_nonneg hN0 (show 0 ≤ qSl_c from (Real.exp_pos _).le))
        _ = ((1 / 2 : ℝ) * N_c) * (c_beta * qSl_c) := by ring
        _ ≤ ((1 / 2 : ℝ) * N_c) * qHat_c := mul_le_mul_of_nonneg_left hQHatGe (mul_nonneg (by norm_num) hN0)
        _ = (1 / 2 : ℝ) * (N_c * qHat_c) := by ring
    have hQGe : (1 / 2 : ℝ) * (N_c * qHat_c) ≤ Q_c := by linarith [(abs_le.mp hAbsD).1]
    have hQPos : 0 < Q_c := lt_of_lt_of_le (mul_pos (by norm_num) (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hCNE)) (lt_of_lt_of_le (mul_pos hcBetaPos (Real.exp_pos _)) hQHatGe))) hQGe
    exact ⟨by linarith, Nat.cast_pos.mp hQPos |>.ne'⟩
  -- Common `pCell / Q2 * qSl2 ≤ (640000 / c_beta) / n²` and `pCell / N2 ≤ 320000 / n²` and `|DQC2| / Q2 ≤ (6 / c_beta) * c_Q * e^{6/5}` bounds!
  have hActiveFin : spec.A_cur j ⊆ paperRefinedCellFinset p.R0 M_dir := fun c hc => (paperRefinedCell_active_properties hj hc).1
  have hActCard : ((spec.A_cur j).card : ℝ) ≤ K_ref := Nat.cast_le.mpr (Finset.card_le_card hActiveFin)
  have hPrefQSl : ∀ c₂ ∈ spec.A_cur j,
      let qSl2 := concreteQSlCell hn M_dir RB2 j c₂
      let Q2 := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
      let N2 := ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
      (spec.pCell j c₂ / Q2) * qSl2 ≤ (640000 / c_beta) / ((n : ℝ) ^ 2) ∧
      spec.pCell j c₂ / N2 ≤ 320000 / ((n : ℝ) ^ 2) ∧
      |∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| / Q2 ≤
        (6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) := fun c₂ hc₂ => by
    intro qSl2 Q2 N2
    have hProp := paperRefinedCell_active_properties hj hc₂
    have hLo := hOpenLoAll (Fin.last j) c₂ hc₂
    have hQ2Pos : 0 < Q2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hLo.2)
    have hC2NE : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 := fun h0 => hLo.2 (by simp [Finset.card_eq_zero.mp h0])
    have hN2Pos : 0 < N2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2NE)
    have hPCell : spec.pCell j c₂ = unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂ * polyArea p.R0 M_dir c₂ :=
      unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n j) hc₂
    have hVelLe : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂ ≤ 160000 :=
      stage_cell_velocity_le (certStageOfStep n j) c₂
    have hAreaDiv : polyArea p.R0 M_dir c₂ / N2 ≤ 2 / ((n : ℝ) ^ 2) := by
      have hUp : polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) / N2 ≤ 2 := by linarith [(abs_le.mp (hAreaAll c₂ hProp.1 hC2NE).2).2, hεHalf]
      rw [div_le_div_iff₀ hN2Pos (sq_pos_of_pos hnPos)]; have := (div_le_iff₀ hN2Pos).mp hUp; linarith
    have hP2N2 : spec.pCell j c₂ / N2 ≤ 320000 / ((n : ℝ) ^ 2) := by
      rw [hPCell, mul_div_assoc]
      calc _ ≤ 160000 * (2 / ((n : ℝ) ^ 2)) := mul_le_mul hVelLe hAreaDiv (div_nonneg (hAreaAll c₂ hProp.1 hC2NE).1.le hN2Pos.le) (by norm_num)
        _ = _ := by ring
    have hQ2Ge : (1 / 2 : ℝ) * N2 * (c_beta * qSl2) ≤ Q2 := by
      have h1 := mul_le_mul_of_nonneg_right (hBetaLoAll (Fin.last j) c₂) (show 0 ≤ qSl2 from (Real.exp_pos _).le)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 2 : ℝ) * N2)
      exact le_trans h2 hLo.1
    have hP2Q2 : (spec.pCell j c₂ / Q2) * qSl2 ≤ (640000 / c_beta) / ((n : ℝ) ^ 2) := by
      have hInv : qSl2 / Q2 ≤ (2 / c_beta) / N2 := by
        rw [div_le_div_iff₀ hQ2Pos hN2Pos]
        have hM := mul_le_mul_of_nonneg_left hQ2Ge (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hcBetaPos.le)
        have hEq : (2 / c_beta) * ((1 / 2 : ℝ) * N2 * (c_beta * qSl2)) = qSl2 * N2 := by field_simp [hcBetaPos.ne']
        linarith
      calc (spec.pCell j c₂ / Q2) * qSl2 = spec.pCell j c₂ * (qSl2 / Q2) := by ring
        _ ≤ spec.pCell j c₂ * ((2 / c_beta) / N2) := mul_le_mul_of_nonneg_left hInv (spec.hp0 j c₂ hc₂)
        _ = (2 / c_beta) * (spec.pCell j c₂ / N2) := by ring
        _ ≤ (2 / c_beta) * (320000 / ((n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hP2N2 (by positivity)
        _ = _ := by ring
    have hDQC : |∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| / Q2 ≤
        (6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij => (microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty
      have hEq : (∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩) =
          ∑ ij ∈ nonEmptySq, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩ := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hNot => ?_
        have hE : microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hNE => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNE⟩)
        unfold egloDeltaQTot egloDeltaQ egloQOpen stateLabeledOpenSet; simp [hE]
      have hAbsN : |∑ ij ∈ nonEmptySq, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| ≤
          3 * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * N2 * qSl2 := by
        calc _ ≤ ∑ ij ∈ nonEmptySq, ∑ σ : Band1StateSig p.R0, |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩ σ| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _ij ∈ nonEmptySq, (qSl2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m)) :=
              Finset.sum_le_sum fun ij _ => by
                exact eglo_not_egloQ_micro_le p hn M_dir RB2 ⟨j, Nat.lt_succ_of_le hj.le⟩ (restrictPref pref le_rfl)
                  (hNotQAll (Fin.last j)) c₂ hProp.1 hProp.2.2.1 hProp.2.2.2 ij.1 ij.2
          _ = (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)) * ((nonEmptySq.card : ℝ) * egloScaleB n m) * qSl2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)) * (3 * N2) * qSl2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hScaleSum c₂ hProp.1 (hAreaAll c₂ hProp.1 hC2NE).1) (by have := egloEClock_pos p n j; positivity)) (Real.exp_pos _).le
          _ = _ := by ring
      rw [hEq, div_le_iff₀ hQ2Pos]
      have hM := mul_le_mul_of_nonneg_left hQ2Ge (by have := egloEClock_pos p n j; positivity : 0 ≤ (6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5))
      have hEqR : ((6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)) * ((1 / 2 : ℝ) * N2 * (c_beta * qSl2)) =
          3 * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * N2 * qSl2 := by field_simp [hcBetaPos.ne'] <;> ring
      linarith
    exact ⟨hP2Q2, hP2N2, hDQC⟩
  -- Handle empty micro-cell `B₃` trivially!
  by_cases hB3Emp : (microSubCellPts hn p.R0 M_dir hm B₃.1).card = 0
  · have hE : microSubCellPts hn p.R0 M_dir hm B₃.1 = ∅ := Finset.card_eq_zero.mp hB3Emp
    have hSE : stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃.1) σ₃ = ∅ := by unfold stateLabeledOpenSet; simp [hE]
    rw [hSE, Finset.filter_empty, Finset.sum_empty, abs_zero]
    have hE0 : 0 ≤ Err_fourier := by
      dsimp [Err_fourier, C_F0, osc_alpha]; have := egloEClock_pos p n j; have := p.c0_pos; unfold certAlphaDiscDerivMax; positivity
    positivity
  -- Nonempty micro-cell `B₃`: bound `Q3 ≤ 2 * egloScaleB n m * qSl3`, `|DQ3| ≤ c_Q * e^{6/5} * B_sc * qSl3`, `|QHat3| ≤ c_Q * e^{6/5} * B_sc * qSl3`!
  have hDQ3Bd : |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st B₃.1 σ₃| ≤
      c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
    have h1 : (∑ σ : Band1StateSig p.R0, |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st B₃.1 σ|) ≤
        qSl3 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) :=
      eglo_not_egloQ_micro_le p hn M_dir RB2 ⟨j, Nat.lt_succ_of_le hj.le⟩ (restrictPref pref le_rfl)
        (hNotQAll (Fin.last j)) B₃.1.cell (liveMicroCellIdx_cell_mem B₃) B₃.isLive hkEx3 B₃.1.ix B₃.1.iy
    have h2 : |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st B₃.1 σ₃| ≤
        ∑ σ : Band1StateSig p.R0, |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st B₃.1 σ| :=
      Finset.single_le_sum (f := fun σ : Band1StateSig p.R0 => |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st B₃.1 σ|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ σ₃)
    calc _ ≤ qSl3 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) := le_trans h2 h1
      _ = _ := by ring
  have hQ3Le : egloQOpen hn p.R0 M_dir hm st B₃.1 σ₃ ≤ 2 * egloScaleB n m * qSl3 := by
    have hN3Le := microSubCellPts_card_le_egloScaleB hn p.R0 M_dir hm B₃.1
    have hSigLe1 : band1SigProbStep M_dir n j B₃.1.cell σ₃ ≤ 1 := by
      unfold band1SigProbStep band1SigProbStepGen; exact Finset.prod_le_one₀ (fun d _ => by split_ifs <;> [ (unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le); (unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)])
        (fun d _ => by split_ifs
                       · unfold band1Beta1StepGen beta1Of; rw [Real.exp_neg, ← div_eq_mul_inv]; exact (div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp (band1ParamOfLoad (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (B₃.1.cell.band1Band d)))])
                       · unfold band1Beta0StepGen beta0Of; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _)))
    have hCQLe1 : c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
      have hT' : 3 * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * c_beta := hTolAll j le_rfl
      have hcBLe1 : c_beta ≤ 1 := by
        dsimp only [c_beta]; exact pow_le_one₀ (by unfold certEpsDir; positivity) (by unfold certEpsDir; norm_num)
      linarith
    have hRefLe : ((microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ) * band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3 ≤ egloScaleB n m * qSl3 := by
      have h1 := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (microSubCellPts hn p.R0 M_dir hm B₃.1).card) hSigLe1
      exact mul_le_mul_of_nonneg_right (le_trans h1 hN3Le) hqSl3Pos.le
    have hDLe : egloQOpen hn p.R0 M_dir hm st B₃.1 σ₃ -
        ((microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ) * band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3 ≤
        egloScaleB n m * qSl3 :=
      le_trans (le_abs_self _) (le_trans hDQ3Bd (by have := mul_le_mul_of_nonneg_right hCQLe1 (mul_nonneg hBscPos.le hqSl3Pos.le); linarith))
    linarith
  -- Sum of `1 / max 1 (microGridDist ij B₃)` via `sum_inv_sq_max_one_microGridDist_le`:
  have hInvDistSum : (∑ ij : Fin m × Fin m, (1 : ℝ) / ((max 1 (microGridDist ij B₃.1) : ℕ) : ℝ)) ≤
      13 * (m : ℝ) * (1 + Real.log (n : ℝ)) := by
    have hSq := sum_inv_sq_max_one_microGridDist_le (by omega : 2 ≤ n) hm hmn B₃.1
    have hEach : ∀ ij : Fin m × Fin m, (1 : ℝ) / ((max 1 (microGridDist ij B₃.1) : ℕ) : ℝ) ≤
        (m : ℝ) * ((1 : ℝ) / (((max 1 (microGridDist ij B₃.1) : ℕ) : ℝ) ^ 2)) := fun ij => by
      have hDLe : (max 1 (microGridDist ij B₃.1) : ℕ) ≤ m := by
        refine max_le hm ?_; unfold microGridDist
        have h1 : ij.1.1 < m := ij.1.2; have h2 : ij.2.1 < m := ij.2.2; have h3 : B₃.1.ix.1 < m := B₃.1.ix.2; have h4 : B₃.1.iy.1 < m := B₃.1.iy.2
        have ha : Int.natAbs ((ij.1.1 : ℤ) - (B₃.1.ix.1 : ℤ)) < m := by omega
        have hb : Int.natAbs ((ij.2.1 : ℤ) - (B₃.1.iy.1 : ℤ)) < m := by omega
        exact max_le ha.le hb.le
      have hDPos : (0 : ℝ) < ((max 1 (microGridDist ij B₃.1) : ℕ) : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
      have hDR : ((max 1 (microGridDist ij B₃.1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hDLe
      rw [mul_one_div, div_le_div_iff₀ hDPos (sq_pos_of_pos hDPos)]; nlinarith
    calc _ ≤ ∑ ij : Fin m × Fin m, (m : ℝ) * ((1 : ℝ) / (((max 1 (microGridDist ij B₃.1) : ℕ) : ℝ) ^ 2)) := Finset.sum_le_sum fun ij _ => hEach ij
      _ = (m : ℝ) * ∑ ij : Fin m × Fin m, (1 : ℝ) / (((max 1 (microGridDist ij B₃.1) : ℕ) : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ (m : ℝ) * (13 * (1 + Real.log (n : ℝ))) := mul_le_mul_of_nonneg_left hSq hmPos.le
      _ = _ := by ring
  have hNmMLe : ((n / m + 1 : ℕ) : ℝ) * (m : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (n / m) * m ≤ n := Nat.div_mul_le_self n m
    have h2 : (n / m + 1) * m ≤ 2 * n := by nlinarith [hmn]
    exact_mod_cast h2
  -- Shared bound for `∑ ij, egloT2 * |ΔQ|`:
  have hT2SumBd : ∀ (c₁ c₂ : PaperRefinedCell p.R0) (wIJ : Fin m × Fin m → ℝ) (W_ij : ℝ),
      0 ≤ W_ij → (∀ ij, |wIJ ij| ≤ W_ij) →
      |∑ ij : Fin m × Fin m, egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 * wIJ ij| ≤
      48 * 26 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * W_ij := fun c₁ c₂ wIJ W_ij hW0 hw => by
    have hT2NN : ∀ ij : Fin m × Fin m, 0 ≤ egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 := fun ij => by
      unfold egloT2; dsimp only; split_ifs; exact le_rfl; exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc _ ≤ ∑ ij : Fin m × Fin m, (48 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) / ((max 1 (microGridDist ij B₃.1) : ℕ) : ℝ)) * W_ij :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => by
            rw [abs_mul, abs_of_nonneg (hT2NN ij)]
            exact mul_le_mul (egloT2_le_div_microGridDist (by omega) hRB2 hm hmn hRB2Ratio c₁ c₂ ij B₃.1) (hw ij) (abs_nonneg _) (by positivity))
      _ = (48 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) * W_ij) *
            ∑ ij : Fin m × Fin m, (1 : ℝ) / ((max 1 (microGridDist ij B₃.1) : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (48 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) * W_ij) * (13 * (m : ℝ) * (1 + Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hInvDistSum (by positivity)
      _ = 48 * 13 * (n : ℝ) * (((n / m + 1 : ℕ) : ℝ) * (m : ℝ)) * (1 + Real.log (n : ℝ)) ^ 2 * W_ij := by ring
      _ ≤ 48 * 13 * (n : ℝ) * (2 * (n : ℝ)) * (1 + Real.log (n : ℝ)) ^ 2 * W_ij :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNmMLe (by positivity)) (sq_nonneg _)) hW0
      _ = _ := by ring
  -- Separate `M₀` and `M₁` bounds (`M₀ + 2 * M₁ ≤ Err_fourier * egloScaleB n m * qSl3`):
  let L_fac : ℝ := ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3
  let S_fac : ℝ := K_ref * (640000 / c_beta) * 2 * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) * egloScaleB n m * qSl3
  let A_fac : ℝ := certAlphaDiscDerivMax * ε_area * (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * qSl3
  let O_fac : ℝ := osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * qSl3
  let C_part : ℝ := K_ref ^ 2 * (640000 / c_beta) * c_S +
    K_ref ^ 2 * (640000 / c_beta) * 5 * (48 * 26 + 72) * c_Q +
    K_ref ^ 2 * 320000 * (6 / c_beta) * 120 * c_Q ^ 2 +
    ((c_Q / c_beta) / ((6 / 5 : ℝ) * p.c0)) * (640000 : ℝ) ^ 2 * (64 * K_ref ^ 2 * (K_bdy : ℝ))
  let M0_bd : ℝ := C_part * L_fac + S_fac + 6 * A_fac + 2 * O_fac
  let M1_bd : ℝ := C_part * L_fac + S_fac + 2 * A_fac + 2 * O_fac
  let mkLive : ∀ (c : PaperRefinedCell p.R0), c ∈ paperRefinedCellFinset p.R0 M_dir →
      paperRefinedCellIsLive p.R0 c → Fin m → Fin m → LiveMicroCellIdx p.R0 M_dir m :=
    fun c hcFin hcLive ix iy =>
      ⟨⟨c, ix, iy⟩, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨(c, ix, iy), Finset.mem_product.mpr ⟨hcFin, Finset.mem_univ _⟩, rfl⟩, hcLive⟩⟩
  have hM0Bd : |∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃.1) σ₃,
        (band3DelProb spec j st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))| ≤
      M0_bd := by
    have hD0 := egloBand3_signed_drift_decomp_clean (N := Nat.floor (certMass * (n : ℝ))) hn3 p.R0 M_dir RB2 hR0RB2 hm
      p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_le hj.le⟩ hj.le pref hInv1 hInvSt
      (fun c₂ hc₂ => (hOpenLoAll (Fin.last j) c₂ hc₂).2) hCover hε0 hOscNN hAreaAll B₃.1 σ₃ hB3Emp
      (fun v hv v' hv' => concreteAlphaDiscDerivGen_microCell_osc_le (by omega) p.R0 M_dir RB2 hRB2 hm hCover hj.le B₃.1 hv hv')
    -- Term 1 (`DS_clean_err`):
    have hT1 : (∑ c₂ ∈ spec.A_cur j, (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          |∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
            (egloSOpen hn p.R0 M_dir RB2 hm st c₁ c₂ B₃.1 σ₂ σ₃ -
             egloTSClean hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_le hj.le⟩ pref c₁ c₂ B₃.1 σ₂ σ₃)|) ≤
        (K_ref ^ 2 * (640000 / c_beta)) * c_S * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
      have hAll : (∑ σ : Band1StateSig p.R0, ∑ c₂ ∈ spec.A_cur j,
            (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
              |∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
                (egloSOpen hn p.R0 M_dir RB2 hm st c₁ c₂ B₃.1 σ₂ σ -
                 egloTSClean hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_le hj.le⟩ pref c₁ c₂ B₃.1 σ₂ σ)|) ≤
          (K_ref ^ 2 * (640000 / c_beta)) * c_S * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 :=
        ds_clean_err_le_of_not_egloS p hn M_dir RB2 hcS0 hεHalf hcBetaPos ⟨j, Nat.lt_succ_of_le hj.le⟩ hj pref hNotS
          hAreaAll (fun c _ => hBetaLoAll (Fin.last j) c) (fun c hc => hOpenLoAll (Fin.last j) c hc) B₃ hkEx3
      have hSingle := Finset.single_le_sum
        (f := fun σ : Band1StateSig p.R0 => ∑ c₂ ∈ spec.A_cur j,
          (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
            |∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
              (egloSOpen hn p.R0 M_dir RB2 hm st c₁ c₂ B₃.1 σ₂ σ -
               egloTSClean hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_le hj.le⟩ pref c₁ c₂ B₃.1 σ₂ σ)|)
        (fun _ _ => Finset.sum_nonneg fun c₂ hc₂ => mul_nonneg (div_nonneg (spec.hp0 j c₂ hc₂) (Nat.cast_nonneg _)) (abs_nonneg _))
        (Finset.mem_univ σ₃)
      exact le_trans hSingle hAll
    -- Term 2 (`self_err`):
    have hT2 : (∑ c₂ ∈ spec.A_cur j, (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃.1) σ₃) ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) ≤
        K_ref * (640000 / c_beta) * 2 * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) * egloScaleB n m * qSl3 := by
      have hEach : ∀ c₂ ∈ spec.A_cur j,
          (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
            (((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃.1) σ₃) ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤
          (640000 / c_beta) * 2 * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) * egloScaleB n m * qSl3 := fun c₂ hc₂ => by
        have hProp := paperRefinedCell_active_properties hj hc₂
        have hPQ := (hPrefQSl c₂ hc₂).1
        have hQLo := hQSlLo c₂ hProp.2.2.1 hProp.2.2.2
        have hP2Le : spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤
            (640000 / c_beta) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) := by
          have h1 := (le_div_iff₀ (Real.exp_pos _)).mpr hPQ
          have h2 : (640000 / c_beta) / ((n : ℝ) ^ 2) / concreteQSlCell hn M_dir RB2 j c₂ ≤
              (640000 / c_beta) / ((n : ℝ) ^ 2) / (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hnPos _) hQLo
          have h3 : (640000 / c_beta) / ((n : ℝ) ^ 2) / (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) =
              (640000 / c_beta) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) := by
            rw [div_div, div_eq_mul_inv, mul_inv, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hnPos.le,
                ← Real.rpow_neg hnPos.le, ← Real.rpow_add hnPos]; congr 2; ring
          exact le_trans h1 (le_trans h2 h3.le)
        have hSub : (((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃.1) σ₃) ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤
            2 * egloScaleB n m * qSl3 :=
          le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hQ3Le
        have hM := mul_le_mul hP2Le hSub (Nat.cast_nonneg _) (by positivity)
        linarith
      calc _ ≤ ∑ _c₂ ∈ spec.A_cur j, _ := Finset.sum_le_sum hEach
        _ = ((spec.A_cur j).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K_ref * _ := mul_le_mul_of_nonneg_right hActCard (by positivity)
        _ = _ := by ring
    -- Term 3 (`osc2_macro_err`): expand `egloT2Macro` & `egloBTripMacro` via `sum_egloT2_fixedMacro` & `sum_egloBTrip_fixedMacro`!
    have hT3 : (∑ c₂ ∈ spec.A_cur j,
          (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          ∑ K₁ : FixedMacroKey, (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j K₁ / (n : ℝ)) *
            |∑ ij : Fin m × Fin m, (egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 - egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃.1 / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
              egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| *
            (band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3)) ≤
        (K_ref ^ 2 * (640000 / c_beta) * 5 * (48 * 26 + 72) * c_Q) * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
      have hq3Le : band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3 ≤ qSl3 := by
        refine mul_le_of_le_one_left hqSl3Pos.le ?_
        unfold band1SigProbStep band1SigProbStepGen; exact Finset.prod_le_one₀ (fun d _ => by split_ifs <;> [ (unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le); (unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)])
          (fun d _ => by split_ifs
                         · unfold band1Beta1StepGen beta1Of; rw [Real.exp_neg, ← div_eq_mul_inv]; exact (div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp (band1ParamOfLoad (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (B₃.1.cell.band1Band d)))])
                         · unfold band1Beta0StepGen beta0Of; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _)))
      have hPerC2 : ∀ c₂ ∈ spec.A_cur j,
          (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ K₁ : FixedMacroKey, (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j K₁ / (n : ℝ)) *
            |∑ ij : Fin m × Fin m, (egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 - egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃.1 / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
              egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| *
            (band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3)) ≤
          (K_ref * (640000 / c_beta) * 5 * (48 * 26 + 72) * c_Q) * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) *
            (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := fun c₂ hc₂ => by
        have hProp := paperRefinedCell_active_properties hj hc₂
        have hC2NE : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 := hPosAreaNE c₂ hProp.1 hProp.2.1
        have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2NE)
        set qSl2 := concreteQSlCell hn M_dir RB2 j c₂
        have hqSl2NN : 0 ≤ qSl2 := (Real.exp_pos _).le
        have hDQBound : ∀ ij : Fin m × Fin m, |egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| ≤
            c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl2 := fun ij => by
          have h1 : (∑ σ : Band1StateSig p.R0, |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩ σ|) ≤
              qSl2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) :=
            eglo_not_egloQ_micro_le p hn M_dir RB2 ⟨j, Nat.lt_succ_of_le hj.le⟩ (restrictPref pref le_rfl)
              (hNotQAll (Fin.last j)) c₂ hProp.1 hProp.2.2.1 hProp.2.2.2 ij.1 ij.2
          have h2 : |egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| ≤
              ∑ σ : Band1StateSig p.R0, |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩ σ| :=
            Finset.abs_sum_le_sum_abs _ _
          calc _ ≤ qSl2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) := le_trans h2 h1
            _ = _ := by ring
        have hDQC2 : |∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| ≤
            3 * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) * qSl2 := by
          let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij => (microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty
          have hEq : (∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩) =
              ∑ ij ∈ nonEmptySq, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩ := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hNot => by
              have hE := Finset.not_nonempty_iff_eq_empty.mp fun hNE => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNE⟩)
              unfold egloDeltaQTot egloDeltaQ egloQOpen stateLabeledOpenSet; simp [hE]
          rw [hEq]
          calc _ ≤ ∑ _ij ∈ nonEmptySq, (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl2) :=
                le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => hDQBound ij)
            _ = (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)) * ((nonEmptySq.card : ℝ) * egloScaleB n m) * qSl2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)) * (3 * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qSl2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hScaleSum c₂ hProp.1 (hAreaAll c₂ hProp.1 hC2NE).1) (by have := egloEClock_pos p n j; positivity)) (Real.exp_pos _).le
            _ = _ := by ring
        have hInner : (∑ K₁ : FixedMacroKey, (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j K₁ / (n : ℝ)) *
              |∑ ij : Fin m × Fin m, (egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 - egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃.1 / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| *
              (band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3)) ≤
            (K_ref * (5 / (n : ℝ)) * ((48 * 26 + 72) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl2))) * qSl3 := by
          have hPerK1 : ∀ K₁ : FixedMacroKey,
              (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j K₁ / (n : ℝ)) *
                |∑ ij : Fin m × Fin m, (egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 - egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃.1 / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                  egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| ≤
              (((paperRefinedCellFinset p.R0 M_dir).filter (fun c => refinedMacroKey c = K₁)).card : ℝ) *
                ((5 / (n : ℝ)) * ((48 * 26 + 72) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl2))) := fun K₁ => by
            by_cases hConsK : ∀ s : Fin 10000, K₁.2 = some s → K₁.1.2.1 < 150
            · have hRhoLe : fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j K₁ ≤ 5 :=
                fixedMacroStepDensity_le_five hnSize hj.le K₁ hConsK
              have hRho0 : 0 ≤ fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j K₁ :=
                fixedMacroStepDensity_nonneg n j K₁
              have hSplitS : (∑ ij : Fin m × Fin m, (egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 - egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃.1 / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                    egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩) =
                  (∑ c₁ ∈ (paperRefinedCellFinset p.R0 M_dir).filter (fun c => refinedMacroKey c = K₁),
                    ∑ ij : Fin m × Fin m, egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 * egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩) -
                  (∑ c₁ ∈ (paperRefinedCellFinset p.R0 M_dir).filter (fun c => refinedMacroKey c = K₁),
                    (egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1 / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                      ∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩) := by
                simp_rw [sub_mul, Finset.sum_sub_distrib, ← sum_egloT2_fixedMacro hn p.R0 M_dir RB2 hm hCover K₁,
                  ← sum_egloBTrip_fixedMacro hn p.R0 M_dir RB2 hm hCover K₁, Finset.sum_mul, Finset.sum_div]
                congr 1; · exact Finset.sum_comm
                · rw [← Finset.mul_sum, Finset.sum_mul]
              rw [hSplitS]
              have hA : |∑ c₁ ∈ (paperRefinedCellFinset p.R0 M_dir).filter (fun c => refinedMacroKey c = K₁),
                    ∑ ij : Fin m × Fin m, egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 * egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| ≤
                  (((paperRefinedCellFinset p.R0 M_dir).filter (fun c => refinedMacroKey c = K₁)).card : ℝ) *
                    (48 * 26 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl2)) := by
                calc _ ≤ ∑ _c₁ ∈ (paperRefinedCellFinset p.R0 M_dir).filter (fun c => refinedMacroKey c = K₁), _ :=
                      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c₁ _ =>
                        hT2SumBd c₁ c₂ _ (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl2) (by have := egloEClock_pos p n j; positivity) hDQBound)
                  _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
              have hB : |∑ c₁ ∈ (paperRefinedCellFinset p.R0 M_dir).filter (fun c => refinedMacroKey c = K₁),
                    (egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1 / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                      ∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| ≤
                  (((paperRefinedCellFinset p.R0 M_dir).filter (fun c => refinedMacroKey c = K₁)).card : ℝ) *
                    (72 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl2)) := by
                have hEachBT : ∀ c₁, |(egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1 / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                      ∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| ≤
                    72 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl2) := fun c₁ => by
                  rw [abs_mul, abs_of_nonneg (div_nonneg (egloBTrip_nonneg hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1) hN2Pos.le)]
                  have hBTLe : egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1 ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * egloScaleB n m := by
                    unfold egloBTrip
                    calc _ ≤ ∑ _v ∈ microSubCellPts hn p.R0 M_dir hm B₃.1, (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) :=
                          Finset.sum_le_sum fun v _ => band3CollinearPairs_le_24_sq_log hn3 hRB2 v _ _
                      _ = ((microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
                      _ ≤ egloScaleB n m * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_right (microSubCellPts_card_le_egloScaleB hn p.R0 M_dir hm B₃.1) (by positivity)
                      _ = _ := by ring
                  have hM := mul_le_mul (div_le_div_of_nonneg_right hBTLe hN2Pos.le) hDQC2 (abs_nonneg _) (by positivity)
                  have hEqM : (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * egloScaleB n m / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                      (3 * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) * qSl2) =
                      72 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl2) := by
                    field_simp [hN2Pos.ne'] <;> ring
                  have hLogSq : Real.log (n : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ 2 := by nlinarith
                  rw [hEqM] at hM; exact le_trans hM (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogSq (by positivity)) (by have := egloEClock_pos p n j; positivity))
                calc _ ≤ ∑ _c₁ ∈ (paperRefinedCellFinset p.R0 M_dir).filter (fun c => refinedMacroKey c = K₁), _ :=
                      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c₁ _ => hEachBT c₁)
                  _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
              have hTri := le_trans (abs_sub _ _) (add_le_add hA hB)
              have hM := mul_le_mul (div_le_div_of_nonneg_right hRhoLe hnPos.le) hTri (abs_nonneg _) (by positivity)
              linarith
            · have hEmp := fixedMacroCellPts_empty_of_not_cons hn p.R0 M_dir hConsK
              have hZ1 : ∀ ij : Fin m × Fin m, egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 = 0 := fun ij => by
                unfold egloT2Macro; simp [hEmp, band3CollinearPairs]
              have hZ2 : egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B₃.1 = 0 := by
                unfold egloBTripMacro; simp [hEmp, band3CollinearPairs]
              simp only [hZ1, hZ2, zero_div, sub_zero, zero_mul, Finset.sum_const_zero, abs_zero, mul_zero]
              have := egloEClock_pos p n j; positivity
          have hSumK : (∑ K₁ : FixedMacroKey, (((paperRefinedCellFinset p.R0 M_dir).filter (fun c => refinedMacroKey c = K₁)).card : ℝ)) = K_ref :=
            sum_card_filter_fiber_cast (paperRefinedCellFinset p.R0 M_dir) refinedMacroKey
          calc _ ≤ ∑ K₁ : FixedMacroKey, ((((paperRefinedCellFinset p.R0 M_dir).filter (fun c => refinedMacroKey c = K₁)).card : ℝ) *
                  ((5 / (n : ℝ)) * ((48 * 26 + 72) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl2)))) * qSl3 :=
                Finset.sum_le_sum fun K₁ _ => mul_le_mul (hPerK1 K₁) hq3Le
                  (mul_nonneg (by unfold band1SigProbStep band1SigProbStepGen; exact Finset.prod_nonneg fun d _ => by split_ifs <;> [ (unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le); (unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)]) hqSl3Pos.le)
                  (mul_nonneg (Nat.cast_nonneg _) (by have := egloEClock_pos p n j; positivity))
            _ = (∑ K₁ : FixedMacroKey, (((paperRefinedCellFinset p.R0 M_dir).filter (fun c => refinedMacroKey c = K₁)).card : ℝ)) *
                  ((5 / (n : ℝ)) * ((48 * 26 + 72) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl2))) * qSl3 := by
                rw [← Finset.sum_mul, ← Finset.sum_mul]
            _ = _ := by rw [hSumK]; ring
        have hP20 : 0 ≤ spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
          div_nonneg (spec.hp0 j c₂ hc₂) (Nat.cast_nonneg _)
        have hM1 := mul_le_mul_of_nonneg_left hInner hP20
        have hM2 := mul_le_mul_of_nonneg_right (hPrefQSl c₂ hc₂).1 (by have := egloEClock_pos p n j; positivity : 0 ≤ K_ref * (5 / (n : ℝ)) * ((48 * 26 + 72) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m)) * qSl3)
        have hEqL : (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
            (K_ref * (5 / (n : ℝ)) * ((48 * 26 + 72) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl2)) * qSl3) =
            ((spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qSl2) *
            (K_ref * (5 / (n : ℝ)) * ((48 * 26 + 72) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m)) * qSl3) := by ring
        have hEqR : ((640000 / c_beta) / ((n : ℝ) ^ 2)) *
            (K_ref * (5 / (n : ℝ)) * ((48 * 26 + 72) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m)) * qSl3) =
            (K_ref * (640000 / c_beta) * 5 * (48 * 26 + 72) * c_Q) * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by field_simp [hnPos.ne', hcBetaPos.ne'] <;> ring
        linarith
      calc _ ≤ ∑ _c₂ ∈ spec.A_cur j, _ := Finset.sum_le_sum hPerC2
        _ = ((spec.A_cur j).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K_ref * _ := mul_le_mul_of_nonneg_right hActCard (by have := egloEClock_pos p n j; positivity)
        _ = _ := by ring
    -- Term 4 (`quad_clean_err`):
    have hT4 : (∑ c₂ ∈ spec.A_cur j,
          (spec.pCell j c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (|∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| /
            ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            ((unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
              egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1) / ((microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ)) *
          |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st B₃.1 σ₃|) ≤
        (K_ref ^ 2 * 320000 * (6 / c_beta) * 120 * c_Q ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
      have hE1 : (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 :=
        Real.rpow_le_one (egloEClock_pos p n j).le (egloEClock_bounds p (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hj.le)).2.2 (by norm_num)
      have hEach : ∀ c₂ ∈ spec.A_cur j,
          (spec.pCell j c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (|∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| /
            ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            ((unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
              egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1) / ((microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ)) *
          |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st B₃.1 σ₃| ≤
          (K_ref * 320000 * (6 / c_beta) * 120 * c_Q ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := fun c₂ hc₂ => by
        have hP2 := (hPrefQSl c₂ hc₂).2.1; have hDQ2 := (hPrefQSl c₂ hc₂).2.2
        have hC1Sum : (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
              ((unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1) / ((microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ)) ≤
            K_ref * (120 * (n : ℝ) * Real.log (n : ℝ)) := by
          calc _ ≤ ∑ _c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (120 * (n : ℝ) * Real.log (n : ℝ)) := Finset.sum_le_sum fun c₁ _ => by
                by_cases hCons1 : ∀ s : Fin 10000, c₁.phase1Slice = some s → c₁.coarseCell.2.1 < 150
                · have hRho : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ ≤ 5 :=
                    unifiedStepCellDensity_le_five hnSize hj.le c₁ hCons1
                  have hT3 := egloT3_le_24_sq_log hn3 hRB2 hm (M_dir := M_dir) c₁ c₂ B₃.1
                  have hT3Eq : egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1 / ((microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ) =
                      egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1 := by
                    unfold egloT3; rw [if_neg (Nat.cast_ne_zero.mpr hB3Emp)]
                  rw [mul_div_assoc, hT3Eq]
                  calc _ ≤ (5 / (n : ℝ)) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) :=
                        mul_le_mul (div_le_div_of_nonneg_right hRho hnPos.le) hT3 (by unfold egloT3; dsimp only; split_ifs; exact le_rfl; exact div_nonneg (egloBTrip_nonneg _ _ _ _ _ _ _ _) (Nat.cast_nonneg _)) (by positivity)
                    _ = _ := by field_simp [hnPos.ne'] <;> ring
                · have hEmp := paperRefinedCellPts_empty_of_not_cons hn p.R0 M_dir hCons1
                  have hZ : egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1 = 0 := by
                    unfold egloBTrip; simp [hEmp, band3CollinearPairs]
                  rw [hZ, mul_zero, zero_div]; positivity
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hM1 := mul_le_mul hP2 hDQ2 (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (by positivity)
        have hM2 := mul_le_mul hM1 hC1Sum (Finset.sum_nonneg fun _ _ => div_nonneg (mul_nonneg (div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ _ _ _) hnPos.le) (egloBTrip_nonneg _ _ _ _ _ _ _ _)) (Nat.cast_nonneg _)) (by have := egloEClock_pos p n j; positivity)
        have hM3 := mul_le_mul hM2 hDQ3Bd (abs_nonneg _) (by have := egloEClock_pos p n j; positivity)
        have hSqLe : (egloEClock p n j) ^ ((6 : ℝ) / 5) * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_le_of_le_one_right (Real.rpow_nonneg (egloEClock_pos p n j).le _) hE1
        have hEq : (320000 / (n : ℝ) ^ 2) * ((6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)) *
            (K_ref * (120 * (n : ℝ) * Real.log (n : ℝ))) * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3) =
            (K_ref * 320000 * (6 / c_beta) * 120 * c_Q ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) *
              ((egloEClock p n j) ^ ((6 : ℝ) / 5) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) * egloScaleB n m * qSl3 := by
          field_simp [hnPos.ne', hcBetaPos.ne'] <;> ring
        rw [hEq] at hM3; exact le_trans hM3 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqLe (by positivity)) hBscPos.le) hqSl3Pos.le)
      calc _ ≤ ∑ _c₂ ∈ spec.A_cur j, _ := Finset.sum_le_sum hEach
        _ = ((spec.A_cur j).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K_ref * _ := mul_le_mul_of_nonneg_right hActCard (by have := egloEClock_pos p n j; positivity)
        _ = _ := by ring
    -- Term 5 (`rho_clean_err`): directly via `eglo_rho_clean_err_le`!
    have hT5 : (∑ c₂ ∈ spec.A_cur j,
          (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            |egloWhRho hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_le hj.le⟩ pref c₁ c₂ B₃.1 -
              (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1|) *
          concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ *
          (band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3)) ≤
        (ε_area * (4 * certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) +
         ((c_Q / c_beta) / ((6 / 5 : ℝ) * p.c0)) * (640000 : ℝ) ^ 2 * (60 + 16 * K_ref * (K_bdy : ℝ)) *
           ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) * egloScaleB n m * qSl3 := by
      have hRho := eglo_rho_clean_err_le p hn3 M_dir RB2 hM hRB2 p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_le hj.le⟩ hj.le pref hCover
        hε0 hεHalf (div_nonneg hcQ0 hcBetaPos.le) hAreaAll hOpenLoAll hScaleRatio hScaleSum
        (fun t c₁ hc₁ ij => by
          have htLt : t.1 < Nat.floor (certMass * (n : ℝ)) := lt_trans t.2 hj
          have hProp := paperRefinedCell_active_properties htLt hc₁
          have h1 : (∑ σ : Band1StateSig p.R0, |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 t.1 (pref ⟨t.1, Nat.lt_succ_of_lt t.2⟩) ⟨c₁, ij.1, ij.2⟩ σ|) ≤
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ *
                (c_Q * (egloEClock p n t.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) :=
            eglo_not_egloQ_micro_le p hn M_dir RB2 ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hj.le)⟩
              (restrictPref pref t.2.le) (hNotQAll ⟨t.1, Nat.lt_succ_of_lt t.2⟩) c₁ hProp.1 hProp.2.2.1 hProp.2.2.2 ij.1 ij.2
          have h2 : |egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 t.1 (pref ⟨t.1, Nat.lt_succ_of_lt t.2⟩) ⟨c₁, ij.1, ij.2⟩| ≤
              ∑ σ : Band1StateSig p.R0, |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 t.1 (pref ⟨t.1, Nat.lt_succ_of_lt t.2⟩) ⟨c₁, ij.1, ij.2⟩ σ| :=
            Finset.abs_sum_le_sum_abs _ _
          have h3 : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ ≤
              (1 / c_beta) * concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hcBetaPos, mul_comm]
            exact mul_le_mul_of_nonneg_right (hBetaLoAll ⟨t.1, Nat.lt_succ_of_lt t.2⟩ c₁) (Real.exp_pos _).le
          have hM := mul_le_mul_of_nonneg_right h3 (by have := egloEClock_pos p n t.1; positivity : 0 ≤ c_Q * (egloEClock p n t.1) ^ ((6 : ℝ) / 5) * egloScaleB n m)
          calc _ ≤ _ := le_trans (le_trans h2 h1) hM
            _ = _ := by ring) B₃.1 σ₃
      have hq3Le : band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3 ≤ qSl3 := by
        refine mul_le_of_le_one_left hqSl3Pos.le ?_
        unfold band1SigProbStep band1SigProbStepGen; exact Finset.prod_le_one₀ (fun d _ => by split_ifs <;> [ (unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le); (unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)])
          (fun d _ => by split_ifs
                         · unfold band1Beta1StepGen beta1Of; rw [Real.exp_neg, ← div_eq_mul_inv]; exact (div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp (band1ParamOfLoad (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (B₃.1.cell.band1Band d)))])
                         · unfold band1Beta0StepGen beta0Of; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _)))
      have hBdyTerm : (m : ℝ) * ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) / (((n : ℝ) ^ 3) * Real.log (n : ℝ))) ≤
          16 * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by
        have hR2 : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) := by
          have h1 : (n : ℝ) / (RB2 : ℝ) ≤ (n : ℝ) := div_le_self hnPos.le (by exact_mod_cast hRB2)
          exact le_trans (by rw [sq]; exact mul_le_mul h1 hRB2Ratio (by positivity) hnPos.le) le_rfl
        have hNum : 8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤
            12 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) := by
          have h1L : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
          nlinarith [mul_nonneg hnPos.le (Nat.cast_nonneg (α := ℝ) (n / m + 1))]
        have hM1 : (m : ℝ) * (12 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ))) ≤ 24 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hNmMLe (by positivity : 0 ≤ 12 * (n : ℝ) * (1 + Real.log (n : ℝ))); linarith
        have hDen : ((n : ℝ) ^ 3) * 1 ≤ ((n : ℝ) ^ 3) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hLogGe1 (by positivity)
        calc (m : ℝ) * ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) / (((n : ℝ) ^ 3) * Real.log (n : ℝ)))
            = ((m : ℝ) * (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2)) / (((n : ℝ) ^ 3) * Real.log (n : ℝ)) := (mul_div_assoc _ _ _).symm
          _ ≤ (24 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) / (((n : ℝ) ^ 3) * Real.log (n : ℝ)) :=
              div_le_div_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left hNum hmPos.le) hM1) (mul_nonneg (pow_nonneg hnPos.le 3) hLogPos.le)
          _ ≤ (24 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) / ((n : ℝ) ^ 3) :=
              div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)) (pow_pos hnPos 3) (by linarith [hDen])
          _ = (24 * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ 2) / ((n : ℝ) * (n : ℝ) ^ 2) := by ring
          _ = (24 * (1 + Real.log (n : ℝ))) / (n : ℝ) := mul_div_mul_right _ _ (sq_pos_of_pos hnPos).ne'
          _ ≤ (16 * (1 + Real.log (n : ℝ)) ^ 2) / (n : ℝ) := by
              have h24 : 24 * (1 + Real.log (n : ℝ)) ≤ 16 * (1 + Real.log (n : ℝ)) ^ 2 := by
                have hA := mul_le_mul_of_nonneg_right (show (24 : ℝ) ≤ 16 * (1 + Real.log (n : ℝ)) by linarith) (by linarith : 0 ≤ 1 + Real.log (n : ℝ))
                rw [mul_assoc, ← sq] at hA; exact hA
              exact div_le_div_of_nonneg_right h24 hnPos.le
          _ = 16 * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := mul_div_assoc _ _ _
      have hLog1 : (1 + Real.log (n : ℝ)) / (Real.log (n : ℝ) * (n : ℝ)) ≤ (1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
        calc (1 + Real.log (n : ℝ)) / (Real.log (n : ℝ) * (n : ℝ))
            ≤ (1 + Real.log (n : ℝ)) / (1 * (n : ℝ)) :=
              div_le_div_of_nonneg_left (by linarith) (by linarith) (mul_le_mul_of_nonneg_right hLogGe1 hnPos.le)
          _ = (1 + Real.log (n : ℝ)) / (n : ℝ) := by rw [one_mul]
          _ ≤ (1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ) :=
              div_le_div_of_nonneg_right (by nlinarith) hnPos.le
      refine le_trans hRho (le_trans (mul_le_mul_of_nonneg_left hq3Le (by
        have := egloEClock_pos p n j; have := p.c0_pos; unfold certAlphaDiscDerivMax; positivity)) ?_)
      have hC0 : 0 ≤ ((c_Q / c_beta) * (egloEClock p n j) ^ ((6 : ℝ) / 5) / (((6 : ℝ) / 5) * p.c0)) := by
        have := egloEClock_pos p n j; have := p.c0_pos; positivity
      have hBr : ((640000 : ℝ) * (640000 : ℝ) * 5 * 12 * ((1 + Real.log (n : ℝ)) / (Real.log (n : ℝ) * (n : ℝ))) * egloScaleB n m +
            K_ref * (K_bdy : ℝ) * (m : ℝ) * (640000 : ℝ) * (640000 : ℝ) *
              ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
                (((n : ℝ) ^ 3) * Real.log (n : ℝ))) * egloScaleB n m) ≤
          (640000 : ℝ) ^ 2 * (60 + 16 * K_ref * (K_bdy : ℝ)) * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * egloScaleB n m := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLog1 (by norm_num : (0 : ℝ) ≤ (640000 : ℝ) * (640000 : ℝ) * 5 * 12)) hBscPos.le
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBdyTerm (by positivity : 0 ≤ K_ref * (K_bdy : ℝ) * (640000 : ℝ) * (640000 : ℝ))) hBscPos.le
        linarith
      have hM := mul_le_mul_of_nonneg_left hBr hC0
      have hMulQ := mul_le_mul_of_nonneg_right (add_le_add
        (le_refl (ε_area * (4 * certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m)) hM) hqSl3Pos.le
      calc _ ≤ _ := hMulQ
        _ = _ := by ring
    -- Combine all 7 terms of `egloBand3_signed_drift_decomp_clean` into `M_base`:
    have hLogLeSq : Real.log (n : ℝ) / (n : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith) hnPos.le
    have hKRefGe1 : 1 ≤ K_ref := by
      have hNE : (paperRefinedCellFinset p.R0 M_dir).Nonempty := ⟨paperRefinedCellOfPt hn p.R0 M_dir (⟨0, hn⟩, ⟨0, hn⟩), hCover _⟩
      exact Nat.one_le_cast.mpr (Finset.card_pos.mpr hNE)
    have hT1Le : (K_ref ^ 2 * (640000 / c_beta)) * c_S * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 ≤
        (K_ref ^ 2 * (640000 / c_beta) * c_S) * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogLeSq (by positivity)) (Real.rpow_nonneg (egloEClock_pos p n j).le _)) hBscPos.le) hqSl3Pos.le
    have hT4Le : (K_ref ^ 2 * 320000 * (6 / c_beta) * 120 * c_Q ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 ≤
        (K_ref ^ 2 * 320000 * (6 / c_beta) * 120 * c_Q ^ 2) * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogLeSq (by positivity)) (Real.rpow_nonneg (egloEClock_pos p n j).le _)) hBscPos.le) hqSl3Pos.le
    have hT6Le : ε_area * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) * egloQOpen hn p.R0 M_dir hm st B₃.1 σ₃ ≤
        2 * certAlphaDiscDerivMax * ε_area * (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * qSl3 := by
      have h1 := mul_le_mul_of_nonneg_left hQ3Le (by unfold certAlphaDiscDerivMax; positivity : 0 ≤ ε_area * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))))
      linarith
    have hT7Le : osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) * egloQOpen hn p.R0 M_dir hm st B₃.1 σ₃ ≤
        2 * osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * qSl3 := by
      have h1 := mul_le_mul_of_nonneg_left hQ3Le (by positivity : 0 ≤ osc_alpha * (Real.log (n : ℝ) / (n : ℝ)))
      linarith
    have hKRefLeSq : K_ref ≤ K_ref ^ 2 := by nlinarith
    have hKbdyGe35 : (35 : ℝ) ≤ (K_bdy : ℝ) := by dsimp [K_bdy]; exact_mod_cast (by omega : 35 ≤ 35 + 2 * D * (4 * max 1 p.R0 + 1))
    have hT5Extra : ((c_Q / c_beta) / ((6 / 5 : ℝ) * p.c0)) * (640000 : ℝ) ^ 2 * (60 + 16 * K_ref * (K_bdy : ℝ)) ≤
        ((c_Q / c_beta) / ((6 / 5 : ℝ) * p.c0)) * (640000 : ℝ) ^ 2 * (64 * K_ref ^ 2 * (K_bdy : ℝ)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by have := p.c0_pos; positivity)
    have hT5ExtraM := mul_le_mul_of_nonneg_right hT5Extra (by dsimp only [L_fac]; have := egloEClock_pos p n j; positivity : 0 ≤ L_fac)
    have hT5' : (∑ c₂ ∈ spec.A_cur j,
          (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            |egloWhRho hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_le hj.le⟩ pref c₁ c₂ B₃.1 -
              (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1|) *
          concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ *
          (band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3)) ≤
        4 * A_fac + (((c_Q / c_beta) / ((6 / 5 : ℝ) * p.c0)) * (640000 : ℝ) ^ 2 * (64 * K_ref ^ 2 * (K_bdy : ℝ))) * L_fac := by
      refine le_trans hT5 ?_
      have hEq : (ε_area * (4 * certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) +
          ((c_Q / c_beta) / ((6 / 5 : ℝ) * p.c0)) * (640000 : ℝ) ^ 2 * (60 + 16 * K_ref * (K_bdy : ℝ)) *
            ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) * egloScaleB n m * qSl3 =
          4 * A_fac + (((c_Q / c_beta) / ((6 / 5 : ℝ) * p.c0)) * (640000 : ℝ) ^ 2 * (60 + 16 * K_ref * (K_bdy : ℝ))) * L_fac := by
        dsimp only [A_fac, L_fac]; ring
      rw [hEq]; exact add_le_add le_rfl hT5ExtraM
    refine le_trans hD0 ?_
    refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (le_trans hT1 hT1Le) hT2) hT3) (le_trans hT4 hT4Le)) hT5') hT6Le) hT7Le) ?_
    apply le_of_eq; dsimp only [M0_bd, C_part, L_fac, S_fac, A_fac, O_fac]; ring
  -- Bound `M₁` (nontrivial characters via `egloBand3_char_drift_decomp`):
  have hM1Bd : ∀ (a : NonTrivCharIdx D₀) (isIm : Bool),
      |∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃.1) σ₃,
        egloCharWeight D₀ a isIm v *
        (band3DelProb spec j st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))| ≤
      M1_bd := fun a isIm => by
    have hDc := egloBand3_char_drift_decomp (N := Nat.floor (certMass * (n : ℝ))) hn3 p.R0 M_dir RB2 D₀ hR0RB2 hm
      p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_le hj.le⟩ hj.le pref hInv1 hInvSt
      (fun c₂ hc₂ => (hOpenLoAll (Fin.last j) c₂ hc₂).2) hCover hε0 hOscNN hAreaAll B₃.1 σ₃ a isIm
      (fun v v' hv hv' => concreteAlphaDiscDerivGen_microCell_osc_le (by omega) p.R0 M_dir RB2 hRB2 hm hCover hj.le B₃.1 hv hv')
    have hQHat3 : |egloQHat hn p.R0 M_dir hm D₀ st B₃.1 σ₃ a isIm| ≤ c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
      have hNotQH := hNotQHatAll (Fin.last j)
      have hAll : (∑ σ : Band1StateSig p.R0, |egloQHat hn p.R0 M_dir hm D₀ st B₃.1 σ a isIm|) ≤
          qSl3 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) := by
        by_contra hGt; push Not at hGt; exact hNotQH ⟨B₃, a, isIm, hkEx3, hGt⟩
      have h1 := Finset.single_le_sum (f := fun σ : Band1StateSig p.R0 => |egloQHat hn p.R0 M_dir hm D₀ st B₃.1 σ a isIm|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ σ₃)
      linarith
    have hq3Le : band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3 ≤ qSl3 := by
      refine mul_le_of_le_one_left hqSl3Pos.le ?_
      unfold band1SigProbStep band1SigProbStepGen; exact Finset.prod_le_one₀ (fun d _ => by split_ifs <;> [ (unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le); (unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)])
        (fun d _ => by split_ifs
                       · unfold band1Beta1StepGen beta1Of; rw [Real.exp_neg, ← div_eq_mul_inv]; exact (div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp (band1ParamOfLoad (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (B₃.1.cell.band1Band d)))])
                       · unfold band1Beta0StepGen beta0Of; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _)))
    have hq3NN : 0 ≤ band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3 :=
      mul_nonneg (by unfold band1SigProbStep band1SigProbStepGen; exact Finset.prod_nonneg fun d _ => by split_ifs <;> [ (unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le); (unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)]) hqSl3Pos.le
    -- Split the 5-term `∑ c₂ ∈ spec.A_cur j` sum of `egloBand3_char_drift_decomp`:
    have hC1 : (∑ c₂ ∈ spec.A_cur j, (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
            |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B₃.1 σ₂ σ₃ a isIm -
             egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_le hj.le⟩ pref c₁ c₂ B₃.1 σ₂ σ₃ a isIm|)) ≤
        (K_ref ^ 2 * (640000 / c_beta)) * c_S * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
      have hAll : (∑ σ : Band1StateSig p.R0, ∑ c₂ ∈ spec.A_cur j,
            (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
              (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
                |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B₃.1 σ₂ σ a isIm -
                 egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_le hj.le⟩ pref c₁ c₂ B₃.1 σ₂ σ a isIm|)) ≤
          (K_ref ^ 2 * (640000 / c_beta)) * c_S * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 :=
        ds_hat_abs_err_le_of_not_egloSHat p hn M_dir RB2 D₀ hcS0 hεHalf hcBetaPos ⟨j, Nat.lt_succ_of_le hj.le⟩ hj pref hNotSHat
          hAreaAll (fun c _ => hBetaLoAll (Fin.last j) c) (fun c hc => hOpenLoAll (Fin.last j) c hc) B₃ a isIm hkEx3
      have hSingle := Finset.single_le_sum
        (f := fun σ : Band1StateSig p.R0 => ∑ c₂ ∈ spec.A_cur j,
          (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
            (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
              |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B₃.1 σ₂ σ a isIm -
               egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_le hj.le⟩ pref c₁ c₂ B₃.1 σ₂ σ a isIm|))
        (fun _ _ => Finset.sum_nonneg fun c₂ hc₂ => mul_nonneg (div_nonneg (spec.hp0 j c₂ hc₂) (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (Finset.mem_univ σ₃)
      exact le_trans hSingle hAll
    have hC2 : (∑ c₂ ∈ spec.A_cur j, (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃.1) σ₃) ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) ≤
        K_ref * (640000 / c_beta) * 2 * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) * egloScaleB n m * qSl3 := by
      have hEach : ∀ c₂ ∈ spec.A_cur j,
          (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
            (((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃.1) σ₃) ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤
          (640000 / c_beta) * 2 * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) * egloScaleB n m * qSl3 := fun c₂ hc₂ => by
        have hProp := paperRefinedCell_active_properties hj hc₂
        have hP2Le : spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤
            (640000 / c_beta) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) := by
          have h1 := (le_div_iff₀ (Real.exp_pos _)).mpr (hPrefQSl c₂ hc₂).1
          have h2 : (640000 / c_beta) / ((n : ℝ) ^ 2) / concreteQSlCell hn M_dir RB2 j c₂ ≤
              (640000 / c_beta) / ((n : ℝ) ^ 2) / (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hnPos _) (hQSlLo c₂ hProp.2.2.1 hProp.2.2.2)
          have h3 : (640000 / c_beta) / ((n : ℝ) ^ 2) / (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) =
              (640000 / c_beta) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) := by
            rw [div_div, div_eq_mul_inv, mul_inv, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hnPos.le,
                ← Real.rpow_neg hnPos.le, ← Real.rpow_add hnPos]; congr 2; ring
          exact le_trans h1 (le_trans h2 h3.le)
        have hSub : (((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃.1) σ₃) ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤
            2 * egloScaleB n m * qSl3 :=
          le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hQ3Le
        linarith [mul_le_mul hP2Le hSub (Nat.cast_nonneg _) (by positivity)]
      calc _ ≤ ∑ _c₂ ∈ spec.A_cur j, _ := Finset.sum_le_sum hEach
        _ = ((spec.A_cur j).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K_ref * _ := mul_le_mul_of_nonneg_right hActCard (by positivity)
        _ = _ := by ring
    have hC3 : (∑ c₂ ∈ spec.A_cur j, (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            |egloWhRhoHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_le hj.le⟩ pref c₁ c₂ B₃.1 a isIm| *
            concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ *
            (band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3))) ≤
        ((c_Q / c_beta) / ((6 / 5 : ℝ) * p.c0)) * (640000 : ℝ) ^ 2 * (64 * K_ref ^ 2 * (K_bdy : ℝ)) *
          ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
      have hWh := egloWhRhoHat_sum_err_le p hn3 M_dir RB2 D₀ hM hRB2 ⟨j, Nat.lt_succ_of_le hj.le⟩ hj pref hcQ0 hεHalf hcBetaPos
        hScaleRatio hAreaAll (fun t c _ => hBetaLoAll t c) hOpenLoAll
        (fun t c₁ hc₁ ij a' isIm' => by
          have htLt : t.1 < Nat.floor (certMass * (n : ℝ)) := lt_trans t.2 hj
          have hProp := paperRefinedCell_active_properties htLt hc₁
          have hNotQH := hNotQHatAll ⟨t.1, Nat.lt_succ_of_lt t.2⟩
          by_contra hGt; push Not at hGt
          exact hNotQH ⟨mkLive c₁ hProp.1 hProp.2.2.1 ij.1 ij.2, a', isIm', hProp.2.2.2, by
            dsimp only [mkLive]
            have hEq : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n)
                hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ * (c_Q * (egloEClock p n t.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) =
                c_Q * egloScaleB n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n)
                hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ * (egloEClock p n t.1) ^ ((6 : ℝ) / 5) := by ring
            exact lt_of_eq_of_lt hEq hGt⟩) B₃.1 a isIm hq3NN
      have hBdyTerm : (m : ℝ) * ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) / (((n : ℝ) ^ 3) * Real.log (n : ℝ))) ≤
          16 * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by
        have hR2 : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) := by
          rw [sq]; exact mul_le_mul (div_le_self hnPos.le (by exact_mod_cast hRB2)) hRB2Ratio (by positivity) hnPos.le
        have hNum : 8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤
            12 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) := by
          have h1L : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
          nlinarith [mul_nonneg hnPos.le (Nat.cast_nonneg (α := ℝ) (n / m + 1))]
        have hM1 : (m : ℝ) * (12 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ))) ≤ 24 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hNmMLe (by positivity : 0 ≤ 12 * (n : ℝ) * (1 + Real.log (n : ℝ))); linarith
        have hDen : ((n : ℝ) ^ 3) * 1 ≤ ((n : ℝ) ^ 3) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hLogGe1 (by positivity)
        calc (m : ℝ) * ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) / (((n : ℝ) ^ 3) * Real.log (n : ℝ)))
            = ((m : ℝ) * (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2)) / (((n : ℝ) ^ 3) * Real.log (n : ℝ)) := (mul_div_assoc _ _ _).symm
          _ ≤ (24 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) / (((n : ℝ) ^ 3) * Real.log (n : ℝ)) :=
              div_le_div_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left hNum hmPos.le) hM1) (mul_nonneg (pow_nonneg hnPos.le 3) hLogPos.le)
          _ ≤ (24 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) / ((n : ℝ) ^ 3) :=
              div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)) (pow_pos hnPos 3) (by linarith [hDen])
          _ = (24 * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ 2) / ((n : ℝ) * (n : ℝ) ^ 2) := by ring
          _ = (24 * (1 + Real.log (n : ℝ))) / (n : ℝ) := mul_div_mul_right _ _ (sq_pos_of_pos hnPos).ne'
          _ ≤ (16 * (1 + Real.log (n : ℝ)) ^ 2) / (n : ℝ) := by
              have h24 : 24 * (1 + Real.log (n : ℝ)) ≤ 16 * (1 + Real.log (n : ℝ)) ^ 2 := by
                have hA := mul_le_mul_of_nonneg_right (show (24 : ℝ) ≤ 16 * (1 + Real.log (n : ℝ)) by linarith) (by linarith : 0 ≤ 1 + Real.log (n : ℝ))
                rw [mul_assoc, ← sq] at hA; exact hA
              exact div_le_div_of_nonneg_right h24 hnPos.le
          _ = 16 * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := mul_div_assoc _ _ _
      have h1N : (1 : ℝ) / (n : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ) := div_le_div_of_nonneg_right (by nlinarith) hnPos.le
      have hKRefGe1 : 1 ≤ K_ref := by
        have hNE : (paperRefinedCellFinset p.R0 M_dir).Nonempty := ⟨paperRefinedCellOfPt hn p.R0 M_dir (⟨0, hn⟩, ⟨0, hn⟩), hCover _⟩
        exact Nat.one_le_cast.mpr (Finset.card_pos.mpr hNE)
      have hKbdyGe1 : (1 : ℝ) ≤ (K_bdy : ℝ) := by dsimp [K_bdy]; exact_mod_cast (by omega : 1 ≤ 35 + 2 * D * (4 * max 1 p.R0 + 1))
      refine le_trans hWh (le_trans (mul_le_mul_of_nonneg_left hq3Le (by have := egloEClock_pos p n j; have := p.c0_pos; positivity)) ?_)
      have hBr : 48 * (1 / (n : ℝ)) * egloScaleB n m +
            (K_bdy : ℝ) * (m : ℝ) * ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
              (((n : ℝ) ^ 3) * Real.log (n : ℝ))) * egloScaleB n m ≤
          (48 + 16 * (K_bdy : ℝ)) * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * egloScaleB n m := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1N (by norm_num : (0 : ℝ) ≤ 48)) hBscPos.le
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBdyTerm (Nat.cast_nonneg K_bdy)) hBscPos.le
        linarith
      have hPre0 : 0 ≤ ((K_ref ^ 2 * (640000 : ℝ) * (640000 / c_beta)) / ((6 / 5 : ℝ) * p.c0)) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
        have := egloEClock_pos p n j; have := p.c0_pos; positivity
      have hM1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBr hPre0) hqSl3Pos.le
      have hCoef : K_ref ^ 2 * (48 + 16 * (K_bdy : ℝ)) ≤ 64 * K_ref ^ 2 * (K_bdy : ℝ) := by
        nlinarith [sq_nonneg K_ref]
      have hEq1 : ((K_ref ^ 2 * (640000 : ℝ) * (640000 / c_beta)) / ((6 / 5 : ℝ) * p.c0)) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) *
          ((48 + 16 * (K_bdy : ℝ)) * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * egloScaleB n m) * qSl3 =
          ((c_Q / c_beta) / ((6 / 5 : ℝ) * p.c0)) * (640000 : ℝ) ^ 2 * (K_ref ^ 2 * (48 + 16 * (K_bdy : ℝ))) *
          ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
        field_simp [hcBetaPos.ne', p.c0_pos.ne'] <;> ring
      rw [hEq1] at hM1
      have hStep : ((c_Q / c_beta) / ((6 / 5 : ℝ) * p.c0)) * (640000 : ℝ) ^ 2 * (K_ref ^ 2 * (48 + 16 * (K_bdy : ℝ))) ≤
          ((c_Q / c_beta) / ((6 / 5 : ℝ) * p.c0)) * (640000 : ℝ) ^ 2 * (64 * K_ref ^ 2 * (K_bdy : ℝ)) :=
        mul_le_mul_of_nonneg_left hCoef (mul_nonneg (div_nonneg (div_nonneg hcQ0 hcBetaPos.le) (by have := p.c0_pos; positivity)) (by norm_num))
      exact le_trans hM1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hStep (by positivity)) (Real.rpow_nonneg (egloEClock_pos p n j).le _)) hBscPos.le) hqSl3Pos.le)
    -- Term 4 (`t2Hat_err`): via `abs_band3CollinearPairsCos_le` + `hT2SumBd`!
    have hC4 : (∑ c₂ ∈ spec.A_cur j, (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
            |∑ ij : Fin m × Fin m, egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 *
              (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| *
            (band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3))) ≤
        (K_ref ^ 2 * (640000 / c_beta) * 5 * (48 * 26) * c_Q) * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
      have hAbsT2Hat : ∀ (c₁ c₂ : PaperRefinedCell p.R0) (ij : Fin m × Fin m), |egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃.1| ≤
          egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 := fun c₁ c₂ ij => by
        unfold egloT2Hat egloT2; dsimp only; split_ifs with h0
        · simp
        · have hDenNN : (0 : ℝ) ≤ ((microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := Nat.cast_nonneg _
          rw [abs_div, abs_of_nonneg hDenNN]
          refine div_le_div_of_nonneg_right (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v _ => abs_band3CollinearPairsCos_le D₀ a RB2 v _ _ false)) (Nat.cast_nonneg _)
      have hPerC2 : ∀ c₂ ∈ spec.A_cur j,
          (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
            |∑ ij : Fin m × Fin m, egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 *
              (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| *
            (band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3)) ≤
          (K_ref * (640000 / c_beta) * 5 * (48 * 26) * c_Q) * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) *
            (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := fun c₂ hc₂ => by
        have hProp := paperRefinedCell_active_properties hj hc₂
        set qSl2 := concreteQSlCell hn M_dir RB2 j c₂
        have hqSl2NN : 0 ≤ qSl2 := (Real.exp_pos _).le
        have hQH2 : ∀ ij : Fin m × Fin m, |∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm| ≤
            c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl2 := fun ij => by
          have hNotQH := hNotQHatAll (Fin.last j)
          have hAll : (∑ σ₂ : Band1StateSig p.R0, |egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm|) ≤
              qSl2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) := by
            by_contra hGt; push Not at hGt
            exact hNotQH ⟨mkLive c₂ hProp.1 hProp.2.2.1 ij.1 ij.2, a, isIm, hProp.2.2.2, hGt⟩
          exact le_trans (Finset.abs_sum_le_sum_abs _ _) (by linarith)
        have hEachC1 : ∀ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
            |∑ ij : Fin m × Fin m, egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 *
              (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| *
            (band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3) ≤
            (5 / (n : ℝ)) * (48 * 26 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl2)) * qSl3 := fun c₁ _ => by
          by_cases hCons1 : ∀ s : Fin 10000, c₁.phase1Slice = some s → c₁.coarseCell.2.1 < 150
          · have hRho : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ ≤ 5 :=
              unifiedStepCellDensity_le_five hnSize hj.le c₁ hCons1
            have hT2H : |∑ ij : Fin m × Fin m, egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 *
                  (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| ≤
                48 * 26 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl2) := by
              have hT2 := hT2SumBd c₁ c₂ (fun ij => |∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm|)
                (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl2) (by have := egloEClock_pos p n j; positivity) (fun ij => by rw [abs_abs]; exact hQH2 ij)
              have hT2NN : ∀ ij : Fin m × Fin m, 0 ≤ egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 * |∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm| := fun ij =>
                mul_nonneg (by unfold egloT2; dsimp only; split_ifs; exact le_rfl; exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)) (abs_nonneg _)
              rw [abs_of_nonneg (Finset.sum_nonneg fun ij _ => hT2NN ij)] at hT2
              exact le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun ij _ => by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hAbsT2Hat c₁ c₂ ij) (abs_nonneg _)) hT2)
            exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hRho hnPos.le) hT2H (abs_nonneg _) (by positivity)) hq3Le hq3NN (by have := egloEClock_pos p n j; positivity)
          · have hEmp := paperRefinedCellPts_empty_of_not_cons hn p.R0 M_dir hCons1
            have hZ : ∀ ij : Fin m × Fin m, egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 = 0 := fun ij => by
              unfold egloT2Hat; simp [hEmp, band3CollinearPairsCos]
            simp only [hZ, zero_mul, Finset.sum_const_zero, abs_zero, mul_zero, zero_mul]
            have := egloEClock_pos p n j; positivity
        have hSumC1 : (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
              (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
              |∑ ij : Fin m × Fin m, egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 *
                (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| *
              (band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3)) ≤
            K_ref * ((5 / (n : ℝ)) * (48 * 26 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl2)) * qSl3) := by
          calc _ ≤ ∑ _c₁ ∈ paperRefinedCellFinset p.R0 M_dir, _ := Finset.sum_le_sum hEachC1
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hM1 := mul_le_mul_of_nonneg_left hSumC1 (div_nonneg (spec.hp0 j c₂ hc₂) (Nat.cast_nonneg (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card))
        have hM2 := mul_le_mul_of_nonneg_right (hPrefQSl c₂ hc₂).1 (by have := egloEClock_pos p n j; positivity : 0 ≤ K_ref * (5 / (n : ℝ)) * (48 * 26 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m)) * qSl3)
        have hEqL : (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
            (K_ref * ((5 / (n : ℝ)) * (48 * 26 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl2)) * qSl3)) =
            ((spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qSl2) *
            (K_ref * (5 / (n : ℝ)) * (48 * 26 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m)) * qSl3) := by ring
        have hEqR : ((640000 / c_beta) / ((n : ℝ) ^ 2)) *
            (K_ref * (5 / (n : ℝ)) * (48 * 26 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m)) * qSl3) =
            (K_ref * (640000 / c_beta) * 5 * (48 * 26) * c_Q) * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by field_simp [hnPos.ne', hcBetaPos.ne'] <;> ring
        rw [hEqL] at hM1; rw [hEqR] at hM2; exact le_trans hM1 hM2
      calc _ ≤ ∑ _c₂ ∈ spec.A_cur j, _ := Finset.sum_le_sum hPerC2
        _ = ((spec.A_cur j).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K_ref * _ := mul_le_mul_of_nonneg_right hActCard (by have := egloEClock_pos p n j; positivity)
        _ = _ := by ring
    -- Term 5 (`quad_err`):
    have hC5 : (∑ c₂ ∈ spec.A_cur j,
          (spec.pCell j c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (|∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| /
            ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
              egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1) *
          |egloQHat hn p.R0 M_dir hm D₀ st B₃.1 σ₃ a isIm|) ≤
        (K_ref ^ 2 * 320000 * (6 / c_beta) * 120 * c_Q ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
      have hE1 : (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 :=
        Real.rpow_le_one (egloEClock_pos p n j).le (egloEClock_bounds p (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hj.le)).2.2 (by norm_num)
      have hEach : ∀ c₂ ∈ spec.A_cur j,
          (spec.pCell j c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (|∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| /
            ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
              egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1) *
          |egloQHat hn p.R0 M_dir hm D₀ st B₃.1 σ₃ a isIm| ≤
          (K_ref * 320000 * (6 / c_beta) * 120 * c_Q ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := fun c₂ hc₂ => by
        have hC1Sum : (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
              (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1) ≤ K_ref * (120 * (n : ℝ) * Real.log (n : ℝ)) := by
          calc _ ≤ ∑ _c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (120 * (n : ℝ) * Real.log (n : ℝ)) := Finset.sum_le_sum fun c₁ _ => by
                by_cases hCons1 : ∀ s : Fin 10000, c₁.phase1Slice = some s → c₁.coarseCell.2.1 < 150
                · have hRho : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ ≤ 5 :=
                    unifiedStepCellDensity_le_five hnSize hj.le c₁ hCons1
                  calc _ ≤ (5 / (n : ℝ)) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) :=
                        mul_le_mul (div_le_div_of_nonneg_right hRho hnPos.le) (egloT3_le_24_sq_log hn3 hRB2 hm (M_dir := M_dir) c₁ c₂ B₃.1)
                          (by unfold egloT3; dsimp only; split_ifs; exact le_rfl; exact div_nonneg (egloBTrip_nonneg _ _ _ _ _ _ _ _) (Nat.cast_nonneg _)) (by positivity)
                    _ = _ := by field_simp [hnPos.ne'] <;> ring
                · have hEmp := paperRefinedCellPts_empty_of_not_cons hn p.R0 M_dir hCons1
                  have hZ : egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1 = 0 := by
                    unfold egloT3 egloBTrip; simp [hEmp, band3CollinearPairs]
                  rw [hZ, mul_zero]; positivity
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hM1 := mul_le_mul (hPrefQSl c₂ hc₂).2.1 (hPrefQSl c₂ hc₂).2.2 (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (by positivity)
        have hM2 := mul_le_mul hM1 hC1Sum (Finset.sum_nonneg fun _ _ => mul_nonneg (div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ _ _ _) hnPos.le) (by unfold egloT3; dsimp only; split_ifs; exact le_rfl; exact div_nonneg (egloBTrip_nonneg _ _ _ _ _ _ _ _) (Nat.cast_nonneg _))) (by have := egloEClock_pos p n j; positivity)
        have hM3 := mul_le_mul hM2 hQHat3 (abs_nonneg _) (by have := egloEClock_pos p n j; positivity)
        have hSqLe : (egloEClock p n j) ^ ((6 : ℝ) / 5) * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_le_of_le_one_right (Real.rpow_nonneg (egloEClock_pos p n j).le _) hE1
        have hEq : (320000 / (n : ℝ) ^ 2) * ((6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)) *
            (K_ref * (120 * (n : ℝ) * Real.log (n : ℝ))) * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3) =
            (K_ref * 320000 * (6 / c_beta) * 120 * c_Q ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) *
              ((egloEClock p n j) ^ ((6 : ℝ) / 5) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) * egloScaleB n m * qSl3 := by
          field_simp [hnPos.ne', hcBetaPos.ne'] <;> ring
        rw [hEq] at hM3; exact le_trans hM3 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqLe (by positivity)) hBscPos.le) hqSl3Pos.le)
      calc _ ≤ ∑ _c₂ ∈ spec.A_cur j, _ := Finset.sum_le_sum hEach
        _ = ((spec.A_cur j).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K_ref * _ := mul_le_mul_of_nonneg_right hActCard (by have := egloEClock_pos p n j; positivity)
        _ = _ := by ring
    -- Term 6 (`area_err`) + Term 7 (`alphaOsc_err`):
    have hαAvgLe : (if ((microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ) = 0 then 0 else
          (1 / ((microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ)) * ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃.1,
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ))) ≤
        certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) := by
      rw [if_neg (Nat.cast_ne_zero.mpr hB3Emp)]
      have hN3Pos : (0 : ℝ) < ((microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB3Emp)
      calc _ ≤ (1 / ((microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ)) * ∑ _v ∈ microSubCellPts hn p.R0 M_dir hm B₃.1,
              (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
              (concreteAlphaDiscDerivGen_le_const hn3 p.R0 M_dir RB2 hj.le v) (by positivity)) (by positivity)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hN3Pos.ne']
    have hC6 : ε_area * (if ((microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ) = 0 then 0 else
          (1 / ((microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ)) * ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃.1,
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ))) *
          |egloQHat hn p.R0 M_dir hm D₀ st B₃.1 σ₃ a isIm| ≤
        2 * certAlphaDiscDerivMax * ε_area * (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * qSl3 := by
      have hCQLe1 : c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT' : 3 * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * c_beta := hTolAll j le_rfl
        have hcBLe1 : c_beta ≤ 1 := by dsimp only [c_beta]; exact pow_le_one₀ (by unfold certEpsDir; positivity) (by unfold certEpsDir; norm_num)
        linarith
      have hQHL : |egloQHat hn p.R0 M_dir hm D₀ st B₃.1 σ₃ a isIm| ≤ 2 * egloScaleB n m * qSl3 := by
        have hM' := mul_le_mul_of_nonneg_right hCQLe1 (mul_nonneg hBscPos.le hqSl3Pos.le)
        rw [one_mul, ← mul_assoc] at hM'
        linarith [hQHat3, hM', mul_nonneg hBscPos.le hqSl3Pos.le]
      have hAvg0 : 0 ≤ (if ((microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ) = 0 then 0 else
          (1 / ((microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ)) * ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃.1,
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ))) := by
        rw [if_neg (Nat.cast_ne_zero.mpr hB3Emp)]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => mul_nonneg (concreteAlphaDiscDerivGen_nonneg _ _ _ _ _ _ _ _ _ _) (by positivity))
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hαAvgLe hε0) hQHL (abs_nonneg _) (by unfold certAlphaDiscDerivMax; positivity)
      linarith
    have hC7 : ((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃.1) σ₃).card : ℝ) * osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) ≤
        2 * osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * qSl3 := by
      have hQ3' : ((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃.1) σ₃).card : ℝ) ≤ 2 * egloScaleB n m * qSl3 := hQ3Le
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ3' hOscNN) (by positivity : 0 ≤ Real.log (n : ℝ) / (n : ℝ))
      linarith
    have hLogLeSq : Real.log (n : ℝ) / (n : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ) := div_le_div_of_nonneg_right (by nlinarith) hnPos.le
    have hSum5 : (∑ c₂ ∈ spec.A_cur j,
          ((spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
            (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
              |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B₃.1 σ₂ σ₃ a isIm -
               egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_le hj.le⟩ pref c₁ c₂ B₃.1 σ₂ σ₃ a isIm|) +
          (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
            (((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃.1) σ₃) ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) +
          (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
            (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
              |egloWhRhoHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_le hj.le⟩ pref c₁ c₂ B₃.1 a isIm| *
              concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ *
              (band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3)) +
          (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
            (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
              (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
              |∑ ij : Fin m × Fin m, egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 *
                (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| *
              (band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3)) +
          (spec.pCell j c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
            (|∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| /
              ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
            (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
              (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1) *
            |egloQHat hn p.R0 M_dir hm D₀ st B₃.1 σ₃ a isIm|)) =
        (∑ c₂ ∈ spec.A_cur j, (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
            |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B₃.1 σ₂ σ₃ a isIm -
             egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_le hj.le⟩ pref c₁ c₂ B₃.1 σ₂ σ₃ a isIm|)) +
        (∑ c₂ ∈ spec.A_cur j, (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃.1) σ₃) ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) +
        (∑ c₂ ∈ spec.A_cur j, (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            |egloWhRhoHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_le hj.le⟩ pref c₁ c₂ B₃.1 a isIm| *
            concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ *
            (band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3))) +
        (∑ c₂ ∈ spec.A_cur j, (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
            |∑ ij : Fin m × Fin m, egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃.1 *
              (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| *
            (band1SigProbStep M_dir n j B₃.1.cell σ₃ * qSl3))) +
        (∑ c₂ ∈ spec.A_cur j, (spec.pCell j c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (|∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| /
            ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
              egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1) *
          |egloQHat hn p.R0 M_dir hm D₀ st B₃.1 σ₃ a isIm|) := by
      simp_rw [Finset.sum_add_distrib]
    have hC1Le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogLeSq (by positivity : 0 ≤ (K_ref ^ 2 * (640000 / c_beta)) * c_S)) (Real.rpow_nonneg (egloEClock_pos p n j).le ((6 : ℝ) / 5))) hBscPos.le) hqSl3Pos.le
    have hC5Le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogLeSq (by positivity : 0 ≤ K_ref ^ 2 * 320000 * (6 / c_beta) * 120 * c_Q ^ 2)) (Real.rpow_nonneg (egloEClock_pos p n j).le ((6 : ℝ) / 5))) hBscPos.le) hqSl3Pos.le
    have hC4Le : (K_ref ^ 2 * (640000 / c_beta) * 5 * (48 * 26) * c_Q) * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 ≤
        (K_ref ^ 2 * (640000 / c_beta) * 5 * (48 * 26 + 72) * c_Q) * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
      have hCoef : K_ref ^ 2 * (640000 / c_beta) * 5 * (48 * 26) * c_Q ≤
          K_ref ^ 2 * (640000 / c_beta) * 5 * (48 * 26 + 72) * c_Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num) (by positivity)) hcQ0
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (by positivity))
        (Real.rpow_nonneg (egloEClock_pos p n j).le _)) hBscPos.le) hqSl3Pos.le
    refine le_trans hDc ?_
    have hD0' := add_le_add (add_le_add (hSum5.le.trans
      (add_le_add (add_le_add (add_le_add (add_le_add (le_trans hC1 hC1Le) hC2) hC3) (le_trans hC4 hC4Le)) (le_trans hC5 hC5Le))) hC6) hC7
    refine le_trans hD0' (le_of_eq ?_)
    dsimp only [M1_bd, C_part, L_fac, S_fac, A_fac, O_fac]; ring
  have hM1NN : 0 ≤ M1_bd := by
    dsimp only [M1_bd, C_part, L_fac, S_fac, A_fac, O_fac]
    have := egloEClock_pos p n j; have := p.c0_pos; unfold certAlphaDiscDerivMax; positivity
  have hFinal := stk_fourier_resClass_sum_le hD₀ (stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃.1) σ₃)
    (fun z => band3DelProb spec j st z - concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j z * (Real.log (n : ℝ) / (n : ℝ)))
    r_res hM1NN hM0Bd hM1Bd
  refine le_trans hFinal ?_
  have hBonus : 0 ≤ (3 * K_ref * (640000 / c_beta) * 2 + 10 * certAlphaDiscDerivMax) * L_fac + 2 * A_fac := by
    dsimp only [L_fac, A_fac]; have := egloEClock_pos p n j; unfold certAlphaDiscDerivMax; positivity
  have hEqTot : Err_fourier * egloScaleB n m * qSl3 =
      (M0_bd + 2 * M1_bd) + ((3 * K_ref * (640000 / c_beta) * 2 + 10 * certAlphaDiscDerivMax) * L_fac + 2 * A_fac) := by
    dsimp only [Err_fourier, C_F0, M0_bd, M1_bd, C_part, L_fac, S_fac, A_fac, O_fac]; ring
  linarith [hBonus, hEqTot]

end NoThreeInLine.Closure
