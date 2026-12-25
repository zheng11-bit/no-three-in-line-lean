import NoThreeInLine.Closure.ConcreteStkDriftFactors

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen


set_option maxHeartbeats 2800000

set_option maxHeartbeats 12500000 in
/-- Deterministic one-step Lipschitz bounds for `stkResVRef` and `stkResBarrierExact`! -/
theorem stkResVRef_and_barrier_oneStep_lip (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {n M_dir RB2 m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hK1Sm : conK1Post q * (certScheduleBaseActual.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1)
    (hK2Sm : (certScheduleBaseActual.c0 + conK2Post q) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1)
    (hm : 0 < m_micro) (hj : j < Nat.floor (certMass * (n : ℝ)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_op : ℕ := 2 * p.Mstk + 1
    let C_deltaQ : ℝ := conPsiEff + certAlphaDiscStepLip + 1
    let C_lip_ref : ℝ := ((p.Mstk + K_op * D + K_op : ℕ) : ℝ) * (320001 : ℝ) ^ (p.Mstk + K_op * D + K_op) * (p.uMax + 1 + C_deltaQ)
    let C_lip_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) *
      ((3 + p.Mstk + 2 * K_op * D + K_op : ℕ) : ℝ) *
      ((320002 : ℝ) * Real.exp (conK1Post q)) ^ (3 + p.Mstk + 2 * K_op * D + K_op) *
      (2 * p.c0 + 2 * conK2Post q + (2 * conK1Post q + 1) * (p.uMax + 1) * 320002 * Real.exp (conK1Post q) + C_deltaQ)
    let C_cv : ℝ := (q.Bstk : ℝ) ^ p.Mstk
    |stkResVRef hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j| ≤
      C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j ∧
    |stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j| ≤
      ((egloL n) ^ 15 * C_cv) * ((1 + 2 * p.c0) * C_lip_ref + 2 * C_lip_W) *
        (Real.log (n : ℝ) / (n : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
  intro p hn D K_op C_deltaQ C_lip_ref C_lip_W C_cv
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hInvN : 1 / (n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hLogGe1 hnPos.le
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  have hB1 : (1 : ℝ) ≤ (q.Bstk : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp q.Bstk_pos)
  have hCVLe : stkCV q n r.pathLen ≤ (egloL n) ^ 15 * C_cv := by
    unfold stkCV; dsimp [C_cv]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (Nat.sub_le _ _)) (by positivity)
  have hCVPos : 0 < stkCV q n r.pathLen := by unfold stkCV; have := egloL_pos (by omega : 2 ≤ n); positivity
  -- Generic finite product Lipschitz lemma:
  have hProdLip : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (x y : ι → ℝ) {B δ : ℝ},
      1 ≤ B → 0 ≤ δ → (∀ i ∈ s, |x i| ≤ B) → (∀ i ∈ s, |y i| ≤ B) → (∀ i ∈ s, |y i - x i| ≤ δ) →
      |(∏ i ∈ s, y i) - (∏ i ∈ s, x i)| ≤ (s.card : ℝ) * B ^ s.card * δ := by
    intro ι _ s x y B δ hB1 hδ0 hx hy hxy
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      have hId : y a * ∏ i ∈ s, y i - x a * ∏ i ∈ s, x i = (y a - x a) * ∏ i ∈ s, y i + x a * ((∏ i ∈ s, y i) - (∏ i ∈ s, x i)) := by ring
      rw [hId]
      have hPy : |∏ i ∈ s, y i| ≤ B ^ s.card := by
        rw [Finset.abs_prod]; calc _ ≤ ∏ _i ∈ s, B := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => hy i (Finset.mem_insert_of_mem hi)
          _ = B ^ s.card := Finset.prod_const B
      have hIH := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi)) (fun i hi => hy i (Finset.mem_insert_of_mem hi)) (fun i hi => hxy i (Finset.mem_insert_of_mem hi))
      have hT1 : |(y a - x a) * ∏ i ∈ s, y i| ≤ δ * B ^ s.card := by rw [abs_mul]; exact mul_le_mul (hxy a (Finset.mem_insert_self _ _)) hPy (abs_nonneg _) hδ0
      have hT2 : |x a * ((∏ i ∈ s, y i) - (∏ i ∈ s, x i))| ≤ B * ((s.card : ℝ) * B ^ s.card * δ) := by
        rw [abs_mul]; exact mul_le_mul (hx a (Finset.mem_insert_self _ _)) hIH (abs_nonneg _) (by linarith)
      have hBpow : B ^ s.card ≤ B ^ (s.card + 1) := by rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ B) s.card]
      have hTri := abs_add_le ((y a - x a) * ∏ i ∈ s, y i) (x a * ((∏ i ∈ s, y i) - (∏ i ∈ s, x i)))
      have hEq2 : B * ((s.card : ℝ) * B ^ s.card * δ) = (s.card : ℝ) * B ^ (s.card + 1) * δ := by rw [pow_succ]; ring
      nlinarith [mul_le_mul_of_nonneg_right hBpow hδ0]
  -- Component 1-step bounds (`ρ`, `β₁`, `β₀`, `qSl`):
  have hRhoLip : ∀ c : PaperRefinedCell p.R0,
      0 ≤ concreteRhoCell n j c ∧ concreteRhoCell n j c ≤ 320000 ∧
      0 ≤ concreteRhoCell n (j + 1) c ∧ concreteRhoCell n (j + 1) c ≤ 320000 ∧
      |concreteRhoCell n (j + 1) c - concreteRhoCell n j c| ≤ p.uMax / (n : ℝ) := fun c => by
    refine ⟨concreteRhoCell_nonneg j c, unifiedStepCellDensity_le hn hj.le c,
      concreteRhoCell_nonneg (j + 1) c, unifiedStepCellDensity_le hn (Nat.succ_le_of_lt hj) c, ?_⟩
    have hDiff : concreteRhoCell n (j + 1) c - concreteRhoCell n j c =
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c / (n : ℝ) := by
      unfold concreteRhoCell unifiedStepCellDensityGen; rw [Finset.sum_range_succ, mul_add]; ring
    rw [hDiff, abs_of_nonneg (div_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) hnPos.le)]
    exact div_le_div_of_nonneg_right (unifiedStageCellVel_le_uMax _ _) hnPos.le
  have hBetaLip : ∀ c : PaperRefinedCell p.R0, ∀ d : PaperBand1DirIdx p.R0,
      0 ≤ concreteBeta1Cell M_dir n j c d ∧ concreteBeta1Cell M_dir n j c d ≤ 1 ∧
      0 ≤ concreteBeta1Cell M_dir n (j + 1) c d ∧ concreteBeta1Cell M_dir n (j + 1) c d ≤ 1 ∧
      |concreteBeta1Cell M_dir n (j + 1) c d - concreteBeta1Cell M_dir n j c d| ≤ (p.uMax + 1) / (n : ℝ) ∧
      0 ≤ band1Beta0Step M_dir n j d.1 (c.band1Band d) ∧ band1Beta0Step M_dir n j d.1 (c.band1Band d) ≤ 1 ∧
      0 ≤ band1Beta0Step M_dir n (j + 1) d.1 (c.band1Band d) ∧ band1Beta0Step M_dir n (j + 1) d.1 (c.band1Band d) ≤ 1 ∧
      |band1Beta0Step M_dir n (j + 1) d.1 (c.band1Band d) - band1Beta0Step M_dir n j d.1 (c.band1Band d)| ≤ (p.uMax + 1) / (n : ℝ) := fun c d => by
    have hB1Le1 : ∀ t, 0 ≤ concreteBeta1Cell M_dir n t c d ∧ concreteBeta1Cell M_dir n t c d ≤ 1 := fun t => by
      unfold concreteBeta1Cell band1Beta1StepGen beta1Of
      refine ⟨mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le, ?_⟩
      exact stk_mul_exp_neg_le_one _
    have hB0Le1 : ∀ t, 0 ≤ band1Beta0Step M_dir n t d.1 (c.band1Band d) ∧ band1Beta0Step M_dir n t d.1 (c.band1Band d) ≤ 1 := fun t =>
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _))⟩
    set Λ0 := band1CumLoadStep M_dir n j d.1 (c.band1Band d)
    set Λ1 := band1CumLoadStep M_dir n (j + 1) d.1 (c.band1Band d)
    have hΛ00 : 0 ≤ Λ0 := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
    have hΛDiff : 0 ≤ Λ1 - Λ0 ∧ Λ1 - Λ0 ≤ (p.uMax + 1) / (n : ℝ) := by
      have hEq : Λ1 - Λ0 = band1TildeLambdaGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) M_dir (certStageOfStep n j) d.1 (c.band1Band d) / (n : ℝ) := by
        dsimp [Λ0, Λ1]; unfold band1CumLoadStep band1CumLoadStepGen; rw [Finset.sum_range_succ, mul_add]; ring
      rw [hEq]; refine ⟨div_nonneg (band1TildeLambdaGen_pos _ _ _ _ _ _).le hnPos.le, div_le_div_of_nonneg_right ?_ hnPos.le⟩
      exact (band1TildeLambda_le_uMax_add_one M_dir (certStageOfStep n j) d.1 (c.band1Band d)).2
    have hΛ1Cap : Λ1 ≤ 2 - 0.45 * certEpsDir := by
      have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k (fun d' hd' x y => (certM400_all_directions_pure d' hd' x y).1) hMSize hnSize d (c.band1Band d)
      have hMono : Λ1 ≤ band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d.1 (c.band1Band d) := by
        dsimp only [Λ1]; unfold band1CumLoadStep band1CumLoadStepGen
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hj)) fun _ _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (by positivity)
      have h45 : (45 / 100 : ℝ) = (0.45 : ℝ) := by norm_num
      rw [h45] at hEnd; exact le_trans hMono hEnd
    have hSpec0 := band1ParamOfLoad_spec (Λ := Λ0) hΛ00 (by linarith [show 0 < certEpsDir by unfold certEpsDir; norm_num])
    have hSpec1 := band1ParamOfLoad_spec (Λ := Λ1) (by linarith) (by linarith [show 0 < certEpsDir by unfold certEpsDir; norm_num])
    have hu0Le1 : band1ParamOfLoad Λ0 ≤ band1ParamOfLoad Λ1 := band1ParamOfLoad_mono hΛ00 (by linarith) (by linarith [show 0 < certEpsDir by unfold certEpsDir; norm_num])
    set u0 := band1ParamOfLoad Λ0; set u1 := band1ParamOfLoad Λ1
    have hCapDiff : (2 + u0) * Real.exp (-u0) - (2 + u1) * Real.exp (-u1) = Λ1 - Λ0 := by
      have h0 := hSpec0.2; have h1 := hSpec1.2; unfold band1Cap at h0 h1; linarith
    have hB0Diff : 0 ≤ Real.exp (-u0) - Real.exp (-u1) ∧ Real.exp (-u0) - Real.exp (-u1) ≤ Λ1 - Λ0 := by
      refine ⟨by linarith [Real.exp_le_exp.mpr (show -u1 ≤ -u0 by linarith)], ?_⟩
      have h1 : 1 + (u1 - u0) ≤ Real.exp (u1 - u0) := by linarith [Real.add_one_le_exp (u1 - u0)]
      have h2 : (1 + u1) ≤ (1 + u0) * Real.exp (u1 - u0) := by nlinarith [hSpec0.1, Real.exp_pos (u1 - u0)]
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-u1)).le
      rw [mul_assoc, ← Real.exp_add, show (u1 - u0) + (-u1) = -u0 by ring] at h3; linarith
    have hB1Diff : |u1 * Real.exp (-u1) - u0 * Real.exp (-u0)| ≤ Λ1 - Λ0 := by
      rw [show u1 * Real.exp (-u1) - u0 * Real.exp (-u0) = 2 * (Real.exp (-u0) - Real.exp (-u1)) - (Λ1 - Λ0) by linarith]
      exact abs_le.mpr ⟨by linarith [hB0Diff.1], by linarith [hB0Diff.2]⟩
    exact ⟨(hB1Le1 j).1, (hB1Le1 j).2, (hB1Le1 (j + 1)).1, (hB1Le1 (j + 1)).2, le_trans hB1Diff hΛDiff.2,
      (hB0Le1 j).1, (hB0Le1 j).2, (hB0Le1 (j + 1)).1, (hB0Le1 (j + 1)).2,
      by rw [abs_sub_comm]; change |Real.exp (-u0) - Real.exp (-u1)| ≤ _; rw [abs_of_nonneg hB0Diff.1]; exact le_trans hB0Diff.2 hΛDiff.2⟩
  have hQSlLip : ∀ c : PaperRefinedCell p.R0,
      let qRat := concreteQSlCell hn M_dir RB2 (j + 1) c / concreteQSlCell hn M_dir RB2 j c
      0 ≤ qRat ∧ qRat ≤ 1 ∧ |qRat - 1| ≤ C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) := fun c => by
    intro qRat
    have hPos : 0 < qRat := div_pos (Real.exp_pos _) (Real.exp_pos _)
    set g : ℝ → ℝ := fun x => concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c x
    set Δα : ℝ := ((∫ x in (0 : ℝ)..(1 / (n : ℝ)), g x) + 20 * p.C0 * p.uMax * p.eta1 / (n : ℝ)) * Real.log (n : ℝ)
    have hRatEq : qRat = Real.exp (-Δα) := by
      dsimp only [qRat, Δα, g]; unfold concreteQSlCell concreteQSlHatGen concreteAlphaTotGen
      rw [← Real.exp_sub]; congr 1; rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; ring
    have hΔ0 : 0 ≤ Δα := mul_nonneg (add_nonneg (intervalIntegral.integral_nonneg (by positivity) fun x hx =>
      concreteAlphaDiscDerivBarStepGen_nonneg _ _ _ _ hn _ _ _ j c hx.1) (by have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity)) hLogPos.le
    have hLe1 : qRat ≤ 1 := by rw [hRatEq]; exact Real.exp_le_one_iff.mpr (by linarith)
    have hQuad := left_integral_error (g := g) (h := 1 / (n : ℝ)) (L := certAlphaDiscStepLip) (by positivity)
      ((concreteAlphaDiscDerivBarStepGen_continuous hn p.R0 M_dir RB2 j c).continuousOn)
      (fun x hx => concreteAlphaDiscDerivBarStepGen_bounds hn3 p.R0 M_dir RB2 j c hx.1)
    have hg0 : g 0 = concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c := concreteAlphaDiscDerivBarStepGen_zero _ _ _ _ hn p.R0 M_dir RB2 j c
    have hαLe := concreteAlphaDiscDerivBarGen_le_const (by omega) p.R0 M_dir RB2 hj.le c
    have hΔHi : Δα ≤ C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) := by
      have hI := hQuad.2; rw [hg0] at hI
      have hLip1 : certAlphaDiscStepLip * (1 / (n : ℝ)) ^ 2 / 2 ≤ certAlphaDiscStepLip * (1 / (n : ℝ)) := by
        have h1 : (1 / (n : ℝ)) ^ 2 ≤ 1 / (n : ℝ) := by rw [sq]; nlinarith [div_nonneg zero_le_one hnPos.le, show (1 / (n : ℝ)) ≤ 1 by rw [div_le_one hnPos]; exact_mod_cast (by omega : 1 ≤ n)]
        unfold certAlphaDiscStepLip; nlinarith
      have hSum : (∫ x in (0 : ℝ)..(1 / (n : ℝ)), g x) + 20 * p.C0 * p.uMax * p.eta1 / (n : ℝ) ≤ C_deltaQ / (n : ℝ) := by
        have hPsi : 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax ≤ conPsiEff := by
          unfold conPsiEff; have := p.Cdir_pos; linarith [show 0 ≤ (D : ℝ) * p.Cdir by positivity]
        dsimp only [C_deltaQ]
        have h1 : (1 / (n : ℝ)) * g 0 ≤ certAlphaDiscDerivMax / (n : ℝ) := by rw [hg0, one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hαLe hnPos.le
        have h2 : certAlphaDiscStepLip * (1 / (n : ℝ)) = certAlphaDiscStepLip / (n : ℝ) := by ring
        have h3 : (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip) / (n : ℝ) ≤ C_deltaQ / (n : ℝ) :=
          div_le_div_of_nonneg_right (by dsimp [C_deltaQ]; linarith) hnPos.le
        have hAdd : (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip) / (n : ℝ) =
            20 * p.C0 * p.uMax * p.eta1 / (n : ℝ) + certAlphaDiscDerivMax / (n : ℝ) + certAlphaDiscStepLip / (n : ℝ) := by ring
        linarith













      calc Δα ≤ (C_deltaQ / (n : ℝ)) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hSum hLogPos.le
        _ = C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) := by ring
    refine ⟨hPos.le, hLe1, ?_⟩; rw [abs_of_nonpos (by linarith), neg_sub, hRatEq]; linarith [Real.add_one_le_exp (-Δα)]
  -- Factor `stkResVRef` and `stkResVScaleExact` via `ι_ref`!
  let ι_ref := {i // i ∈ r.template.nonRootPlacedSlots} ⊕ ({i // i ∈ r.template.nonRootOpenSlots} × PaperBand1DirIdx p.R0) ⊕ {i // i ∈ r.template.nonRootOpenSlots}
  let xRef : ι_ref → ℝ := fun e => match e with
    | Sum.inl ⟨i, _⟩ => concreteRhoCell n j (band3RegionResCell (r.template.region i))
    | Sum.inr (Sum.inl ⟨⟨i, _⟩, d⟩) => if r.template.sig i d = true then concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d
        else band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)
    | Sum.inr (Sum.inr _) => 1
  let yRef : ι_ref → ℝ := fun e => match e with
    | Sum.inl ⟨i, _⟩ => concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))
    | Sum.inr (Sum.inl ⟨⟨i, _⟩, d⟩) => if r.template.sig i d = true then concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d
        else band1Beta0Step M_dir n (j + 1) d.1 ((band3RegionResCell (r.template.region i)).band1Band d)
    | Sum.inr (Sum.inr ⟨i, _⟩) => concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) /
        concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))
  have hPlC : r.template.nonRootPlacedSlots.card ≤ p.Mstk :=
    le_trans (Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).1) (le_trans r.template.placedSlots_card_le r.len.2)
  have hOpC : r.template.nonRootOpenSlots.card ≤ K_op := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; have ht : r.len.1 < p.Mstk := r.len.2; dsimp only [K_op]; omega)
  have hRefCard : Fintype.card ι_ref ≤ p.Mstk + K_op * D + K_op := by
    have hDCard : Fintype.card (PaperBand1DirIdx p.R0) = D := rfl
    dsimp only [ι_ref]; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, hDCard]
    have := Nat.mul_le_mul_right D hOpC; omega
  have hRefProdLip : |(∏ e : ι_ref, yRef e) - (∏ e : ι_ref, xRef e)| ≤ C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) := by
    have hL := hProdLip Finset.univ xRef yRef (B := 320001) (δ := (p.uMax + 1 + C_deltaQ) * (Real.log (n : ℝ) / (n : ℝ)))
      (by norm_num) (by have := p.huMax_ge1; have := conPsiEff_ge_two; unfold C_deltaQ certAlphaDiscStepLip; positivity)
      (fun e _ => by
        rcases e with ⟨i, _⟩ | (⟨⟨i, _⟩, d⟩ | ⟨i, _⟩)
        · have h := hRhoLip (band3RegionResCell (r.template.region i)); rw [abs_of_nonneg h.1]; linarith [h.2.1]
        · have h := hBetaLip (band3RegionResCell (r.template.region i)) d; dsimp [xRef]; split_ifs
          · rw [abs_of_nonneg h.1]; linarith [h.2.1]
          · rw [abs_of_nonneg h.2.2.2.2.2.1]; linarith [h.2.2.2.2.2.2.1]
        · simp [xRef])
      (fun e _ => by
        rcases e with ⟨i, _⟩ | (⟨⟨i, _⟩, d⟩ | ⟨i, _⟩)
        · have h := hRhoLip (band3RegionResCell (r.template.region i)); rw [abs_of_nonneg h.2.2.1]; linarith [h.2.2.2.1]
        · have h := hBetaLip (band3RegionResCell (r.template.region i)) d; dsimp [yRef]; split_ifs
          · rw [abs_of_nonneg h.2.2.1]; linarith [h.2.2.2.1]
          · rw [abs_of_nonneg h.2.2.2.2.2.2.2.1]; linarith [h.2.2.2.2.2.2.2.2.1]
        · have h := hQSlLip (band3RegionResCell (r.template.region i)); dsimp [yRef]; rw [abs_of_nonneg h.1]; linarith [h.2.1])
      (fun e _ => by
        rcases e with ⟨i, _⟩ | (⟨⟨i, _⟩, d⟩ | ⟨i, _⟩)
        · have h := (hRhoLip (band3RegionResCell (r.template.region i))).2.2.2.2
          have hS : p.uMax / (n : ℝ) ≤ p.uMax * (Real.log (n : ℝ) / (n : ℝ)) := by
            calc p.uMax / (n : ℝ) = p.uMax * (1 / (n : ℝ)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hInvN (by have := p.huMax_ge1; linarith)
          have hC : 0 ≤ (1 + C_deltaQ) * (Real.log (n : ℝ) / (n : ℝ)) := by unfold C_deltaQ certAlphaDiscStepLip; have := conPsiEff_ge_two; positivity
          dsimp [xRef, yRef]; linarith
        · have h := hBetaLip (band3RegionResCell (r.template.region i)) d; dsimp [xRef, yRef]
          have hS : (p.uMax + 1) / (n : ℝ) ≤ (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by
            calc (p.uMax + 1) / (n : ℝ) = (p.uMax + 1) * (1 / (n : ℝ)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hInvN (by have := p.huMax_ge1; linarith)
          have hC : 0 ≤ C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) := by unfold C_deltaQ certAlphaDiscStepLip; have := conPsiEff_ge_two; positivity
          split_ifs
          · linarith [h.2.2.2.2.1]
          · linarith [h.2.2.2.2.2.2.2.2.2]
        · have h := (hQSlLip (band3RegionResCell (r.template.region i))).2.2; dsimp [xRef, yRef]
          have hC : 0 ≤ (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by have := p.huMax_ge1; positivity
          linarith)
    rw [Finset.card_univ] at hL
    have h1 : (Fintype.card ι_ref : ℝ) ≤ ((p.Mstk + K_op * D + K_op : ℕ) : ℝ) := by exact_mod_cast hRefCard
    have h2 : (320001 : ℝ) ^ Fintype.card ι_ref ≤ (320001 : ℝ) ^ (p.Mstk + K_op * D + K_op) := pow_le_pow_right₀ (by norm_num) hRefCard
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
      (show 0 ≤ (p.uMax + 1 + C_deltaQ) * (Real.log (n : ℝ) / (n : ℝ)) by have := p.huMax_ge1; have := conPsiEff_ge_two; unfold C_deltaQ certAlphaDiscStepLip; positivity)
    dsimp only [C_lip_ref]; linarith
  have hRefEq : ∀ (B_geo : ℝ),
      B_geo * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) * (∏ e : ι_ref, xRef e) =
        B_geo * (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
          (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i) *
            concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) ∧
      B_geo * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) * (∏ e : ι_ref, yRef e) =
        B_geo * (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
          (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i) *
            concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i))) := fun B_geo => by
    have hX : ∏ e : ι_ref, xRef e = (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i))) *
        (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i)) := by
      dsimp only [ι_ref]; rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
      simp only [xRef, Finset.prod_const_one, mul_one]
      rw [Finset.prod_coe_sort r.template.nonRootPlacedSlots (fun i => concreteRhoCell n j (band3RegionResCell (r.template.region i))),
          Finset.prod_coe_sort r.template.nonRootOpenSlots (fun i => ∏ d : PaperBand1DirIdx p.R0,
            if r.template.sig i d = true then concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d
            else band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d))]
      have hMid : (∏ i ∈ r.template.nonRootOpenSlots, ∏ d : PaperBand1DirIdx p.R0,
            if r.template.sig i d = true then concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d
            else band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) =
          ∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        unfold band1SigProbStep band1SigProbStepGen
        refine Finset.prod_congr rfl fun d _ => ?_
        cases h : r.template.sig i d <;> rfl
      rw [hMid]
    have hY : ∏ e : ι_ref, yRef e = (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))) *
        (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) /
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) := by
      dsimp only [ι_ref]; rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
      simp only [yRef]
      rw [Finset.prod_coe_sort r.template.nonRootPlacedSlots (fun i => concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))),
          Finset.prod_coe_sort r.template.nonRootOpenSlots (fun i => ∏ d : PaperBand1DirIdx p.R0,
            if r.template.sig i d = true then concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d
            else band1Beta0Step M_dir n (j + 1) d.1 ((band3RegionResCell (r.template.region i)).band1Band d)),
          Finset.prod_coe_sort r.template.nonRootOpenSlots (fun i => concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) /
            concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i)))]
      have hMid : (∏ i ∈ r.template.nonRootOpenSlots, ∏ d : PaperBand1DirIdx p.R0,
            if r.template.sig i d = true then concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d
            else band1Beta0Step M_dir n (j + 1) d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) =
          ∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        unfold band1SigProbStep band1SigProbStepGen
        refine Finset.prod_congr rfl fun d _ => ?_
        cases h : r.template.sig i d <;> rfl
      rw [hMid]; ring
    have hPl : ∀ t, (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
          (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n t (band3RegionResCell (r.template.region i))) =
        ∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n t (band3RegionResCell (r.template.region i)) / (n : ℝ) := fun t => by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
    have hQCancel : (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) /
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) =
        ∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => mul_div_cancel₀ _ (Real.exp_pos _).ne'
    constructor
    · rw [hX, Finset.prod_mul_distrib, ← hPl j]; ring
    · rw [hY, Finset.prod_mul_distrib, ← hPl (j + 1)]
      calc _ = B_geo * ((∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) * (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i)))) *
            ((∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i)) *
            ((∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) *
             (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) / concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))))) := by ring
        _ = _ := by rw [hQCancel]
  have hVRefDiff : |stkResVRef hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j| ≤
      C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
    have hE := hRefEq ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ)
    unfold stkResVRef; rw [← hE.1, ← hE.2, ← mul_sub, abs_mul]
    have hBaseLe : 0 ≤ ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) *
        (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) ∧
        ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) *
        (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) ≤
        stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le), ?_⟩
      unfold stkResVScale
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [stkResGeoEnv_pos (RB2 := RB2) hn3 hm r])
        (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    rw [abs_of_nonneg hBaseLe.1]
    calc _ ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j * (C_lip_ref * (Real.log (n : ℝ) / (n : ℝ))) :=
          mul_le_mul hBaseLe.2 hRefProdLip (abs_nonneg _) (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r j).le
      _ = _ := by ring
  have hVScExDiff : |stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r j| ≤
      C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
    have hE := hRefEq (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) + stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r)
    rw [stkResVScaleExact_eq_prod, stkResVScaleExact_eq_prod, ← hE.1, ← hE.2, ← mul_sub, abs_mul]
    have hEqV : (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) + stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r) *
        (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) =
        stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := rfl
    rw [hEqV, abs_of_pos (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r j)]
    calc _ ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j * (C_lip_ref * (Real.log (n : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hRefProdLip (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r j).le
      _ = _ := by ring
  have hEClkDiff : |egloEClock p n (j + 1) - egloEClock p n j| ≤ 2 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := by
    have hE0 := egloEClock_bounds p (k := j) (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hj.le)
    have hRat : egloEClock p n (j + 1) = Real.exp (p.c0 * (Real.log (n : ℝ) / (n : ℝ))) * egloEClock p n j := by
      unfold egloEClock eClock egloPsiStep; rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hRat, show Real.exp (p.c0 * (Real.log (n : ℝ) / (n : ℝ))) * egloEClock p n j - egloEClock p n j =
        (Real.exp (p.c0 * (Real.log (n : ℝ) / (n : ℝ))) - 1) * egloEClock p n j by ring, abs_mul, abs_of_pos (egloEClock_pos p n j)]
    have hArg0 : 0 ≤ p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := by have := p.c0_pos; positivity
    have hArg1 : p.c0 * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (conK2Post_pos q).le)
        (div_nonneg hLogPos.le hnPos.le)) hK2Sm
    have hExpC : Real.exp (p.c0 * (Real.log (n : ℝ) / (n : ℝ))) - 1 ≤ 2 * (p.c0 * (Real.log (n : ℝ) / (n : ℝ))) := by
      have hC := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.mpr hArg1) hArg0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hC
      have hE3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num); nlinarith
    rw [abs_of_nonneg (by linarith [Real.add_one_le_exp (p.c0 * (Real.log (n : ℝ) / (n : ℝ)))])]
    calc _ ≤ (2 * p.c0 * (Real.log (n : ℝ) / (n : ℝ))) * 1 := mul_le_mul (by simpa only [mul_assoc] using hExpC) hE0.2.2 (egloEClock_pos p n j).le (by have := p.c0_pos; positivity)
      _ = _ := mul_one _
  have hFVDiff : |stkResFV q n r.pathLen (j + 1) * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r (j + 1) -
      stkResFV q n r.pathLen j * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r j| ≤
      ((egloL n) ^ 15 * C_cv) * (1 + 2 * p.c0) * C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
    unfold stkResFV
    have hId : stkCV q n r.pathLen * egloEClock p n (j + 1) * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r (j + 1) -
        stkCV q n r.pathLen * egloEClock p n j * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r j =
        stkCV q n r.pathLen * ((egloEClock p n (j + 1) - egloEClock p n j) * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r (j + 1) +
          egloEClock p n j * (stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r j)) := by ring
    rw [hId, abs_mul, abs_of_pos hCVPos]
    have hVSc1Le : |stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r (j + 1)| ≤ C_lip_ref * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      have hB1' := (stkResBarrierExact_le_const_vScale (RB2 := RB2) q hQD hn3 hm r (Nat.succ_le_of_lt hj)).1
      have hNN := le_trans (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk r (j + 1)).1 (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk r (j + 1)).2
      rw [abs_of_nonneg hNN]
      have hAnti := stkResVScale_anti (RB2 := RB2) hn3 hm r (Nat.le_succ j)
      have hCexLe : (320000 : ℝ) ^ p.Mstk ≤ C_lip_ref := by
        dsimp only [C_lip_ref]
        have h1 : (1 : ℝ) ≤ ((p.Mstk + K_op * D + K_op : ℕ) : ℝ) := by exact_mod_cast (by dsimp [K_op]; omega : 1 ≤ p.Mstk + K_op * D + K_op)
        have h2 : (320000 : ℝ) ^ p.Mstk ≤ (320001 : ℝ) ^ (p.Mstk + K_op * D + K_op) :=
          le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (pow_le_pow_right₀ (by norm_num) (by omega))
        have h3 : (1 : ℝ) ≤ p.uMax + 1 + C_deltaQ := by unfold C_deltaQ certAlphaDiscStepLip; have := p.huMax_ge1; have := conPsiEff_ge_two; linarith
        have h0 : 0 ≤ (320001 : ℝ) ^ (p.Mstk + K_op * D + K_op) := by positivity
        exact (h2.trans (le_mul_of_one_le_left h0 h1)).trans (le_mul_of_one_le_right
          (mul_nonneg (zero_le_one.trans h1) h0) h3)
      exact le_trans (le_trans hB1' (mul_le_mul_of_nonneg_left hAnti (by positivity))) (mul_le_mul_of_nonneg_right hCexLe (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r j).le)
    have hE0Le1 := (egloEClock_bounds p (k := j) (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hj.le)).2.2
    have hT1 : |(egloEClock p n (j + 1) - egloEClock p n j) * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r (j + 1)| ≤
        (2 * p.c0 * (Real.log (n : ℝ) / (n : ℝ))) * (C_lip_ref * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) := by
      rw [abs_mul]; exact mul_le_mul hEClkDiff hVSc1Le (abs_nonneg _) (by have := p.c0_pos; positivity)
    have hT2 : |egloEClock p n j * (stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r j)| ≤
        1 * (C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) := by
      rw [abs_mul, abs_of_pos (egloEClock_pos p n j)]; exact mul_le_mul hE0Le1 hVScExDiff (abs_nonneg _) zero_le_one
    have hIn : |(egloEClock p n (j + 1) - egloEClock p n j) * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r (j + 1) +
        egloEClock p n j * (stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r j)| ≤
        (1 + 2 * p.c0) * C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      linarith [abs_add_le ((egloEClock p n (j + 1) - egloEClock p n j) * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r (j + 1))
        (egloEClock p n j * (stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r j))]
    calc stkCV q n r.pathLen * _ ≤ ((egloL n) ^ 15 * C_cv) * ((1 + 2 * p.c0) * C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) :=
          mul_le_mul hCVLe hIn (abs_nonneg _) (by dsimp [C_cv]; positivity)
      _ = _ := by ring
  -- `stkResWCrit` difference via `ι_W`:
  have hWDiff : |stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r j| ≤
      ((egloL n) ^ 15 * C_cv) * C_lip_W * (Real.log (n : ℝ) / (n : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
    let ampMul : ℝ → ℝ := fun x => localAmp (conK1Post q) (Real.log (n : ℝ)) x * (x + 1)
    have hAmpLip : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 320000 → 0 ≤ y → y ≤ 320000 → |y - x| ≤ (p.uMax + 1) / (n : ℝ) →
        |ampMul x| ≤ 320002 * Real.exp (conK1Post q) ∧ |ampMul y| ≤ 320002 * Real.exp (conK1Post q) ∧
        |ampMul y - ampMul x| ≤ (2 * conK1Post q + 1) * (p.uMax + 1) * 320002 * Real.exp (conK1Post q) * (Real.log (n : ℝ) / (n : ℝ)) := by
      intro x y hx0 hxHi hy0 hyHi hxy
      have hAx := localAmp_bounds (conK1Post_pos q).le hLogPos hx0
      have hAy := localAmp_bounds (conK1Post_pos q).le hLogPos hy0
      have hB1' : |ampMul x| ≤ 320002 * Real.exp (conK1Post q) := by
        dsimp [ampMul]; rw [abs_of_nonneg (mul_nonneg (by linarith [hAx.1]) (by linarith))]; nlinarith [Real.exp_pos (conK1Post q)]
      have hB2' : |ampMul y| ≤ 320002 * Real.exp (conK1Post q) := by
        dsimp [ampMul]; rw [abs_of_nonneg (mul_nonneg (by linarith [hAy.1]) (by linarith))]; nlinarith [Real.exp_pos (conK1Post q)]
      have hADiff : |localAmp (conK1Post q) (Real.log (n : ℝ)) y - localAmp (conK1Post q) (Real.log (n : ℝ)) x| ≤
          2 * conK1Post q * (p.uMax + 1) * Real.exp (conK1Post q) * (Real.log (n : ℝ) / (n : ℝ)) := by
        set a := conK1Post q * Real.log (n : ℝ) * min x (1 / Real.log (n : ℝ))
        set b := conK1Post q * Real.log (n : ℝ) * min y (1 / Real.log (n : ℝ))
        have hMinLip : |min y (1 / Real.log (n : ℝ)) - min x (1 / Real.log (n : ℝ))| ≤ |y - x| := by
          have h1 : -(y - x) ≤ |y - x| := neg_le_abs _
          have h2 : y - x ≤ |y - x| := le_abs_self _
          rw [abs_le]; constructor
          · rcases le_total y (1 / Real.log (n : ℝ)) with hy | hy <;> rcases le_total x (1 / Real.log (n : ℝ)) with hx | hx
            · rw [min_eq_left hy, min_eq_left hx]; linarith
            · rw [min_eq_left hy, min_eq_right hx]; linarith
            · rw [min_eq_right hy, min_eq_left hx]; linarith
            · rw [min_eq_right hy, min_eq_right hx]; linarith [abs_nonneg (y - x)]
          · rcases le_total y (1 / Real.log (n : ℝ)) with hy | hy <;> rcases le_total x (1 / Real.log (n : ℝ)) with hx | hx
            · rw [min_eq_left hy, min_eq_left hx]; linarith
            · rw [min_eq_left hy, min_eq_right hx]; linarith
            · rw [min_eq_right hy, min_eq_left hx]; linarith
            · rw [min_eq_right hy, min_eq_right hx]; linarith [abs_nonneg (y - x)]

        have hba : |b - a| ≤ conK1Post q * (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by
          rw [show b - a = conK1Post q * Real.log (n : ℝ) * (min y (1 / Real.log (n : ℝ)) - min x (1 / Real.log (n : ℝ))) by dsimp [a, b]; ring,
              abs_mul, abs_of_nonneg (mul_nonneg (conK1Post_pos q).le hLogPos.le)]
          calc conK1Post q * Real.log (n : ℝ) * |min y (1 / Real.log (n : ℝ)) - min x (1 / Real.log (n : ℝ))|
              ≤ conK1Post q * Real.log (n : ℝ) * ((p.uMax + 1) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left (le_trans hMinLip hxy) (mul_nonneg (conK1Post_pos q).le hLogPos.le)
            _ = _ := by ring
        have hba1 : |b - a| ≤ 1 := le_trans hba hK1Sm
        have haLe : a ≤ conK1Post q := by
          dsimp [a]; have h1 := mul_le_mul_of_nonneg_left (min_le_right x (1 / Real.log (n : ℝ))) (mul_nonneg (conK1Post_pos q).le hLogPos.le)
          have hE : conK1Post q * Real.log (n : ℝ) * (1 / Real.log (n : ℝ)) = conK1Post q := by field_simp [hLogPos.ne']
          linarith
        have hbLe : b ≤ conK1Post q := by
          dsimp [b]; have h1 := mul_le_mul_of_nonneg_left (min_le_right y (1 / Real.log (n : ℝ))) (mul_nonneg (conK1Post_pos q).le hLogPos.le)
          have hE : conK1Post q * Real.log (n : ℝ) * (1 / Real.log (n : ℝ)) = conK1Post q := by field_simp [hLogPos.ne']
          linarith
        have hExpDiff : ∀ {u v : ℝ}, u ≤ v → v ≤ conK1Post q → v - u ≤ 1 → Real.exp v - Real.exp u ≤ 2 * Real.exp (conK1Post q) * (v - u) := by
          intro u v huv hv hvu1
          rw [show Real.exp v - Real.exp u = Real.exp u * (Real.exp (v - u) - 1) by rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
          have hC := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.mpr hvu1) (sub_nonneg.mpr huv) (by ring)
          simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hC
          have hE3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
          have hEu : Real.exp u ≤ Real.exp (conK1Post q) := Real.exp_le_exp.mpr (le_trans huv hv)
          have hd : 0 ≤ v-u := sub_nonneg.mpr huv
          have hC1 : Real.exp (v-u) - 1 ≤ 2 * (v-u) := by
            nlinarith only [hC, mul_le_mul_of_nonneg_left hE3 hd]
          exact ((mul_le_mul_of_nonneg_left hC1 (Real.exp_pos u).le).trans
            (mul_le_mul_of_nonneg_right hEu (mul_nonneg (by norm_num) hd))).trans_eq (by ring)
        change |Real.exp b - Real.exp a| ≤ _
        rcases le_total a b with hab | hba'
        · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab))]
          have h1 := hExpDiff hab hbLe (by rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hba1; exact hba1)
          have h2 : b - a ≤ conK1Post q * (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hba
          nlinarith [Real.exp_pos (conK1Post q)]
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba'))]
          have h1 := hExpDiff hba' haLe (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba')] at hba1; exact hba1)
          have h2 : a - b ≤ conK1Post q * (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba')] at hba
          nlinarith [Real.exp_pos (conK1Post q)]
      refine ⟨hB1', hB2', ?_⟩
      rw [show ampMul y - ampMul x = (localAmp (conK1Post q) (Real.log (n : ℝ)) y - localAmp (conK1Post q) (Real.log (n : ℝ)) x) * (y + 1) +
          localAmp (conK1Post q) (Real.log (n : ℝ)) x * (y - x) by dsimp [ampMul]; ring]
      have hT1 : |(localAmp (conK1Post q) (Real.log (n : ℝ)) y - localAmp (conK1Post q) (Real.log (n : ℝ)) x) * (y + 1)| ≤
          (2 * conK1Post q * (p.uMax + 1) * Real.exp (conK1Post q) * (Real.log (n : ℝ) / (n : ℝ))) * 320002 := by
        have hY1 : 0 ≤ y + 1 := add_nonneg hy0 zero_le_one
        rw [abs_mul, abs_of_nonneg hY1]
        exact mul_le_mul hADiff (by linarith only [hyHi]) hY1 ((abs_nonneg _).trans hADiff)
      have hT2 : |localAmp (conK1Post q) (Real.log (n : ℝ)) x * (y - x)| ≤ Real.exp (conK1Post q) * ((p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ))) := by
        rw [abs_mul, abs_of_nonneg (by linarith [hAx.1])]
        have hS : (p.uMax + 1) / (n : ℝ) ≤ (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by
          calc (p.uMax + 1) / (n : ℝ) = (p.uMax + 1) * (1 / (n : ℝ)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hInvN (by have := p.huMax_ge1; linarith)
        exact mul_le_mul hAx.2 (le_trans hxy hS) (abs_nonneg _) (Real.exp_pos _).le
      nlinarith [abs_add_le ((localAmp (conK1Post q) (Real.log (n : ℝ)) y - localAmp (conK1Post q) (Real.log (n : ℝ)) x) * (y + 1))
        (localAmp (conK1Post q) (Real.log (n : ℝ)) x * (y - x)), Real.exp_pos (conK1Post q),
        show 0 ≤ (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) by have := p.huMax_ge1; positivity]
    let ι_W := Fin 2 ⊕ {i // i ∈ r.template.nonRootPlacedSlots} ⊕
      ({i // i ∈ r.template.nonRootOpenSlots} × PaperBand1DirIdx p.R0) ⊕
      ({i // i ∈ r.template.nonRootOpenSlots} × PaperBand1DirIdx p.R0) ⊕ {i // i ∈ r.template.nonRootOpenSlots}
    let xW : ι_W → ℝ := fun e => match e with
      | Sum.inl ⟨0, _⟩ => egloEClock p n j
      | Sum.inl ⟨1, _⟩ => Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ)) - 2 * conK2Post q)
      | Sum.inr (Sum.inl ⟨i, _⟩) => ampMul (concreteRhoCell n j (band3RegionResCell (r.template.region i)))
      | Sum.inr (Sum.inr (Sum.inl ⟨⟨i, _⟩, d⟩)) => if r.template.sig i d = true then ampMul (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) else 1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨i, _⟩, d⟩))) => if r.template.sig i d = false then band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) else 1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 1
    let yW : ι_W → ℝ := fun e => match e with
      | Sum.inl ⟨0, _⟩ => egloEClock p n (j + 1)
      | Sum.inl ⟨1, _⟩ => Real.exp (conK2Post q * (((j + 1 : ℕ) : ℝ) / (n : ℝ)) - 2 * conK2Post q)
      | Sum.inr (Sum.inl ⟨i, _⟩) => ampMul (concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i)))
      | Sum.inr (Sum.inr (Sum.inl ⟨⟨i, _⟩, d⟩)) => if r.template.sig i d = true then ampMul (concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d) else 1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨i, _⟩, d⟩))) => if r.template.sig i d = false then band1Beta0Step M_dir n (j + 1) d.1 ((band3RegionResCell (r.template.region i)).band1Band d) else 1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, _⟩))) => concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) /
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))
    have hWCard : Fintype.card ι_W ≤ 3 + p.Mstk + 2 * K_op * D + K_op := by
      have hDCard : Fintype.card (PaperBand1DirIdx p.R0) = D := rfl
      dsimp only [ι_W]; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hDCard]
      have := Nat.mul_le_mul_right D hOpC
      rw [show 2 * K_op * D = K_op * D + K_op * D by ring]
      omega
    have hExpK2Le1 : ∀ t ≤ Nat.floor (certMass * (n : ℝ)), Real.exp (conK2Post q * ((t : ℝ) / (n : ℝ)) - 2 * conK2Post q) ≤ 1 := fun t ht => by
      apply Real.exp_le_one_iff.mpr
      have ht2 : (t : ℝ) / (n : ℝ) ≤ 2 := by
        have htR : (t : ℝ) ≤ certMass * (n : ℝ) := le_trans (Nat.cast_le.mpr ht) (Nat.floor_le (by unfold certMass; positivity))
        have hM2 : certMass ≤ 2 := by unfold certMass; norm_num
        rw [div_le_iff₀ hnPos]; nlinarith
      nlinarith [conK2Post_pos q]
    have hExpK2Diff : |Real.exp (conK2Post q * (((j + 1 : ℕ) : ℝ) / (n : ℝ)) - 2 * conK2Post q) -
        Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ)) - 2 * conK2Post q)| ≤ 2 * conK2Post q * (Real.log (n : ℝ) / (n : ℝ)) := by
      set a := conK2Post q * ((j : ℝ) / (n : ℝ)) - 2 * conK2Post q
      set h := conK2Post q / (n : ℝ)
      have hEq : conK2Post q * (((j + 1 : ℕ) : ℝ) / (n : ℝ)) - 2 * conK2Post q = a + h := by dsimp [a, h]; push_cast; ring
      rw [hEq, Real.exp_add, show Real.exp a * Real.exp h - Real.exp a = Real.exp a * (Real.exp h - 1) by ring, abs_mul, abs_of_pos (Real.exp_pos a)]
      have hh0 : 0 ≤ h := div_nonneg (conK2Post_pos q).le hnPos.le
      have hh1 : h ≤ 1 := by
        have h1 : conK2Post q / (n : ℝ) ≤ conK2Post q * (Real.log (n : ℝ) / (n : ℝ)) := by
          calc conK2Post q / (n : ℝ) = conK2Post q * (1 / (n : ℝ)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hInvN (conK2Post_pos q).le
        exact h1.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left p.c0_pos.le) (div_nonneg hLogPos.le hnPos.le)).trans hK2Sm)
      have hExpC : Real.exp h - 1 ≤ 2 * h := by
        have hC := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.mpr hh1) hh0 (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hC
        have hE3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num); nlinarith
      rw [abs_of_nonneg (by linarith [Real.add_one_le_exp h])]
      have ha1 := hExpK2Le1 j hj.le
      calc Real.exp a * (Real.exp h - 1) ≤ 1 * (2 * h) := mul_le_mul ha1 hExpC (by linarith [Real.add_one_le_exp h]) zero_le_one
        _ = 2 * conK2Post q * (1 / (n : ℝ)) := by dsimp [h]; ring
        _ ≤ 2 * conK2Post q * (Real.log (n : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left hInvN (by linarith [conK2Post_pos q])
    set B_W : ℝ := 320002 * Real.exp (conK1Post q)
    set δ_W : ℝ := (2 * p.c0 + 2 * conK2Post q + (2 * conK1Post q + 1) * (p.uMax + 1) * 320002 * Real.exp (conK1Post q) + C_deltaQ) * (Real.log (n : ℝ) / (n : ℝ))
    have hBWGe1 : 1 ≤ B_W := by dsimp [B_W]; linarith [Real.one_le_exp (conK1Post_pos q).le]
    have hδWNN : 0 ≤ δ_W := by dsimp [δ_W, C_deltaQ]; unfold certAlphaDiscStepLip; have := p.c0_pos; have := conK2Post_pos q; have := conK1Post_pos q; have := p.huMax_ge1; have := conPsiEff_ge_two; positivity
    have hWProdLip : |(∏ e : ι_W, yW e) - (∏ e : ι_W, xW e)| ≤ (Fintype.card ι_W : ℝ) * B_W ^ Fintype.card ι_W * δ_W := by
      have hL := hProdLip Finset.univ xW yW hBWGe1 hδWNN
        (fun e _ => by
          rcases e with ⟨k, hk⟩ | (⟨i, _⟩ | (⟨⟨i, _⟩, d⟩ | (⟨⟨i, _⟩, d⟩ | ⟨i, _⟩)))
          · interval_cases k
            · rw [abs_of_pos (egloEClock_pos p n j)]; linarith [(egloEClock_bounds p (k := j) (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hj.le)).2.2]
            · rw [abs_of_pos (Real.exp_pos _)]; linarith [hExpK2Le1 j hj.le]
          · have hR := hRhoLip (band3RegionResCell (r.template.region i))
            exact (hAmpLip hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.1 (hR.2.2.2.2.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hnPos.le))).1
          · have hB := hBetaLip (band3RegionResCell (r.template.region i)) d; dsimp [xW]; split_ifs
            · exact (hAmpLip hB.1 (by linarith [hB.2.1]) hB.2.2.1 (by linarith [hB.2.2.2.1]) hB.2.2.2.2.1).1
            · rw [abs_one]; exact hBWGe1
          · have hB := hBetaLip (band3RegionResCell (r.template.region i)) d; dsimp [xW]; split_ifs
            · rw [abs_of_nonneg hB.2.2.2.2.2.1]; linarith [hB.2.2.2.2.2.2.1]
            · rw [abs_one]; exact hBWGe1
          · dsimp [xW]; rw [abs_one]; exact hBWGe1)
        (fun e _ => by
          rcases e with ⟨k, hk⟩ | (⟨i, _⟩ | (⟨⟨i, _⟩, d⟩ | (⟨⟨i, _⟩, d⟩ | ⟨i, _⟩)))
          · interval_cases k
            · rw [abs_of_pos (egloEClock_pos p n (j + 1))]; linarith [(egloEClock_bounds p (k := j+1) (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact Nat.succ_le_of_lt hj)).2.2]
            · rw [abs_of_pos (Real.exp_pos _)]; linarith [hExpK2Le1 (j + 1) (Nat.succ_le_of_lt hj)]
          · have hR := hRhoLip (band3RegionResCell (r.template.region i))
            exact (hAmpLip hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.1 (hR.2.2.2.2.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hnPos.le))).2.1
          · have hB := hBetaLip (band3RegionResCell (r.template.region i)) d; dsimp [yW]; split_ifs
            · exact (hAmpLip hB.1 (by linarith [hB.2.1]) hB.2.2.1 (by linarith [hB.2.2.2.1]) hB.2.2.2.2.1).2.1
            · rw [abs_one]; exact hBWGe1
          · have hB := hBetaLip (band3RegionResCell (r.template.region i)) d; dsimp [yW]; split_ifs
            · rw [abs_of_nonneg hB.2.2.2.2.2.2.2.1]; linarith [hB.2.2.2.2.2.2.2.2.1]
            · rw [abs_one]; exact hBWGe1
          · have hQ := hQSlLip (band3RegionResCell (r.template.region i)); dsimp [yW]; rw [abs_of_nonneg hQ.1]; linarith [hQ.2.1])
        (fun e _ => by
          have hP1 : 0 ≤ 2 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := by have := p.c0_pos; positivity
          have hP2 : 0 ≤ 2 * conK2Post q * (Real.log (n : ℝ) / (n : ℝ)) := by have := conK2Post_pos q; positivity
          have hP3 : 0 ≤ (2 * conK1Post q + 1) * (p.uMax + 1) * 320002 * Real.exp (conK1Post q) * (Real.log (n : ℝ) / (n : ℝ)) := by have := conK1Post_pos q; have := p.huMax_ge1; positivity
          have hP4 : 0 ≤ C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) := by unfold C_deltaQ certAlphaDiscStepLip; have := conPsiEff_ge_two; positivity
          have hδEq : δ_W = 2 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) + 2 * conK2Post q * (Real.log (n : ℝ) / (n : ℝ)) +
              (2 * conK1Post q + 1) * (p.uMax + 1) * 320002 * Real.exp (conK1Post q) * (Real.log (n : ℝ) / (n : ℝ)) +
              C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) := by dsimp [δ_W]; ring
          rcases e with ⟨k, hk⟩ | (⟨i, _⟩ | (⟨⟨i, _⟩, d⟩ | (⟨⟨i, _⟩, d⟩ | ⟨i, _⟩)))
          · interval_cases k
            · dsimp [xW, yW]; linarith
            · dsimp [xW, yW]; linarith
          · have hR := hRhoLip (band3RegionResCell (r.template.region i))
            have hA := (hAmpLip hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.1 (hR.2.2.2.2.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hnPos.le))).2.2
            dsimp [xW, yW]; linarith
          · have hB := hBetaLip (band3RegionResCell (r.template.region i)) d; dsimp [xW, yW]; split_ifs
            · have hA := (hAmpLip hB.1 (by linarith [hB.2.1]) hB.2.2.1 (by linarith [hB.2.2.2.1]) hB.2.2.2.2.1).2.2; linarith
            · rw [sub_self, abs_zero]; exact hδWNN
          · have hB := hBetaLip (band3RegionResCell (r.template.region i)) d; dsimp [xW, yW]; split_ifs
            · have hS : (p.uMax + 1) / (n : ℝ) ≤ (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by
                calc (p.uMax + 1) / (n : ℝ) = (p.uMax + 1) * (1 / (n : ℝ)) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left hInvN (by have := p.huMax_ge1; linarith)
              have hA1 : (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) ≤ (2 * conK1Post q + 1) * (p.uMax + 1) * 320002 * Real.exp (conK1Post q) * (Real.log (n : ℝ) / (n : ℝ)) := by
                have hG : 1 ≤ (2 * conK1Post q + 1) * 320002 * Real.exp (conK1Post q) := by
                  have := conK1Post_pos q; nlinarith [Real.one_le_exp (conK1Post_pos q).le]
                have hM := mul_le_mul_of_nonneg_right hG (show 0 ≤ (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) by have := p.huMax_ge1; positivity)
                linarith
              linarith [hB.2.2.2.2.2.2.2.2.2]
            · rw [sub_self, abs_zero]; exact hδWNN
          · have hQ := (hQSlLip (band3RegionResCell (r.template.region i))).2.2; dsimp [xW, yW]; linarith)
      simpa [Finset.card_univ] using hL
    have hWEq :
        stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r j =
          (conBeta0Inv * stkCV q n r.pathLen * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (2 * conK2Post q) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) * (∏ e : ι_W, xW e) ∧
        stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) =
          (conBeta0Inv * stkCV q n r.pathLen * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (2 * conK2Post q) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) * (∏ e : ι_W, yW e) := by
      have hProdF : ∀ (b : Bool) (g : Fin (2 * r.pathLen + 1) → PaperBand1DirIdx p.R0 → ℝ),
          (∏ i : {i // i ∈ r.template.nonRootOpenSlots}, ∏ d : PaperBand1DirIdx p.R0, if r.template.sig i.1 d = b then g i.1 d else 1) =
          ∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = b), g i d := fun b g => by
        rw [Finset.prod_coe_sort r.template.nonRootOpenSlots (fun i => ∏ d : PaperBand1DirIdx p.R0, if r.template.sig i d = b then g i d else 1)]
        refine Finset.prod_congr rfl fun i _ => (Finset.prod_filter _ _).symm
      have hQCancel : (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) *
          (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) /
            concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) =
          ∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => mul_div_cancel₀ _ (Real.exp_pos _).ne'
      have hExp2 : ∀ t : ℕ, Real.exp (2 * conK2Post q) * Real.exp (conK2Post q * ((t : ℝ) / (n : ℝ)) - 2 * conK2Post q) =
          Real.exp (conK2Post q * ((t : ℝ) / (n : ℝ))) := fun t => by rw [← Real.exp_add]; congr 1; ring
      constructor
      · dsimp only [ι_W]; rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type,
          Fin.prod_univ_two, Fintype.prod_prod_type, Fintype.prod_prod_type]
        simp only [xW, Finset.prod_const_one, mul_one]
        rw [Finset.prod_coe_sort r.template.nonRootPlacedSlots (fun i => ampMul (concreteRhoCell n j (band3RegionResCell (r.template.region i)))),
            hProdF true (fun i d => ampMul (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d)),
            hProdF false (fun i d => band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d))]
        unfold stkResWCrit stkResPostGVVScaleExact stkBeta0Prod; dsimp only [ampMul]
        rw [← hExp2 j]; ring
      · dsimp only [ι_W]; rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type,
          Fin.prod_univ_two, Fintype.prod_prod_type, Fintype.prod_prod_type]
        simp only [yW]
        rw [Finset.prod_coe_sort r.template.nonRootPlacedSlots (fun i => ampMul (concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i)))),
            hProdF true (fun i d => ampMul (concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d)),
            hProdF false (fun i d => band1Beta0Step M_dir n (j + 1) d.1 ((band3RegionResCell (r.template.region i)).band1Band d)),
            Finset.prod_coe_sort r.template.nonRootOpenSlots (fun i => concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) /
              concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i)))]
        unfold stkResWCrit stkResPostGVVScaleExact stkBeta0Prod stkResVScale; dsimp only [ampMul]
        rw [← hExp2 (j + 1), ← hQCancel]; ring



































    rw [hWEq.1, hWEq.2, ← mul_sub, abs_mul]
    have hLNeg1 : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hLGe1 (neg_nonpos.mpr (by have := q.Mfac_pos; positivity))
    have hPrefLe : |conBeta0Inv * stkCV q n r.pathLen * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (2 * conK2Post q) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j| ≤
        conBeta0Inv * ((egloL n) ^ 15 * C_cv) * Real.exp (2 * conK2Post q) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      have hNN : 0 ≤ conBeta0Inv * stkCV q n r.pathLen * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (2 * conK2Post q) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
        have := conBeta0Inv_pos; have := stkCV_pos q (n := n) (by omega) r.pathLen; have := Real.rpow_pos_of_pos (egloL_pos (by omega : 2 ≤ n)) (-(3 * (q.Mfac : ℝ))); have := stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r j; positivity
      rw [abs_of_nonneg hNN]
      have h1 : stkCV q n r.pathLen * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) ≤ (egloL n) ^ 15 * C_cv := by
        exact (mul_le_of_le_one_right hCVPos.le hLNeg1).trans hCVLe
      have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 conBeta0Inv_pos.le)
        (mul_nonneg (Real.exp_pos (2 * conK2Post q)).le (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r j).le)
      simpa only [mul_assoc] using hM
    have hCardB : (Fintype.card ι_W : ℝ) * B_W ^ Fintype.card ι_W * δ_W ≤
        ((3 + p.Mstk + 2 * K_op * D + K_op : ℕ) : ℝ) * B_W ^ (3 + p.Mstk + 2 * K_op * D + K_op) * δ_W :=
      mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast hWCard) (pow_le_pow_right₀ hBWGe1 hWCard) (by positivity) (by positivity)) hδWNN
    calc _ ≤ (conBeta0Inv * ((egloL n) ^ 15 * C_cv) * Real.exp (2 * conK2Post q) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) *
            (((3 + p.Mstk + 2 * K_op * D + K_op : ℕ) : ℝ) * B_W ^ (3 + p.Mstk + 2 * K_op * D + K_op) * δ_W) :=
          mul_le_mul hPrefLe (le_trans hWProdLip hCardB) (abs_nonneg _) (by dsimp [C_cv]; have := conBeta0Inv_pos; have := stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r j; positivity)
      _ = _ := by dsimp [C_lip_W, B_W, δ_W]; ring
  refine ⟨hVRefDiff, ?_⟩
  unfold stkResBarrierExact
  have hSub : (stkResFV q n r.pathLen (j + 1) * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r (j + 1) +
        2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r (j + 1)) -
      (stkResFV q n r.pathLen j * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r j +
        2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r j) =
      (stkResFV q n r.pathLen (j + 1) * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r (j + 1) -
        stkResFV q n r.pathLen j * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r j) +
      2 * (stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r j) := by ring
  rw [hSub]
  have hTri := abs_add_le (stkResFV q n r.pathLen (j + 1) * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r (j + 1) -
      stkResFV q n r.pathLen j * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r j)
    (2 * (stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r j))
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hTri
  exact hTri.trans ((add_le_add hFVDiff
    (mul_le_mul_of_nonneg_left hWDiff (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring))


end NoThreeInLine.Closure
