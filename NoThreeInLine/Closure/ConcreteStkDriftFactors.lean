import NoThreeInLine.Closure.ConcreteStkDriftPart2

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen


set_option maxHeartbeats 2800000

private lemma stk_pow_sum {ι : Type*} [DecidableEq ι] (a : ℝ) (s : Finset ι) (f : ι → ℕ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, pow_add, ih]

/-! #### 5e. Scale Helpers & Master Supermartingale Drift `condExp_stkResPostZProc_le_zero` -/

/-- Factor-count bound `nonRootPlacedSlots.card + nonRootState1Count ≤ q.Mfac` and `nonRootOpenSlots.card ≤ q.Mfac`. -/
lemma stkRes_fac_le_Mfac (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {n M_dir m_micro D₀ : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk) :
    r.template.nonRootPlacedSlots.card + r.template.nonRootState1Count ≤ q.Mfac ∧
    r.template.nonRootOpenSlots.card ≤ q.Mfac := by
  let p := certScheduleBaseActual
  have hPL : r.len.1 + 1 ≤ p.Mstk := r.len.2
  have hPlLe : r.template.nonRootPlacedSlots.card ≤ p.Mstk :=
    le_trans (Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).1)
      (le_trans r.template.placedSlots_card_le hPL)
  have hOpLe : r.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
    le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
  have hS1Le : r.template.nonRootState1Count ≤ (2 * p.Mstk + 1) * q.D := by
    unfold Band3PathTemplateRes.nonRootState1Count
    calc ∑ i ∈ r.template.nonRootOpenSlots, (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true).card
        ≤ ∑ _i ∈ r.template.nonRootOpenSlots, q.D := Finset.sum_le_sum fun _ _ => le_trans (Finset.card_le_univ _) hQD
      _ = r.template.nonRootOpenSlots.card * q.D := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * p.Mstk + 1) * q.D := Nat.mul_le_mul_right q.D hOpLe
  have hD1 : 1 ≤ q.D := q.hD_pos
  unfold ScheduleBase.DEMParams.Mfac
  exact ⟨by linarith only [hPlLe,hS1Le,Nat.zero_le q.D],
    by nlinarith only [hOpLe,hD1,Nat.zero_le p.Mstk]⟩

/-- Monotonicity of `stkResVScale`: non-increasing in time `k₁ ≤ k₂`. -/
lemma stkResVScale_anti {n M_dir RB2 m_micro D₀ M_stk : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m_micro)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    stkResVScale (by omega) M_dir RB2 hm D₀ M_stk r k₂ ≤
      stkResVScale (by omega) M_dir RB2 hm D₀ M_stk r k₁ := by
  unfold stkResVScale
  refine mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun _ _ => concreteQSlCell_anti (by omega) hk _)
    (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (stkResGeoEnv_pos (RB2 := RB2) hn3 hm r).le)
      (Finset.prod_nonneg fun _ _ => by positivity))

/-- Uniform upper bounds on `stkResVScaleExact`, `stkResWCrit`, and `stkResBarrierExact` in terms of `stkResVScale`! -/
lemma stkResBarrierExact_le_const_vScale (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {n M_dir RB2 m_micro D₀ : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m_micro)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ))) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let C_ex : ℝ := (320000 : ℝ) ^ p.Mstk
    let C_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) *
      ((320001 : ℝ) * Real.exp (conK1Post q)) ^ q.Mfac
    let C_cv : ℝ := (q.Bstk : ℝ) ^ p.Mstk
    stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k ≤ C_ex * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k ∧
    stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k ≤
      ((egloL n) ^ 15 * C_cv) * C_W * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k ∧
    stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r k ≤
      ((egloL n) ^ 15 * C_cv) * (C_ex + 2 * C_W) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by
  intro p hn C_ex C_W C_cv
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  have hVS0 : 0 ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r k).le
  have hPL : r.pathLen ≤ p.Mstk := r.len.2
  have hPlLe : r.template.nonRootPlacedSlots.card ≤ p.Mstk :=
    le_trans (Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).1)
      (le_trans r.template.placedSlots_card_le hPL)
  have hBetaLe1 : ∀ (c : PaperRefinedCell p.R0) (d : PaperBand1DirIdx p.R0), 0 ≤ concreteBeta1Cell M_dir n k c d ∧ concreteBeta1Cell M_dir n k c d ≤ 1 := fun c d => by
    unfold concreteBeta1Cell band1Beta1StepGen beta1Of
    refine ⟨mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le, ?_⟩
    exact stk_mul_exp_neg_le_one _
  have hBeta0Le1 : 0 ≤ stkBeta0Prod r k ∧ stkBeta0Prod r k ≤ 1 := by
    unfold stkBeta0Prod
    refine ⟨Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le,
      Finset.prod_le_one₀ (fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) fun _ _ =>
        Finset.prod_le_one₀ (fun _ _ => (Real.exp_pos _).le) fun _ _ =>
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _))⟩
  have hCVLe : stkCV q n r.pathLen ≤ (egloL n) ^ 15 * C_cv := by
    unfold stkCV; dsimp only [C_cv]
    have hB1 : (1 : ℝ) ≤ (q.Bstk : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp q.Bstk_pos)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (Nat.sub_le p.Mstk r.pathLen)) (by positivity)
  have hEx : stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k ≤ C_ex * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by
    unfold stkResVScaleExact stkResVScaleFull
    have hPl : ∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) ≤ C_ex := by
      calc _ ≤ ∏ _i ∈ r.template.nonRootPlacedSlots, (320000 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => concreteRhoCell_nonneg k _) fun _ _ => unifiedStepCellDensity_le hn hkN _
        _ = (320000 : ℝ) ^ r.template.nonRootPlacedSlots.card := Finset.prod_const _
        _ ≤ C_ex := pow_le_pow_right₀ (by norm_num) hPlLe
    have hOp : ∏ i ∈ r.template.nonRootOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => Finset.prod_nonneg fun _ _ => (hBetaLe1 _ _).1)
        (fun _ _ => Finset.prod_le_one₀ (fun _ _ => (hBetaLe1 _ _).1) fun _ _ => (hBetaLe1 _ _).2)
    have hP1 := mul_le_mul hPl hOp (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (hBetaLe1 _ _).1) (by positivity)
    rw [mul_one] at hP1
    have hP2 := mul_le_mul hP1 hBeta0Le1.2 hBeta0Le1.1 (by positivity); rw [mul_one] at hP2
    calc stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k *
            (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
              concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) * stkBeta0Prod r k
        = stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k *
            ((∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
             (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
               concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) * stkBeta0Prod r k) := by ring
      _ ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k * C_ex := mul_le_mul_of_nonneg_left hP2 hVS0
      _ = C_ex * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by ring
  have hEClk1 : egloEClock p n k ≤ 1 := (egloEClock_bounds p (n := n) (k := k) (by omega : 1 < n) le_rfl hkN).2.2
  have hW : stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k ≤
      ((egloL n) ^ 15 * C_cv) * C_W * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by
    unfold stkResWCrit stkResPostGVVScaleExact
    have hL1 : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hLGe1 (neg_nonpos.mpr (by have := q.Mfac_pos; positivity))
    have hExpK2 : Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) ≤ Real.exp (2 * conK2Post q) := by
      apply Real.exp_le_exp.mpr
      have hkLe2 : (k : ℝ) / (n : ℝ) ≤ 2 := by
        have hkR : (k : ℝ) ≤ certMass * (n : ℝ) :=
          le_trans (Nat.cast_le.mpr hkN) (Nat.floor_le (by unfold certMass; positivity))
        have hM2 : certMass ≤ 2 := by unfold certMass; norm_num
        rw [div_le_iff₀ hnPos]; nlinarith
      nlinarith [conK2Post_pos q]
    have hPlProd : ∏ i ∈ r.template.nonRootPlacedSlots,
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1) ≤
        ((320001 : ℝ) * Real.exp (conK1Post q)) ^ r.template.nonRootPlacedSlots.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))])) fun i _ => ?_
      have hA := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i)))).2
      have hR : concreteRhoCell n k (band3RegionResCell (r.template.region i)) ≤ 320000 :=
        unifiedStepCellDensity_le hn hkN (band3RegionResCell (r.template.region i))
      have hM := mul_le_mul hA (by linarith only [hR] : concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1 ≤ 320001)
        (by linarith [concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))]) (Real.exp_pos _).le
      linarith only [hM]
    have hOpProd : ∏ i ∈ r.template.nonRootOpenSlots,
          ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1) ≤
        ((320001 : ℝ) * Real.exp (conK1Post q)) ^ r.template.nonRootState1Count := by
      unfold Band3PathTemplateRes.nonRootState1Count
      rw [stk_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one)) fun i _ => ?_
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one)) fun d _ => ?_
      have hA := (localAmp_bounds (conK1Post_pos q).le hLogPos (hBetaLe1 (band3RegionResCell (r.template.region i)) d).1).2
      have hB := (hBetaLe1 (band3RegionResCell (r.template.region i)) d).2
      have hM := mul_le_mul hA (by linarith only [hB] : concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1 ≤ 320001)
        (by linarith [(hBetaLe1 (band3RegionResCell (r.template.region i)) d).1]) (Real.exp_pos _).le
      linarith
    have hProdComb : (∏ i ∈ r.template.nonRootPlacedSlots,
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
              (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
          (∏ i ∈ r.template.nonRootOpenSlots,
            ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
                (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) ≤
        ((320001 : ℝ) * Real.exp (conK1Post q)) ^ q.Mfac := by
      have hM := mul_le_mul hPlProd hOpProd
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one))
        (by positivity)
      rw [← pow_add] at hM
      have hB1 : (1 : ℝ) ≤ (320001 : ℝ) * Real.exp (conK1Post q) := by linarith [Real.one_le_exp (conK1Post_pos q).le]
      exact le_trans hM (pow_le_pow_right₀ hB1 (stkRes_fac_le_Mfac q hQD r).1)
    have hCore1 : stkCV q n r.pathLen * egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
          Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) ≤
        ((egloL n) ^ 15 * C_cv) * Real.exp (2 * conK2Post q) := by
      have h1 : stkCV q n r.pathLen * egloEClock p n k ≤ (egloL n) ^ 15 * C_cv := by
        have := mul_le_mul hCVLe hEClk1 (egloEClock_pos p n k).le (by dsimp [C_cv]; have : (0 : ℝ) < (q.Bstk : ℝ) := (by exact_mod_cast q.Bstk_pos); positivity)
        simpa only [mul_one] using this
      have h2 : stkCV q n r.pathLen * egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) ≤ (egloL n) ^ 15 * C_cv := by
        have := mul_le_mul h1 hL1 (Real.rpow_pos_of_pos (egloL_pos (by omega)) _).le (by dsimp [C_cv]; have : (0 : ℝ) < (q.Bstk : ℝ) := (by exact_mod_cast q.Bstk_pos); positivity)
        simpa only [mul_one] using this
      exact mul_le_mul h2 hExpK2 (Real.exp_pos _).le (by dsimp [C_cv]; have : (0 : ℝ) < (q.Bstk : ℝ) := (by exact_mod_cast q.Bstk_pos); positivity)
    have hCore2 := mul_le_mul hCore1 hProdComb
      (mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg (n := n) k _) zero_le_one))
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one)))
      (by dsimp [C_cv]; have : (0 : ℝ) < (q.Bstk : ℝ) := (by exact_mod_cast q.Bstk_pos); positivity)
    have hCore3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCore2 hVS0) hBeta0Le1.1) conBeta0Inv_pos.le
    have hB0Drop := mul_le_mul_of_nonneg_left hBeta0Le1.2
      (show 0 ≤ conBeta0Inv * ((egloL n) ^ 15 * C_cv * Real.exp (2 * conK2Post q) *
        ((320001 : ℝ) * Real.exp (conK1Post q)) ^ q.Mfac) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k from
        mul_nonneg (mul_nonneg conBeta0Inv_pos.le (by dsimp only [C_cv]; have := q.Bstk_pos; positivity)) hVS0)

    calc _ ≤ conBeta0Inv * (((egloL n) ^ 15 * C_cv * Real.exp (2 * conK2Post q) * ((320001 : ℝ) * Real.exp (conK1Post q)) ^ q.Mfac) *
              stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k * stkBeta0Prod r k) := by linarith only [hCore3]
      _ ≤ conBeta0Inv * (((egloL n) ^ 15 * C_cv * Real.exp (2 * conK2Post q) * ((320001 : ℝ) * Real.exp (conK1Post q)) ^ q.Mfac) *
              stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k * 1) := by linarith only [hB0Drop]
      _ = _ := by dsimp [C_W]; ring
  refine ⟨hEx, hW, ?_⟩
  unfold stkResBarrierExact stkResFV
  have hFVLe : stkCV q n r.pathLen * egloEClock p n k ≤ (egloL n) ^ 15 * C_cv := by
    have := mul_le_mul hCVLe hEClk1 (egloEClock_pos p n k).le (by dsimp [C_cv]; have : (0 : ℝ) < (q.Bstk : ℝ) := (by exact_mod_cast q.Bstk_pos); positivity)
    simpa only [mul_one] using this
  have hEx0 : 0 ≤ stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k :=
    le_trans (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk r k).1
      (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk r k).2
  have hT1 := mul_le_mul hFVLe hEx hEx0 (by dsimp [C_cv]; have : (0 : ℝ) < (q.Bstk : ℝ) := (by exact_mod_cast q.Bstk_pos); positivity)
  linarith only [hT1,hW]

/-- Sharp `e(k)`-preserving comparison `stkResVScale r k ≤ (L_n^{3 M_fac} / e(k)) * stkResWCrit q r k`! -/
theorem stkResVScale_le_wCrit_div_eClock (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 m_micro D₀ : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hm : 0 < m_micro) {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k ≤
      ((egloL n) ^ (3 * q.Mfac) / egloEClock p n k) * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k := by
  intro p hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLPos : 0 < egloL n := egloL_pos (by omega)
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  have hEPos : 0 < egloEClock p n k := egloEClock_pos p n k
  have hB0 := stkBeta0Prod_bounds hn hM hDiv80k hMSize hnSize hkN r
  have hInvGe : 1 ≤ conBeta0Inv * stkBeta0Prod r k := by
    have hPos : 0 < conBeta0Lo ^ (Fintype.card (PaperBand1DirIdx p.R0) * (2 * p.Mstk + 1)) := pow_pos conBeta0Lo_pos _
    have hInvEq : conBeta0Inv * conBeta0Lo ^ (Fintype.card (PaperBand1DirIdx p.R0) * (2 * p.Mstk + 1)) = 1 := by
      unfold conBeta0Inv; exact one_div_mul_cancel hPos.ne'
    linarith [mul_le_mul_of_nonneg_left hB0.1 conBeta0Inv_pos.le]
  have hCVGe1 : 1 ≤ stkCV q n r.pathLen := by
    unfold stkCV
    have hB1 : (1 : ℝ) ≤ (q.Bstk : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp q.Bstk_pos)
    exact real_one_le_mul_stk (one_le_pow₀ hLGe1) (one_le_pow₀ hB1)
  have hExpK2Ge1 : 1 ≤ Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) :=
    Real.one_le_exp (mul_nonneg (conK2Post_pos q).le (by positivity))
  have hPGe1 : 1 ≤ ∏ i ∈ r.template.nonRootPlacedSlots,
      localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
        (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1) :=
    real_one_le_prod_stk fun i _ =>
      real_one_le_mul_stk (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteRhoCell_nonneg k _)).1
        (by linarith [concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))])
  have hBGe1 : 1 ≤ ∏ i ∈ r.template.nonRootOpenSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
          (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1) :=
    real_one_le_prod_stk fun i _ => real_one_le_prod_stk fun d _ =>
      real_one_le_mul_stk (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteBeta1Cell_nonneg M_dir n k _ _)).1
        (by linarith [concreteBeta1Cell_nonneg M_dir n k (band3RegionResCell (r.template.region i)) d])
  have hVSPos := stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r k
  have hWGe : egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k ≤
      stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k := by
    unfold stkResWCrit stkResPostGVVScaleExact
    have hProdGe := real_one_le_mul_stk
      (real_one_le_mul_stk (real_one_le_mul_stk (real_one_le_mul_stk hCVGe1 hExpK2Ge1) hPGe1) hBGe1)
      hInvGe
    have hMul := le_mul_of_one_le_right (mul_nonneg (mul_nonneg hEPos.le (Real.rpow_pos_of_pos hLPos (-(3 * (q.Mfac : ℝ)))).le) hVSPos.le) hProdGe
    linarith
  have hInv : ((egloL n) ^ (3 * q.Mfac) / egloEClock p n k) * (egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ)))) = 1 := by
    have h2 : (egloL n) ^ (3 * q.Mfac) * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) = 1 := by
      rw [← Real.rpow_natCast (egloL n) (3 * q.Mfac), ← Real.rpow_add hLPos]
      have : ((3 * q.Mfac : ℕ) : ℝ) + -(3 * (q.Mfac : ℝ)) = 0 := by push_cast; ring
      rw [this, Real.rpow_zero]
    calc _ = (egloEClock p n k / egloEClock p n k) * ((egloL n) ^ (3 * q.Mfac) * (egloL n) ^ (-(3 * (q.Mfac : ℝ)))) := by ring
      _ = 1 := by rw [div_self hEPos.ne', h2, one_mul]
  calc stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k
      = ((egloL n) ^ (3 * q.Mfac) / egloEClock p n k) *
          (egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) := by
        rw [← mul_assoc, hInv, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hWGe (by positivity)

/-- Exact `(1 / ρ₀) * stkResVScaleExact r k ≤ (L_n^{3 M_fac} / e(k)) * stkResWCrit q r k` for any placed slot `i₀`! -/
lemma inv_rho_mul_stkResVScaleExact_le_wCrit (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 m_micro D₀ : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m_micro)
    {k : ℕ} (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (i₀ : Fin (2 * (r.len.1 + 1) + 1)) (hi₀ : i₀ ∈ r.template.nonRootPlacedSlots)
    (hρ0Pos : 0 < concreteRhoCell n k (band3RegionResCell (r.template.region i₀))) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    (1 / concreteRhoCell n k (band3RegionResCell (r.template.region i₀))) *
      stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k ≤
    ((egloL n) ^ (3 * q.Mfac) / egloEClock p n k) * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k := by
  intro p hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLPos : 0 < egloL n := egloL_pos (by omega)
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  have hEPos : 0 < egloEClock p n k := egloEClock_pos p n k
  have hVSPos := stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r k
  have hInv1 : 1 ≤ conBeta0Inv := by
    unfold conBeta0Inv
    rw [one_le_div (pow_pos conBeta0Lo_pos _)]
    exact pow_le_one₀ conBeta0Lo_pos.le conBeta0Lo_le_one
  have hCVGe1 : 1 ≤ stkCV q n r.pathLen := by
    unfold stkCV
    have hB1 : (1 : ℝ) ≤ (q.Bstk : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp q.Bstk_pos)
    exact real_one_le_mul_stk (one_le_pow₀ hLGe1) (one_le_pow₀ hB1)
  have hExpK2Ge1 : 1 ≤ Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) :=
    Real.one_le_exp (mul_nonneg (conK2Post_pos q).le (by positivity))
  have hPlCmp : (1 / concreteRhoCell n k (band3RegionResCell (r.template.region i₀))) *
      (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) ≤
      ∏ i ∈ r.template.nonRootPlacedSlots,
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1) := by
    rw [← Finset.mul_prod_erase r.template.nonRootPlacedSlots _ hi₀,
        ← Finset.mul_prod_erase r.template.nonRootPlacedSlots _ hi₀, ← mul_assoc,
        one_div_mul_cancel hρ0Pos.ne', one_mul]
    have h1 : 1 ≤ localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i₀))) *
        (concreteRhoCell n k (band3RegionResCell (r.template.region i₀)) + 1) :=
      real_one_le_mul_stk (localAmp_bounds (conK1Post_pos q).le hLogPos hρ0Pos.le).1 (by linarith)
    have hRest : ∏ i ∈ r.template.nonRootPlacedSlots.erase i₀, concreteRhoCell n k (band3RegionResCell (r.template.region i)) ≤
        ∏ i ∈ r.template.nonRootPlacedSlots.erase i₀,
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1) :=
      Finset.prod_le_prod₀ (fun _ _ => concreteRhoCell_nonneg k _) fun i _ => by
        have hA := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i)))).1
        have hR := concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))
        exact le_trans (le_add_of_nonneg_right zero_le_one)
          (le_mul_of_one_le_left (add_nonneg hR zero_le_one) hA)
    calc _ ≤ 1 * _ := by rw [one_mul]; exact hRest
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg (n := n) k _) zero_le_one))
  have hOpCmp : ∏ i ∈ r.template.nonRootOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d ≤
      ∏ i ∈ r.template.nonRootOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1) :=
    Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _) fun i _ =>
      Finset.prod_le_prod₀ (fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _) fun d _ => by
        have hA := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteBeta1Cell_nonneg M_dir n k (band3RegionResCell (r.template.region i)) d)).1
        have hB := concreteBeta1Cell_nonneg M_dir n k (band3RegionResCell (r.template.region i)) d
        exact le_trans (le_add_of_nonneg_right zero_le_one)
          (le_mul_of_one_le_left (add_nonneg hB zero_le_one) hA)
  have hB0NN : 0 ≤ stkBeta0Prod r k :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hWGe : egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
      ((1 / concreteRhoCell n k (band3RegionResCell (r.template.region i₀))) * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k) ≤
      stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k := by
    unfold stkResWCrit stkResPostGVVScaleExact stkResVScaleExact stkResVScaleFull
    have hP1 := mul_le_mul hPlCmp hOpCmp
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _)
      (Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg (n := n) k _) zero_le_one))
    have hP2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP1 hVSPos.le) hB0NN
    have hMidNN : 0 ≤ (∏ i ∈ r.template.nonRootPlacedSlots,
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
        (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) *
        stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k * stkBeta0Prod r k :=
      mul_nonneg (mul_nonneg (mul_nonneg
        (Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg (n := n) k _) zero_le_one))
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one)))
        hVSPos.le) hB0NN
    have hLHS : egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
        ((1 / concreteRhoCell n k (band3RegionResCell (r.template.region i₀))) *
          (stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k *
            (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
              concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) * stkBeta0Prod r k)) =
        (egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ)))) *
          (((1 / concreteRhoCell n k (band3RegionResCell (r.template.region i₀))) *
              (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)))) *
            (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
              concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k * stkBeta0Prod r k) := by ring
    rw [hLHS]
    calc _ ≤ (egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ)))) *
              ((stkCV q n r.pathLen * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ)))) *
                ((∏ i ∈ r.template.nonRootPlacedSlots,
                    localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
                      (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
                  (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
                    localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
                      (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) *
                  stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k * stkBeta0Prod r k)) :=
          mul_le_mul_of_nonneg_left (le_trans hP2 (le_mul_of_one_le_left hMidNN (real_one_le_mul_stk hCVGe1 hExpK2Ge1)))
            (mul_nonneg hEPos.le (Real.rpow_pos_of_pos hLPos _).le)
      _ ≤ conBeta0Inv * _ :=
          le_mul_of_one_le_left (mul_nonneg (mul_nonneg hEPos.le (Real.rpow_pos_of_pos hLPos _).le)
            (mul_nonneg (mul_nonneg (le_trans zero_le_one hCVGe1) (Real.exp_pos _).le) hMidNN)) hInv1
      _ = _ := by ring
  have hInv : ((egloL n) ^ (3 * q.Mfac) / egloEClock p n k) * (egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ)))) = 1 := by
    have h2 : (egloL n) ^ (3 * q.Mfac) * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) = 1 := by
      rw [← Real.rpow_natCast (egloL n) (3 * q.Mfac), ← Real.rpow_add hLPos]
      have : ((3 * q.Mfac : ℕ) : ℝ) + -(3 * (q.Mfac : ℝ)) = 0 := by push_cast; ring
      rw [this, Real.rpow_zero]
    calc _ = (egloEClock p n k / egloEClock p n k) * ((egloL n) ^ (3 * q.Mfac) * (egloL n) ^ (-(3 * (q.Mfac : ℝ)))) := by ring
      _ = 1 := by rw [div_self hEPos.ne', h2, one_mul]
  calc (1 / concreteRhoCell n k (band3RegionResCell (r.template.region i₀))) * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k
      = ((egloL n) ^ (3 * q.Mfac) / egloEClock p n k) *
          (egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
            ((1 / concreteRhoCell n k (band3RegionResCell (r.template.region i₀))) * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k)) := by
        rw [← mul_assoc, hInv, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hWGe (by positivity)


end NoThreeInLine.Closure
