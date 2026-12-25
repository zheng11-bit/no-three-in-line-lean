import NoThreeInLine.Closure.ConcreteStkDevSmooth

namespace NoThreeInLine.Closure
open Classical NoThreeInLine NoThreeInLine.Process NoThreeInLine.Continuum
open NoThreeInLine.Analytic NoThreeInLine.DEM
open scoped BigOperators

attribute [local implicit_reducible] StkResIdx.pathLen stkResParentIdx
set_option maxHeartbeats 800000

/-- Helper: `concreteRhoCell n k c ≤ certMaxStageRate * (k - k₀) / n` when `paperRefinedCellEntryTick n p.R0 c = k₀`. -/
lemma concreteRhoCell_le_rate_mul_sub_of_entryTick {n k₀ k : ℕ} (hn : 0 < n)
    (c : PaperRefinedCell certScheduleBaseActual.R0)
    (hcLive : paperRefinedCellIsLive certScheduleBaseActual.R0 c)
    (hcCons : ∀ j₁ : Fin 10000, c.phase1Slice = some j₁ → c.coarseCell.2.1 < 150)
    (hEntry : paperRefinedCellEntryTick n certScheduleBaseActual.R0 c = k₀)
    (hk0Le : k₀ ≤ k) (hkN : k ≤ Nat.floor (certMass * (n : ℝ))) :
    concreteRhoCell n k c ≤ certMaxStageRate * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold concreteRhoCell unifiedStepCellDensityGen
  have hZeroLt : ∀ t ∈ Finset.range k₀,
      unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n t) c = 0 := fun t ht => by
    have htLt : t < paperRefinedCellEntryTick n certScheduleBaseActual.R0 c := hEntry.symm ▸ Finset.mem_range.mp ht
    exact unifiedStageCellVel_eq_zero_of_lt_entryTick ((Finset.mem_range.mp ht).trans_le (hk0Le.trans hkN)) hcCons htLt
  have hSplit : (∑ t ∈ Finset.range k,
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n t) c) =
      ∑ t ∈ Finset.Ico k₀ k,
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n t) c := by
    have hU : Finset.range k = Finset.range k₀ ∪ Finset.Ico k₀ k := by
      ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hD : Disjoint (Finset.range k₀) (Finset.Ico k₀ k) :=
      Finset.disjoint_left.mpr fun t h1 h2 => by
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
    rw [hU, Finset.sum_union hD, Finset.sum_eq_zero hZeroLt, zero_add]
  rw [hSplit]
  have hSumLe : (∑ t ∈ Finset.Ico k₀ k,
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n t) c) ≤
      ((k - k₀ : ℕ) : ℝ) * certMaxStageRate := by
    calc _ ≤ ∑ _t ∈ Finset.Ico k₀ k, certMaxStageRate :=
            Finset.sum_le_sum fun t _ => unifiedStageCellVel_le_max (certStageOfStep n t) c
      _ = ((Finset.Ico k₀ k).card : ℝ) * certMaxStageRate := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((k - k₀ : ℕ) : ℝ) * certMaxStageRate := by rw [Nat.card_Ico]
  calc (1 / (n : ℝ)) * _ ≤ (1 / (n : ℝ)) * (((k - k₀ : ℕ) : ℝ) * certMaxStageRate) :=
        mul_le_mul_of_nonneg_left hSumLe (by positivity)
    _ = certMaxStageRate * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) := by ring

variable {n M R m d : ℕ}

/-- What remains of one new placement after cancelling the open-site factor. -/
noncomputable def stkDevRatio
    (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk) (a b : ℕ) (j : Fin r.pathLen) : ℝ :=
  let c := band3RegionResCell (r.template.region (midSlot j))
  concreteRhoCell n b c / (∏ u : PaperBand1DirIdx certScheduleBaseActual.R0,
    band1BetaTotStep M n a u.1 (c.band1Band u))

lemma stkDevRatio_nonneg (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk) (a b : ℕ)
    (j : Fin r.pathLen) : 0 ≤ stkDevRatio r a b j := by
  dsimp only [stkDevRatio]
  exact div_nonneg (concreteRhoCell_nonneg _ _)
    (Finset.prod_nonneg (fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le))

lemma stkDevIdeal_nonneg (hn : 0 < n) (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk)
    (a b : ℕ) (j : Fin r.pathLen) : 0 ≤ stkResIdealFac hn M R r a b j := by
  dsimp only [stkResIdealFac]
  exact div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) (Nat.cast_nonneg _))
    (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le)
      (Real.exp_pos _).le)

lemma stkDev_ideal_cancel (hn : 0 < n) (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk)
    (a b : ℕ) (j : Fin r.pathLen) :
    concreteQSlCell hn M R a (band3RegionResCell (r.template.region (midSlot j))) *
      stkResIdealFac hn M R r a b j = 1 / (n : ℝ) * stkDevRatio r a b j := by
  have hq : 0 < concreteQSlCell hn M R a (band3RegionResCell (r.template.region (midSlot j))) :=
    Real.exp_pos _
  dsimp only [stkResIdealFac, stkDevRatio]
  rw [div_mul_eq_div_div, mul_div_cancel₀ _ hq.ne']
  ring

lemma stkDev_inj_mid {l : ℕ} : Function.Injective (midSlot (m := l)) :=
  fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)

/-- An exact identity for the unweighted scale at the old time. All newly opened
survival probabilities cancel against the denominators of the placement factors. -/
lemma stkDev_ideal_scale (hn : 0 < n) (hm : 0 < m)
    (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk) (a b : ℕ)
    (τ : {j : Fin r.pathLen // j ∈ stkResPNew r a} → Band1StateSig certScheduleBaseActual.R0) :
    stkResVScale hn M R hm d certScheduleBaseActual.Mstk (stkResParentIdx r a τ) a *
      (∏ j ∈ stkResPNew r a, stkResIdealFac hn M R r a b j) =
    stkResVScale hn M R hm d certScheduleBaseActual.Mstk r a * (∏ j ∈ stkResPNew r a, stkDevRatio r a b j) := by
  let old := stkResPOld r a
  let new := stkResPNew r a
  have hd : Disjoint old new := Finset.disjoint_left.mpr fun _ ho hw =>
    (Finset.mem_filter.mp hw).2.2 ho
  let q := fun i => concreteQSlCell hn M R a (band3RegionResCell (r.template.region i))
  have hq : (∏ j ∈ new, q (midSlot j)) * (∏ j ∈ new, stkResIdealFac hn M R r a b j) =
      (∏ _j ∈ new, 1 / (n : ℝ)) * (∏ j ∈ new, stkDevRatio r a b j) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => stkDev_ideal_cancel hn r a b j
  let g := ((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M R hm d certScheduleBaseActual.Mstk r).card : ℝ) +
    stkResGeoEnv hn certScheduleBaseActual.R0 M R hm d certScheduleBaseActual.Mstk r
  let mid := midSlot (m := r.pathLen)
  change g * (∏ _ ∈ (stkResParentIdx r a τ).template.nonRootPlacedSlots, 1 / (n : ℝ)) *
      (∏ i ∈ (stkResParentIdx r a τ).template.nonRootOpenSlots, q i) * _ =
    g * (∏ _ ∈ r.template.nonRootPlacedSlots, 1 / (n : ℝ)) *
      (∏ i ∈ r.template.nonRootOpenSlots, q i) * _
  erw [stkDev_parent_placed, stkDev_parent_open, Finset.prod_union (stkDev_open_disjoint r a),
    stkDev_placed_slots r a]
  have hpi : ∀ s : Finset (Fin r.pathLen),
      (∏ _ ∈ s.image mid, 1 / (n : ℝ)) = ∏ _ ∈ s, 1 / (n : ℝ) :=
    fun _ => Finset.prod_image (fun _ _ _ _ h => stkDev_inj_mid h)
  have hqi : (∏ i ∈ new.image mid, q i) = ∏ j ∈ new, q (midSlot j) :=
    Finset.prod_image (fun _ _ _ _ h => stkDev_inj_mid h)
  erw [hpi old, hqi, hpi (old ∪ new), Finset.prod_union hd]
  change g * _ * (_ * _) * (∏ j ∈ new, stkResIdealFac hn M R r a b j) = _
  have alg {x y z v w : ℝ} (h : z * v = w) : x * (y * z) * v = x * y * w := by
    rw [← h]; ring
  rw [alg hq]
  ring

/-- A comparison of scales at different ticks needs only an open-slot product bound. -/
lemma stkDev_scale_change (hn : 0 < n) (hm : 0 < m)
    (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk) {a b : ℕ} {c : ℝ}
    (h : (∏ i ∈ r.template.nonRootOpenSlots,
        concreteQSlCell hn M R a (band3RegionResCell (r.template.region i))) ≤
      c * (∏ i ∈ r.template.nonRootOpenSlots,
        concreteQSlCell hn M R b (band3RegionResCell (r.template.region i)))) :
    stkResVScale hn M R hm d certScheduleBaseActual.Mstk r a ≤ c * stkResVScale hn M R hm d certScheduleBaseActual.Mstk r b := by
  unfold stkResVScale
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left h
    (mul_nonneg (add_nonneg (Nat.cast_nonneg _)
      (stkResGeoEnv_nonneg hn certScheduleBaseActual.R0 M R hm d certScheduleBaseActual.Mstk r))
      (Finset.prod_nonneg fun _ _ => by positivity))

lemma stkDev_card_sig (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk) (a : ℕ) :
    (Fintype.card ({j : Fin r.pathLen // j ∈ stkResPNew r a} → Band1StateSig certScheduleBaseActual.R0) : ℝ) ≤
      (2 : ℝ) ^ (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) * certScheduleBaseActual.Mstk) := by
  let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
  have hc : (stkResPNew r a).card ≤ certScheduleBaseActual.Mstk :=
    (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact r.len.2)
  have hs : Fintype.card (Band1StateSig certScheduleBaseActual.R0) = 2 ^ D := by
    unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]
  rw [Fintype.card_fun, Fintype.card_coe, hs, ← pow_mul]
  push_cast
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D hc)

/-- The total Band 1 factor has a uniform positive lower bound. -/
lemma stkDev_beta_prod_lower {a : ℕ} (hn : 0 < n) (hM : 0 < M) (hDiv : 80000 ∣ M)
    (hSize : 2 * certBandOscConst ≤ certEpsDir * (M : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDen : 2 * certMassDen ≤ n)
    (ha : n / certMassDen ≤ a) (hak : a ≤ k) (hk : k ≤ Nat.floor (certMass * (n : ℝ)))
    (c : PaperRefinedCell certScheduleBaseActual.R0) :
    (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤
      ∏ u : PaperBand1DirIdx certScheduleBaseActual.R0, band1BetaTotStep M n a u.1 (c.band1Band u) := by
  have h := band1SigProbStep_window_ratio hn hM hDiv hSize hnSize hnDen ha hak hk c (fun _ => false)
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; norm_num)
    fun u _ => (h.2.1 u).2.2.2.1

end NoThreeInLine.Closure
