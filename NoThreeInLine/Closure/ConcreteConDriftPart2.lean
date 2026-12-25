import NoThreeInLine.Closure.ConcreteConDriftPart1

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

private lemma mem_filter_mpr_any {α : Type*} {s : Finset α} {p : α → Prop}
    (d : DecidablePred p) {a : α} (h : a ∈ s ∧ p a) : a ∈ @Finset.filter α p d s :=
  (@Finset.mem_filter α p d s a).mpr h

private lemma ite_congr_prop_any {α : Type*} {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    {a b : α} (h : p ↔ q) : @ite α p dp a b = @ite α q dq a b := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

private lemma mem_insert_any {α : Type*} (d : DecidableEq α) {a b : α} {s : Finset α} :
    a ∈ @insert α (Finset α) (@Finset.instInsert α d) b s ↔ a = b ∨ a ∈ s := by
  letI := d; exact Finset.mem_insert

private lemma mem_erase_any {α : Type*} (d : DecidableEq α) {a b : α} {s : Finset α} :
    a ∈ @Finset.erase α d s b ↔ a ≠ b ∧ a ∈ s := by
  letI := d; exact Finset.mem_erase

private lemma prod_insert_any {α β : Type*} [CommMonoid β] (d : DecidableEq α) {a : α} {s : Finset α}
    (h : a ∉ s) (f : α → β) :
    (∏ x ∈ @insert α (Finset α) (@Finset.instInsert α d) a s, f x) = f a * ∏ x ∈ s, f x := by
  letI := d; exact Finset.prod_insert h

private lemma if_pos_any {α : Type*} {p : Prop} (d : Decidable p) (hp : p) {a b : α} :
    @ite α p d a b = a := @if_pos p d hp α a b

private lemma if_neg_any {α : Type*} {p : Prop} (d : Decidable p) (hp : ¬p) {a b : α} :
    @ite α p d a b = b := @if_neg p d hp α a b

private lemma mem_filter_mp_any {α : Type*} {s : Finset α} {p : α → Prop}
    (d : DecidablePred p) {a : α} (h : a ∈ @Finset.filter α p d s) : a ∈ s ∧ p a :=
  (@Finset.mem_filter α p d s a).mp h

private lemma of_decide_eq_false_any {p : Prop} (d : Decidable p) (h : @decide p d = false) : ¬p :=
  @of_decide_eq_false p d h

private lemma of_decide_eq_true_any {p : Prop} (d : Decidable p) (h : @decide p d = true) : p :=
  @of_decide_eq_true p d h

private lemma isSlotActiveAt_of_iff {n R0 m₁ m₂ : ℕ}
    {st : FullProcessState n (PaperBand1LineIdx n R0)}
    {P₁ : Finset (Fin m₁)} {P₂ : Finset (Fin m₂)}
    {i₁ : Fin (2 * m₁ + 1)} {i₂ : Fin (2 * m₂ + 1)} {pt : Fin n × Fin n}
    (hIff : (∃ j ∈ P₁, i₁ = midSlot j) ↔ (∃ j ∈ P₂, i₂ = midSlot j))
    (hA : IsSlotActiveAt st P₂ i₂ pt) : IsSlotActiveAt st P₁ i₁ pt := by
  unfold IsSlotActiveAt at hA ⊢
  by_cases h : ∃ j ∈ P₁, i₁ = midSlot j
  · rw [if_pos h]; rwa [if_pos (hIff.mp h)] at hA
  · rw [if_neg h]; rwa [if_neg (fun h2 => h (hIff.mpr h2))] at hA

set_option maxHeartbeats 2400000 in
theorem card_conBase_geomBlocked_sameM_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    {pref : Fin (k + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k (pref (Fin.last k)).toProcessState)
    (hDisj : Disjoint (pref (Fin.last k)).openSet (pref (Fin.last k)).placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k (pref (Fin.last k)))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k (pref (Fin.last k)))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k (pref (Fin.last k)))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 ⟨k, Nat.lt_succ_of_le hkN⟩ pref)
    (hConSame : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con k (pref (Fin.last k)))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hLogRB2 : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 / 100 : ℝ) * certEps0))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ (pref (Fin.last k)).placed ∧ z ∉ (pref (Fin.last k)).placed
      | .tier1 L₁ z _ => ((pref (Fin.last k)).placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ (pref (Fin.last k)).placed
      | .tier2 L₁ L₂ _ => ((pref (Fin.last k)).placed ∩ bdyLinePts L₁).card < 2 ∧ ((pref (Fin.last k)).placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin r.pathLen))
    (iStar : Fin (2 * r.pathLen + 1)) (hiFree : iStar ∈ conFreeSlots r ∅)
    (hiOpen : ¬ (∃ j ∈ P_old, iStar = midSlot j))
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (w₁ : Fin n × Fin n) (hw1NotPl : w₁ ∉ (pref (Fin.last k)).placed)
    (hw1NotBdy : match r with
      | .tier0 v z _ => w₁ ≠ v ∧ w₁ ≠ z
      | .tier1 L₁ z _ => (∀ u ∈ (pref (Fin.last k)).placed, ¬ (u ∈ bdyLinePts L₁ ∧ w₁ ∈ bdyLinePts L₁)) ∧ w₁ ≠ z
      | .tier2 L₁ L₂ _ =>
          (∀ u ∈ (pref (Fin.last k)).placed, ¬ (u ∈ bdyLinePts L₁ ∧ w₁ ∈ bdyLinePts L₁)) ∧
          (∀ u ∈ (pref (Fin.last k)).placed, ¬ (u ∈ bdyLinePts L₂ ∧ w₁ ∈ bdyLinePts L₂))) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let st := pref (Fin.last k)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let C_w : ℝ := max 64 C_stk1
    let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_bdy : ℝ := 2 * (D : ℝ) + 18 * p.C0 * p.eta1 + 6 * (K_ref : ℝ)
    let C_same : ℝ := (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1)
    let C_tot : ℝ := 2000000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ M)
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f iStar ≠ w₁ ∧ f iStar ∈ geometricBlocked st.placed w₁ ∧
        (∀ j : Fin (r.pathLen + 1), f (spineSlot j) ≠ w₁)).card : ℝ) ≤
      C_tot * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn p st D K_ref C_w C_gbT C_bdy C_same C_tot
  set L := p.Lblk
  have hM60 : 60 ≤ M := le_trans p.Maux_ge_60 hMLo
  have hM4L : 4 * (L + 1) + 6 ≤ M := by
    have hM := p.Maux_ge_Kpin_blocks; have hK : 4 ≤ p.Kpin := by have h12 : 12 / p.eps0 ≤ ((p.Kpin - 2 : ℕ) : ℝ) := p.Kpin_sub_two_ge_twelve_div_eps0; have hEpsPos : 0 < p.eps0 := p.heps0_pos; have hEpsLt1 : p.eps0 < 1 := p.heps0_lt1; have h2lt : (2 : ℝ) < 12 / p.eps0 := (by rw [lt_div_iff₀ hEpsPos]; linarith only [hEpsLt1]); have hNat : 2 < p.Kpin - 2 := (by exact_mod_cast lt_of_lt_of_le h2lt h12); omega
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right (L + 1) hK) 6) (le_trans hM hMLo)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hTau1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := one_le_tauMax_of_pos (by nlinarith)
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCgb0 : 0 ≤ C_gbT := add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hCbdy0 : 0 ≤ C_bdy := add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hCsame0 : 0 ≤ C_same := by dsimp [C_same]; positivity
  have hSaveNC : ((RB2 : ℝ) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0))) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos]
    calc _ ≤ ((n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0)) *
              ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) := by
            have h1 := mul_le_mul hRB2Bound hRB2Bound hRB2Pos.le (by positivity)
            have := mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.rpow_pos_of_pos hnPos (-(955 / 1000 : ℝ) * certEps0)).le (Real.rpow_pos_of_pos hnPos ((5 / 1000 : ℝ) * certEps0)).le)
            linarith
      _ = (n : ℝ) ^ (-(57 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ 1 := by simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num : -(57 / 100 : ℝ) * certEps0 ≤ 0)
  have hSaveBdy : ((RB2 : ℝ) * Real.log (n : ℝ) * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0))) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos]
    calc _ ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) *
              (n : ℝ) ^ ((1 / 100 : ℝ) * certEps0) *
              ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) := by
            have h1 := mul_le_mul hRB2Bound hRB2Bound hRB2Pos.le (by positivity)
            have h2 := mul_le_mul h1 hLogRB2 (by linarith only [hLogGe1] : (0 : ℝ) ≤ Real.log (n : ℝ)) (by positivity)
            have := mul_le_mul_of_nonneg_right h2 (mul_nonneg (Real.rpow_pos_of_pos hnPos (-(755 / 1000 : ℝ) * certEps0)).le (Real.rpow_pos_of_pos hnPos ((5 / 1000 : ℝ) * certEps0)).le)
            linarith
      _ = (n : ℝ) ^ (-(36 / 100 : ℝ) * certEps0) := by
            rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ 1 := by simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num : -(36 / 100 : ℝ) * certEps0 ≤ 0)
  set F := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
    f iStar ≠ w₁ ∧ f iStar ∈ geometricBlocked st.placed w₁ ∧
    (∀ j : Fin (r.pathLen + 1), f (spineSlot j) ≠ w₁)
  by_cases hFEmp : F = ∅
  · rw [hFEmp, Finset.card_empty, Nat.cast_zero]
    have hFl := (conResGeoFloor_pos (by omega) r).le
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFEmp
  have hNEGeo : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).Nonempty := ⟨f₀, (Finset.mem_filter.mp hf₀).1⟩
  have hValBdy := conResGeo_nonempty_validBdy hn hm r hNEGeo
  -- Helper 1: non-collinear left segment pin via `card_geoSeg_left_tripPred_le` + `card_triple_geomBlocked_noncol_le`!
  have hNonColLeft : ∀ (m' : ℕ) (hm'Lo : 4 * (L + 1) ≤ m') (hm'Hi : m' ≤ p.Mstk)
      (a b : Fin n × Fin n) (ha : a ∉ st.placed) (hb : b ∉ st.placed)
      (P' : Finset (Fin m'))
      (reg' : Fin (2 * m' + 1) → Band3RegionRes p.R0 M_dir m_micro D₀)
      (iS : Fin (2 * m' + 1)) (hiS0 : iS.1 ≠ 0) (hiSL : iS.1 ≠ 2 * m')
      (hiSLeft : (iS.1 - 1) / 2 + L < m') (hiSOpen : ¬ (∃ j ∈ P', iS = midSlot j))
      (hLive' : ∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), ¬ (∃ j ∈ P', i = midSlot j) →
        paperRefinedCellIsLive p.R0 (band3RegionResCell (reg' i)) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg' i))),
      (((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
          (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
          f iS ≠ w₁ ∧ f iS ∈ geometricBlocked st.placed w₁ ∧
          f (spineSlot ⟨(iS.1 - 1) / 2, by omega⟩) ≠ w₁ ∧
          ¬ Collinear (Process.toZ (f (spineSlot ⟨(iS.1 - 1) / 2, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iS))).card : ℝ) ≤
        (C_gbT * C_w ^ (m' - 1)) * (1 / (RB2 : ℝ)) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
    intro m' hm'Lo hm'Hi a b ha hb P' reg' iS hiS0 hiSL hiSLeft hiSOpen hLive'
    set jS := (iS.1 - 1) / 2
    have hMain := card_geoSeg_left_tripPred_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hm'Hi hCstk1 hCgb0
      (by positivity : 0 ≤ (RB2 : ℝ) * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0))
      hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy ha hb P' reg' iS hiS0 hiSL hiSLeft hiSOpen hLive'
      (fun g x => x ≠ w₁ ∧ x ∈ geometricBlocked st.placed w₁ ∧
        g (spineSlot (Fin.last jS)) ≠ w₁ ∧
        ¬ Collinear (Process.toZ (g (spineSlot (Fin.last jS)))) (Process.toZ w₁) (Process.toZ x))
      (fun g _ _ _ => by
        have hjSDef : jS = (iS.1 - 1) / 2 := rfl
        have hL2 : 2 ≤ L := by dsimp only [L]; unfold ScheduleBase.Lblk; omega
        have hiS2 := iS.2
        by_cases haw : g (spineSlot (Fin.last jS)) = w₁
        · rw [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun pr hpr =>
            (mem_filter_mp_any _ hpr).2.2.2.2.2.2.2.1.2.2.1 haw), Nat.cast_zero]
          unfold concreteQSlCell concreteQSlHatGen; split_ifs <;> positivity
        · have hLP := hLive' iS (mem_filter_mpr_any _ ⟨Finset.mem_univ _, hiS0, hiSL, fun _ h => (Finset.notMem_empty _ h).elim⟩) hiSOpen
          have hLO : (if decide (iS.1 % 2 = 1) then false else decide ((⟨jS, by omega⟩ : Fin m') ∈ P')) = false →
              paperRefinedCellIsLive p.R0 (band3RegionResCell (reg' (if decide (iS.1 % 2 = 1) then spineSlot ⟨jS + 1, by omega⟩ else midSlot ⟨jS, by omega⟩))) ∧
              k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg' (if decide (iS.1 % 2 = 1) then spineSlot ⟨jS + 1, by omega⟩ else midSlot ⟨jS, by omega⟩))) := by
            intro hF; split_ifs with hM
            · exact hLive' (spineSlot ⟨jS + 1, by omega⟩) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [spineSlot], by simp [spineSlot]; omega,
                fun _ h => (Finset.notMem_empty _ h).elim⟩) (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
            · rw [if_neg hM] at hF; have hNP : (⟨jS, by omega⟩ : Fin m') ∉ P' := of_decide_eq_false_any _ hF
              exact hLive' (midSlot ⟨jS, by omega⟩) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [midSlot], by simp [midSlot]; omega,
                fun _ h => (Finset.notMem_empty _ h).elim⟩) (by rintro ⟨j, hj, hEq⟩; apply hNP; have hEqJ : (⟨jS, by omega⟩ : Fin m') = j := Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega); rwa [hEqJ])
          have hTrip := card_triple_geomBlocked_noncol_le (by omega) hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hkN hInv hHS hPreExt hNotHaz
            hQSlLo hMomMicro hMomBdy (g (spineSlot (Fin.last jS))) w₁ haw hw1NotPl
            (if decide (iS.1 % 2 = 1) then false else decide ((⟨jS, by omega⟩ : Fin m') ∈ P'))
            (reg' iS) (reg' (if decide (iS.1 % 2 = 1) then spineSlot ⟨jS + 1, by omega⟩ else midSlot ⟨jS, by omega⟩)) hLP hLO
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hTrip
          rcases (mem_filter_mp_any _ hpr).2 with ⟨h1, h2, h3, h4, h5, hIn, ⟨h1w, hGB, _, hNC⟩, h7, h8⟩
          exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, h1, h2, h3, h1w, h4, hNC, h5,
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hIn).1, hGB⟩, (Finset.mem_inter.mp hIn).2⟩, h7, h8⟩)
    dsimp only at hMain
    have hSubF : ((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
          (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
          f iS ≠ w₁ ∧ f iS ∈ geometricBlocked st.placed w₁ ∧
          f (spineSlot ⟨(iS.1 - 1) / 2, by omega⟩) ≠ w₁ ∧
          ¬ Collinear (Process.toZ (f (spineSlot ⟨(iS.1 - 1) / 2, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iS))) ⊆
        ((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
          (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
          f iS ≠ w₁ ∧ f iS ∈ geometricBlocked st.placed w₁ ∧
          f ⟨(spineSlot (Fin.last jS)).1, by have := (spineSlot (Fin.last jS)).2; omega⟩ ≠ w₁ ∧
          ¬ Collinear (Process.toZ (f ⟨(spineSlot (Fin.last jS)).1, by have := (spineSlot (Fin.last jS)).2; omega⟩))
            (Process.toZ w₁) (Process.toZ (f iS))) := by
      intro f hf
      rcases mem_filter_mp_any _ hf with ⟨hfG, hfAct, h1, h2, h3, h4⟩
      have hEqIdx : (⟨(spineSlot (Fin.last jS)).1, by have := (spineSlot (Fin.last jS)).2; omega⟩ : Fin (2 * m' + 1)) =
          spineSlot ⟨(iS.1 - 1) / 2, by omega⟩ := Fin.ext (by dsimp [spineSlot, jS])
      exact mem_filter_mpr_any _ ⟨hfG, hfAct, h1, h2, by rw [hEqIdx]; exact h3, by rw [hEqIdx]; exact h4⟩
    refine le_trans (by exact_mod_cast Finset.card_le_card hSubF) (le_trans hMain (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hSaveNC (by positivity)) (by positivity))
      (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)))
  -- Helper 2: lift ANY segment bound to `r` (`128 * 128 = 16384` max boundary factor)!
  have hBdyCard128 : ∀ (L₀ : Band3BdyLineIdx n) (hVal : IsValidBdyLine RB2 R_bdy L₀)
      (reg₀ : Band3RegionRes p.R0 M_dir m_micro D₀),
      paperRefinedCellIsLive p.R0 (band3RegionResCell reg₀) →
      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg₀) →
      (((st.openSet ∩ bdyLinePts L₀ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₀).card : ℝ)) ≤
        192 * ((n : ℝ) / ((bdyLineHeight L₀ : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) := fun L₀ hVal reg₀ hL1 hL2 =>
    open_bdyLinePts_inter_region_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy hVal reg₀ hL1 hL2
  -- Helper 3: boundary endpoint blocked on `L` (`card_bdy_geomBlocked_pin_le` + `hw1NotBdy` when collinear)!
  have hBdyGB : ∀ (L₀ : Band3BdyLineIdx n) (hVal : IsValidBdyLine RB2 R_bdy L₀)
      (hNoPl : ∀ u ∈ st.placed, ¬ (u ∈ bdyLinePts L₀ ∧ w₁ ∈ bdyLinePts L₀))
      (reg₀ : Band3RegionRes p.R0 M_dir m_micro D₀),
      (paperRefinedCellIsLive p.R0 (band3RegionResCell reg₀) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg₀)) →
      (((st.openSet ∩ bdyLinePts L₀ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₀).filter fun x =>
          x ≠ w₁ ∧ x ∈ geometricBlocked st.placed w₁).card : ℝ) ≤
        C_bdy * ((RB2 : ℝ) * Real.log (n : ℝ) * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0))) *
          ((n : ℝ) / ((bdyLineHeight L₀ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) := by
    intro L₀ hVal hNoPl reg₀ hL0
    by_cases hCol : Collinear (Process.toZ L₀.1) (Process.toZ L₀.2) (Process.toZ w₁)
    · have hwOn : w₁ ∈ bdyLinePts L₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩
      have hEmp : ((st.openSet ∩ bdyLinePts L₀ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₀).filter fun x =>
            x ≠ w₁ ∧ x ∈ geometricBlocked st.placed w₁) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxIn, hxw, hxGB⟩
        have hxL : x ∈ bdyLinePts L₀ := (Finset.mem_inter.mp (Finset.mem_inter.mp hxIn).1).2
        rcases (Finset.mem_filter.mp hxGB).2 with rfl | ⟨u, huPl, hColU⟩
        · exact hxw rfl
        · exact hNoPl u huPl ⟨mem_primLinePts_of_collinear_two hxw.symm hwOn hxL (collinear_symm_123 hColU).2.2.2.1, hwOn⟩
      rw [hEmp, Finset.card_empty, Nat.cast_zero]; unfold concreteQSlCell concreteQSlHatGen; positivity
    · exact card_bdy_geomBlocked_pin_le (by omega) hR0 hRB2 hRB2LeR hRLeN hRbdyHi hm hkN hDisj
        hPreExt hNotHaz hQSlLo L₀ hVal w₁ hw1NotPl hCol reg₀ hL0
  -- Helper 4: collinearity propagation in `geometricBlocked`: if `b ≠ w₁, b ∈ geomBlocked w₁, Collinear a w₁ b, a ≠ w₁`, then `a ∈ geomBlocked w₁`!
  have hGBProp : ∀ a b : Fin n × Fin n, a ≠ w₁ → b ≠ w₁ → b ∈ geometricBlocked st.placed w₁ →
      Collinear (Process.toZ a) (Process.toZ w₁) (Process.toZ b) → a ∈ geometricBlocked st.placed w₁ := by
    intro a b _ hbw hbGB hCol
    rcases (Finset.mem_filter.mp hbGB).2 with rfl | ⟨u, huPl, hColU⟩
    · exact (hbw rfl).elim
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, Or.inr ⟨u, huPl, ?_⟩⟩
      exact (collinear_symm_123 (collinear_trans_of_ne (fun h => hbw (toZ_injective h).symm)
        (collinear_symm_123 hColU).2.2.2.1 (collinear_symm_123 hCol).2.2.2.1)).1
  -- Helper 5: non-collinear lift for ANY `iS` with `(iS - 1)/2 + L < r.pathLen` (and reversed for `(2*pathLen - iS - 1)/2 + L < r.pathLen`)!
  have hLiftNonCol : ∀ (G : Finset (Fin (2 * r.pathLen + 1) → Fin n × Fin n)),
      G ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter (fun f => ∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) →
      (∀ (a b : Fin n × Fin n), a ∉ st.placed → b ∉ st.placed →
        ((G.filter fun f => f (spineSlot (0 : Fin (r.pathLen + 1))) = a ∧ f (spineSlot (Fin.last r.pathLen)) = b).card : ℝ) ≤
          (C_gbT * C_w ^ (r.pathLen - 1)) * (1 / (RB2 : ℝ)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.pathLen / ((n : ℝ) ^ 2)) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin r.pathLen)), slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i) →
      (G.card : ℝ) ≤
        (36864 * C_gbT * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
          ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
    intro G hGSub hPerAB
    have hCwP : C_w ^ (r.pathLen - 1) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by cases r <;> dsimp [ConResIdx.pathLen] <;> omega)
    have hWAll := Finset.prod_nonneg fun i (_ : i ∈ conFreeSlots r ∅) => (slotWtAt_pos hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i).le
    cases r with
    | tier0 v z T =>
      have hEq : G = G.filter fun f => f (spineSlot (0 : Fin (M + 1))) = v ∧ f (spineSlot (Fin.last M)) = z := by
        ext f; constructor
        · intro hf; exact Finset.mem_filter.mpr ⟨hf, (Finset.mem_filter.mp (Finset.mem_filter.mp (hGSub hf)).1).2.2.1.2⟩
        · intro hf; exact (Finset.mem_filter.mp hf).1
      rw [hEq]
      have hP := hPerAB v z hBdyLive.1 hBdyLive.2
      dsimp only [ConResIdx.pathLen, ConResIdx.template] at hP
      have hSegEq : segFreeSlots (∅ : Finset (Fin M)) = conFreeSlots (ConResIdx.tier0 (n := n) (M := M) v z T) ∅ := by
        ext i; constructor
        · intro hi; rcases (mem_filter_mp_any _ hi).2 with ⟨h0, hL, _⟩
          exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, not_or.mpr ⟨h0, hL⟩, fun _ h => (Finset.notMem_empty _ h).elim⟩
        · intro hi; rcases (mem_filter_mp_any _ hi).2 with ⟨hNP, _⟩
          exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, (not_or.mp hNP).1, (not_or.mp hNP).2, fun _ h => (Finset.notMem_empty _ h).elim⟩
      have hProdEq : (∏ i ∈ segFreeSlots (∅ : Finset (Fin M)), slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i) =
          ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) (M := M) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i :=
        Finset.prod_congr hSegEq (fun _ _ => rfl)
      change _ ≤ _ * ∏ i ∈ segFreeSlots (∅ : Finset (Fin M)), slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i at hP
      rw [hProdEq] at hP
      have hFlCmp : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ M / ((n : ℝ) ^ 2) ≤ conResGeoFloor (ConResIdx.tier0 (n := n) v z T) := by
        unfold conResGeoFloor
        have hAlg : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ M / ((n : ℝ) ^ 2) =
            (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) := by
          conv_lhs => rw [show M = (M - 2) + 2 by omega, pow_add]
          field_simp [hnPos.ne'] <;> ring
        have hRHS : 500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
            (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 2) =
            (500 * (tauMax (4 * n ^ 2) : ℝ)) * ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2)) := by ring
        rw [hAlg, hRHS]
        exact le_mul_of_one_le_left (by positivity) (by linarith [hTau1])
      have h1 := le_trans hP (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCwP hCgb0) (by positivity))
        hFlCmp (by positivity) (by positivity)) hWAll)
      have hFlNN := (conResGeoFloor_pos (by omega) (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) v z T)).le
      have hNN : 0 ≤ (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier0 (n := n) v z T) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i :=
        mul_nonneg (mul_nonneg (by positivity) hFlNN) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
      calc ((G.filter fun f => f (spineSlot (0 : Fin (M + 1))) = v ∧ f (spineSlot (Fin.last M)) = z).card : ℝ)
          ≤ (C_gbT * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier0 (n := n) v z T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := h1
        _ = (C_gbT * C_w ^ M) * ((1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier0 (n := n) v z T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i) := by ring
        _ ≤ (36864 * C_gbT * C_w ^ M) * ((1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier0 (n := n) v z T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i) :=
              mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hCgb0 (pow_nonneg (by linarith : 0 ≤ C_w) M)]) hNN
        _ = (36864 * C_gbT * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier0 (n := n) v z T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by ring
    | tier1 L₁ z T =>
      set S₀ := st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot (0 : Fin ((M - 1) + 1))))
      have hL0 := hLive (spineSlot (0 : Fin ((M - 1) + 1))) (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
        by change ¬ (2 * 0 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
      have hPart : (G.card : ℝ) ≤ ∑ a ∈ S₀, ((G.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a ∧ f (spineSlot (Fin.last (M - 1))) = z).card : ℝ) := by
        have hSub : G ⊆ S₀.biUnion fun a => G.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a ∧ f (spineSlot (Fin.last (M - 1))) = z := by
          intro f hf; rcases Finset.mem_filter.mp (hGSub hf) with ⟨hfG, hfAct⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨_, ⟨_, h0L1, hfEnd, _⟩, hReg, _, _, _⟩
          have haS : f (spineSlot (0 : Fin ((M - 1) + 1))) ∈ S₀ :=
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(isSlotActiveAt_spineSlot st P_old _ _).mp
              (hfAct (spineSlot (0 : Fin ((M - 1) + 1))) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by change ¬ (2 * 0 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)), h0L1⟩,
              hReg _ (by change ¬ (2 * 0 = 2 * (M - 1)); omega)⟩
          exact Finset.mem_biUnion.mpr ⟨_, haS, Finset.mem_filter.mpr ⟨hf, rfl, hfEnd⟩⟩
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hS0 := hBdyCard128 L₁ hValBdy (T.region (spineSlot (0 : Fin ((M - 1) + 1)))) hL0.1 hL0.2
      have hProdEq : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) *
          (∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) =
          ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
        have hIns : (conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅ : Finset (Fin (2 * (M - 1) + 1))) =
            insert (spineSlot (0 : Fin ((M - 1) + 1))) (segFreeSlots (∅ : Finset (Fin (M - 1)))) := by
          ext i; erw [Finset.mem_insert]; constructor
          · intro hi; have hL : i.1 ≠ 2 * (M - 1) := (mem_filter_mp_any _ hi).2.1
            by_cases h0 : i.1 = 0
            · exact Or.inl (Fin.ext (by dsimp [spineSlot]; exact h0))
            · exact Or.inr (mem_filter_mpr_any _ ⟨Finset.mem_univ _, h0, hL, fun _ h => (Finset.notMem_empty _ h).elim⟩)
          · rintro (rfl | hi)
            · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by change ¬ (2 * 0 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
            · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, (mem_filter_mp_any _ hi).2.2.1, fun _ h => (Finset.notMem_empty _ h).elim⟩
        have hNM : spineSlot (0 : Fin ((M - 1) + 1)) ∉ segFreeSlots (∅ : Finset (Fin (M - 1))) := fun h =>
          (mem_filter_mp_any _ h).2.1 (by dsimp [spineSlot])
        symm; refine (Finset.prod_congr hIns (fun _ _ => rfl)).trans ?_
        erw [Finset.prod_insert hNM, slotWtAt_spineSlot]
      have hFlCmp : ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2)) ≤
          conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) := by
        unfold conResGeoFloor; dsimp only
        have hAlg : ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2)) =
            ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 3)) := by
          conv_lhs => rw [show M - 1 = (M - 3) + 2 by omega, pow_add]
          field_simp [hnPos.ne'] <;> ring
        have hRHS : (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) *
            (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 3) =
            (1000 * (tauMax (4 * n ^ 2) : ℝ)) * (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
              ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 3))) := by ring
        rw [hAlg, hRHS]
        exact le_mul_of_one_le_left (by positivity) (by linarith [hTau1])
      have hStep := le_trans (le_trans hPart (Finset.sum_le_sum fun a ha => hPerAB a z (Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1) hBdyLive.2))
        (by rw [Finset.sum_const, nsmul_eq_mul])
      have hWSeg : 0 ≤ ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i :=
        Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
      have hMul := mul_le_mul_of_nonneg_right hS0 (mul_nonneg (show 0 ≤ (C_gbT * C_w ^ (M - 1 - 1)) * (1 / (RB2 : ℝ)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) by positivity) hWSeg)
      have hEq1 : 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) *
          ((C_gbT * C_w ^ (M - 1 - 1)) * (1 / (RB2 : ℝ)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) =
          (192 * C_gbT * C_w ^ (M - 1 - 1)) * (1 / (RB2 : ℝ)) *
            (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2)) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
        rw [← hProdEq]; ring
      have hFinal := le_trans (le_trans hStep hMul) (le_of_eq hEq1)
      have hFinal2 := le_trans hFinal (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCwP (by positivity)) (by positivity))
        hFlCmp (by positivity) (by positivity)) hWAll)
      have hFlNN := (conResGeoFloor_pos (by omega) (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ z T)).le
      have hNN : 0 ≤ (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i :=
        mul_nonneg (mul_nonneg (by positivity) hFlNN) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
      calc (G.card : ℝ)
          ≤ (192 * C_gbT * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := hFinal2
        _ = (192 * C_gbT * C_w ^ M) * ((1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) := by ring
        _ ≤ (36864 * C_gbT * C_w ^ M) * ((1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) :=
              mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hCgb0 (pow_nonneg (by linarith : 0 ≤ C_w) M)]) hNN
        _ = (36864 * C_gbT * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by ring
    | tier2 L₁ L₂ T =>
      set S₀ := st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot (0 : Fin ((M - 2) + 1))))
      set S_e := st.openSet ∩ bdyLinePts L₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot (Fin.last (M - 2))))
      have hL0 := hLive (spineSlot (0 : Fin ((M - 2) + 1))) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
      have hLE := hLive (spineSlot (Fin.last (M - 2))) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
      have hPart : (G.card : ℝ) ≤ ∑ a ∈ S₀, ∑ b ∈ S_e,
          ((G.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b).card : ℝ) := by
        have hSub : G ⊆ S₀.biUnion fun a => S_e.biUnion fun b =>
            G.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b := by
          intro f hf; rcases Finset.mem_filter.mp (hGSub hf) with ⟨hfG, hfAct⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨_, ⟨_, _, h0L1, hEL2, _⟩, hReg, _, _, _⟩
          have haS : f (spineSlot (0 : Fin ((M - 2) + 1))) ∈ S₀ :=
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(isSlotActiveAt_spineSlot st P_old _ _).mp
              (hfAct _ (mem_filter_mpr_any _ ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩)), h0L1⟩, hReg _ id⟩
          have hbS : f (spineSlot (Fin.last (M - 2))) ∈ S_e :=
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(isSlotActiveAt_spineSlot st P_old _ _).mp
              (hfAct _ (mem_filter_mpr_any _ ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩)), hEL2⟩, hReg _ id⟩
          exact Finset.mem_biUnion.mpr ⟨_, haS, Finset.mem_biUnion.mpr ⟨_, hbS, Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩⟩
        have h1 : (G.card : ℝ) ≤ ∑ a ∈ S₀,
            ((S_e.biUnion fun b => G.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
        exact le_trans h1 (Finset.sum_le_sum fun a _ => by exact_mod_cast Finset.card_biUnion_le)
      have hS0 := hBdyCard128 L₁ hValBdy.1 _ hL0.1 hL0.2
      have hSE := hBdyCard128 L₂ hValBdy.2 _ hLE.1 hLE.2
      have hProdEq : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1))))) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))) *
          (∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) =
          ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
        have hNe0E : spineSlot (0 : Fin ((M - 2) + 1)) ≠ spineSlot (Fin.last (M - 2)) := fun h => by
          have := congrArg Fin.val h; dsimp [spineSlot] at this; omega
        have hIns : (conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅ : Finset (Fin (2 * (M - 2) + 1))) =
            insert (spineSlot (0 : Fin ((M - 2) + 1))) (insert (spineSlot (Fin.last (M - 2))) (segFreeSlots (∅ : Finset (Fin (M - 2))))) := by
          ext i; erw [Finset.mem_insert, Finset.mem_insert]; constructor
          · intro _
            by_cases h0 : i.1 = 0
            · exact Or.inl (Fin.ext (by dsimp [spineSlot]; exact h0))
            · by_cases hL : i.1 = 2 * (M - 2)
              · exact Or.inr (Or.inl (Fin.ext (by dsimp [spineSlot]; exact hL)))
              · exact Or.inr (Or.inr (mem_filter_mpr_any _ ⟨Finset.mem_univ _, h0, hL, fun _ h => (Finset.notMem_empty _ h).elim⟩))
          · intro _; exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, not_false, fun _ h => (Finset.notMem_empty _ h).elim⟩
        have hNM1 : spineSlot (0 : Fin ((M - 2) + 1)) ∉ insert (spineSlot (Fin.last (M - 2))) (segFreeSlots (∅ : Finset (Fin (M - 2)))) := fun h => by
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hNe0E h1
          · exact (mem_filter_mp_any _ h2).2.1 (by dsimp [spineSlot])
        have hNM2 : spineSlot (Fin.last (M - 2)) ∉ segFreeSlots (∅ : Finset (Fin (M - 2))) := fun h =>
          (mem_filter_mp_any _ h).2.2.1 (by dsimp [spineSlot])
        symm; refine (Finset.prod_congr hIns (fun _ _ => rfl)).trans ?_
        erw [Finset.prod_insert hNM1, Finset.prod_insert hNM2, slotWtAt_spineSlot, slotWtAt_spineSlot]; rw [mul_assoc]
      have hFlCmp : ((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) ≤ conResGeoFloor (ConResIdx.tier2 (n := n) L₁ L₂ T) := by
        unfold conResGeoFloor; dsimp only
        have hAlg : ((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) =
            ((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
              ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 4)) := by
          conv_lhs => rw [show M - 2 = (M - 4) + 2 by omega, pow_add]
          field_simp [hnPos.ne'] <;> ring
        have hRHS : (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
            500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
            (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 4) =
            (1000 * (tauMax (4 * n ^ 2) : ℝ)) * (((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
              ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 4))) := by ring
        rw [hAlg, hRHS]
        exact le_mul_of_one_le_left (by positivity) (by linarith [hTau1])
      have hStep : (G.card : ℝ) ≤ (S₀.card : ℝ) * (S_e.card : ℝ) *
          ((C_gbT * C_w ^ (M - 2 - 1)) * (1 / (RB2 : ℝ)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) := by
        dsimp only [ConResIdx.pathLen, ConResIdx.template] at hPerAB
        refine le_trans hPart (le_trans (Finset.sum_le_sum fun a ha => ?_) (by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]))
        exact le_trans (Finset.sum_le_sum fun b hb => hPerAB a b (Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1)
          (Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).1)) (by rw [Finset.sum_const, nsmul_eq_mul]; exact le_rfl)
      have hMul := mul_le_mul_of_nonneg_right (mul_le_mul hS0 hSE (Nat.cast_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le))
        (mul_nonneg (show 0 ≤ (C_gbT * C_w ^ (M - 2 - 1)) * (1 / (RB2 : ℝ)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) by positivity)
          (Finset.prod_nonneg fun i (_ : i ∈ segFreeSlots (∅ : Finset (Fin (M - 2)))) => (slotWtAt_pos hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i).le))
      have hEq1 : (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1))))) *
          (192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))))) *
          ((C_gbT * C_w ^ (M - 2 - 1)) * (1 / (RB2 : ℝ)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) =
          (36864 * C_gbT * C_w ^ (M - 2 - 1)) * (1 / (RB2 : ℝ)) *
            (((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2)) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
        rw [← hProdEq]
        have hD1 : ((bdyLineHeight L₁ : ℝ) + 1) ≠ 0 := by positivity
        have hD2 : ((bdyLineHeight L₂ : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hD1, hD2] <;> ring
      exact le_trans (le_trans (le_trans hStep hMul) (le_of_eq hEq1))
        (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCwP (by positivity)) (by positivity))
          hFlCmp (by positivity) (by positivity)) hWAll)
  -- Helper 6: boundary-endpoint blocked bound (`f 0 ∈ L₁ ∩ geomBlocked w₁` on `tier1`/`tier2`, or `f (last) ∈ L₂ ∩ geomBlocked w₁` on `tier2`)!
  have hBdyEndBound : ∀ (isRight : Bool) (G : Finset (Fin (2 * r.pathLen + 1) → Fin n × Fin n)),
      G ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter (fun f => ∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) →
      (∀ f ∈ G, if isRight then
          (match r with | .tier2 _ _ _ => f (spineSlot (Fin.last r.pathLen)) ≠ w₁ ∧ f (spineSlot (Fin.last r.pathLen)) ∈ geometricBlocked st.placed w₁ | _ => False)
        else
          (match r with | .tier0 _ _ _ => False | _ => f (spineSlot (0 : Fin (r.pathLen + 1))) ≠ w₁ ∧ f (spineSlot (0 : Fin (r.pathLen + 1))) ∈ geometricBlocked st.placed w₁)) →
      (G.card : ℝ) ≤
        (192 * C_bdy * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
          ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
    intro isRight G hGSub hGCond
    have hWAll := Finset.prod_nonneg fun i (_ : i ∈ conFreeSlots r ∅) => (slotWtAt_pos hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i).le
    have hFlNN := (conResGeoFloor_pos (by omega) r).le
    by_cases hGEmp : G = ∅
    · rw [hGEmp, Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨g₀, hg₀⟩ := Finset.nonempty_iff_ne_empty.mpr hGEmp
    cases r with
    | tier0 v z T => exfalso; have h := hGCond g₀ hg₀; split_ifs at h <;> exact h
    | tier1 L₁ z T =>
      cases isRight with
      | true => exfalso; exact hGCond g₀ hg₀
      | false =>
        set S0GB := (st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot (0 : Fin ((M - 1) + 1))))).filter
          fun x => x ≠ w₁ ∧ x ∈ geometricBlocked st.placed w₁
        have hL0 := hLive (spineSlot (0 : Fin ((M - 1) + 1))) (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
          by change ¬ (2 * 0 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
          (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
        have hPart : (G.card : ℝ) ≤ ∑ a ∈ S0GB.filter (fun a => a ≠ z), ((G.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a).card : ℝ) := by
          have hSub : G ⊆ (S0GB.filter fun a => a ≠ z).biUnion fun a => G.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a := by
            intro f hf; rcases Finset.mem_filter.mp (hGSub hf) with ⟨hfG, hfAct⟩
            rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, h0L1, hfEnd, _⟩, hReg, _, _, _⟩
            have h0Op := (isSlotActiveAt_spineSlot st P_old _ _).mp
              (hfAct (spineSlot (0 : Fin ((M - 1) + 1))) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by change ¬ (2 * 0 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩))
            have h0NeZ : f (spineSlot (0 : Fin ((M - 1) + 1))) ≠ z := fun h => by
              have := congrArg Fin.val (hInj (h.trans hfEnd.symm)); dsimp [spineSlot] at this; omega
            exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h0Op, h0L1⟩, hReg _ (by change ¬ (2 * 0 = 2 * (M - 1)); omega)⟩,
               hGCond f hf⟩, h0NeZ⟩, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
          exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
        have hFib : ∀ a ∈ S0GB.filter (fun a => a ≠ z), ((G.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a).card : ℝ) ≤
            (C_w ^ (M - 1)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) *
              ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := fun a ha => by
          have haNP : a ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1).1
          have hSub : (G.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a) ⊆
              (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ (M - 1) a z T.region).filter fun f =>
                (∀ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), IsSlotActiveAt st P_old i (f i)) ∧ True := by
            intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG0, hfa⟩
            rcases Finset.mem_filter.mp (hGSub hfG0) with ⟨hfG, hfAct⟩
            rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, _, hfEnd, _⟩, hReg, _, hTrip, hDist⟩
            exact mem_filter_mpr_any _ ⟨mem_filter_mpr_any _ ⟨Finset.mem_univ _, hInj, hfa, hfEnd,
              fun i _ hL => hReg i (by simp [ConResIdx.isPinnedSlot]; exact hL), hTrip, hDist⟩,
              fun i hi => hfAct i (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot]; exact (mem_filter_mp_any _ hi).2.2.1, fun _ h => (Finset.notMem_empty _ h).elim⟩), trivial⟩
          have hSeg := card_conSeg_pin_any_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt
            hQSlLo hMomMicro hMomBdy (by dsimp [ConResIdx.pathLen]; omega) (by dsimp [ConResIdx.pathLen]; omega) (Finset.mem_filter.mp ha).2 haNP hBdyLive.2 P_old ∅ T.region
            (fun i hi hNP => hLive i (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot]; exact (Finset.mem_filter.mp hi).2.2.1, fun _ h => (Finset.notMem_empty _ h).elim⟩) hNP) (fun _ => a)
          simp only [Finset.card_empty, pow_zero, div_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true] at hSeg
          exact le_trans (by exact_mod_cast Finset.card_le_card hSub) hSeg
        have hS0 := hBdyGB L₁ hValBdy hw1NotBdy.1 _ hL0
        have hProdEq : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) *
            (∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) =
            ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
          have hIns : (conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅ : Finset (Fin (2 * (M - 1) + 1))) =
              insert (spineSlot (0 : Fin ((M - 1) + 1))) (segFreeSlots (∅ : Finset (Fin (M - 1)))) := by
            ext i; erw [Finset.mem_insert]; constructor
            · intro hi; have hL : i.1 ≠ 2 * (M - 1) := (mem_filter_mp_any _ hi).2.1
              by_cases h0 : i.1 = 0
              · exact Or.inl (Fin.ext (by dsimp [spineSlot]; exact h0))
              · exact Or.inr (mem_filter_mpr_any _ ⟨Finset.mem_univ _, h0, hL, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            · rintro (rfl | hi)
              · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by change ¬ (2 * 0 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
              · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, (mem_filter_mp_any _ hi).2.2.1, fun _ h => (Finset.notMem_empty _ h).elim⟩
          have hNM : spineSlot (0 : Fin ((M - 1) + 1)) ∉ segFreeSlots (∅ : Finset (Fin (M - 1))) := fun h =>
            (mem_filter_mp_any _ h).2.1 (by dsimp [spineSlot])
          symm; refine (Finset.prod_congr hIns (fun _ _ => rfl)).trans ?_
          erw [Finset.prod_insert hNM, slotWtAt_spineSlot]
        have hFlCmp : ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) ≤
            conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) := by
          unfold conResGeoFloor; dsimp only
          have hAlg : ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) =
              ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 3)) := by
            conv_lhs => rw [show M - 1 = (M - 3) + 2 by omega, pow_add]
            field_simp [hnPos.ne'] <;> ring
          have hRHS : (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) *
              (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 3) =
              (1000 * (tauMax (4 * n ^ 2) : ℝ)) * (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
                ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 3))) := by ring
          rw [hAlg, hRHS]
          exact le_mul_of_one_le_left (by positivity) (by linarith [hTau1])
        have hStep := le_trans (le_trans hPart (Finset.sum_le_sum hFib)) (by rw [Finset.sum_const, nsmul_eq_mul])
        have hStep2 := le_trans hStep (mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast Finset.card_filter_le _ _) hS0)
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)))
        have hCwP : C_w ^ (M - 1) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
        have hEq1 : C_bdy * ((RB2 : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) *
            ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) *
            (C_w ^ (M - 1) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) *
              ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) =
            (C_bdy * C_w ^ (M - 1)) * (((RB2 : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
              (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2)) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
          rw [← hProdEq]; ring
        have hF1 := le_trans (le_trans hStep2 (le_of_eq hEq1))
          (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hCwP hCbdy0) hSaveBdy (by positivity) (by positivity))
            hFlCmp (by positivity) (by positivity)) hWAll)
        have hNN : 0 ≤ (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i :=
          mul_nonneg (mul_nonneg (by positivity) (conResGeoFloor_pos (by omega) _).le) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
        calc (G.card : ℝ)
            ≤ (C_bdy * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) *
                ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := hF1
          _ = (C_bdy * C_w ^ M) * ((1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) *
                ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) := by ring
          _ ≤ (192 * C_bdy * C_w ^ M) * ((1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) *
                ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) :=
                mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hCbdy0 (pow_nonneg (by linarith : 0 ≤ C_w) M)]) hNN
          _ = (192 * C_bdy * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) *
                ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by ring
    | tier2 L₁ L₂ T =>
      set S₀ := st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot (0 : Fin ((M - 2) + 1))))
      set S_e := st.openSet ∩ bdyLinePts L₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot (Fin.last (M - 2))))
      have hL0 := hLive (spineSlot (0 : Fin ((M - 2) + 1))) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
      have hLE := hLive (spineSlot (Fin.last (M - 2))) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
      have hProdEq : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1))))) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))) *
          (∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) =
          ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
        have hNe0E : spineSlot (0 : Fin ((M - 2) + 1)) ≠ spineSlot (Fin.last (M - 2)) := fun h => by
          have := congrArg Fin.val h; dsimp [spineSlot] at this; omega
        have hIns : (conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅ : Finset (Fin (2 * (M - 2) + 1))) =
            insert (spineSlot (0 : Fin ((M - 2) + 1))) (insert (spineSlot (Fin.last (M - 2))) (segFreeSlots (∅ : Finset (Fin (M - 2))))) := by
          ext i; erw [Finset.mem_insert, Finset.mem_insert]; constructor
          · intro _
            by_cases h0 : i.1 = 0
            · exact Or.inl (Fin.ext (by dsimp [spineSlot]; exact h0))
            · by_cases hL : i.1 = 2 * (M - 2)
              · exact Or.inr (Or.inl (Fin.ext (by dsimp [spineSlot]; exact hL)))
              · exact Or.inr (Or.inr (mem_filter_mpr_any _ ⟨Finset.mem_univ _, h0, hL, fun _ h => (Finset.notMem_empty _ h).elim⟩))
          · intro _; exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, not_false, fun _ h => (Finset.notMem_empty _ h).elim⟩
        have hNM1 : spineSlot (0 : Fin ((M - 2) + 1)) ∉ insert (spineSlot (Fin.last (M - 2))) (segFreeSlots (∅ : Finset (Fin (M - 2)))) := fun h => by
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hNe0E h1
          · exact (mem_filter_mp_any _ h2).2.1 (by dsimp [spineSlot])
        have hNM2 : spineSlot (Fin.last (M - 2)) ∉ segFreeSlots (∅ : Finset (Fin (M - 2))) := fun h =>
          (mem_filter_mp_any _ h).2.2.1 (by dsimp [spineSlot])
        symm; refine (Finset.prod_congr hIns (fun _ _ => rfl)).trans ?_
        erw [Finset.prod_insert hNM1, Finset.prod_insert hNM2, slotWtAt_spineSlot, slotWtAt_spineSlot]; rw [mul_assoc]
      have hFlCmp : ((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) ≤ conResGeoFloor (ConResIdx.tier2 (n := n) L₁ L₂ T) := by
        unfold conResGeoFloor; dsimp only
        have hAlg : ((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) =
            ((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
              ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 4)) := by
          conv_lhs => rw [show M - 2 = (M - 4) + 2 by omega, pow_add]
          field_simp [hnPos.ne'] <;> ring
        have hRHS : (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
            500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
            (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 4) =
            (1000 * (tauMax (4 * n ^ 2) : ℝ)) * (((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
              ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 4))) := by ring
        rw [hAlg, hRHS]
        exact le_mul_of_one_le_left (by positivity) (by linarith [hTau1])
      have hFibAB : ∀ a ∈ S₀, ∀ b ∈ S_e, a ≠ b →
          ((G.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b).card : ℝ) ≤
          (C_w ^ (M - 2)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := fun a ha b hb hab => by
        have haNP := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1
        have hbNP := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).1
        have hSub : (G.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b) ⊆
            (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ (M - 2) a b T.region).filter fun f =>
              (∀ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), IsSlotActiveAt st P_old i (f i)) ∧ True := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG0, hfa, hfb⟩
          rcases Finset.mem_filter.mp (hGSub hfG0) with ⟨hfG, hfAct⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, _, hTrip, hDist⟩
          exact mem_filter_mpr_any _ ⟨mem_filter_mpr_any _ ⟨Finset.mem_univ _, hInj, hfa, hfb, fun i _ _ => hReg i id, hTrip, hDist⟩,
            fun i _ => hfAct i (mem_filter_mpr_any _ ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩), trivial⟩
        have hSeg := card_conSeg_pin_any_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt
          hQSlLo hMomMicro hMomBdy (by dsimp [ConResIdx.pathLen]; omega) (by dsimp [ConResIdx.pathLen]; omega) hab haNP hbNP P_old ∅ T.region
          (fun i _ hNP => hLive i (mem_filter_mpr_any _ ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩) hNP) (fun _ => a)
        simp only [Finset.card_empty, pow_zero, div_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true] at hSeg
        exact le_trans (by exact_mod_cast Finset.card_le_card hSub) hSeg
      have hCwP : C_w ^ (M - 2) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
      set A_set := if isRight then S₀ else S₀.filter fun x => x ≠ w₁ ∧ x ∈ geometricBlocked st.placed w₁
      set B_set := if isRight then S_e.filter fun x => x ≠ w₁ ∧ x ∈ geometricBlocked st.placed w₁ else S_e
      have hABProd : (A_set.card : ℝ) * (B_set.card : ℝ) ≤
          (192 * C_bdy) * ((RB2 : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) *
            ((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1))))) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))) := by
        cases isRight with
        | false =>
          dsimp only [A_set, B_set]; simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [ConResIdx.template] at hL0 hLE
          have h1 := hBdyGB L₁ hValBdy.1 hw1NotBdy.1 (T.region (spineSlot (0 : Fin ((M - 2) + 1)))) hL0
          have h2 := hBdyCard128 L₂ hValBdy.2 (T.region (spineSlot (Fin.last (M - 2)))) hLE.1 hLE.2
          have hM := mul_le_mul h1 h2 (Nat.cast_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le)
          exact le_trans hM (le_of_eq (by
            calc _ = (192 * C_bdy) * ((RB2 : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) *
                    (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1))) *
                    concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1))))) *
                    concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))) := by ring
              _ = _ := by rw [div_mul_div_comm, ← sq]))
        | true =>
          dsimp only [A_set, B_set]; simp only [↓reduceIte]
          dsimp only [ConResIdx.template] at hL0 hLE
          have h1 := hBdyCard128 L₁ hValBdy.1 (T.region (spineSlot (0 : Fin ((M - 2) + 1)))) hL0.1 hL0.2
          have h2 := hBdyGB L₂ hValBdy.2 hw1NotBdy.2 (T.region (spineSlot (Fin.last (M - 2)))) hLE
          have hM := mul_le_mul h1 h2 (Nat.cast_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le)
          exact le_trans hM (le_of_eq (by
            calc _ = (192 * C_bdy) * ((RB2 : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) *
                    (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1))) *
                    concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1))))) *
                    concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))) := by ring
              _ = _ := by rw [div_mul_div_comm, ← sq]))
      have hPart : (G.card : ℝ) ≤ ∑ a ∈ A_set, ∑ b ∈ B_set.filter (fun b => a ≠ b),
          ((G.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b).card : ℝ) := by
        have hSub : G ⊆ A_set.biUnion fun a => (B_set.filter fun b => a ≠ b).biUnion fun b =>
            G.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b := by
          intro f hf; rcases Finset.mem_filter.mp (hGSub hf) with ⟨hfG, hfAct⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, _, h0L1, hEL2, _⟩, hReg, _, _, _⟩
          have ha0 : f (spineSlot (0 : Fin ((M - 2) + 1))) ∈ S₀ :=
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(isSlotActiveAt_spineSlot st P_old _ _).mp
              (hfAct _ (mem_filter_mpr_any _ ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩)), h0L1⟩, hReg _ id⟩
          have hb0 : f (spineSlot (Fin.last (M - 2))) ∈ S_e :=
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(isSlotActiveAt_spineSlot st P_old _ _).mp
              (hfAct _ (mem_filter_mpr_any _ ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩)), hEL2⟩, hReg _ id⟩
          have hab : f (spineSlot (0 : Fin ((M - 2) + 1))) ≠ f (spineSlot (Fin.last (M - 2))) := fun h => by
            have := congrArg Fin.val (hInj h); dsimp [spineSlot] at this; omega
          have hC := hGCond f hf
          have haA : f (spineSlot (0 : Fin ((M - 2) + 1))) ∈ A_set := by
            cases isRight <;> simp only [A_set, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter] at hC ⊢
            · exact ⟨ha0, hC⟩
            · exact ha0
          have hbB : f (spineSlot (Fin.last (M - 2))) ∈ B_set := by
            cases isRight <;> simp only [B_set, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter] at hC ⊢
            · exact hb0
            · exact ⟨hb0, hC⟩
          exact Finset.mem_biUnion.mpr ⟨_, haA, Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨hbB, hab⟩, Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩⟩
        have h1 : (G.card : ℝ) ≤ ∑ a ∈ A_set,
            (((B_set.filter fun b => a ≠ b).biUnion fun b => G.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
        exact le_trans h1 (Finset.sum_le_sum fun a _ => by exact_mod_cast Finset.card_biUnion_le)
      have hStep : (G.card : ℝ) ≤ (A_set.card : ℝ) * (B_set.card : ℝ) *
          ((C_w ^ (M - 2)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) := by
        refine le_trans hPart (le_trans (Finset.sum_le_sum fun a ha => ?_) (by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]))
        have haS : a ∈ S₀ := by
          dsimp only [A_set] at ha
          cases isRight
          · simp only [Bool.false_eq_true, ↓reduceIte] at ha; exact (Finset.mem_filter.mp ha).1
          · simp only [↓reduceIte] at ha; exact ha
        have hIn := le_trans (Finset.sum_le_sum fun b hb => hFibAB a haS b (by
          have hB : b ∈ (if isRight then S_e.filter (fun x => x ≠ w₁ ∧ x ∈ geometricBlocked st.placed w₁) else S_e) := (Finset.mem_filter.mp hb).1
          cases isRight
          · simp only [Bool.false_eq_true, ↓reduceIte] at hB; exact hB
          · simp only [↓reduceIte] at hB; exact (Finset.mem_filter.mp hB).1) (Finset.mem_filter.mp hb).2) (by rw [Finset.sum_const, nsmul_eq_mul])
        exact le_trans hIn (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le B_set (fun b => a ≠ b))
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)))
      have hWSeg : 0 ≤ ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i :=
        Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
      have hMul := mul_le_mul_of_nonneg_right hABProd (mul_nonneg (show 0 ≤ C_w ^ (M - 2) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) by positivity) hWSeg)
      have hEq1 : (192 * C_bdy) * ((RB2 : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) *
          ((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1))))) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))) *
          (C_w ^ (M - 2) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) =
          (192 * C_bdy * C_w ^ (M - 2)) * (((RB2 : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
            (((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2)) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
        rw [← hProdEq]
        have hD1 : ((bdyLineHeight L₁ : ℝ) + 1) ≠ 0 := by positivity
        have hD2 : ((bdyLineHeight L₂ : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hD1, hD2] <;> ring
      exact le_trans (le_trans (le_trans hStep hMul) (le_of_eq hEq1))
        (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hCwP (by positivity)) hSaveBdy (by positivity) (by positivity))
          hFlCmp (by positivity) (by positivity)) hWAll)
  -- Helper 7: reversed non-collinear segment bound (`(2 * m' - iS - 1)/2 + L < m'`)!
  have hNonColRight : ∀ (m' : ℕ) (hm'Lo : 4 * (L + 1) ≤ m') (hm'Hi : m' ≤ p.Mstk)
      (a b : Fin n × Fin n) (ha : a ∉ st.placed) (hb : b ∉ st.placed)
      (P' : Finset (Fin m'))
      (reg' : Fin (2 * m' + 1) → Band3RegionRes p.R0 M_dir m_micro D₀)
      (iS : Fin (2 * m' + 1)) (hiS0 : iS.1 ≠ 0) (hiSL : iS.1 ≠ 2 * m')
      (hiSRight : (2 * m' - iS.1 - 1) / 2 + L < m') (hiSOpen : ¬ (∃ j ∈ P', iS = midSlot j))
      (hLive' : ∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), ¬ (∃ j ∈ P', i = midSlot j) →
        paperRefinedCellIsLive p.R0 (band3RegionResCell (reg' i)) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg' i))),
      (((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
          (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
          f iS ≠ w₁ ∧ f iS ∈ geometricBlocked st.placed w₁ ∧
          f (spineSlot ⟨m' - (2 * m' - iS.1 - 1) / 2, by omega⟩) ≠ w₁ ∧
          ¬ Collinear (Process.toZ (f (spineSlot ⟨m' - (2 * m' - iS.1 - 1) / 2, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iS))).card : ℝ) ≤
        (C_gbT * C_w ^ (m' - 1)) * (1 / (RB2 : ℝ)) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
    intro m' hm'Lo hm'Hi a b ha hb P' reg' iS hiS0 hiSL hiSRight hiSOpen hLive'
    let revIdx : Fin (2 * m' + 1) → Fin (2 * m' + 1) := fun i => ⟨2 * m' - i.1, by have := i.2; omega⟩
    let P_rev : Finset (Fin m') := Finset.univ.filter fun j => (⟨m' - 1 - j.1, by have := j.2; omega⟩ : Fin m') ∈ P'
    let reg_rev : Fin (2 * m' + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg' (revIdx i)
    let iS' : Fin (2 * m' + 1) := revIdx iS
    have hInjR : Function.Injective (fun (f : Fin (2 * m' + 1) → Fin n × Fin n) => fun i => f (revIdx i)) := by
      intro f₁ f₂ hEq; funext i; have := congrFun hEq (revIdx i); dsimp only at this
      have hInv : revIdx (revIdx i) = i := Fin.ext (by dsimp [revIdx]; have := i.2; omega)
      rwa [hInv] at this
    have hSubR : ((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
          (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
          f iS ≠ w₁ ∧ f iS ∈ geometricBlocked st.placed w₁ ∧
          f (spineSlot ⟨m' - (2 * m' - iS.1 - 1) / 2, by omega⟩) ≠ w₁ ∧
          ¬ Collinear (Process.toZ (f (spineSlot ⟨m' - (2 * m' - iS.1 - 1) / 2, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iS))).image (fun f i => f (revIdx i)) ⊆
        (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' b a reg_rev).filter fun g =>
          (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P_rev i (g i)) ∧
          g iS' ≠ w₁ ∧ g iS' ∈ geometricBlocked st.placed w₁ ∧
          g (spineSlot ⟨(iS'.1 - 1) / 2, by dsimp [iS', revIdx]; omega⟩) ≠ w₁ ∧
          ¬ Collinear (Process.toZ (g (spineSlot ⟨(iS'.1 - 1) / 2, by dsimp [iS', revIdx]; omega⟩))) (Process.toZ w₁) (Process.toZ (g iS')) := by
      intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
      rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, h1, h2, h3, h4⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hf0, hfEnd, hReg, hTrip, hDist⟩
      have hRevSp : revIdx (spineSlot ⟨(iS'.1 - 1) / 2, by dsimp [iS', revIdx]; omega⟩) =
          spineSlot ⟨m' - (2 * m' - iS.1 - 1) / 2, by omega⟩ := Fin.ext (by dsimp [revIdx, iS', spineSlot]; omega)
      have hRevS : revIdx iS' = iS := Fin.ext (by dsimp [revIdx, iS']; have := iS.2; omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun x₁ x₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [revIdx] at this; have := x₁.2; have := x₂.2; omega),
        by dsimp only; exact (congrArg f (Fin.ext (by dsimp [revIdx, spineSlot]))).trans hfEnd,
        by dsimp only; exact (congrArg f (Fin.ext (by dsimp [revIdx, spineSlot]; omega))).trans hf0,
        fun i hi0 hiL => hReg (revIdx i) (by dsimp [revIdx]; have := i.2; omega) (by dsimp [revIdx]; have := i.2; omega),
        fun j => by
          have hT := hTrip ⟨m' - 1 - j.1, by have := j.2; omega⟩
          have h1' : revIdx (spineSlot j.castSucc) = spineSlot (⟨m' - 1 - j.1, by have := j.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [revIdx, spineSlot]; have := j.2; omega)
          have h2' : revIdx (midSlot j) = midSlot ⟨m' - 1 - j.1, by have := j.2; omega⟩ := Fin.ext (by dsimp [revIdx, midSlot]; have := j.2; omega)
          have h3' : revIdx (spineSlot j.succ) = spineSlot (⟨m' - 1 - j.1, by have := j.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [revIdx, spineSlot]; have := j.2; omega)
          dsimp only; rw [h1', h2', h3']; refine ⟨(collinear_symm_123 hT.1).2.2.1, ?_⟩; rw [bdyLineHeight_symm]; exact hT.2,
        fun j₁ j₂ hne => by
          have hD := hDist ⟨m' - 1 - j₁.1, by have := j₁.2; omega⟩ ⟨m' - 1 - j₂.1, by have := j₂.2; omega⟩
            (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := j₁.2; have := j₂.2; omega)))
          have h1' : revIdx (spineSlot j₁.castSucc) = spineSlot (⟨m' - 1 - j₁.1, by have := j₁.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [revIdx, spineSlot]; have := j₁.2; omega)
          have h2' : revIdx (spineSlot j₁.succ) = spineSlot (⟨m' - 1 - j₁.1, by have := j₁.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [revIdx, spineSlot]; have := j₁.2; omega)
          have h3' : revIdx (spineSlot j₂.castSucc) = spineSlot (⟨m' - 1 - j₂.1, by have := j₂.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [revIdx, spineSlot]; have := j₂.2; omega)
          have h4' : revIdx (spineSlot j₂.succ) = spineSlot (⟨m' - 1 - j₂.1, by have := j₂.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [revIdx, spineSlot]; have := j₂.2; omega)
          dsimp only; rw [h1', h2', h3', h4']
          rcases hD with hN | hN; exact Or.inr fun hc => hN (collinear_symm_123 hc).1; exact Or.inl fun hc => hN (collinear_symm_123 hc).1⟩,
        fun i hi => by
          have hA := hfAct (revIdx i) (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
            by dsimp [revIdx]; have := (Finset.mem_filter.mp hi).2.2.1; have := i.2; omega,
            by dsimp [revIdx]; have := (Finset.mem_filter.mp hi).2.1; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
          have hIff : (∃ j ∈ P_rev, i = midSlot j) ↔ (∃ j ∈ P', revIdx i = midSlot j) := by
            constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [revIdx, midSlot]; have := j.2; omega)⟩
            · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at this
              exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by convert hj using 1; exact Fin.ext (by dsimp; have := j.2; omega)⟩, Fin.ext (by dsimp [midSlot]; have := i.2; have := j.2; omega)⟩
          exact isSlotActiveAt_of_iff hIff hA,
        by dsimp only; rwa [hRevS], by dsimp only; rwa [hRevS], by dsimp only; rwa [hRevSp], by dsimp only; rwa [hRevSp, hRevS]⟩
    have hNL := hNonColLeft m' hm'Lo hm'Hi b a hb ha P_rev reg_rev iS'
      (by dsimp [iS', revIdx]; omega) (by dsimp [iS', revIdx]; omega) hiSRight
      (by rintro ⟨j, hj, hEq⟩; apply hiSOpen; have := congrArg Fin.val hEq; dsimp [iS', revIdx, midSlot] at this
          exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot]; have := iS.2; have := j.2; omega)⟩)
      (fun i hi hNP => by
        refine hLive' (revIdx i) (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
          by dsimp [revIdx]; have := (Finset.mem_filter.mp hi).2.2.1; have := i.2; omega,
          by dsimp [revIdx]; have := (Finset.mem_filter.mp hi).2.1; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
        rintro ⟨j, hj, hEq⟩; apply hNP; have := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at this
        exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by convert hj using 1; exact Fin.ext (by dsimp; have := j.2; omega)⟩, Fin.ext (by dsimp [midSlot]; have := i.2; have := j.2; omega)⟩)
    have hProdRev : ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P_rev reg_rev i =
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
      refine Finset.prod_bij (fun i _ => revIdx i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp [revIdx]; have := (Finset.mem_filter.mp hi).2.2.1; have := i.2; omega,
          by dsimp [revIdx]; have := (Finset.mem_filter.mp hi).2.1; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        (fun i₁ _ i₂ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp [revIdx] at this; have := i₁.2; have := i₂.2; omega))
        (fun j hj => ⟨revIdx j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp [revIdx]; have := (Finset.mem_filter.mp hj).2.2.1; have := j.2; omega,
          by dsimp [revIdx]; have := (Finset.mem_filter.mp hj).2.1; have := j.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩,
          Fin.ext (by dsimp [revIdx]; have := j.2; omega)⟩)
        (fun i _ => by
          unfold slotWtAt; dsimp only [reg_rev]; refine ite_congr_prop_any ?_
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [revIdx, midSlot]; have := j.2; omega)⟩
          · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at this
            exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by convert hj using 1; exact Fin.ext (by dsimp; have := j.2; omega)⟩, Fin.ext (by dsimp [midSlot]; have := i.2; have := j.2; omega)⟩)
    rw [hProdRev] at hNL
    exact le_trans (by exact_mod_cast (by rw [← Finset.card_image_of_injective _ hInjR]; exact Finset.card_le_card hSubR)) hNL
  -- Now dispatch ALL positions of `iStar`!
  have hFlNN := (conResGeoFloor_pos (by omega) r).le
  have hWAll := Finset.prod_nonneg fun i (_ : i ∈ conFreeSlots r ∅) => (slotWtAt_pos hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i).le
  have hPathLo : 4 * (L + 1) ≤ r.pathLen := by cases r <;> dsimp [ConResIdx.pathLen] <;> omega
  have hPathHi : r.pathLen ≤ p.Mstk := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
  by_cases hi0 : iStar.1 = 0
  · -- `iStar = spineSlot 0` (ONLY possible on `tier1`/`tier2`!) → `hBdyEndBound false`!
    have hB := hBdyEndBound false F (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2.1⟩) (fun f hf => by
      have hEq0 : iStar = spineSlot (0 : Fin (r.pathLen + 1)) := Fin.ext hi0
      have hMem := (Finset.mem_filter.mp hf).2.2
      rw [hEq0] at hMem
      cases r with
      | tier0 _ _ _ =>
        have hNP := (Finset.mem_filter.mp hiFree).2.1
        exact (hNP (Or.inl hi0)).elim
      | tier1 _ _ _ => exact ⟨hMem.1, hMem.2.1⟩
      | tier2 _ _ _ => exact ⟨hMem.1, hMem.2.1⟩)
    have h1 : 192 * C_bdy * C_w ^ M ≤ C_tot := by dsimp only [C_tot]; nlinarith only [hCsame0, hCbdy0, hCgb0, pow_nonneg (by linarith only [hCwGe1] : 0 ≤ C_w) M]
    exact le_trans hB (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hFlNN) hWAll)
  · by_cases hiL : iStar.1 = 2 * r.pathLen
    · -- `iStar = spineSlot (Fin.last pathLen)` (ONLY possible on `tier2`!) → `hBdyEndBound true`!
      have hB := hBdyEndBound true F (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2.1⟩) (fun f hf => by
        have hEqL : iStar = spineSlot (Fin.last r.pathLen) := Fin.ext (by dsimp [spineSlot]; exact hiL)
        have hMem := (Finset.mem_filter.mp hf).2.2
        rw [hEqL] at hMem
        cases r with
        | tier0 _ _ _ =>
          have hNP := (Finset.mem_filter.mp hiFree).2.1
          exact (hNP (Or.inr hiL)).elim
        | tier1 _ _ _ =>
          have hNP := (Finset.mem_filter.mp hiFree).2.1
          exact (hNP hiL).elim
        | tier2 _ _ _ => exact ⟨hMem.1, hMem.2.1⟩)
      have h1 : 192 * C_bdy * C_w ^ M ≤ C_tot := by dsimp only [C_tot]; nlinarith only [hCsame0, hCbdy0, hCgb0, pow_nonneg (by linarith only [hCwGe1] : 0 ≤ C_w) M]
      exact le_trans hB (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hFlNN) hWAll)
    · -- Strictly interior `0 < iStar < 2 * r.pathLen`! Split by left half (`jS + L < pathLen`) vs right half (`(2*pathLen - iStar - 1)/2 + L < pathLen`)!
      set jS := (iStar.1 - 1) / 2
      by_cases hLeftHalf : jS + L < r.pathLen
      · -- Split `F` into `F_nc` (`¬ Collinear (f (spineSlot jS)) w₁ (f iStar)`) and `F_col` (`Collinear ...`)!
        set F_nc := F.filter fun f => ¬ Collinear (Process.toZ (f (spineSlot ⟨jS, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iStar))
        set F_col := F.filter fun f => Collinear (Process.toZ (f (spineSlot ⟨jS, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iStar))
        have hCardSplit : (F.card : ℝ) ≤ (F_nc.card : ℝ) + (F_col.card : ℝ) := by
          have hSub : F ⊆ F_nc ∪ F_col := fun f hf => by
            by_cases hC : Collinear (Process.toZ (f (spineSlot ⟨jS, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iStar))
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, hC⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, hC⟩)
          exact_mod_cast le_trans (Finset.card_le_card hSub) (Finset.card_union_le _ _)
        have hFncBd : (F_nc.card : ℝ) ≤ (36864 * C_gbT * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
          hLiftNonCol F_nc (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.1⟩) (fun a b ha hb => by
              have hSub : (F_nc.filter fun f => f (spineSlot (0 : Fin (r.pathLen + 1))) = a ∧ f (spineSlot (Fin.last r.pathLen)) = b) ⊆
                  (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ r.pathLen a b r.template.region).filter fun f =>
                    (∀ i ∈ segFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_old i (f i)) ∧
                    f iStar ≠ w₁ ∧ f iStar ∈ geometricBlocked st.placed w₁ ∧
                    f (spineSlot ⟨jS, by omega⟩) ≠ w₁ ∧
                    ¬ Collinear (Process.toZ (f (spineSlot ⟨jS, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iStar)) := by
                intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfNC, hfa, hfb⟩
                rcases Finset.mem_filter.mp hfNC with ⟨hfF, hNC⟩
                rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, h1, h2, hSp⟩
                rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, _, hTrip, hDist⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInj, hfa, hfb,
                  fun i h0 hL => hReg i (by cases r with | tier0 _ _ _ => exact not_or.mpr ⟨h0, hL⟩ | tier1 _ _ _ => exact hL | tier2 _ _ _ => exact id), hTrip, hDist⟩,
                  fun i hi => hfAct i (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
                    by rcases Finset.mem_filter.mp hi with ⟨_, h0, hL, _⟩; cases r with | tier0 _ _ _ => exact not_or.mpr ⟨h0, hL⟩ | tier1 _ _ _ => exact hL | tier2 _ _ _ => exact id,
                    fun _ h => (Finset.notMem_empty _ h).elim⟩), h1, h2, hSp ⟨jS, by omega⟩, hNC⟩
              exact le_trans (by exact_mod_cast Finset.card_le_card hSub)
                (hNonColLeft r.pathLen hPathLo hPathHi a b ha hb P_old r.template.region iStar hi0 hiL hLeftHalf hiOpen
                  (fun i hi hNP => hLive i (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
                    by rcases Finset.mem_filter.mp hi with ⟨_, h0, hL, _⟩; cases r with | tier0 _ _ _ => exact not_or.mpr ⟨h0, hL⟩ | tier1 _ _ _ => exact hL | tier2 _ _ _ => exact id,
                    fun _ h => (Finset.notMem_empty _ h).elim⟩) hNP)))
        -- For `F_col`: if `0 < jS`, shift to triple `jS - 1` (non-collinear by `hDist`!) via `hLiftNonCol`; if `jS = 0`, boundary peel!
        have hFcolBd : (F_col.card : ℝ) ≤ (600000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ M)) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
          by_cases hjS0 : jS = 0
          · cases r with
            | tier0 v z T =>
              have hSub : F_col ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 v z T)).filter fun f =>
                  (∀ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
                  f (spineSlot (⟨1, by omega⟩ : Fin (M + 1))) ∈ primLinePts v w₁ ∧
                  f (midSlot (⟨0, by omega⟩ : Fin M)) ∈ primLinePts v w₁ := by
                intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfF, hCol⟩
                rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, _, _, _⟩
                rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, hf0v, _⟩, _, _, hTrip, _⟩
                have hEq0 : f (spineSlot (⟨jS, by omega⟩ : Fin (M + 1))) = v := (congrArg f (Fin.ext (by dsimp [spineSlot]; omega))).trans hf0v
                change Collinear (Process.toZ (f (spineSlot (⟨jS, by omega⟩ : Fin (M + 1))))) (Process.toZ w₁) (Process.toZ (f iStar)) at hCol
                rw [hEq0] at hCol
                have hT0 : Collinear (Process.toZ (f (spineSlot (0 : Fin (M + 1))))) (Process.toZ (f (midSlot (⟨0, by omega⟩ : Fin M)))) (Process.toZ (f (spineSlot (⟨1, by omega⟩ : Fin (M + 1))))) := (hTrip ⟨0, by omega⟩).1
                rw [hf0v] at hT0
                have hNe : v ≠ f iStar := fun h => by have := congrArg Fin.val (hInj (hf0v.trans h)); dsimp [spineSlot] at this; omega
                have hOn : ∀ x, Collinear (Process.toZ v) (Process.toZ (f iStar)) (Process.toZ x) → x ∈ primLinePts v w₁ := fun x hx =>
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, collinear_trans_of_ne (fun hc => hNe (toZ_injective hc)) (collinear_symm_123 hCol).2.1 hx⟩
                have hiS12 : iStar.1 = 1 ∨ iStar.1 = 2 := by dsimp [jS] at hjS0; omega
                refine Finset.mem_filter.mpr ⟨hfG, hfAct, ?_, ?_⟩
                · rcases hiS12 with h1 | h2
                  · have hEq : iStar = midSlot ⟨0, by omega⟩ := Fin.ext h1; rw [hEq] at hOn; exact hOn _ hT0
                  · have hEq : iStar = spineSlot ⟨1, by omega⟩ := Fin.ext h2; erw [← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩
                · rcases hiS12 with h1 | h2
                  · have hEq : iStar = midSlot ⟨0, by omega⟩ := Fin.ext h1; erw [← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩
                  · have hEq : iStar = spineSlot ⟨1, by omega⟩ := Fin.ext h2; rw [hEq] at hOn; exact hOn _ (collinear_symm_123 hT0).2.1
              have hP := card_tier0_colFirst_sameM_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hMLo hMHi
                hCstk1 hCcon hInv hDisj hHS hStk1 hPreExt hConSame hQSlLo hMomMicro hMomBdy v z T hBdyLive.2 P_old hLive w₁ hw1NotBdy.1.symm
              have hCLe : 4096 * (C_same + C_w ^ M) ≤ 600000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ M) := by
                nlinarith only [hCsame0, hCbdy0, hCgb0, pow_nonneg (by linarith only [hCwGe1] : 0 ≤ C_w) M]
              exact le_trans (le_trans (by exact_mod_cast Finset.card_le_card hSub) hP)
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (by positivity)) hFlNN) hWAll)
            | tier1 L₁ z T =>
              have hB := hBdyEndBound false F_col (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1,
                (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.1⟩) (fun f hf => by
                rcases Finset.mem_filter.mp hf with ⟨hfF, hCol⟩
                rcases Finset.mem_filter.mp hfF with ⟨_, _, h1, h2, hSp⟩
                have hSp0 : (⟨jS, by omega⟩ : Fin ((M - 1) + 1)) = 0 := Fin.ext hjS0
                dsimp only [ConResIdx.pathLen] at hCol; rw [hSp0] at hCol
                exact ⟨hSp 0, hGBProp _ _ (hSp 0) h1 h2 hCol⟩)
              have hCLe : 192 * C_bdy * C_w ^ M ≤ 600000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ M) := by
                nlinarith only [hCsame0, hCbdy0, hCgb0, pow_nonneg (by linarith only [hCwGe1] : 0 ≤ C_w) M]
              exact le_trans hB (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (by positivity)) hFlNN) hWAll)
            | tier2 L₁ L₂ T =>
              have hB := hBdyEndBound false F_col (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1,
                (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.1⟩) (fun f hf => by
                rcases Finset.mem_filter.mp hf with ⟨hfF, hCol⟩
                rcases Finset.mem_filter.mp hfF with ⟨_, _, h1, h2, hSp⟩
                have hSp0 : (⟨jS, by omega⟩ : Fin ((M - 2) + 1)) = 0 := Fin.ext hjS0
                dsimp only [ConResIdx.pathLen] at hCol; rw [hSp0] at hCol
                exact ⟨hSp 0, hGBProp _ _ (hSp 0) h1 h2 hCol⟩)
              have hCLe : 192 * C_bdy * C_w ^ M ≤ 600000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ M) := by
                nlinarith only [hCsame0, hCbdy0, hCgb0, pow_nonneg (by linarith only [hCwGe1] : 0 ≤ C_w) M]
              exact le_trans hB (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (by positivity)) hFlNN) hWAll)
          · -- `0 < jS`: shift pin to `iShift = spineSlot jS` inside triple `jS - 1` (non-collinear by `hDist`!)!
            let iShift : Fin (2 * r.pathLen + 1) := spineSlot ⟨jS, by omega⟩
            have hiSh0 : iShift.1 ≠ 0 := by dsimp [iShift, spineSlot]; omega
            have hiShL : iShift.1 ≠ 2 * r.pathLen := by dsimp [iShift, spineSlot]; omega
            have hiShLeft : (iShift.1 - 1) / 2 + L < r.pathLen := by dsimp [iShift, spineSlot]; omega
            have hiShOpen : ¬ (∃ j ∈ P_old, iShift = midSlot j) := by
              rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [iShift, spineSlot, midSlot] at this; omega
            have hL := hLiftNonCol F_col (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1,
              (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.1⟩) (fun a b ha hb => by
                have hSub : (F_col.filter fun f => f (spineSlot (0 : Fin (r.pathLen + 1))) = a ∧ f (spineSlot (Fin.last r.pathLen)) = b) ⊆
                    (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ r.pathLen a b r.template.region).filter fun f =>
                      (∀ i ∈ segFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_old i (f i)) ∧
                      f iShift ≠ w₁ ∧ f iShift ∈ geometricBlocked st.placed w₁ ∧
                      f (spineSlot ⟨(iShift.1 - 1) / 2, by omega⟩) ≠ w₁ ∧
                      ¬ Collinear (Process.toZ (f (spineSlot ⟨(iShift.1 - 1) / 2, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iShift)) := by
                  intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfC, hfa, hfb⟩
                  rcases Finset.mem_filter.mp hfC with ⟨hfF, hCol⟩
                  rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, h1, h2, hSp⟩
                  rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, _, hTrip, hDist⟩
                  have hShGB := hGBProp (f iShift) (f iStar) (hSp ⟨jS, by omega⟩) h1 h2 hCol
                  have hPrevEq : (⟨(iShift.1 - 1) / 2, by omega⟩ : Fin (r.pathLen + 1)) = ⟨jS - 1, by omega⟩ :=
                    Fin.ext (by dsimp [iShift, spineSlot]; omega)
                  have hNCPrev : ¬ Collinear (Process.toZ (f (spineSlot ⟨(iShift.1 - 1) / 2, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iShift)) := by
                    rw [hPrevEq]; intro hColP
                    -- `f(2(jS-1)), f(2 jS), w₁` collinear AND `f(2 jS), w₁, f iStar` collinear (with `f(2 jS) ≠ w₁`)
                    -- ⇒ `f(2(jS-1)), f(2 jS), f iStar` collinear ⇒ contradicts `hDist (jS - 1) jS`!
                    have hT := (hTrip ⟨jS, by omega⟩).1
                    have hNeShW : Process.toZ (f iShift) ≠ Process.toZ w₁ := fun h => hSp ⟨jS, by omega⟩ (toZ_injective h)
                    have hCol3 := collinear_trans_of_ne hNeShW (collinear_symm_123 hColP).2.2.1 hCol
                    -- Now `f(2 jS), f(2(jS-1)), f iStar` are collinear, AND `f(2 jS), f(2 jS + 1), f(2 jS + 2)` are collinear!
                    have hNeShS : Process.toZ (f iShift) ≠ Process.toZ (f iStar) := fun h => by
                      have := congrArg Fin.val (hInj (toZ_injective h)); dsimp [iShift, spineSlot, jS] at this; omega
                    have hColEnd : Collinear (Process.toZ (f (spineSlot ⟨jS - 1, by omega⟩))) (Process.toZ (f iShift)) (Process.toZ (f (spineSlot ⟨jS + 1, by omega⟩))) := by
                      by_cases hM : iStar.1 = 2 * jS + 2
                      · have : iStar = spineSlot ⟨jS + 1, by omega⟩ := Fin.ext (by dsimp [spineSlot]; exact hM)
                        rw [← this]; exact (collinear_symm_123 hCol3).1
                      · have hE : iStar = midSlot ⟨jS, by omega⟩ := Fin.ext (by dsimp [midSlot, jS] at *; omega)
                        have hEqF : f iStar = f (midSlot ⟨jS, by omega⟩) := congrArg f hE
                        rw [hEqF] at hCol3 hNeShS
                        exact (collinear_symm_123 (collinear_trans_of_ne hNeShS (collinear_symm_123 hCol3).2.1 hT)).1
                    have hD := hDist ⟨jS - 1, by omega⟩ ⟨jS, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    have hSp1 : (⟨jS - 1, by omega⟩ : Fin r.pathLen).castSucc = ⟨jS - 1, by omega⟩ := rfl
                    have hSp2 : (⟨jS - 1, by omega⟩ : Fin r.pathLen).succ = ⟨jS, by omega⟩ := Fin.ext (by dsimp; omega)
                    have hSp3 : (⟨jS, by omega⟩ : Fin r.pathLen).castSucc = ⟨jS, by omega⟩ := rfl
                    have hSp4 : (⟨jS, by omega⟩ : Fin r.pathLen).succ = ⟨jS + 1, by omega⟩ := Fin.ext rfl
                    rw [hSp1, hSp2, hSp3, hSp4] at hD
                    rcases hD with hN | hN
                    · exact hN (by unfold Collinear; ring)
                    · exact hN hColEnd
                  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInj, hfa, hfb,
                    fun i h0 hL => hReg i (by cases r with | tier0 _ _ _ => exact not_or.mpr ⟨h0, hL⟩ | tier1 _ _ _ => exact hL | tier2 _ _ _ => exact id), hTrip, hDist⟩,
                    fun i hi => hfAct i (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
                      by rcases Finset.mem_filter.mp hi with ⟨_, h0, hL, _⟩; cases r with | tier0 _ _ _ => exact not_or.mpr ⟨h0, hL⟩ | tier1 _ _ _ => exact hL | tier2 _ _ _ => exact id,
                      fun _ h => (Finset.notMem_empty _ h).elim⟩),
                    hSp ⟨jS, by omega⟩, hShGB, hSp ⟨(iShift.1 - 1) / 2, by omega⟩, hNCPrev⟩
                exact le_trans (by exact_mod_cast Finset.card_le_card hSub)
                  (hNonColLeft r.pathLen hPathLo hPathHi a b ha hb P_old r.template.region iShift hiSh0 hiShL hiShLeft hiShOpen
                    (fun i hi hNP => hLive i (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
                      by rcases Finset.mem_filter.mp hi with ⟨_, h0, hL, _⟩; cases r with | tier0 _ _ _ => exact not_or.mpr ⟨h0, hL⟩ | tier1 _ _ _ => exact hL | tier2 _ _ _ => exact id,
                      fun _ h => (Finset.notMem_empty _ h).elim⟩) hNP)))
            have hCLe : 36864 * C_gbT * C_w ^ M ≤ 600000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ M) := by
              nlinarith only [hCsame0, hCbdy0, hCgb0, pow_nonneg (by linarith only [hCwGe1] : 0 ≤ C_w) M]
            exact le_trans hL (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (by positivity)) hFlNN) hWAll)
        have hTot : 36864 * C_gbT * C_w ^ M + 600000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ M) ≤ C_tot := by
          dsimp only [C_tot]; nlinarith only [hCsame0, hCbdy0, hCgb0, pow_nonneg (by linarith only [hCwGe1] : 0 ≤ C_w) M]
        have hComb := add_le_add hFncBd hFcolBd
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTot (by positivity : 0 ≤ 1 / (RB2 : ℝ))) hFlNN) hWAll
        linarith
      · -- Right half (`jS + L ≥ r.pathLen`, so `(2 * r.pathLen - iStar.1 - 1) / 2 + L < r.pathLen`!):
        have hRightHalf : (2 * r.pathLen - iStar.1 - 1) / 2 + L < r.pathLen := by omega
        set jR := r.pathLen - (2 * r.pathLen - iStar.1 - 1) / 2
        -- Note `iStar ∈ {2 * jR - 2, 2 * jR - 1}` (triple `jR - 1` adjacent to `spineSlot jR`)!
        set F_nc := F.filter fun f => ¬ Collinear (Process.toZ (f (spineSlot ⟨jR, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iStar))
        set F_col := F.filter fun f => Collinear (Process.toZ (f (spineSlot ⟨jR, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iStar))
        have hCardSplit : (F.card : ℝ) ≤ (F_nc.card : ℝ) + (F_col.card : ℝ) := by
          have hSub : F ⊆ F_nc ∪ F_col := fun f hf => by
            by_cases hC : Collinear (Process.toZ (f (spineSlot ⟨jR, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iStar))
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, hC⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, hC⟩)
          exact_mod_cast le_trans (Finset.card_le_card hSub) (Finset.card_union_le _ _)
        have hFncBd : (F_nc.card : ℝ) ≤ (36864 * C_gbT * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
          hLiftNonCol F_nc (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.1⟩) (fun a b ha hb => by
              have hSub : (F_nc.filter fun f => f (spineSlot (0 : Fin (r.pathLen + 1))) = a ∧ f (spineSlot (Fin.last r.pathLen)) = b) ⊆
                  (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ r.pathLen a b r.template.region).filter fun f =>
                    (∀ i ∈ segFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_old i (f i)) ∧
                    f iStar ≠ w₁ ∧ f iStar ∈ geometricBlocked st.placed w₁ ∧
                    f (spineSlot ⟨jR, by omega⟩) ≠ w₁ ∧
                    ¬ Collinear (Process.toZ (f (spineSlot ⟨jR, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iStar)) := by
                intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfNC, hfa, hfb⟩
                rcases Finset.mem_filter.mp hfNC with ⟨hfF, hNC⟩
                rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, h1, h2, hSp⟩
                rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, _, hTrip, hDist⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInj, hfa, hfb,
                  fun i h0 hL => hReg i (by cases r with | tier0 _ _ _ => exact not_or.mpr ⟨h0, hL⟩ | tier1 _ _ _ => exact hL | tier2 _ _ _ => exact id), hTrip, hDist⟩,
                  fun i hi => hfAct i (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
                    by rcases Finset.mem_filter.mp hi with ⟨_, h0, hL, _⟩; cases r with | tier0 _ _ _ => exact not_or.mpr ⟨h0, hL⟩ | tier1 _ _ _ => exact hL | tier2 _ _ _ => exact id,
                    fun _ h => (Finset.notMem_empty _ h).elim⟩), h1, h2, hSp ⟨jR, by omega⟩, hNC⟩
              exact le_trans (by exact_mod_cast Finset.card_le_card hSub)
                (hNonColRight r.pathLen hPathLo hPathHi a b ha hb P_old r.template.region iStar hi0 hiL hRightHalf hiOpen
                  (fun i hi hNP => hLive i (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
                    by rcases Finset.mem_filter.mp hi with ⟨_, h0, hL, _⟩; cases r with | tier0 _ _ _ => exact not_or.mpr ⟨h0, hL⟩ | tier1 _ _ _ => exact hL | tier2 _ _ _ => exact id,
                    fun _ h => (Finset.notMem_empty _ h).elim⟩) hNP)))
        have hFcolBd : (F_col.card : ℝ) ≤ (600000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ M)) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
          by_cases hjRL : jR = r.pathLen
          · cases r with
            | tier0 v z T =>
              -- Reverse `tier0 v z` → `tier0 z v` and call `card_tier0_colFirst_sameM_le`!
              let revIdx : Fin (2 * M + 1) → Fin (2 * M + 1) := fun i => ⟨2 * M - i.1, by have := i.2; omega⟩
              let P_rev : Finset (Fin M) := Finset.univ.filter fun j => (⟨M - 1 - j.1, by have := j.2; omega⟩ : Fin M) ∈ P_old
              let T_rev : Band3PathTemplateRes p.R0 M_dir m_micro D₀ M :=
                { midPlaced := fun j => T.midPlaced ⟨M - 1 - j.1, by have := j.2; omega⟩
                  region := fun i => T.region (revIdx i), sig := fun i => T.sig (revIdx i) }
              have hInjR : Function.Injective (fun (f : Fin (2 * M + 1) → Fin n × Fin n) => fun i => f (revIdx i)) := by
                intro f₁ f₂ hEq; funext i; have := congrFun hEq (revIdx i); dsimp only at this
                have hInv : revIdx (revIdx i) = i := Fin.ext (by dsimp [revIdx]; have := i.2; omega)
                rwa [hInv] at this
              have hSubR : F_col.image (fun f i => f (revIdx i)) ⊆
                  (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 z v T_rev)).filter fun g =>
                    (∀ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) z v T_rev) ∅, IsSlotActiveAt st P_rev i (g i)) ∧
                    g (spineSlot (⟨1, by omega⟩ : Fin (M + 1))) ∈ primLinePts z w₁ ∧ g (midSlot (⟨0, by omega⟩ : Fin M)) ∈ primLinePts z w₁ := by
                intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
                rcases Finset.mem_filter.mp hf with ⟨hfF, hCol⟩
                rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, _, _, _⟩
                rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨hvz, hf0v, hfEnd⟩, hReg, hR0P, hTrip, hDist⟩
                have hjRM : jR = M := by dsimp only [ConResIdx.pathLen] at hjRL; exact hjRL
                have hEqL : f (spineSlot (⟨jR, by omega⟩ : Fin (M + 1))) = z := (congrArg f (Fin.ext (by dsimp [spineSlot]; omega))).trans hfEnd
                change Collinear (Process.toZ (f (spineSlot (⟨jR, by omega⟩ : Fin (M + 1))))) (Process.toZ w₁) (Process.toZ (f iStar)) at hCol
                rw [hEqL] at hCol
                have hTL : Collinear (Process.toZ (f (spineSlot (⟨M - 1, by omega⟩ : Fin M).castSucc))) (Process.toZ (f (midSlot (⟨M - 1, by omega⟩ : Fin M)))) (Process.toZ (f (spineSlot (⟨M - 1, by omega⟩ : Fin M).succ))) := (hTrip ⟨M - 1, by omega⟩).1
                have hSpLast : spineSlot (⟨M - 1, by omega⟩ : Fin M).succ = spineSlot (Fin.last M) := Fin.ext (by simp [spineSlot]; omega)
                erw [hSpLast, hfEnd] at hTL
                have hNe : z ≠ f iStar := fun h => by have := congrArg Fin.val (hInj (hfEnd.trans h)); dsimp [spineSlot] at this; omega
                have hOn : ∀ x, Collinear (Process.toZ z) (Process.toZ (f iStar)) (Process.toZ x) → x ∈ primLinePts z w₁ := fun x hx =>
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, collinear_trans_of_ne (fun hc => hNe (toZ_injective hc)) (collinear_symm_123 hCol).2.1 hx⟩
                have hiS12 : iStar.1 = 2 * M - 2 ∨ iStar.1 = 2 * M - 1 := by dsimp [jR] at hjRL; omega
                have hRev1 : revIdx (spineSlot ⟨1, by omega⟩) = spineSlot (⟨M - 1, by omega⟩ : Fin M).castSucc := Fin.ext (by dsimp [revIdx, spineSlot]; omega)
                have hRevM : revIdx (midSlot ⟨0, by omega⟩) = midSlot ⟨M - 1, by omega⟩ := Fin.ext (by dsimp [revIdx, midSlot]; omega)
                refine Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩
                · unfold conResGeo; dsimp only [ConResIdx.pathLen]
                  exact mem_filter_mpr_any _ ⟨Finset.mem_univ _,
                    fun x₁ x₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [revIdx] at this; have := x₁.2; have := x₂.2; omega),
                    ⟨hvz.symm, by dsimp only; exact (congrArg f (Fin.ext (by dsimp [revIdx, spineSlot]; try omega))).trans hfEnd,
                     by dsimp only; exact (congrArg f (Fin.ext (by dsimp [revIdx, spineSlot]; try omega))).trans hf0v⟩,
                    fun i hiNP => hReg (revIdx i) (by have hi2 : i.1 < 2 * M + 1 := i.2; have hpin : i.1 ≠ 0 ∧ i.1 ≠ 2 * M := not_or.mp hiNP; exact not_or.mpr ⟨by dsimp [revIdx]; omega, by dsimp [revIdx]; omega⟩),
                    fun x₁ x₂ hne hNP => hR0P (revIdx x₁) (revIdx x₂) (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [revIdx] at this; have := x₁.2; have := x₂.2; omega)))
                      (fun ⟨hp1, hp2⟩ => hNP ⟨by dsimp only [ConResIdx.isPinnedSlot, revIdx] at hp1 ⊢; have := x₁.2; omega, by dsimp only [ConResIdx.isPinnedSlot, revIdx] at hp2 ⊢; have := x₂.2; omega⟩),
                    fun j => by
                      have hT := hTrip ⟨M - 1 - j.1, by have := j.2; omega⟩
                      have h1' : revIdx (spineSlot j.castSucc) = spineSlot (⟨M - 1 - j.1, by have := j.2; omega⟩ : Fin M).succ := Fin.ext (by dsimp [revIdx, spineSlot]; have := j.2; omega)
                      have h2' : revIdx (midSlot j) = midSlot ⟨M - 1 - j.1, by have := j.2; omega⟩ := Fin.ext (by dsimp [revIdx, midSlot]; have := j.2; omega)
                      have h3' : revIdx (spineSlot j.succ) = spineSlot (⟨M - 1 - j.1, by have := j.2; omega⟩ : Fin M).castSucc := Fin.ext (by dsimp [revIdx, spineSlot]; have := j.2; omega)
                      dsimp only; rw [h1', h2', h3']; refine ⟨(collinear_symm_123 hT.1).2.2.1, ?_⟩; rw [bdyLineHeight_symm]; exact hT.2,
                    fun j₁ j₂ hne => by
                      have hD := hDist ⟨M - 1 - j₁.1, by have := j₁.2; omega⟩ ⟨M - 1 - j₂.1, by have := j₂.2; omega⟩
                        (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := j₁.2; have := j₂.2; omega)))
                      have h1' : revIdx (spineSlot j₁.castSucc) = spineSlot (⟨M - 1 - j₁.1, by have := j₁.2; omega⟩ : Fin M).succ := Fin.ext (by dsimp [revIdx, spineSlot]; have := j₁.2; omega)
                      have h2' : revIdx (spineSlot j₁.succ) = spineSlot (⟨M - 1 - j₁.1, by have := j₁.2; omega⟩ : Fin M).castSucc := Fin.ext (by dsimp [revIdx, spineSlot]; have := j₁.2; omega)
                      have h3' : revIdx (spineSlot j₂.castSucc) = spineSlot (⟨M - 1 - j₂.1, by have := j₂.2; omega⟩ : Fin M).succ := Fin.ext (by dsimp [revIdx, spineSlot]; have := j₂.2; omega)
                      have h4' : revIdx (spineSlot j₂.succ) = spineSlot (⟨M - 1 - j₂.1, by have := j₂.2; omega⟩ : Fin M).castSucc := Fin.ext (by dsimp [revIdx, spineSlot]; have := j₂.2; omega)
                      dsimp only; rw [h1', h2', h3', h4']
                      rcases hD with hN | hN; exact Or.inr fun hc => hN (collinear_symm_123 hc).1; exact Or.inl fun hc => hN (collinear_symm_123 hc).1⟩
                · intro i hi
                  have hi2 : i.1 < 2 * M + 1 := i.2
                  have hA := hfAct (revIdx i) (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
                    by have hpin : i.1 ≠ 0 ∧ i.1 ≠ 2 * M := not_or.mp (mem_filter_mp_any _ hi).2.1; exact not_or.mpr ⟨by dsimp [revIdx]; omega, by dsimp [revIdx]; omega⟩,
                    fun _ h => (Finset.notMem_empty _ h).elim⟩)
                  have hIff : (∃ j ∈ P_rev, i = midSlot j) ↔ (∃ j ∈ P_old, revIdx i = midSlot j) := by
                    constructor
                    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨M - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [revIdx, midSlot]; have := j.2; omega)⟩
                    · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at this
                      have hSub : (⟨M - 1 - (M - 1 - j.1), by have := j.2; omega⟩ : Fin M) = j := Fin.ext (by dsimp; have := j.2; omega)
                      exact ⟨⟨M - 1 - j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hSub]⟩, Fin.ext (by dsimp [midSlot]; have := j.2; omega)⟩
                  exact isSlotActiveAt_of_iff hIff hA
                · dsimp only; erw [hRev1]; rcases hiS12 with h1 | h2
                  · have hEq : iStar = spineSlot (⟨M - 1, by omega⟩ : Fin M).castSucc := Fin.ext (by dsimp [spineSlot]; omega)
                    erw [← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩
                  · have hEq : iStar = midSlot ⟨M - 1, by omega⟩ := Fin.ext (by dsimp [midSlot]; omega)
                    rw [hEq] at hOn; exact hOn _ (collinear_symm_123 hTL).2.2.1
                · dsimp only; erw [hRevM]; rcases hiS12 with h1 | h2
                  · have hEq : iStar = spineSlot (⟨M - 1, by omega⟩ : Fin M).castSucc := Fin.ext (by dsimp [spineSlot]; omega)
                    rw [hEq] at hOn; exact hOn _ (collinear_symm_123 hTL).2.2.2.2
                  · have hEq : iStar = midSlot ⟨M - 1, by omega⟩ := Fin.ext (by dsimp [midSlot]; omega)
                    erw [← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩
              have hP := card_tier0_colFirst_sameM_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hMLo hMHi
                hCstk1 hCcon hInv hDisj hHS hStk1 hPreExt hConSame hQSlLo hMomMicro hMomBdy z v T_rev hBdyLive.1 P_rev
                (fun i hi hNP => by
                  have hi2 : i.1 < 2 * M + 1 := i.2
                  refine hLive (revIdx i) (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
                    by have hpin : i.1 ≠ 0 ∧ i.1 ≠ 2 * M := not_or.mp (mem_filter_mp_any _ hi).2.1; exact not_or.mpr ⟨by dsimp [revIdx]; omega, by dsimp [revIdx]; omega⟩,
                    fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
                  rintro ⟨j, hj, hEq⟩; apply hNP; have hj2 : j.1 < M := j.2; have := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at this
                  have hSub : (⟨M - 1 - (M - 1 - j.1), by omega⟩ : Fin M) = j := Fin.ext (by dsimp; omega)
                  exact ⟨⟨M - 1 - j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hSub]⟩, Fin.ext (by dsimp [midSlot]; omega)⟩)
                w₁ hw1NotBdy.2.symm
              have hProdRev : ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) z v T_rev) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_rev T_rev.region i =
                  ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
                refine Finset.prod_bij (fun i _ => revIdx i)
                  (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by have hi2 : i.1 < 2 * M + 1 := i.2; have hpin : i.1 ≠ 0 ∧ i.1 ≠ 2 * M := not_or.mp (mem_filter_mp_any _ hi).2.1; exact not_or.mpr ⟨by dsimp [revIdx]; omega, by dsimp [revIdx]; omega⟩,
                    fun _ h => (Finset.notMem_empty _ h).elim⟩)
                  (fun i₁ _ i₂ _ hEq => Fin.ext (by have h1 : i₁.1 < 2 * M + 1 := i₁.2; have h2 : i₂.1 < 2 * M + 1 := i₂.2; have := congrArg Fin.val hEq; dsimp [revIdx] at this; omega))
                  (fun j hj => ⟨revIdx j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by have hj2 : j.1 < 2 * M + 1 := j.2; have hpin : j.1 ≠ 0 ∧ j.1 ≠ 2 * M := not_or.mp (mem_filter_mp_any _ hj).2.1; exact not_or.mpr ⟨by dsimp [revIdx]; omega, by dsimp [revIdx]; omega⟩,
                    fun _ h => (Finset.notMem_empty _ h).elim⟩, Fin.ext (by have hj2 : j.1 < 2 * M + 1 := j.2; dsimp [revIdx]; omega)⟩)
                  (fun i _ => by
                    have hi2 : i.1 < 2 * M + 1 := i.2
                    unfold slotWtAt; dsimp only [T_rev]; refine ite_congr_prop_any ?_
                    constructor
                    · rintro ⟨j, hj, rfl⟩; have hj2 : j.1 < M := j.2; exact ⟨⟨M - 1 - j.1, by omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [revIdx, midSlot]; omega)⟩
                    · rintro ⟨j, hj, hEq⟩; have hj2 : j.1 < M := j.2; have := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at this
                      have hSub : (⟨M - 1 - (M - 1 - j.1), by omega⟩ : Fin M) = j := Fin.ext (by dsimp; omega)
                      exact ⟨⟨M - 1 - j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hSub]⟩, Fin.ext (by dsimp [midSlot]; omega)⟩)
              have hFlEq : conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) z v T_rev) =
                  conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) v z T) := rfl
              dsimp only at hP; rw [hProdRev, hFlEq] at hP
              have hCLe : 4096 * (C_same + C_w ^ M) ≤ 600000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ M) := by
                nlinarith only [hCsame0, hCbdy0, hCgb0, pow_nonneg (by linarith only [hCwGe1] : 0 ≤ C_w) M]
              exact le_trans (le_trans (Nat.cast_le.mpr (by rw [← Finset.card_image_of_injective F_col hInjR]; exact Finset.card_le_card hSubR)) hP)
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (by positivity)) hFlNN) hWAll)
            | tier1 L₁ z T =>
              have hSub : F_col ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T)).filter fun f =>
                  (∀ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
                  f (spineSlot (⟨M - 2, by omega⟩ : Fin ((M - 1) + 1))) ∈ primLinePts z w₁ ∧
                  f (midSlot (⟨M - 2, by omega⟩ : Fin (M - 1))) ∈ primLinePts z w₁ := by
                intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfF, hCol⟩
                rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, _, _, _⟩
                rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, _, hfEnd, _⟩, _, _, hTrip, _⟩
                have hjRM : jR = M - 1 := by dsimp only [ConResIdx.pathLen] at hjRL; exact hjRL
                have hEqL : f (spineSlot (⟨jR, by omega⟩ : Fin ((M - 1) + 1))) = z := (congrArg f (Fin.ext (by dsimp [spineSlot]; omega))).trans hfEnd
                change Collinear (Process.toZ (f (spineSlot (⟨jR, by omega⟩ : Fin ((M - 1) + 1))))) (Process.toZ w₁) (Process.toZ (f iStar)) at hCol
                rw [hEqL] at hCol
                have hTL : Collinear (Process.toZ (f (spineSlot (⟨M - 2, by omega⟩ : Fin (M - 1)).castSucc))) (Process.toZ (f (midSlot (⟨M - 2, by omega⟩ : Fin (M - 1))))) (Process.toZ (f (spineSlot (⟨M - 2, by omega⟩ : Fin (M - 1)).succ))) := (hTrip ⟨M - 2, by omega⟩).1
                have hSpLast : spineSlot (⟨M - 2, by omega⟩ : Fin (M - 1)).succ = spineSlot (Fin.last (M - 1)) := Fin.ext (by simp [spineSlot]; omega)
                erw [hSpLast, hfEnd] at hTL
                have hNe : z ≠ f iStar := fun h => by have := congrArg Fin.val (hInj (hfEnd.trans h)); dsimp [spineSlot] at this; omega
                have hOn : ∀ x, Collinear (Process.toZ z) (Process.toZ (f iStar)) (Process.toZ x) → x ∈ primLinePts z w₁ := fun x hx =>
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, collinear_trans_of_ne (fun hc => hNe (toZ_injective hc)) (collinear_symm_123 hCol).2.1 hx⟩
                have hiS12 : iStar.1 = 2 * (M - 2) ∨ iStar.1 = 2 * (M - 2) + 1 := by dsimp [jR, ConResIdx.pathLen] at hjRL; omega
                refine Finset.mem_filter.mpr ⟨hfG, hfAct, ?_, ?_⟩
                · rcases hiS12 with h1 | h2
                  · have hEq : iStar = spineSlot ⟨M - 2, by omega⟩ := Fin.ext (by dsimp [spineSlot]; exact h1)
                    erw [← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩
                  · have hEq : iStar = midSlot ⟨M - 2, by omega⟩ := Fin.ext (by dsimp [midSlot]; exact h2)
                    rw [hEq] at hOn; exact hOn _ (collinear_symm_123 hTL).2.2.1
                · rcases hiS12 with h1 | h2
                  · have hEq : iStar = spineSlot ⟨M - 2, by omega⟩ := Fin.ext (by dsimp [spineSlot]; exact h1)
                    rw [hEq] at hOn; exact hOn _ (collinear_symm_123 hTL).2.2.2.2
                  · have hEq : iStar = midSlot ⟨M - 2, by omega⟩ := Fin.ext (by dsimp [midSlot]; exact h2)
                    erw [← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩
              have hP := card_tier1_colLast_sameM_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hMLo hMHi
                hCstk1 hCcon hInv hDisj hHS hStk1 hPreExt hConSame hQSlLo hMomMicro hMomBdy L₁ z T hBdyLive.1 P_old hLive w₁ hw1NotBdy.2.symm
              have hCLe : 600000 * (C_same + C_w ^ M) ≤ 600000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ M) := by
                nlinarith only [hCsame0, hCbdy0, hCgb0, pow_nonneg (by linarith only [hCwGe1] : 0 ≤ C_w) M]
              exact le_trans (le_trans (by exact_mod_cast Finset.card_le_card hSub) hP)
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (by positivity)) hFlNN) hWAll)
            | tier2 L₁ L₂ T =>
              have hB := hBdyEndBound true F_col (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1,
                (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.1⟩) (fun f hf => by
                rcases Finset.mem_filter.mp hf with ⟨hfF, hCol⟩
                rcases Finset.mem_filter.mp hfF with ⟨_, _, h1, h2, hSp⟩
                have hjRM : jR = M - 2 := by dsimp only [ConResIdx.pathLen] at hjRL; exact hjRL
                have hSpL : (⟨jR, by omega⟩ : Fin ((M - 2) + 1)) = Fin.last (M - 2) := Fin.ext hjRM
                dsimp only [ConResIdx.pathLen] at hCol; rw [hSpL] at hCol
                exact ⟨hSp (Fin.last (M - 2)), hGBProp _ _ (hSp (Fin.last (M - 2))) h1 h2 hCol⟩)
              have hCLe : 192 * C_bdy * C_w ^ M ≤ 600000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ M) := by
                nlinarith only [hCsame0, hCbdy0, hCgb0, pow_nonneg (by linarith only [hCwGe1] : 0 ≤ C_w) M]
              exact le_trans hB (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (by positivity)) hFlNN) hWAll)
          · -- `jR < r.pathLen`: shift to triple `jR` (non-collinear by `hDist`!) via `hLiftNonCol` + `hNonColRight`!
            let iShift : Fin (2 * r.pathLen + 1) := spineSlot ⟨jR, by omega⟩
            have hiSh0 : iShift.1 ≠ 0 := by dsimp [iShift, spineSlot, jR]; omega
            have hiShL : iShift.1 ≠ 2 * r.pathLen := by dsimp [iShift, spineSlot]; omega
            have hiShRight : (2 * r.pathLen - iShift.1 - 1) / 2 + L < r.pathLen := by dsimp [iShift, spineSlot, jR]; omega
            have hiShOpen : ¬ (∃ j ∈ P_old, iShift = midSlot j) := by
              rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [iShift, spineSlot, midSlot] at this; omega
            have hL := hLiftNonCol F_col (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1,
              (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.1⟩) (fun a b ha hb => by
                have hSub : (F_col.filter fun f => f (spineSlot (0 : Fin (r.pathLen + 1))) = a ∧ f (spineSlot (Fin.last r.pathLen)) = b) ⊆
                    (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ r.pathLen a b r.template.region).filter fun f =>
                      (∀ i ∈ segFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_old i (f i)) ∧
                      f iShift ≠ w₁ ∧ f iShift ∈ geometricBlocked st.placed w₁ ∧
                      f (spineSlot ⟨r.pathLen - (2 * r.pathLen - iShift.1 - 1) / 2, by omega⟩) ≠ w₁ ∧
                      ¬ Collinear (Process.toZ (f (spineSlot ⟨r.pathLen - (2 * r.pathLen - iShift.1 - 1) / 2, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iShift)) := by
                  intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfC, hfa, hfb⟩
                  rcases Finset.mem_filter.mp hfC with ⟨hfF, hCol⟩
                  rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, h1, h2, hSp⟩
                  rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, _, hTrip, hDist⟩
                  have hShGB := hGBProp (f iShift) (f iStar) (hSp ⟨jR, by omega⟩) h1 h2 hCol
                  have hNextEq : (⟨r.pathLen - (2 * r.pathLen - iShift.1 - 1) / 2, by omega⟩ : Fin (r.pathLen + 1)) = ⟨jR + 1, by omega⟩ :=
                    Fin.ext (by dsimp [iShift, spineSlot]; omega)
                  have hNCNext : ¬ Collinear (Process.toZ (f (spineSlot ⟨r.pathLen - (2 * r.pathLen - iShift.1 - 1) / 2, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iShift)) := by
                    rw [hNextEq]; intro hColN
                    have hT := (hTrip ⟨jR - 1, by omega⟩).1
                    have hNeShW : Process.toZ (f iShift) ≠ Process.toZ w₁ := fun h => hSp ⟨jR, by omega⟩ (toZ_injective h)
                    have hCol3 := collinear_trans_of_ne hNeShW (collinear_symm_123 hColN).2.2.1 hCol
                    have hNeShS : Process.toZ (f iShift) ≠ Process.toZ (f iStar) := fun h => by
                      have := congrArg Fin.val (hInj (toZ_injective h)); dsimp [iShift, spineSlot, jR] at this; omega
                    have hColStart : Collinear (Process.toZ (f (spineSlot ⟨jR + 1, by omega⟩))) (Process.toZ (f iShift)) (Process.toZ (f (spineSlot ⟨jR - 1, by omega⟩))) := by
                      by_cases hM : iStar.1 = 2 * (jR - 1)
                      · have : iStar = spineSlot ⟨jR - 1, by omega⟩ := Fin.ext (by dsimp [spineSlot]; exact hM)
                        rw [← this]; exact (collinear_symm_123 hCol3).1
                      · have hE : iStar = midSlot ⟨jR - 1, by omega⟩ := Fin.ext (by dsimp [midSlot, jR] at *; omega)
                        have hEqF : f iStar = f (midSlot ⟨jR - 1, by omega⟩) := congrArg f hE
                        rw [hEqF] at hCol3 hNeShS
                        have hSpE : (⟨jR - 1, by omega⟩ : Fin r.pathLen).succ = ⟨jR, by omega⟩ := Fin.ext (by dsimp; omega)
                        rw [hSpE] at hT
                        exact (collinear_symm_123 (collinear_trans_of_ne hNeShS (collinear_symm_123 hCol3).2.1 (collinear_symm_123 hT).2.2.1)).1
                    have hD := hDist ⟨jR, by omega⟩ ⟨jR - 1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    have hSp1 : (⟨jR, by omega⟩ : Fin r.pathLen).castSucc = ⟨jR, by omega⟩ := rfl
                    have hSp2 : (⟨jR, by omega⟩ : Fin r.pathLen).succ = ⟨jR + 1, by omega⟩ := Fin.ext rfl
                    have hSp3 : (⟨jR - 1, by omega⟩ : Fin r.pathLen).castSucc = ⟨jR - 1, by omega⟩ := rfl
                    have hSp4 : (⟨jR - 1, by omega⟩ : Fin r.pathLen).succ = ⟨jR, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hSp1, hSp2, hSp3, hSp4] at hD
                    rcases hD with hN | hN
                    · exact hN (collinear_symm_123 hColStart).1
                    · exact hN (by unfold Collinear; ring)
                  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInj, hfa, hfb,
                    fun i h0 hL => hReg i (by cases r with | tier0 _ _ _ => exact not_or.mpr ⟨h0, hL⟩ | tier1 _ _ _ => exact hL | tier2 _ _ _ => exact id), hTrip, hDist⟩,
                    fun i hi => hfAct i (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
                      by rcases Finset.mem_filter.mp hi with ⟨_, h0, hL, _⟩; cases r with | tier0 _ _ _ => exact not_or.mpr ⟨h0, hL⟩ | tier1 _ _ _ => exact hL | tier2 _ _ _ => exact id,
                      fun _ h => (Finset.notMem_empty _ h).elim⟩),
                    hSp ⟨jR, by omega⟩, hShGB, hSp ⟨r.pathLen - (2 * r.pathLen - iShift.1 - 1) / 2, by omega⟩, hNCNext⟩
                exact le_trans (by exact_mod_cast Finset.card_le_card hSub)
                  (hNonColRight r.pathLen hPathLo hPathHi a b ha hb P_old r.template.region iShift hiSh0 hiShL hiShRight hiShOpen
                    (fun i hi hNP => hLive i (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
                      by rcases Finset.mem_filter.mp hi with ⟨_, h0, hL, _⟩; cases r with | tier0 _ _ _ => exact not_or.mpr ⟨h0, hL⟩ | tier1 _ _ _ => exact hL | tier2 _ _ _ => exact id,
                      fun _ h => (Finset.notMem_empty _ h).elim⟩) hNP)))
            have hCLe : 36864 * C_gbT * C_w ^ M ≤ 600000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ M) := by
              nlinarith only [hCsame0, hCbdy0, hCgb0, pow_nonneg (by linarith only [hCwGe1] : 0 ≤ C_w) M]
            exact le_trans hL (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (by positivity)) hFlNN) hWAll)
        have hTot : 36864 * C_gbT * C_w ^ M + 600000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ M) ≤ C_tot := by
          dsimp only [C_tot]; nlinarith only [hCsame0, hCbdy0, hCgb0, pow_nonneg (by linarith only [hCwGe1] : 0 ≤ C_w) M]
        have hComb := add_le_add hFncBd hFcolBd
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTot (by positivity : 0 ≤ 1 / (RB2 : ℝ))) hFlNN) hWAll
        linarith


/-! ### 4. One-Step Markov Drift for `E_con^+` and `E_con` -/

/-! #### 4a. Child Constructors, Scale Monotonicity & Exact Creation/Promotion Ratios -/

lemma ConResIdx.withTemplate_pathLen {n R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M)
    (T' : Band3PathTemplateRes R0 M_dir m_micro D₀ r.pathLen) :
    (r.withTemplate T').pathLen = r.pathLen := by
  cases r <;> rfl

lemma ConResIdx.withTemplate_geo_card_eq {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M : ℕ)
    (r : ConResIdx n R0 M_dir m_micro D₀ M)
    (T' : Band3PathTemplateRes R0 M_dir m_micro D₀ r.pathLen)
    (hReg : T'.region = r.template.region) :
    (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (r.withTemplate T')).card =
      (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ r).card := by
  cases r with
  | tier0 v z T | tier1 L₁ z T | tier2 L₁ L₂ T =>
    dsimp only [ConResIdx.template] at hReg
    refine congrArg Finset.card ?_
    ext f; constructor <;> intro hf
    · rcases (mem_filter_mp_any _ hf).2 with ⟨h1, h2, h3, h4, h5, h6⟩
      exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, h1, h2, fun i hi => by dsimp only [ConResIdx.withTemplate, ConResIdx.template] at h3 ⊢; rw [← hReg]; exact h3 i hi, h4, h5, h6⟩
    · rcases (mem_filter_mp_any _ hf).2 with ⟨h1, h2, h3, h4, h5, h6⟩
      exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, h1, h2, fun i hi => by dsimp only [ConResIdx.withTemplate, ConResIdx.template] at h3 ⊢; rw [hReg]; exact h3 i hi, h4, h5, h6⟩

/-- Creation child `conResUnplace r j_mid σ`: flips midpoint `j_mid` from placed to open with signature `σ`. -/
noncomputable def conResUnplace {n R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M) (j_mid : Fin r.pathLen) (σ : Band1StateSig R0) :
    ConResIdx n R0 M_dir m_micro D₀ M :=
  r.withTemplate
    { midPlaced := Function.update r.template.midPlaced j_mid false
      region := r.template.region
      sig := Function.update r.template.sig (midSlot j_mid) σ }

/-- Promotion child `conResDemoteSig r i d`: flips Band-1 signature of free open slot `i` at direction `d` to `false`. -/
noncomputable def conResDemoteSig {n R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M) (i : Fin (2 * r.pathLen + 1)) (d : PaperBand1DirIdx R0) :
    ConResIdx n R0 M_dir m_micro D₀ M :=
  r.withTemplate
    { midPlaced := r.template.midPlaced
      region := r.template.region
      sig := Function.update r.template.sig i (Function.update (r.template.sig i) d false) }

/-- Uniform `certAlphaDiscDerivMax` cap on `concreteAlphaDiscDerivBarGen`. -/
theorem concreteAlphaDiscDerivBarGen_le_const {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {k : ℕ} (hk : k ≤ Nat.floor (certMass * (n : ℝ))) (c : PaperRefinedCell R0) :
    concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 k c ≤ certAlphaDiscDerivMax := by
  unfold concreteAlphaDiscDerivBarGen finsetMaxReal
  split_ifs with h
  · exact Finset.sup'_le h _ fun v _ => concreteAlphaDiscDerivGen_le_const hn3 R0 M_dir RB2 hk v
  · unfold certAlphaDiscDerivMax; norm_num

/-- Monotonicity of `concreteQSlCell` and `conResVScale`: non-increasing in time `k₁ ≤ k₂`. -/
lemma concreteQSlCell_anti {n M_dir RB2 : ℕ} (hn : 0 < n) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (c : PaperRefinedCell certScheduleBaseActual.R0) :
    concreteQSlCell hn M_dir RB2 k₂ c ≤ concreteQSlCell hn M_dir RB2 k₁ c := by
  unfold concreteQSlCell concreteQSlHatGen concreteAlphaTotGen
  apply Real.exp_le_exp.mpr
  have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hSum : ∑ j ∈ Finset.range k₁,
      ∫ x in (0 : ℝ)..(1 / (n : ℝ)),
        concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn certScheduleBaseActual.R0 M_dir RB2 j c x ≤
      ∑ j ∈ Finset.range k₂,
        ∫ x in (0 : ℝ)..(1 / (n : ℝ)),
          concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn certScheduleBaseActual.R0 M_dir RB2 j c x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun j _ _ =>
      intervalIntegral.integral_nonneg (by positivity) fun x hx =>
        concreteAlphaDiscDerivBarStepGen_nonneg _ _ _ _ hn _ _ _ j c hx.1
  have hLin : 20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 * ((k₁ : ℝ) / (n : ℝ)) ≤
      20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 * ((k₂ : ℝ) / (n : ℝ)) := by
    have := certScheduleBaseActual.C0_pos; have := certScheduleBaseActual.huMax_ge1; have := certScheduleBaseActual.eta1_pos
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hk) (by positivity)) (by positivity)
  nlinarith

lemma conResVScale_anti {n M_dir RB2 R_bdy m_micro D₀ M : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m_micro)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    conResVScale (by omega) M_dir RB2 R_bdy hm D₀ r k₂ ≤
      conResVScale (by omega) M_dir RB2 R_bdy hm D₀ r k₁ := by
  unfold conResVScale
  have hFl : 0 ≤ ((conResGeo (by omega) certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r := by
    linarith [Nat.cast_nonneg (α := ℝ) (conResGeo (by omega) certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card,
      conResGeoFloor_pos hn3 r]
  refine mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => concreteQSlCell_anti (by omega) hk _)
    (mul_nonneg hFl (Finset.prod_nonneg fun _ _ => by positivity))

set_option maxHeartbeats 1200000 in
/-- Uniform `n`-independent upper bounds on `conResVScaleExact`, `conResWCrit`, and `conResBarrierExact`
    in terms of `conResVScale`! -/
lemma conResBarrierExact_le_const_vScale (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {n M_dir RB2 R_bdy m_micro D₀ M : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m_micro)
    (hMLe : M ≤ certScheduleBaseActual.Mstk)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ))) :
    let hn : 0 < n := by omega
    let C_ex : ℝ := (320000 : ℝ) ^ certScheduleBaseActual.Mstk
    let C_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) *
      ((320001 : ℝ) * Real.exp (conK1Post q)) ^ q.Mfac
    conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r k ≤ C_ex * conResVScale hn M_dir RB2 R_bdy hm D₀ r k ∧
    conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k ≤ C_W * conResVScale hn M_dir RB2 R_bdy hm D₀ r k ∧
    conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r k ≤
      (C_ex + 2 * C_W) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k := by
  intro hn C_ex C_W
  let p := certScheduleBaseActual
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hVS0 : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k := (conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r k).le
  have hPathLe : r.pathLen ≤ p.Mstk := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
  have hPlLe : r.template.placedSlots.card ≤ p.Mstk := le_trans r.template.placedSlots_card_le hPathLe
  have hBetaLe1 : ∀ (c : PaperRefinedCell p.R0) (d : PaperBand1DirIdx p.R0), 0 ≤ concreteBeta1Cell M_dir n k c d ∧ concreteBeta1Cell M_dir n k c d ≤ 1 := fun c d => by
    unfold concreteBeta1Cell band1Beta1StepGen beta1Of
    set x : ℝ := band1ParamOfLoad (band1CumLoadStep M_dir n k d.1 (c.band1Band d))
    refine ⟨mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le, ?_⟩
    have h1 : 1 + x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
    have hM : (1 + x) * Real.exp (-x) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    change x * Real.exp (-x) ≤ 1
    linarith only [hM, Real.exp_pos (-x), show (1 + x) * Real.exp (-x) = Real.exp (-x) + x * Real.exp (-x) by ring]
  have hBeta0Le1 : 0 ≤ conBeta0Prod r k ∧ conBeta0Prod r k ≤ 1 := by
    unfold conBeta0Prod
    refine ⟨Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le,
      Finset.prod_le_one₀ (fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) fun _ _ =>
        Finset.prod_le_one₀ (fun _ _ => (Real.exp_pos _).le) fun _ _ =>
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _))⟩
  have hEx : conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r k ≤ C_ex * conResVScale hn M_dir RB2 R_bdy hm D₀ r k := by
    unfold conResVScaleExact conResVScaleFull
    have hPl : ∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) ≤ C_ex := by
      calc _ ≤ ∏ _i ∈ r.template.placedSlots, (320000 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => concreteRhoCell_nonneg k _) fun _ _ => unifiedStepCellDensity_le hn hkN _
        _ = (320000 : ℝ) ^ r.template.placedSlots.card := Finset.prod_const _
        _ ≤ C_ex := pow_le_pow_right₀ (by norm_num) hPlLe
    have hOp : ∏ i ∈ r.freeOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => Finset.prod_nonneg fun _ _ => (hBetaLe1 _ _).1)
        (fun _ _ => Finset.prod_le_one₀ (fun _ _ => (hBetaLe1 _ _).1) fun _ _ => (hBetaLe1 _ _).2)
    have hP1 := mul_le_mul hPl hOp (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (hBetaLe1 _ _).1) (by positivity)
    rw [mul_one] at hP1
    have hP2 := mul_le_mul hP1 hBeta0Le1.2 hBeta0Le1.1 (by positivity)
    rw [mul_one] at hP2
    calc conResVScale hn M_dir RB2 R_bdy hm D₀ r k *
            (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
              concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) * conBeta0Prod r k
        = conResVScale hn M_dir RB2 R_bdy hm D₀ r k *
            ((∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
             (∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
               concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) * conBeta0Prod r k) := by ring
      _ ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k * C_ex := mul_le_mul_of_nonneg_left hP2 hVS0
      _ = C_ex * conResVScale hn M_dir RB2 R_bdy hm D₀ r k := by ring
  have hW : conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k ≤ C_W * conResVScale hn M_dir RB2 R_bdy hm D₀ r k := by
    unfold conResWCrit conResPostGVVScaleExact
    have hEClk1 : egloEClock p n k ≤ 1 := (egloEClock_bounds p (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hkN)).2.2
    have hL1 : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) ≤ 1 := by
      have hLg1 : 1 ≤ egloL n := by
        unfold egloL; rw [Real.one_le_sqrt]
        have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
      exact Real.rpow_le_one_of_one_le_of_nonpos hLg1 (neg_nonpos.mpr (by positivity))
    have hExpK2 : Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) ≤ Real.exp (2 * conK2Post q) := by
      apply Real.exp_le_exp.mpr
      have hkLe2 : (k : ℝ) / (n : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hnPos]
        have h1 : (k : ℝ) ≤ certMass * (n : ℝ) := le_trans (by exact_mod_cast hkN) (Nat.floor_le (by unfold certMass; positivity))
        have h2 : certMass ≤ 2 := by unfold certMass; norm_num
        nlinarith
      nlinarith [conK2Post_pos q]
    have hAmpLe : ∀ x ≥ 0, localAmp (conK1Post q) (Real.log (n : ℝ)) x ≤ Real.exp (conK1Post q) := fun x hx =>
      (localAmp_bounds (conK1Post_pos q).le (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) hx).2
    have hPlA : ∏ i ∈ r.template.placedSlots,
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1) ≤
        ((320001 : ℝ) * Real.exp (conK1Post q)) ^ r.template.placedSlots.card := by
      calc _ ≤ ∏ _i ∈ r.template.placedSlots, ((320001 : ℝ) * Real.exp (conK1Post q)) := by
            refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))])) fun i _ => ?_
            have h1 := hAmpLe _ (concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i)))
            have h2 : concreteRhoCell n k (band3RegionResCell (r.template.region i)) ≤ 320000 := unifiedStepCellDensity_le hn hkN (band3RegionResCell (r.template.region i))
            nlinarith [Real.exp_pos (conK1Post q), localAmp_pos (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))), concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))]
        _ = _ := Finset.prod_const _
    have hOpA : ∏ i ∈ r.freeOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1) ≤
        ((320001 : ℝ) * Real.exp (conK1Post q)) ^ r.freeState1Count := by
      unfold ConResIdx.freeState1Count
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [(hBetaLe1 (band3RegionResCell (r.template.region i)) d).1])) fun i _ => ?_
      calc _ ≤ ∏ _d ∈ Finset.univ.filter (fun d => r.template.sig i d = true), ((320001 : ℝ) * Real.exp (conK1Post q)) := by
            refine Finset.prod_le_prod₀ (fun d _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [(hBetaLe1 (band3RegionResCell (r.template.region i)) d).1])) fun d _ => ?_
            have hB0 := (hBetaLe1 (band3RegionResCell (r.template.region i)) d).1
            have h1 := hAmpLe _ hB0; have h2 := (hBetaLe1 (band3RegionResCell (r.template.region i)) d).2
            nlinarith [Real.exp_pos (conK1Post q), localAmp_pos (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d)]
        _ = _ := Finset.prod_const _
    have hFacLe : r.template.placedSlots.card + r.freeState1Count ≤ q.Mfac := conRes_fac_le_Mfac q hQD hMLe r
    have hBase1 : (1 : ℝ) ≤ (320001 : ℝ) * Real.exp (conK1Post q) := by
      have := Real.one_le_exp (conK1Post_pos q).le; linarith
    have hProdFac : ((320001 : ℝ) * Real.exp (conK1Post q)) ^ r.template.placedSlots.card *
        ((320001 : ℝ) * Real.exp (conK1Post q)) ^ r.freeState1Count ≤
        ((320001 : ℝ) * Real.exp (conK1Post q)) ^ q.Mfac := by
      rw [← pow_add]; exact pow_le_pow_right₀ hBase1 hFacLe
    have hE1 := mul_le_mul hEClk1 hL1 (Real.rpow_nonneg (egloL_pos (by omega)).le _) zero_le_one
    rw [mul_one] at hE1
    have hE2 := mul_le_mul hE1 hExpK2 (Real.exp_pos _).le zero_le_one
    rw [one_mul] at hE2
    have hE3 := mul_le_mul hPlA hOpA (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [(hBetaLe1 (band3RegionResCell (r.template.region i)) d).1])) (by positivity)
    have hE4 := le_trans hE3 hProdFac
    have hE5 := mul_le_mul hE2 hE4 (mul_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))])) (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [(hBetaLe1 (band3RegionResCell (r.template.region i)) d).1]))) (Real.exp_pos _).le
    have hE6 := mul_le_mul hE5 hBeta0Le1.2 hBeta0Le1.1 (by positivity)
    rw [mul_one] at hE6
    have hE7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE6 hVS0) conBeta0Inv_pos.le
    dsimp only [C_W]; linarith
  refine ⟨hEx, hW, ?_⟩
  unfold conResBarrierExact
  have hFV1 : conResFV n k ≤ 1 := by
    unfold conResFV
    exact Real.rpow_le_one (egloEClock_pos p n k).le (egloEClock_bounds p (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hkN)).2.2 (by norm_num)
  have hEx0 : 0 ≤ conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r k := by
    unfold conResVScaleExact conResVScaleFull
    exact mul_nonneg (mul_nonneg (mul_nonneg hVS0 (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _))
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (hBetaLe1 _ _).1)) hBeta0Le1.1
  have hT1 : conResFV n k * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r k ≤ C_ex * conResVScale hn M_dir RB2 R_bdy hm D₀ r k :=
    le_trans (mul_le_mul_of_nonneg_right hFV1 hEx0) (by rw [one_mul]; exact hEx)
  linarith

set_option maxHeartbeats 800000 in
/-- Exact slot-set, `vRef`, `vScEx`, and `W_crit` ratios for the creation child `conResUnplace r j_mid σ`. -/
lemma conResUnplace_props (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 R_bdy m_micro D₀ M : ℕ} (hn : 0 < n) (hm : 0 < m_micro)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (j_mid : Fin r.pathLen) (hPl : r.template.midPlaced j_mid = true) (σ : Band1StateSig certScheduleBaseActual.R0)
    (k : ℕ) :
    let p := certScheduleBaseActual
    let i := midSlot j_mid
    let r' := conResUnplace r j_mid σ
    let c := band3RegionResCell (r.template.region i)
    let ρ := concreteRhoCell n k c
    let stateWt : ℝ :=
      (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k c d) *
          (concreteBeta1Cell M_dir n k c d + 1)) *
      (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
        band1Beta0Step M_dir n k d.1 (c.band1Band d))
    i ∈ r.template.placedSlots ∧
    (∀ x : Fin (2 * r'.pathLen + 1), x ∈ r'.template.placedSlots ↔
      Fin.cast (by dsimp only [r', conResUnplace]; rw [r.withTemplate_pathLen]) x ∈ r.template.placedSlots.erase i) ∧
    (∀ x : Fin (2 * r'.pathLen + 1), x ∈ r'.freeOpenSlots ↔
      Fin.cast (by dsimp only [r', conResUnplace]; rw [r.withTemplate_pathLen]) x ∈ insert i r.freeOpenSlots) ∧
    i ∉ r.freeOpenSlots ∧
    conResVScale hn M_dir RB2 R_bdy hm D₀ r' k =
      ((n : ℝ) * concreteQSlCell hn M_dir RB2 k c) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k ∧
    (0 < ρ →
      conResVRef hn M_dir RB2 R_bdy hm D₀ r' k =
        ((n : ℝ) / ρ) * (band1SigProbStep M_dir n k c σ * concreteQSlCell hn M_dir RB2 k c) *
          conResVRef hn M_dir RB2 R_bdy hm D₀ r k ∧
      conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r' k =
        ((n : ℝ) / ρ) * (band1SigProbStep M_dir n k c σ * concreteQSlCell hn M_dir RB2 k c) *
          conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r k) ∧
    conResWCrit q hn M_dir RB2 R_bdy hm D₀ r' k =
      ((n : ℝ) * concreteQSlCell hn M_dir RB2 k c) *
        (stateWt / (localAmp (conK1Post q) (Real.log (n : ℝ)) ρ * (ρ + 1))) *
        conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k := by
  cases r
  case' tier0 v z T => let r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M := .tier0 v z T
  case' tier1 L₁ z T => let r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M := .tier1 L₁ z T
  case' tier2 L₁ L₂ T => let r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M := .tier2 L₁ L₂ T
  all_goals
    intro p i r' c ρ stateWt
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hiPl : i ∈ r.template.placedSlots := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hPl
    have hiNP : ¬ r.isPinnedSlot i :=
      (r.not_isPinnedSlot_of_mem_placedSlots hiPl)
    have hiNotOp : i ∉ r.freeOpenSlots := fun h => by
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      rw [Band3PathTemplateRes.isPlaced_midSlot, hPl] at h1; cases h1
    have hGeoEq : conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r' = conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r := rfl
    have hFlEq : conResGeoFloor r' = conResGeoFloor r := rfl
    have hIsPl : ∀ (x : Fin (2 * r.pathLen + 1)), r'.template.isPlaced x = if x = i then false else r.template.isPlaced x := fun x => by
      unfold Band3PathTemplateRes.isPlaced
      dsimp only [r', conResUnplace, ConResIdx.withTemplate, ConResIdx.template, r, i]
      by_cases hOdd : x.1 % 2 = 1
      · rw [dif_pos hOdd, dif_pos hOdd]
        by_cases hEq : x = midSlot j_mid
        · subst hEq; simp only [↓reduceIte]
          have hDiv : (⟨(midSlot j_mid).1 / 2, by have := j_mid.2; dsimp [midSlot]; omega⟩ : Fin _) = j_mid :=
            Fin.ext (by dsimp [midSlot]; omega)
          erw [hDiv, Function.update_self]
        · simp only [hEq, ↓reduceIte]
          have hNe : (⟨x.1 / 2, by have := x.2; dsimp only [ConResIdx.pathLen, r] at this ⊢; omega⟩ : Fin _) ≠ j_mid := fun h =>
            hEq (Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this ⊢; omega))
          erw [Function.update_of_ne hNe]
      · rw [dif_neg hOdd, dif_neg hOdd]
        have hNe : x ≠ midSlot j_mid := fun h => hOdd (by rw [h]; dsimp [midSlot]; omega)
        simp only [hNe, ↓reduceIte]
    have hPlEq : (r'.template.placedSlots : Finset (Fin (2 * r.pathLen + 1))) = r.template.placedSlots.erase i := by
      ext x; erw [Finset.mem_erase]; constructor
      · intro hx; have hP := (mem_filter_mp_any _ hx).2; erw [hIsPl] at hP
        by_cases hEq : x = i
        · simp only [hEq, ↓reduceIte] at hP; cases hP
        · erw [if_neg hEq] at hP; exact ⟨hEq, mem_filter_mpr_any _ ⟨Finset.mem_univ _, hP⟩⟩
      · rintro ⟨hNe, hx⟩; have hP := (mem_filter_mp_any _ hx).2
        exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by erw [hIsPl, if_neg hNe]; exact hP⟩
    have hOpEq : (r'.freeOpenSlots : Finset (Fin (2 * r.pathLen + 1))) = insert i r.freeOpenSlots := by
      ext x; erw [Finset.mem_insert]; constructor
      · intro hx
        have hNP : ¬ r.isPinnedSlot x := (mem_filter_mp_any _ hx).2
        have hP := (mem_filter_mp_any _ (mem_filter_mp_any _ hx).1).2
        erw [hIsPl] at hP
        by_cases hEq : x = i
        · exact Or.inl hEq
        · erw [if_neg hEq] at hP
          exact Or.inr (mem_filter_mpr_any _ ⟨mem_filter_mpr_any _ ⟨Finset.mem_univ _, hP⟩, hNP⟩)
      · rintro (rfl | hx)
        · exact mem_filter_mpr_any _ ⟨mem_filter_mpr_any _ ⟨Finset.mem_univ _, by erw [hIsPl]; simp only [↓reduceIte]⟩, hiNP⟩
        · have hNP : ¬ r.isPinnedSlot x := (mem_filter_mp_any _ hx).2
          have hP := (mem_filter_mp_any _ (mem_filter_mp_any _ hx).1).2
          have hNe : x ≠ i := fun h => hiNotOp (h ▸ hx)
          exact mem_filter_mpr_any _ ⟨mem_filter_mpr_any _ ⟨Finset.mem_univ _, by erw [hIsPl, if_neg hNe]; exact hP⟩, hNP⟩
    have hSigNe : ∀ (x : Fin (2 * r.pathLen + 1)), x ≠ i → r'.template.sig x = r.template.sig x :=
      fun x hx => Function.update_of_ne hx _ _
    have hSigAt : r'.template.sig i = σ := by
      dsimp only [r', conResUnplace, ConResIdx.withTemplate, ConResIdx.template, r, i]
      exact Function.update_self _ _ _
    have hPlErase_eq : ∀ (f : Fin (2 * r.pathLen + 1) → ℝ),
        (∏ x ∈ r.template.placedSlots, f x) = f i * ∏ x ∈ r.template.placedSlots.erase i, f x := fun f => by
      have h1 := (Finset.mul_prod_erase r.template.placedSlots f hiPl).symm
      refine h1.trans (congrArg (f i * ·) (Finset.prod_congr ?_ fun _ _ => rfl))
      ext x; erw [Finset.mem_erase]
    have hVS : conResVScale hn M_dir RB2 R_bdy hm D₀ r' k =
        ((n : ℝ) * concreteQSlCell hn M_dir RB2 k c) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k := by
      unfold conResVScale
      change (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
          (∏ _x ∈ (r'.template.placedSlots : Finset (Fin (2 * r.pathLen + 1))), (1 : ℝ) / (n : ℝ)) *
          (∏ x ∈ (r'.freeOpenSlots : Finset (Fin (2 * r.pathLen + 1))),
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region x))) =
        ((n : ℝ) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
          ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
          (∏ _x ∈ (r.template.placedSlots : Finset (Fin (2 * r.pathLen + 1))), (1 : ℝ) / (n : ℝ)) *
          (∏ x ∈ (r.freeOpenSlots : Finset (Fin (2 * r.pathLen + 1))),
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region x))))
      have hPlP : ∏ _x ∈ (r'.template.placedSlots : Finset (Fin (2 * r.pathLen + 1))), ((1 : ℝ) / (n : ℝ)) =
          (n : ℝ) * ∏ _x ∈ (r.template.placedSlots : Finset (Fin (2 * r.pathLen + 1))), ((1 : ℝ) / (n : ℝ)) := by
        rw [hPlEq, hPlErase_eq (fun _ => (1 : ℝ) / (n : ℝ))]
        have hBeta : (∏ x ∈ r.template.placedSlots.erase i, ((fun _ : Fin (2 * r.pathLen + 1) => (1 : ℝ) / (n : ℝ)) x)) =
            ∏ _x ∈ r.template.placedSlots.erase i, (1 : ℝ) / (n : ℝ) :=
          Finset.prod_congr (by ext x; erw [Finset.mem_erase]) fun _ _ => rfl
        rw [hBeta]
        set P : ℝ := ∏ _x ∈ r.template.placedSlots.erase i, (1 : ℝ) / (n : ℝ)
        have hNN : (n : ℝ) * ((1 : ℝ) / (n : ℝ)) = 1 := mul_one_div_cancel hnPos.ne'
        calc P = 1 * P := (one_mul P).symm
          _ = ((n : ℝ) * ((1 : ℝ) / (n : ℝ))) * P := by rw [hNN]
          _ = (n : ℝ) * (((1 : ℝ) / (n : ℝ)) * P) := by ring
      rw [hOpEq]; erw [Finset.prod_insert hiNotOp]; rw [hPlP]; ring
    refine ⟨hiPl, fun x => by change x ∈ (r'.template.placedSlots : Finset (Fin (2 * r.pathLen + 1))) ↔ x ∈ r.template.placedSlots.erase i; rw [hPlEq]; exact Iff.rfl, fun x => by change x ∈ (r'.freeOpenSlots : Finset (Fin (2 * r.pathLen + 1))) ↔ x ∈ insert i r.freeOpenSlots; rw [hOpEq]; exact Iff.rfl, hiNotOp, hVS, ?_, ?_⟩
    · intro hρPos
      have hCore :
          (∏ x ∈ r'.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r'.template.region x)) / (n : ℝ)) *
          (∏ x ∈ r'.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r'.template.region x)) (r'.template.sig x) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region x))) =
          ((n : ℝ) / ρ) * (band1SigProbStep M_dir n k c σ * concreteQSlCell hn M_dir RB2 k c) *
          ((∏ x ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region x)) / (n : ℝ)) *
           (∏ x ∈ r.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r.template.region x)) (r.template.sig x) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region x)))) := by
        change (∏ x ∈ (r'.template.placedSlots : Finset (Fin (2 * r.pathLen + 1))),
              concreteRhoCell n k (band3RegionResCell (r.template.region x)) / (n : ℝ)) *
            (∏ x ∈ (r'.freeOpenSlots : Finset (Fin (2 * r.pathLen + 1))),
              band1SigProbStep M_dir n k (band3RegionResCell (r.template.region x)) (r'.template.sig x) *
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region x))) =
          ((n : ℝ) / concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) σ *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
          ((∏ x ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region x)) / (n : ℝ)) *
           (∏ x ∈ r.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r.template.region x)) (r.template.sig x) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region x))))
        rw [hOpEq]; erw [Finset.prod_insert hiNotOp]; rw [hSigAt]
        have hP2 : (∏ x ∈ r.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r.template.region x)) (r'.template.sig x) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region x))) =
            ∏ x ∈ r.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r.template.region x)) (r.template.sig x) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region x)) :=
          Finset.prod_congr rfl fun x hx => by rw [hSigNe x (fun h => hiNotOp (h ▸ hx))]
        have hρPos' : 0 < concreteRhoCell n k (band3RegionResCell (r.template.region i)) := hρPos
        have hPlRho : ∏ x ∈ (r'.template.placedSlots : Finset (Fin (2 * r.pathLen + 1))),
              concreteRhoCell n k (band3RegionResCell (r.template.region x)) / (n : ℝ) =
            ((n : ℝ) / concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
              ∏ x ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region x)) / (n : ℝ) := by
          rw [hPlEq, hPlErase_eq (fun x => concreteRhoCell n k (band3RegionResCell (r.template.region x)) / (n : ℝ))]
          have hEraseCon : (∏ x ∈ r.template.placedSlots.erase i, concreteRhoCell n k (band3RegionResCell (r.template.region x)) / (n : ℝ)) =
              ∏ x ∈ r.template.placedSlots.erase i, ((fun x => concreteRhoCell n k (band3RegionResCell (r.template.region x)) / (n : ℝ)) x) :=
            Finset.prod_congr (by ext x; erw [Finset.mem_erase]) fun _ _ => rfl
          rw [hEraseCon]
          have hMul1 : ((n : ℝ) / concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
              (concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) = 1 := by
            rw [div_mul_div_comm, mul_comm (n : ℝ), div_self (mul_ne_zero hρPos'.ne' hnPos.ne')]
          set P : ℝ := ∏ x ∈ r.template.placedSlots.erase i, concreteRhoCell n k (band3RegionResCell (r.template.region x)) / (n : ℝ)
          calc P = 1 * P := (one_mul P).symm
            _ = (((n : ℝ) / concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
                  (concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ))) * P := by rw [hMul1]
            _ = _ := by ring
        rw [hP2, hPlRho]; ring
      constructor
      · unfold conResVRef; dsimp only [p] at hGeoEq ⊢; rw [hGeoEq]
        calc ((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
                (∏ x ∈ r'.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r'.template.region x)) / (n : ℝ)) *
                (∏ x ∈ r'.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r'.template.region x)) (r'.template.sig x) *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region x)))
            = ((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
                ((∏ x ∈ r'.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r'.template.region x)) / (n : ℝ)) *
                 (∏ x ∈ r'.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r'.template.region x)) (r'.template.sig x) *
                   concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region x)))) := by ring
          _ = _ := by rw [hCore]; ring
      · rw [conResVScaleExact_eq_prod, conResVScaleExact_eq_prod]; dsimp only [p] at hGeoEq ⊢; rw [hGeoEq, hFlEq]
        calc (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
                (∏ x ∈ r'.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r'.template.region x)) / (n : ℝ)) *
                (∏ x ∈ r'.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r'.template.region x)) (r'.template.sig x) *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region x)))
            = (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
                ((∏ x ∈ r'.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r'.template.region x)) / (n : ℝ)) *
                 (∏ x ∈ r'.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r'.template.region x)) (r'.template.sig x) *
                   concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region x)))) := by ring
          _ = _ := by rw [hCore]; ring
    · -- Exact `conResWCrit` ratio:
      unfold conResWCrit conResPostGVVScaleExact conBeta0Prod; dsimp only
      change conBeta0Inv * (egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
          (∏ x ∈ (r'.template.placedSlots : Finset (Fin (2 * r.pathLen + 1))),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region x))) *
              (concreteRhoCell n k (band3RegionResCell (r.template.region x)) + 1)) *
          (∏ x ∈ (r'.freeOpenSlots : Finset (Fin (2 * r.pathLen + 1))),
            ∏ d ∈ Finset.univ.filter (fun d => r'.template.sig x d = true),
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d) *
                (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d + 1)) *
          conResVScale hn M_dir RB2 R_bdy hm D₀ r' k *
          (∏ x ∈ (r'.freeOpenSlots : Finset (Fin (2 * r.pathLen + 1))),
            ∏ d ∈ Finset.univ.filter (fun d => r'.template.sig x d = false),
              band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region x)).band1Band d))) =
        ((n : ℝ) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
          (((∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
                (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) *
            (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
              band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region i)).band1Band d))) /
            (localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
              (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1))) *
        (conBeta0Inv * (egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
          (∏ x ∈ r.template.placedSlots,
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region x))) *
              (concreteRhoCell n k (band3RegionResCell (r.template.region x)) + 1)) *
          (∏ x ∈ r.freeOpenSlots,
            ∏ d ∈ Finset.univ.filter (fun d => r.template.sig x d = true),
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d) *
                (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d + 1)) *
          conResVScale hn M_dir RB2 R_bdy hm D₀ r k *
          (∏ x ∈ r.freeOpenSlots,
            ∏ d ∈ Finset.univ.filter (fun d => r.template.sig x d = false),
              band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region x)).band1Band d))))
      rw [hVS, hOpEq]; erw [Finset.prod_insert hiNotOp, Finset.prod_insert hiNotOp]; rw [hSigAt]
      have hP2 : (∏ x ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r'.template.sig x d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d) *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d + 1)) =
          ∏ x ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig x d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d) *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d + 1) :=
        Finset.prod_congr rfl fun x hx => by rw [hSigNe x (fun h => hiNotOp (h ▸ hx))]
      have hP3 : (∏ x ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r'.template.sig x d = false),
            band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region x)).band1Band d)) =
          ∏ x ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig x d = false),
            band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region x)).band1Band d) :=
        Finset.prod_congr rfl fun x hx => by rw [hSigNe x (fun h => hiNotOp (h ▸ hx))]
      have hDenPos : 0 < localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1) :=
        mul_pos (localAmp_pos _ _ _) (by linarith [concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))])
      have hPlAmp : ∏ x ∈ (r'.template.placedSlots : Finset (Fin (2 * r.pathLen + 1))),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region x))) *
              (concreteRhoCell n k (band3RegionResCell (r.template.region x)) + 1) =
          (1 / (localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1))) *
          ∏ x ∈ r.template.placedSlots,
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region x))) *
              (concreteRhoCell n k (band3RegionResCell (r.template.region x)) + 1) := by
        rw [hPlEq, hPlErase_eq (fun x => localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region x))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region x)) + 1))]
        refine (Finset.prod_congr (by ext x; erw [Finset.mem_erase]) fun _ _ => rfl).trans ?_
        set D_i : ℝ := localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)
        set P : ℝ := ∏ x ∈ r.template.placedSlots.erase i,
          ((fun x => localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region x))) *
            (concreteRhoCell n k (band3RegionResCell (r.template.region x)) + 1)) x)
        have hDiv1 : (1 / D_i) * D_i = 1 := one_div_mul_cancel hDenPos.ne'
        calc P = 1 * P := (one_mul P).symm
          _ = ((1 / D_i) * D_i) * P := by rw [hDiv1]
          _ = _ := by ring
      rw [hP2, hP3, hPlAmp]
      have hCEq : concreteQSlCell hn M_dir RB2 k c = concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := rfl
      rw [hCEq]; ring

/-- Exact slot-set, `vRef`, `vScEx`, and `W_crit` ratios for the promotion child `conResDemoteSig r i d`. -/
lemma conResDemoteSig_props (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 R_bdy m_micro D₀ M : ℕ} (hn : 0 < n) (hm : 0 < m_micro)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (i : Fin (2 * r.pathLen + 1)) (hiOp : i ∈ r.freeOpenSlots)
    (d : PaperBand1DirIdx certScheduleBaseActual.R0) (hd : r.template.sig i d = true) (k : ℕ) :
    let p := certScheduleBaseActual
    let r'' := conResDemoteSig r i d
    let c := band3RegionResCell (r.template.region i)
    let β₀ := band1Beta0Step M_dir n k d.1 (c.band1Band d)
    let β₁ := concreteBeta1Cell M_dir n k c d
    (∀ x : Fin (2 * r''.pathLen + 1), x ∈ r''.template.placedSlots ↔
      Fin.cast (by dsimp only [r'', conResDemoteSig]; rw [r.withTemplate_pathLen]) x ∈ r.template.placedSlots) ∧
    (∀ x : Fin (2 * r''.pathLen + 1), x ∈ r''.freeOpenSlots ↔
      Fin.cast (by dsimp only [r'', conResDemoteSig]; rw [r.withTemplate_pathLen]) x ∈ r.freeOpenSlots) ∧
    conResVScale hn M_dir RB2 R_bdy hm D₀ r'' k = conResVScale hn M_dir RB2 R_bdy hm D₀ r k ∧
    (0 < β₁ →
      conResVRef hn M_dir RB2 R_bdy hm D₀ r'' k = (β₀ / β₁) * conResVRef hn M_dir RB2 R_bdy hm D₀ r k ∧
      conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r'' k = (β₀ / β₁) * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r k) ∧
    conResWCrit q hn M_dir RB2 R_bdy hm D₀ r'' k ≤ conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k := by
  cases r
  case' tier0 v z T => let r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M := .tier0 v z T
  case' tier1 L₁ z T => let r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M := .tier1 L₁ z T
  case' tier2 L₁ L₂ T => let r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M := .tier2 L₁ L₂ T
  all_goals
    intro p r'' c β₀ β₁
    have hGeoEq : conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r'' =
        conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r := rfl
    have hFlEq : conResGeoFloor r'' = conResGeoFloor r := rfl
    have hSigNe : ∀ (x : Fin (2 * r.pathLen + 1)), x ≠ i → r''.template.sig x = r.template.sig x :=
      fun x hx => Function.update_of_ne hx _ _
    have hSigAt : r''.template.sig i = Function.update (r.template.sig i) d false := Function.update_self i _ _
    have hVS : conResVScale hn M_dir RB2 R_bdy hm D₀ r'' k = conResVScale hn M_dir RB2 R_bdy hm D₀ r k := rfl
    have hBeta0Le1 : β₀ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _))
    have hBeta0Pos : 0 < β₀ := Real.exp_pos _
    have hBeta1NN : 0 ≤ β₁ := by unfold β₁ concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
    refine ⟨fun x => by change x ∈ r.template.placedSlots ↔ x ∈ r.template.placedSlots; exact Iff.rfl, fun x => by change x ∈ r.freeOpenSlots ↔ x ∈ r.freeOpenSlots; exact Iff.rfl, hVS, ?_, ?_⟩
    · intro hβ1Pos
      have hSigRatio : band1SigProbStep M_dir n k c (r''.template.sig i) = (β₀ / β₁) * band1SigProbStep M_dir n k c (r.template.sig i) := by
        rw [hSigAt]; unfold band1SigProbStep band1SigProbStepGen
        conv_lhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d)]
        conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d)]
        rw [Function.update_self, if_neg Bool.false_ne_true, if_pos hd]
        have hRest : ∀ e ∈ Finset.univ.erase d,
              (if Function.update (r.template.sig i) d false e = true then concreteBeta1Cell M_dir n k c e
               else band1Beta0Step M_dir n k e.1 (c.band1Band e)) =
              (if r.template.sig i e = true then concreteBeta1Cell M_dir n k c e
               else band1Beta0Step M_dir n k e.1 (c.band1Band e)) :=
          fun e he => by rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
        change β₀ * (∏ e ∈ Finset.univ.erase d,
            if Function.update (r.template.sig i) d false e = true then concreteBeta1Cell M_dir n k c e
            else band1Beta0Step M_dir n k e.1 (c.band1Band e)) =
          (β₀ / β₁) * (β₁ * (∏ e ∈ Finset.univ.erase d,
            if r.template.sig i e = true then concreteBeta1Cell M_dir n k c e
            else band1Beta0Step M_dir n k e.1 (c.band1Band e)))
        rw [Finset.prod_congr rfl hRest]; field_simp [hβ1Pos.ne'] <;> ring
      have hOpRatio : (∏ x ∈ r''.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r''.template.region x)) (r''.template.sig x) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r''.template.region x))) =
          (β₀ / β₁) * ∏ x ∈ r.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r.template.region x)) (r.template.sig x) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region x)) := by
        change (∏ x ∈ (r.freeOpenSlots : Finset (Fin (2 * r.pathLen + 1))),
            band1SigProbStep M_dir n k (band3RegionResCell (r.template.region x)) (r''.template.sig x) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region x))) = _
        conv_lhs => rw [← Finset.mul_prod_erase r.freeOpenSlots _ hiOp]
        conv_rhs => rw [← Finset.mul_prod_erase r.freeOpenSlots _ hiOp]
        rw [hSigRatio]
        have hRest : (∏ x ∈ (r.freeOpenSlots.erase i : Finset (Fin (2 * r.pathLen + 1))),
              band1SigProbStep M_dir n k (band3RegionResCell (r.template.region x)) (r''.template.sig x) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region x))) =
            ∏ x ∈ (r.freeOpenSlots.erase i : Finset (Fin (2 * r.pathLen + 1))),
              band1SigProbStep M_dir n k (band3RegionResCell (r.template.region x)) (r.template.sig x) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region x)) :=
          Finset.prod_congr rfl fun x hx => by rw [hSigNe x (Finset.ne_of_mem_erase hx)]
        rw [hRest]; ring
      have hPlCon : (∏ x ∈ r''.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r''.template.region x)) / (n : ℝ)) =
          ∏ x ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region x)) / (n : ℝ) := rfl
      constructor
      · unfold conResVRef
        change ((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
            (∏ x ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region x)) / (n : ℝ)) *
            (∏ x ∈ r''.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r''.template.region x)) (r''.template.sig x) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r''.template.region x))) =
          (β₀ / β₁) * (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
            (∏ x ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region x)) / (n : ℝ)) *
            (∏ x ∈ r.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r.template.region x)) (r.template.sig x) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region x))))
        rw [hOpRatio]; ring
      · rw [conResVScaleExact_eq_prod, conResVScaleExact_eq_prod]
        change (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
            (∏ x ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region x)) / (n : ℝ)) *
            (∏ x ∈ r''.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r''.template.region x)) (r''.template.sig x) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r''.template.region x))) =
          (β₀ / β₁) * ((((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
            (∏ x ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region x)) / (n : ℝ)) *
            (∏ x ∈ r.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r.template.region x)) (r.template.sig x) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region x))))
        rw [hOpRatio]; ring
    · -- `conResWCrit r'' k ≤ conResWCrit r k` (ratio = `β₀ / (localAmp(β₁) * (β₁ + 1)) ≤ 1`)!
      unfold conResWCrit conResPostGVVScaleExact conBeta0Prod; dsimp only
      change conBeta0Inv * (egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
          (∏ x ∈ (r.template.placedSlots : Finset (Fin (2 * r.pathLen + 1))),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region x))) *
              (concreteRhoCell n k (band3RegionResCell (r.template.region x)) + 1)) *
          (∏ x ∈ (r.freeOpenSlots : Finset (Fin (2 * r.pathLen + 1))),
            ∏ e ∈ Finset.univ.filter (fun e => r''.template.sig x e = true),
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) e) *
                (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) e + 1)) *
          conResVScale hn M_dir RB2 R_bdy hm D₀ r k *
          (∏ x ∈ (r.freeOpenSlots : Finset (Fin (2 * r.pathLen + 1))),
            ∏ e ∈ Finset.univ.filter (fun e => r''.template.sig x e = false),
              band1Beta0Step M_dir n k e.1 ((band3RegionResCell (r.template.region x)).band1Band e))) ≤
        conBeta0Inv * (egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
          (∏ x ∈ (r.template.placedSlots : Finset (Fin (2 * r.pathLen + 1))),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region x))) *
              (concreteRhoCell n k (band3RegionResCell (r.template.region x)) + 1)) *
          (∏ x ∈ (r.freeOpenSlots : Finset (Fin (2 * r.pathLen + 1))),
            ∏ e ∈ Finset.univ.filter (fun e => r.template.sig x e = true),
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) e) *
                (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) e + 1)) *
          conResVScale hn M_dir RB2 R_bdy hm D₀ r k *
          (∏ x ∈ (r.freeOpenSlots : Finset (Fin (2 * r.pathLen + 1))),
            ∏ e ∈ Finset.univ.filter (fun e => r.template.sig x e = false),
              band1Beta0Step M_dir n k e.1 ((band3RegionResCell (r.template.region x)).band1Band e)))
      have hT1 : Finset.univ.filter (fun e : PaperBand1DirIdx p.R0 => r''.template.sig i e = true) =
          (Finset.univ.filter (fun e : PaperBand1DirIdx p.R0 => r.template.sig i e = true)).erase d := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hSigAt]
        by_cases hEd : e = d
        · subst hEd; simp [Function.update_self]
        · simp [hEd, Function.update_of_ne hEd]
      have hF1 : Finset.univ.filter (fun e : PaperBand1DirIdx p.R0 => r''.template.sig i e = false) =
          insert d (Finset.univ.filter (fun e : PaperBand1DirIdx p.R0 => r.template.sig i e = false)) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hSigAt]
        by_cases hEd : e = d
        · subst hEd; simp [Function.update_self]
        · simp [hEd, Function.update_of_ne hEd]
      have hdMemT : d ∈ Finset.univ.filter (fun e : PaperBand1DirIdx p.R0 => r.template.sig i e = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
      have hdNotF : d ∉ Finset.univ.filter (fun e : PaperBand1DirIdx p.R0 => r.template.sig i e = false) := fun h => by
        have h1 := (mem_filter_mp_any _ h).2; rw [hd] at h1; cases h1
      have hOp1Eq : (∏ x ∈ (r.freeOpenSlots : Finset (Fin (2 * r.pathLen + 1))),
            ∏ e ∈ Finset.univ.filter (fun e => r''.template.sig x e = true),
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) e) *
                (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) e + 1)) *
          (localAmp (conK1Post q) (Real.log (n : ℝ)) β₁ * (β₁ + 1)) =
          ∏ x ∈ (r.freeOpenSlots : Finset (Fin (2 * r.pathLen + 1))),
            ∏ e ∈ Finset.univ.filter (fun e => r.template.sig x e = true),
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) e) *
                (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) e + 1) := by
        conv_lhs => rw [← Finset.mul_prod_erase r.freeOpenSlots _ hiOp]
        conv_rhs => rw [← Finset.mul_prod_erase r.freeOpenSlots _ hiOp]
        have hR : (∏ x ∈ (r.freeOpenSlots.erase i : Finset (Fin (2 * r.pathLen + 1))),
              ∏ e ∈ Finset.univ.filter (fun e => r''.template.sig x e = true),
                localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) e) *
                  (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) e + 1)) =
            ∏ x ∈ (r.freeOpenSlots.erase i : Finset (Fin (2 * r.pathLen + 1))),
              ∏ e ∈ Finset.univ.filter (fun e => r.template.sig x e = true),
                localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) e) *
                  (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) e + 1) :=
          Finset.prod_congr rfl fun x hx => by rw [hSigNe x (Finset.ne_of_mem_erase hx)]
        rw [hR, hT1]
        have hMul := Finset.mul_prod_erase (Finset.univ.filter fun e => r.template.sig i e = true)
          (fun e => localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k c e) *
            (concreteBeta1Cell M_dir n k c e + 1)) hdMemT
        dsimp only [c, β₁] at hMul ⊢; rw [← hMul]; ring
      have hOp0Eq : (∏ x ∈ (r.freeOpenSlots : Finset (Fin (2 * r.pathLen + 1))),
            ∏ e ∈ Finset.univ.filter (fun e => r''.template.sig x e = false),
              band1Beta0Step M_dir n k e.1 ((band3RegionResCell (r.template.region x)).band1Band e)) =
          β₀ * (∏ x ∈ (r.freeOpenSlots : Finset (Fin (2 * r.pathLen + 1))),
            ∏ e ∈ Finset.univ.filter (fun e => r.template.sig x e = false),
              band1Beta0Step M_dir n k e.1 ((band3RegionResCell (r.template.region x)).band1Band e)) := by
        conv_lhs => rw [← Finset.mul_prod_erase r.freeOpenSlots _ hiOp]
        conv_rhs => rw [← Finset.mul_prod_erase r.freeOpenSlots _ hiOp]
        have hR : (∏ x ∈ (r.freeOpenSlots.erase i : Finset (Fin (2 * r.pathLen + 1))),
              ∏ e ∈ Finset.univ.filter (fun e => r''.template.sig x e = false),
                band1Beta0Step M_dir n k e.1 ((band3RegionResCell (r.template.region x)).band1Band e)) =
            ∏ x ∈ (r.freeOpenSlots.erase i : Finset (Fin (2 * r.pathLen + 1))),
              ∏ e ∈ Finset.univ.filter (fun e => r.template.sig x e = false),
                band1Beta0Step M_dir n k e.1 ((band3RegionResCell (r.template.region x)).band1Band e) :=
          Finset.prod_congr rfl fun x hx => by rw [hSigNe x (Finset.ne_of_mem_erase hx)]
        rw [hR, hF1, Finset.prod_insert hdNotF]; dsimp only [c, β₀]; ring
      have hAmpGe1 : 1 ≤ localAmp (conK1Post q) (Real.log (n : ℝ)) β₁ := by
        unfold localAmp; exact Real.one_le_exp (by
          have hK := (conK1Post_pos q).le
          have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
          have hMin0 : 0 ≤ min β₁ (1 / Real.log (n : ℝ)) := le_min hBeta1NN (by positivity)
          exact mul_nonneg (mul_nonneg hK hLog0) hMin0)
      have hRatioLe1 : β₀ ≤ localAmp (conK1Post q) (Real.log (n : ℝ)) β₁ * (β₁ + 1) := by nlinarith
      have hDenPos : 0 < localAmp (conK1Post q) (Real.log (n : ℝ)) β₁ * (β₁ + 1) := by nlinarith
      have hDivLe1 : β₀ / (localAmp (conK1Post q) (Real.log (n : ℝ)) β₁ * (β₁ + 1)) ≤ 1 :=
        (div_le_one hDenPos).mpr hRatioLe1
      rw [hOp0Eq]
      have hRewrite : (∏ x ∈ (r.freeOpenSlots : Finset (Fin (2 * r.pathLen + 1))),
            ∏ e ∈ Finset.univ.filter (fun e => r''.template.sig x e = true),
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) e) *
                (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) e + 1)) =
          (∏ x ∈ (r.freeOpenSlots : Finset (Fin (2 * r.pathLen + 1))),
            ∏ e ∈ Finset.univ.filter (fun e => r.template.sig x e = true),
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) e) *
                (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) e + 1)) /
          (localAmp (conK1Post q) (Real.log (n : ℝ)) β₁ * (β₁ + 1)) := by
        rw [eq_div_iff hDenPos.ne']; exact hOp1Eq
      rw [hRewrite]
      have hRHSNN : 0 ≤ conBeta0Inv * (egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
          (∏ x ∈ r.template.placedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region x))) *
            (concreteRhoCell n k (band3RegionResCell (r.template.region x)) + 1)) *
          (∏ x ∈ r.freeOpenSlots, ∏ e ∈ Finset.univ.filter (fun e => r.template.sig x e = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) e) *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) e + 1)) *
          conResVScale hn M_dir RB2 R_bdy hm D₀ r k *
          (∏ x ∈ r.freeOpenSlots, ∏ e ∈ Finset.univ.filter (fun e => r.template.sig x e = false),
            band1Beta0Step M_dir n k e.1 ((band3RegionResCell (r.template.region x)).band1Band e))) := by
        have hVS0 : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k := by
          unfold conResVScale
          have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
          have hFl0 : 0 ≤ conResGeoFloor r := by unfold conResGeoFloor; dsimp only [r]; positivity
          exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card])
            (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        exact mul_nonneg conBeta0Inv_pos.le (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (egloEClock_pos p n k).le (Real.rpow_nonneg (by unfold egloL; exact Real.sqrt_nonneg _) _))
          (Real.exp_pos _).le)
          (Finset.prod_nonneg fun x _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region x))])))
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le
            (add_nonneg (by unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le) zero_le_one)))
          hVS0) (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
      have hMul := mul_le_mul_of_nonneg_right hDivLe1 hRHSNN
      rw [one_mul] at hMul
      calc _ = (β₀ / (localAmp (conK1Post q) (Real.log (n : ℝ)) β₁ * (β₁ + 1))) * _ := by ring
        _ ≤ _ := hMul

/-- State-level unified tracking hypothesis at length `M` (`sgn = true` one-sided upper for `E_con^+`,
    `sgn = false` two-sided for `E_con`): every non-retired `r` at length `M` satisfies the post-activation
    barrier bound `conResBarrierExact`! -/
def ConTrackAt (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ M : ℕ) (hm : 0 < m_micro)
    (twoSided : Bool) (k : ℕ)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : Prop :=
  ∀ r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M,
    (twoSided = true → 3 * certScheduleBaseActual.Maux + 4 ≤ r.pathLen) →
    ¬ conResRetired r k st →
    if twoSided then
      |conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r st -
        conResVRef hn M_dir RB2 R_bdy hm D₀ r k| ≤
        conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r k
    else
      conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r st -
        conResVRef hn M_dir RB2 R_bdy hm D₀ r k ≤
        conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r k

/-! #### 4b. Self-Geometric-Blocking Pinning for `M = p.Mstk` (`card_conBase_selfGeomBlocked_le`) -/

set_option maxHeartbeats 1200000 in
/-- Helper 1 for `card_conBase_sameTrip_placed_le`: single triple containing a placed point `p₀ ∈ st.placed` from fixed `a₀ ∉ st.placed`. -/
private theorem card_sameTrip_single_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    ∀ (a₀ : Fin n × Fin n), a₀ ∉ st.placed →
      ∀ (reg_w reg_b : Band3RegionRes p.R0 M_dir m_micro D₀),
      paperRefinedCellIsLive p.R0 (band3RegionResCell reg_w) →
      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg_w) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell reg_b) →
      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg_b) →
      (((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a₀ ∧ pr.2 ≠ a₀ ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a₀, pr.2) ∧
          pr.1 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg_w ∧
          pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg_b ∧
          ∃ p₀ ∈ st.placed, Collinear (Process.toZ p₀) (Process.toZ a₀) (Process.toZ pr.2)).card : ℝ) ≤
        (64 * (K_ref : ℝ) * C_stk1) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg_w) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg_b) := by
  intro hn p K_ref
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hTripPlaced : ∀ (a₀ : Fin n × Fin n), a₀ ∉ st.placed →
      ∀ (reg_w reg_b : Band3RegionRes p.R0 M_dir m_micro D₀),
      paperRefinedCellIsLive p.R0 (band3RegionResCell reg_w) →
      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg_w) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell reg_b) →
      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg_b) →
      (((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a₀ ∧ pr.2 ≠ a₀ ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a₀, pr.2) ∧
          pr.1 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg_w ∧
          pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg_b ∧
          ∃ p₀ ∈ st.placed, Collinear (Process.toZ p₀) (Process.toZ a₀) (Process.toZ pr.2)).card : ℝ) ≤
        (64 * (K_ref : ℝ) * C_stk1) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg_w) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg_b) := fun a₀ ha0 reg_w reg_b hLw hEw hLb hEb => by
    let Q := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
      pr.1 ≠ a₀ ∧ pr.2 ≠ a₀ ∧ pr.1 ≠ pr.2 ∧
      Collinear (Process.toZ a₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
      RB2 < bdyLineHeight (a₀, pr.2) ∧
      pr.1 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg_w ∧
      pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg_b ∧
      ∃ p₀ ∈ st.placed, Collinear (Process.toZ p₀) (Process.toZ a₀) (Process.toZ pr.2)
    let PW := (paperRefinedCellFinset p.R0 M_dir).biUnion fun c₁ =>
      (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pw =>
        pw.1 ≠ a₀ ∧ pw.2 ≠ a₀ ∧ pw.1 ≠ pw.2 ∧
        Collinear (Process.toZ a₀) (Process.toZ pw.1) (Process.toZ pw.2) ∧
        RB2 < bdyLineHeight (a₀, pw.2) ∧
        pw.1 ∈ st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁ ∧
        pw.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg_w
    have hSub : Q ⊆ PW.biUnion fun pw =>
        (st.openSet ∩ primLinePts a₀ pw.2 ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg_b).image (fun b => (pw.2, b)) := by
      intro ⟨w, b⟩ hwb
      rcases (Finset.mem_filter.mp hwb).2 with ⟨hwa, hba, hwbNe, hCol, hB3, hwIn, hbIn, p₀, hpPl, hColP⟩
      have hpNeW : p₀ ≠ w := fun h => Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp hwIn).1 (h ▸ hpPl)
      have hpNeA : p₀ ≠ a₀ := fun h => ha0 (h ▸ hpPl)
      have hColAWP : Collinear (Process.toZ a₀) (Process.toZ p₀) (Process.toZ w) :=
        collinear_trans_of_ne (fun h => hba (toZ_injective h).symm)
          (collinear_symm_123 hColP).2.2.2.1 (collinear_symm_123 hCol).2.1
      have hB3W : RB2 < bdyLineHeight (a₀, w) := by
        rw [bdyLineHeight_eq_of_collinear_ne hwa.symm hba.symm hCol]; exact hB3
      let c₁ := paperRefinedCellOfPt hn p.R0 M_dir p₀
      have hc1Mem : c₁ ∈ paperRefinedCellFinset p.R0 M_dir := paperRefinedCellOfPt_mem_finset hn p.R0 M_dir p₀
      have hpCell : p₀ ∈ paperRefinedCellPts hn p.R0 M_dir c₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨(p₀, w), Finset.mem_biUnion.mpr ⟨c₁, hc1Mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hpNeA, hwa, hpNeW, hColAWP, hB3W, Finset.mem_inter.mpr ⟨hpPl, hpCell⟩, hwIn⟩⟩,
        Finset.mem_image.mpr ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hbIn).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩⟩, (Finset.mem_inter.mp hbIn).2⟩, rfl⟩⟩
    have hFib : ∀ pw ∈ PW,
        (((st.openSet ∩ primLinePts a₀ pw.2 ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg_b).image (fun b => (pw.2, b))).card : ℝ) ≤
        64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg_b) := fun pw hpw => by
      rcases Finset.mem_biUnion.mp hpw with ⟨_, _, hpwF⟩
      rcases (Finset.mem_filter.mp hpwF).2 with ⟨_, hwa, _, _, hB3W, _, _⟩
      have hO := (open_primLinePts_inter_region_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
        hwa.symm hB3W reg_b hLb hEb).1
      split_ifs at hO
      · have hDiv : (n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ)) ≤ (n : ℝ) / (RB2 : ℝ) :=
          div_le_div_of_nonneg_left hnPos.le hRB2Pos (by exact_mod_cast Nat.le_mul_of_pos_left RB2 hm)
        exact le_trans (by exact_mod_cast Finset.card_image_le)
          (le_trans hO (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDiv (by norm_num)) (Real.exp_pos _).le))
      · exact le_trans (by exact_mod_cast Finset.card_image_le) hO
    have hPWCard : (PW.card : ℝ) ≤ (K_ref : ℝ) * (C_stk1 * ((n : ℝ) * Real.log (n : ℝ)) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg_w)) := by
      have hU : (PW.card : ℝ) ≤ ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          (((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pw =>
            pw.1 ≠ a₀ ∧ pw.2 ≠ a₀ ∧ pw.1 ≠ pw.2 ∧
            Collinear (Process.toZ a₀) (Process.toZ pw.1) (Process.toZ pw.2) ∧
            RB2 < bdyLineHeight (a₀, pw.2) ∧
            pw.1 ∈ st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁ ∧
            pw.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg_w).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      refine le_trans hU (le_trans (Finset.sum_le_sum fun c₁ hc₁ => ?_) (by rw [Finset.sum_const, nsmul_eq_mul]))
      have hB := hStk1.2 a₀ ha0 c₁ hc₁ reg_w hLw hEw
      have hSubC : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pw =>
            pw.1 ≠ a₀ ∧ pw.2 ≠ a₀ ∧ pw.1 ≠ pw.2 ∧
            Collinear (Process.toZ a₀) (Process.toZ pw.1) (Process.toZ pw.2) ∧
            RB2 < bdyLineHeight (a₀, pw.2) ∧
            pw.1 ∈ st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁ ∧
            pw.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg_w).card ≤
          band3CollinearPairs RB2 a₀ (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁)
            (st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg_w) := by
        unfold band3CollinearPairs
        refine Finset.card_le_card fun pw hpw => ?_
        rcases (Finset.mem_filter.mp hpw).2 with ⟨h1, h2, h3, hCol, hB3, hp1, hp2⟩
        have hB3P : RB2 < bdyLineHeight (a₀, pw.1) := by
          rw [bdyLineHeight_eq_of_collinear_ne h1.symm h2.symm hCol]; exact hB3
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, h1.symm, h2.symm, h3, hCol, hB3P⟩
      have hCast : ((_ : ℕ) : ℝ) ≤ C_stk1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg_w) := le_trans (by exact_mod_cast hSubC) hB
      have hSimp : C_stk1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg_w) =
          C_stk1 * ((n : ℝ) * Real.log (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg_w) := by
        field_simp [hnPos.ne'] <;> ring
      linarith
    have hSumQ : (Q.card : ℝ) ≤ ∑ pw ∈ PW,
        (((st.openSet ∩ primLinePts a₀ pw.2 ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg_b).image (fun b => (pw.2, b))).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    calc (Q.card : ℝ)
        ≤ ∑ _pw ∈ PW, 64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg_b) :=
          le_trans hSumQ (Finset.sum_le_sum hFib)
      _ = (PW.card : ℝ) * (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg_b)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((K_ref : ℝ) * (C_stk1 * ((n : ℝ) * Real.log (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg_w))) *
            (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg_b)) :=
          mul_le_mul_of_nonneg_right hPWCard (mul_nonneg (by positivity) (Real.exp_pos _).le)
      _ = _ := by ring
  exact hTripPlaced

private def ConResBdyLive {n R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) : Prop :=
  match r with
  | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
  | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
  | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2

private noncomputable def bdy2Factor {n R0 M_dir m_micro D₀ M : ℕ} (n_ : ℕ)
    (r : ConResIdx n R0 M_dir m_micro D₀ M) : ℝ :=
  match r with
  | .tier0 _ _ _ => 1
  | .tier1 _ _ _ => 1
  | .tier2 _ L₂ _ => 2 * (n_ : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)

set_option maxHeartbeats 4800000 in
/-- Helper 2 for `card_conBase_sameTrip_placed_le`: left-half bound (`p.Maux ≤ r'.pathLen - 1 - j'.1`). -/
private theorem card_conBase_sameTrip_placed_leftHalf_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hConAll : ∀ M' : ℕ, certScheduleBaseActual.Maux ≤ M' → M' ≤ certScheduleBaseActual.Mstk →
      ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M' hm C_con k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let C_w : ℝ := max 64 C_stk1
    let C_same : ℝ := (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
    ∀ (r' : ConResIdx n p.R0 M_dir m_micro D₀ M),
      (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r').Nonempty →
      ConResBdyLive r' st →
      ∀ (P' : Finset (Fin r'.pathLen)) (j' : Fin r'.pathLen),
      j' ∉ P' → p.Maux ≤ r'.pathLen - 1 - j'.1 →
      (∀ i ∈ conFreeSlots r' ∅, ¬ (∃ j ∈ P', i = midSlot j) →
        paperRefinedCellIsLive p.R0 (band3RegionResCell (r'.template.region i)) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r'.template.region i))) →
      (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r').filter fun f =>
          (∀ i ∈ conFreeSlots r' ∅, IsSlotActiveAt st P' i (f i)) ∧
          ∃ p₀ ∈ st.placed, Collinear (Process.toZ p₀) (Process.toZ (f (spineSlot j'.castSucc)))
            (Process.toZ (f (spineSlot j'.succ)))).card : ℝ) ≤
        (16384 * (K_ref : ℝ) * C_stk1 * C_same * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * conResGeoFloor r' *
          ∏ i ∈ conFreeSlots r' ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r'.pathLen P' r'.template.region i := by
    intro hn p D K_ref C_w C_same
    have hM60 : 60 ≤ p.Maux := p.Maux_ge_60
    have hMstkEq : p.Mstk = 3 * p.Maux + 6 := rfl
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
    have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
    have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
    have hCsame0 : 0 ≤ C_same := by dsimp [C_same]; positivity
    have hTripPlaced := card_sameTrip_single_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy
    dsimp only at hTripPlaced
    intro r' hNE' hBL' P' j' hj'NP hSufGe hLive'
    have hVal' := conResGeo_nonempty_validBdy hn hm r' hNE'
    have hMaux60 : 60 ≤ p.Maux := p.Maux_ge_60
    let m' := r'.pathLen
    have hm'Eq : m' = r'.pathLen := rfl
    have hm'Le : m' ≤ p.Mstk := by change r'.pathLen ≤ p.Mstk; cases r' <;> dsimp [ConResIdx.pathLen, p] <;> omega
    let mSuf := m' - 1 - j'.1
    have hmSufEq : mSuf = m' - 1 - j'.1 := rfl
    have hmSufLo : p.Maux ≤ mSuf := hSufGe
    have hm'61 : 61 ≤ m' := by have hj'2 : j'.1 < m' := j'.2; omega
    have hmSufHi : mSuf + 1 ≤ p.Mstk := by
      have h1 : mSuf = r'.pathLen - 1 - j'.1 := rfl
      cases r' <;> (dsimp only [ConResIdx.pathLen, p] at h1 ⊢; omega)
    set G := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r').filter fun f =>
      (∀ i ∈ conFreeSlots r' ∅, IsSlotActiveAt st P' i (f i)) ∧
      ∃ p₀ ∈ st.placed, Collinear (Process.toZ p₀) (Process.toZ (f (spineSlot j'.castSucc)))
        (Process.toZ (f (spineSlot j'.succ)))
    -- Suffix bound from fixed `x ∉ st.placed` to right boundary (`z` for tier0/tier1, `L₂` for tier2) via `hConAll`!
    let P_suf : Finset (Fin mSuf) := Finset.univ.filter fun t => (⟨t.1 + j'.1 + 1, by omega⟩ : Fin m') ∈ P'
    let reg_suf : Fin (2 * mSuf + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ :=
      fun i => r'.template.region ⟨i.1 + 2 * j'.1 + 2, by have := i.2; omega⟩
    let sufOf : (Fin (2 * m' + 1) → Fin n × Fin n) → (Fin (2 * mSuf + 1) → Fin n × Fin n) :=
      fun f i => f ⟨i.1 + 2 * j'.1 + 2, by have := i.2; omega⟩
    let S_suf_r' : Finset (Fin (2 * mSuf + 1)) :=
      (Finset.univ : Finset (Fin (2 * mSuf + 1))).filter (fun i =>
        i.1 ≠ 0 ∧ (match r' with | .tier2 _ _ _ => True | _ => i.1 ≠ 2 * mSuf))
    let S_all_r' : Finset (Fin (2 * m' + 1)) :=
      (Finset.univ : Finset (Fin (2 * m' + 1))).filter (fun i =>
        i.1 ≠ 0 ∧ (match r' with | .tier2 _ _ _ => True | _ => i.1 ≠ 2 * m'))
    have hSufBound : ∀ (x : Fin n × Fin n), x ∉ st.placed →
        (((G.image sufOf).filter (fun h => h (spineSlot (0 : Fin (mSuf + 1))) = x)).card : ℝ) ≤
          C_same * (bdy2Factor n r' * 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2))) *
          ∏ i ∈ S_suf_r',
            slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i := fun x hxNP => by
      -- Sum `ConTierBoundAt` over all Band-1 signatures `σ : Fin (2 * mSuf + 1) → Band1StateSig p.R0`!
      set Hx := (G.image sufOf).filter fun h => h (spineSlot (0 : Fin (mSuf + 1))) = x
      cases r' with
      | tier0 v z T | tier1 L₁ z T =>
        dsimp only [ConResIdx.pathLen] at hm'Eq hLive'
        dsimp only [ConResBdyLive] at hBL'
        have hSub : ∀ h ∈ Hx, ∃ σ : Fin (2 * mSuf + 1) → Band1StateSig p.R0,
            let T_s : Band3PathTemplateRes p.R0 M_dir m_micro D₀ mSuf :=
              { midPlaced := fun t => decide (t ∈ P_suf), region := reg_suf, sig := σ }
            let r_s : ConResIdx n p.R0 M_dir m_micro D₀ mSuf := ConResIdx.tier0 x z T_s
            h ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s ∧
            IsBand3StateValidRes r_s.template r_s.isPinnedSlot st h := fun h hh => by
          rcases Finset.mem_filter.mp hh with ⟨hhIm, hh0⟩
          rcases Finset.mem_image.mp hhIm with ⟨f, hf, rfl⟩
          rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hBdy, hReg, hR0P, hTrip, hDist⟩
          have hj'2 : j'.1 < m' := j'.2
          dsimp only [ConResIdx.pathLen] at hInj hBdy hReg hR0P hTrip hDist hfAct ⊢
          refine ⟨fun i => siteStateSig st (sufOf f i), ?_, ?_, ?_⟩
          · unfold conResGeo; dsimp only [ConResIdx.pathLen]
            exact mem_filter_mpr_any _ ⟨Finset.mem_univ _,
            fun i₁ i₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [sufOf] at this; omega),
            ⟨fun hEq => by
              have hEnd : sufOf f (spineSlot (Fin.last mSuf)) = z := by
                have := (by first | exact hBdy.2.2 | exact hBdy.2.2.1 : f (spineSlot (Fin.last m')) = z)
                dsimp [sufOf]; convert this using 2; exact Fin.ext (by dsimp [spineSlot]; omega)
              have := congrArg Fin.val (hInj (hh0.trans (hEq.trans hEnd.symm))); dsimp [sufOf, spineSlot] at this; omega,
             hh0, by
              have := (by first | exact hBdy.2.2 | exact hBdy.2.2.1 : f (spineSlot (Fin.last m')) = z)
              dsimp [sufOf]; convert this using 2; exact Fin.ext (by dsimp [spineSlot]; omega)⟩,
            fun i hNP => hReg ⟨i.1 + 2 * j'.1 + 2, by have := i.2; omega⟩ (by simp [ConResIdx.isPinnedSlot] at hNP ⊢; omega),
            fun i₁ i₂ hne hNP => hR0P ⟨i₁.1 + 2 * j'.1 + 2, by have := i₁.2; omega⟩ ⟨i₂.1 + 2 * j'.1 + 2, by have := i₂.2; omega⟩
              (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              (by simp [ConResIdx.isPinnedSlot] at hNP ⊢; omega),
            fun t => by
              have hT := hTrip ⟨t.1 + j'.1 + 1, by have := t.2; omega⟩
              have e1 : (⟨(spineSlot t.castSucc).1 + 2 * j'.1 + 2, by have := (spineSlot t.castSucc).2; omega⟩ : Fin (2 * m' + 1)) =
                  spineSlot (⟨t.1 + j'.1 + 1, by have := t.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [spineSlot]; omega)
              have e2 : (⟨(midSlot t).1 + 2 * j'.1 + 2, by have := (midSlot t).2; omega⟩ : Fin (2 * m' + 1)) =
                  midSlot ⟨t.1 + j'.1 + 1, by have := t.2; omega⟩ := Fin.ext (by dsimp [midSlot]; omega)
              have e3 : (⟨(spineSlot t.succ).1 + 2 * j'.1 + 2, by have := (spineSlot t.succ).2; omega⟩ : Fin (2 * m' + 1)) =
                  spineSlot (⟨t.1 + j'.1 + 1, by have := t.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [spineSlot]; omega)
              dsimp only [sufOf]; rw [e1, e2, e3]; exact hT,
            fun t₁ t₂ hne => by
              have hD := hDist ⟨t₁.1 + j'.1 + 1, by have := t₁.2; omega⟩ ⟨t₂.1 + j'.1 + 1, by have := t₂.2; omega⟩
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              have e1 : (⟨(spineSlot t₁.castSucc).1 + 2 * j'.1 + 2, by have := (spineSlot t₁.castSucc).2; omega⟩ : Fin (2 * m' + 1)) =
                  spineSlot (⟨t₁.1 + j'.1 + 1, by have := t₁.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [spineSlot]; omega)
              have e2 : (⟨(spineSlot t₁.succ).1 + 2 * j'.1 + 2, by have := (spineSlot t₁.succ).2; omega⟩ : Fin (2 * m' + 1)) =
                  spineSlot (⟨t₁.1 + j'.1 + 1, by have := t₁.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [spineSlot]; omega)
              have e3 : (⟨(spineSlot t₂.castSucc).1 + 2 * j'.1 + 2, by have := (spineSlot t₂.castSucc).2; omega⟩ : Fin (2 * m' + 1)) =
                  spineSlot (⟨t₂.1 + j'.1 + 1, by have := t₂.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [spineSlot]; omega)
              have e4 : (⟨(spineSlot t₂.succ).1 + 2 * j'.1 + 2, by have := (spineSlot t₂.succ).2; omega⟩ : Fin (2 * m' + 1)) =
                  spineSlot (⟨t₂.1 + j'.1 + 1, by have := t₂.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [spineSlot]; omega)
              dsimp only [sufOf]; rw [e1, e2, e3, e4]; exact hD⟩
          · intro i hNP hPl
            have hA := hfAct ⟨i.1 + 2 * j'.1 + 2, by have := i.2; omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
              by simp [ConResIdx.isPinnedSlot] at hNP ⊢; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            unfold Band3PathTemplateRes.isPlaced at hPl
            split_ifs at hPl with hOdd
            · have htMem : (⟨i.1 / 2 + j'.1 + 1, by have := i.2; omega⟩ : Fin m') ∈ P' :=
                (Finset.mem_filter.mp (((fun {P : Prop} (inst : Decidable P) (h : @decide P inst = true) => @of_decide_eq_true P inst h) _ hPl))).2
              unfold IsSlotActiveAt at hA
              rwa [if_pos ⟨⟨i.1 / 2 + j'.1 + 1, by have := i.2; omega⟩, htMem, Fin.ext (by dsimp [midSlot]; omega)⟩] at hA
          · intro i hNP hOp
            have hA := hfAct ⟨i.1 + 2 * j'.1 + 2, by have := i.2; omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
              by simp [ConResIdx.isPinnedSlot] at hNP ⊢; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            refine ⟨?_, rfl⟩
            unfold IsSlotActiveAt at hA
            rwa [if_neg (by
              rintro ⟨t, htP, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
              unfold Band3PathTemplateRes.isPlaced at hOp; rw [dif_pos (by omega)] at hOp
              have hMem : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin mSuf) ∈ P_suf :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hEqT : (⟨i.1 / 2 + j'.1 + 1, by have := i.2; have := j'.2; omega⟩ : Fin m') = t := Fin.ext (by dsimp; omega); rwa [hEqT]⟩
              exact (fun {P : Prop} (inst : Decidable P) (h : @decide P inst = false) => @of_decide_eq_false P inst h) _ hOp hMem)] at hA
        have hSumSig : (Hx.card : ℝ) ≤ ∑ σ : Fin (2 * mSuf + 1) → Band1StateSig p.R0,
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀
              (ConResIdx.tier0 x z ⟨fun t => decide (t ∈ P_suf), reg_suf, σ⟩) st := by
          have hSubU : Hx ⊆ (Finset.univ : Finset (Fin (2 * mSuf + 1) → Band1StateSig p.R0)).biUnion fun σ =>
              (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x z ⟨fun t => decide (t ∈ P_suf), reg_suf, σ⟩)).filter
                fun h => IsBand3StateValidRes ⟨fun t => decide (t ∈ P_suf), reg_suf, σ⟩
                  (ConResIdx.tier0 (n := n) x z ⟨fun t => decide (t ∈ P_suf), reg_suf, σ⟩).isPinnedSlot st h := fun h hh => by
            rcases hSub h hh with ⟨σ, h1, h2⟩
            exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
          have hC : (Hx.card : ℝ) ≤ ∑ σ : Fin (2 * mSuf + 1) → Band1StateSig p.R0,
              (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x z ⟨fun t => decide (t ∈ P_suf), reg_suf, σ⟩)).filter
                fun h => IsBand3StateValidRes ⟨fun t => decide (t ∈ P_suf), reg_suf, σ⟩
                  (ConResIdx.tier0 (n := n) x z ⟨fun t => decide (t ∈ P_suf), reg_suf, σ⟩).isPinnedSlot st h).card : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card hSubU) Finset.card_biUnion_le
          refine le_trans hC (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_))
          unfold conResRawCount band3PathCountRes conResGeo
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] <;> exact congrArg Nat.cast (congrArg Finset.card (by ext f; exact ⟨fun hf => mem_filter_mpr_any _ (mem_filter_mp_any _ hf), fun hf => mem_filter_mpr_any _ (mem_filter_mp_any _ hf)⟩))
        have hEachSig : ∀ σ : Fin (2 * mSuf + 1) → Band1StateSig p.R0,
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀
              (ConResIdx.tier0 x z ⟨fun t => decide (t ∈ P_suf), reg_suf, σ⟩) st ≤
            C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2))) *
              ∏ i ∈ (Finset.univ : Finset (Fin (2 * mSuf + 1))).filter (fun i => i.1 ≠ 0 ∧ i.1 ≠ 2 * mSuf),
                slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i := fun σ => by
          let r_s : ConResIdx n p.R0 M_dir m_micro D₀ mSuf := ConResIdx.tier0 x z ⟨fun t => decide (t ∈ P_suf), reg_suf, σ⟩
          have hConS := hConAll mSuf hmSufLo (by omega) r_s (fun i hi => by
            have hi2 : i.1 < 2 * mSuf + 1 := i.2; have hj'2 : j'.1 < m' := j'.2
            refine hLive' ⟨i.1 + 2 * j'.1 + 2, by omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
              by have hNP := (Finset.mem_filter.mp hi).2; simp [r_s, ConResIdx.isPinnedSlot] at hNP ⊢; omega,
              fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
            rintro ⟨t, htP, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
            have hOp := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            unfold Band3PathTemplateRes.isPlaced at hOp; dsimp [r_s, ConResIdx.template] at hOp
            rw [dif_pos (by omega)] at hOp
            have hMem : (⟨i.1 / 2, by omega⟩ : Fin mSuf) ∈ P_suf :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hEqT : (⟨i.1 / 2 + j'.1 + 1, by omega⟩ : Fin m') = t := Fin.ext (by dsimp; omega); rwa [hEqT]⟩
            exact (fun {P : Prop} (inst : Decidable P) (h : @decide P inst = false) => @of_decide_eq_false P inst h) _ hOp hMem) ⟨hxNP, hBL'.2⟩
          have hGeoBd : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s).card : ℝ) ≤
              600 * (24 : ℝ) ^ p.Mstk * conResGeoFloor r_s := by
            have hG0 := (card_conResGeo_bounds (by omega) p.R0 M_dir RB2 R_bdy hRB2 (le_trans hRB2LeR hRLeN) hm D₀ _ (by omega) r_s).1
            have h24 : (24 : ℝ) ^ mSuf ≤ (24 : ℝ) ^ p.Mstk := pow_le_pow_right₀ (by norm_num) (by omega)
            have hFlNN := (conResGeoFloor_pos (by omega) r_s).le
            nlinarith
          have hProdEq : (∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
              (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i))) =
              ∏ i ∈ (Finset.univ : Finset (Fin (2 * mSuf + 1))).filter (fun i => i.1 ≠ 0 ∧ i.1 ≠ 2 * mSuf),
                slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i := by
            have hPart : (Finset.univ : Finset (Fin (2 * mSuf + 1))).filter (fun i => i.1 ≠ 0 ∧ i.1 ≠ 2 * mSuf) =
                r_s.template.placedSlots ∪ r_s.freeOpenSlots := by
              ext i; erw [Finset.mem_union]; constructor
              · intro hi; rcases (mem_filter_mp_any _ hi).2 with ⟨h0, hL⟩
                cases hP : r_s.template.isPlaced i
                · exact Or.inr (mem_filter_mpr_any _ ⟨mem_filter_mpr_any _ ⟨Finset.mem_univ _, hP⟩, not_or.mpr ⟨h0, hL⟩⟩)
                · exact Or.inl (mem_filter_mpr_any _ ⟨Finset.mem_univ _, hP⟩)
              · rintro (hPl | hOp)
                · have hNP := r_s.not_isPinnedSlot_of_mem_placedSlots hPl
                  exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, (not_or.mp hNP).1, (not_or.mp hNP).2⟩
                · have hNP := (mem_filter_mp_any _ hOp).2
                  exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, (not_or.mp hNP).1, (not_or.mp hNP).2⟩
            have hD : Disjoint r_s.template.placedSlots r_s.freeOpenSlots := Finset.disjoint_left.mpr fun i h1 h2 => by
              have a1 := (mem_filter_mp_any _ h1).2; have a2 := (mem_filter_mp_any _ (mem_filter_mp_any _ h2).1).2
              rw [a1] at a2; cases a2
            rw [hPart]
            calc (∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                    (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i)))
                = (∏ i ∈ r_s.template.placedSlots, slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i) *
                  (∏ i ∈ r_s.freeOpenSlots, slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i) := by
                    congr 1
                    · refine Finset.prod_congr rfl fun i hi => ?_
                      have hi2 : i.1 < 2 * mSuf + 1 := i.2
                      have hP := (mem_filter_mp_any _ hi).2; unfold Band3PathTemplateRes.isPlaced at hP; dsimp [r_s, ConResIdx.template] at hP
                      unfold slotWtAt; split_ifs at hP with hOdd
                      · rw [if_pos ⟨⟨i.1 / 2, by omega⟩, (of_decide_eq_true_any _ hP), Fin.ext (by dsimp [midSlot]; omega)⟩]
                    · refine Finset.prod_congr rfl fun i hi => ?_
                      have hF := (mem_filter_mp_any _ (mem_filter_mp_any _ hi).1).2; unfold slotWtAt
                      rw [if_neg (by rintro ⟨t, ht, rfl⟩; dsimp only [r_s, ConResIdx.template] at hF; erw [Band3PathTemplateRes.isPlaced_midSlot] at hF; exact of_decide_eq_false_any _ hF ht)]
                      rfl
              _ = ∏ i ∈ r_s.template.placedSlots ∪ r_s.freeOpenSlots, slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i :=
                    by erw [Finset.prod_union hD]
          have hFlEq : conResGeoFloor r_s = 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2)) := by
            unfold conResGeoFloor; dsimp only [r_s]; (conv_rhs => rw [show mSuf = (mSuf - 2) + 2 by omega, pow_add]); field_simp [hnPos.ne'] <;> ring
          unfold conResVScale at hConS
          have hProdNN : 0 ≤ ∏ i ∈ (Finset.univ : Finset (Fin (2 * mSuf + 1))).filter (fun i => i.1 ≠ 0 ∧ i.1 ≠ 2 * mSuf),
              slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i :=
            Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
          calc conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r_s st
              ≤ C_con * ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s).card : ℝ) + conResGeoFloor r_s) *
                  ((∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                   (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i))))) := by
                linarith [show C_con * ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s).card : ℝ) + conResGeoFloor r_s) *
                    (∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                    (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i)))) =
                  C_con * ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s).card : ℝ) + conResGeoFloor r_s) *
                    ((∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                     (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i))))) by ring]
            _ ≤ C_con * (((600 * (24 : ℝ) ^ p.Mstk + 1) * conResGeoFloor r_s) * _) := by
                rw [hProdEq]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hProdNN) hCcon
            _ = _ := by rw [hFlEq]; ring
        have hCardSig : ((Fintype.card (Fin (2 * mSuf + 1) → Band1StateSig p.R0) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) := by
          rw [Fintype.card_fun, Fintype.card_fin]
          have hSig : Fintype.card (Band1StateSig p.R0) = 2 ^ D := by unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]
          rw [hSig, ← pow_mul]; push_cast
          exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by omega))
        calc (Hx.card : ℝ)
            ≤ ∑ _σ : Fin (2 * mSuf + 1) → Band1StateSig p.R0, _ := le_trans hSumSig (Finset.sum_le_sum fun σ _ => hEachSig σ)
          _ = ((Fintype.card (Fin (2 * mSuf + 1) → Band1StateSig p.R0) : ℕ) : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * _ :=
              mul_le_mul_of_nonneg_right hCardSig (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
          _ = _ := by
            have hRing : (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * (C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) *
                (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2))) *
                ∏ i ∈ (Finset.univ : Finset (Fin (2 * mSuf + 1))).filter (fun i => i.1 ≠ 0 ∧ i.1 ≠ 2 * mSuf),
                  slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i) =
              C_same * (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2))) *
                ∏ i ∈ (Finset.univ : Finset (Fin (2 * mSuf + 1))).filter (fun i => i.1 ≠ 0 ∧ i.1 ≠ 2 * mSuf),
                  slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i := by dsimp only [C_same]; ring
            dsimp only [bdy2Factor, S_suf_r']; rw [one_mul]
            refine hRing.trans (congrArg _ (Finset.prod_congr ?_ fun _ _ => rfl))
            ext i; exact ⟨fun h => mem_filter_mpr_any _ (mem_filter_mp_any _ h), fun h => mem_filter_mpr_any _ (mem_filter_mp_any _ h)⟩
      | tier2 L₁ L₂ T =>
        dsimp only [ConResIdx.pathLen] at hm'Eq hLive'
        dsimp only [ConResBdyLive] at hBL'
        have hj'2 : j'.1 < m' := j'.2
        -- Reverse `Hx` to `ConResIdx.tier1 L₂ x` at length `mSuf + 1 ∈ [p.Maux + 1, p.Mstk]`!
        let revS : Fin (2 * mSuf + 1) → Fin (2 * mSuf + 1) := fun i => ⟨2 * mSuf - i.1, by have := i.2; omega⟩
        let P_rev : Finset (Fin mSuf) := Finset.univ.filter fun t => (⟨mSuf - 1 - t.1, by have := t.2; omega⟩ : Fin mSuf) ∈ P_suf
        let reg_rev : Fin (2 * mSuf + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg_suf (revS i)
        have hInjR : Function.Injective (fun (h : Fin (2 * mSuf + 1) → Fin n × Fin n) => fun i => h (revS i)) := fun h₁ h₂ hEq => by
          funext i; have := congrFun hEq (revS i); dsimp only at this
          have hInv : revS (revS i) = i := Fin.ext (by dsimp [revS]; have := i.2; omega)
          rwa [hInv] at this
        have hSub : ∀ g ∈ Hx.image (fun h i => h (revS i)), ∃ σ : Fin (2 * mSuf + 1) → Band1StateSig p.R0,
            let T_s : Band3PathTemplateRes p.R0 M_dir m_micro D₀ ((mSuf + 1) - 1) :=
              { midPlaced := fun t => decide (t ∈ P_rev), region := reg_rev, sig := σ }
            let r_s : ConResIdx n p.R0 M_dir m_micro D₀ (mSuf + 1) := ConResIdx.tier1 L₂ x T_s
            g ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s ∧
            IsBand3StateValidRes r_s.template r_s.isPinnedSlot st g := fun g hg => by
          rcases Finset.mem_image.mp hg with ⟨h, hh, rfl⟩
          rcases Finset.mem_filter.mp hh with ⟨hhIm, hh0⟩
          rcases Finset.mem_image.mp hhIm with ⟨f, hf, rfl⟩
          rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, hVal2, _, hfEnd, hNoBdy⟩, hReg, hR0P, hTrip, hDist⟩
          dsimp only [ConResIdx.pathLen] at hInj hVal2 hfEnd hNoBdy hReg hR0P hTrip hDist hfAct ⊢
          refine ⟨fun i => siteStateSig st (sufOf f (revS i)), ?_, ?_, ?_⟩
          · unfold conResGeo; dsimp only [ConResIdx.pathLen]
            exact mem_filter_mpr_any _ ⟨Finset.mem_univ _,
            fun i₁ i₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [sufOf, revS] at this; have := i₁.2; have := i₂.2; omega),
            ⟨hVal2, by
               have hE : (⟨(revS (spineSlot (0 : Fin (mSuf + 1)))).1 + 2 * j'.1 + 2, by have := (revS (spineSlot (0 : Fin (mSuf + 1)))).2; omega⟩ : Fin (2 * m' + 1)) = spineSlot (Fin.last m') := Fin.ext (by dsimp [revS, spineSlot]; omega)
               dsimp only [sufOf]; erw [hE]; exact hfEnd,
             by
               have hE : revS (spineSlot (Fin.last mSuf)) = spineSlot (0 : Fin (mSuf + 1)) := Fin.ext (by dsimp [revS, spineSlot]; omega)
               dsimp only; erw [hE]; exact hh0,
             fun t => by
               have hN := (hNoBdy ⟨(mSuf - 1 - t.1) + j'.1 + 1, by have := t.2; omega⟩).2
               have e1 : (⟨(revS (spineSlot t.castSucc)).1 + 2 * j'.1 + 2, by have := (revS (spineSlot t.castSucc)).2; omega⟩ : Fin (2 * m' + 1)) =
                   spineSlot (⟨(mSuf - 1 - t.1) + j'.1 + 1, by have := t.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [revS, spineSlot]; have := t.2; omega)
               have e2 : (⟨(revS (spineSlot t.succ)).1 + 2 * j'.1 + 2, by have := (revS (spineSlot t.succ)).2; omega⟩ : Fin (2 * m' + 1)) =
                   spineSlot (⟨(mSuf - 1 - t.1) + j'.1 + 1, by have := t.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [revS, spineSlot]; have := t.2; omega)
               dsimp only [sufOf]; erw [e1, e2]; rintro ⟨ha, hb⟩; exact hN ⟨hb, ha⟩⟩,
            fun i hNP => hReg ⟨(revS i).1 + 2 * j'.1 + 2, by have := (revS i).2; omega⟩ (by simp [ConResIdx.isPinnedSlot]),
            fun i₁ i₂ hne hNP => hR0P ⟨(revS i₁).1 + 2 * j'.1 + 2, by have := (revS i₁).2; omega⟩ ⟨(revS i₂).1 + 2 * j'.1 + 2, by have := (revS i₂).2; omega⟩
              (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [revS] at this; have := i₁.2; have := i₂.2; omega)))
              (by simp [ConResIdx.isPinnedSlot]),
            fun t => by
              have hT := hTrip ⟨(mSuf - 1 - t.1) + j'.1 + 1, by have := t.2; omega⟩
              have e1 : (⟨(revS (spineSlot t.castSucc)).1 + 2 * j'.1 + 2, by have := (revS (spineSlot t.castSucc)).2; omega⟩ : Fin (2 * m' + 1)) =
                  spineSlot (⟨(mSuf - 1 - t.1) + j'.1 + 1, by have := t.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [revS, spineSlot]; have := t.2; omega)
              have e2 : (⟨(revS (midSlot t)).1 + 2 * j'.1 + 2, by have := (revS (midSlot t)).2; omega⟩ : Fin (2 * m' + 1)) =
                  midSlot ⟨(mSuf - 1 - t.1) + j'.1 + 1, by have := t.2; omega⟩ := Fin.ext (by dsimp [revS, midSlot]; have := t.2; omega)
              have e3 : (⟨(revS (spineSlot t.succ)).1 + 2 * j'.1 + 2, by have := (revS (spineSlot t.succ)).2; omega⟩ : Fin (2 * m' + 1)) =
                  spineSlot (⟨(mSuf - 1 - t.1) + j'.1 + 1, by have := t.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [revS, spineSlot]; have := t.2; omega)
              dsimp only [sufOf]; rw [e1, e2, e3]; refine ⟨(collinear_symm_123 hT.1).2.2.1, ?_⟩; rw [bdyLineHeight_symm]; exact hT.2,
            fun t₁ t₂ hne => by
              have hD := hDist ⟨(mSuf - 1 - t₁.1) + j'.1 + 1, by have := t₁.2; omega⟩ ⟨(mSuf - 1 - t₂.1) + j'.1 + 1, by have := t₂.2; omega⟩
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := t₁.2; have := t₂.2; omega)))
              have e1 : (⟨(revS (spineSlot t₁.castSucc)).1 + 2 * j'.1 + 2, by have := (revS (spineSlot t₁.castSucc)).2; omega⟩ : Fin (2 * m' + 1)) =
                  spineSlot (⟨(mSuf - 1 - t₁.1) + j'.1 + 1, by have := t₁.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [revS, spineSlot]; have := t₁.2; omega)
              have e2 : (⟨(revS (spineSlot t₁.succ)).1 + 2 * j'.1 + 2, by have := (revS (spineSlot t₁.succ)).2; omega⟩ : Fin (2 * m' + 1)) =
                  spineSlot (⟨(mSuf - 1 - t₁.1) + j'.1 + 1, by have := t₁.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [revS, spineSlot]; have := t₁.2; omega)
              have e3 : (⟨(revS (spineSlot t₂.castSucc)).1 + 2 * j'.1 + 2, by have := (revS (spineSlot t₂.castSucc)).2; omega⟩ : Fin (2 * m' + 1)) =
                  spineSlot (⟨(mSuf - 1 - t₂.1) + j'.1 + 1, by have := t₂.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [revS, spineSlot]; have := t₂.2; omega)
              have e4 : (⟨(revS (spineSlot t₂.succ)).1 + 2 * j'.1 + 2, by have := (revS (spineSlot t₂.succ)).2; omega⟩ : Fin (2 * m' + 1)) =
                  spineSlot (⟨(mSuf - 1 - t₂.1) + j'.1 + 1, by have := t₂.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [revS, spineSlot]; have := t₂.2; omega)
              dsimp only [sufOf]; rw [e1, e2, e3, e4]; rcases hD with hN | hN; exact Or.inr fun hc => hN (collinear_symm_123 hc).1; exact Or.inl fun hc => hN (collinear_symm_123 hc).1⟩
          · intro i hNP hPl
            have hA := hfAct ⟨(revS i).1 + 2 * j'.1 + 2, by have := (revS i).2; omega⟩
              (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
            unfold Band3PathTemplateRes.isPlaced at hPl; split_ifs at hPl with hOdd
            · have htMem := (Finset.mem_filter.mp (Finset.mem_filter.mp (((fun {P : Prop} (inst : Decidable P) (h : @decide P inst = true) => @of_decide_eq_true P inst h) _ hPl))).2).2
              unfold IsSlotActiveAt at hA
              rwa [if_pos ⟨⟨(mSuf - 1 - i.1 / 2) + j'.1 + 1, by have := i.2; omega⟩, htMem, Fin.ext (by dsimp [revS, midSlot]; have := i.2; omega)⟩] at hA
          · intro i hNP hOp
            have hA := hfAct ⟨(revS i).1 + 2 * j'.1 + 2, by have := (revS i).2; omega⟩
              (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
            refine ⟨?_, rfl⟩; unfold IsSlotActiveAt at hA
            rwa [if_neg (by
              rintro ⟨t, htP, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [revS, midSlot] at hv
              unfold Band3PathTemplateRes.isPlaced at hOp; rw [dif_pos (by have := i.2; omega)] at hOp
              have hMem : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin mSuf) ∈ P_rev :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by have hEqT : (⟨mSuf - 1 - i.1 / 2 + j'.1 + 1, by have := i.2; omega⟩ : Fin m') = t := Fin.ext (by dsimp; have := i.2; omega); rwa [hEqT]⟩⟩
              exact (fun {P : Prop} (inst : Decidable P) (h : @decide P inst = false) => @of_decide_eq_false P inst h) _ hOp hMem)] at hA
        have hSumSig : (Hx.card : ℝ) ≤ ∑ σ : Fin (2 * mSuf + 1) → Band1StateSig p.R0,
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀
              (ConResIdx.tier1 L₂ x ⟨fun t => decide (t ∈ P_rev), reg_rev, σ⟩ : ConResIdx n p.R0 M_dir m_micro D₀ (mSuf + 1)) st := by
          have hSubU : Hx.image (fun h i => h (revS i)) ⊆
              (Finset.univ : Finset (Fin (2 * mSuf + 1) → Band1StateSig p.R0)).biUnion fun σ =>
                (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₂ x ⟨fun t => decide (t ∈ P_rev), reg_rev, σ⟩ : ConResIdx n p.R0 M_dir m_micro D₀ (mSuf + 1))).filter
                  fun g => IsBand3StateValidRes ⟨fun t => decide (t ∈ P_rev), reg_rev, σ⟩
                    (ConResIdx.tier1 (n := n) (M := mSuf + 1) L₂ x ⟨fun t => decide (t ∈ P_rev), reg_rev, σ⟩).isPinnedSlot st g := fun g hg => by
            rcases hSub g hg with ⟨σ, h1, h2⟩
            exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
          have hC : (Hx.card : ℝ) ≤ ∑ σ : Fin (2 * mSuf + 1) → Band1StateSig p.R0,
              (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₂ x ⟨fun t => decide (t ∈ P_rev), reg_rev, σ⟩ : ConResIdx n p.R0 M_dir m_micro D₀ (mSuf + 1))).filter
                fun g => IsBand3StateValidRes ⟨fun t => decide (t ∈ P_rev), reg_rev, σ⟩
                  (ConResIdx.tier1 (n := n) (M := mSuf + 1) L₂ x ⟨fun t => decide (t ∈ P_rev), reg_rev, σ⟩).isPinnedSlot st g).card : ℝ) := by
            exact_mod_cast le_trans (by rw [← Finset.card_image_of_injective _ hInjR]; exact Finset.card_le_card hSubU) Finset.card_biUnion_le
          refine le_trans hC (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_))
          unfold conResRawCount band3PathCountRes conResGeo
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] <;> exact congrArg Nat.cast (congrArg Finset.card (by ext f; exact ⟨fun hf => mem_filter_mpr_any _ (mem_filter_mp_any _ hf), fun hf => mem_filter_mpr_any _ (mem_filter_mp_any _ hf)⟩))
        have hEachSig : ∀ σ : Fin (2 * mSuf + 1) → Band1StateSig p.R0,
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀
              (ConResIdx.tier1 L₂ x ⟨fun t => decide (t ∈ P_rev), reg_rev, σ⟩ : ConResIdx n p.R0 M_dir m_micro D₀ (mSuf + 1)) st ≤
            C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * ((2 * (n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2))) *
              ∏ i ∈ (Finset.univ : Finset (Fin (2 * mSuf + 1))).filter (fun i => i.1 ≠ 0 ∧ True),
                slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i := fun σ => by
          let r_s : ConResIdx n p.R0 M_dir m_micro D₀ (mSuf + 1) := ConResIdx.tier1 L₂ x ⟨fun t => decide (t ∈ P_rev), reg_rev, σ⟩
          have hConS := hConAll (mSuf + 1) (Nat.le_trans hmSufLo (Nat.le_succ mSuf)) hmSufHi r_s (fun i hi => by
            have hi2 : i.1 < 2 * mSuf + 1 := i.2; have hj'2 : j'.1 < m' := j'.2
            refine hLive' ⟨(revS i).1 + 2 * j'.1 + 2, by have := (revS i).2; omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
              by simp [ConResIdx.isPinnedSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
            rintro ⟨t, htP, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [revS, midSlot] at hv
            have hOp := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            unfold Band3PathTemplateRes.isPlaced at hOp; dsimp [r_s, ConResIdx.template] at hOp
            rw [dif_pos (by have := i.2; omega)] at hOp
            have hMem : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin mSuf) ∈ P_rev :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by have hEqT : (⟨mSuf - 1 - i.1 / 2 + j'.1 + 1, by have := i.2; omega⟩ : Fin m') = t := Fin.ext (by dsimp; have := i.2; omega); rwa [hEqT]⟩⟩
            exact (fun {P : Prop} (inst : Decidable P) (h : @decide P inst = false) => @of_decide_eq_false P inst h) _ hOp hMem) ⟨hBL'.2, hxNP⟩
          have hGeoBd : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s).card : ℝ) ≤
              600 * (24 : ℝ) ^ p.Mstk * conResGeoFloor r_s := by
            have hG0 := (card_conResGeo_bounds (by omega) p.R0 M_dir RB2 R_bdy hRB2 (le_trans hRB2LeR hRLeN) hm D₀ _ (by omega) r_s).1
            have h24 : (24 : ℝ) ^ (mSuf + 1) ≤ (24 : ℝ) ^ p.Mstk := pow_le_pow_right₀ (by norm_num) hmSufHi
            have hFlNN := (conResGeoFloor_pos (by omega) r_s).le
            nlinarith
          have hProdEq : (∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
              (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i))) =
              ∏ i ∈ (Finset.univ : Finset (Fin (2 * mSuf + 1))).filter (fun i => i.1 ≠ 0 ∧ True),
                slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i := by
            have hPart : (Finset.univ : Finset (Fin (2 * mSuf + 1))).filter (fun i => i.1 ≠ 2 * mSuf) =
                r_s.template.placedSlots ∪ r_s.freeOpenSlots := by
              ext i; erw [Finset.mem_union]; constructor
              · intro hi; have hL : i.1 ≠ 2 * mSuf := (mem_filter_mp_any _ hi).2
                cases hP : r_s.template.isPlaced i
                · exact Or.inr (mem_filter_mpr_any _ ⟨mem_filter_mpr_any _ ⟨Finset.mem_univ _, hP⟩, by dsimp [r_s, ConResIdx.isPinnedSlot]; omega⟩)
                · exact Or.inl (mem_filter_mpr_any _ ⟨Finset.mem_univ _, hP⟩)
              · rintro (hPl | hOp)
                · have hNP := r_s.not_isPinnedSlot_of_mem_placedSlots hPl
                  exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp [r_s, ConResIdx.isPinnedSlot] at hNP; omega⟩
                · have hNP := (mem_filter_mp_any _ hOp).2
                  exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp [r_s, ConResIdx.isPinnedSlot] at hNP; omega⟩
            have hD : Disjoint r_s.template.placedSlots r_s.freeOpenSlots := Finset.disjoint_left.mpr fun i h1 h2 => by
              have a1 := (mem_filter_mp_any _ h1).2; have a2 := (mem_filter_mp_any _ (mem_filter_mp_any _ h2).1).2
              rw [a1] at a2; cases a2
            have hBij : ∏ i ∈ (Finset.univ : Finset (Fin (2 * mSuf + 1))).filter (fun i => i.1 ≠ 2 * mSuf),
                  slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_rev reg_rev i =
                ∏ i ∈ (Finset.univ : Finset (Fin (2 * mSuf + 1))).filter (fun i => i.1 ≠ 0 ∧ True),
                  slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i :=
              Finset.prod_bij (fun i _ => revS i)
                (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; dsimp [revS]; have := i.2; omega, trivial⟩)
                (fun i₁ _ i₂ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp [revS] at this; have := i₁.2; have := i₂.2; omega))
                (fun j hj => ⟨revS j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2.1; dsimp [revS]; have := j.2; omega⟩,
                  Fin.ext (by dsimp [revS]; have := j.2; omega)⟩)
                (fun i _ => by
                  unfold slotWtAt; dsimp only [reg_rev]; refine ite_congr_prop_any ?_; constructor
                  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨mSuf - 1 - t.1, by have := t.2; omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [revS, midSlot]; have := t.2; omega)⟩
                  · rintro ⟨t, ht, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [revS, midSlot] at hv
                    exact ⟨⟨mSuf - 1 - t.1, by have := t.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      by convert ht using 1; exact Fin.ext (by dsimp; have := t.2; omega)⟩, Fin.ext (by dsimp [midSlot]; have := i.2; have := t.2; omega)⟩)
            rw [← hBij, hPart]
            calc (∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                    (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i)))
                = (∏ i ∈ r_s.template.placedSlots, slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_rev reg_rev i) *
                  (∏ i ∈ r_s.freeOpenSlots, slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_rev reg_rev i) := by
                    congr 1
                    · refine Finset.prod_congr rfl fun i hi => ?_
                      have hi2 : i.1 < 2 * mSuf + 1 := i.2
                      have hP := (mem_filter_mp_any _ hi).2; unfold Band3PathTemplateRes.isPlaced at hP; dsimp [r_s, ConResIdx.template] at hP
                      unfold slotWtAt; split_ifs at hP with hOdd
                      · rw [if_pos ⟨⟨i.1 / 2, by omega⟩, (of_decide_eq_true_any _ hP), Fin.ext (by dsimp [midSlot]; omega)⟩]
                    · refine Finset.prod_congr rfl fun i hi => ?_
                      have hF := (mem_filter_mp_any _ (mem_filter_mp_any _ hi).1).2; unfold slotWtAt
                      rw [if_neg (by rintro ⟨t, ht, rfl⟩; dsimp only [r_s, ConResIdx.template] at hF; erw [Band3PathTemplateRes.isPlaced_midSlot] at hF; exact of_decide_eq_false_any _ hF ht)]
                      rfl
              _ = ∏ i ∈ r_s.template.placedSlots ∪ r_s.freeOpenSlots, slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_rev reg_rev i :=
                    by erw [Finset.prod_union hD]
          have hFlEq : conResGeoFloor r_s = (2 * (n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2)) := by
            unfold conResGeoFloor; dsimp only [r_s]; rw [show mSuf + 1 - 3 = mSuf - 2 by omega]; (conv_rhs => rw [show mSuf = (mSuf - 2) + 2 by omega, pow_add]); have hL2p : (0 : ℝ) < (bdyLineHeight L₂ : ℝ) + 1 := by positivity
            field_simp [hnPos.ne', hL2p.ne'] <;> ring
          unfold conResVScale at hConS
          have hProdNN : 0 ≤ ∏ i ∈ (Finset.univ : Finset (Fin (2 * mSuf + 1))).filter (fun i => i.1 ≠ 0 ∧ True),
              slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i :=
            Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
          calc conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r_s st
              ≤ C_con * ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s).card : ℝ) + conResGeoFloor r_s) *
                  ((∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                   (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i))))) := by
                linarith [show C_con * ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s).card : ℝ) + conResGeoFloor r_s) *
                    (∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                    (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i)))) =
                  C_con * ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s).card : ℝ) + conResGeoFloor r_s) *
                    ((∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                     (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i))))) by ring]
            _ ≤ C_con * (((600 * (24 : ℝ) ^ p.Mstk + 1) * conResGeoFloor r_s) * _) := by
                rw [hProdEq]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hProdNN) hCcon
            _ = _ := by rw [hFlEq]; ring
        have hCardSig : ((Fintype.card (Fin (2 * mSuf + 1) → Band1StateSig p.R0) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) := by
          rw [Fintype.card_fun, Fintype.card_fin]
          have hSig : Fintype.card (Band1StateSig p.R0) = 2 ^ D := by unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]
          rw [hSig, ← pow_mul]; push_cast
          exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by omega))
        calc (Hx.card : ℝ)
            ≤ ∑ _σ : Fin (2 * mSuf + 1) → Band1StateSig p.R0, _ := le_trans hSumSig (Finset.sum_le_sum fun σ _ => hEachSig σ)
          _ = ((Fintype.card (Fin (2 * mSuf + 1) → Band1StateSig p.R0) : ℕ) : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * _ :=
              mul_le_mul_of_nonneg_right hCardSig (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
          _ = _ := by
            have hRing : (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * (C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) *
                ((2 * (n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2))) *
                ∏ i ∈ (Finset.univ : Finset (Fin (2 * mSuf + 1))).filter (fun i => i.1 ≠ 0 ∧ True),
                  slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i) =
              C_same * ((2 * (n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2))) *
                ∏ i ∈ (Finset.univ : Finset (Fin (2 * mSuf + 1))).filter (fun i => i.1 ≠ 0 ∧ True),
                  slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i := by dsimp only [C_same]; ring
            dsimp only [bdy2Factor, S_suf_r']
            refine hRing.trans (congrArg _ (Finset.prod_congr ?_ fun _ _ => rfl))
            ext i; exact ⟨fun h => mem_filter_mpr_any _ (mem_filter_mp_any _ h), fun h => mem_filter_mpr_any _ (mem_filter_mp_any _ h)⟩
    -- Combine: left endpoint `a` + prefix walk `[0, j')` (`card_walk_pin_simple_le`) + triple `j'` (`hTripPlaced`) + suffix (`hSufBound`)!
    let P_pre : Finset (Fin j'.1) := Finset.univ.filter fun t => (⟨t.1, by omega⟩ : Fin m') ∈ P'
    let reg_pre : Fin (2 * j'.1 + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => r'.template.region ⟨i.1, by have := i.2; omega⟩
    let prefOf : (Fin (2 * m' + 1) → Fin n × Fin n) → (Fin (2 * j'.1 + 1) → Fin n × Fin n) := fun f i => f ⟨i.1, by have := i.2; omega⟩
    let A_end : Finset (Fin n × Fin n) := match r' with
      | .tier0 v _ _ => {v}
      | .tier1 L₁ _ _ => st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r'.template.region (spineSlot (0 : Fin (m' + 1))))
      | .tier2 L₁ _ _ => st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r'.template.region (spineSlot (0 : Fin (m' + 1))))
    have hPerA : ∀ a ∈ A_end, ((G.filter fun f => f (spineSlot (0 : Fin (m' + 1))) = a).card : ℝ) ≤
        (64 * (K_ref : ℝ) * C_stk1 * C_same * C_w ^ j'.1) * (1 / (RB2 : ℝ)) *
        (bdy2Factor n r' * 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2))) *
        ∏ i ∈ S_all_r',
          slotWtAt hn M_dir RB2 k m_micro D₀ m' P' r'.template.region i := fun a ha => by
      have haNP : a ∉ st.placed := by
        cases r' with
        | tier0 v z T => dsimp only [ConResBdyLive] at hBL'; simp [A_end] at ha; rw [ha]; exact hBL'.1
        | tier1 L₁ z T => exact Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1
        | tier2 L₁ L₂ T => exact Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1
      set Ga := G.filter fun f => f (spineSlot (0 : Fin (m' + 1))) = a
      let F_pre := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ j'.1 a reg_pre).filter fun g =>
        ∀ i ∈ walkFreeSlots (∅ : Finset (Fin j'.1)), IsSlotActiveAt st P_pre i (g i)
      have hPartP : (Ga.card : ℝ) ≤ ∑ g ∈ F_pre, ((Ga.filter fun f => prefOf f = g).card : ℝ) := by
        have hSub : Ga ⊆ F_pre.biUnion fun g => Ga.filter fun f => prefOf f = g := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfa⟩
          rcases Finset.mem_filter.mp hfG with ⟨hfGeo, hfAct, _⟩
          rcases (Finset.mem_filter.mp hfGeo).2 with ⟨hInj, _, hReg, _, hTrip, hDist⟩
          refine Finset.mem_biUnion.mpr ⟨prefOf f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i₁ i₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [prefOf] at this; omega),
            by dsimp [prefOf]; convert hfa using 2; exact Fin.ext (by dsimp [spineSlot]),
            fun i hi0 => hReg ⟨i.1, by have := i.2; omega⟩ (by have hi2 : i.1 < 2 * j'.1 + 1 := i.2; have hj'2 : j'.1 < m' := j'.2; cases r' with | tier0 _ _ _ => exact not_or.mpr ⟨by dsimp; omega, by dsimp only [m', ConResIdx.pathLen] at hj'2; dsimp; omega⟩ | tier1 _ _ _ => change ¬ (i.1 = 2 * (M - 1)); dsimp only [m', ConResIdx.pathLen] at hj'2; omega | tier2 _ _ _ => exact id),
            fun t => hTrip ⟨t.1, by have := t.2; omega⟩,
            fun t₁ t₂ hne => hDist ⟨t₁.1, by have := t₁.2; omega⟩ ⟨t₂.1, by have := t₂.2; omega⟩
              (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩, fun i hi => ?_⟩,
            Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
          have hA := hfAct ⟨i.1, by have := i.2; omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
            by have hi2 : i.1 < 2 * j'.1 + 1 := i.2; have hj'2 : j'.1 < m' := j'.2; have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2.1; cases r' with | tier0 _ _ _ => exact not_or.mpr ⟨by dsimp; omega, by dsimp only [m', ConResIdx.pathLen] at hj'2; dsimp; omega⟩ | tier1 _ _ _ => change ¬ (i.1 = 2 * (M - 1)); dsimp only [m', ConResIdx.pathLen] at hj'2; omega | tier2 _ _ _ => exact id,
            fun _ h => (Finset.notMem_empty _ h).elim⟩)
          have hIff : (∃ t ∈ P_pre, i = midSlot t) ↔ (∃ t ∈ P', (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = midSlot t) := by
            constructor
            · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t.1, by omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [midSlot])⟩
            · rintro ⟨t, ht, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
              exact ⟨⟨t.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by convert ht using 1⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
          dsimp [prefOf]; exact isSlotActiveAt_of_iff hIff hA
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hPreCard : (F_pre.card : ℝ) ≤ (C_w ^ j'.1) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ j'.1 *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin j'.1)), slotWtAt hn M_dir RB2 k m_micro D₀ j'.1 P_pre reg_pre i := by
        have hW := card_walk_pin_simple_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
          hQSlLo hMomMicro hMomBdy j'.1 a haNP P_pre ∅ reg_pre (fun i hi hNP => by
            refine hLive' ⟨i.1, by have := i.2; omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
              by have hi2 : i.1 < 2 * j'.1 + 1 := i.2; have hj'2 : j'.1 < m' := j'.2; have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2.1; cases r' with | tier0 _ _ _ => exact not_or.mpr ⟨by dsimp; omega, by dsimp only [m', ConResIdx.pathLen] at hj'2; dsimp; omega⟩ | tier1 _ _ _ => change ¬ (i.1 = 2 * (M - 1)); dsimp only [m', ConResIdx.pathLen] at hj'2; omega | tier2 _ _ _ => exact id,
              fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
            rintro ⟨t, ht, hEq⟩; apply hNP; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
            exact ⟨⟨t.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by convert ht using 1⟩, Fin.ext (by dsimp [midSlot]; omega)⟩) (fun _ => a)
        simp only [Finset.card_empty, pow_zero, mul_one, div_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] at hW
        exact hW
      have hFibG : ∀ g ∈ F_pre, ((Ga.filter fun f => prefOf f = g).card : ℝ) ≤
          ((64 * (K_ref : ℝ) * C_stk1) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region (midSlot j'))) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region (spineSlot j'.succ)))) *
          (C_same * (bdy2Factor n r' * 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2))) *
          ∏ i ∈ S_suf_r',
            slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i) := fun g hg => by
        set a₀ := g (spineSlot (Fin.last j'.1))
        have ha₀NP : a₀ ∉ st.placed := by
          by_cases hj0 : j'.1 = 0
          · have hEq : a₀ = a := by
              have := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2.2.1
              dsimp [a₀]; convert this using 2; exact Fin.ext (by simp [spineSlot, hj0])
            rw [hEq]; exact haNP
          · have hA := (Finset.mem_filter.mp hg).2 (spineSlot (Fin.last j'.1))
              (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            exact Finset.disjoint_left.mp hDisj ((isSlotActiveAt_spineSlot st P_pre _ _).mp hA)
        set Q_g := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a₀ ∧ pr.2 ≠ a₀ ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a₀, pr.2) ∧
          pr.1 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r'.template.region (midSlot j')) ∧
          pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r'.template.region (spineSlot j'.succ)) ∧
          ∃ p₀ ∈ st.placed, Collinear (Process.toZ p₀) (Process.toZ a₀) (Process.toZ pr.2)
        have hLw := hLive' (midSlot j') (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
          by cases r' <;> (dsimp only [ConResIdx.pathLen] at hm'Eq; have hj'2 : j'.1 < m' := j'.2; simp [ConResIdx.isPinnedSlot, midSlot]; try omega), fun _ h => (Finset.notMem_empty _ h).elim⟩)
          (by rintro ⟨t, ht, hEq⟩; apply hj'NP; convert ht using 1; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega))
        have hLb := hLive' (spineSlot j'.succ) (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
          by cases r' <;> (dsimp only [ConResIdx.pathLen] at hm'Eq; have hj'2 : j'.1 < m' := j'.2; simp [ConResIdx.isPinnedSlot, spineSlot]; try omega), fun _ h => (Finset.notMem_empty _ h).elim⟩)
          (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
        have hQBd := hTripPlaced a₀ ha₀NP _ _ hLw.1 hLw.2 hLb.1 hLb.2
        have hSubQ : (Ga.filter fun f => prefOf f = g) ⊆ Q_g.biUnion fun pr =>
            (Ga.filter fun f => prefOf f = g ∧ f (midSlot j') = pr.1 ∧ f (spineSlot j'.succ) = pr.2) := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfa, hfp⟩
          rcases Finset.mem_filter.mp hfa with ⟨hfG, _⟩
          rcases Finset.mem_filter.mp hfG with ⟨hfGeo, hfAct, p₀, hp0Pl, hp0Col⟩
          rcases (Finset.mem_filter.mp hfGeo).2 with ⟨hInj, _, hReg, _, hTrip, _⟩
          have hfa0 : f (spineSlot j'.castSucc) = a₀ := by
            have := congrFun hfp (spineSlot (Fin.last j'.1)); dsimp [prefOf, a₀] at this; convert this using 2; exact Fin.ext (by dsimp [spineSlot])
          have hwOp : f (midSlot j') ∈ st.openSet := by
            have hA := hfAct (midSlot j') (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
              by cases r' <;> (dsimp only [ConResIdx.pathLen] at hm'Eq; have hj'2 : j'.1 < m' := j'.2; simp [ConResIdx.isPinnedSlot, midSlot]; try omega), fun _ h => (Finset.notMem_empty _ h).elim⟩)
            unfold IsSlotActiveAt at hA
            rwa [if_neg (by rintro ⟨t, ht, hEq⟩; apply hj'NP; convert ht using 1; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega))] at hA
          have hbOp : f (spineSlot j'.succ) ∈ st.openSet := by
            have hA := hfAct (spineSlot j'.succ) (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
              by cases r' <;> (dsimp only [ConResIdx.pathLen] at hm'Eq; have hj'2 : j'.1 < m' := j'.2; simp [ConResIdx.isPinnedSlot, spineSlot]; try omega), fun _ h => (Finset.notMem_empty _ h).elim⟩)
            exact (isSlotActiveAt_spineSlot st P' _ _).mp hA
          refine Finset.mem_biUnion.mpr ⟨(f (midSlot j'), f (spineSlot j'.succ)), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h => by have := congrArg Fin.val (hInj (h.trans hfa0.symm)); dsimp [midSlot, spineSlot] at this; omega,
            fun h => by have := congrArg Fin.val (hInj (h.trans hfa0.symm)); dsimp [spineSlot] at this; omega,
            fun h => by have := congrArg Fin.val (hInj h); dsimp [midSlot, spineSlot] at this; omega,
            by rw [← hfa0]; exact (hTrip j').1, by rw [← hfa0]; exact (hTrip j').2,
            Finset.mem_inter.mpr ⟨hwOp, hReg (midSlot j') (by cases r' <;> (dsimp only [ConResIdx.pathLen] at hm'Eq; have hj'2 : j'.1 < m' := j'.2; simp [ConResIdx.isPinnedSlot, midSlot]; try omega))⟩,
            Finset.mem_inter.mpr ⟨hbOp, hReg (spineSlot j'.succ) (by cases r' <;> (dsimp only [ConResIdx.pathLen] at hm'Eq; have hj'2 : j'.1 < m' := j'.2; simp [ConResIdx.isPinnedSlot, spineSlot]; try omega))⟩,
            p₀, hp0Pl, by rw [← hfa0]; exact hp0Col⟩, Finset.mem_filter.mpr ⟨hfa, hfp, rfl, rfl⟩⟩
        have hEachPr : ∀ pr ∈ Q_g, ((Ga.filter fun f => prefOf f = g ∧ f (midSlot j') = pr.1 ∧ f (spineSlot j'.succ) = pr.2).card : ℝ) ≤
            C_same * (bdy2Factor n r' * 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2))) *
            ∏ i ∈ S_suf_r',
              slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i := fun pr hpr => by
          have hbNP : pr.2 ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_filter.mp hpr).2.2.2.2.2.2.2.1).1
          have hInjS : Set.InjOn sufOf ((Ga.filter fun f => prefOf f = g ∧ f (midSlot j') = pr.1 ∧ f (spineSlot j'.succ) = pr.2) : Set _) := by
            intro f₁ hf₁ f₂ hf₂ hEq
            rcases Finset.mem_filter.mp hf₁ with ⟨_, hp1, hm1, hs1⟩
            rcases Finset.mem_filter.mp hf₂ with ⟨_, hp2, hm2, hs2⟩
            funext i
            by_cases h1 : i.1 < 2 * j'.1 + 1
            · have := congrFun (hp1.trans hp2.symm) ⟨i.1, h1⟩; simpa [prefOf] using this
            · by_cases h2 : i.1 = 2 * j'.1 + 1
              · have hi : i = midSlot j' := Fin.ext h2; rw [hi, hm1, hm2]
              · have := congrFun hEq ⟨i.1 - (2 * j'.1 + 2), by have := i.2; omega⟩
                dsimp [sufOf] at this
                have hi : (⟨i.1 - (2 * j'.1 + 2) + 2 * j'.1 + 2, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = i := Fin.ext (by dsimp; omega)
                rwa [hi] at this
          have hImgSub : (Ga.filter fun f => prefOf f = g ∧ f (midSlot j') = pr.1 ∧ f (spineSlot j'.succ) = pr.2).image sufOf ⊆
              (G.image sufOf).filter (fun h => h (spineSlot (0 : Fin (mSuf + 1))) = pr.2) := by
            intro h hh; rcases Finset.mem_image.mp hh with ⟨f, hf, rfl⟩
            rcases Finset.mem_filter.mp hf with ⟨hfa, _, _, hs⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨f, (Finset.mem_filter.mp hfa).1, rfl⟩,
              by dsimp [sufOf]; convert hs using 2; exact Fin.ext (by dsimp [spineSlot]; omega)⟩
          have hCL : (Ga.filter fun f => prefOf f = g ∧ f (midSlot j') = pr.1 ∧ f (spineSlot j'.succ) = pr.2).card ≤
              ((G.image sufOf).filter (fun h => h (spineSlot (0 : Fin (mSuf + 1))) = pr.2)).card := by
            rw [← Finset.card_image_of_injOn hInjS]; exact Finset.card_le_card hImgSub
          exact le_trans (Nat.cast_le (α := ℝ).mpr hCL) (hSufBound pr.2 hbNP)
        have hSum : ((Ga.filter fun f => prefOf f = g).card : ℝ) ≤ ∑ pr ∈ Q_g,
            ((Ga.filter fun f => prefOf f = g ∧ f (midSlot j') = pr.1 ∧ f (spineSlot j'.succ) = pr.2).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hSubQ) Finset.card_biUnion_le
        calc ((Ga.filter fun f => prefOf f = g).card : ℝ)
            ≤ ∑ _pr ∈ Q_g, _ := le_trans hSum (Finset.sum_le_sum hEachPr)
          _ = (Q_g.card : ℝ) * _ := (Finset.sum_const _).trans (nsmul_eq_mul _ _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hQBd (mul_nonneg (mul_nonneg hCsame0
                (mul_nonneg (mul_nonneg (mul_nonneg (by
                  cases r' with
                  | tier0 _ _ _ | tier1 _ _ _ => dsimp [bdy2Factor]; exact zero_le_one
                  | tier2 _ L₂ _ => dsimp [bdy2Factor]; exact div_nonneg (mul_nonneg (by norm_num) hnPos.le) (by linarith [Nat.cast_nonneg (α := ℝ) (bdyLineHeight L₂)]))
                  (by norm_num)) (Nat.cast_nonneg _))
                  (div_nonneg (pow_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hLogGe1])) _) (sq_nonneg _))))
                (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
      -- Multiply `F_pre` bound × `hFibG` and recombine slot weights!
      have hProdSplit : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin j'.1)), slotWtAt hn M_dir RB2 k m_micro D₀ j'.1 P_pre reg_pre i) *
          (concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region (midSlot j'))) *
           concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region (spineSlot j'.succ)))) *
          (∏ i ∈ S_suf_r',
            slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i) =
          ∏ i ∈ S_all_r',
            slotWtAt hn M_dir RB2 k m_micro D₀ m' P' r'.template.region i := by
        have hj'Lt : j'.1 < m' := j'.2
        have hSufGe60 : 60 ≤ m' - 1 - j'.1 := by have hS : p.Maux ≤ m' - 1 - j'.1 := hmSufLo; omega
        let S_all := S_all_r'
        let S1 := S_all.filter fun i => i.1 ≤ 2 * j'.1
        let S2 : Finset (Fin (2 * m' + 1)) := {midSlot j', spineSlot j'.succ}
        let S3 := S_all.filter fun i => 2 * j'.1 + 2 < i.1
        have hPart : S_all = S1 ∪ (S2 ∪ S3) := by
          ext i
          erw [Finset.mem_union, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hi
            by_cases h1 : i.1 ≤ 2 * j'.1
            · exact Or.inl (mem_filter_mpr_any _ ⟨hi, h1⟩)
            · by_cases h2 : i.1 = 2 * j'.1 + 1
              · exact Or.inr (Or.inl (Or.inl (Fin.ext (by dsimp [midSlot]; exact h2))))
              · by_cases h3 : i.1 = 2 * j'.1 + 2
                · exact Or.inr (Or.inl (Or.inr (Fin.ext (by dsimp [spineSlot]; omega))))
                · exact Or.inr (Or.inr (mem_filter_mpr_any _ ⟨hi, by omega⟩))
          · rintro (h1 | (rfl | rfl) | h3)
            · exact (mem_filter_mp_any _ h1).1
            · refine mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp [midSlot]; omega, ?_⟩
              cases r' with | tier0 _ _ _ => dsimp [midSlot]; omega | tier1 _ _ _ => dsimp [midSlot]; omega | tier2 _ _ _ => trivial
            · refine mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp [spineSlot]; omega, ?_⟩
              cases r' with | tier0 _ _ _ => dsimp [spineSlot]; omega | tier1 _ _ _ => dsimp [spineSlot]; omega | tier2 _ _ _ => trivial
            · exact (mem_filter_mp_any _ h3).1
        have hD1 : Disjoint S1 (S2 ∪ S3) := Finset.disjoint_left.mpr fun i h1 h2 => by
          have := (Finset.mem_filter.mp h1).2
          rcases Finset.mem_union.mp h2 with h2a | h2b
          · rcases Finset.mem_insert.mp h2a with rfl | h2c
            · dsimp [midSlot] at this; omega
            · rw [Finset.mem_singleton.mp h2c] at this; dsimp [spineSlot] at this; omega
          · have := (Finset.mem_filter.mp h2b).2; omega
        have hD2 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun i h1 h2 => by
          have := (Finset.mem_filter.mp h2).2
          rcases Finset.mem_insert.mp h1 with rfl | h1c
          · dsimp [midSlot] at this; omega
          · rw [Finset.mem_singleton.mp h1c] at this; dsimp [spineSlot] at this; omega
        change _ = ∏ i ∈ S_all, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' r'.template.region i
        rw [hPart]; erw [Finset.prod_union hD1, Finset.prod_union hD2]
        have hP1 : ∏ i ∈ walkFreeSlots (∅ : Finset (Fin j'.1)), slotWtAt hn M_dir RB2 k m_micro D₀ j'.1 P_pre reg_pre i =
            ∏ i ∈ S1, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' r'.template.region i :=
          Finset.prod_bij (fun i _ => ⟨i.1, by have := i.2; omega⟩)
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1,
              by have hi2 := i.2; cases r' with | tier0 _ _ _ => dsimp; omega | tier1 _ _ _ => dsimp; omega | tier2 _ _ _ => trivial⟩, by have := i.2; dsimp; omega⟩)
            (fun i₁ _ i₂ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; exact this))
            (fun y hy => ⟨⟨y.1, by have := (Finset.mem_filter.mp hy).2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.1, fun _ h => (Finset.notMem_empty _ h).elim⟩, Fin.ext rfl⟩)
            (fun i _ => by
              unfold slotWtAt; dsimp [reg_pre]; refine ite_congr_prop_any ?_; constructor
              · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t.1, by omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [midSlot])⟩
              · rintro ⟨t, ht, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
                exact ⟨⟨t.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hEqT : (⟨t.1, by have := i.2; omega⟩ : Fin m') = t := Fin.ext rfl; rwa [hEqT]⟩, Fin.ext (by dsimp [midSlot]; omega)⟩)
        have hP2 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region (midSlot j'))) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region (spineSlot j'.succ))) =
            ∏ i ∈ S2, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' r'.template.region i := by
          dsimp only [S2]
          rw [Finset.prod_pair (fun h => by have := congrArg Fin.val h; dsimp [midSlot, spineSlot] at this; omega)]
          unfold slotWtAt
          rw [if_neg (by rintro ⟨t, ht, hEq⟩; apply hj'NP; have hEqT : j' = t := Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega); rwa [hEqT]),
              if_neg (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)]
        have hP3 : ∏ i ∈ S_suf_r',
              slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i =
            ∏ i ∈ S3, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' r'.template.region i :=
          Finset.prod_bij (fun i _ => ⟨i.1 + 2 * j'.1 + 2, by have := i.2; omega⟩)
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega,
              by have h2 := (Finset.mem_filter.mp hi).2.2; cases r' with | tier0 _ _ _ => dsimp at h2 ⊢; omega | tier1 _ _ _ => dsimp at h2 ⊢; omega | tier2 _ _ _ => trivial⟩,
              by have := (Finset.mem_filter.mp hi).2.1; dsimp; omega⟩)
            (fun i₁ _ i₂ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega))
            (fun y hy => ⟨⟨y.1 - (2 * j'.1 + 2), by have := (Finset.mem_filter.mp hy).2; have := y.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hy).2; dsimp; omega,
                by have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.2; have hy2 := (Finset.mem_filter.mp hy).2; cases r' with | tier0 _ _ _ => dsimp at h2 ⊢; omega | tier1 _ _ _ => dsimp at h2 ⊢; omega | tier2 _ _ _ => trivial⟩,
              Fin.ext (by have := (Finset.mem_filter.mp hy).2; dsimp; omega)⟩)
            (fun i _ => by
              unfold slotWtAt; dsimp [reg_suf]; refine ite_congr_prop_any ?_; constructor
              · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t.1 + j'.1 + 1, by omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [midSlot]; omega)⟩
              · rintro ⟨t, ht, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
                exact ⟨⟨t.1 - j'.1 - 1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by have hEqT : (⟨t.1 - j'.1 - 1 + j'.1 + 1, by have := i.2; omega⟩ : Fin m') = t := Fin.ext (by dsimp; omega); rwa [hEqT]⟩, Fin.ext (by dsimp [midSlot]; omega)⟩)
        rw [hP1, hP2, hP3]; ring
      have hPowEq : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ j'.1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf = ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      have hMatchNN : 0 ≤ bdy2Factor n r' * 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2)) := by
        have hB2NN : 0 ≤ bdy2Factor n r' := by
          cases r' with
          | tier0 _ _ _ | tier1 _ _ _ => dsimp [bdy2Factor]; exact zero_le_one
          | tier2 _ L₂ _ => dsimp [bdy2Factor]; exact div_nonneg (mul_nonneg (by norm_num) hnPos.le) (by linarith [Nat.cast_nonneg (α := ℝ) (bdyLineHeight L₂)])
        have hPowNN : 0 ≤ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2) :=
          div_nonneg (pow_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hLogGe1])) _) (sq_nonneg _)
        exact mul_nonneg (mul_nonneg (mul_nonneg hB2NN (by norm_num)) (Nat.cast_nonneg _)) hPowNN
      have hFibNN : 0 ≤ ((64 * (K_ref : ℝ) * C_stk1) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region (midSlot j'))) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region (spineSlot j'.succ)))) *
          (C_same * (bdy2Factor n r' * 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2))) *
          ∏ i ∈ S_suf_r',
            slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i) :=
        mul_nonneg
          (mul_nonneg (mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCstk1)
              (div_nonneg zero_le_one hRB2Pos.le)) (mul_nonneg (sq_nonneg _) (by linarith only [hLogGe1])))
            (Real.exp_pos _).le) (Real.exp_pos _).le)
          (mul_nonneg (mul_nonneg hCsame0 hMatchNN)
            (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
      calc (Ga.card : ℝ)
          ≤ ∑ _g ∈ F_pre, _ := le_trans hPartP (Finset.sum_le_sum hFibG)
        _ = (F_pre.card : ℝ) * _ := (Finset.sum_const _).trans (nsmul_eq_mul _ _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hPreCard hFibNN
        _ = _ := by rw [← hProdSplit, ← hPowEq]; ring
    -- Sum `hPerA` over `a ∈ A_end` (`{v}` for tier0; `open ∩ L₁ ∩ reg₀` with `≤ 128 * n / (h₁ + 1) * q₀` for tier1/tier2)!
    have hPartA : (G.card : ℝ) ≤ ∑ a ∈ A_end, ((G.filter fun f => f (spineSlot (0 : Fin (m' + 1))) = a).card : ℝ) := by
      have hSub : G ⊆ A_end.biUnion fun a => G.filter fun f => f (spineSlot (0 : Fin (m' + 1))) = a := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfGeo, hfAct, _⟩
        rcases (Finset.mem_filter.mp hfGeo).2 with ⟨_, hBdy, hReg, _, _, _⟩
        refine Finset.mem_biUnion.mpr ⟨f (spineSlot (0 : Fin (m' + 1))), ?_, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
        cases r' with
        | tier0 v z T => erw [hBdy.2.1]; exact Finset.mem_singleton_self v
        | tier1 L₁ z T =>
          have hM62 : 62 ≤ M := by dsimp only [m', ConResIdx.pathLen] at hm'61; omega
          have hOp := (isSlotActiveAt_spineSlot st P' 0 _).mp (hfAct (spineSlot 0) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by change ¬ (2 * 0 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩))
          exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hOp, hBdy.2.1⟩, hReg (spineSlot 0) (by change ¬ (2 * 0 = 2 * (M - 1)); omega)⟩
        | tier2 L₁ L₂ T =>
          have hOp := (isSlotActiveAt_spineSlot st P' 0 _).mp (hfAct (spineSlot 0) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩))
          exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hOp, hBdy.2.2.1⟩, hReg (spineSlot 0) (by simp [ConResIdx.isPinnedSlot])⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hCwPow : C_w ^ j'.1 ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 (by omega)
    cases r' with
    | tier0 v z T =>
      have hM61 : 61 ≤ M := by dsimp only [m', ConResIdx.pathLen] at hm'61; omega
      have hA1 : A_end = {v} := rfl
      rw [hA1, Finset.sum_singleton] at hPartA
      have hSetEq : (conFreeSlots (ConResIdx.tier0 (n := n) (M := M) v z T) ∅ : Finset (Fin (2 * m' + 1))) = S_all_r' := by
        ext i; constructor
        · intro hi; have hNP := (mem_filter_mp_any _ hi).2.1
          exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, (not_or.mp hNP).1, by dsimp only [m', ConResIdx.pathLen]; exact (not_or.mp hNP).2⟩
        · intro hi; rcases (mem_filter_mp_any _ hi).2 with ⟨h0, hL⟩
          exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, not_or.mpr ⟨h0, by dsimp only [m', ConResIdx.pathLen] at hL; exact hL⟩, fun _ h => (Finset.notMem_empty _ h).elim⟩
      have hFlEq : conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) v z T) =
          500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) := by
        unfold conResGeoFloor; dsimp only [m', ConResIdx.pathLen]
        (conv_rhs => rw [show M = (M - 2) + 2 by omega, pow_add]); field_simp [hnPos.ne'] <;> ring
      have hProdEq0 : (∏ i ∈ S_all_r', slotWtAt hn M_dir RB2 k m_micro D₀ m' P' T.region i) =
          ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) (M := M) v z T) ∅,
            slotWtAt hn M_dir RB2 k m_micro D₀ (ConResIdx.tier0 (n := n) (M := M) v z T).pathLen P' (ConResIdx.tier0 (n := n) (M := M) v z T).template.region i :=
        Finset.prod_congr hSetEq.symm fun _ _ => rfl
      have h1 := le_trans hPartA (hPerA v (Finset.mem_singleton_self v))
      have h1' : (G.card : ℝ) ≤ (64 * (K_ref : ℝ) * C_stk1 * C_same * C_w ^ j'.1) * (1 / (RB2 : ℝ)) *
          conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) v z T) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) (M := M) v z T) ∅,
            slotWtAt hn M_dir RB2 k m_micro D₀ (ConResIdx.tier0 (n := n) (M := M) v z T).pathLen P' (ConResIdx.tier0 (n := n) (M := M) v z T).template.region i := by
        refine h1.trans_eq ?_
        dsimp only [bdy2Factor, ConResIdx.pathLen, ConResIdx.template]; erw [one_mul, hFlEq, ← hProdEq0]
      have h1 := h1'
      have hCw0 : 0 ≤ C_w ^ j'.1 := pow_nonneg (by linarith only [hCwGe1]) _
      have hKCS0 : 0 ≤ (K_ref : ℝ) * C_stk1 * C_same := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) K_ref) hCstk1) hCsame0
      have hCLe : 64 * (K_ref : ℝ) * C_stk1 * C_same * C_w ^ j'.1 ≤ 16384 * (K_ref : ℝ) * C_stk1 * C_same * C_w ^ p.Mstk := by
        nlinarith [mul_le_mul_of_nonneg_left hCwPow hKCS0, mul_nonneg hKCS0 hCw0]
      exact le_trans h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe
        (div_nonneg zero_le_one hRB2Pos.le))
        (conResGeoFloor_pos (by omega) _).le) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
    | tier1 L₁ z T =>
      have hM62 : 62 ≤ M := by dsimp only [m', ConResIdx.pathLen] at hm'61; omega
      have hL0 := hLive' (spineSlot 0) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by change ¬ (2 * 0 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
      have hACard : (A_end.card : ℝ) ≤ 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0))) :=
        open_bdyLinePts_inter_region_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy hVal' _ hL0.1 hL0.2
      have hProd0 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0))) *
          (∏ i ∈ S_all_r', slotWtAt hn M_dir RB2 k m_micro D₀ m' P' T.region i) =
          ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' T.region i := by
        have hSet : (conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅ : Finset (Fin (2 * m' + 1))) =
            insert (spineSlot (0 : Fin (m' + 1))) S_all_r' := by
          ext i; erw [Finset.mem_insert]; constructor
          · intro hi; have hL : i.1 ≠ 2 * (M - 1) := (mem_filter_mp_any _ hi).2.1
            by_cases h0 : i.1 = 0
            · exact Or.inl (Fin.ext (by dsimp [spineSlot]; exact h0))
            · exact Or.inr (mem_filter_mpr_any _ ⟨Finset.mem_univ _, h0, by dsimp only [m', ConResIdx.pathLen]; exact hL⟩)
          · rintro (rfl | hi)
            · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by change ¬ (2 * 0 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
            · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by have hL := (mem_filter_mp_any _ hi).2.2; dsimp only [m', ConResIdx.pathLen] at hL; exact hL, fun _ h => (Finset.notMem_empty _ h).elim⟩
        have hNM : spineSlot (0 : Fin (m' + 1)) ∉ S_all_r' := fun h =>
          (mem_filter_mp_any _ h).2.1 (by dsimp [spineSlot])
        symm; refine (Finset.prod_congr hSet (fun _ _ => rfl)).trans ?_
        erw [Finset.prod_insert hNM, slotWtAt_spineSlot]; rfl
      have hFlEq : conResGeoFloor (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ z T) =
          (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) := by
        unfold conResGeoFloor; dsimp only [m', ConResIdx.pathLen]
        (conv_rhs => rw [show M - 1 = (M - 3) + 2 by omega, pow_add])
        have hL1p : (0 : ℝ) < (bdyLineHeight L₁ : ℝ) + 1 := by positivity
        field_simp [hnPos.ne', hL1p.ne'] <;> ring
      have hCw0 : 0 ≤ C_w ^ j'.1 := pow_nonneg (by linarith only [hCwGe1]) _
      have hKCS0 : 0 ≤ (K_ref : ℝ) * C_stk1 * C_same := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) K_ref) hCstk1) hCsame0
      have hPerANN : 0 ≤ (64 * (K_ref : ℝ) * C_stk1 * C_same * C_w ^ j'.1) * (1 / (RB2 : ℝ)) *
          (bdy2Factor n (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ z T) *
            500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2))) *
          ∏ i ∈ S_all_r', slotWtAt hn M_dir RB2 k m_micro D₀ m' P' T.region i := by
        dsimp only [bdy2Factor]
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCstk1) hCsame0) hCw0)
              (div_nonneg zero_le_one hRB2Pos.le))
            (mul_nonneg (mul_nonneg (mul_nonneg zero_le_one (by norm_num)) (Nat.cast_nonneg _))
              (div_nonneg (pow_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hLogGe1])) _) (sq_nonneg _))))
          (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
      calc (G.card : ℝ)
          ≤ ∑ _a ∈ A_end, _ := le_trans hPartA (Finset.sum_le_sum hPerA)
        _ = (A_end.card : ℝ) * _ := (Finset.sum_const _).trans (nsmul_eq_mul _ _)
        _ ≤ (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0)))) * _ :=
            mul_le_mul_of_nonneg_right hACard hPerANN
        _ = (6144 * (K_ref : ℝ) * C_stk1 * C_same * C_w ^ j'.1) * (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier1 L₁ z T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' T.region i := by
            dsimp only [bdy2Factor, ConResIdx.pathLen, ConResIdx.template]; erw [← hProd0, hFlEq]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by nlinarith [mul_le_mul_of_nonneg_left hCwPow hKCS0, mul_nonneg hKCS0 hCw0]) (div_nonneg zero_le_one hRB2Pos.le))
            (conResGeoFloor_pos (by omega) _).le) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
    | tier2 L₁ L₂ T =>
      have hM63 : 63 ≤ M := by dsimp only [m', ConResIdx.pathLen] at hm'61; omega
      have hL0 := hLive' (spineSlot 0) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
        (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
      have hACard : (A_end.card : ℝ) ≤ 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0))) :=
        open_bdyLinePts_inter_region_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy hVal'.1 _ hL0.1 hL0.2
      have hProd0 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0))) *
          (∏ i ∈ S_all_r', slotWtAt hn M_dir RB2 k m_micro D₀ m' P' T.region i) =
          ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' T.region i := by
        have hSet : (conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅ : Finset (Fin (2 * m' + 1))) =
            insert (spineSlot (0 : Fin (m' + 1))) S_all_r' := by
          ext i; erw [Finset.mem_insert]; constructor
          · intro _
            by_cases h0 : i.1 = 0
            · exact Or.inl (Fin.ext (by dsimp [spineSlot]; exact h0))
            · exact Or.inr (mem_filter_mpr_any _ ⟨Finset.mem_univ _, h0, trivial⟩)
          · intro _; exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, not_false, fun _ h => (Finset.notMem_empty _ h).elim⟩
        have hNM : spineSlot (0 : Fin (m' + 1)) ∉ S_all_r' := fun h =>
          (mem_filter_mp_any _ h).2.1 (by dsimp [spineSlot])
        symm; refine (Finset.prod_congr hSet (fun _ _ => rfl)).trans ?_
        erw [Finset.prod_insert hNM, slotWtAt_spineSlot]; rfl
      have hFlEq : conResGeoFloor (ConResIdx.tier2 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ L₂ T) =
          ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (2 * (n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) := by
        unfold conResGeoFloor; dsimp only [m', ConResIdx.pathLen]
        (conv_rhs => rw [show M - 2 = (M - 4) + 2 by omega, pow_add])
        have hL1p : (0 : ℝ) < (bdyLineHeight L₁ : ℝ) + 1 := by positivity
        have hL2p : (0 : ℝ) < (bdyLineHeight L₂ : ℝ) + 1 := by positivity
        field_simp [hnPos.ne', hL1p.ne', hL2p.ne'] <;> ring
      have hCw0 : 0 ≤ C_w ^ j'.1 := pow_nonneg (by linarith only [hCwGe1]) _
      have hKCS0 : 0 ≤ (K_ref : ℝ) * C_stk1 * C_same := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) K_ref) hCstk1) hCsame0
      have hPerANN : 0 ≤ (64 * (K_ref : ℝ) * C_stk1 * C_same * C_w ^ j'.1) * (1 / (RB2 : ℝ)) *
          (bdy2Factor n (ConResIdx.tier2 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ L₂ T) *
            500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2))) *
          ∏ i ∈ S_all_r', slotWtAt hn M_dir RB2 k m_micro D₀ m' P' T.region i := by
        dsimp only [bdy2Factor]
        have hB2 : 0 ≤ 2 * (n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1) :=
          div_nonneg (mul_nonneg (by norm_num) hnPos.le) (by linarith [Nat.cast_nonneg (α := ℝ) (bdyLineHeight L₂)])
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCstk1) hCsame0) hCw0)
              (div_nonneg zero_le_one hRB2Pos.le))
            (mul_nonneg (mul_nonneg (mul_nonneg hB2 (by norm_num)) (Nat.cast_nonneg _))
              (div_nonneg (pow_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hLogGe1])) _) (sq_nonneg _))))
          (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
      calc (G.card : ℝ)
          ≤ ∑ _a ∈ A_end, _ := le_trans hPartA (Finset.sum_le_sum hPerA)
        _ = (A_end.card : ℝ) * _ := (Finset.sum_const _).trans (nsmul_eq_mul _ _)
        _ ≤ (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0)))) * _ :=
            mul_le_mul_of_nonneg_right hACard hPerANN
        _ = (12288 * (K_ref : ℝ) * C_stk1 * C_same * C_w ^ j'.1) * (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier2 L₁ L₂ T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' T.region i := by
            dsimp only [bdy2Factor, ConResIdx.pathLen, ConResIdx.template]; erw [← hProd0, hFlEq]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by nlinarith [mul_le_mul_of_nonneg_left hCwPow hKCS0, mul_nonneg hKCS0 hCw0]) (div_nonneg zero_le_one hRB2Pos.le))
            (conResGeoFloor_pos (by omega) _).le) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)

set_option maxHeartbeats 4800000 in
/-- Helper: counting `f ∈ conResGeo r` (at `M = p.Mstk`) active for `P_old'` whose triple `j_mid`
    (with `j_mid ∉ P_old'`) contains some `p ∈ st.placed` on its Band-3 line, saving `1 / RB2`
    using `card_geoWalk_le` + `StkDepth1BoundAt` + `open_primLinePts_inter_region_le` + `ConTierBoundAt`
    across `M' ∈ [p.Maux, p.Mstk]`! -/
private theorem card_conBase_sameTrip_placed_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hConAll : ∀ M' : ℕ, certScheduleBaseActual.Maux ≤ M' → M' ≤ certScheduleBaseActual.Mstk →
      ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M' hm C_con k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hrLen : 3 * certScheduleBaseActual.Maux + 4 ≤ r.pathLen)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old' : Finset (Fin r.pathLen)) (j_mid : Fin r.pathLen) (hjNotPl : j_mid ∉ P_old')
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old', i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let C_w : ℝ := max 64 C_stk1
    let C_same : ℝ := (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old' i (f i)) ∧
        ∃ p₀ ∈ st.placed, Collinear (Process.toZ p₀) (Process.toZ (f (spineSlot j_mid.castSucc)))
          (Process.toZ (f (spineSlot j_mid.succ)))).card : ℝ) ≤
      (16384 * (K_ref : ℝ) * C_stk1 * C_same * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old' r.template.region i := by
  intro hn p D K_ref C_w C_same
  have hM60 : 60 ≤ p.Maux := p.Maux_ge_60
  have hMstkEq : p.Mstk = 3 * p.Maux + 6 := rfl
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCsame0 : 0 ≤ C_same := by dsimp [C_same]; positivity
  set F := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old' i (f i)) ∧
    ∃ p₀ ∈ st.placed, Collinear (Process.toZ p₀) (Process.toZ (f (spineSlot j_mid.castSucc)))
      (Process.toZ (f (spineSlot j_mid.succ)))
  by_cases hFEmp : F = ∅
  · rw [hFEmp, Finset.card_empty, Nat.cast_zero]
    have hFl := (conResGeoFloor_pos (by omega) r).le
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFEmp
  have hNEGeo : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).Nonempty := ⟨f₀, (Finset.mem_filter.mp hf₀).1⟩
  have hValBdy := conResGeo_nonempty_validBdy hn hm r hNEGeo
  have hTripPlaced := card_sameTrip_single_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy
  have hLeftHalf := card_conBase_sameTrip_placed_leftHalf_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMLo hMHi hCstk1 hCcon hDisj hHS hStk1 hConAll hQSlLo hMomMicro hMomBdy
  dsimp only at hTripPlaced hLeftHalf
  -- Dispatch: either `p.Maux ≤ r.pathLen - 1 - j_mid.1` (direct `hLeftHalf`) or `p.Maux ≤ j_mid.1` (reverse `f`!)!
  by_cases hLeft : p.Maux ≤ r.pathLen - 1 - j_mid.1
  · have hBL0 : ConResBdyLive r st := by cases r <;> exact hBdyLive
    exact hLeftHalf r hNEGeo hBL0 P_old' j_mid hjNotPl hLeft hLive
  · -- Right half (`p.Maux ≤ j_mid.1` since `r.pathLen ≥ 3 * p.Maux + 4`!):
    have hjGe : p.Maux ≤ j_mid.1 := by have hLen := hrLen; cases r <;> (dsimp only [ConResIdx.pathLen, p] at hLen hLeft ⊢; omega)
    cases r with
    | tier0 v z T =>
      have hM184 : 3 * p.Maux + 4 ≤ M := hrLen
      have hj2 : j_mid.1 < M := j_mid.2
      let revI : Fin (2 * M + 1) → Fin (2 * M + 1) := fun i => ⟨2 * M - i.1, by have := i.2; omega⟩
      let P_rev : Finset (Fin M) := Finset.univ.filter fun t => (⟨M - 1 - t.1, by have := t.2; omega⟩ : Fin M) ∈ P_old'
      let T_rev : Band3PathTemplateRes p.R0 M_dir m_micro D₀ M :=
        { midPlaced := fun t => T.midPlaced ⟨M - 1 - t.1, by have := t.2; omega⟩
          region := fun i => T.region (revI i), sig := fun i => T.sig (revI i) }
      let r_rev : ConResIdx n p.R0 M_dir m_micro D₀ M := ConResIdx.tier0 z v T_rev
      let j_rev : Fin M := ⟨M - 1 - j_mid.1, by omega⟩
      have hInjR : Function.Injective (fun (f : Fin (2 * M + 1) → Fin n × Fin n) i => f (revI i)) := fun f₁ f₂ hEq => by
        funext i; have := congrFun hEq (revI i); dsimp only at this; have hInv : revI (revI i) = i := Fin.ext (by dsimp [revI]; have := i.2; omega); rwa [hInv] at this
      have hSubR : F.image (fun f i => f (revI i)) ⊆
          (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_rev).filter fun g =>
            (∀ i ∈ conFreeSlots r_rev ∅, IsSlotActiveAt st P_rev i (g i)) ∧
            ∃ p₀ ∈ st.placed, Collinear (Process.toZ p₀) (Process.toZ (g (spineSlot j_rev.castSucc)))
              (Process.toZ (g (spineSlot j_rev.succ))) := by
        intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, p₀, hpPl, hpCol⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨hvz, hf0, hfL⟩, hReg, hR0P, hTrip, hDist⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
        · unfold conResGeo; dsimp only [r_rev, ConResIdx.pathLen]
          exact mem_filter_mpr_any _ ⟨Finset.mem_univ _,
            fun x₁ x₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [revI] at this; have := x₁.2; have := x₂.2; omega),
            ⟨hvz.symm, by dsimp only; exact (congrArg f (Fin.ext (by dsimp [revI, spineSlot]; try omega))).trans hfL,
             by dsimp only; exact (congrArg f (Fin.ext (by dsimp [revI, spineSlot]; try omega))).trans hf0⟩,
            fun i hNP => hReg (revI i) (by have hi2 : i.1 < 2 * M + 1 := i.2; have hpin : i.1 ≠ 0 ∧ i.1 ≠ 2 * M := not_or.mp hNP; exact not_or.mpr ⟨by dsimp [revI]; omega, by dsimp [revI]; omega⟩),
            fun x₁ x₂ hne hNP => hR0P (revI x₁) (revI x₂) (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [revI] at this; have := x₁.2; have := x₂.2; omega)))
              (fun ⟨hp1, hp2⟩ => hNP ⟨by dsimp only [ConResIdx.isPinnedSlot, revI] at hp1 ⊢; have := x₁.2; omega, by dsimp only [ConResIdx.isPinnedSlot, revI] at hp2 ⊢; have := x₂.2; omega⟩),
            fun t => by
              have ht2 : t.1 < M := t.2
              have hT := hTrip ⟨M - 1 - t.1, by dsimp only [ConResIdx.pathLen]; omega⟩
              have h1' : revI (spineSlot t.castSucc) = spineSlot (⟨M - 1 - t.1, by omega⟩ : Fin M).succ := Fin.ext (by dsimp [revI, spineSlot]; omega)
              have h2' : revI (midSlot t) = midSlot ⟨M - 1 - t.1, by omega⟩ := Fin.ext (by dsimp [revI, midSlot]; omega)
              have h3' : revI (spineSlot t.succ) = spineSlot (⟨M - 1 - t.1, by omega⟩ : Fin M).castSucc := Fin.ext (by dsimp [revI, spineSlot]; omega)
              dsimp only; rw [h1', h2', h3']; refine ⟨(collinear_symm_123 hT.1).2.2.1, ?_⟩; rw [bdyLineHeight_symm]; exact hT.2,
            fun t₁ t₂ hne => by
              have ht1 : t₁.1 < M := t₁.2; have ht2 : t₂.1 < M := t₂.2
              have hD := hDist ⟨M - 1 - t₁.1, by dsimp only [ConResIdx.pathLen]; omega⟩ ⟨M - 1 - t₂.1, by dsimp only [ConResIdx.pathLen]; omega⟩
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              have h1' : revI (spineSlot t₁.castSucc) = spineSlot (⟨M - 1 - t₁.1, by omega⟩ : Fin M).succ := Fin.ext (by dsimp [revI, spineSlot]; omega)
              have h2' : revI (spineSlot t₁.succ) = spineSlot (⟨M - 1 - t₁.1, by omega⟩ : Fin M).castSucc := Fin.ext (by dsimp [revI, spineSlot]; omega)
              have h3' : revI (spineSlot t₂.castSucc) = spineSlot (⟨M - 1 - t₂.1, by omega⟩ : Fin M).succ := Fin.ext (by dsimp [revI, spineSlot]; omega)
              have h4' : revI (spineSlot t₂.succ) = spineSlot (⟨M - 1 - t₂.1, by omega⟩ : Fin M).castSucc := Fin.ext (by dsimp [revI, spineSlot]; omega)
              dsimp only; rw [h1', h2', h3', h4']; rcases hD with hN | hN; exact Or.inr fun hc => hN (collinear_symm_123 hc).1; exact Or.inl fun hc => hN (collinear_symm_123 hc).1⟩
        · intro i hi
          have hi2 : i.1 < 2 * M + 1 := i.2
          have hA := hfAct (revI i) (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
            by have hpin : i.1 ≠ 0 ∧ i.1 ≠ 2 * M := not_or.mp (mem_filter_mp_any _ hi).2.1; exact not_or.mpr ⟨by dsimp [revI]; omega, by dsimp [revI]; omega⟩,
            fun _ h => (Finset.notMem_empty _ h).elim⟩)
          have hIff : (∃ t ∈ P_rev, i = midSlot t) ↔ (∃ t ∈ P_old', revI i = midSlot t) := by
            constructor
            · rintro ⟨t, ht, rfl⟩; exact ⟨⟨M - 1 - t.1, by dsimp only [ConResIdx.pathLen]; have := t.2; omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [revI, midSlot]; have := t.2; omega)⟩
            · rintro ⟨t, ht, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [revI, midSlot] at hv
              have hSub : (⟨M - 1 - (M - 1 - t.1), by have := t.2; omega⟩ : Fin M) = t := Fin.ext (by dsimp; have := t.2; omega)
              exact ⟨⟨M - 1 - t.1, by have := t.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hSub]⟩, Fin.ext (by dsimp [midSlot]; have := t.2; omega)⟩
          exact isSlotActiveAt_of_iff hIff hA
        · refine ⟨p₀, hpPl, ?_⟩
          have h1' : revI (spineSlot j_rev.castSucc) = spineSlot j_mid.succ := Fin.ext (by dsimp [revI, j_rev, spineSlot]; omega)
          have h2' : revI (spineSlot j_rev.succ) = spineSlot j_mid.castSucc := Fin.ext (by dsimp [revI, j_rev, spineSlot]; omega)
          dsimp only; erw [h1', h2']; exact (collinear_symm_123 hpCol).2.1
      have hNEr : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_rev).Nonempty :=
        ⟨fun i => f₀ (revI i), (Finset.mem_filter.mp (hSubR (Finset.mem_image.mpr ⟨f₀, hf₀, rfl⟩))).1⟩
      have hB := hLeftHalf r_rev hNEr (by dsimp only [ConResBdyLive]; exact ⟨hBdyLive.2, hBdyLive.1⟩) P_rev j_rev
        (fun h => hjNotPl (by have hSub : (⟨M - 1 - j_rev.1, by omega⟩ : Fin M) = j_mid := Fin.ext (by dsimp [j_rev]; omega); have := (Finset.mem_filter.mp h).2; rwa [hSub] at this))
        (by dsimp [r_rev, ConResIdx.pathLen, j_rev]; omega) (fun i hi hNP => by
          have hi2 : i.1 < 2 * M + 1 := i.2
          refine hLive (revI i) (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
            by have hpin : i.1 ≠ 0 ∧ i.1 ≠ 2 * M := not_or.mp (mem_filter_mp_any _ hi).2.1; exact not_or.mpr ⟨by dsimp [revI]; omega, by dsimp [revI]; omega⟩,
            fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
          rintro ⟨t, ht, hEq⟩; apply hNP; have hv := congrArg Fin.val hEq; dsimp [revI, midSlot] at hv
          have hSub : (⟨M - 1 - (M - 1 - t.1), by have := t.2; omega⟩ : Fin M) = t := Fin.ext (by dsimp; have := t.2; omega)
          exact ⟨⟨M - 1 - t.1, by have := t.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hSub]⟩, Fin.ext (by dsimp [midSlot]; have := t.2; omega)⟩)
      have hProdR : ∏ i ∈ conFreeSlots r_rev ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_rev T_rev.region i =
          ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old' T.region i :=
        Finset.prod_bij (fun i _ => revI i)
          (fun i hi => mem_filter_mpr_any _ ⟨Finset.mem_univ _, by have hi2 : i.1 < 2 * M + 1 := i.2; have hpin : i.1 ≠ 0 ∧ i.1 ≠ 2 * M := not_or.mp (mem_filter_mp_any _ hi).2.1; exact not_or.mpr ⟨by dsimp [revI]; omega, by dsimp [revI]; omega⟩, fun _ h => (Finset.notMem_empty _ h).elim⟩)
          (fun i₁ _ i₂ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp [revI] at this; have hi1 : i₁.1 < 2 * M + 1 := i₁.2; have hi2 : i₂.1 < 2 * M + 1 := i₂.2; omega))
          (fun j hj => ⟨revI j, mem_filter_mpr_any _ ⟨Finset.mem_univ _, by have hj2 : j.1 < 2 * M + 1 := j.2; have hpin : j.1 ≠ 0 ∧ j.1 ≠ 2 * M := not_or.mp (mem_filter_mp_any _ hj).2.1; exact not_or.mpr ⟨by dsimp [revI]; omega, by dsimp [revI]; omega⟩, fun _ h => (Finset.notMem_empty _ h).elim⟩, Fin.ext (by dsimp [revI]; have hj2' : j.1 < 2 * M + 1 := j.2; omega)⟩)
          (fun i _ => by
            have hi2 : i.1 < 2 * M + 1 := i.2
            unfold slotWtAt; dsimp [T_rev]; refine ite_congr_prop_any ?_; constructor
            · rintro ⟨t, ht, rfl⟩; exact ⟨⟨M - 1 - t.1, by have := t.2; omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [revI, midSlot]; have := t.2; omega)⟩
            · rintro ⟨t, ht, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [revI, midSlot] at hv
              have hSub : (⟨M - 1 - (M - 1 - t.1), by have := t.2; omega⟩ : Fin M) = t := Fin.ext (by dsimp; have := t.2; omega)
              exact ⟨⟨M - 1 - t.1, by have := t.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hSub]⟩, Fin.ext (by dsimp [midSlot]; have := t.2; omega)⟩)
      have hFlR : conResGeoFloor r_rev = conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) v z T) := rfl
      dsimp only [r_rev, ConResIdx.pathLen, ConResIdx.template] at hB
      erw [hProdR, hFlR] at hB
      exact le_trans (Nat.cast_le (α := ℝ).mpr (by rw [← Finset.card_image_of_injective F hInjR]; exact Finset.card_le_card hSubR)) hB
    | tier2 L₁ L₂ T =>
      let m2 := M - 2
      have hm2Lo : 3 * p.Maux + 4 ≤ m2 := hrLen
      have hj2 : j_mid.1 < m2 := j_mid.2
      let revI : Fin (2 * m2 + 1) → Fin (2 * m2 + 1) := fun i => ⟨2 * m2 - i.1, by have := i.2; omega⟩
      let P_rev : Finset (Fin m2) := Finset.univ.filter fun t => (⟨m2 - 1 - t.1, by have := t.2; omega⟩ : Fin m2) ∈ P_old'
      let T_rev : Band3PathTemplateRes p.R0 M_dir m_micro D₀ m2 :=
        { midPlaced := fun t => T.midPlaced ⟨m2 - 1 - t.1, by have := t.2; omega⟩
          region := fun i => T.region (revI i), sig := fun i => T.sig (revI i) }
      let r_rev : ConResIdx n p.R0 M_dir m_micro D₀ M := ConResIdx.tier2 L₂ L₁ T_rev
      let j_rev : Fin m2 := ⟨m2 - 1 - j_mid.1, by omega⟩
      have hInjR : Function.Injective (fun (f : Fin (2 * m2 + 1) → Fin n × Fin n) i => f (revI i)) := fun f₁ f₂ hEq => by
        funext i; have := congrFun hEq (revI i); dsimp only at this; have hInv : revI (revI i) = i := Fin.ext (by dsimp [revI]; have := i.2; omega); rwa [hInv] at this
      have hSubR : F.image (fun f i => f (revI i)) ⊆
          (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_rev).filter fun g =>
            (∀ i ∈ conFreeSlots r_rev ∅, IsSlotActiveAt st P_rev i (g i)) ∧
            ∃ p₀ ∈ st.placed, Collinear (Process.toZ p₀) (Process.toZ (g (spineSlot j_rev.castSucc)))
              (Process.toZ (g (spineSlot j_rev.succ))) := by
        intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, p₀, hpPl, hpCol⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨hV1, hV2, hf0, hfL, hNo⟩, hReg, hR0P, hTrip, hDist⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
        · unfold conResGeo; dsimp only [r_rev, ConResIdx.pathLen]
          exact mem_filter_mpr_any _ ⟨Finset.mem_univ _,
            fun x₁ x₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [revI] at this; have := x₁.2; have := x₂.2; omega),
            ⟨hV2, hV1, by have hE : revI (spineSlot (0 : Fin (m2 + 1))) = spineSlot (Fin.last m2) := Fin.ext (by dsimp [revI, spineSlot]); dsimp only; erw [hE]; exact hfL,
             by have hE : revI (spineSlot (Fin.last m2)) = spineSlot (0 : Fin (m2 + 1)) := Fin.ext (by dsimp [revI, spineSlot]; omega); dsimp only; erw [hE]; exact hf0,
             fun t => by
               have ht2 : t.1 < m2 := t.2
               have hN := hNo ⟨m2 - 1 - t.1, by omega⟩
               have h1' : revI (spineSlot t.castSucc) = spineSlot (⟨m2 - 1 - t.1, by omega⟩ : Fin m2).succ := Fin.ext (by dsimp [revI, spineSlot]; omega)
               have h2' : revI (spineSlot t.succ) = spineSlot (⟨m2 - 1 - t.1, by omega⟩ : Fin m2).castSucc := Fin.ext (by dsimp [revI, spineSlot]; omega)
               dsimp only; erw [h1', h2']; exact ⟨fun ⟨a, b⟩ => hN.2 ⟨b, a⟩, fun ⟨a, b⟩ => hN.1 ⟨b, a⟩⟩⟩,
            fun i _ => hReg (revI i) (by simp [ConResIdx.isPinnedSlot]),
            fun x₁ x₂ hne _ => hR0P (revI x₁) (revI x₂) (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [revI] at this; have hx1 : x₁.1 < 2 * m2 + 1 := x₁.2; have hx2 : x₂.1 < 2 * m2 + 1 := x₂.2; omega))) (by simp [ConResIdx.isPinnedSlot]),
            fun t => by
              have ht2 : t.1 < m2 := t.2
              have hT := hTrip ⟨m2 - 1 - t.1, by dsimp only [ConResIdx.pathLen]; omega⟩
              have h1' : revI (spineSlot t.castSucc) = spineSlot (⟨m2 - 1 - t.1, by omega⟩ : Fin m2).succ := Fin.ext (by dsimp [revI, spineSlot]; omega)
              have h2' : revI (midSlot t) = midSlot ⟨m2 - 1 - t.1, by omega⟩ := Fin.ext (by dsimp [revI, midSlot]; omega)
              have h3' : revI (spineSlot t.succ) = spineSlot (⟨m2 - 1 - t.1, by omega⟩ : Fin m2).castSucc := Fin.ext (by dsimp [revI, spineSlot]; omega)
              dsimp only; rw [h1', h2', h3']; refine ⟨(collinear_symm_123 hT.1).2.2.1, ?_⟩; rw [bdyLineHeight_symm]; exact hT.2,
            fun t₁ t₂ hne => by
              have ht1 : t₁.1 < m2 := t₁.2; have ht2 : t₂.1 < m2 := t₂.2
              have hD := hDist ⟨m2 - 1 - t₁.1, by dsimp only [ConResIdx.pathLen]; omega⟩ ⟨m2 - 1 - t₂.1, by dsimp only [ConResIdx.pathLen]; omega⟩
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              have h1' : revI (spineSlot t₁.castSucc) = spineSlot (⟨m2 - 1 - t₁.1, by omega⟩ : Fin m2).succ := Fin.ext (by dsimp [revI, spineSlot]; omega)
              have h2' : revI (spineSlot t₁.succ) = spineSlot (⟨m2 - 1 - t₁.1, by omega⟩ : Fin m2).castSucc := Fin.ext (by dsimp [revI, spineSlot]; omega)
              have h3' : revI (spineSlot t₂.castSucc) = spineSlot (⟨m2 - 1 - t₂.1, by omega⟩ : Fin m2).succ := Fin.ext (by dsimp [revI, spineSlot]; omega)
              have h4' : revI (spineSlot t₂.succ) = spineSlot (⟨m2 - 1 - t₂.1, by omega⟩ : Fin m2).castSucc := Fin.ext (by dsimp [revI, spineSlot]; omega)
              dsimp only; rw [h1', h2', h3', h4']; rcases hD with hN | hN; exact Or.inr fun hc => hN (collinear_symm_123 hc).1; exact Or.inl fun hc => hN (collinear_symm_123 hc).1⟩
        · intro i _
          have hi2 : i.1 < 2 * m2 + 1 := i.2
          have hA := hfAct (revI i) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
          have hIff : (∃ t ∈ P_rev, i = midSlot t) ↔ (∃ t ∈ P_old', revI i = midSlot t) := by
            constructor
            · rintro ⟨t, ht, rfl⟩; exact ⟨⟨m2 - 1 - t.1, by dsimp only [ConResIdx.pathLen]; have := t.2; omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [revI, midSlot]; have := t.2; omega)⟩
            · rintro ⟨t, ht, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [revI, midSlot] at hv
              have hSub : (⟨m2 - 1 - (m2 - 1 - t.1), by have := t.2; omega⟩ : Fin m2) = t := Fin.ext (by dsimp; have := t.2; omega)
              exact ⟨⟨m2 - 1 - t.1, by have := t.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hSub]⟩, Fin.ext (by dsimp [midSlot]; have := t.2; omega)⟩
          exact isSlotActiveAt_of_iff hIff hA
        · refine ⟨p₀, hpPl, ?_⟩
          have h1' : revI (spineSlot j_rev.castSucc) = spineSlot j_mid.succ := Fin.ext (by dsimp [revI, j_rev, spineSlot]; omega)
          have h2' : revI (spineSlot j_rev.succ) = spineSlot j_mid.castSucc := Fin.ext (by dsimp [revI, j_rev, spineSlot]; omega)
          dsimp only; erw [h1', h2']; exact (collinear_symm_123 hpCol).2.1
      have hNEr : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_rev).Nonempty :=
        ⟨fun i => f₀ (revI i), (Finset.mem_filter.mp (hSubR (Finset.mem_image.mpr ⟨f₀, hf₀, rfl⟩))).1⟩
      have hB := hLeftHalf r_rev hNEr (by dsimp only [ConResBdyLive]; exact ⟨hBdyLive.2, hBdyLive.1⟩) P_rev j_rev
        (fun h => hjNotPl (by have hSub : (⟨m2 - 1 - j_rev.1, by omega⟩ : Fin m2) = j_mid := Fin.ext (by dsimp [j_rev]; omega); have := (Finset.mem_filter.mp h).2; rwa [hSub] at this))
        (by dsimp [r_rev, ConResIdx.pathLen, j_rev, m2]; omega) (fun i _ hNP => by
          have hi2 : i.1 < 2 * m2 + 1 := i.2
          refine hLive (revI i) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
          rintro ⟨t, ht, hEq⟩; apply hNP; have hv := congrArg Fin.val hEq; dsimp [revI, midSlot] at hv
          have hSub : (⟨m2 - 1 - (m2 - 1 - t.1), by have := t.2; omega⟩ : Fin m2) = t := Fin.ext (by dsimp; have := t.2; omega)
          exact ⟨⟨m2 - 1 - t.1, by have := t.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hSub]⟩, Fin.ext (by dsimp [midSlot]; have := t.2; omega)⟩)
      have hProdR : ∏ i ∈ conFreeSlots r_rev ∅, slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_rev T_rev.region i =
          ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_old' T.region i :=
        Finset.prod_bij (fun i _ => revI i)
          (fun _ _ => mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [r_rev, ConResIdx.isPinnedSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
          (fun i₁ _ i₂ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp [revI] at this; have hi1 : i₁.1 < 2 * m2 + 1 := i₁.2; have hi2 : i₂.1 < 2 * m2 + 1 := i₂.2; omega))
          (fun j _ => ⟨revI j, mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [r_rev, ConResIdx.isPinnedSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩, Fin.ext (by dsimp [revI]; have hj2' : j.1 < 2 * m2 + 1 := j.2; omega)⟩)
          (fun i _ => by
            have hi2 : i.1 < 2 * m2 + 1 := i.2
            unfold slotWtAt; dsimp [T_rev]; refine ite_congr_prop_any ?_; constructor
            · rintro ⟨t, ht, rfl⟩; exact ⟨⟨m2 - 1 - t.1, by have := t.2; omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [revI, midSlot]; have := t.2; omega)⟩
            · rintro ⟨t, ht, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [revI, midSlot] at hv
              have hSub : (⟨m2 - 1 - (m2 - 1 - t.1), by have := t.2; omega⟩ : Fin m2) = t := Fin.ext (by dsimp; have := t.2; omega)
              exact ⟨⟨m2 - 1 - t.1, by have := t.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hSub]⟩, Fin.ext (by dsimp [midSlot]; have := t.2; omega)⟩)
      have hFlR : conResGeoFloor r_rev = conResGeoFloor (ConResIdx.tier2 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ L₂ T) := by
        unfold r_rev conResGeoFloor; ring
      dsimp only [r_rev, ConResIdx.pathLen, ConResIdx.template] at hB
      erw [hProdR, hFlR] at hB
      exact le_trans (Nat.cast_le (α := ℝ).mpr (by rw [← Finset.card_image_of_injective F hInjR]; exact Finset.card_le_card hSubR)) hB
    | tier1 L₁ z T =>
      -- Right half for `tier1 L₁ z` (`p.Maux ≤ j_mid.1`): grow walk from `z` backwards (`m1 - 1 - j_mid` triples) + triple `j_mid` (`hTripPlaced`) + prefix `tier1 L₁ x` (length `j_mid + 1 ∈ [p.Maux + 1, p.Mstk]`) via `hConAll`!
      let m1 := M - 1
      have hm1Eq : m1 = M - 1 := rfl
      have hm1Lo : 3 * p.Maux + 4 ≤ m1 := hrLen
      have hj2 : j_mid.1 < m1 := j_mid.2
      have hM62 : 62 ≤ M := by omega
      let mR := m1 - 1 - j_mid.1
      have hmREq : mR = m1 - 1 - j_mid.1 := rfl
      have hMLe : M ≤ p.Mstk := hMHi
      have hjGe' : certScheduleBaseActual.Maux ≤ j_mid.1 := hjGe
      let S_pre_1 : Finset (Fin (2 * j_mid.1 + 1)) :=
        (Finset.univ : Finset (Fin (2 * j_mid.1 + 1))).filter (fun i => i.1 ≠ 2 * j_mid.1)
      let P_pre : Finset (Fin j_mid.1) := Finset.univ.filter fun t => (⟨t.1, by omega⟩ : Fin m1) ∈ P_old'
      let reg_pre : Fin (2 * j_mid.1 + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => T.region ⟨i.1, by have := i.2; omega⟩
      let prefOf : (Fin (2 * m1 + 1) → Fin n × Fin n) → (Fin (2 * j_mid.1 + 1) → Fin n × Fin n) := fun f i => f ⟨i.1, by have := i.2; omega⟩
      let P_R : Finset (Fin mR) := Finset.univ.filter fun t => (⟨m1 - 1 - t.1, by have := t.2; omega⟩ : Fin m1) ∈ P_old'
      let reg_R : Fin (2 * mR + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => T.region ⟨2 * m1 - i.1, by have := i.2; omega⟩
      let walkR : (Fin (2 * m1 + 1) → Fin n × Fin n) → (Fin (2 * mR + 1) → Fin n × Fin n) := fun f i => f ⟨2 * m1 - i.1, by have := i.2; omega⟩
      let F_R := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ mR z reg_R).filter fun g =>
        ∀ i ∈ walkFreeSlots (∅ : Finset (Fin mR)), IsSlotActiveAt st P_R i (g i)
      have hPartR : (F.card : ℝ) ≤ ∑ g ∈ F_R, ((F.filter fun f => walkR f = g).card : ℝ) := by
        have hSub : F ⊆ F_R.biUnion fun g => F.filter fun f => walkR f = g := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, _, hfEnd, _⟩, hReg, _, hTrip, hDist⟩
          refine Finset.mem_biUnion.mpr ⟨walkR f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i₁ i₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [walkR] at this; have := i₁.2; have := i₂.2; omega),
            by have hE : (⟨2 * m1 - (spineSlot (0 : Fin (mR + 1))).1, by omega⟩ : Fin (2 * m1 + 1)) = spineSlot (Fin.last m1) := Fin.ext (by dsimp [spineSlot]); dsimp only [walkR]; erw [hE]; exact hfEnd,
            fun i hi0 => hReg ⟨2 * m1 - i.1, by dsimp only [ConResIdx.pathLen]; have := i.2; omega⟩ (by change ¬ (2 * m1 - i.1 = 2 * (M - 1)); have := i.2; omega),
            fun t => by
              have ht2 : t.1 < mR := t.2
              have hT := hTrip ⟨m1 - 1 - t.1, by dsimp only [ConResIdx.pathLen]; omega⟩
              have h1' : (⟨2 * m1 - (spineSlot t.castSucc).1, by dsimp [spineSlot]; omega⟩ : Fin (2 * m1 + 1)) = spineSlot (⟨m1 - 1 - t.1, by omega⟩ : Fin m1).succ := Fin.ext (by dsimp [spineSlot]; omega)
              have h2' : (⟨2 * m1 - (midSlot t).1, by dsimp [midSlot]; omega⟩ : Fin (2 * m1 + 1)) = midSlot ⟨m1 - 1 - t.1, by omega⟩ := Fin.ext (by dsimp [midSlot]; omega)
              have h3' : (⟨2 * m1 - (spineSlot t.succ).1, by dsimp [spineSlot]; omega⟩ : Fin (2 * m1 + 1)) = spineSlot (⟨m1 - 1 - t.1, by omega⟩ : Fin m1).castSucc := Fin.ext (by dsimp [spineSlot]; omega)
              dsimp only [walkR]; rw [h1', h2', h3']; refine ⟨(collinear_symm_123 hT.1).2.2.1, ?_⟩; rw [bdyLineHeight_symm]; exact hT.2,
            fun t₁ t₂ hne => by
              have ht1 : t₁.1 < mR := t₁.2; have ht2 : t₂.1 < mR := t₂.2
              have hD := hDist ⟨m1 - 1 - t₁.1, by dsimp only [ConResIdx.pathLen]; omega⟩ ⟨m1 - 1 - t₂.1, by dsimp only [ConResIdx.pathLen]; omega⟩
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              have h1' : (⟨2 * m1 - (spineSlot t₁.castSucc).1, by dsimp [spineSlot]; omega⟩ : Fin (2 * m1 + 1)) = spineSlot (⟨m1 - 1 - t₁.1, by omega⟩ : Fin m1).succ := Fin.ext (by dsimp [spineSlot]; omega)
              have h2' : (⟨2 * m1 - (spineSlot t₁.succ).1, by dsimp [spineSlot]; omega⟩ : Fin (2 * m1 + 1)) = spineSlot (⟨m1 - 1 - t₁.1, by omega⟩ : Fin m1).castSucc := Fin.ext (by dsimp [spineSlot]; omega)
              have h3' : (⟨2 * m1 - (spineSlot t₂.castSucc).1, by dsimp [spineSlot]; omega⟩ : Fin (2 * m1 + 1)) = spineSlot (⟨m1 - 1 - t₂.1, by omega⟩ : Fin m1).succ := Fin.ext (by dsimp [spineSlot]; omega)
              have h4' : (⟨2 * m1 - (spineSlot t₂.succ).1, by dsimp [spineSlot]; omega⟩ : Fin (2 * m1 + 1)) = spineSlot (⟨m1 - 1 - t₂.1, by omega⟩ : Fin m1).castSucc := Fin.ext (by dsimp [spineSlot]; omega)
              dsimp only [walkR]; rw [h1', h2', h3', h4']; rcases hD with hN | hN; exact Or.inr fun hc => hN (collinear_symm_123 hc).1; exact Or.inl fun hc => hN (collinear_symm_123 hc).1⟩,
            fun i hi => by
              have hi2 : i.1 < 2 * mR + 1 := i.2
              have hA := hfAct ⟨2 * m1 - i.1, by dsimp only [ConResIdx.pathLen]; omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
                by have := (mem_filter_mp_any _ hi).2.1; change ¬ (2 * m1 - i.1 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
              have hIff : (∃ t ∈ P_R, i = midSlot t) ↔ (∃ t ∈ P_old', (⟨2 * m1 - i.1, by omega⟩ : Fin (2 * m1 + 1)) = midSlot t) := by
                constructor
                · rintro ⟨t, ht, rfl⟩; exact ⟨⟨m1 - 1 - t.1, by dsimp only [ConResIdx.pathLen]; have := t.2; omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [midSlot]; have := t.2; omega)⟩
                · rintro ⟨t, ht, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
                  have hSub : (⟨m1 - 1 - (m1 - 1 - t.1), by have := t.2; omega⟩ : Fin m1) = t := Fin.ext (by dsimp; have := t.2; omega)
                  exact ⟨⟨m1 - 1 - t.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hSub]⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
              dsimp [walkR]; exact isSlotActiveAt_of_iff hIff hA⟩, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hFRCard : (F_R.card : ℝ) ≤ (C_w ^ mR) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mR *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin mR)), slotWtAt hn M_dir RB2 k m_micro D₀ mR P_R reg_R i := by
        have hW := card_walk_pin_simple_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
          hQSlLo hMomMicro hMomBdy mR z hBdyLive.2 P_R ∅ reg_R (fun i hi hNP => by
            have hi2 : i.1 < 2 * mR + 1 := i.2
            refine hLive ⟨2 * m1 - i.1, by dsimp only [ConResIdx.pathLen]; omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
              by have := (mem_filter_mp_any _ hi).2.1; change ¬ (2 * m1 - i.1 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
            rintro ⟨t, ht, hEq⟩; apply hNP; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
            have hSub : (⟨m1 - 1 - (m1 - 1 - t.1), by have := t.2; omega⟩ : Fin m1) = t := Fin.ext (by dsimp; have := t.2; omega)
            exact ⟨⟨m1 - 1 - t.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hSub]⟩, Fin.ext (by dsimp [midSlot]; have := i.2; omega)⟩) (fun _ => z)
        simp only [Finset.card_empty, pow_zero, mul_one, div_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] at hW
        exact hW
      have hPreBound : ∀ (x : Fin n × Fin n), x ∉ st.placed →
          (((F.image prefOf).filter (fun h => h (spineSlot (Fin.last j_mid.1)) = x)).card : ℝ) ≤
          C_same * ((2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ j_mid.1 / ((n : ℝ) ^ 2))) *
            ∏ i ∈ S_pre_1,
              slotWtAt hn M_dir RB2 k m_micro D₀ j_mid.1 P_pre reg_pre i := fun x hxNP => by
        set Hx := (F.image prefOf).filter fun h => h (spineSlot (Fin.last j_mid.1)) = x
        have hSub : ∀ h ∈ Hx, ∃ σ : Fin (2 * j_mid.1 + 1) → Band1StateSig p.R0,
            let T_s : Band3PathTemplateRes p.R0 M_dir m_micro D₀ ((j_mid.1 + 1) - 1) :=
              { midPlaced := fun t => decide (t ∈ P_pre), region := reg_pre, sig := σ }
            let r_s : ConResIdx n p.R0 M_dir m_micro D₀ (j_mid.1 + 1) := ConResIdx.tier1 L₁ x T_s
            h ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s ∧
            IsBand3StateValidRes r_s.template r_s.isPinnedSlot st h := fun h hh => by
          rcases Finset.mem_filter.mp hh with ⟨hhIm, hhEnd⟩
          rcases Finset.mem_image.mp hhIm with ⟨f, hf, rfl⟩
          rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
          rcases (mem_filter_mp_any _ hfG).2 with ⟨hInj, ⟨hV1, hf0, _, hNo⟩, hReg, hR0P, hTrip, hDist⟩
          refine ⟨fun i => siteStateSig st (prefOf f i), ?_, ?_, ?_⟩
          · unfold conResGeo; dsimp only [ConResIdx.pathLen]
            exact mem_filter_mpr_any _ ⟨Finset.mem_univ _,
            fun i₁ i₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [prefOf] at this; omega),
            ⟨hV1, by have hE : (⟨(spineSlot (0 : Fin (j_mid.1 + 1))).1, by omega⟩ : Fin (2 * m1 + 1)) = spineSlot (0 : Fin (m1 + 1)) := Fin.ext (by dsimp [spineSlot]); dsimp only [prefOf]; erw [hE]; exact hf0,
             hhEnd, fun t => hNo ⟨t.1, by omega⟩⟩,
            fun i hNP => hReg ⟨i.1, by dsimp only [ConResIdx.pathLen]; have := i.2; omega⟩ (by change ¬ (i.1 = 2 * (M - 1)); have := i.2; omega),
            fun i₁ i₂ hne hNP => hR0P ⟨i₁.1, by dsimp only [ConResIdx.pathLen]; have := i₁.2; omega⟩ ⟨i₂.1, by dsimp only [ConResIdx.pathLen]; have := i₂.2; omega⟩
              (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              (by change ¬ (i₁.1 = 2 * (M - 1) ∧ i₂.1 = 2 * (M - 1)); have := i₁.2; omega),
            fun t => hTrip ⟨t.1, by dsimp only [ConResIdx.pathLen]; omega⟩,
            fun t₁ t₂ hne => hDist ⟨t₁.1, by dsimp only [ConResIdx.pathLen]; omega⟩ ⟨t₂.1, by dsimp only [ConResIdx.pathLen]; omega⟩ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩
          · intro i hNP hPl
            have hi2 : i.1 < 2 * j_mid.1 + 1 := i.2
            have hA := hfAct ⟨i.1, by dsimp only [ConResIdx.pathLen]; omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
              by change ¬ (i.1 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            unfold Band3PathTemplateRes.isPlaced at hPl; split_ifs at hPl with hOdd
            · have htMem := (Finset.mem_filter.mp (((fun {P : Prop} (inst : Decidable P) (h : @decide P inst = true) => @of_decide_eq_true P inst h) _ hPl))).2
              unfold IsSlotActiveAt at hA; rwa [if_pos ⟨⟨i.1 / 2, by dsimp only [ConResIdx.pathLen]; omega⟩, htMem, Fin.ext (by dsimp [midSlot]; omega)⟩] at hA
          · intro i hNP hOp
            have hi2 : i.1 < 2 * j_mid.1 + 1 := i.2
            have hA := hfAct ⟨i.1, by dsimp only [ConResIdx.pathLen]; omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
              by change ¬ (i.1 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            refine ⟨?_, rfl⟩; unfold IsSlotActiveAt at hA
            rwa [if_neg (by
              rintro ⟨t, htP, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
              unfold Band3PathTemplateRes.isPlaced at hOp; rw [dif_pos (by omega)] at hOp
              have hMem : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin j_mid.1) ∈ P_pre :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hEqT : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin m1) = t := Fin.ext (by dsimp; omega); rwa [hEqT]⟩
              exact (fun {P : Prop} (inst : Decidable P) (h : @decide P inst = false) => @of_decide_eq_false P inst h) _ hOp hMem)] at hA
        have hSumSig : (Hx.card : ℝ) ≤ ∑ σ : Fin (2 * j_mid.1 + 1) → Band1StateSig p.R0,
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀
              (ConResIdx.tier1 L₁ x ⟨fun t => decide (t ∈ P_pre), reg_pre, σ⟩ : ConResIdx n p.R0 M_dir m_micro D₀ (j_mid.1 + 1)) st := by
          have hSubU : Hx ⊆ (Finset.univ : Finset (Fin (2 * j_mid.1 + 1) → Band1StateSig p.R0)).biUnion fun σ =>
              (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ x ⟨fun t => decide (t ∈ P_pre), reg_pre, σ⟩ : ConResIdx n p.R0 M_dir m_micro D₀ (j_mid.1 + 1))).filter
                fun h => IsBand3StateValidRes ⟨fun t => decide (t ∈ P_pre), reg_pre, σ⟩
                  (ConResIdx.tier1 (n := n) (M := j_mid.1 + 1) L₁ x ⟨fun t => decide (t ∈ P_pre), reg_pre, σ⟩).isPinnedSlot st h := fun h hh => by
            rcases hSub h hh with ⟨σ, h1, h2⟩
            exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
          have hC : (Hx.card : ℝ) ≤ ∑ σ : Fin (2 * j_mid.1 + 1) → Band1StateSig p.R0,
              (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ x ⟨fun t => decide (t ∈ P_pre), reg_pre, σ⟩ : ConResIdx n p.R0 M_dir m_micro D₀ (j_mid.1 + 1))).filter
                fun h => IsBand3StateValidRes ⟨fun t => decide (t ∈ P_pre), reg_pre, σ⟩
                  (ConResIdx.tier1 (n := n) (M := j_mid.1 + 1) L₁ x ⟨fun t => decide (t ∈ P_pre), reg_pre, σ⟩).isPinnedSlot st h).card : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card hSubU) Finset.card_biUnion_le
          refine le_trans hC (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_))
          unfold conResRawCount band3PathCountRes conResGeo
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] <;> exact congrArg Nat.cast (congrArg Finset.card (by ext f; exact ⟨fun hf => mem_filter_mpr_any _ (mem_filter_mp_any _ hf), fun hf => mem_filter_mpr_any _ (mem_filter_mp_any _ hf)⟩))
        have hEachSig : ∀ σ : Fin (2 * j_mid.1 + 1) → Band1StateSig p.R0,
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀
              (ConResIdx.tier1 L₁ x ⟨fun t => decide (t ∈ P_pre), reg_pre, σ⟩ : ConResIdx n p.R0 M_dir m_micro D₀ (j_mid.1 + 1)) st ≤
            C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * ((2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ j_mid.1 / ((n : ℝ) ^ 2))) *
              ∏ i ∈ S_pre_1,
                slotWtAt hn M_dir RB2 k m_micro D₀ j_mid.1 P_pre reg_pre i := fun σ => by
          let r_s : ConResIdx n p.R0 M_dir m_micro D₀ (j_mid.1 + 1) := ConResIdx.tier1 L₁ x ⟨fun t => decide (t ∈ P_pre), reg_pre, σ⟩
          have hConS := hConAll (j_mid.1 + 1) (by omega) (by dsimp only [p] at hMLe; omega) r_s (fun i hi => by
            have hi2 : i.1 < 2 * j_mid.1 + 1 := i.2
            refine hLive ⟨i.1, by omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
              by change ¬ (i.1 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
            rintro ⟨t, htP, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
            have hOp := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            unfold Band3PathTemplateRes.isPlaced at hOp; dsimp [r_s, ConResIdx.template] at hOp
            rw [dif_pos (by omega)] at hOp
            have hMem : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin j_mid.1) ∈ P_pre :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hEqT : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin m1) = t := Fin.ext (by dsimp; omega); rwa [hEqT]⟩
            exact (fun {P : Prop} (inst : Decidable P) (h : @decide P inst = false) => @of_decide_eq_false P inst h) _ hOp hMem) ⟨hBdyLive.1, hxNP⟩
          have hGeoBd : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s).card : ℝ) ≤
              600 * (24 : ℝ) ^ p.Mstk * conResGeoFloor r_s := by
            have hG0 := (card_conResGeo_bounds (by omega) p.R0 M_dir RB2 R_bdy hRB2 (le_trans hRB2LeR hRLeN) hm D₀ _ (by omega) r_s).1
            have h24 : (24 : ℝ) ^ (j_mid.1 + 1) ≤ (24 : ℝ) ^ p.Mstk := pow_le_pow_right₀ (by norm_num) (by omega)
            have hFlNN := (conResGeoFloor_pos (by omega) r_s).le; nlinarith
          have hProdEq : (∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
              (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i))) =
              ∏ i ∈ S_pre_1,
                slotWtAt hn M_dir RB2 k m_micro D₀ j_mid.1 P_pre reg_pre i := by
            have hPart : S_pre_1 =
                r_s.template.placedSlots ∪ r_s.freeOpenSlots := by
              ext i; erw [Finset.mem_union]; constructor
              · intro hi; have hL : i.1 ≠ 2 * j_mid.1 := (mem_filter_mp_any _ hi).2
                cases hP : r_s.template.isPlaced i
                · exact Or.inr (mem_filter_mpr_any _ ⟨mem_filter_mpr_any _ ⟨Finset.mem_univ _, hP⟩, by dsimp [r_s, ConResIdx.isPinnedSlot]; omega⟩)
                · exact Or.inl (mem_filter_mpr_any _ ⟨Finset.mem_univ _, hP⟩)
              · rintro (hPl | hOp)
                · have hNP := r_s.not_isPinnedSlot_of_mem_placedSlots hPl
                  exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp [r_s, ConResIdx.isPinnedSlot] at hNP; omega⟩
                · have hNP := (mem_filter_mp_any _ hOp).2
                  exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp [r_s, ConResIdx.isPinnedSlot] at hNP; omega⟩
            have hD : Disjoint r_s.template.placedSlots r_s.freeOpenSlots := Finset.disjoint_left.mpr fun i h1 h2 => by
              have a1 := (mem_filter_mp_any _ h1).2; have a2 := (mem_filter_mp_any _ (mem_filter_mp_any _ h2).1).2
              rw [a1] at a2; cases a2
            rw [hPart]
            calc (∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                    (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i)))
                = (∏ i ∈ r_s.template.placedSlots, slotWtAt hn M_dir RB2 k m_micro D₀ j_mid.1 P_pre reg_pre i) *
                  (∏ i ∈ r_s.freeOpenSlots, slotWtAt hn M_dir RB2 k m_micro D₀ j_mid.1 P_pre reg_pre i) := by
                    congr 1
                    · refine Finset.prod_congr rfl fun i hi => ?_
                      have hi2 : i.1 < 2 * j_mid.1 + 1 := i.2
                      have hP := (mem_filter_mp_any _ hi).2; unfold Band3PathTemplateRes.isPlaced at hP; dsimp [r_s, ConResIdx.template] at hP
                      unfold slotWtAt; split_ifs at hP with hOdd
                      · rw [if_pos ⟨⟨i.1 / 2, by omega⟩, (of_decide_eq_true_any _ hP), Fin.ext (by dsimp [midSlot]; omega)⟩]
                    · refine Finset.prod_congr rfl fun i hi => ?_
                      have hF := (mem_filter_mp_any _ (mem_filter_mp_any _ hi).1).2; unfold slotWtAt
                      rw [if_neg (by rintro ⟨t, ht, rfl⟩; dsimp only [r_s, ConResIdx.template] at hF; erw [Band3PathTemplateRes.isPlaced_midSlot] at hF; exact of_decide_eq_false_any _ hF ht)]
                      rfl
              _ = ∏ i ∈ r_s.template.placedSlots ∪ r_s.freeOpenSlots, slotWtAt hn M_dir RB2 k m_micro D₀ j_mid.1 P_pre reg_pre i :=
                    by erw [Finset.prod_union hD]
          have hFlEq : conResGeoFloor r_s = (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ j_mid.1 / ((n : ℝ) ^ 2)) := by
            unfold conResGeoFloor; dsimp only [r_s]; rw [show j_mid.1 + 1 - 3 = j_mid.1 - 2 by omega]
            (conv_rhs => rw [show j_mid.1 = (j_mid.1 - 2) + 2 by omega, pow_add])
            have hL1p : (0 : ℝ) < (bdyLineHeight L₁ : ℝ) + 1 := by positivity
            field_simp [hnPos.ne', hL1p.ne'] <;> ring
          unfold conResVScale at hConS
          have hProdNN : 0 ≤ ∏ i ∈ S_pre_1,
              slotWtAt hn M_dir RB2 k m_micro D₀ j_mid.1 P_pre reg_pre i :=
            Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
          calc conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r_s st
              ≤ C_con * ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s).card : ℝ) + conResGeoFloor r_s) *
                  ((∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                   (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i))))) := by
                linarith [show C_con * ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s).card : ℝ) + conResGeoFloor r_s) *
                    (∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                    (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i)))) =
                  C_con * ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s).card : ℝ) + conResGeoFloor r_s) *
                    ((∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                     (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i))))) by ring]
            _ ≤ C_con * (((600 * (24 : ℝ) ^ p.Mstk + 1) * conResGeoFloor r_s) * _) := by
                rw [hProdEq]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hProdNN) hCcon
            _ = _ := by rw [hFlEq]; ring
        have hCardSig : ((Fintype.card (Fin (2 * j_mid.1 + 1) → Band1StateSig p.R0) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) := by
          rw [Fintype.card_fun, Fintype.card_fin]
          have hSig : Fintype.card (Band1StateSig p.R0) = 2 ^ D := by unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]
          rw [hSig, ← pow_mul]; push_cast; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by omega))
        calc (Hx.card : ℝ)
            ≤ ∑ _σ : Fin (2 * j_mid.1 + 1) → Band1StateSig p.R0, _ := le_trans hSumSig (Finset.sum_le_sum fun σ _ => hEachSig σ)
          _ = ((Fintype.card (Fin (2 * j_mid.1 + 1) → Band1StateSig p.R0) : ℕ) : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * _ :=
              mul_le_mul_of_nonneg_right hCardSig (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
          _ = _ := by dsimp only [C_same]; ring
      have hFibR : ∀ g ∈ F_R, ((F.filter fun f => walkR f = g).card : ℝ) ≤
          ((64 * (K_ref : ℝ) * C_stk1) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (midSlot j_mid))) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot j_mid.castSucc)))) *
          (C_same * ((2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ j_mid.1 / ((n : ℝ) ^ 2))) *
            ∏ i ∈ S_pre_1,
              slotWtAt hn M_dir RB2 k m_micro D₀ j_mid.1 P_pre reg_pre i) := fun g hg => by
        set b₀ := g (spineSlot (Fin.last mR))
        have hb₀NP : b₀ ∉ st.placed := by
          by_cases hmR0 : mR = 0
          · have hEq : b₀ = z := by
              have := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2.2.1
              dsimp [b₀]; convert this using 2; try exact Fin.ext (by simp [spineSlot, hmR0])
            rw [hEq]; exact hBdyLive.2
          · have hA := (Finset.mem_filter.mp hg).2 (spineSlot (Fin.last mR))
              (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            exact Finset.disjoint_left.mp hDisj ((isSlotActiveAt_spineSlot st P_R _ _).mp hA)
        set Q_g := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ b₀ ∧ pr.2 ≠ b₀ ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ b₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (b₀, pr.2) ∧
          pr.1 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (midSlot j_mid)) ∧
          pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot j_mid.castSucc)) ∧
          ∃ p₀ ∈ st.placed, Collinear (Process.toZ p₀) (Process.toZ b₀) (Process.toZ pr.2)
        have hLw := hLive (midSlot j_mid) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot, midSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
          (by rintro ⟨t, ht, hEq⟩; apply hjNotPl; convert ht using 1; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega))
        have hLb := hLive (spineSlot j_mid.castSucc) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot, spineSlot]; have := j_mid.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
          (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
        have hQBd := hTripPlaced b₀ hb₀NP _ _ hLw.1 hLw.2 hLb.1 hLb.2
        have hSubQ : (F.filter fun f => walkR f = g) ⊆ Q_g.biUnion fun pr =>
            (F.filter fun f => walkR f = g ∧ f (midSlot j_mid) = pr.1 ∧ f (spineSlot j_mid.castSucc) = pr.2) := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfF, hfw⟩
          rcases Finset.mem_filter.mp hfF with ⟨hfGeo, hfAct, p₀, hp0Pl, hp0Col⟩
          rcases (mem_filter_mp_any _ hfGeo).2 with ⟨hInj, _, hReg, _, hTrip, _⟩
          have hfb0 : f (spineSlot j_mid.succ) = b₀ := by
            have := congrFun hfw (spineSlot (Fin.last mR)); dsimp [walkR, b₀] at this; convert this using 2; try exact Fin.ext (by dsimp [spineSlot]; omega)
          have hwOp : f (midSlot j_mid) ∈ st.openSet := by
            have hA := hfAct (midSlot j_mid) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot, midSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            unfold IsSlotActiveAt at hA
            rwa [if_neg (by rintro ⟨t, ht, hEq⟩; apply hjNotPl; convert ht using 1; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega))] at hA
          have haOp : f (spineSlot j_mid.castSucc) ∈ st.openSet :=
            (isSlotActiveAt_spineSlot st P_old' _ _).mp (hfAct (spineSlot j_mid.castSucc) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot, spineSlot]; have := j_mid.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩))
          refine Finset.mem_biUnion.mpr ⟨(f (midSlot j_mid), f (spineSlot j_mid.castSucc)), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h => by have := congrArg Fin.val (hInj (h.trans hfb0.symm)); dsimp [midSlot, spineSlot] at this; omega,
            fun h => by have := congrArg Fin.val (hInj (h.trans hfb0.symm)); dsimp [spineSlot] at this; omega,
            fun h => by have := congrArg Fin.val (hInj h); dsimp [midSlot, spineSlot] at this; omega,
            by rw [← hfb0]; exact (collinear_symm_123 (hTrip j_mid).1).2.2.1,
            by rw [← hfb0, bdyLineHeight_symm]; exact (hTrip j_mid).2,
            Finset.mem_inter.mpr ⟨hwOp, hReg (midSlot j_mid) (by simp [ConResIdx.isPinnedSlot, midSlot]; omega)⟩,
            Finset.mem_inter.mpr ⟨haOp, hReg (spineSlot j_mid.castSucc) (by simp [ConResIdx.isPinnedSlot, spineSlot]; have := j_mid.2; omega)⟩,
            p₀, hp0Pl, by rw [← hfb0]; exact (collinear_symm_123 hp0Col).2.1⟩, Finset.mem_filter.mpr ⟨hfF, hfw, rfl, rfl⟩⟩
        have hEachPr : ∀ pr ∈ Q_g, ((F.filter fun f => walkR f = g ∧ f (midSlot j_mid) = pr.1 ∧ f (spineSlot j_mid.castSucc) = pr.2).card : ℝ) ≤
            C_same * ((2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ j_mid.1 / ((n : ℝ) ^ 2))) *
              ∏ i ∈ S_pre_1,
                slotWtAt hn M_dir RB2 k m_micro D₀ j_mid.1 P_pre reg_pre i := fun pr hpr => by
          have haNP : pr.2 ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_filter.mp hpr).2.2.2.2.2.2.2.1).1
          have hInjP : Set.InjOn prefOf ((F.filter fun f => walkR f = g ∧ f (midSlot j_mid) = pr.1 ∧ f (spineSlot j_mid.castSucc) = pr.2) : Set _) := by
            intro f₁ hf₁ f₂ hf₂ hEq
            rcases Finset.mem_filter.mp hf₁ with ⟨_, hw1, hm1, _⟩
            rcases Finset.mem_filter.mp hf₂ with ⟨_, hw2, hm2, _⟩
            funext i
            by_cases h1 : i.1 < 2 * j_mid.1 + 1
            · have := congrFun hEq ⟨i.1, h1⟩; simpa [prefOf] using this
            · by_cases h2 : i.1 = 2 * j_mid.1 + 1
              · have hi : i = midSlot j_mid := Fin.ext h2; erw [hi, hm1, hm2]
              · have := congrFun (hw1.trans hw2.symm) ⟨2 * m1 - i.1, by have := i.2; omega⟩
                dsimp [walkR] at this
                have hi : (⟨2 * m1 - (2 * m1 - i.1), by have := i.2; omega⟩ : Fin (2 * m1 + 1)) = i := Fin.ext (by dsimp; have := i.2; omega)
                rwa [hi] at this
          have hImgSub : (F.filter fun f => walkR f = g ∧ f (midSlot j_mid) = pr.1 ∧ f (spineSlot j_mid.castSucc) = pr.2).image prefOf ⊆
              (F.image prefOf).filter (fun h => h (spineSlot (Fin.last j_mid.1)) = pr.2) := by
            intro h hh; rcases Finset.mem_image.mp hh with ⟨f, hf, rfl⟩
            rcases Finset.mem_filter.mp hf with ⟨hfF, _, _, hs⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨f, hfF, rfl⟩,
              by have hE : (⟨(spineSlot (Fin.last j_mid.1)).1, by omega⟩ : Fin (2 * m1 + 1)) = spineSlot j_mid.castSucc := Fin.ext (by dsimp [spineSlot]); dsimp only [prefOf]; rw [hE]; exact hs⟩
          have hCL : (F.filter fun f => walkR f = g ∧ f (midSlot j_mid) = pr.1 ∧ f (spineSlot j_mid.castSucc) = pr.2).card ≤
              ((F.image prefOf).filter (fun h => h (spineSlot (Fin.last j_mid.1)) = pr.2)).card := by
            rw [← Finset.card_image_of_injOn hInjP]; exact Finset.card_le_card hImgSub
          exact le_trans (Nat.cast_le (α := ℝ).mpr hCL) (hPreBound pr.2 haNP)
        have hSum : ((F.filter fun f => walkR f = g).card : ℝ) ≤ ∑ pr ∈ Q_g,
            ((F.filter fun f => walkR f = g ∧ f (midSlot j_mid) = pr.1 ∧ f (spineSlot j_mid.castSucc) = pr.2).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hSubQ) Finset.card_biUnion_le
        calc ((F.filter fun f => walkR f = g).card : ℝ)
            ≤ ∑ _pr ∈ Q_g, _ := le_trans hSum (Finset.sum_le_sum hEachPr)
          _ = (Q_g.card : ℝ) * _ := (Finset.sum_const _).trans (nsmul_eq_mul _ _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hQBd (mul_nonneg (mul_nonneg hCsame0 (by positivity))
                (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
      have hProdSplit : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin mR)), slotWtAt hn M_dir RB2 k m_micro D₀ mR P_R reg_R i) *
          (concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (midSlot j_mid))) *
           concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot j_mid.castSucc)))) *
          (∏ i ∈ S_pre_1,
            slotWtAt hn M_dir RB2 k m_micro D₀ j_mid.1 P_pre reg_pre i) =
          ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old' T.region i := by
        let S_all : Finset (Fin (2 * m1 + 1)) := conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅
        let S1 := S_all.filter fun i => i.1 < 2 * j_mid.1
        let S2 : Finset (Fin (2 * m1 + 1)) := {spineSlot j_mid.castSucc, midSlot j_mid}
        let S3 := S_all.filter fun i => 2 * j_mid.1 + 1 < i.1
        have hPart : S_all = S1 ∪ (S2 ∪ S3) := by
          ext i
          erw [Finset.mem_union, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hi
            by_cases h1 : i.1 < 2 * j_mid.1
            · exact Or.inl (mem_filter_mpr_any _ ⟨hi, h1⟩)
            · by_cases h2 : i.1 = 2 * j_mid.1
              · exact Or.inr (Or.inl (Or.inl (Fin.ext h2)))
              · by_cases h3 : i.1 = 2 * j_mid.1 + 1
                · exact Or.inr (Or.inl (Or.inr (Fin.ext h3)))
                · exact Or.inr (Or.inr (mem_filter_mpr_any _ ⟨hi, by omega⟩))
          · rintro (h1 | (rfl | rfl) | h3)
            · exact (mem_filter_mp_any _ h1).1
            · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by change ¬ (2 * j_mid.1 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
            · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by change ¬ (2 * j_mid.1 + 1 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
            · exact (mem_filter_mp_any _ h3).1
        have hD1 : Disjoint S1 (S2 ∪ S3) := Finset.disjoint_left.mpr fun i h1 h2 => by
          have := (Finset.mem_filter.mp h1).2
          rcases Finset.mem_union.mp h2 with h2a | h2b
          · rcases Finset.mem_insert.mp h2a with rfl | h2c
            · dsimp [spineSlot] at this; omega
            · rw [Finset.mem_singleton.mp h2c] at this; dsimp [midSlot] at this; omega
          · have := (Finset.mem_filter.mp h2b).2; omega
        have hD2 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun i h1 h2 => by
          have := (Finset.mem_filter.mp h2).2
          rcases Finset.mem_insert.mp h1 with rfl | h1c
          · dsimp [spineSlot] at this; omega
          · rw [Finset.mem_singleton.mp h1c] at this; dsimp [midSlot] at this; omega
        change _ = ∏ i ∈ S_all, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old' T.region i
        rw [hPart]; erw [Finset.prod_union hD1, Finset.prod_union hD2]
        have hP1 : ∏ i ∈ S_pre_1,
              slotWtAt hn M_dir RB2 k m_micro D₀ j_mid.1 P_pre reg_pre i =
            ∏ i ∈ S1, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old' T.region i :=
          Finset.prod_bij (fun i _ => ⟨i.1, by have := i.2; omega⟩)
            (fun i hi => Finset.mem_filter.mpr ⟨mem_filter_mpr_any _ ⟨Finset.mem_univ _, by change ¬ (i.1 = 2 * (M - 1)); have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩,
              by have := (mem_filter_mp_any _ hi).2; have := i.2; dsimp; omega⟩)
            (fun i₁ _ i₂ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; exact this))
            (fun y hy => ⟨⟨y.1, by have := (Finset.mem_filter.mp hy).2; omega⟩, mem_filter_mpr_any _ ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hy).2; dsimp; omega⟩, Fin.ext rfl⟩)
            (fun i _ => by
              unfold slotWtAt; dsimp [reg_pre]; refine ite_congr_prop_any ?_; constructor
              · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t.1, by omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [midSlot])⟩
              · rintro ⟨t, ht, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
                exact ⟨⟨t.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hEqT : (⟨t.1, by have := i.2; omega⟩ : Fin m1) = t := Fin.ext rfl; rwa [hEqT]⟩, Fin.ext (by dsimp [midSlot]; omega)⟩)
        have hP2 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (midSlot j_mid))) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot j_mid.castSucc))) =
            ∏ i ∈ S2, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old' T.region i := by
          have hNeS2 : (spineSlot j_mid.castSucc : Fin (2 * m1 + 1)) ≠ midSlot j_mid := fun h => by
            have := congrArg Fin.val h; dsimp [spineSlot, midSlot, Fin.castSucc] at this; omega
          have h1 : slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old' T.region (spineSlot j_mid.castSucc) =
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot j_mid.castSucc))) := by
            unfold slotWtAt
            exact if_neg (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot, Fin.castSucc] at this; omega)
          have h2 : slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old' T.region (midSlot j_mid) =
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (midSlot j_mid))) := by
            unfold slotWtAt
            exact if_neg (by
              rintro ⟨t, ht, hEq⟩
              have hv : j_mid.1 = t.1 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
              have hEqT : t = j_mid := Fin.ext hv.symm
              exact hjNotPl (hEqT ▸ ht))
          dsimp only [S2]; erw [Finset.prod_pair hNeS2, h1, h2]; ring
        have hP3 : ∏ i ∈ walkFreeSlots (∅ : Finset (Fin mR)), slotWtAt hn M_dir RB2 k m_micro D₀ mR P_R reg_R i =
            ∏ i ∈ S3, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old' T.region i :=
          Finset.prod_bij (fun i _ => ⟨2 * m1 - i.1, by have hi2 : i.1 < 2 * mR + 1 := i.2; omega⟩)
            (fun i hi => Finset.mem_filter.mpr ⟨mem_filter_mpr_any _ ⟨Finset.mem_univ _,
              by have hi2 : i.1 < 2 * mR + 1 := i.2; have := (mem_filter_mp_any _ hi).2.1; change ¬ (2 * m1 - i.1 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩,
              by have hi2 : i.1 < 2 * mR + 1 := i.2; dsimp; omega⟩)
            (fun i₁ _ i₂ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; have hi1 : i₁.1 < 2 * mR + 1 := i₁.2; have hi2 : i₂.1 < 2 * mR + 1 := i₂.2; omega))
            (fun y hy => ⟨⟨2 * m1 - y.1, by have hyGt := (Finset.mem_filter.mp hy).2; have hy2 : y.1 < 2 * m1 + 1 := y.2; omega⟩,
              mem_filter_mpr_any _ ⟨Finset.mem_univ _, by have hP := (mem_filter_mp_any _ (Finset.mem_filter.mp hy).1).2.1; dsimp [ConResIdx.isPinnedSlot] at hP; have hyGt := (Finset.mem_filter.mp hy).2; have hy2 : y.1 < 2 * m1 + 1 := y.2; dsimp; omega,
                fun _ h => (Finset.notMem_empty _ h).elim⟩, Fin.ext (by dsimp; have hyGt := (Finset.mem_filter.mp hy).2; have hy2 : y.1 < 2 * m1 + 1 := y.2; omega)⟩)
            (fun i _ => by
              unfold slotWtAt; dsimp [reg_R]; refine ite_congr_prop_any ?_; constructor
              · rintro ⟨t, ht, rfl⟩; exact ⟨⟨m1 - 1 - t.1, by have := t.2; omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [midSlot]; have := t.2; omega)⟩
              · rintro ⟨t, ht, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
                have hSub : (⟨m1 - 1 - (m1 - 1 - t.1), by have := t.2; omega⟩ : Fin m1) = t := Fin.ext (by dsimp; have := t.2; omega)
                exact ⟨⟨m1 - 1 - t.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hSub]⟩, Fin.ext (by dsimp [midSlot]; have := i.2; omega)⟩)
        rw [hP1, hP2, hP3]; ring
      have hPowEq : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mR * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ j_mid.1 = ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      have hCwPow : C_w ^ mR ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 (by omega)
      have hCw0 : 0 ≤ C_w ^ mR := pow_nonneg (by linarith only [hCwGe1]) _
      have hKCS0 : 0 ≤ (K_ref : ℝ) * C_stk1 * C_same := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) K_ref) hCstk1) hCsame0
      have hFlEq : conResGeoFloor (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ z T) =
          (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / ((n : ℝ) ^ 2)) := by
        unfold conResGeoFloor; dsimp only [m1]
        (conv_rhs => rw [show M - 1 = (M - 3) + 2 by omega, pow_add])
        have hL1p : (0 : ℝ) < (bdyLineHeight L₁ : ℝ) + 1 := by positivity
        field_simp [hnPos.ne', hL1p.ne'] <;> ring
      calc (F.card : ℝ)
          ≤ ∑ _g ∈ F_R, _ := le_trans hPartR (Finset.sum_le_sum hFibR)
        _ = (F_R.card : ℝ) * _ := (Finset.sum_const _).trans (nsmul_eq_mul _ _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hFRCard (mul_nonneg
              (mul_nonneg (mul_nonneg
                (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCstk1)
                  (div_nonneg zero_le_one hRB2Pos.le)) (mul_nonneg (sq_nonneg _) (by linarith only [hLogGe1])))
                (Real.exp_pos _).le) (Real.exp_pos _).le)
              (mul_nonneg (mul_nonneg hCsame0 (by positivity))
                (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)))
        _ = (64 * (K_ref : ℝ) * C_stk1 * C_same * C_w ^ mR) * (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier1 L₁ z T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old' T.region i := by
            rw [← hProdSplit, hFlEq, ← hPowEq]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by nlinarith [mul_le_mul_of_nonneg_left hCwPow hKCS0, mul_nonneg hKCS0 hCw0]) (by positivity))
            (conResGeoFloor_pos (by omega) _).le) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)

set_option maxHeartbeats 6000000 in
/-- **MASTER `M = p.Mstk` SELF-GEOMETRIC-BLOCKING PINNING (`card_conBase_selfGeomBlocked_le`)**:
    For ANY `r : ConResIdx ... p.Mstk`, placed midpoint `j_mid`, `P_old'` with `j_mid ∉ P_old'`, and
    ANY distinct open slot `i' ∈ conFreeSlots r ∅` (`i' ≠ midSlot j_mid`), counts realized `f ∈ conResGeo r`
    active for `P_old'` with `f i' ∈ geometricBlocked st.placed (f (midSlot j_mid))`, saving **`1 / RB2`**! -/
theorem card_conBase_selfGeomBlocked_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    {pref : Fin (k + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k (pref (Fin.last k)).toProcessState)
    (hDisj : Disjoint (pref (Fin.last k)).openSet (pref (Fin.last k)).placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k (pref (Fin.last k)))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k (pref (Fin.last k)))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k (pref (Fin.last k)))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 ⟨k, Nat.lt_succ_of_le hkN⟩ pref)
    (hConAll : ∀ M' : ℕ, certScheduleBaseActual.Maux ≤ M' → M' ≤ certScheduleBaseActual.Mstk →
      ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M' hm C_con k (pref (Fin.last k)))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hrLen : 3 * certScheduleBaseActual.Maux + 4 ≤ r.pathLen)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ (pref (Fin.last k)).placed ∧ z ∉ (pref (Fin.last k)).placed
      | .tier1 L₁ z _ => ((pref (Fin.last k)).placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ (pref (Fin.last k)).placed
      | .tier2 L₁ L₂ _ => ((pref (Fin.last k)).placed ∩ bdyLinePts L₁).card < 2 ∧ ((pref (Fin.last k)).placed ∩ bdyLinePts L₂).card < 2)
    (P_old' : Finset (Fin r.pathLen)) (j_mid : Fin r.pathLen) (hjNotPl : j_mid ∉ P_old')
    (i' : Fin (2 * r.pathLen + 1)) (hi'Free : i' ∈ conFreeSlots r ∅)
    (hi'Open : ¬ (∃ j ∈ P_old', i' = midSlot j)) (hi'Ne : i' ≠ midSlot j_mid)
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old', i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let st := pref (Fin.last k)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let C_w : ℝ := max 64 C_stk1
    let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_same : ℝ := (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
    let C_selfGB : ℝ := 200000000 * ((K_ref : ℝ) * C_stk1 * C_same + C_same + C_gbT + 1) * C_w ^ p.Mstk
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old' i (f i)) ∧
        f i' ∈ geometricBlocked st.placed (f (midSlot j_mid))).card : ℝ) ≤
      C_selfGB * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old' r.template.region i := by
  intro hn p st D K_ref C_w C_gbT C_same C_selfGB
  set L := p.Lblk
  have hM60 : 60 ≤ p.Maux := p.Maux_ge_60
  have hMstkEq : p.Mstk = 3 * p.Maux + 6 := rfl
  have hMaux4L : 4 * (L + 1) + 6 ≤ p.Maux := by
    have hM := p.Maux_ge_Kpin_blocks; have hK : 4 ≤ p.Kpin := by have h12 : 12 / p.eps0 ≤ ((p.Kpin - 2 : ℕ) : ℝ) := p.Kpin_sub_two_ge_twelve_div_eps0; have hEpsPos : 0 < p.eps0 := p.heps0_pos; have hEpsLt1 : p.eps0 < 1 := p.heps0_lt1; have h2lt : (2 : ℝ) < 12 / p.eps0 := (by rw [lt_div_iff₀ hEpsPos]; linarith only [hEpsLt1]); have hNat : 2 < p.Kpin - 2 := (by exact_mod_cast lt_of_lt_of_le h2lt h12); omega
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right (L + 1) hK) 6) hM
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCgb0 : 0 ≤ C_gbT := add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hCsame0 : 0 ≤ C_same := by dsimp [C_same]; positivity
  have hTau500 : (1 : ℝ) ≤ 500 * (tauMax (4 * n ^ 2) : ℝ) := by
    have := one_le_tauMax_of_pos (by nlinarith : 0 < 4 * n ^ 2); linarith
  have hSaveNC : ((RB2 : ℝ) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0))) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos]
    calc _ ≤ ((n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0)) *
              ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) := by
            have h1 := mul_le_mul hRB2Bound hRB2Bound hRB2Pos.le (by positivity)
            have := mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.rpow_pos_of_pos hnPos (-(955 / 1000 : ℝ) * certEps0)).le (Real.rpow_pos_of_pos hnPos ((5 / 1000 : ℝ) * certEps0)).le)
            linarith
      _ = (n : ℝ) ^ (-(57 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ 1 := by simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num : -(57 / 100 : ℝ) * certEps0 ≤ 0)
  have hGBProp : ∀ (x y w₁ : Fin n × Fin n), x ≠ w₁ → y ≠ w₁ →
      y ∈ geometricBlocked st.placed w₁ → Collinear (Process.toZ x) (Process.toZ w₁) (Process.toZ y) →
      x ∉ st.placed → x ∈ geometricBlocked st.placed w₁ := fun x y w₁ _ hyw hyGB hCol _ => by
    rcases (Finset.mem_filter.mp hyGB).2 with rfl | ⟨p₀, hp0Pl, hColP⟩
    · exact (hyw rfl).elim
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨p₀, hp0Pl, ?_⟩⟩
      exact (collinear_symm_123 (collinear_trans_of_ne (fun hc => hyw (toZ_injective hc.symm))
        (collinear_symm_123 hColP).2.2.2.1 (collinear_symm_123 hCol).2.2.2.1)).1
  have hGBSymm : ∀ (x y : Fin n × Fin n), x ≠ y → y ∉ st.placed →
      x ∈ geometricBlocked st.placed y → y ∈ geometricBlocked st.placed x := fun x y hxy _ hGB => by
    rcases (Finset.mem_filter.mp hGB).2 with rfl | ⟨p₀, hpPl, hCol⟩
    · exact (hxy rfl).elim
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨p₀, hpPl, (collinear_symm_123 hCol).2.1⟩⟩
  set F := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old' i (f i)) ∧
    f i' ∈ geometricBlocked st.placed (f (midSlot j_mid))
  by_cases hFEmp : F = ∅
  · rw [hFEmp, Finset.card_empty, Nat.cast_zero]
    have hFl := (conResGeoFloor_pos (by omega) r).le
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFEmp
  have hNEGeo : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).Nonempty := ⟨f₀, (Finset.mem_filter.mp hf₀).1⟩
  have hValBdy := conResGeo_nonempty_validBdy hn hm r hNEGeo
  have hFlNN := (conResGeoFloor_pos (by omega) r).le
  have hWAll : 0 ≤ ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old' r.template.region i :=
    Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
  -- CASE 1: Same triple (`i' = spineSlot j_mid.castSucc ∨ i' = spineSlot j_mid.succ`) → `card_conBase_sameTrip_placed_le`!
  by_cases hSameTrip : i' = spineSlot j_mid.castSucc ∨ i' = spineSlot j_mid.succ
  · have hSub : F ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old' i (f i)) ∧
        ∃ p₀ ∈ st.placed, Collinear (Process.toZ p₀) (Process.toZ (f (spineSlot j_mid.castSucc)))
          (Process.toZ (f (spineSlot j_mid.succ))) := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hGB⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, _, _, hTrip, _⟩
      rcases (Finset.mem_filter.mp hGB).2 with hEq | ⟨p₀, hp0Pl, hColP⟩
      · exact absurd (hInj hEq) hi'Ne
      refine Finset.mem_filter.mpr ⟨hfG, hfAct, p₀, hp0Pl, ?_⟩
      have hT := (hTrip j_mid).1
      rcases hSameTrip with rfl | rfl
      · have hNe : Process.toZ (f (spineSlot j_mid.castSucc)) ≠ Process.toZ (f (midSlot j_mid)) := fun h => by
          have := congrArg Fin.val (hInj (toZ_injective h)); dsimp [spineSlot, midSlot] at this; omega
        exact (collinear_symm_123 (collinear_trans_of_ne hNe (collinear_symm_123 hColP).2.2.1 hT)).1
      · have hNe : Process.toZ (f (spineSlot j_mid.succ)) ≠ Process.toZ (f (midSlot j_mid)) := fun h => by
          have := congrArg Fin.val (hInj (toZ_injective h)); dsimp [spineSlot, midSlot] at this; omega
        exact (collinear_symm_123 (collinear_trans_of_ne hNe (collinear_symm_123 hColP).2.2.1 (collinear_symm_123 hT).2.2.1)).2.2.2.1
    have hSame := card_conBase_sameTrip_placed_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMLo hMHi hCstk1 hCcon
      hDisj hHS hStk1 hConAll hQSlLo hMomMicro hMomBdy r hrLen hBdyLive P_old' j_mid hjNotPl hLive
    dsimp only at hSame
    have hCLe : 16384 * (K_ref : ℝ) * C_stk1 * C_same * C_w ^ p.Mstk ≤ C_selfGB := by
      dsimp [C_selfGB]; nlinarith [pow_nonneg (by linarith : 0 ≤ C_w) p.Mstk, mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) K_ref) hCstk1) hCsame0]
    exact le_trans (le_trans (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hSub)) hSame)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (by positivity)) hFlNN) hWAll)
  -- CASE 2: Different triples (`i' ∉ {spineSlot j_mid.castSucc, spineSlot j_mid.succ}`)!
  push Not at hSameTrip
  -- Helper A: Fixed-`w₁` left-half segment pin (`m' ∈ [p.Maux + 1, p.Mstk]`, `jS + L < m'`, `a ≠ w₁`)!
  have hSegFixedW : ∀ (m' : ℕ) (hm'Lo : p.Maux + 1 ≤ m') (hm'Hi : m' ≤ p.Mstk)
      (a b w₁ : Fin n × Fin n) (ha : a ∉ st.placed) (hb : b ∉ st.placed) (hw1 : w₁ ∉ st.placed) (haw : a ≠ w₁)
      (P' : Finset (Fin m')) (reg' : Fin (2 * m' + 1) → Band3RegionRes p.R0 M_dir m_micro D₀)
      (iS : Fin (2 * m' + 1)) (hiS0 : iS.1 ≠ 0) (hiSL : iS.1 ≠ 2 * m')
      (hiSLeft : (iS.1 - 1) / 2 + L < m') (hiSOpen : ¬ (∃ j ∈ P', iS = midSlot j))
      (hLive' : ∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), ¬ (∃ j ∈ P', i = midSlot j) →
        paperRefinedCellIsLive p.R0 (band3RegionResCell (reg' i)) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg' i))),
      (((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
          (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
          (∀ x y : Fin (2 * m' + 1), x ≠ y → x.1 ≠ 0 → y.1 ≠ 0 → p.R0 < bdyLineHeight (f x, f y)) ∧
          f iS ≠ w₁ ∧ f iS ∈ geometricBlocked st.placed w₁ ∧
          (∀ j : Fin (m' + 1), j.1 < m' → f (spineSlot j) ≠ w₁)).card : ℝ) ≤
        ((2 * C_gbT + 4096 * C_same) * C_w ^ m') * (1 / (RB2 : ℝ)) *
          (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2))) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
    intro m' hm'Lo hm'Hi a b w₁ ha hb hw1 haw P' reg' iS hiS0 hiSL hiSLeft hiSOpen hLive'
    set jS := (iS.1 - 1) / 2
    have hNCL : ∀ (iT : Fin (2 * m' + 1)) (hiT0 : iT.1 ≠ 0) (hiTL : iT.1 ≠ 2 * m')
        (hiTLeft : (iT.1 - 1) / 2 + L < m') (hiTOpen : ¬ (∃ j ∈ P', iT = midSlot j)),
        (((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
            (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
            f iT ≠ w₁ ∧ f iT ∈ geometricBlocked st.placed w₁ ∧
            f (spineSlot ⟨(iT.1 - 1) / 2, by omega⟩) ≠ w₁ ∧
            ¬ Collinear (Process.toZ (f (spineSlot ⟨(iT.1 - 1) / 2, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iT))).card : ℝ) ≤
          (C_gbT * C_w ^ m') * (1 / (RB2 : ℝ)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := fun iT hiT0 hiTL hiTLeft hiTOpen => by
      set jT := (iT.1 - 1) / 2
      have hM := card_geoSeg_left_tripPred_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hm'Hi hCstk1 hCgb0
        (by positivity : 0 ≤ (RB2 : ℝ) * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0))
        hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy ha hb P' reg' iT hiT0 hiTL hiTLeft hiTOpen hLive'
        (fun g x => x ≠ w₁ ∧ x ∈ geometricBlocked st.placed w₁ ∧ g (spineSlot (Fin.last jT)) ≠ w₁ ∧
          ¬ Collinear (Process.toZ (g (spineSlot (Fin.last jT)))) (Process.toZ w₁) (Process.toZ x))
        (fun g _ _ _ => by
          set a₀ := g (spineSlot (Fin.last jT))
          have hL2 : 2 ≤ L := by dsimp only [L]; unfold ScheduleBase.Lblk; omega
          have hiT2 := iT.2
          by_cases haw₀ : a₀ = w₁
          · rw [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun pr hpr =>
              (mem_filter_mp_any _ hpr).2.2.2.2.2.2.2.1.2.2.1 haw₀), Nat.cast_zero]
            unfold concreteQSlCell concreteQSlHatGen; split_ifs <;> positivity
          · have hLP := hLive' iT (mem_filter_mpr_any _ ⟨Finset.mem_univ _, hiT0, hiTL, fun _ h => (Finset.notMem_empty _ h).elim⟩) hiTOpen
            have hLO : (if decide (iT.1 % 2 = 1) then false else decide ((⟨jT, by omega⟩ : Fin m') ∈ P')) = false →
                paperRefinedCellIsLive p.R0 (band3RegionResCell (reg' (if decide (iT.1 % 2 = 1) then spineSlot ⟨jT + 1, by omega⟩ else midSlot ⟨jT, by omega⟩))) ∧
                k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg' (if decide (iT.1 % 2 = 1) then spineSlot ⟨jT + 1, by omega⟩ else midSlot ⟨jT, by omega⟩))) := by
              intro hF; split_ifs with hM
              · exact hLive' (spineSlot ⟨jT + 1, by omega⟩) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [spineSlot], by simp [spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                  (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
              · rw [if_neg hM] at hF; have hNP : (⟨jT, by omega⟩ : Fin m') ∉ P' := of_decide_eq_false_any _ hF
                exact hLive' (midSlot ⟨jT, by omega⟩) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [midSlot], by simp [midSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                  (by rintro ⟨j, hj, hEq⟩; apply hNP; have hEqJ : (⟨jT, by omega⟩ : Fin m') = j := Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega); rwa [hEqJ])
            have hTrip := card_triple_geomBlocked_noncol_le (by omega) hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hkN hInv hHS hPreExt hNotHaz
              hQSlLo hMomMicro hMomBdy a₀ w₁ haw₀ hw1
              (if decide (iT.1 % 2 = 1) then false else decide ((⟨jT, by omega⟩ : Fin m') ∈ P'))
              (reg' iT) (reg' (if decide (iT.1 % 2 = 1) then spineSlot ⟨jT + 1, by omega⟩ else midSlot ⟨jT, by omega⟩)) hLP hLO
            refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hTrip
            rcases (mem_filter_mp_any _ hpr).2 with ⟨h1, h2, h3, h4, h5, hIn, ⟨h1w, hGB, _, hNC⟩, h7, h8⟩
            exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, h1, h2, h3, h1w, h4, hNC, h5,
              Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hIn).1, hGB⟩, (Finset.mem_inter.mp hIn).2⟩, h7, h8⟩)
      have hCwM : C_w ^ (m' - 1) ≤ C_w ^ m' := pow_le_pow_right₀ hCwGe1 (by omega)
      dsimp only at hM
      refine le_trans (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card fun f hf => ?_))
        (le_trans hM (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)))
      · rcases mem_filter_mp_any _ hf with ⟨hfG, hfAct, h1, h2, h3, h4⟩
        have hEqSp : (⟨(spineSlot (Fin.last jT)).1, by have := (spineSlot (Fin.last jT)).2; omega⟩ : Fin (2 * m' + 1)) =
            spineSlot ⟨(iT.1 - 1) / 2, by omega⟩ := Fin.ext (by dsimp [spineSlot, jT])
        refine mem_filter_mpr_any _ ⟨hfG, hfAct, h1, h2, ?_, ?_⟩
        · rwa [hEqSp]
        · rwa [hEqSp]
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hCwM hCgb0) hSaveNC (by positivity) (by positivity)
    set S_seg := (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
      (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
      (∀ x y : Fin (2 * m' + 1), x ≠ y → x.1 ≠ 0 → y.1 ≠ 0 → p.R0 < bdyLineHeight (f x, f y)) ∧
      f iS ≠ w₁ ∧ f iS ∈ geometricBlocked st.placed w₁ ∧
      (∀ j : Fin (m' + 1), j.1 < m' → f (spineSlot j) ≠ w₁)
    set S_nc := S_seg.filter fun f => ¬ Collinear (Process.toZ (f (spineSlot ⟨jS, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iS))
    set S_col := S_seg.filter fun f => Collinear (Process.toZ (f (spineSlot ⟨jS, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iS))
    have hSp : (S_seg.card : ℝ) ≤ (S_nc.card : ℝ) + (S_col.card : ℝ) := by
      have hSub : S_seg ⊆ S_nc ∪ S_col := fun f hf => by
        by_cases hC : Collinear (Process.toZ (f (spineSlot ⟨jS, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iS))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, hC⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, hC⟩)
      exact_mod_cast le_trans (Finset.card_le_card hSub) (Finset.card_union_le _ _)
    have hNCBd : (S_nc.card : ℝ) ≤ (C_gbT * C_w ^ m') * (1 / (RB2 : ℝ)) *
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hNCL iS hiS0 hiSL hiSLeft hiSOpen)
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfS, hNC⟩
      rcases Finset.mem_filter.mp hfS with ⟨hfG, hfAct, _, h1, h2, hSpNe⟩
      exact Finset.mem_filter.mpr ⟨hfG, hfAct, h1, h2, hSpNe ⟨jS, by omega⟩ (by dsimp; omega), hNC⟩
    have hColBd : (S_col.card : ℝ) ≤ ((C_gbT + 4096 * C_same) * C_w ^ m') * (1 / (RB2 : ℝ)) *
        (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2))) *
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
      by_cases hjS0 : jS = 0
      · -- `jS = 0` and `a ≠ w₁`: `a, f 1, f 2, w₁` all lie on `primLinePts a w₁` (`RB2 < h`) + suffix `[2, 2 m']` via `hConAll (m' - 1)`!
        by_cases hB3AW : RB2 < bdyLineHeight (a, w₁)
        · set mSuf := m' - 1
          let P_suf : Finset (Fin mSuf) := Finset.univ.filter fun t => (⟨t.1 + 1, by omega⟩ : Fin m') ∈ P'
          let reg_suf : Fin (2 * mSuf + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg' ⟨i.1 + 2, by have := i.2; omega⟩
          let sufOf : (Fin (2 * m' + 1) → Fin n × Fin n) → (Fin (2 * mSuf + 1) → Fin n × Fin n) := fun f i => f ⟨i.1 + 2, by have := i.2; omega⟩
          have hL2 := hLive' (spineSlot ⟨1, by omega⟩) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [spineSlot], by simp [spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
          let S2 := st.openSet ∩ primLinePts a w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg' (spineSlot ⟨1, by omega⟩))
          have hF2Card : (S2.card : ℝ) ≤ 64 * ((n : ℝ) / (RB2 : ℝ)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' (spineSlot ⟨1, by omega⟩))) := by
            have hO := (open_primLinePts_inter_region_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy haw hB3AW _ hL2.1 hL2.2).1
            split_ifs at hO
            · have hDiv : (n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ)) ≤ (n : ℝ) / (RB2 : ℝ) :=
                div_le_div_of_nonneg_left hnPos.le hRB2Pos (by exact_mod_cast Nat.le_mul_of_pos_left RB2 hm)
              exact le_trans hO (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDiv (by norm_num)) (Real.exp_pos _).le)
            · exact hO
          let S1 : Finset (Fin n × Fin n) :=
            if (⟨0, by omega⟩ : Fin m') ∈ P' then st.placed ∩ primLinePts a w₁
            else st.openSet ∩ primLinePts a w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg' (midSlot ⟨0, by omega⟩))
          have hF1Card : (S1.card : ℝ) ≤ 64 * (n : ℝ) * slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' (midSlot ⟨0, by omega⟩) := by
            dsimp only [S1]; unfold slotWtAt
            by_cases h0P : (⟨0, by omega⟩ : Fin m') ∈ P'
            · rw [if_pos h0P, if_pos ⟨⟨0, by omega⟩, h0P, rfl⟩]
              have h2 : (st.placed ∩ primLinePts a w₁).card ≤ 2 := by
                by_contra hGt; push Not at hGt
                obtain ⟨s3, hs3Sub, hs3Card⟩ := Finset.exists_subset_card_eq (show 3 ≤ (st.placed ∩ primLinePts a w₁).card by omega)
                obtain ⟨p₁, p₂, p₃, h12, h13, h23, hEq3⟩ := Finset.card_eq_three.mp hs3Card
                have hp1 := Finset.mem_inter.mp (hs3Sub (hEq3 ▸ Finset.mem_insert_self p₁ _))
                have hp2 := Finset.mem_inter.mp (hs3Sub (hEq3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self p₂ _)))
                have hp3 := Finset.mem_inter.mp (hs3Sub (hEq3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₃))))
                have hCol123 : Collinear (Process.toZ p₁) (Process.toZ p₂) (Process.toZ p₃) := by
                  have hC1 := (Finset.mem_filter.mp hp1.2).2; have hC2 := (Finset.mem_filter.mp hp2.2).2; have hC3 := (Finset.mem_filter.mp hp3.2).2
                  have hNeAW : Process.toZ a ≠ Process.toZ w₁ := fun h => haw (toZ_injective h)
                  have h12' := collinear_trans_of_ne hNeAW hC1 hC2
                  have h13' := collinear_trans_of_ne hNeAW hC1 hC3
                  by_cases hp1a : p₁ = a
                  · subst hp1a; exact collinear_trans_of_ne hNeAW hC2 hC3
                  · exact collinear_trans_of_ne (fun h => hp1a (toZ_injective h)) (collinear_symm_123 h12').1 (collinear_symm_123 h13').1
                exact hInv.1 p₁ hp1.1 p₂ hp2.1 p₃ hp3.1 h12 h23 h13 hCol123
              have hCast : ((st.placed ∩ primLinePts a w₁).card : ℝ) ≤ 2 := by exact_mod_cast h2
              have hSimp : 64 * (n : ℝ) * (1 / (n : ℝ)) = 64 := by field_simp [hnPos.ne']
              linarith
            · rw [if_neg h0P, if_neg (by rintro ⟨t, ht, hEq⟩; apply h0P; have hEqT : (⟨0, by omega⟩ : Fin m') = t := Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega); rwa [hEqT])]
              have hL1 := hLive' (midSlot ⟨0, by omega⟩) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [midSlot], by simp [midSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                (by rintro ⟨t, ht, hEq⟩; apply h0P; have hEqT : (⟨0, by omega⟩ : Fin m') = t := Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega); rwa [hEqT])
              have hO := (open_primLinePts_inter_region_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy haw hB3AW _ hL1.1 hL1.2).1
              split_ifs at hO
              · have hDiv : (n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ)) ≤ (n : ℝ) :=
                  div_le_self hnPos.le (by exact_mod_cast (by nlinarith : 1 ≤ m_micro * RB2))
                exact le_trans hO (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDiv (by norm_num)) (Real.exp_pos _).le)
              · have hDiv : (n : ℝ) / (RB2 : ℝ) ≤ (n : ℝ) := div_le_self hnPos.le (by exact_mod_cast hRB2)
                exact le_trans hO (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDiv (by norm_num)) (Real.exp_pos _).le)
          have hSufC : ∀ (x : Fin n × Fin n), x ∉ st.placed →
              (((S_col.image sufOf).filter fun h => h (spineSlot (0 : Fin (mSuf + 1))) = x).card : ℝ) ≤
              C_same * (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2))) *
                ∏ i ∈ segFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i := fun x hxNP => by
            set Hx := (S_col.image sufOf).filter fun h => h (spineSlot (0 : Fin (mSuf + 1))) = x
            have hSub : Hx ⊆ (Finset.univ : Finset (Fin (2 * mSuf + 1) → Band1StateSig p.R0)).biUnion fun σ =>
                (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x b ⟨fun t => decide (t ∈ P_suf), reg_suf, σ⟩)).filter
                  fun h => IsBand3StateValidRes ⟨fun t => decide (t ∈ P_suf), reg_suf, σ⟩
                    (ConResIdx.tier0 (n := n) x b ⟨fun t => decide (t ∈ P_suf), reg_suf, σ⟩).isPinnedSlot st h := fun h hh => by
              rcases Finset.mem_filter.mp hh with ⟨hhIm, hh0⟩
              rcases Finset.mem_image.mp hhIm with ⟨f, hf, rfl⟩
              rcases Finset.mem_filter.mp (Finset.mem_filter.mp hf).1 with ⟨hfG, hfAct, hR0S, _, _, _⟩
              rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hfEnd, hReg, hTrip, hDist⟩
              refine Finset.mem_biUnion.mpr ⟨fun i => siteStateSig st (sufOf f i), Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
              · unfold conResGeo; dsimp only [ConResIdx.pathLen]
                exact mem_filter_mpr_any _ ⟨Finset.mem_univ _,
                  fun i₁ i₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [sufOf] at this; omega),
                  ⟨fun hEq => by
                    have hEnd : sufOf f (spineSlot (Fin.last mSuf)) = b := by dsimp [sufOf]; convert hfEnd using 2; exact Fin.ext (by dsimp [spineSlot]; omega)
                    have := congrArg Fin.val (hInj (hh0.trans (hEq.trans hEnd.symm))); dsimp [sufOf, spineSlot] at this; omega,
                   hh0, by dsimp [sufOf]; convert hfEnd using 2; exact Fin.ext (by dsimp [spineSlot]; omega)⟩,
                  fun i hNP => hReg ⟨i.1 + 2, by have := i.2; omega⟩ (by dsimp; omega) (by have hpin := not_or.mp hNP; dsimp; omega),
                  fun i₁ i₂ hne _ => hR0S ⟨i₁.1 + 2, by have := i₁.2; omega⟩ ⟨i₂.1 + 2, by have := i₂.2; omega⟩
                    (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) (by dsimp; omega) (by dsimp; omega),
                  fun t => by
                    have hT := hTrip ⟨t.1 + 1, by have := t.2; omega⟩
                    have e1 : (⟨(spineSlot t.castSucc).1 + 2, by have := (spineSlot t.castSucc).2; omega⟩ : Fin (2 * m' + 1)) =
                        spineSlot (⟨t.1 + 1, by have := t.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [spineSlot]; omega)
                    have e2 : (⟨(midSlot t).1 + 2, by have := (midSlot t).2; omega⟩ : Fin (2 * m' + 1)) =
                        midSlot ⟨t.1 + 1, by have := t.2; omega⟩ := Fin.ext (by dsimp [midSlot]; omega)
                    have e3 : (⟨(spineSlot t.succ).1 + 2, by have := (spineSlot t.succ).2; omega⟩ : Fin (2 * m' + 1)) =
                        spineSlot (⟨t.1 + 1, by have := t.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [spineSlot]; omega)
                    dsimp only [sufOf]; rw [e1, e2, e3]; exact hT,
                  fun t₁ t₂ hne => by
                    have hD := hDist ⟨t₁.1 + 1, by have := t₁.2; omega⟩ ⟨t₂.1 + 1, by have := t₂.2; omega⟩
                      (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                    have e1 : (⟨(spineSlot t₁.castSucc).1 + 2, by have := (spineSlot t₁.castSucc).2; omega⟩ : Fin (2 * m' + 1)) =
                        spineSlot (⟨t₁.1 + 1, by have := t₁.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [spineSlot]; omega)
                    have e2 : (⟨(spineSlot t₁.succ).1 + 2, by have := (spineSlot t₁.succ).2; omega⟩ : Fin (2 * m' + 1)) =
                        spineSlot (⟨t₁.1 + 1, by have := t₁.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [spineSlot]; omega)
                    have e3 : (⟨(spineSlot t₂.castSucc).1 + 2, by have := (spineSlot t₂.castSucc).2; omega⟩ : Fin (2 * m' + 1)) =
                        spineSlot (⟨t₂.1 + 1, by have := t₂.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [spineSlot]; omega)
                    have e4 : (⟨(spineSlot t₂.succ).1 + 2, by have := (spineSlot t₂.succ).2; omega⟩ : Fin (2 * m' + 1)) =
                        spineSlot (⟨t₂.1 + 1, by have := t₂.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [spineSlot]; omega)
                    dsimp only [sufOf]; rw [e1, e2, e3, e4]; exact hD⟩
              · intro i hNP hPl
                have hA := hfAct ⟨i.1 + 2, by have := i.2; omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp; omega,
                  by have hpin := not_or.mp hNP; dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                unfold Band3PathTemplateRes.isPlaced at hPl; split_ifs at hPl with hOdd
                · have htMem := (Finset.mem_filter.mp (((fun {P : Prop} (inst : Decidable P) (h : @decide P inst = true) => @of_decide_eq_true P inst h) _ hPl))).2
                  unfold IsSlotActiveAt at hA; rwa [if_pos ⟨⟨i.1 / 2 + 1, by have := i.2; omega⟩, htMem, Fin.ext (by dsimp [midSlot]; omega)⟩] at hA
              · intro i hNP hOp
                have hA := hfAct ⟨i.1 + 2, by have := i.2; omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp; omega,
                  by have hpin := not_or.mp hNP; dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                refine ⟨?_, rfl⟩; unfold IsSlotActiveAt at hA
                rwa [if_neg (by
                  rintro ⟨t, htP, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
                  unfold Band3PathTemplateRes.isPlaced at hOp; rw [dif_pos (by omega)] at hOp
                  have hMem : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin mSuf) ∈ P_suf :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert htP using 1; try exact Fin.ext (by dsimp; omega)⟩
                  exact (fun {P : Prop} (inst : Decidable P) (h : @decide P inst = false) => @of_decide_eq_false P inst h) _ hOp hMem)] at hA
            have hEachSig : ∀ σ : Fin (2 * mSuf + 1) → Band1StateSig p.R0,
                conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x b ⟨fun t => decide (t ∈ P_suf), reg_suf, σ⟩) st ≤
                C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2))) *
                  ∏ i ∈ segFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i := fun σ => by
              let r_s : ConResIdx n p.R0 M_dir m_micro D₀ mSuf := ConResIdx.tier0 x b ⟨fun t => decide (t ∈ P_suf), reg_suf, σ⟩
              have hConS := hConAll mSuf (by dsimp only [p] at hm'Lo; omega) (by dsimp only [p] at hm'Hi; omega) r_s (fun i hi => by
                have hi2 : i.1 < 2 * mSuf + 1 := i.2
                refine hLive' ⟨i.1 + 2, by omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp; omega,
                  by have hpin := not_or.mp (mem_filter_mp_any _ hi).2; dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
                rintro ⟨t, htP, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
                have hOp := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
                unfold Band3PathTemplateRes.isPlaced at hOp; dsimp [r_s, ConResIdx.template] at hOp; rw [dif_pos (by omega)] at hOp
                have hMem : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin mSuf) ∈ P_suf :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert htP using 1; try exact Fin.ext (by dsimp; omega)⟩
                exact (fun {P : Prop} (inst : Decidable P) (h : @decide P inst = false) => @of_decide_eq_false P inst h) _ hOp hMem) ⟨hxNP, hb⟩
              have hGeoBd : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s).card : ℝ) ≤ 600 * (24 : ℝ) ^ p.Mstk * conResGeoFloor r_s := by
                have hG0 := (card_conResGeo_bounds (by omega) p.R0 M_dir RB2 R_bdy hRB2 (le_trans hRB2LeR hRLeN) hm D₀ _ (by omega) r_s).1
                have h24 : (24 : ℝ) ^ mSuf ≤ (24 : ℝ) ^ p.Mstk := pow_le_pow_right₀ (by norm_num) (by omega)
                nlinarith [(conResGeoFloor_pos (by omega) r_s).le]
              have hProdEq : (∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                  (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i))) =
                  ∏ i ∈ segFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i := by
                have hPart : segFreeSlots (∅ : Finset (Fin mSuf)) = r_s.template.placedSlots ∪ r_s.freeOpenSlots := by
                  ext i; erw [Finset.mem_union]; constructor
                  · intro hi; rcases (mem_filter_mp_any _ hi).2 with ⟨h0, hL, _⟩
                    cases hP : r_s.template.isPlaced i
                    · exact Or.inr (mem_filter_mpr_any _ ⟨mem_filter_mpr_any _ ⟨Finset.mem_univ _, hP⟩, not_or.mpr ⟨h0, hL⟩⟩)
                    · exact Or.inl (mem_filter_mpr_any _ ⟨Finset.mem_univ _, hP⟩)
                  · rintro (hPl | hOp)
                    · have hNP := r_s.not_isPinnedSlot_of_mem_placedSlots hPl
                      exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, (not_or.mp hNP).1, (not_or.mp hNP).2, fun _ h => (Finset.notMem_empty _ h).elim⟩
                    · have hNP := (mem_filter_mp_any _ hOp).2
                      exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, (not_or.mp hNP).1, (not_or.mp hNP).2, fun _ h => (Finset.notMem_empty _ h).elim⟩
                have hD : Disjoint r_s.template.placedSlots r_s.freeOpenSlots := Finset.disjoint_left.mpr fun i h1 h2 => by
                  have a1 := (mem_filter_mp_any _ h1).2; have a2 := (mem_filter_mp_any _ (mem_filter_mp_any _ h2).1).2; rw [a1] at a2; cases a2
                rw [hPart]
                calc (∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                        (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i)))
                    = (∏ i ∈ r_s.template.placedSlots, slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i) *
                      (∏ i ∈ r_s.freeOpenSlots, slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i) := by
                        congr 1
                        · refine Finset.prod_congr rfl fun i hi => ?_
                          have hi2 : i.1 < 2 * mSuf + 1 := i.2
                          have hP := (mem_filter_mp_any _ hi).2; unfold Band3PathTemplateRes.isPlaced at hP; dsimp [r_s, ConResIdx.template] at hP
                          unfold slotWtAt; split_ifs at hP with hOdd
                          · rw [if_pos ⟨⟨i.1 / 2, by omega⟩, (of_decide_eq_true_any _ hP), Fin.ext (by dsimp [midSlot]; omega)⟩]
                        · refine Finset.prod_congr rfl fun i hi => ?_
                          have hF := (mem_filter_mp_any _ (mem_filter_mp_any _ hi).1).2; unfold slotWtAt
                          rw [if_neg (by rintro ⟨t, ht, rfl⟩; dsimp only [r_s, ConResIdx.template] at hF; erw [Band3PathTemplateRes.isPlaced_midSlot] at hF; exact of_decide_eq_false_any _ hF ht)]; rfl
                  _ = ∏ i ∈ r_s.template.placedSlots ∪ r_s.freeOpenSlots, slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i :=
                        by erw [Finset.prod_union hD]
              have hFlEq : conResGeoFloor r_s = 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2)) := by
                unfold conResGeoFloor; dsimp only [r_s]; (conv_rhs => rw [show mSuf = (mSuf - 2) + 2 by omega, pow_add]); field_simp [hnPos.ne'] <;> ring
              unfold conResVScale at hConS
              have hProdNN : 0 ≤ ∏ i ∈ segFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i :=
                Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
              calc conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r_s st
                  ≤ C_con * ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s).card : ℝ) + conResGeoFloor r_s) *
                      ((∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                       (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i))))) := by
                    linarith [show C_con * ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s).card : ℝ) + conResGeoFloor r_s) *
                        (∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                        (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i)))) =
                      C_con * ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r_s).card : ℝ) + conResGeoFloor r_s) *
                        ((∏ _i ∈ r_s.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                         (∏ i ∈ r_s.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_s.template.region i))))) by ring]
                _ ≤ C_con * (((600 * (24 : ℝ) ^ p.Mstk + 1) * conResGeoFloor r_s) * _) := by
                    rw [hProdEq]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hProdNN) hCcon
                _ = _ := by rw [hFlEq]; ring
            have hCardSig : ((Fintype.card (Fin (2 * mSuf + 1) → Band1StateSig p.R0) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) := by
              rw [Fintype.card_fun, Fintype.card_fin]
              have hSig : Fintype.card (Band1StateSig p.R0) = 2 ^ D := by unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]
              rw [hSig, ← pow_mul]; push_cast; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by omega))
            have hSumS : (Hx.card : ℝ) ≤ ∑ σ : Fin (2 * mSuf + 1) → Band1StateSig p.R0,
                conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x b ⟨fun t => decide (t ∈ P_suf), reg_suf, σ⟩) st := by
              have hC : (Hx.card : ℝ) ≤ ∑ σ : Fin (2 * mSuf + 1) → Band1StateSig p.R0,
                  (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x b ⟨fun t => decide (t ∈ P_suf), reg_suf, σ⟩)).filter
                    fun h => IsBand3StateValidRes ⟨fun t => decide (t ∈ P_suf), reg_suf, σ⟩
                      (ConResIdx.tier0 (n := n) x b ⟨fun t => decide (t ∈ P_suf), reg_suf, σ⟩).isPinnedSlot st h).card : ℝ) := by
                exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
              refine le_trans hC (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_))
              unfold conResRawCount band3PathCountRes conResGeo; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] <;> exact congrArg Nat.cast (congrArg Finset.card (by ext f; exact ⟨fun hf => mem_filter_mpr_any _ (mem_filter_mp_any _ hf), fun hf => mem_filter_mpr_any _ (mem_filter_mp_any _ hf)⟩))
            calc (Hx.card : ℝ)
                ≤ ∑ _σ : Fin (2 * mSuf + 1) → Band1StateSig p.R0, _ := le_trans hSumS (Finset.sum_le_sum fun σ _ => hEachSig σ)
              _ = ((Fintype.card (Fin (2 * mSuf + 1) → Band1StateSig p.R0) : ℕ) : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              _ ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * _ := mul_le_mul_of_nonneg_right hCardSig (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                    (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
              _ = _ := by dsimp [C_same]; ring
          -- Partition `S_col` over `(u₁, u₂) ∈ S1 ×ˢ S2`!
          have hSubP : S_col ⊆ (S1 ×ˢ S2).biUnion fun pr => S_col.filter fun f => f (midSlot ⟨0, by omega⟩) = pr.1 ∧ f (spineSlot ⟨1, by omega⟩) = pr.2 := by
            intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfS, hCol⟩
            rcases Finset.mem_filter.mp hfS with ⟨hfG, hfAct, _, _, _, _⟩
            rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hf0, _, hReg, hTrip, _⟩
            have hSp0 : (⟨jS, by omega⟩ : Fin (m' + 1)) = 0 := Fin.ext hjS0
            rw [hSp0, hf0] at hCol
            have hT0 : Collinear (Process.toZ (f (spineSlot (0 : Fin (m' + 1))))) (Process.toZ (f (midSlot (⟨0, by omega⟩ : Fin m')))) (Process.toZ (f (spineSlot (⟨1, by omega⟩ : Fin (m' + 1))))) := (hTrip ⟨0, by omega⟩).1
            rw [hf0] at hT0
            have hNe : a ≠ f iS := fun h => by have := congrArg Fin.val (hInj (hf0.trans h)); dsimp [spineSlot] at this; omega
            have hOn : ∀ x, Collinear (Process.toZ a) (Process.toZ (f iS)) (Process.toZ x) → x ∈ primLinePts a w₁ := fun x hx =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, collinear_trans_of_ne (fun hc => hNe (toZ_injective hc)) (collinear_symm_123 hCol).2.1 hx⟩
            have hi12 : iS.1 = 1 ∨ iS.1 = 2 := by dsimp [jS] at hjS0; omega
            have hf1L : f (midSlot ⟨0, by omega⟩) ∈ primLinePts a w₁ := by
              rcases hi12 with h1 | h2
              · have : iS = midSlot ⟨0, by omega⟩ := Fin.ext h1; erw [← this]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩
              · have : iS = spineSlot ⟨1, by omega⟩ := Fin.ext h2; rw [this] at hOn; exact hOn _ (collinear_symm_123 hT0).2.1
            have hf2L : f (spineSlot ⟨1, by omega⟩) ∈ primLinePts a w₁ := by
              rcases hi12 with h1 | h2
              · have : iS = midSlot ⟨0, by omega⟩ := Fin.ext h1; rw [this] at hOn; exact hOn _ hT0
              · have : iS = spineSlot ⟨1, by omega⟩ := Fin.ext h2; erw [← this]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩
            have hf1M : f (midSlot ⟨0, by omega⟩) ∈ S1 := by
              dsimp only [S1]; have hA := hfAct (midSlot ⟨0, by omega⟩) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [midSlot], by simp [midSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
              unfold IsSlotActiveAt at hA; by_cases h0P : (⟨0, by omega⟩ : Fin m') ∈ P'
              · rw [if_pos h0P]; rw [if_pos ⟨⟨0, by omega⟩, h0P, rfl⟩] at hA; exact Finset.mem_inter.mpr ⟨hA, hf1L⟩
              · rw [if_neg h0P]; rw [if_neg (by rintro ⟨t, ht, hEq⟩; apply h0P; have hEqT : (⟨0, by omega⟩ : Fin m') = t := Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega); rwa [hEqT])] at hA
                exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hA, hf1L⟩, hReg (midSlot ⟨0, by omega⟩) (by simp [midSlot]) (by simp [midSlot]; omega)⟩
            have hf2M : f (spineSlot ⟨1, by omega⟩) ∈ S2 := by
              have hA := (isSlotActiveAt_spineSlot st P' ⟨1, by omega⟩ _).mp (hfAct (spineSlot ⟨1, by omega⟩) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [spineSlot], by simp [spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩))
              exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hA, hf2L⟩, hReg (spineSlot ⟨1, by omega⟩) (by simp [spineSlot]) (by simp [spineSlot]; omega)⟩
            exact Finset.mem_biUnion.mpr ⟨(f (midSlot ⟨0, by omega⟩), f (spineSlot ⟨1, by omega⟩)), Finset.mem_product.mpr ⟨hf1M, hf2M⟩, Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩
          have hEachPair : ∀ pr ∈ S1 ×ˢ S2, ((S_col.filter fun f => f (midSlot ⟨0, by omega⟩) = pr.1 ∧ f (spineSlot ⟨1, by omega⟩) = pr.2).card : ℝ) ≤
              C_same * (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2))) *
                ∏ i ∈ segFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i := fun pr hpr => by
            have h2NP : pr.2 ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_product.mp hpr).2).1).1
            have hInjS : Set.InjOn sufOf ((S_col.filter fun f => f (midSlot ⟨0, by omega⟩) = pr.1 ∧ f (spineSlot ⟨1, by omega⟩) = pr.2) : Set _) := by
              intro f₁ hf₁ f₂ hf₂ hEq
              rcases Finset.mem_filter.mp hf₁ with ⟨h1c, hm1, _⟩; rcases Finset.mem_filter.mp hf₂ with ⟨h2c, hm2, _⟩
              have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1c).1).1).2.2.1
              have ha2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2c).1).1).2.2.1
              funext i
              by_cases h0 : i.1 = 0
              · have : i = spineSlot 0 := Fin.ext h0; rw [this, ha1, ha2]
              · by_cases h1 : i.1 = 1
                · have : i = midSlot ⟨0, by omega⟩ := Fin.ext h1; rw [this, hm1, hm2]
                · have := congrFun hEq ⟨i.1 - 2, by have := i.2; omega⟩; dsimp [sufOf] at this
                  have hi : (⟨i.1 - 2 + 2, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = i := Fin.ext (by dsimp; omega); rwa [hi] at this
            have hImgSub : (S_col.filter fun f => f (midSlot ⟨0, by omega⟩) = pr.1 ∧ f (spineSlot ⟨1, by omega⟩) = pr.2).image sufOf ⊆
                (S_col.image sufOf).filter fun h => h (spineSlot (0 : Fin (mSuf + 1))) = pr.2 := by
              intro h hh; rcases Finset.mem_image.mp hh with ⟨f, hf, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨f, (Finset.mem_filter.mp hf).1, rfl⟩,
                by have hE : (⟨(spineSlot (0 : Fin (mSuf + 1))).1 + 2, by omega⟩ : Fin (2 * m' + 1)) = spineSlot ⟨1, by omega⟩ := Fin.ext (by dsimp [spineSlot]); dsimp only [sufOf]; rw [hE]; exact (Finset.mem_filter.mp hf).2.2⟩
            have hCL : (S_col.filter fun f => f (midSlot ⟨0, by omega⟩) = pr.1 ∧ f (spineSlot ⟨1, by omega⟩) = pr.2).card ≤
                ((S_col.image sufOf).filter fun h => h (spineSlot (0 : Fin (mSuf + 1))) = pr.2).card := by
              rw [← Finset.card_image_of_injOn hInjS]; exact Finset.card_le_card hImgSub
            exact le_trans (Nat.cast_le (α := ℝ).mpr hCL) (hSufC pr.2 h2NP)
          have hProd0 : slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' (midSlot ⟨0, by omega⟩) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' (spineSlot ⟨1, by omega⟩))) *
              (∏ i ∈ segFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i) =
              ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
            let S_hd : Finset (Fin (2 * m' + 1)) := {midSlot ⟨0, by omega⟩, spineSlot ⟨1, by omega⟩}
            let S_tl := (segFreeSlots (∅ : Finset (Fin m'))).filter fun i => 2 < i.1
            have hPart : segFreeSlots (∅ : Finset (Fin m')) = S_hd ∪ S_tl := by
              ext i; simp only [segFreeSlots, S_hd, S_tl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, false_and, false_implies, not_false_eq_true, implies_true, and_true, Finset.mem_insert, Finset.mem_singleton, midSlot, spineSlot]
              constructor
              · intro ⟨h0, hL⟩; by_cases h1 : i.1 = 1; exact Or.inl (Or.inl (Fin.ext h1))
                · by_cases h2 : i.1 = 2; exact Or.inl (Or.inr (Fin.ext h2))
                  · exact Or.inr ⟨⟨h0, hL⟩, by omega⟩
              · rintro ((rfl | rfl) | ⟨h, _⟩)
                · exact ⟨by dsimp; omega, by dsimp; omega⟩
                · exact ⟨by dsimp; omega, by dsimp; omega⟩
                · exact h
            have hD : Disjoint S_hd S_tl := Finset.disjoint_left.mpr fun i h1 h2 => by
              have := (Finset.mem_filter.mp h2).2
              rcases Finset.mem_insert.mp h1 with rfl | h1b
              · dsimp [midSlot] at this; omega
              · rw [Finset.mem_singleton.mp h1b] at this; dsimp [spineSlot] at this; omega
            rw [hPart, Finset.prod_union hD]
            have hP1 : slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' (midSlot ⟨0, by omega⟩) *
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' (spineSlot ⟨1, by omega⟩))) =
                ∏ i ∈ S_hd, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
              dsimp [S_hd]; rw [Finset.prod_pair (fun h => by have := congrArg Fin.val h; dsimp [midSlot, spineSlot] at this; omega)]
              congr 1; unfold slotWtAt; rw [if_neg (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)]
            have hP2 : ∏ i ∈ segFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i =
                ∏ i ∈ S_tl, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i :=
              Finset.prod_bij (fun i _ => ⟨i.1 + 2, by have := i.2; omega⟩)
                (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega,
                  by have := (Finset.mem_filter.mp hi).2.2.1; dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩,
                  by have := (Finset.mem_filter.mp hi).2.1; dsimp; omega⟩)
                (fun i₁ _ i₂ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega))
                (fun y hy => ⟨⟨y.1 - 2, by have := (Finset.mem_filter.mp hy).2; have := y.2; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hy).2; dsimp; omega,
                    by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.2.1; have := (Finset.mem_filter.mp hy).2; dsimp; omega,
                    fun _ h => (Finset.notMem_empty _ h).elim⟩, Fin.ext (by have := (Finset.mem_filter.mp hy).2; dsimp; omega)⟩)
                (fun i _ => by
                  unfold slotWtAt; dsimp [reg_suf]; refine ite_congr_prop_any ?_; constructor
                  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t.1 + 1, by omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [midSlot]; omega)⟩
                  · rintro ⟨t, ht, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
                    exact ⟨⟨t.1 - 1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hEqT : (⟨t.1 - 1 + 1, by have := i.2; omega⟩ : Fin m') = t := Fin.ext (by dsimp; omega); rwa [hEqT]⟩, Fin.ext (by dsimp [midSlot]; omega)⟩)
            rw [hP1, hP2]
          have hSumC : (S_col.card : ℝ) ≤ ∑ pr ∈ S1 ×ˢ S2, ((S_col.filter fun f => f (midSlot ⟨0, by omega⟩) = pr.1 ∧ f (spineSlot ⟨1, by omega⟩) = pr.2).card : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card hSubP) Finset.card_biUnion_le
          have hPairProd : ((S1 ×ˢ S2).card : ℝ) ≤ 4096 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (1 / (RB2 : ℝ)) *
              slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' (midSlot ⟨0, by omega⟩) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' (spineSlot ⟨1, by omega⟩))) := by
            rw [Finset.card_product, Nat.cast_mul]
            have hM := mul_le_mul hF1Card hF2Card (Nat.cast_nonneg _) (mul_nonneg (by positivity) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
            have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) := by nlinarith [sq_nonneg (n : ℝ)]
            have hM2 : (64 * (n : ℝ) * slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' (midSlot ⟨0, by omega⟩)) *
                (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' (spineSlot ⟨1, by omega⟩)))) =
                4096 * ((n : ℝ) ^ 2) * (1 / (RB2 : ℝ)) *
                  slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' (midSlot ⟨0, by omega⟩) *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' (spineSlot ⟨1, by omega⟩))) := by ring
            rw [hM2] at hM
            refine le_trans hM (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le) (Real.exp_pos _).le)
          have hPowE : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf / ((n : ℝ) ^ 2)) =
              ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2) := by
            rw [← mul_div_assoc, ← pow_succ']; congr 2; omega
          have hCLe : 4096 * C_same ≤ (C_gbT + 4096 * C_same) * C_w ^ m' := by
            have hCw1 : 1 ≤ C_w ^ m' := one_le_pow₀ hCwGe1; nlinarith
          calc (S_col.card : ℝ)
              ≤ ∑ _pr ∈ S1 ×ˢ S2, _ := le_trans hSumC (Finset.sum_le_sum hEachPair)
            _ = ((S1 ×ˢ S2).card : ℝ) * _ := (Finset.sum_const _).trans (nsmul_eq_mul _ _)
            _ ≤ _ := mul_le_mul_of_nonneg_right hPairProd (mul_nonneg (mul_nonneg hCsame0 (by positivity))
                  (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
            _ = (4096 * C_same) * (1 / (RB2 : ℝ)) * (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2))) *
                  ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
                rw [← hProd0, ← hPowE]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (by positivity)) (by positivity))
                  (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
        · -- `¬ RB2 < bdyLineHeight (a, w₁)`: `S_col = ∅`!
          have hEmp : S_col = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro f hf
            rcases Finset.mem_filter.mp hf with ⟨hfS, hCol⟩
            rcases Finset.mem_filter.mp hfS with ⟨hfG, _, _, _, _, _⟩
            rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hf0, _, _, hTrip, _⟩
            have hSp0 : (⟨jS, by omega⟩ : Fin (m' + 1)) = 0 := Fin.ext hjS0
            rw [hSp0, hf0] at hCol
            have hT0 := hTrip ⟨0, by omega⟩; rw [show spineSlot (⟨0, by omega⟩ : Fin m').castSucc = spineSlot 0 from rfl, hf0] at hT0
            have hNe : a ≠ f iS := fun h => by have := congrArg Fin.val (hInj (hf0.trans h)); dsimp [spineSlot] at this; omega
            have hH : bdyLineHeight (a, w₁) = bdyLineHeight (a, f iS) := bdyLineHeight_eq_of_collinear_ne haw hNe hCol
            have hH2 : bdyLineHeight (a, f iS) = bdyLineHeight (a, f (spineSlot ⟨1, by omega⟩)) := by
              have hi12 : iS.1 = 1 ∨ iS.1 = 2 := by dsimp [jS] at hjS0; omega
              rcases hi12 with h1 | h2
              · have hE : iS = midSlot ⟨0, by omega⟩ := Fin.ext h1
                have hEqF : f iS = f (midSlot ⟨0, by omega⟩) := congrArg f hE
                rw [hEqF]
                exact bdyLineHeight_eq_of_collinear_ne (hEqF ▸ hNe)
                  (fun h => by have := congrArg Fin.val (hInj (hf0.trans h)); dsimp [spineSlot] at this; omega) hT0.1
              · have hE : iS = spineSlot ⟨1, by omega⟩ := Fin.ext h2
                have hEqF : f iS = f (spineSlot ⟨1, by omega⟩) := congrArg f hE
                rw [hEqF]
            exact hB3AW (by rw [hH, hH2]; exact hT0.2)
          rw [hEmp, Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
      · -- `0 < jS`: shift pin to `iShift = spineSlot jS` inside triple `jS - 1` (non-collinear by `hDist`!)!
        let iShift : Fin (2 * m' + 1) := spineSlot ⟨jS, by omega⟩
        have hSubSh : S_col ⊆ (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
            (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
            f iShift ≠ w₁ ∧ f iShift ∈ geometricBlocked st.placed w₁ ∧
            f (spineSlot ⟨(iShift.1 - 1) / 2, by omega⟩) ≠ w₁ ∧
            ¬ Collinear (Process.toZ (f (spineSlot ⟨(iShift.1 - 1) / 2, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iShift)) := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfS, hCol⟩
          rcases Finset.mem_filter.mp hfS with ⟨hfG, hfAct, _, h1, h2, hSpNe⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, _, _, hTrip, hDist⟩
          have hShOp := (isSlotActiveAt_spineSlot st P' ⟨jS, by omega⟩ _).mp
            (hfAct iShift (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp [iShift, spineSlot]; omega, by dsimp [iShift, spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩))
          have hShGB := hGBProp (f iShift) (f iS) w₁ (hSpNe ⟨jS, by omega⟩ (by dsimp; omega)) h1 h2 hCol (Finset.disjoint_left.mp hDisj hShOp)
          have hPrevEq : (⟨(iShift.1 - 1) / 2, by omega⟩ : Fin (m' + 1)) = ⟨jS - 1, by omega⟩ := Fin.ext (by dsimp [iShift, spineSlot]; omega)
          have hNCPrev : ¬ Collinear (Process.toZ (f (spineSlot ⟨(iShift.1 - 1) / 2, by omega⟩))) (Process.toZ w₁) (Process.toZ (f iShift)) := by
            rw [hPrevEq]; intro hColP
            have hT := (hTrip ⟨jS, by omega⟩).1
            have hNeShW : Process.toZ (f iShift) ≠ Process.toZ w₁ := fun h => hSpNe ⟨jS, by omega⟩ (by dsimp; omega) (toZ_injective h)
            have hCol3 := collinear_trans_of_ne hNeShW (collinear_symm_123 hColP).2.2.1 hCol
            have hNeShS : Process.toZ (f iShift) ≠ Process.toZ (f iS) := fun h => by
              have := congrArg Fin.val (hInj (toZ_injective h)); dsimp [iShift, spineSlot, jS] at this; omega
            have hColEnd : Collinear (Process.toZ (f (spineSlot ⟨jS - 1, by omega⟩))) (Process.toZ (f iShift)) (Process.toZ (f (spineSlot ⟨jS + 1, by omega⟩))) := by
              by_cases hM : iS.1 = 2 * jS + 2
              · have : iS = spineSlot ⟨jS + 1, by omega⟩ := Fin.ext (by dsimp [spineSlot]; exact hM)
                rw [← this]; exact (collinear_symm_123 hCol3).1
              · have hE : iS = midSlot ⟨jS, by omega⟩ := Fin.ext (by dsimp [midSlot, jS] at *; omega)
                have hEqF : f iS = f (midSlot ⟨jS, by omega⟩) := congrArg f hE
                rw [hEqF] at hCol3 hNeShS
                exact (collinear_symm_123 (collinear_trans_of_ne hNeShS (collinear_symm_123 hCol3).2.1 hT)).1
            have hD := hDist ⟨jS - 1, by omega⟩ ⟨jS, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            have hSp1 : (⟨jS - 1, by omega⟩ : Fin m').castSucc = ⟨jS - 1, by omega⟩ := rfl
            have hSp2 : (⟨jS - 1, by omega⟩ : Fin m').succ = ⟨jS, by omega⟩ := Fin.ext (by dsimp; omega)
            have hSp3 : (⟨jS, by omega⟩ : Fin m').castSucc = ⟨jS, by omega⟩ := rfl
            have hSp4 : (⟨jS, by omega⟩ : Fin m').succ = ⟨jS + 1, by omega⟩ := Fin.ext rfl
            rw [hSp1, hSp2, hSp3, hSp4] at hD
            rcases hD with hN | hN; exact hN (by unfold Collinear; ring); exact hN hColEnd
          exact Finset.mem_filter.mpr ⟨hfG, hfAct, hSpNe ⟨jS, by omega⟩ (by dsimp; omega), hShGB, hSpNe ⟨(iShift.1 - 1) / 2, by omega⟩ (by dsimp [iShift, spineSlot]; omega), hNCPrev⟩
        have hN := hNCL iShift (by dsimp [iShift, spineSlot]; omega) (by dsimp [iShift, spineSlot]; omega)
          (by dsimp [iShift, spineSlot]; omega) (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [iShift, spineSlot, midSlot] at this; omega)
        exact le_trans (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubSh)) hN)
          (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
            (by nlinarith [pow_nonneg (by linarith : 0 ≤ C_w) m']) (by positivity))
            (le_mul_of_one_le_left (by positivity) hTau500) (by positivity) (by positivity))
            (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
    have hProdNN : 0 ≤ ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i :=
      Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
    have hNCBd' : (S_nc.card : ℝ) ≤ (C_gbT * C_w ^ m') * (1 / (RB2 : ℝ)) *
        (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2))) *
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i :=
      le_trans hNCBd (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hTau500) (by positivity)) hProdNN)
    have hC := add_le_add hNCBd' hColBd
    linarith [show ((C_gbT * C_w ^ m') + ((C_gbT + 4096 * C_same) * C_w ^ m')) * (1 / (RB2 : ℝ)) *
        (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2))) *
        (∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i) =
      ((2 * C_gbT + 4096 * C_same) * C_w ^ m') * (1 / (RB2 : ℝ)) *
        (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2))) *
        (∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i) by ring]
  -- Helper B: Prefix-pair segment pin (`i₁.1 < 2 * j₂`, `j₂ + L < m'`, `i₂` open, `i₁` open/endpoint)!
  have hSegPrefPair : ∀ (m' : ℕ) (hm'Lo : p.Maux + 1 ≤ m') (hm'Hi : m' ≤ p.Mstk)
      (a b : Fin n × Fin n) (ha : a ∉ st.placed) (hb : b ∉ st.placed)
      (P' : Finset (Fin m')) (reg' : Fin (2 * m' + 1) → Band3RegionRes p.R0 M_dir m_micro D₀)
      (i₁ i₂ : Fin (2 * m' + 1)) (hi₂0 : i₂.1 ≠ 0) (hi₂L : i₂.1 ≠ 2 * m')
      (h1Lt2 : i₁.1 < 2 * ((i₂.1 - 1) / 2)) (hj₂Left : (i₂.1 - 1) / 2 + L < m')
      (hi₁Open : ¬ (∃ j ∈ P', i₁ = midSlot j)) (hi₂Open : ¬ (∃ j ∈ P', i₂ = midSlot j))
      (hLive' : ∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), ¬ (∃ j ∈ P', i = midSlot j) →
        paperRefinedCellIsLive p.R0 (band3RegionResCell (reg' i)) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg' i))),
      (((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
          (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
          f i₂ ∈ geometricBlocked st.placed (f i₁)).card : ℝ) ≤
        (2 * C_gbT * C_w ^ m') * (1 / (RB2 : ℝ)) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
    intro m' hm'Lo hm'Hi a b ha hb P' reg' i₁ i₂ hi₂0 hi₂L h1Lt2 hj₂Left hi₁Open hi₂Open hLive'
    set j₂ := (i₂.1 - 1) / 2
    have hj₂Pos : 0 < j₂ := by omega
    have hPairNC : ∀ (iT : Fin (2 * m' + 1)) (hiT0 : iT.1 ≠ 0) (hiTL : iT.1 ≠ 2 * m')
        (h1Le : i₁.1 ≤ 2 * ((iT.1 - 1) / 2)) (hiTLeft : (iT.1 - 1) / 2 + L < m') (hiTOpen : ¬ (∃ j ∈ P', iT = midSlot j)),
        (((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
            (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
            f iT ≠ f i₁ ∧ f iT ∈ geometricBlocked st.placed (f i₁) ∧
            f (spineSlot ⟨(iT.1 - 1) / 2, by omega⟩) ≠ f i₁ ∧
            ¬ Collinear (Process.toZ (f (spineSlot ⟨(iT.1 - 1) / 2, by omega⟩))) (Process.toZ (f i₁)) (Process.toZ (f iT))).card : ℝ) ≤
          (C_gbT * C_w ^ m') * (1 / (RB2 : ℝ)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := fun iT hiT0 hiTL h1Le hiTLeft hiTOpen => by
      set jT := (iT.1 - 1) / 2
      have hM := card_geoSeg_left_tripPred_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hm'Hi hCstk1 hCgb0
        (by positivity : 0 ≤ (RB2 : ℝ) * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0))
        hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy ha hb P' reg' iT hiT0 hiTL hiTLeft hiTOpen hLive'
        (fun g x => x ≠ g ⟨i₁.1, by omega⟩ ∧ x ∈ geometricBlocked st.placed (g ⟨i₁.1, by omega⟩) ∧
          g (spineSlot (Fin.last jT)) ≠ g ⟨i₁.1, by omega⟩ ∧
          ¬ Collinear (Process.toZ (g (spineSlot (Fin.last jT)))) (Process.toZ (g ⟨i₁.1, by omega⟩)) (Process.toZ x))
        (fun g _ hgAct hgGeo => by
          set a₀ := g (spineSlot (Fin.last jT))
          set w₁ := g ⟨i₁.1, by omega⟩
          have hw1NP : w₁ ∉ st.placed := by
            by_cases hi10 : i₁.1 = 0
            · have hEq : w₁ = a := by
                have := (Finset.mem_filter.mp hgGeo).2.2.1; dsimp [w₁]; convert this using 2; try exact Fin.ext (by simp [spineSlot, hi10])
              rw [hEq]; exact ha
            · have hA := hgAct ⟨i₁.1, by omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _, hi10, fun _ h => (Finset.notMem_empty _ h).elim⟩)
              unfold IsSlotActiveAt at hA
              rw [if_neg (by rintro ⟨t, ht, hEq⟩; apply hi₁Open; exact ⟨⟨t.1, by omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; exact this)⟩)] at hA
              exact Finset.disjoint_left.mp hDisj hA
          have hL2 : 2 ≤ L := by dsimp only [L]; unfold ScheduleBase.Lblk; omega
          have hiT2 := iT.2
          by_cases haw₀ : a₀ = w₁
          · rw [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun pr hpr =>
              (mem_filter_mp_any _ hpr).2.2.2.2.2.2.2.1.2.2.1 haw₀), Nat.cast_zero]
            unfold concreteQSlCell concreteQSlHatGen; split_ifs <;> positivity
          · have hLP := hLive' iT (mem_filter_mpr_any _ ⟨Finset.mem_univ _, hiT0, hiTL, fun _ h => (Finset.notMem_empty _ h).elim⟩) hiTOpen
            have hLO : (if decide (iT.1 % 2 = 1) then false else decide ((⟨jT, by omega⟩ : Fin m') ∈ P')) = false →
                paperRefinedCellIsLive p.R0 (band3RegionResCell (reg' (if decide (iT.1 % 2 = 1) then spineSlot ⟨jT + 1, by omega⟩ else midSlot ⟨jT, by omega⟩))) ∧
                k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg' (if decide (iT.1 % 2 = 1) then spineSlot ⟨jT + 1, by omega⟩ else midSlot ⟨jT, by omega⟩))) := by
              intro hF; split_ifs with hM
              · exact hLive' (spineSlot ⟨jT + 1, by omega⟩) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [spineSlot], by simp [spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                  (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
              · rw [if_neg hM] at hF; have hNP : (⟨jT, by omega⟩ : Fin m') ∉ P' := of_decide_eq_false_any _ hF
                exact hLive' (midSlot ⟨jT, by omega⟩) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [midSlot], by simp [midSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                  (by rintro ⟨j, hj, hEq⟩; apply hNP; have hEqJ : (⟨jT, by omega⟩ : Fin m') = j := Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega); rwa [hEqJ])
            have hTrip := card_triple_geomBlocked_noncol_le (by omega) hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hkN hInv hHS hPreExt hNotHaz
              hQSlLo hMomMicro hMomBdy a₀ w₁ haw₀ hw1NP
              (if decide (iT.1 % 2 = 1) then false else decide ((⟨jT, by omega⟩ : Fin m') ∈ P'))
              (reg' iT) (reg' (if decide (iT.1 % 2 = 1) then spineSlot ⟨jT + 1, by omega⟩ else midSlot ⟨jT, by omega⟩)) hLP hLO
            refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hTrip
            rcases (mem_filter_mp_any _ hpr).2 with ⟨h1, h2, h3, h4, h5, hIn, ⟨h1w, hGB, _, hNC⟩, h7, h8⟩
            exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, h1, h2, h3, h1w, h4, hNC, h5,
              Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hIn).1, hGB⟩, (Finset.mem_inter.mp hIn).2⟩, h7, h8⟩)
      have hCwM : C_w ^ (m' - 1) ≤ C_w ^ m' := pow_le_pow_right₀ hCwGe1 (by omega)
      dsimp only at hM
      refine le_trans (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card fun f hf => ?_))
        (le_trans hM (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)))
      · rcases mem_filter_mp_any _ hf with ⟨hfG, hfAct, h1, h2, h3, h4⟩
        have hEqSp : (⟨(spineSlot (Fin.last jT)).1, by have := (spineSlot (Fin.last jT)).2; omega⟩ : Fin (2 * m' + 1)) =
            spineSlot ⟨(iT.1 - 1) / 2, by omega⟩ := Fin.ext (by dsimp [spineSlot, jT])
        have hEqI1 : (⟨(⟨i₁.1, by omega⟩ : Fin (2 * jT + 1)).1, by have := i₁.2; omega⟩ : Fin (2 * m' + 1)) = i₁ := Fin.ext rfl
        refine mem_filter_mpr_any _ ⟨hfG, hfAct, ?_, ?_, ?_, ?_⟩
        · rwa [hEqI1]
        · rwa [hEqI1]
        · rwa [hEqSp, hEqI1]
        · rwa [hEqSp, hEqI1]
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hCwM hCgb0) hSaveNC (by positivity) (by positivity)
    set S_p := (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
      (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧ f i₂ ∈ geometricBlocked st.placed (f i₁)
    set S_nc := S_p.filter fun f => ¬ Collinear (Process.toZ (f (spineSlot ⟨j₂, by omega⟩))) (Process.toZ (f i₁)) (Process.toZ (f i₂))
    set S_col := S_p.filter fun f => Collinear (Process.toZ (f (spineSlot ⟨j₂, by omega⟩))) (Process.toZ (f i₁)) (Process.toZ (f i₂))
    have hSp : (S_p.card : ℝ) ≤ (S_nc.card : ℝ) + (S_col.card : ℝ) := by
      have hSub : S_p ⊆ S_nc ∪ S_col := fun f hf => by
        by_cases hC : Collinear (Process.toZ (f (spineSlot ⟨j₂, by omega⟩))) (Process.toZ (f i₁)) (Process.toZ (f i₂))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, hC⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, hC⟩)
      exact_mod_cast le_trans (Finset.card_le_card hSub) (Finset.card_union_le _ _)
    have hNC : (S_nc.card : ℝ) ≤ (C_gbT * C_w ^ m') * (1 / (RB2 : ℝ)) *
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hPairNC i₂ hi₂0 hi₂L (by omega) hj₂Left hi₂Open)
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfP, hNC⟩
      rcases Finset.mem_filter.mp hfP with ⟨hfG, hfAct, hGB⟩
      have hInj := (Finset.mem_filter.mp hfG).2.1
      exact Finset.mem_filter.mpr ⟨hfG, hfAct, fun h => by have := congrArg Fin.val (hInj h); dsimp [j₂] at h1Lt2; omega, hGB,
        fun h => by have := congrArg Fin.val (hInj h); dsimp [spineSlot] at this; omega, hNC⟩
    have hCol : (S_col.card : ℝ) ≤ (C_gbT * C_w ^ m') * (1 / (RB2 : ℝ)) *
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
      -- If `i₁ = midSlot (j₂ - 1)`, `S_col = ∅` by `hDist (j₂ - 1) j₂`; otherwise `i₁.1 ≤ 2 * (j₂ - 1)` and shift to `spineSlot j₂` in triple `j₂ - 1`!
      by_cases hi1Mid : i₁.1 = 2 * j₂ - 1
      · have hEmp : S_col = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfP, hCol⟩
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hfP).1).2 with ⟨hInj, _, _, _, hTrip, hDist⟩
          have hi1E : i₁ = midSlot ⟨j₂ - 1, by omega⟩ := Fin.ext (by dsimp [midSlot]; omega)
          rw [hi1E] at hCol
          have hTm := (hTrip ⟨j₂ - 1, by omega⟩).1
          have hTj := (hTrip ⟨j₂, by omega⟩).1
          have hSpS : (⟨j₂ - 1, by omega⟩ : Fin m').succ = ⟨j₂, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hSpS] at hTm
          have hNe1 : Process.toZ (f (spineSlot ⟨j₂, by omega⟩)) ≠ Process.toZ (f (midSlot ⟨j₂ - 1, by omega⟩)) := fun h => by
            have := congrArg Fin.val (hInj (toZ_injective h)); dsimp [spineSlot, midSlot] at this; omega
          have hColA := collinear_trans_of_ne hNe1 (collinear_symm_123 hTm).2.2.1 hCol
          have hNe2 : Process.toZ (f (spineSlot ⟨j₂, by omega⟩)) ≠ Process.toZ (f i₂) := fun h => by
            have := congrArg Fin.val (hInj (toZ_injective h)); dsimp [spineSlot, j₂] at this; omega
          have hColEnd : Collinear (Process.toZ (f (spineSlot ⟨j₂ - 1, by omega⟩))) (Process.toZ (f (spineSlot ⟨j₂, by omega⟩))) (Process.toZ (f (spineSlot ⟨j₂ + 1, by omega⟩))) := by
            by_cases hM : i₂.1 = 2 * j₂ + 2
            · have : i₂ = spineSlot ⟨j₂ + 1, by omega⟩ := Fin.ext (by dsimp [spineSlot]; exact hM)
              rw [← this]; exact (collinear_symm_123 hColA).1
            · have hE : i₂ = midSlot ⟨j₂, by omega⟩ := Fin.ext (by dsimp [midSlot, j₂] at *; omega)
              have hEqF : f i₂ = f (midSlot ⟨j₂, by omega⟩) := congrArg f hE
              rw [hEqF] at hColA hNe2
              exact (collinear_symm_123 (collinear_trans_of_ne hNe2 (collinear_symm_123 hColA).2.1 hTj)).1
          have hD := hDist ⟨j₂ - 1, by omega⟩ ⟨j₂, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          have hSp1 : (⟨j₂ - 1, by omega⟩ : Fin m').castSucc = ⟨j₂ - 1, by omega⟩ := rfl
          have hSp3 : (⟨j₂, by omega⟩ : Fin m').castSucc = ⟨j₂, by omega⟩ := rfl
          have hSp4 : (⟨j₂, by omega⟩ : Fin m').succ = ⟨j₂ + 1, by omega⟩ := Fin.ext rfl
          rw [hSp1, hSpS, hSp3, hSp4] at hD; rcases hD with hN | hN; exact hN (by unfold Collinear; ring); exact hN hColEnd
        rw [hEmp, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
      · let iShift : Fin (2 * m' + 1) := spineSlot ⟨j₂, by omega⟩
        have hSubSh : S_col ⊆ (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
            (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
            f iShift ≠ f i₁ ∧ f iShift ∈ geometricBlocked st.placed (f i₁) ∧
            f (spineSlot ⟨(iShift.1 - 1) / 2, by omega⟩) ≠ f i₁ ∧
            ¬ Collinear (Process.toZ (f (spineSlot ⟨(iShift.1 - 1) / 2, by omega⟩))) (Process.toZ (f i₁)) (Process.toZ (f iShift)) := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfP, hCol⟩
          rcases Finset.mem_filter.mp hfP with ⟨hfG, hfAct, hGB⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, _, _, hTrip, hDist⟩
          have hShOp := (isSlotActiveAt_spineSlot st P' ⟨j₂, by omega⟩ _).mp
            (hfAct iShift (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp [iShift, spineSlot]; omega, by dsimp [iShift, spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩))
          have hShNe1 : f iShift ≠ f i₁ := fun h => by have := congrArg Fin.val (hInj h); dsimp [iShift, spineSlot] at this; omega
          have h2Ne1 : f i₂ ≠ f i₁ := fun h => by have := congrArg Fin.val (hInj h); dsimp [j₂] at h1Lt2; omega
          have hShGB := hGBProp (f iShift) (f i₂) (f i₁) hShNe1 h2Ne1 hGB hCol (Finset.disjoint_left.mp hDisj hShOp)
          have hPrevEq : (⟨(iShift.1 - 1) / 2, by omega⟩ : Fin (m' + 1)) = ⟨j₂ - 1, by omega⟩ := Fin.ext (by dsimp [iShift, spineSlot]; omega)
          have hNCPrev : ¬ Collinear (Process.toZ (f (spineSlot ⟨(iShift.1 - 1) / 2, by omega⟩))) (Process.toZ (f i₁)) (Process.toZ (f iShift)) := by
            rw [hPrevEq]; intro hColP
            have hT := (hTrip ⟨j₂, by omega⟩).1
            have hNeShW : Process.toZ (f iShift) ≠ Process.toZ (f i₁) := fun h => hShNe1 (toZ_injective h)
            have hCol3 := collinear_trans_of_ne hNeShW (collinear_symm_123 hColP).2.2.1 hCol
            have hNeShS : Process.toZ (f iShift) ≠ Process.toZ (f i₂) := fun h => by
              have := congrArg Fin.val (hInj (toZ_injective h)); dsimp [iShift, spineSlot, j₂] at this; omega
            have hColEnd : Collinear (Process.toZ (f (spineSlot ⟨j₂ - 1, by omega⟩))) (Process.toZ (f iShift)) (Process.toZ (f (spineSlot ⟨j₂ + 1, by omega⟩))) := by
              by_cases hM : i₂.1 = 2 * j₂ + 2
              · have : i₂ = spineSlot ⟨j₂ + 1, by omega⟩ := Fin.ext (by dsimp [spineSlot]; exact hM); rw [← this]; exact (collinear_symm_123 hCol3).1
              · have hE : i₂ = midSlot ⟨j₂, by omega⟩ := Fin.ext (by dsimp [midSlot, j₂] at *; omega)
                have hEqF : f i₂ = f (midSlot ⟨j₂, by omega⟩) := congrArg f hE
                rw [hEqF] at hCol3 hNeShS; exact (collinear_symm_123 (collinear_trans_of_ne hNeShS (collinear_symm_123 hCol3).2.1 hT)).1
            have hD := hDist ⟨j₂ - 1, by omega⟩ ⟨j₂, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            have hSp1 : (⟨j₂ - 1, by omega⟩ : Fin m').castSucc = ⟨j₂ - 1, by omega⟩ := rfl
            have hSp2 : (⟨j₂ - 1, by omega⟩ : Fin m').succ = ⟨j₂, by omega⟩ := Fin.ext (by dsimp; omega)
            have hSp3 : (⟨j₂, by omega⟩ : Fin m').castSucc = ⟨j₂, by omega⟩ := rfl
            have hSp4 : (⟨j₂, by omega⟩ : Fin m').succ = ⟨j₂ + 1, by omega⟩ := Fin.ext rfl
            rw [hSp1, hSp2, hSp3, hSp4] at hD; rcases hD with hN | hN; exact hN (by unfold Collinear; ring); exact hN hColEnd
          have hPrNe : f (spineSlot ⟨(iShift.1 - 1) / 2, by omega⟩) ≠ f i₁ := fun h => by
            apply hNCPrev; rw [h]; unfold Collinear; ring
          exact Finset.mem_filter.mpr ⟨hfG, hfAct, hShNe1, hShGB, hPrNe, hNCPrev⟩
        exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubSh))
          (hPairNC iShift (by dsimp [iShift, spineSlot]; omega) (by dsimp [iShift, spineSlot]; omega)
            (by dsimp [iShift, spineSlot]; omega) (by dsimp [iShift, spineSlot]; omega)
            (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [iShift, spineSlot, midSlot] at this; omega))
    have hC := add_le_add hNC hCol
    linarith [show (C_gbT * C_w ^ m' + C_gbT * C_w ^ m') * (1 / (RB2 : ℝ)) *
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
        (∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i) =
      (2 * C_gbT * C_w ^ m') * (1 / (RB2 : ℝ)) *
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
        (∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i) by ring]
  -- Helper C: Full segment bound for ANY two distinct open/endpoint slots `(i₁, i₂)` in different triples (`m' ≥ 3 * p.Maux + 4`)!
  have hSegDiff : ∀ (m' : ℕ) (hm'Lo : 3 * p.Maux + 4 ≤ m') (hm'Hi : m' ≤ p.Mstk)
      (a b : Fin n × Fin n) (hab : a ≠ b) (ha : a ∉ st.placed) (hb : b ∉ st.placed)
      (P' : Finset (Fin m')) (reg' : Fin (2 * m' + 1) → Band3RegionRes p.R0 M_dir m_micro D₀)
      (i₁ i₂ : Fin (2 * m' + 1)) (h1Lt2 : i₁.1 < i₂.1)
      (hDiffT : (i₂.1 < 2 * m' → i₁.1 < 2 * ((i₂.1 - 1) / 2)) ∧ (i₁.1 = 0 → i₂.1 < 2 * m') ∧ (i₂.1 = 2 * m' → 0 < i₁.1 ∧ i₁.1 < 2 * m' - 2))
      (hi₁Open : ¬ (∃ j ∈ P', i₁ = midSlot j)) (hi₂Open : ¬ (∃ j ∈ P', i₂ = midSlot j))
      (hLive' : ∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), ¬ (∃ j ∈ P', i = midSlot j) →
        paperRefinedCellIsLive p.R0 (band3RegionResCell (reg' i)) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg' i))),
      (((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
          (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
          (∀ x y : Fin (2 * m' + 1), x ≠ y → ¬ (x.1 = 0 ∧ y.1 = 2 * m' ∨ y.1 = 0 ∧ x.1 = 2 * m') → p.R0 < bdyLineHeight (f x, f y)) ∧
          f i₂ ∈ geometricBlocked st.placed (f i₁)).card : ℝ) ≤
        ((2 * C_gbT + 4096 * C_same) * C_w ^ m') * (1 / (RB2 : ℝ)) *
          (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2))) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
    intro m' hm'Lo hm'Hi a b hab ha hb P' reg' i₁ i₂ h1Lt2 hDiffT hi₁Open hi₂Open hLive'
    set S_all := (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
      (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
      (∀ x y : Fin (2 * m' + 1), x ≠ y → ¬ (x.1 = 0 ∧ y.1 = 2 * m' ∨ y.1 = 0 ∧ x.1 = 2 * m') → p.R0 < bdyLineHeight (f x, f y)) ∧
      f i₂ ∈ geometricBlocked st.placed (f i₁)
    -- Reversal helper for `geoSegResFamily`:
    let revIdx : Fin (2 * m' + 1) → Fin (2 * m' + 1) := fun i => ⟨2 * m' - i.1, by have := i.2; omega⟩
    let P_rev : Finset (Fin m') := Finset.univ.filter fun t => (⟨m' - 1 - t.1, by have := t.2; omega⟩ : Fin m') ∈ P'
    let reg_rev : Fin (2 * m' + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg' (revIdx i)
    have hInjRev : Function.Injective (fun (f : Fin (2 * m' + 1) → Fin n × Fin n) i => f (revIdx i)) := fun f₁ f₂ hEq => by
      funext i; have := congrFun hEq (revIdx i); dsimp only at this; have hInv : revIdx (revIdx i) = i := Fin.ext (by dsimp [revIdx]; have := i.2; omega); rwa [hInv] at this
    have hLiveRev : ∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), ¬ (∃ j ∈ P_rev, i = midSlot j) →
        paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_rev i)) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_rev i)) := fun i hi hNP => by
      refine hLive' (revIdx i) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2.2.1; dsimp [revIdx]; have := i.2; omega,
        by have := (Finset.mem_filter.mp hi).2.1; dsimp [revIdx]; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
      rintro ⟨t, ht, hEq⟩; apply hNP; have hv := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at hv
      have hSub : (⟨m' - 1 - (m' - 1 - t.1), by have := t.2; omega⟩ : Fin m') = t := Fin.ext (by dsimp; have := t.2; omega)
      exact ⟨⟨m' - 1 - t.1, by have := t.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hSub]⟩, Fin.ext (by dsimp [midSlot]; have := i.2; have := t.2; omega)⟩
    have hProdRev : ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P_rev reg_rev i =
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i :=
      Finset.prod_bij (fun i _ => revIdx i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2.2.1; dsimp [revIdx]; have := i.2; omega,
          by have := (Finset.mem_filter.mp hi).2.1; dsimp [revIdx]; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        (fun i₁ _ i₂ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp [revIdx] at this; have := i₁.2; have := i₂.2; omega))
        (fun j hj => ⟨revIdx j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2.2.1; dsimp [revIdx]; have := j.2; omega,
          by have := (Finset.mem_filter.mp hj).2.1; dsimp [revIdx]; have := j.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩, Fin.ext (by dsimp [revIdx]; have := j.2; omega)⟩)
        (fun i _ => by
          unfold slotWtAt; dsimp [reg_rev]; refine ite_congr_prop_any ?_; constructor
          · rintro ⟨t, ht, rfl⟩; exact ⟨⟨m' - 1 - t.1, by have := t.2; omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [revIdx, midSlot]; have := t.2; omega)⟩
          · rintro ⟨t, ht, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at hv
            have hSub : (⟨m' - 1 - (m' - 1 - t.1), by have := t.2; omega⟩ : Fin m') = t := Fin.ext (by dsimp; have := t.2; omega)
            exact ⟨⟨m' - 1 - t.1, by have := t.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hSub]⟩, Fin.ext (by dsimp [midSlot]; have := i.2; have := t.2; omega)⟩)
    have hRevMem : ∀ f ∈ S_all, (fun i => f (revIdx i)) ∈ geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' b a reg_rev ∧
        (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P_rev i (f (revIdx i))) ∧
        (∀ x y : Fin (2 * m' + 1), x ≠ y → x.1 ≠ 0 → y.1 ≠ 0 → p.R0 < bdyLineHeight (f (revIdx x), f (revIdx y))) := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hR0S, _⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hf0, hfL, hReg, hTrip, hDist⟩
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun x₁ x₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [revIdx] at this; have := x₁.2; have := x₂.2; omega),
        by dsimp only; exact (congrArg f (Fin.ext (by dsimp [revIdx, spineSlot]; try omega))).trans hfL,
        by dsimp only; exact (congrArg f (Fin.ext (by dsimp [revIdx, spineSlot]; try omega))).trans hf0,
        fun i h0 hL => hReg (revIdx i) (by dsimp [revIdx]; have := i.2; omega) (by dsimp [revIdx]; have := i.2; omega),
        fun t => by
          have hT := hTrip ⟨m' - 1 - t.1, by have := t.2; omega⟩
          have h1' : revIdx (spineSlot t.castSucc) = spineSlot (⟨m' - 1 - t.1, by have := t.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [revIdx, spineSlot]; have := t.2; omega)
          have h2' : revIdx (midSlot t) = midSlot ⟨m' - 1 - t.1, by have := t.2; omega⟩ := Fin.ext (by dsimp [revIdx, midSlot]; have := t.2; omega)
          have h3' : revIdx (spineSlot t.succ) = spineSlot (⟨m' - 1 - t.1, by have := t.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [revIdx, spineSlot]; have := t.2; omega)
          dsimp only; rw [h1', h2', h3']; refine ⟨(collinear_symm_123 hT.1).2.2.1, ?_⟩; rw [bdyLineHeight_symm]; exact hT.2,
        fun t₁ t₂ hne => by
          have hD := hDist ⟨m' - 1 - t₁.1, by have := t₁.2; omega⟩ ⟨m' - 1 - t₂.1, by have := t₂.2; omega⟩
            (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := t₁.2; have := t₂.2; omega)))
          have h1' : revIdx (spineSlot t₁.castSucc) = spineSlot (⟨m' - 1 - t₁.1, by have := t₁.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [revIdx, spineSlot]; have := t₁.2; omega)
          have h2' : revIdx (spineSlot t₁.succ) = spineSlot (⟨m' - 1 - t₁.1, by have := t₁.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [revIdx, spineSlot]; have := t₁.2; omega)
          have h3' : revIdx (spineSlot t₂.castSucc) = spineSlot (⟨m' - 1 - t₂.1, by have := t₂.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [revIdx, spineSlot]; have := t₂.2; omega)
          have h4' : revIdx (spineSlot t₂.succ) = spineSlot (⟨m' - 1 - t₂.1, by have := t₂.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [revIdx, spineSlot]; have := t₂.2; omega)
          dsimp only; rw [h1', h2', h3', h4']; rcases hD with hN | hN; exact Or.inr fun hc => hN (collinear_symm_123 hc).1; exact Or.inl fun hc => hN (collinear_symm_123 hc).1⟩,
        fun i hi => by
          have hA := hfAct (revIdx i) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2.2.1; dsimp [revIdx]; have := i.2; omega,
            by have := (Finset.mem_filter.mp hi).2.1; dsimp [revIdx]; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
          have hIff : (∃ t ∈ P_rev, i = midSlot t) ↔ (∃ t ∈ P', revIdx i = midSlot t) := by
            constructor
            · rintro ⟨t, ht, rfl⟩; exact ⟨⟨m' - 1 - t.1, by have := t.2; omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [revIdx, midSlot]; have := t.2; omega)⟩
            · rintro ⟨t, ht, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at hv
              have hSub : (⟨m' - 1 - (m' - 1 - t.1), by have := t.2; omega⟩ : Fin m') = t := Fin.ext (by dsimp; have := t.2; omega)
              exact ⟨⟨m' - 1 - t.1, by have := t.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hSub]⟩, Fin.ext (by dsimp [midSlot]; have := i.2; have := t.2; omega)⟩
          exact isSlotActiveAt_of_iff hIff hA,
        fun x y hne hx0 hy0 => hR0S (revIdx x) (revIdx y) (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [revIdx] at this; have := x.2; have := y.2; omega)))
          (by dsimp [revIdx]; have := x.2; have := y.2; omega)⟩
    have hProdNN : 0 ≤ ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i :=
      Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
    have h2GbLe : (2 * C_gbT * C_w ^ m') ≤ ((2 * C_gbT + 4096 * C_same) * C_w ^ m') := by
      nlinarith [pow_nonneg (by linarith : 0 ≤ C_w) m']
    by_cases hi₂End : i₂.1 = 2 * m'
    · -- `i₂ = spineSlot (Fin.last m')`: `f i₂ = b` fixed, `0 < i₁.1 < 2 * m' - 2`!
      have h1B := hDiffT.2.2 hi₂End
      by_cases hj1Left : (i₁.1 - 1) / 2 + L < m'
      · -- `i₁` in left half, `w₁ = b` (`a ≠ b`) → `hSegFixedW` directly!
        have hSub : S_all ⊆ (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
            (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
            (∀ x y : Fin (2 * m' + 1), x ≠ y → x.1 ≠ 0 → y.1 ≠ 0 → p.R0 < bdyLineHeight (f x, f y)) ∧
            f i₁ ≠ b ∧ f i₁ ∈ geometricBlocked st.placed b ∧ (∀ j : Fin (m' + 1), j.1 < m' → f (spineSlot j) ≠ b) := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hR0S, hGB⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hfEnd, _, _, _⟩
          have hi2E : i₂ = spineSlot (Fin.last m') := Fin.ext hi₂End
          rw [hi2E, hfEnd] at hGB
          have h1Op : f i₁ ∈ st.openSet := by
            have hA := hfAct i₁ (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by omega, by omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            unfold IsSlotActiveAt at hA; rwa [if_neg hi₁Open] at hA
          have h1NeB : f i₁ ≠ b := fun h => by have := congrArg Fin.val (hInj (h.trans hfEnd.symm)); dsimp [spineSlot] at this; omega
          exact Finset.mem_filter.mpr ⟨hfG, hfAct, fun x y hne hx hy => hR0S x y hne (by omega),
            h1NeB, hGBSymm b (f i₁) h1NeB.symm (Finset.disjoint_left.mp hDisj h1Op) hGB,
            fun j hj => fun h => by have := congrArg Fin.val (hInj (h.trans hfEnd.symm)); dsimp [spineSlot] at this; omega⟩
        exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub))
          (hSegFixedW m' (by omega) hm'Hi a b b ha hb hb hab P' reg' i₁ (by omega) (by omega) hj1Left hi₁Open hLive')
      · -- `i₁` in right half: reverse so `revIdx i₂ = spineSlot 0` and `revIdx i₁` is in left half → `hSegPrefPair`!
        have hSub : S_all.image (fun f i => f (revIdx i)) ⊆
            (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' b a reg_rev).filter fun g =>
              (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P_rev i (g i)) ∧
              g (revIdx i₁) ∈ geometricBlocked st.placed (g (revIdx i₂)) := by
          intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
          have hRM := hRevMem f hf
          rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _, hGB⟩
          have hInj := (Finset.mem_filter.mp hfG).2.1
          have h1Op : f i₁ ∈ st.openSet := by
            have hA := hfAct i₁ (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by omega, by omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            unfold IsSlotActiveAt at hA; rwa [if_neg hi₁Open] at hA
          have hInv1 : revIdx (revIdx i₁) = i₁ := Fin.ext (by dsimp [revIdx]; have := i₁.2; omega)
          have hInv2 : revIdx (revIdx i₂) = i₂ := Fin.ext (by dsimp [revIdx]; have := i₂.2; omega)
          refine Finset.mem_filter.mpr ⟨hRM.1, hRM.2.1, by
            dsimp only; rw [hInv1, hInv2]
            exact hGBSymm (f i₂) (f i₁) (fun h => by have := congrArg Fin.val (hInj h); omega) (Finset.disjoint_left.mp hDisj h1Op) hGB⟩
        have hP := hSegPrefPair m' (by omega) hm'Hi b a hb ha P_rev reg_rev (revIdx i₂) (revIdx i₁)
          (by dsimp [revIdx]; omega) (by dsimp [revIdx]; omega) (by dsimp [revIdx]; omega) (by dsimp [revIdx]; omega)
          (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at this; omega)
          (by rintro ⟨t, ht, hEq⟩; apply hi₁Open; have hv := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at hv
              exact ⟨⟨m' - 1 - t.1, by have := t.2; omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [midSlot]; have := t.2; omega)⟩) hLiveRev
        rw [hProdRev] at hP
        exact le_trans (le_trans (Nat.cast_le (α := ℝ).mpr (by rw [← Finset.card_image_of_injective _ hInjRev]; exact Finset.card_le_card hSub)) hP)
          (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right h2GbLe (by positivity)) (le_mul_of_one_le_left (by positivity) hTau500) (by positivity) (by positivity)) hProdNN)
    · -- `i₂.1 < 2 * m'`, so `i₁.1 < 2 * j₂` strictly!
      have hi₂Lt : i₂.1 < 2 * m' := by have := i₂.2; omega
      have h1Lt2j : i₁.1 < 2 * ((i₂.1 - 1) / 2) := hDiffT.1 hi₂Lt
      by_cases hj2Left : (i₂.1 - 1) / 2 + L < m'
      · -- `j₂` in left half → `hSegPrefPair` directly!
        have hSub : S_all ⊆ (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
            (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
            f i₂ ∈ geometricBlocked st.placed (f i₁) := fun f hf => by
          rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _, hGB⟩; exact Finset.mem_filter.mpr ⟨hfG, hfAct, hGB⟩
        have hP := hSegPrefPair m' (by omega) hm'Hi a b ha hb P' reg' i₁ i₂ (by omega) (by omega) h1Lt2j hj2Left hi₁Open hi₂Open hLive'
        exact le_trans (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hP)
          (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right h2GbLe (by positivity)) (le_mul_of_one_le_left (by positivity) hTau500) (by positivity) (by positivity)) hProdNN)
      · -- `j₂ + L ≥ m'`!
        by_cases hi1Zero : i₁.1 = 0
        · -- `i₁ = spineSlot 0`: `f i₁ = a`, reverse so `revIdx i₂` is in left half and `w₁ = a` (`b ≠ a`) → `hSegFixedW`!
          have hSub : S_all.image (fun f i => f (revIdx i)) ⊆
              (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' b a reg_rev).filter fun g =>
                (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P_rev i (g i)) ∧
                (∀ x y : Fin (2 * m' + 1), x ≠ y → x.1 ≠ 0 → y.1 ≠ 0 → p.R0 < bdyLineHeight (g x, g y)) ∧
                g (revIdx i₂) ≠ a ∧ g (revIdx i₂) ∈ geometricBlocked st.placed a ∧
                (∀ j : Fin (m' + 1), j.1 < m' → g (spineSlot j) ≠ a) := by
            intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
            have hRM := hRevMem f hf
            rcases Finset.mem_filter.mp hf with ⟨hfG, _, _, hGB⟩
            rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hf0, _, _, _, _⟩
            have hi1E : i₁ = spineSlot 0 := Fin.ext hi1Zero; rw [hi1E, hf0] at hGB
            exact Finset.mem_filter.mpr ⟨hRM.1, hRM.2.1, hRM.2.2,
              fun h => by have := congrArg Fin.val (hInj (h.trans hf0.symm)); dsimp [revIdx, spineSlot] at this; have := i₂.2; omega,
              by have hInv2 : revIdx (revIdx i₂) = i₂ := Fin.ext (by dsimp [revIdx]; have := i₂.2; omega); dsimp only; rwa [hInv2],
              fun j hj h => by have := congrArg Fin.val (hInj (h.trans hf0.symm)); dsimp [revIdx, spineSlot] at this; omega⟩
          have hF := hSegFixedW m' (by omega) hm'Hi b a a hb ha ha hab.symm P_rev reg_rev (revIdx i₂)
            (by dsimp [revIdx]; omega) (by dsimp [revIdx]; omega) (by dsimp [revIdx]; omega)
            (by rintro ⟨t, ht, hEq⟩; apply hi₂Open; have hv := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at hv
                exact ⟨⟨m' - 1 - t.1, by have := t.2; omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [midSlot]; have := t.2; omega)⟩) hLiveRev
          rw [hProdRev] at hF
          exact le_trans (Nat.cast_le (α := ℝ).mpr (by rw [← Finset.card_image_of_injective _ hInjRev]; exact Finset.card_le_card hSub)) hF
        · -- `0 < i₁.1 < 2 * j₂`, `j₂ + L ≥ m'`!
          by_cases hj1Right : L < (i₁.1 - 1) / 2
          · -- `L < j₁`: reverse so `revIdx i₁` is in left half and `revIdx i₂ < 2 * rev_j₁` → `hSegPrefPair`!
            have hSub : S_all.image (fun f i => f (revIdx i)) ⊆
                (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' b a reg_rev).filter fun g =>
                  (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P_rev i (g i)) ∧
                  g (revIdx i₁) ∈ geometricBlocked st.placed (g (revIdx i₂)) := by
              intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
              have hRM := hRevMem f hf
              rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _, hGB⟩
              have hInj := (Finset.mem_filter.mp hfG).2.1
              have h1Op : f i₁ ∈ st.openSet := by
                have hA := hfAct i₁ (mem_filter_mpr_any _ ⟨Finset.mem_univ _, hi1Zero, by omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                unfold IsSlotActiveAt at hA; rwa [if_neg hi₁Open] at hA
              have hInv1 : revIdx (revIdx i₁) = i₁ := Fin.ext (by dsimp [revIdx]; have := i₁.2; omega)
              have hInv2 : revIdx (revIdx i₂) = i₂ := Fin.ext (by dsimp [revIdx]; have := i₂.2; omega)
              exact Finset.mem_filter.mpr ⟨hRM.1, hRM.2.1, by
                dsimp only; rw [hInv1, hInv2]
                exact hGBSymm (f i₂) (f i₁) (fun h => by have := congrArg Fin.val (hInj h); omega) (Finset.disjoint_left.mp hDisj h1Op) hGB⟩
            have hP := hSegPrefPair m' (by omega) hm'Hi b a hb ha P_rev reg_rev (revIdx i₂) (revIdx i₁)
              (by dsimp [revIdx]; omega) (by dsimp [revIdx]; omega) (by dsimp [revIdx]; omega) (by dsimp [revIdx]; omega)
              (by rintro ⟨t, ht, hEq⟩; apply hi₂Open; have hv := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at hv
                  exact ⟨⟨m' - 1 - t.1, by have := t.2; omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [midSlot]; have := t.2; omega)⟩)
              (by rintro ⟨t, ht, hEq⟩; apply hi₁Open; have hv := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at hv
                  exact ⟨⟨m' - 1 - t.1, by have := t.2; omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [midSlot]; have := t.2; omega)⟩) hLiveRev
            rw [hProdRev] at hP
            exact le_trans (le_trans (Nat.cast_le (α := ℝ).mpr (by rw [← Finset.card_image_of_injective _ hInjRev]; exact Finset.card_le_card hSub)) hP)
              (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right h2GbLe (by positivity)) (le_mul_of_one_le_left (by positivity) hTau500) (by positivity) (by positivity)) hProdNN)
          · -- `(i₁.1 - 1) / 2 ≤ L` AND `(i₂.1 - 1) / 2 + L ≥ m'`: peel right walk of length `m' - j₂ ≤ L` from `b`, then `hSegFixedW` on `[0, j₂]`!
            set j₂ := (i₂.1 - 1) / 2
            set mR := m' - j₂
            have hj2Lo : p.Maux + 1 ≤ j₂ := by omega
            have hmRLe : mR ≤ L := by omega
            let P_L : Finset (Fin j₂) := Finset.univ.filter fun t => (⟨t.1, by omega⟩ : Fin m') ∈ P'
            let reg_L : Fin (2 * j₂ + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg' ⟨i.1, by have := i.2; omega⟩
            let leftOf : (Fin (2 * m' + 1) → Fin n × Fin n) → (Fin (2 * j₂ + 1) → Fin n × Fin n) := fun f i => f ⟨i.1, by have := i.2; omega⟩
            let P_R : Finset (Fin mR) := Finset.univ.filter fun t => (⟨m' - 1 - t.1, by have := t.2; omega⟩ : Fin m') ∈ P'
            let reg_R : Fin (2 * mR + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg' ⟨2 * m' - i.1, by have := i.2; omega⟩
            let walkR : (Fin (2 * m' + 1) → Fin n × Fin n) → (Fin (2 * mR + 1) → Fin n × Fin n) := fun f i => f ⟨2 * m' - i.1, by have := i.2; omega⟩
            let F_R := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ mR b reg_R).filter fun g =>
              (∀ i ∈ walkFreeSlots (∅ : Finset (Fin mR)), IsSlotActiveAt st P_R i (g i)) ∧
              g ⟨2 * m' - i₂.1, by omega⟩ ≠ a
            have hPartR : (S_all.card : ℝ) ≤ ∑ g ∈ F_R, ((S_all.filter fun f => walkR f = g).card : ℝ) := by
              have hSub : S_all ⊆ F_R.biUnion fun g => S_all.filter fun f => walkR f = g := by
                intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _, _⟩
                rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hf0, hfEnd, hReg, hTrip, hDist⟩
                refine Finset.mem_biUnion.mpr ⟨walkR f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun x₁ x₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [walkR] at this; have := x₁.2; have := x₂.2; omega),
                  by have hE : (⟨2 * m' - (spineSlot (0 : Fin (mR + 1))).1, by omega⟩ : Fin (2 * m' + 1)) = spineSlot (Fin.last m') := Fin.ext (by dsimp [spineSlot]); dsimp only [walkR]; erw [hE]; try exact hfEnd,
                  fun i hi0 => hReg ⟨2 * m' - i.1, by have := i.2; omega⟩ (by have := i.2; dsimp; omega) (by dsimp; omega),
                  fun t => by
                    have hT := hTrip ⟨m' - 1 - t.1, by have := t.2; omega⟩
                    have h1' : (⟨2 * m' - (spineSlot t.castSucc).1, by have := t.2; dsimp [spineSlot]; omega⟩ : Fin (2 * m' + 1)) = spineSlot (⟨m' - 1 - t.1, by have := t.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [spineSlot]; have := t.2; omega)
                    have h2' : (⟨2 * m' - (midSlot t).1, by have := t.2; dsimp [midSlot]; omega⟩ : Fin (2 * m' + 1)) = midSlot ⟨m' - 1 - t.1, by have := t.2; omega⟩ := Fin.ext (by dsimp [midSlot]; have := t.2; omega)
                    have h3' : (⟨2 * m' - (spineSlot t.succ).1, by have := t.2; dsimp [spineSlot]; omega⟩ : Fin (2 * m' + 1)) = spineSlot (⟨m' - 1 - t.1, by have := t.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [spineSlot]; have := t.2; omega)
                    dsimp only [walkR]; rw [h1', h2', h3']; refine ⟨(collinear_symm_123 hT.1).2.2.1, ?_⟩; rw [bdyLineHeight_symm]; exact hT.2,
                  fun t₁ t₂ hne => by
                    have hD := hDist ⟨m' - 1 - t₁.1, by have := t₁.2; omega⟩ ⟨m' - 1 - t₂.1, by have := t₂.2; omega⟩
                      (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := t₁.2; have := t₂.2; omega)))
                    have h1' : (⟨2 * m' - (spineSlot t₁.castSucc).1, by have := t₁.2; dsimp [spineSlot]; omega⟩ : Fin (2 * m' + 1)) = spineSlot (⟨m' - 1 - t₁.1, by have := t₁.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [spineSlot]; have := t₁.2; omega)
                    have h2' : (⟨2 * m' - (spineSlot t₁.succ).1, by have := t₁.2; dsimp [spineSlot]; omega⟩ : Fin (2 * m' + 1)) = spineSlot (⟨m' - 1 - t₁.1, by have := t₁.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [spineSlot]; have := t₁.2; omega)
                    have h3' : (⟨2 * m' - (spineSlot t₂.castSucc).1, by have := t₂.2; dsimp [spineSlot]; omega⟩ : Fin (2 * m' + 1)) = spineSlot (⟨m' - 1 - t₂.1, by have := t₂.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [spineSlot]; have := t₂.2; omega)
                    have h4' : (⟨2 * m' - (spineSlot t₂.succ).1, by have := t₂.2; dsimp [spineSlot]; omega⟩ : Fin (2 * m' + 1)) = spineSlot (⟨m' - 1 - t₂.1, by have := t₂.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [spineSlot]; have := t₂.2; omega)
                    dsimp only [walkR]; rw [h1', h2', h3', h4']; rcases hD with hN | hN; exact Or.inr fun hc => hN (collinear_symm_123 hc).1; exact Or.inl fun hc => hN (collinear_symm_123 hc).1⟩,
                  fun i hi => by
                    have hA := hfAct ⟨2 * m' - i.1, by have := i.2; omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by have := i.2; dsimp; omega,
                      by have := (Finset.mem_filter.mp hi).2.1; dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                    have hIff : (∃ t ∈ P_R, i = midSlot t) ↔ (∃ t ∈ P', (⟨2 * m' - i.1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = midSlot t) := by
                      constructor
                      · rintro ⟨t, ht, rfl⟩; exact ⟨⟨m' - 1 - t.1, by have := t.2; omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [midSlot]; have := t.2; omega)⟩
                      · rintro ⟨t, ht, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
                        have hSub : (⟨m' - 1 - (m' - 1 - t.1), by have := t.2; omega⟩ : Fin m') = t := Fin.ext (by dsimp; have := t.2; omega)
                        exact ⟨⟨m' - 1 - t.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hSub]⟩, Fin.ext (by dsimp [midSlot]; have := i.2; omega)⟩
                    dsimp [walkR]; exact isSlotActiveAt_of_iff hIff hA,
                  fun h => by dsimp [walkR] at h; have := congrArg Fin.val (hInj (h.trans hf0.symm)); dsimp [spineSlot] at this; omega⟩,
                  Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
              exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
            have hFRCard : (F_R.card : ℝ) ≤ (C_w ^ mR) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mR *
                ∏ i ∈ walkFreeSlots (∅ : Finset (Fin mR)), slotWtAt hn M_dir RB2 k m_micro D₀ mR P_R reg_R i := by
              have hW := card_walk_pin_simple_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
                hQSlLo hMomMicro hMomBdy mR b hb P_R ∅ reg_R (fun i hi hNP => by
                  refine hLive' ⟨2 * m' - i.1, by have := i.2; omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by have := i.2; dsimp; omega,
                    by have := (Finset.mem_filter.mp hi).2.1; dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
                  rintro ⟨t, ht, hEq⟩; apply hNP; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
                  have hSub : (⟨m' - 1 - (m' - 1 - t.1), by have := t.2; omega⟩ : Fin m') = t := Fin.ext (by dsimp; have := t.2; omega)
                  exact ⟨⟨m' - 1 - t.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hSub]⟩, Fin.ext (by dsimp [midSlot]; have := i.2; omega)⟩) (fun _ => b)
              simp only [Finset.card_empty, pow_zero, mul_one, div_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] at hW
              exact le_trans (Nat.cast_le.mpr (Finset.card_le_card fun g hg => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).1, (Finset.mem_filter.mp hg).2.1⟩)) hW
            have hFibG : ∀ g ∈ F_R, ((S_all.filter fun f => walkR f = g).card : ℝ) ≤
                ((2 * C_gbT + 4096 * C_same) * C_w ^ j₂) * (1 / (RB2 : ℝ)) *
                  (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ j₂ / ((n : ℝ) ^ 2))) *
                  ∏ i ∈ segFreeSlots (∅ : Finset (Fin j₂)), slotWtAt hn M_dir RB2 k m_micro D₀ j₂ P_L reg_L i := fun g hg => by
              set b' := g (spineSlot (Fin.last mR))
              set w₁ := g ⟨2 * m' - i₂.1, by omega⟩
              have hb'NP : b' ∉ st.placed := by
                have hA := (Finset.mem_filter.mp hg).2.1 (spineSlot (Fin.last mR))
                  (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                exact Finset.disjoint_left.mp hDisj ((isSlotActiveAt_spineSlot st P_R _ _).mp hA)
              have hw1NP : w₁ ∉ st.placed := by
                have hA := (Finset.mem_filter.mp hg).2.1 ⟨2 * m' - i₂.1, by omega⟩
                  (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                unfold IsSlotActiveAt at hA
                rw [if_neg (by
                    rintro ⟨t, ht, hEq⟩; apply hi₂Open; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
                    exact ⟨⟨m' - 1 - t.1, by have := t.2; omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [midSlot]; omega)⟩)] at hA
                exact Finset.disjoint_left.mp hDisj hA
              have haw₁ : a ≠ w₁ := (Finset.mem_filter.mp hg).2.2.symm
              have hInjL : Set.InjOn leftOf ((S_all.filter fun f => walkR f = g) : Set _) := by
                intro f₁ hf₁ f₂ hf₂ hEq
                have hw1 := (Finset.mem_filter.mp hf₁).2; have hw2 := (Finset.mem_filter.mp hf₂).2
                funext i
                by_cases hLt : i.1 < 2 * j₂ + 1
                · have := congrFun hEq ⟨i.1, hLt⟩; simpa [leftOf] using this
                · have := congrFun (hw1.trans hw2.symm) ⟨2 * m' - i.1, by have := i.2; omega⟩; dsimp [walkR] at this
                  have hi : (⟨2 * m' - (2 * m' - i.1), by have := i.2; omega⟩ : Fin (2 * m' + 1)) = i := Fin.ext (by dsimp; have := i.2; omega)
                  rwa [hi] at this
              have hImgSub : (S_all.filter fun f => walkR f = g).image leftOf ⊆
                  (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ j₂ a b' reg_L).filter fun h =>
                    (∀ i ∈ segFreeSlots (∅ : Finset (Fin j₂)), IsSlotActiveAt st P_L i (h i)) ∧
                    (∀ x y : Fin (2 * j₂ + 1), x ≠ y → x.1 ≠ 0 → y.1 ≠ 0 → p.R0 < bdyLineHeight (h x, h y)) ∧
                    h ⟨i₁.1, by omega⟩ ≠ w₁ ∧ h ⟨i₁.1, by omega⟩ ∈ geometricBlocked st.placed w₁ ∧
                    (∀ j : Fin (j₂ + 1), j.1 < j₂ → h (spineSlot j) ≠ w₁) := by
                intro h hh; rcases Finset.mem_image.mp hh with ⟨f, hf, rfl⟩
                rcases Finset.mem_filter.mp hf with ⟨hfS, hfw⟩
                rcases Finset.mem_filter.mp hfS with ⟨hfG, hfAct, hR0S, hGB⟩
                rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hf0, _, hReg, hTrip, hDist⟩
                have hfw1 : f i₂ = w₁ := by
                  have := congrFun hfw ⟨2 * m' - i₂.1, by omega⟩
                  have hE : (⟨2 * m' - (⟨2 * m' - i₂.1, by omega⟩ : Fin (2 * mR + 1)).1, by omega⟩ : Fin (2 * m' + 1)) = i₂ := Fin.ext (by dsimp; omega)
                  dsimp [walkR, w₁] at this; rwa [hE] at this
                have hfb' : f (spineSlot ⟨j₂, by omega⟩) = b' := by
                  have := congrFun hfw (spineSlot (Fin.last mR))
                  have hE : (⟨2 * m' - (spineSlot (Fin.last mR)).1, by have := (spineSlot (Fin.last mR)).2; omega⟩ : Fin (2 * m' + 1)) = spineSlot ⟨j₂, by omega⟩ := Fin.ext (by dsimp [spineSlot]; omega)
                  dsimp [walkR, b'] at this; rwa [hE] at this
                have h1Op : f i₁ ∈ st.openSet := by
                  have hA := hfAct i₁ (mem_filter_mpr_any _ ⟨Finset.mem_univ _, hi1Zero, by omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                  unfold IsSlotActiveAt at hA; rwa [if_neg hi₁Open] at hA
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun x₁ x₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [leftOf] at this; omega),
                  by have hE : (⟨(spineSlot (0 : Fin (j₂ + 1))).1, by omega⟩ : Fin (2 * m' + 1)) = spineSlot (0 : Fin (m' + 1)) := Fin.ext (by dsimp [spineSlot]); dsimp only [leftOf]; rw [hE]; exact hf0,
                  by have hE : (⟨(spineSlot (Fin.last j₂)).1, by have := (spineSlot (Fin.last j₂)).2; omega⟩ : Fin (2 * m' + 1)) = spineSlot ⟨j₂, by omega⟩ := Fin.ext (by dsimp [spineSlot]); dsimp only [leftOf]; rw [hE]; exact hfb',
                  fun i h0 hL => hReg ⟨i.1, by have := i.2; omega⟩ h0 (by have := i.2; dsimp; omega),
                  fun t => hTrip ⟨t.1, by omega⟩,
                  fun t₁ t₂ hne => hDist ⟨t₁.1, by omega⟩ ⟨t₂.1, by omega⟩ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩,
                  fun i hi => by
                    have hA := hfAct ⟨i.1, by have := i.2; omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1,
                      by have := i.2; dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                    have hIff : (∃ t ∈ P_L, i = midSlot t) ↔ (∃ t ∈ P', (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = midSlot t) := by
                      constructor
                      · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t.1, by omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [midSlot])⟩
                      · rintro ⟨t, ht, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
                        exact ⟨⟨t.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hEqT : (⟨t.1, by have := i.2; omega⟩ : Fin m') = t := Fin.ext rfl; rwa [hEqT]⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
                    dsimp [leftOf]; exact isSlotActiveAt_of_iff hIff hA,
                  fun x y hne hx hy => hR0S ⟨x.1, by have := x.2; omega⟩ ⟨y.1, by have := y.2; omega⟩
                    (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                    (fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hx h1; exact hy h1]),
                  fun h => by dsimp [leftOf] at h; have := congrArg Fin.val (hInj (h.trans hfw1.symm)); omega,
                  by have hEq1 : (⟨i₁.1, by have := i₁.2; omega⟩ : Fin (2 * m' + 1)) = i₁ := Fin.ext rfl
                     dsimp only [leftOf]; rw [hEq1, ← hfw1]
                     exact hGBSymm (f i₂) (f i₁) (fun h => by have := congrArg Fin.val (hInj h); omega)
                       (Finset.disjoint_left.mp hDisj h1Op) hGB,
                  fun j hj h => by dsimp [leftOf] at h; have := congrArg Fin.val (hInj (h.trans hfw1.symm)); dsimp [spineSlot] at this; omega⟩
              have hF := hSegFixedW j₂ hj2Lo (by omega) a b' w₁ ha hb'NP hw1NP haw₁ P_L reg_L ⟨i₁.1, by omega⟩
                hi1Zero (by dsimp; omega) (by dsimp; omega)
                (by rintro ⟨t, ht, hEq⟩; apply hi₁Open; exact ⟨⟨t.1, by omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; exact this)⟩)
                (fun i hi hNP => by
                  refine hLive' ⟨i.1, by have := i.2; omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1,
                    by have := i.2; dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
                  rintro ⟨t, ht, hEq⟩; apply hNP; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
                  exact ⟨⟨t.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hEqT : (⟨t.1, by have := i.2; omega⟩ : Fin m') = t := Fin.ext rfl; rwa [hEqT]⟩, Fin.ext (by dsimp [midSlot]; omega)⟩)
              exact le_trans (Nat.cast_le (α := ℝ).mpr (by rw [← Finset.card_image_of_injOn hInjL]; exact Finset.card_le_card hImgSub)) hF
            have hProdLR : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin mR)), slotWtAt hn M_dir RB2 k m_micro D₀ mR P_R reg_R i) *
                (∏ i ∈ segFreeSlots (∅ : Finset (Fin j₂)), slotWtAt hn M_dir RB2 k m_micro D₀ j₂ P_L reg_L i) =
                ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
              let SL := (segFreeSlots (∅ : Finset (Fin m'))).filter fun i => i.1 < 2 * j₂
              let SR := (segFreeSlots (∅ : Finset (Fin m'))).filter fun i => 2 * j₂ ≤ i.1
              have hPart : segFreeSlots (∅ : Finset (Fin m')) = SL ∪ SR := by
                ext i; simp only [SL, SR, Finset.mem_union, Finset.mem_filter]; constructor
                · intro h; by_cases h1 : i.1 < 2 * j₂; exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, by omega⟩
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              have hD : Disjoint SL SR := Finset.disjoint_left.mpr fun i h1 h2 => by
                have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
              rw [hPart, Finset.prod_union hD, mul_comm]; congr 1
              · exact Finset.prod_bij (fun i _ => ⟨i.1, by have := i.2; omega⟩)
                  (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1,
                    by have := i.2; dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩, by have := (Finset.mem_filter.mp hi).2.2.1; have := i.2; dsimp; omega⟩)
                  (fun i₁ _ i₂ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; exact this))
                  (fun y hy => ⟨⟨y.1, by have := (Finset.mem_filter.mp hy).2; omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.1,
                      by have := (Finset.mem_filter.mp hy).2; dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩, Fin.ext rfl⟩)
                  (fun i _ => by
                    unfold slotWtAt; dsimp [reg_L]; refine ite_congr_prop_any ?_; constructor
                    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t.1, by omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [midSlot])⟩
                    · rintro ⟨t, ht, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
                      exact ⟨⟨t.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hEqT : (⟨t.1, by have := i.2; omega⟩ : Fin m') = t := Fin.ext rfl; rwa [hEqT]⟩, Fin.ext (by dsimp [midSlot]; omega)⟩)
              · exact Finset.prod_bij (fun i _ => ⟨2 * m' - i.1, by have := i.2; omega⟩)
                  (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := i.2; dsimp; omega,
                    by have := (Finset.mem_filter.mp hi).2.1; dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩, by have := i.2; dsimp; omega⟩)
                  (fun i₁ _ i₂ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; have := i₁.2; have := i₂.2; omega))
                  (fun y hy => ⟨⟨2 * m' - y.1, by have := (Finset.mem_filter.mp hy).2; have := y.2; omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.2.1; dsimp; omega,
                      fun _ h => (Finset.notMem_empty _ h).elim⟩, Fin.ext (by have := y.2; dsimp; omega)⟩)
                  (fun i _ => by
                    unfold slotWtAt; dsimp [reg_R]; refine ite_congr_prop_any ?_; constructor
                    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨m' - 1 - t.1, by have := t.2; omega⟩, (Finset.mem_filter.mp ht).2, Fin.ext (by dsimp [midSlot]; have := t.2; omega)⟩
                    · rintro ⟨t, ht, hEq⟩; have hv := congrArg Fin.val hEq; dsimp [midSlot] at hv
                      exact ⟨⟨m' - 1 - t.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hEqT : (⟨m' - 1 - (m' - 1 - t.1), by have := t.2; omega⟩ : Fin m') = t := Fin.ext (by dsimp; have := t.2; omega); rwa [hEqT]⟩, Fin.ext (by dsimp [midSlot]; have := i.2; omega)⟩)
            have hPowLR : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mR * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ j₂ / ((n : ℝ) ^ 2)) =
                ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2) := by
              rw [← mul_div_assoc, ← pow_add]; congr 2; omega
            have hCwLR : C_w ^ mR * C_w ^ j₂ = C_w ^ m' := by rw [← pow_add]; congr 1; omega
            calc (S_all.card : ℝ)
                ≤ ∑ _g ∈ F_R, _ := le_trans hPartR (Finset.sum_le_sum hFibG)
              _ = (F_R.card : ℝ) * _ := (Finset.sum_const _).trans (nsmul_eq_mul _ _)
              _ ≤ _ := mul_le_mul_of_nonneg_right hFRCard (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity))
                    (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
              _ = _ := by rw [← hProdLR, ← hPowLR, ← hCwLR]; ring
  -- Lift `hSegDiff` to `r` across all 3 tiers (`≤ 128 * 128 = 16384` boundary factor)!
  let iLo : Fin (2 * r.pathLen + 1) := if (midSlot j_mid).1 < i'.1 then midSlot j_mid else i'
  let iHi : Fin (2 * r.pathLen + 1) := if (midSlot j_mid).1 < i'.1 then i' else midSlot j_mid
  have hLoLtHi : iLo.1 < iHi.1 := by
    dsimp [iLo, iHi]; split_ifs with h
    · exact h
    · have hNe : (midSlot j_mid).1 ≠ i'.1 := fun he => hi'Ne (Fin.ext he.symm); omega
  have hDiffT : (iHi.1 < 2 * r.pathLen → iLo.1 < 2 * ((iHi.1 - 1) / 2)) ∧
      (iLo.1 = 0 → iHi.1 < 2 * r.pathLen) ∧
      (iHi.1 = 2 * r.pathLen → 0 < iLo.1 ∧ iLo.1 < 2 * r.pathLen - 2) := by
    have hNe1 : i'.1 ≠ 2 * j_mid.1 := fun h => hSameTrip.1 (Fin.ext (by dsimp [spineSlot]; exact h))
    have hNe2 : i'.1 ≠ 2 * j_mid.1 + 2 := fun h => hSameTrip.2 (Fin.ext (by dsimp [spineSlot]; exact h))
    have hNeM : i'.1 ≠ 2 * j_mid.1 + 1 := fun h => hi'Ne (Fin.ext (by dsimp [midSlot]; exact h))
    dsimp [iLo, iHi]; split_ifs with h
    · dsimp [midSlot] at h ⊢; have := j_mid.2; have := i'.2; refine ⟨by omega, by omega, by omega⟩
    · dsimp [midSlot] at h ⊢; have := j_mid.2; have := i'.2; refine ⟨by omega, by omega, by omega⟩
  have hiLoOpen : ¬ (∃ j ∈ P_old', iLo = midSlot j) := by
    dsimp [iLo]; split_ifs
    · rintro ⟨j, hj, hEq⟩; apply hjNotPl; have hEqJ : j_mid = j := Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega); rwa [hEqJ]
    · exact hi'Open
  have hiHiOpen : ¬ (∃ j ∈ P_old', iHi = midSlot j) := by
    dsimp [iHi]; split_ifs
    · exact hi'Open
    · rintro ⟨j, hj, hEq⟩; apply hjNotPl; have hEqJ : j_mid = j := Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega); rwa [hEqJ]
  have hBdyCard128 : ∀ (L₀ : Band3BdyLineIdx n) (hVal : IsValidBdyLine RB2 R_bdy L₀)
      (reg₀ : Band3RegionRes p.R0 M_dir m_micro D₀),
      paperRefinedCellIsLive p.R0 (band3RegionResCell reg₀) →
      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg₀) →
      (((st.openSet ∩ bdyLinePts L₀ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₀).card : ℝ)) ≤
        192 * ((n : ℝ) / ((bdyLineHeight L₀ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) := fun L₀ hVal reg₀ hL1 hL2 =>
    open_bdyLinePts_inter_region_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy hVal reg₀ hL1 hL2
  have hPerAB : ∀ (a b : Fin n × Fin n), a ≠ b → a ∉ st.placed → b ∉ st.placed →
      ((F.filter fun f => f (spineSlot (0 : Fin (r.pathLen + 1))) = a ∧ f (spineSlot (Fin.last r.pathLen)) = b).card : ℝ) ≤
      ((2 * C_gbT + 4096 * C_same) * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) *
        (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.pathLen / ((n : ℝ) ^ 2))) *
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin r.pathLen)), slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old' r.template.region i := fun a b hab ha hb => by
    have hSub : (F.filter fun f => f (spineSlot (0 : Fin (r.pathLen + 1))) = a ∧ f (spineSlot (Fin.last r.pathLen)) = b) ⊆
        (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ r.pathLen a b r.template.region).filter fun f =>
          (∀ i ∈ segFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_old' i (f i)) ∧
          (∀ x y : Fin (2 * r.pathLen + 1), x ≠ y → ¬ (x.1 = 0 ∧ y.1 = 2 * r.pathLen ∨ y.1 = 0 ∧ x.1 = 2 * r.pathLen) → p.R0 < bdyLineHeight (f x, f y)) ∧
          f iHi ∈ geometricBlocked st.placed (f iLo) := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfF, hfa, hfb⟩
      rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, hGB⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, hR0P, hTrip, hDist⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInj, hfa, hfb,
        fun i h0 hL => hReg i (by cases r with | tier0 _ _ _ => exact not_or.mpr ⟨h0, hL⟩ | tier1 _ _ _ => exact hL | tier2 _ _ _ => exact id), hTrip, hDist⟩,
        fun i hi => hfAct i (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
          by rcases Finset.mem_filter.mp hi with ⟨_, h0, hL, _⟩; cases r with | tier0 _ _ _ => exact not_or.mpr ⟨h0, hL⟩ | tier1 _ _ _ => exact hL | tier2 _ _ _ => exact id,
          fun _ h => (Finset.notMem_empty _ h).elim⟩),
        fun x y hne hNotBoth => hR0P x y hne (by cases r with | tier0 _ _ _ => rintro ⟨h1, h2⟩; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> [exact hne (Fin.ext (h1.trans h2.symm)); exact hNotBoth (Or.inl ⟨h1, h2⟩); exact hNotBoth (Or.inr ⟨h2, h1⟩); exact hne (Fin.ext (h1.trans h2.symm))] | tier1 _ _ _ => exact fun ⟨h1, h2⟩ => hne (Fin.ext (h1.trans h2.symm)) | tier2 _ _ _ => exact fun h => h.1), ?_⟩
      dsimp [iLo, iHi]; split_ifs with h
      · exact hGB
      · have hMidOp : f (midSlot j_mid) ∈ st.openSet := by
          have hA := hfAct (midSlot j_mid) (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
            by cases r with | tier0 _ _ _ => exact not_or.mpr ⟨by dsimp [midSlot]; omega, by have := j_mid.2; dsimp [ConResIdx.pathLen, midSlot] at this ⊢; omega⟩ | tier1 _ _ _ => have := j_mid.2; dsimp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, midSlot] at this ⊢; omega | tier2 _ _ _ => exact id, fun _ h => (Finset.notMem_empty _ h).elim⟩)
          unfold IsSlotActiveAt at hA
          rwa [if_neg (by rintro ⟨j, hj, hEq⟩; apply hjNotPl; have hEqJ : j_mid = j := Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega); rwa [hEqJ])] at hA
        exact hGBSymm (f i') (f (midSlot j_mid)) (fun heq => hi'Ne (hInj heq)) (Finset.disjoint_left.mp hDisj hMidOp) hGB
    have hD := hSegDiff r.pathLen hrLen (by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega)
      a b hab ha hb P_old' r.template.region iLo iHi hLoLtHi hDiffT hiLoOpen hiHiOpen
      (fun i hi hNP => hLive i (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
        by rcases Finset.mem_filter.mp hi with ⟨_, h0, hL, _⟩; cases r with | tier0 _ _ _ => exact not_or.mpr ⟨h0, hL⟩ | tier1 _ _ _ => exact hL | tier2 _ _ _ => exact id,
        fun _ h => (Finset.notMem_empty _ h).elim⟩) hNP)
    have hCwP : C_w ^ r.pathLen ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 (by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega)
    exact le_trans (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hD)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCwP (by positivity)) (by positivity)) (by positivity))
        (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
  have hC16 : 36864 * ((2 * C_gbT + 4096 * C_same) * C_w ^ p.Mstk) ≤ C_selfGB := by
    dsimp [C_selfGB]
    nlinarith [pow_nonneg (by linarith : 0 ≤ C_w) p.Mstk, mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) K_ref) hCstk1) hCsame0]
  have hMGe60 : 60 ≤ M := le_trans hM60 hMLo
  cases r with
  | tier0 v z T =>
    have hEqF : F = F.filter (fun f => f (spineSlot (0 : Fin (M + 1))) = v ∧ f (spineSlot (Fin.last M)) = z) := by
      ext f; constructor
      · intro hf; have hB := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.1; exact Finset.mem_filter.mpr ⟨hf, hB.2.1, hB.2.2⟩
      · intro hf; exact (Finset.mem_filter.mp hf).1
    have hSet : segFreeSlots (∅ : Finset (Fin M)) = conFreeSlots (ConResIdx.tier0 (n := n) (M := M) v z T) ∅ := by
      ext i; constructor
      · intro hi; rcases (mem_filter_mp_any _ hi).2 with ⟨h0, hL, _⟩
        exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, not_or.mpr ⟨h0, hL⟩, fun _ h => (Finset.notMem_empty _ h).elim⟩
      · intro hi; rcases (mem_filter_mp_any _ hi).2 with ⟨hNP, _⟩
        exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, (not_or.mp hNP).1, (not_or.mp hNP).2, fun _ h => (Finset.notMem_empty _ h).elim⟩
    have hProdEq : (∏ i ∈ segFreeSlots (∅ : Finset (Fin M)), slotWtAt hn M_dir RB2 k m_micro D₀ M P_old' T.region i) =
        ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) (M := M) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old' T.region i :=
      Finset.prod_congr hSet (fun _ _ => rfl)
    have hP := hPerAB v z hValBdy hBdyLive.1 hBdyLive.2
    have hFlEq : conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) v z T) =
        500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ M / ((n : ℝ) ^ 2)) := by
      unfold conResGeoFloor; (conv_rhs => rw [show M = (M - 2) + 2 by omega, pow_add]); field_simp [hnPos.ne'] <;> ring
    dsimp only [ConResIdx.pathLen] at hP
    change _ ≤ _ * (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ M / ((n : ℝ) ^ 2))) * ∏ i ∈ segFreeSlots (∅ : Finset (Fin M)), slotWtAt hn M_dir RB2 k m_micro D₀ M P_old' T.region i at hP
    erw [← hEqF, hProdEq, ← hFlEq] at hP
    exact le_trans hP (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by nlinarith [pow_nonneg (by linarith : 0 ≤ C_w) p.Mstk]) (by positivity)) hFlNN) hWAll)
  | tier1 L₁ z T =>
    let A1 := st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot (0 : Fin ((M - 1) + 1))))
    have hL0 := hLive (spineSlot 0) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by change ¬ (2 * 0 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
      (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
    have hACard := hBdyCard128 L₁ hValBdy _ hL0.1 hL0.2
    have hPart : (F.card : ℝ) ≤ ∑ a ∈ A1.filter (fun a => a ≠ z), ((F.filter fun f => f (spineSlot 0) = a ∧ f (spineSlot (Fin.last (M - 1))) = z).card : ℝ) := by
      have hSub : F ⊆ (A1.filter (fun a => a ≠ z)).biUnion fun a => F.filter fun f => f (spineSlot 0) = a ∧ f (spineSlot (Fin.last (M - 1))) = z := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, hf0, hfEnd, _⟩, hReg, _, _, _⟩
        have hOp := (isSlotActiveAt_spineSlot st P_old' 0 _).mp (hfAct (spineSlot 0) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by change ¬ (2 * 0 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩))
        refine Finset.mem_biUnion.mpr ⟨f (spineSlot 0), Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hOp, hf0⟩, hReg (spineSlot 0) (by change ¬ (2 * 0 = 2 * (M - 1)); omega)⟩,
          fun h => by have := congrArg Fin.val (hInj (h.trans hfEnd.symm)); dsimp [spineSlot] at this; omega⟩, Finset.mem_filter.mpr ⟨hf, rfl, hfEnd⟩⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hProd0 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0))) *
        (∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old' T.region i) =
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old' T.region i := by
      have hSet : (conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅ : Finset (Fin (2 * (M - 1) + 1))) =
          insert (spineSlot (0 : Fin ((M - 1) + 1))) (segFreeSlots (∅ : Finset (Fin (M - 1)))) := by
        ext i; erw [Finset.mem_insert]; constructor
        · intro hi; have hL : i.1 ≠ 2 * (M - 1) := (mem_filter_mp_any _ hi).2.1
          by_cases h0 : i.1 = 0
          · exact Or.inl (Fin.ext (by dsimp [spineSlot]; exact h0))
          · exact Or.inr (mem_filter_mpr_any _ ⟨Finset.mem_univ _, h0, hL, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        · rintro (rfl | hi)
          · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by change ¬ (2 * 0 = 2 * (M - 1)); omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
          · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, (mem_filter_mp_any _ hi).2.2.1, fun _ h => (Finset.notMem_empty _ h).elim⟩
      have hNM : spineSlot (0 : Fin ((M - 1) + 1)) ∉ segFreeSlots (∅ : Finset (Fin (M - 1))) := fun h =>
        (mem_filter_mp_any _ h).2.1 (by dsimp [spineSlot])
      symm; refine (Finset.prod_congr hSet (fun _ _ => rfl)).trans ?_
      erw [Finset.prod_insert hNM, slotWtAt_spineSlot]
    calc (F.card : ℝ)
        ≤ ∑ _a ∈ A1.filter (fun a => a ≠ z), _ := le_trans hPart (Finset.sum_le_sum fun a ha =>
            hPerAB a z (Finset.mem_filter.mp ha).2 (Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp ha).1).1).1) hBdyLive.2)
      _ = ((A1.filter (fun a => a ≠ z)).card : ℝ) * _ := (Finset.sum_const _).trans (nsmul_eq_mul _ _)
      _ ≤ (A1.card : ℝ) * _ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (Finset.card_filter_le _ _))
            (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity)) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
      _ ≤ _ := mul_le_mul_of_nonneg_right hACard (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity))
            (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
      _ = (96 * ((2 * C_gbT + 4096 * C_same) * C_w ^ p.Mstk)) * (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier1 L₁ z T) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old' T.region i := by
          have hFlEq : conResGeoFloor (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ z T) =
              (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2))) := by
            unfold conResGeoFloor; (conv_rhs => rw [show M - 1 = (M - 3) + 2 by omega, pow_add]); have hL1p : (0 : ℝ) < (bdyLineHeight L₁ : ℝ) + 1 := by positivity
            field_simp [hnPos.ne', hL1p.ne'] <;> ring
          dsimp only [ConResIdx.pathLen, ConResIdx.template]
          have hSegEq1 : (∏ i ∈ segFreeSlots (∅ : Finset (Fin (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ z T).pathLen)),
                slotWtAt hn M_dir RB2 k m_micro D₀ (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ z T).pathLen P_old' (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ z T).template.region i) =
              ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old' T.region i := rfl
          erw [hSegEq1, ← hProd0, hFlEq]
          set C0 : ℝ := (2 * C_gbT + 4096 * C_same) * C_w ^ p.Mstk
          set q0 := concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1)))))
          set pr := ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old' T.region i
          set h1 : ℝ := (bdyLineHeight L₁ : ℝ) + 1
          set T0 : ℝ := 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2))
          have h1Ne : h1 ≠ 0 := by positivity
          change (192 * ((n : ℝ) / h1) * q0) * (C0 * (1 / (RB2 : ℝ)) * T0 * pr) =
            (96 * C0) * (1 / (RB2 : ℝ)) * ((2 * (n : ℝ) / h1) * T0) * (q0 * pr)
          field_simp [h1Ne]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by nlinarith [pow_nonneg (by linarith : 0 ≤ C_w) p.Mstk]) (by positivity)) hFlNN) hWAll
  | tier2 L₁ L₂ T =>
    let A1 := st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot (0 : Fin ((M - 2) + 1))))
    let A2 := st.openSet ∩ bdyLinePts L₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot (Fin.last (M - 2))))
    have hL0 := hLive (spineSlot 0) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
      (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
    have hLL := hLive (spineSlot (Fin.last (M - 2))) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
      (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
    have hA1C := hBdyCard128 L₁ hValBdy.1 _ hL0.1 hL0.2
    have hA2C := hBdyCard128 L₂ hValBdy.2 _ hLL.1 hLL.2
    have hPart : (F.card : ℝ) ≤ ∑ ab ∈ (A1 ×ˢ A2).filter (fun ab => ab.1 ≠ ab.2),
        ((F.filter fun f => f (spineSlot 0) = ab.1 ∧ f (spineSlot (Fin.last (M - 2))) = ab.2).card : ℝ) := by
      have hSub : F ⊆ ((A1 ×ˢ A2).filter (fun ab => ab.1 ≠ ab.2)).biUnion fun ab =>
          F.filter fun f => f (spineSlot 0) = ab.1 ∧ f (spineSlot (Fin.last (M - 2))) = ab.2 := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, _, hf0, hfL, _⟩, hReg, _, _, _⟩
        have hOp0 := (isSlotActiveAt_spineSlot st P_old' 0 _).mp (hfAct (spineSlot 0) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩))
        have hOpL := (isSlotActiveAt_spineSlot st P_old' (Fin.last (M - 2)) _).mp (hfAct (spineSlot (Fin.last (M - 2))) (mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩))
        refine Finset.mem_biUnion.mpr ⟨(f (spineSlot 0), f (spineSlot (Fin.last (M - 2)))), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hOp0, hf0⟩, hReg (spineSlot 0) (by simp [ConResIdx.isPinnedSlot])⟩,
           Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hOpL, hfL⟩, hReg (spineSlot (Fin.last (M - 2))) (by simp [ConResIdx.isPinnedSlot])⟩⟩,
          fun h => by have := congrArg Fin.val (hInj h); dsimp [spineSlot] at this; omega⟩, Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hProd0L : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0))) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))) *
        (∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old' T.region i) =
        ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old' T.region i := by
      have hNe0E : spineSlot (0 : Fin ((M - 2) + 1)) ≠ spineSlot (Fin.last (M - 2)) := fun h => by
        have := congrArg Fin.val h; dsimp [spineSlot] at this; omega
      have hSet : (conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅ : Finset (Fin (2 * (M - 2) + 1))) =
          insert (spineSlot (0 : Fin ((M - 2) + 1))) (insert (spineSlot (Fin.last (M - 2))) (segFreeSlots (∅ : Finset (Fin (M - 2))))) := by
        ext i; erw [Finset.mem_insert, Finset.mem_insert]; constructor
        · intro _
          by_cases h0 : i.1 = 0
          · exact Or.inl (Fin.ext (by dsimp [spineSlot]; exact h0))
          · by_cases hL : i.1 = 2 * (M - 2)
            · exact Or.inr (Or.inl (Fin.ext (by dsimp [spineSlot]; exact hL)))
            · exact Or.inr (Or.inr (mem_filter_mpr_any _ ⟨Finset.mem_univ _, h0, hL, fun _ h => (Finset.notMem_empty _ h).elim⟩))
        · intro _; exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, not_false, fun _ h => (Finset.notMem_empty _ h).elim⟩
      have hNM1 : spineSlot (0 : Fin ((M - 2) + 1)) ∉ insert (spineSlot (Fin.last (M - 2))) (segFreeSlots (∅ : Finset (Fin (M - 2)))) := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hNe0E h1
        · exact (mem_filter_mp_any _ h2).2.1 (by dsimp [spineSlot])
      have hNM2 : spineSlot (Fin.last (M - 2)) ∉ segFreeSlots (∅ : Finset (Fin (M - 2))) := fun h =>
        (mem_filter_mp_any _ h).2.2.1 (by dsimp [spineSlot])
      symm; refine (Finset.prod_congr hSet (fun _ _ => rfl)).trans ?_
      erw [Finset.prod_insert hNM1, Finset.prod_insert hNM2, slotWtAt_spineSlot, slotWtAt_spineSlot]; rw [mul_assoc]
    have hABProd : (((A1 ×ˢ A2).filter (fun ab => ab.1 ≠ ab.2)).card : ℝ) ≤ (A1.card : ℝ) * (A2.card : ℝ) := by
      have := Finset.card_filter_le (A1 ×ˢ A2) (fun ab => ab.1 ≠ ab.2)
      rw [Finset.card_product] at this; exact_mod_cast this
    calc (F.card : ℝ)
        ≤ ∑ _ab ∈ (A1 ×ˢ A2).filter (fun ab => ab.1 ≠ ab.2), _ := le_trans hPart (Finset.sum_le_sum fun ab hab =>
            hPerAB ab.1 ab.2 (Finset.mem_filter.mp hab).2
              (Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1).1).1)
              (Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).2).1).1))
      _ = (((A1 ×ˢ A2).filter (fun ab => ab.1 ≠ ab.2)).card : ℝ) * _ := (Finset.sum_const _).trans (nsmul_eq_mul _ _)
      _ ≤ ((A1.card : ℝ) * (A2.card : ℝ)) * _ := mul_le_mul_of_nonneg_right hABProd
            (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity)) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
      _ ≤ ((192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0)))) *
           (192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))))) * _ :=
            mul_le_mul_of_nonneg_right (mul_le_mul hA1C hA2C (Nat.cast_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le))
              (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity)) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
      _ = (18432 * ((2 * C_gbT + 4096 * C_same) * C_w ^ p.Mstk)) * (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier2 L₁ L₂ T) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old' T.region i := by
          have hFlEq : conResGeoFloor (ConResIdx.tier2 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ L₂ T) =
              (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) * (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2))) := by
            unfold conResGeoFloor; (conv_rhs => rw [show M - 2 = (M - 4) + 2 by omega, pow_add]); have hL1p : (0 : ℝ) < (bdyLineHeight L₁ : ℝ) + 1 := by positivity
            have hL2p : (0 : ℝ) < (bdyLineHeight L₂ : ℝ) + 1 := by positivity
            field_simp [hnPos.ne', hL1p.ne', hL2p.ne'] <;> ring
          dsimp only [ConResIdx.pathLen, ConResIdx.template]
          have hSegEq2 : (∏ i ∈ segFreeSlots (∅ : Finset (Fin (ConResIdx.tier2 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ L₂ T).pathLen)),
                slotWtAt hn M_dir RB2 k m_micro D₀ (ConResIdx.tier2 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ L₂ T).pathLen P_old' (ConResIdx.tier2 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ L₂ T).template.region i) =
              ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old' T.region i := rfl
          erw [hSegEq2, ← hProd0L, hFlEq]
          set C0 : ℝ := (2 * C_gbT + 4096 * C_same) * C_w ^ p.Mstk
          set q0 := concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1)))))
          set qL := concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2)))))
          set pr := ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old' T.region i
          set h1 : ℝ := (bdyLineHeight L₁ : ℝ) + 1
          set h2 : ℝ := (bdyLineHeight L₂ : ℝ) + 1
          set T0 : ℝ := 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2))
          have h1Ne : h1 ≠ 0 := by positivity
          have h2Ne : h2 ≠ 0 := by positivity
          change (192 * ((n : ℝ) / h1) * q0 * (192 * ((n : ℝ) / h2) * qL)) * (C0 * (1 / (RB2 : ℝ)) * T0 * pr) =
            (18432 * C0) * (1 / (RB2 : ℝ)) * ((2 * (n : ℝ) ^ 2 / (h1 * h2)) * T0) * (q0 * qL * pr)
          field_simp [h1Ne, h2Ne]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by
            have hT0 : 0 ≤ (2 * C_gbT + 4096 * C_same) * C_w ^ p.Mstk :=
              mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hCgb0) (mul_nonneg (by norm_num) hCsame0))
                (pow_nonneg (by linarith : 0 ≤ C_w) p.Mstk)
            linarith [hC16, hT0])
          (by positivity)) hFlNN) hWAll

/-! #### 4c. Stay, Exit & Promotion One-Step Markov Drift (`conRes_oneStep_stay_and_promo_drift`) -/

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

lemma condExp_zero_of_fiber_zero {Ω : Type*} [Fintype Ω]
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

/-- Exact 1-step `L¹` change bound on an open `m`-tuple indicator under `fullThreeBandKernel`:
    `|E[ind(next, σ) - ind(st, σ) | ℱ_j]| ≤ m * (D * R1_max + H_sl_max + P_thin_max)`. -/
private lemma oneStep_openTuple_abs_change_le
    {n N k R0 m : ℕ} {C : Type*} (hk : k < N)
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLine : ∀ l : PaperBand1LineIdx n R0, spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept)
    (hB2Col : ∀ p w v, spec.isBand2Triple p w v → Collinear (Process.toZ p) (Process.toZ w) (Process.toZ v))
    (u : Fin m → Fin n × Fin n)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k, ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (huOpen : ∀ i : Fin m, u i ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0, ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {R1_max H_sl_max P_thin_max : ℝ}
    (hR1Le : ∀ i : Fin m, ∀ d : PaperBand1DirIdx R0, spec.targetRate k (band1LineOfPtDir d (u i)) ≤ R1_max)
    (hSlLe : ∀ i : Fin m,
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st (u i) + band3DelProb spec k st (u i) ≤ H_sl_max ∧
      pThinOfState spec k st (u i) ≤ P_thin_max)
    (σ : Fin m × PaperBand1DirIdx R0 → Bool) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let ind : FullProcessState n (PaperBand1LineIdx n R0) → ℝ :=
      fun s => if ∀ i : Fin m, u i ∈ s.openSet ∧ ∀ d, siteStateSig s (u i) d = σ (i, d) then 1 else 0
    let D := Fintype.card (PaperBand1DirIdx R0)
    |μ.condExp ℱ k (fun ω' => ind (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) - ind st) ω| ≤
      (m : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) := by
  intro μ ℱ st ind D
  have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb k hk.le
  have hFib : μ.fiberProb ℱ k ω ≠ 0 := by
    have hPos : 0 < μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      have hS := Finset.single_le_sum (f := fun x => if ℱ.hist k x = ℱ.hist k ω then μ.prob x else 0)
        (fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Finset.mem_univ ω)
      simp only [↓reduceIte] at hS; exact lt_of_lt_of_le hProb hS
    exact hPos.ne'
  rw [fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hk (fun s => ind s - ind st) ω hFib hNotAb hNonempty]
  let Ev : OneStepOutcome n (PaperBand1LineIdx n R0) → Prop := fun s =>
    ∃ i : Fin m, (s.1 ∈ band23KillerSet spec st (u i) ∨ s.2.2 (u i) = true) ∨
      ∃ d : PaperBand1DirIdx R0, s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true
  have hZero : ∀ s : OneStepOutcome n (PaperBand1LineIdx n R0), s.1 ∈ st.openSet → ¬ Ev s →
      ind (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - ind st = 0 := fun s hwO hNo => by
    have hEq : ind (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) = ind st := by
      dsimp only [ind]; refine if_congr (forall_congr' fun i => ?_) rfl rfl
      have hNoI := not_or.mp (not_exists.mp hNo i)
      have hNoB := not_or.mp hNoI.1
      have hNoL : ∀ d : PaperBand1DirIdx R0, ¬ (s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true) :=
        fun d => not_exists.mp hNoI.2 d
      have hStayOpen : u i ∈ (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).openSet :=
        (stepFromCoins_site_open_iff spec hLine hB2Col st hInv1 (huOpen i) hwO s.2.1 s.2.2).mpr
          ⟨hNoB.1, Bool.eq_false_iff.mpr hNoB.2, fun d _ => hNoL d⟩
      have hSigEq : ∀ d : PaperBand1DirIdx R0,
          siteStateSig (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) (u i) d = siteStateSig st (u i) d := fun d => by
        cases hS : siteStateSig st (u i) d
        · rw [stepFromCoins_site_sig_eq spec hLine st hInv1 (huOpen i) s.1 s.2.1 s.2.2 d hS, decide_eq_false (hNoL d)]
        · exact stepFromCoins_site_sig_stay_true spec.linePts st (u i) s.1 s.2.1 s.2.2 d hS (hNoL d)
      exact ⟨fun h => ⟨huOpen i, fun d => by rw [← hSigEq d]; exact h.2 d⟩,
             fun h => ⟨hStayOpen, fun d => by rw [hSigEq d]; exact h.2 d⟩⟩
    rw [hEq, sub_self]
  have hTermLe : ∀ s : OneStepOutcome n (PaperBand1LineIdx n R0),
      |oneStepWeight spec k st s * (ind (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - ind st)| ≤
        oneStepWeight spec k st s *
          (∑ i : Fin m,
            ((if s.1 ∈ band23KillerSet spec st (u i) then (1 : ℝ) else 0) +
             (if s.2.2 (u i) = true then (1 : ℝ) else 0) +
             ∑ d : PaperBand1DirIdx R0,
               if s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true then (1 : ℝ) else 0)) := fun s => by
    have hW0 : 0 ≤ oneStepWeight spec k st s := oneStepWeight_nonneg spec k st s
    rw [abs_mul, abs_of_nonneg hW0]
    by_cases hwO : s.1 ∈ st.openSet
    · by_cases hE : Ev s
      · refine mul_le_mul_of_nonneg_left ?_ hW0
        have hAbs1 : |ind (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - ind st| ≤ 1 := by
          dsimp only [ind]; split_ifs <;> norm_num
        have hGe1 : (1 : ℝ) ≤ ∑ i : Fin m,
            ((if s.1 ∈ band23KillerSet spec st (u i) then (1 : ℝ) else 0) +
             (if s.2.2 (u i) = true then (1 : ℝ) else 0) +
             ∑ d : PaperBand1DirIdx R0,
               if s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true then (1 : ℝ) else 0) := by
          rcases hE with ⟨i, (hK | hTh) | ⟨d, hL⟩⟩
          · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i))
            rw [if_pos hK]
            exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (by split_ifs <;> norm_num))
              (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i))
            rw [if_pos hTh]
            exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by split_ifs <;> norm_num) le_rfl)
              (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i))
            have hd1 : (1 : ℝ) ≤ ∑ d' : PaperBand1DirIdx R0,
                if s.1 ∈ spec.linePts (band1LineOfPtDir d' (u i)) ∨ s.2.1 (band1LineOfPtDir d' (u i)) = true then (1 : ℝ) else 0 := by
              refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ d))
              rw [if_pos hL]
            linarith [show 0 ≤ (if s.1 ∈ band23KillerSet spec st (u i) then (1 : ℝ) else 0) +
                (if s.2.2 (u i) = true then (1 : ℝ) else 0) by positivity]
        linarith
      · rw [hZero s hwO hE, abs_zero, mul_zero]; exact mul_nonneg hW0 (Finset.sum_nonneg fun _ _ => by positivity)
    · have hWZero : oneStepWeight spec k st s = 0 := by
        unfold oneStepWeight oneStepPickProb
        have hP0 : (∑ c ∈ spec.A_cur k, if s.1 ∈ st.openSet ∩ spec.cellPts c then
            spec.pCell k c / ((st.openSet ∩ spec.cellPts c).card : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun c _ => if_neg fun h => hwO (Finset.mem_inter.mp h).1
        rw [hP0, zero_mul, zero_mul]
      rw [hWZero, zero_mul, zero_mul]
  calc |∑ s : OneStepOutcome n (PaperBand1LineIdx n R0), oneStepWeight spec k st s * (ind (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - ind st)|
      ≤ ∑ s : OneStepOutcome n (PaperBand1LineIdx n R0), |oneStepWeight spec k st s * (ind (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - ind st)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : OneStepOutcome n (PaperBand1LineIdx n R0), oneStepWeight spec k st s *
          (∑ i : Fin m, ((if s.1 ∈ band23KillerSet spec st (u i) then (1 : ℝ) else 0) +
            (if s.2.2 (u i) = true then (1 : ℝ) else 0) +
            ∑ d : PaperBand1DirIdx R0,
              if s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun s _ => hTermLe s
    _ = ∑ i : Fin m,
          ((∑ s, if s.1 ∈ band23KillerSet spec st (u i) then oneStepWeight spec k st s else 0) +
           (∑ s, if s.2.2 (u i) = true then oneStepWeight spec k st s else 0) +
           ∑ d : PaperBand1DirIdx R0,
             ∑ s, if s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true then oneStepWeight spec k st s else 0) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · congr 1 <;> refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    _ ≤ ∑ i : Fin m, (H_sl_max + P_thin_max + (D : ℝ) * R1_max) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hK : (∑ s : OneStepOutcome n (PaperBand1LineIdx n R0),
            if s.1 ∈ band23KillerSet spec st (u i) then oneStepWeight spec k st s else 0) =
            band2DelProb spec k st (u i) + band3DelProb spec k st (u i) := by
          rw [oneStepWeight_realHit, realHitProb_band23KillerSet_eq]
        have hT := oneStepWeight_thin spec k st hNonempty (u i)
        have hB1 : ∀ d : PaperBand1DirIdx R0,
            (∑ s : OneStepOutcome n (PaperBand1LineIdx n R0),
              if s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true then oneStepWeight spec k st s else 0) ≤ R1_max := fun d => by
          have hLt2 : (st.lineState (band1LineOfPtDir d (u i))).1 < 2 :=
            open_site_band1Line_lt_two spec hLine st hInv1 (huOpen i) d
          have hSl := hSlackAll (band1LineOfPtDir d (u i)) hLt2
          rw [oneStepWeight_lineHit_eq_targetRate spec k st hNonempty (band1LineOfPtDir d (u i)) hLt2 hSl]
          exact hR1Le i d
        have hSumB1 : (∑ d : PaperBand1DirIdx R0,
            ∑ s : OneStepOutcome n (PaperBand1LineIdx n R0),
              if s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true then oneStepWeight spec k st s else 0) ≤
            (D : ℝ) * R1_max := by
          calc _ ≤ ∑ _d : PaperBand1DirIdx R0, R1_max := Finset.sum_le_sum fun d _ => hB1 d
            _ = (D : ℝ) * R1_max := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [D] at hSumB1 ⊢
        linarith [(hSlLe i).1, (hSlLe i).2, hK, hT, hSumB1]
    _ = (m : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring



set_option maxHeartbeats 1600000 in
/-- **STAY, EXIT & PROMOTION ONE-STEP DRIFT (`conRes_oneStep_stay_and_promo_drift`)**:
    For ANY `r : ConResIdx ... M` (`p.Maux ≤ M ≤ p.Mstk`) on an unretired good step `j`,
    computes the exact conditional drift of the already-placed realizations `F_pl` into
    `-conResHExit r j * V_r(st) + ∑_{i ∈ freeOpen, σ_i d = true} r_{i,d} * V_{conResDemoteSig r i d}(st)`
    plus explicit `δ_B3`, Band-3 `pairCap`, and Band-2 pair errors! -/
theorem conRes_oneStep_stay_and_promo_drift
    {n M_dir RB2 R_bdy m_micro D₀ M j : ℕ}
    (hn8 : 8 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    {C_stk1 C_con Q_min p_col_max M_4cyc M_cone R1_max H_sl_max P_thin_max δ_B3_max : ℝ}
    (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max) (hM4NN : 0 ≤ M_4cyc) (hMconeNN : 0 ≤ M_cone)
    (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max) (hδB3NN : 0 ≤ δ_B3_max)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n)
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hDisj : Disjoint (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed)
    (hNonempty : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0)
    (hQGe : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      Q_min ≤ (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (hColHit : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet → v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet →
      u ≠ v → RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (st.openSet ∩ primLinePts u v) ≤ p_col_max)
    (hM4 : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet → v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet →
      u ≠ v → ((allFourCycleMidpoints certScheduleBaseActual.R0 (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed
        (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet u v).card : ℝ) ≤ M_4cyc)
    (hCone : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet → v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet →
      u ≠ v → RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0,
        let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
        let l := band1LineOfPtDir d u
        (((st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept) ∩ geometricBlocked st.placed v).card : ℝ) ≤ 1 + M_cone)
    (hSlackAll : ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0, ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate j l ∧
      spec.targetRate j l ≤ 1 ∧
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    (hR1Le : ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).targetRate j l ≤ R1_max)
    (hSlAll : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet,
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      band2DelProb spec j st u ≤ spec.hLowMax j ∧
      (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
      band2DelProb spec j st u + band3DelProb spec j st u ≤ H_sl_max ∧
      pThinOfState spec j st u ≤ P_thin_max)
    (hB3Pt : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet,
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      |band3DelProb spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 j u *
          (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_B3_max)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hConSame : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hNotRet : ¬ conResRetired r j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let m := r.freeOpenSlots.card
    let Dm := m * D + m
    let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
    let F_pl := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      (∀ i ∈ r.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet)
    let indF : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → FullProcessState n (PaperBand1LineIdx n p.R0) → ℝ :=
      fun f s => if IsBand3StateValidRes r.template r.isPinnedSlot s f then 1 else 0
    let promoSum : ℝ :=
      ∑ i ∈ r.freeOpenSlots,
        ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) st
    |μ.condExp ℱ j (fun ω' => ∑ f ∈ F_pl, (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω -
      (-conResHExit hn M_dir RB2 r j * conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st + promoSum)| ≤
      (m : ℝ) * δ_B3_max * conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st +
      ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * conResVScale hn M_dir RB2 R_bdy hm D₀ r j) *
        ((m : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm : ℝ) ^ 3) * pairCap) +
      (((m : ℝ) ^ 2) * (500000 * (max 64 C_stk1) ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) *
        conResVScale hn M_dir RB2 R_bdy hm D₀ r j) *
        ((m : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + conResHExit hn M_dir RB2 r j + (m : ℝ) * (D : ℝ) * R1_max) := by
  intro p hn N spec μ ℱ st D m Dm pairCap F_pl indF promoSum
  have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb j hj.le
  have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j hj.le
  have hRetEx := conRes_bdyLive_of_not_retired r j st hNotRet
  have hOpenLive := hRetEx.1
  have hBdyLive := hRetEx.2
  -- Split `F_pl = F_B3 ∪ F_B2`!
  let F_B3 := F_pl.filter fun f => ∀ i₁ ∈ r.freeOpenSlots, ∀ i₂ ∈ r.freeOpenSlots, i₁ ≠ i₂ → RB2 < bdyLineHeight (f i₁, f i₂)
  let F_B2 := F_pl.filter fun f => ∃ i₁ ∈ r.freeOpenSlots, ∃ i₂ ∈ r.freeOpenSlots, i₁ ≠ i₂ ∧ bdyLineHeight (f i₁, f i₂) ≤ RB2
  have hDisj23 : Disjoint F_B3 F_B2 := Finset.disjoint_left.mpr fun f h3 h2 => by
    rcases (Finset.mem_filter.mp h2).2 with ⟨i₁, hi₁, i₂, hi₂, hne, hLe⟩
    exact not_lt_of_ge hLe ((Finset.mem_filter.mp h3).2 i₁ hi₁ i₂ hi₂ hne)
  have hUnion23 : F_pl = F_B3 ∪ F_B2 := by
    ext f; simp only [F_B3, F_B2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hf; by_cases hAll : ∀ i₁ ∈ r.freeOpenSlots, ∀ i₂ ∈ r.freeOpenSlots, i₁ ≠ i₂ → RB2 < bdyLineHeight (f i₁, f i₂)
      · exact Or.inl ⟨hf, hAll⟩
      · push Not at hAll; exact Or.inr ⟨hf, hAll⟩
    · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
  -- Step 1: Bound `|F_pl| ≤ 2^{D * (2 * M + 1)} * C_con * conResVScale r j` by summing `hConSame` over all signatures `σ`!
  have hFplCard : (F_pl.card : ℝ) ≤ (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
    have hFplAux : ∀ (r₀ : ConResIdx n p.R0 M_dir m_micro D₀ M),
        (∀ i ∈ r₀.freeOpenSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (r₀.template.region i)) ∧
          j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r₀.template.region i))) →
        (match r₀ with
          | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
          | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
          | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2) →
        ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₀).filter fun f =>
            (∀ i ∈ r₀.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r₀.freeOpenSlots, f i ∈ st.openSet)).card : ℝ)) ≤
          (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * conResVScale hn M_dir RB2 R_bdy hm D₀ r₀ j := by
      intro r₀ hOL hBL
      cases r₀
      case' tier0 v z T => let r₀ : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier0 v z T
      case' tier1 L₁ z T => let r₀ : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier1 L₁ z T
      case' tier2 L₁ L₂ T => let r₀ : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier2 L₁ L₂ T
      all_goals
        have hSub : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₀).filter fun f =>
              (∀ i ∈ r₀.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r₀.freeOpenSlots, f i ∈ st.openSet)) ⊆
            (Finset.univ : Finset (Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0)).biUnion fun σ =>
              (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (r₀.withTemplate ⟨r₀.template.midPlaced, r₀.template.region, σ⟩)).filter
                fun f => IsBand3StateValidRes ⟨r₀.template.midPlaced, r₀.template.region, σ⟩ (r₀.withTemplate ⟨r₀.template.midPlaced, r₀.template.region, σ⟩).isPinnedSlot st f := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfPl, hfOp⟩
          refine Finset.mem_biUnion.mpr ⟨fun i => siteStateSig st (f i), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hfG, ?_, ?_⟩⟩
          · intro i _ hPl; exact hfPl i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩)
          · intro i hNP hOp; exact ⟨hfOp i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOp⟩, hNP⟩), rfl⟩
        have hSum : ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₀).filter fun f =>
              (∀ i ∈ r₀.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r₀.freeOpenSlots, f i ∈ st.openSet)).card : ℝ)) ≤
            ∑ σ : Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0,
              conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (r₀.withTemplate ⟨r₀.template.midPlaced, r₀.template.region, σ⟩) st := by
          have hC : ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₀).filter fun f =>
              (∀ i ∈ r₀.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r₀.freeOpenSlots, f i ∈ st.openSet)).card : ℝ)) ≤
              ∑ σ : Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0,
                (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (r₀.withTemplate ⟨r₀.template.midPlaced, r₀.template.region, σ⟩)).filter
                  fun f => IsBand3StateValidRes ⟨r₀.template.midPlaced, r₀.template.region, σ⟩ (r₀.withTemplate ⟨r₀.template.midPlaced, r₀.template.region, σ⟩).isPinnedSlot st f).card : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
          refine le_trans hC (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_))
          unfold conResRawCount band3PathCountRes conResGeo; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] <;> exact congrArg Nat.cast (congrArg Finset.card (by ext f; exact ⟨fun hf => mem_filter_mpr_any _ (mem_filter_mp_any _ hf), fun hf => mem_filter_mpr_any _ (mem_filter_mp_any _ hf)⟩))
        have hEach : ∀ σ : Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0,
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (r₀.withTemplate ⟨r₀.template.midPlaced, r₀.template.region, σ⟩) st ≤
            C_con * conResVScale hn M_dir RB2 R_bdy hm D₀ r₀ j := fun σ => by
          let r_σ := r₀.withTemplate ⟨r₀.template.midPlaced, r₀.template.region, σ⟩
          have hVSEq : conResVScale hn M_dir RB2 R_bdy hm D₀ r_σ j = conResVScale hn M_dir RB2 R_bdy hm D₀ r₀ j := rfl
          rw [← hVSEq]; exact hConSame r_σ (fun i hi => hOL i hi) hBL
        have hCardS : ((Fintype.card (Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D * (2 * M + 1)) := by
          rw [Fintype.card_fun, Fintype.card_fin]
          have hSig : Fintype.card (Band1StateSig p.R0) = 2 ^ D := by unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]
          rw [hSig, ← pow_mul]; push_cast
          have hPL : r₀.pathLen ≤ M := by dsimp [r₀, ConResIdx.pathLen]; omega
          exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by omega))
        calc _ ≤ ∑ _σ : Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0, C_con * conResVScale hn M_dir RB2 R_bdy hm D₀ r₀ j :=
              le_trans hSum (Finset.sum_le_sum fun σ _ => hEach σ)
          _ = ((Fintype.card (Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0) : ℕ) : ℝ) * (C_con * conResVScale hn M_dir RB2 R_bdy hm D₀ r₀ j) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ (D * (2 * M + 1)) * (C_con * conResVScale hn M_dir RB2 R_bdy hm D₀ r₀ j) :=
              mul_le_mul_of_nonneg_right hCardS (mul_nonneg hCcon (conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r₀ j).le)
          _ = _ := by ring
    exact hFplAux r hOpenLive (by cases r <;> exact hBdyLive)
  -- Step 2: Bound `|F_B2| ≤ m² * 500000 * C_w^M * n^{-0.37 ε₀} * conResVScale r j` via `card_conBase_band2Pair_le`!
  have hFB2Card : (F_B2.card : ℝ) ≤ ((m : ℝ) ^ 2) * (500000 * (max 64 C_stk1) ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) *
      conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
    let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun t => r.template.midPlaced t = true
    let Pairs := (r.freeOpenSlots ×ˢ r.freeOpenSlots).filter fun pr => pr.1.1 < pr.2.1
    have hSub : F_B2 ⊆ Pairs.biUnion fun pr => (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ bdyLineHeight (f pr.1, f pr.2) ≤ RB2 := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfP, i₁, hi₁, i₂, hi₂, hne, hB2⟩
      rcases Finset.mem_filter.mp hfP with ⟨hfG, hfPl, hfOp⟩
      have hActAll : ∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i) := fun i hi => by
        unfold IsSlotActiveAt
        by_cases hPl : ∃ t ∈ P_old, i = midSlot t
        · rw [if_pos hPl]; rcases hPl with ⟨t, ht, rfl⟩
          exact hfPl (midSlot t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by erw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp ht).2⟩)
        · rw [if_neg hPl]
          have hOpM : i ∈ r.freeOpenSlots := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (mem_filter_mp_any _ hi).2.1⟩
            unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
            · by_contra hT; push Not at hT
              have hEqT : r.template.midPlaced ⟨i.1 / 2, by have := i.2; omega⟩ = true := Bool.eq_true_of_not_eq_false hT
              exact hPl ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEqT⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
            · rfl
          exact hfOp i hOpM
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact Finset.mem_biUnion.mpr ⟨(i₁, i₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi₁, hi₂⟩, hlt⟩, Finset.mem_filter.mpr ⟨hfG, hActAll, hB2⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(i₂, i₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi₂, hi₁⟩, hgt⟩,
          Finset.mem_filter.mpr ⟨hfG, hActAll, by rwa [bdyLineHeight_symm]⟩⟩
    have hEach : ∀ pr ∈ Pairs, (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ bdyLineHeight (f pr.1, f pr.2) ≤ RB2).card : ℝ) ≤
        (500000 * (max 64 C_stk1) ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) *
          conResVScale hn M_dir RB2 R_bdy hm D₀ r j := fun pr hpr => by
      rcases Finset.mem_filter.mp hpr with ⟨hProd, hlt⟩
      rcases Finset.mem_product.mp hProd with ⟨h1, h2⟩
      have hFree : ∀ i ∈ r.freeOpenSlots, i ∈ conFreeSlots r ∅ ∧ ¬ (∃ t ∈ P_old, i = midSlot t) := fun i hi => by
        refine ⟨mem_filter_mpr_any _ ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, fun _ h => (Finset.notMem_empty _ h).elim⟩, ?_⟩
        rintro ⟨t, ht, rfl⟩; have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        erw [Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp ht).2] at hF; cases hF
      have hB := card_conBase_band2Pair_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyHi hCstk1
        hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy hMLo hMHi r (by cases r <;> exact hBdyLive) P_old pr.1 pr.2 hlt
        (hFree pr.1 h1).1 (hFree pr.2 h2).1 (hFree pr.1 h1).2 (hFree pr.2 h2).2
        (fun i hi hNP => by
          refine hOpenLive i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (mem_filter_mp_any _ hi).2.1⟩)
          unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
          · by_contra hT; push Not at hT
            exact hNP ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hT⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
          · rfl)
      have hSc0 := conRes_slotWtAt_prod_le_vScale (RB2 := RB2) (R_bdy := R_bdy) (k := j) hn hm r
      dsimp only at hB hSc0
      have hSc : conResGeoFloor r *
          (∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_old r.template.region i) ≤
          conResVScale hn M_dir RB2 R_bdy hm D₀ r j :=
        le_trans (le_of_eq (congrArg _ (Finset.prod_congr rfl fun i _ => by
          unfold slotWtAt; exact ite_congr_prop_any (by
            constructor <;> rintro ⟨t, ht, hEq⟩ <;> exact ⟨t, mem_filter_mpr_any _ (mem_filter_mp_any _ ht), hEq⟩)))) hSc0
      have hPreNN : 0 ≤ (500000 * (max 64 C_stk1) ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) := by positivity
      calc _ ≤ ((500000 * (max 64 C_stk1) ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0))) *
              (conResGeoFloor r * ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_old r.template.region i) :=
            hB.trans_eq (by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_left hSc hPreNN
    have hPairC : (Pairs.card : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h1 : Pairs.card ≤ (r.freeOpenSlots ×ˢ r.freeOpenSlots).card := Finset.card_filter_le _ _
      rw [Finset.card_product] at h1
      have hR : (Pairs.card : ℝ) ≤ (m : ℝ) * (m : ℝ) := by exact_mod_cast h1
      linarith [sq (m : ℝ)]
    have hU : (F_B2.card : ℝ) ≤ ∑ pr ∈ Pairs, (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ bdyLineHeight (f pr.1, f pr.2) ≤ RB2).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    calc (F_B2.card : ℝ)
        ≤ ∑ _pr ∈ Pairs, _ := le_trans hU (Finset.sum_le_sum hEach)
      _ = (Pairs.card : ℝ) * _ := (Finset.sum_const _).trans (nsmul_eq_mul _ _)
      _ ≤ ((m : ℝ) ^ 2) * _ := mul_le_mul_of_nonneg_right hPairC (mul_nonneg (by positivity) (conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r j).le)
      _ = _ := by ring
  -- Step 3: Per-`f` drift on `F_B3` via `fullThreeBandKernel_oneStep_openTuple_drift_gen`!
  let eOp : Fin m ≃ r.freeOpenSlots := r.freeOpenSlots.equivFin.symm
  let rVec : Fin m × PaperBand1DirIdx p.R0 → ℝ := fun ⟨t, d⟩ =>
    band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region (eOp t).1)).band1Band d)
  let σ_r : Fin m × PaperBand1DirIdx p.R0 → Bool := fun ⟨t, d⟩ => r.template.sig (eOp t).1 d
  -- Rewrite `conResRawCount r st` and `promoSum` as sums over `F_pl`!
  have hVRawEq : conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st = ∑ f ∈ F_pl, indF f st := by
    unfold conResRawCount band3PathCountRes
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun f hfG hfNot => ?_
    dsimp only [indF]; rw [if_neg]; intro hVal
    apply hfNot; refine Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, fun i hi => ?_⟩
    · have hNP := (r.not_isPinnedSlot_of_mem_placedSlots hi)
      exact hVal.1 i hNP (Finset.mem_filter.mp hi).2
    · exact (hVal.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1
  have hPromoEq : promoSum = ∑ f ∈ F_pl,
      ∑ t : Fin m, ∑ d : PaperBand1DirIdx p.R0,
        if σ_r (t, d) = true then
          rVec (t, d) * (if ∀ t' : Fin m, f (eOp t').1 ∈ st.openSet ∧ ∀ d', siteStateSig st (f (eOp t').1) d' = Function.update σ_r (t, d) false (t', d') then 1 else 0)
        else 0 := by
    dsimp only [promoSum]
    -- Rewrite each `conResRawCount (conResDemoteSig r i d) st` as a sum over `F_pl`!
    have hEach : ∀ i ∈ r.freeOpenSlots, ∀ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
        conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) st =
        ∑ f ∈ F_pl, if ∀ i' ∈ r.freeOpenSlots, ∀ d', siteStateSig st (f i') d' =
            (if i' = i then Function.update (r.template.sig i) d false d' else r.template.sig i' d') then (1 : ℝ) else 0 := by
      have hEachAux : ∀ (r₀ : ConResIdx n p.R0 M_dir m_micro D₀ M)
          (i : Fin (2 * r₀.pathLen + 1)), i ∈ r₀.freeOpenSlots →
          ∀ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r₀.template.sig i d = true),
          conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResDemoteSig r₀ i d) st =
          ∑ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₀).filter (fun f =>
            (∀ i ∈ r₀.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r₀.freeOpenSlots, f i ∈ st.openSet)),
            if ∀ i' ∈ r₀.freeOpenSlots, ∀ d', siteStateSig st (f i') d' =
              (if i' = i then Function.update (r₀.template.sig i) d false d' else r₀.template.sig i' d') then (1 : ℝ) else 0 := by
        intro r₀
        cases r₀
        case' tier0 v z T => let r₀ : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier0 v z T
        case' tier1 L₁ z T => let r₀ : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier1 L₁ z T
        case' tier2 L₁ L₂ T => let r₀ : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier2 L₁ L₂ T
        all_goals
          intro i hi d _
          unfold conResRawCount band3PathCountRes
          change ∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₀,
              (if IsBand3StateValidRes (conResDemoteSig r₀ i d).template (conResDemoteSig r₀ i d).isPinnedSlot st f then (1 : ℝ) else 0) = _
          have hSub : ∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₀,
                (if IsBand3StateValidRes (conResDemoteSig r₀ i d).template (conResDemoteSig r₀ i d).isPinnedSlot st f then (1 : ℝ) else 0) =
              ∑ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₀).filter (fun f =>
                (∀ i ∈ r₀.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r₀.freeOpenSlots, f i ∈ st.openSet)),
                if IsBand3StateValidRes (conResDemoteSig r₀ i d).template (conResDemoteSig r₀ i d).isPinnedSlot st f then (1 : ℝ) else 0 := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun f hfG hfNot => if_neg fun hVal => hfNot ?_
            refine Finset.mem_filter.mpr ⟨hfG, fun x hx => ?_, fun x hx => ?_⟩
            · exact hVal.1 x (r₀.not_isPinnedSlot_of_mem_placedSlots hx) (Finset.mem_filter.mp hx).2
            · exact (hVal.2 x (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2).1
          rw [hSub]; refine Finset.sum_congr rfl fun f hf => if_congr ?_ rfl rfl
          rcases Finset.mem_filter.mp hf with ⟨_, hfPl, hfOp⟩
          constructor
          · intro hVal i' hi' d'
            have hS : siteStateSig st (f i') d' = (conResDemoteSig r₀ i d).template.sig i' d' :=
              congrFun (hVal.2 i' (Finset.mem_filter.mp hi').2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi').1).2).2 d'
            rw [hS]; dsimp [conResDemoteSig, ConResIdx.withTemplate, ConResIdx.template, r₀]
            split_ifs with heq
            · rw [heq, Function.update_self]
            · rw [Function.update_of_ne heq]
          · intro hAll; constructor
            · intro x _ hPl; exact hfPl x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩)
            · intro x hNP hOp
              have hxM : x ∈ r₀.freeOpenSlots := mem_filter_mpr_any _ ⟨mem_filter_mpr_any _ ⟨Finset.mem_univ _, hOp⟩, hNP⟩
              refine ⟨hfOp x hxM, funext fun d' => ?_⟩
              rw [hAll x hxM d']; dsimp [conResDemoteSig, ConResIdx.withTemplate, ConResIdx.template, r₀]
              split_ifs with heq
              · rw [heq, Function.update_self]
              · rw [Function.update_of_ne heq]
      exact hEachAux r
    calc ∑ i ∈ r.freeOpenSlots, ∑ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
            band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
              conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) st
        = ∑ i ∈ r.freeOpenSlots, ∑ d : PaperBand1DirIdx p.R0,
            if r.template.sig i d = true then
              band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
                (∑ f ∈ F_pl, if ∀ i' ∈ r.freeOpenSlots, ∀ d', siteStateSig st (f i') d' =
                  (if i' = i then Function.update (r.template.sig i) d false d' else r.template.sig i' d') then (1 : ℝ) else 0)
            else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ => ?_
          split_ifs with hd
          · rw [hEach i hi d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)]
          · rfl
      _ = ∑ t : Fin m, ∑ d : PaperBand1DirIdx p.R0, ∑ f ∈ F_pl,
            if σ_r (t, d) = true then
              rVec (t, d) * (if ∀ t' : Fin m, f (eOp t').1 ∈ st.openSet ∧ ∀ d', siteStateSig st (f (eOp t').1) d' = Function.update σ_r (t, d) false (t', d') then 1 else 0)
            else 0 := by
          rw [← Finset.sum_coe_sort, ← Equiv.sum_comp eOp]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun d _ => ?_
          dsimp only [σ_r, rVec]; split_ifs with hd
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f hf => ?_
            congr 1; refine if_congr ?_ rfl rfl
            have hfOp := (Finset.mem_filter.mp hf).2.2
            constructor
            · intro h t'; refine ⟨hfOp (eOp t').1 (eOp t').2, fun d' => ?_⟩
              rw [h (eOp t').1 (eOp t').2 d']
              by_cases ht : t' = t
              · subst ht; rw [if_pos rfl]
                by_cases hdd : d' = d
                · subst hdd; rw [Function.update_self, Function.update_self]
                · rw [Function.update_of_ne hdd, Function.update_of_ne (fun heq => hdd (congrArg Prod.snd heq))]
              · rw [if_neg (fun heq => ht (eOp.injective (Subtype.ext heq))),
                    Function.update_of_ne (fun heq => ht (congrArg Prod.fst heq))]
            · intro h i' hi' d'
              have hEq := (h (eOp.symm ⟨i', hi'⟩)).2 d'
              have hE : (eOp (eOp.symm ⟨i', hi'⟩)).1 = i' := congrArg Subtype.val (eOp.apply_symm_apply ⟨i', hi'⟩)
              rw [hE] at hEq; rw [hEq]
              by_cases hiEq : i' = (eOp t).1
              · subst hiEq; rw [if_pos rfl]
                have htEq : eOp.symm ⟨(eOp t).1, hi'⟩ = t := by
                  have : (⟨(eOp t).1, hi'⟩ : r.freeOpenSlots) = eOp t := Subtype.ext rfl
                  rw [this, eOp.symm_apply_apply]
                rw [htEq]
                by_cases hdd : d' = d
                · subst hdd; rw [Function.update_self, Function.update_self]
                · rw [Function.update_of_ne hdd, Function.update_of_ne (fun heq => hdd (congrArg Prod.snd heq))]
              · rw [if_neg hiEq, Function.update_of_ne (fun heq => hiEq (hE.symm.trans (congrArg (fun q : Fin m × PaperBand1DirIdx p.R0 => (eOp q.1).1) heq)))]; dsimp only [σ_r]; rw [hE]
          · rw [Finset.sum_const_zero]
      _ = _ := (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  -- Apply linearity of `condExp` and split into `F_B3` + `F_B2`!
  have hCondLin : μ.condExp ℱ j (fun ω' => ∑ f ∈ F_pl, (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω =
      ∑ f ∈ F_pl, μ.condExp ℱ j (fun ω' => indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st) ω :=
    condExp_finset_sum_drift μ ℱ j F_pl (fun f ω' => indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st) ω
  rw [hCondLin, hVRawEq, hPromoEq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      hUnion23, Finset.sum_union hDisj23]
  -- Bound `F_B3` sum via `fullThreeBandKernel_oneStep_openTuple_drift_gen` + `concretePaperSpecFull_siteHaz_eq_barAlpha_add_deltaB3`!
  have hB3Term : ∀ f ∈ F_B3,
      |μ.condExp ℱ j (fun ω' => indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st) ω -
        (-conResHExit hn M_dir RB2 r j * indF f st +
         ∑ t : Fin m, ∑ d : PaperBand1DirIdx p.R0,
           if σ_r (t, d) = true then
             rVec (t, d) * (if ∀ t' : Fin m, f (eOp t').1 ∈ st.openSet ∧ ∀ d', siteStateSig st (f (eOp t').1) d' = Function.update σ_r (t, d) false (t', d') then 1 else 0)
           else 0)| ≤
      (m : ℝ) * δ_B3_max * indF f st + ((m : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm : ℝ) ^ 3) * pairCap) := fun f hf3 => by
    rcases Finset.mem_filter.mp hf3 with ⟨hfPl, hfB3⟩
    rcases Finset.mem_filter.mp hfPl with ⟨hfGeo, hfPlAct, hfOpAct⟩
    rcases (Finset.mem_filter.mp hfGeo).2 with ⟨hInjF, _, hRegF, _, _, _⟩
    let u : Fin m → Fin n × Fin n := fun t => f (eOp t).1
    let indT : FullProcessState n (PaperBand1LineIdx n p.R0) → (Fin m × PaperBand1DirIdx p.R0 → Bool) → ℝ :=
      fun s τ => if ∀ t : Fin m, u t ∈ s.openSet ∧ ∀ d, siteStateSig s (u t) d = τ (t, d) then 1 else 0
    have huInj : Function.Injective u := fun t₁ t₂ hEq => eOp.injective (Subtype.ext (hInjF hEq))
    have huOpen : ∀ t : Fin m, u t ∈ st.openSet := fun t => hfOpAct (eOp t).1 (eOp t).2
    have huB3 : ∀ t₁ t₂ : Fin m, t₁ ≠ t₂ →
        RB2 < rInfVec (primVec (((u t₂).1.1 : ℤ) - ((u t₁).1.1 : ℤ), ((u t₂).2.1 : ℤ) - ((u t₁).2.1 : ℤ))) :=
      fun t₁ t₂ hne => hfB3 (eOp t₁).1 (eOp t₁).2 (eOp t₂).1 (eOp t₂).2 (fun h => hne (eOp.injective (Subtype.ext h)))
    have hRateEq : ∀ id : Fin m × PaperBand1DirIdx p.R0, spec.targetRate j (band1LineOfPtDir id.2 (u id.1)) = rVec id := fun ⟨t, d⟩ => by
      have hNP := (Finset.mem_filter.mp (eOp t).2).2
      have hCell : u t ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r.template.region (eOp t).1)) :=
        band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hRegF (eOp t).1 hNP)
      exact concretePaperSpecFull_targetRate_on_cell hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j _ hCell d
    have hIndEq : ∀ s : FullProcessState n (PaperBand1LineIdx n p.R0),
        (∀ i ∈ r.template.placedSlots, f i ∈ s.placed) → indF f s = indT s σ_r := fun s hsPl => by
      dsimp only [indF, indT]; refine if_congr ?_ rfl rfl; constructor
      · intro hV t; have hNP := (Finset.mem_filter.mp (eOp t).2).2
        have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp (eOp t).2).1).2
        have h2 := hV.2 (eOp t).1 hNP hO; exact ⟨h2.1, fun d => congrFun h2.2 d⟩
      · intro hT; refine ⟨fun i hNP hPl => hsPl i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩), fun i hNP hOp => ?_⟩
        have hiM : i ∈ r.freeOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOp⟩, hNP⟩
        have h2 := hT (eOp.symm ⟨i, hiM⟩)
        have hE : u (eOp.symm ⟨i, hiM⟩) = f i := congrArg f (congrArg Subtype.val (eOp.apply_symm_apply ⟨i, hiM⟩))
        rw [hE] at h2; refine ⟨h2.1, funext fun d => ?_⟩
        rw [h2.2 d]; dsimp only [σ_r]; congr 1; exact congrArg Subtype.val (eOp.apply_symm_apply ⟨i, hiM⟩)
    have hCondEq : μ.condExp ℱ j (fun ω' => indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st) ω =
        μ.condExp ℱ j (fun ω' => indT (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) σ_r - indT st σ_r) ω := by
      have hSubC : μ.condExp ℱ j (fun ω' => (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st) -
          (indT (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) σ_r - indT st σ_r)) ω =
        μ.condExp ℱ j (fun ω' => indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st) ω -
        μ.condExp ℱ j (fun ω' => indT (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) σ_r - indT st σ_r) ω := by
        have hA := μ.condExp_add ℱ j (fun ω' => indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)
          (fun ω' => (-1 : ℝ) * (indT (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) σ_r - indT st σ_r)) ω
        rw [μ.condExp_const_mul] at hA
        have hFun : (fun (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) =>
            (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st) -
            (indT (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) σ_r - indT st σ_r)) =
            (fun (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) =>
            (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st) +
            (-1 : ℝ) * (indT (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) σ_r - indT st σ_r)) := funext fun _ => by ring
        rw [hFun, hA]; ring
      rw [← sub_eq_zero, ← hSubC]
      refine condExp_zero_of_fiber_zero μ ℱ j _ ω fun ω' hH hPos' => ?_
      have hSubPl := step_placed_subset_of_fiber_pos spec hj ω ω' hH hPos'
      rw [hIndEq _ (fun i hi => hSubPl (hfPlAct i hi)), hIndEq st hfPlAct, sub_self]
    have hSingle := fullThreeBandKernel_oneStep_openTuple_drift_gen (m := m) hR0RB2 hj spec
      (fun _ => rfl) rfl u huInj huB3 rVec hRateEq ω hProb hNotAb hNonempty huOpen
      (fun t d => band23KillerSet_inter_band1Line_subset_singleton hn p.R0 M_dir RB2 hR0RB2 p.C0 p.uMax p.eta1 st
        hInv1 hInvSt (band1LineOfPtDir d (u t)) (huOpen t) (mem_latticeLinePts_band1LineOfPtDir d (u t)))
      hSlackAll hQPos hColNN hM4NN hMconeNN hR1NN hHslNN hPthinNN hQGe
      (fun t₁ t₂ hne => hColHit (u t₁) (u t₂) (huOpen t₁) (huOpen t₂) (fun h => hne (huInj h)) (huB3 t₁ t₂ hne))
      (fun t₁ t₂ hne => hM4 (u t₁) (u t₂) (huOpen t₁) (huOpen t₂) (fun h => hne (huInj h)))
      (fun t₁ t₂ hne d => hCone (u t₁) (u t₂) (huOpen t₁) (huOpen t₂) (fun h => hne (huInj h)) (huB3 t₁ t₂ hne) d)
      (fun t d => hR1Le _) (fun t => ⟨(hSlAll (u t) (huOpen t)).2.2.1, (hSlAll (u t) (huOpen t)).2.2.2⟩) σ_r
    -- Rewrite `metzlerOp rVec (indT st) σ_r - indT st σ_r - indT st σ_r * ∑ haz` using `concretePaperSpecFull_siteHaz_eq_barAlpha_add_deltaB3`!
    have hMetzEq : (metzlerOp rVec (indT st) σ_r - indT st σ_r) -
        indT st σ_r * ∑ t : Fin m, (band2DelProb spec j st (u t) + band3DelProb spec j st (u t) + pThinOfState spec j st (u t)) =
        (-conResHExit hn M_dir RB2 r j * indF f st +
          ∑ t : Fin m, ∑ d : PaperBand1DirIdx p.R0,
            if σ_r (t, d) = true then rVec (t, d) * indT st (Function.update σ_r (t, d) false) else 0) -
        indF f st * ∑ t : Fin m, (band3DelProb spec j st (u t) -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (u t) * (Real.log (n : ℝ) / (n : ℝ))) := by
      rw [hIndEq st hfPlAct]
      have hHazSum : ∑ t : Fin m, (band2DelProb spec j st (u t) + band3DelProb spec j st (u t) + pThinOfState spec j st (u t)) =
          (∑ t : Fin m, (spec.hLowMax j + concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (band3RegionResCell (r.template.region (eOp t).1)) * (Real.log (n : ℝ) / (n : ℝ)))) +
          ∑ t : Fin m, (band3DelProb spec j st (u t) -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (u t) * (Real.log (n : ℝ) / (n : ℝ))) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ => ?_
        have hCell : u t ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r.template.region (eOp t).1)) :=
          band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hRegF (eOp t).1 (Finset.mem_filter.mp (eOp t).2).2)
        have hLiveT := hOpenLive (eOp t).1 (eOp t).2
        have hPtLive : u t ∈ spec.livePts j := mem_livePts_of_live_le_exitTick hn p.C0 p.uMax p.eta1 hLiveT.1 hLiveT.2 hCell
        exact concretePaperSpecFull_siteHaz_eq_barAlpha_add_deltaB3 hn j st _ (huOpen t) hCell hPtLive
          (hSlAll (u t) (huOpen t)).1 (hSlAll (u t) (huOpen t)).2.1
      have hHExitSum : conResHExit hn M_dir RB2 r j =
          (∑ t : Fin m, (spec.hLowMax j + concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (band3RegionResCell (r.template.region (eOp t).1)) * (Real.log (n : ℝ) / (n : ℝ)))) +
          ∑ id : Fin m × PaperBand1DirIdx p.R0, rVec id := by
        unfold conResHExit; rw [← Finset.sum_coe_sort, ← Equiv.sum_comp eOp, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
        rfl
      unfold metzlerOp
      have hM2 : (∑ id : Fin m × PaperBand1DirIdx p.R0,
          if σ_r id = true then rVec id * indT st (Function.update σ_r id false) else 0) =
          ∑ t : Fin m, ∑ d : PaperBand1DirIdx p.R0,
            if σ_r (t, d) = true then rVec (t, d) * indT st (Function.update σ_r (t, d) false) else 0 :=
        Fintype.sum_prod_type _
      rw [hM2, hHazSum, hHExitSum]; ring
    have hDeltaB3 : |indF f st * ∑ t : Fin m, (band3DelProb spec j st (u t) -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (u t) * (Real.log (n : ℝ) / (n : ℝ)))| ≤
        (m : ℝ) * δ_B3_max * indF f st := by
      have hIndNN : 0 ≤ indF f st := by dsimp only [indF]; split_ifs <;> norm_num
      rw [abs_mul, abs_of_nonneg hIndNN]
      have hS : |∑ t : Fin m, (band3DelProb spec j st (u t) -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (u t) * (Real.log (n : ℝ) / (n : ℝ)))| ≤
          (m : ℝ) * δ_B3_max := by
        calc |∑ t : Fin m, (band3DelProb spec j st (u t) -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (u t) * (Real.log (n : ℝ) / (n : ℝ)))|
            ≤ ∑ t : Fin m, |band3DelProb spec j st (u t) -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (u t) * (Real.log (n : ℝ) / (n : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t : Fin m, δ_B3_max := Finset.sum_le_sum fun t _ => hB3Pt (u t) (huOpen t)
          _ = (m : ℝ) * δ_B3_max := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc indF f st * |∑ t : Fin m, (band3DelProb spec j st (u t) -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (u t) * (Real.log (n : ℝ) / (n : ℝ)))|
          ≤ indF f st * ((m : ℝ) * δ_B3_max) := mul_le_mul_of_nonneg_left hS hIndNN
        _ = (m : ℝ) * δ_B3_max * indF f st := by ring
    rw [hCondEq]
    have hTri : |μ.condExp ℱ j (fun ω' => indT (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) σ_r - indT st σ_r) ω -
          (-conResHExit hn M_dir RB2 r j * indF f st + ∑ t : Fin m, ∑ d : PaperBand1DirIdx p.R0,
            if σ_r (t, d) = true then rVec (t, d) * indT st (Function.update σ_r (t, d) false) else 0)| ≤
        |μ.condExp ℱ j (fun ω' => indT (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) σ_r - indT st σ_r) ω -
          ((metzlerOp rVec (indT st) σ_r - indT st σ_r) -
            indT st σ_r * ∑ t : Fin m, (band2DelProb spec j st (u t) + band3DelProb spec j st (u t) + pThinOfState spec j st (u t)))| +
        |indF f st * ∑ t : Fin m, (band3DelProb spec j st (u t) -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (u t) * (Real.log (n : ℝ) / (n : ℝ)))| := by
      rw [hMetzEq]
      have hId : ∀ a b c : ℝ, a - b = (a - (b - c)) - c := fun a b c => by ring
      rw [hId]; exact abs_sub _ _
    dsimp only at hSingle; dsimp only [Dm, pairCap] at hSingle ⊢
    linarith [hTri, hSingle, hDeltaB3]
  have hHE0 : 0 ≤ conResHExit hn M_dir RB2 r j := by
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
    unfold conResHExit
    refine Finset.sum_nonneg fun i _ => add_nonneg (add_nonneg ?_ ?_) (Finset.sum_nonneg fun d _ => band1BlockTargetRate_nonneg _ _ _ _ _)
    · unfold concreteHLowMax
      have := certScheduleBaseActual.C0_pos; have := certScheduleBaseActual.huMax_ge1; have := certScheduleBaseActual.eta1_pos
      positivity
    · exact mul_nonneg (concreteAlphaDiscDerivBarGen_nonneg _ _ _ _ _ _ _ _ _ _) (by positivity)
  -- Bound `F_B2` sum via `oneStep_openTuple_abs_change_le`!
  have hB2Term : ∀ f ∈ F_B2,
      |μ.condExp ℱ j (fun ω' => indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st) ω -
        (-conResHExit hn M_dir RB2 r j * indF f st +
         ∑ t : Fin m, ∑ d : PaperBand1DirIdx p.R0,
           if σ_r (t, d) = true then
             rVec (t, d) * (if ∀ t' : Fin m, f (eOp t').1 ∈ st.openSet ∧ ∀ d', siteStateSig st (f (eOp t').1) d' = Function.update σ_r (t, d) false (t', d') then 1 else 0)
           else 0)| ≤
      (m : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + conResHExit hn M_dir RB2 r j + (m : ℝ) * (D : ℝ) * R1_max := fun f hf2 => by
    rcases Finset.mem_filter.mp hf2 with ⟨hfPl, _⟩
    rcases Finset.mem_filter.mp hfPl with ⟨hfGeo, hfPlAct, hfOpAct⟩
    have hRegF := (Finset.mem_filter.mp hfGeo).2.2.2.1
    let u : Fin m → Fin n × Fin n := fun t => f (eOp t).1
    let indT : FullProcessState n (PaperBand1LineIdx n p.R0) → ℝ :=
      fun s => if ∀ t : Fin m, u t ∈ s.openSet ∧ ∀ d, siteStateSig s (u t) d = σ_r (t, d) then 1 else 0
    have hIndEq : ∀ s : FullProcessState n (PaperBand1LineIdx n p.R0),
        (∀ i ∈ r.template.placedSlots, f i ∈ s.placed) → indF f s = indT s := fun s hsPl => by
      dsimp only [indF, indT]; refine if_congr ?_ rfl rfl; constructor
      · intro hV t; have h2 := hV.2 (eOp t).1 (Finset.mem_filter.mp (eOp t).2).2 (Finset.mem_filter.mp (Finset.mem_filter.mp (eOp t).2).1).2
        exact ⟨h2.1, fun d => congrFun h2.2 d⟩
      · intro hT; refine ⟨fun i _ hPl => hsPl i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩), fun i hNP hOp => ?_⟩
        have hiM : i ∈ r.freeOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOp⟩, hNP⟩
        have h2 := hT (eOp.symm ⟨i, hiM⟩)
        have hE : u (eOp.symm ⟨i, hiM⟩) = f i := congrArg f (congrArg Subtype.val (eOp.apply_symm_apply ⟨i, hiM⟩))
        rw [hE] at h2; refine ⟨h2.1, funext fun d => ?_⟩
        rw [h2.2 d]; dsimp only [σ_r]; congr 1; exact congrArg Subtype.val (eOp.apply_symm_apply ⟨i, hiM⟩)
    have hCondEq : μ.condExp ℱ j (fun ω' => indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st) ω =
        μ.condExp ℱ j (fun ω' => indT (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indT st) ω := by
      have hSubC : μ.condExp ℱ j (fun ω' => (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st) -
          (indT (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indT st)) ω =
        μ.condExp ℱ j (fun ω' => indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st) ω -
        μ.condExp ℱ j (fun ω' => indT (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indT st) ω := by
        have hA := μ.condExp_add ℱ j (fun ω' => indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)
          (fun ω' => (-1 : ℝ) * (indT (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indT st)) ω
        rw [μ.condExp_const_mul] at hA
        have hFun : (fun (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) =>
            (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st) -
            (indT (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indT st)) =
            (fun (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) =>
            (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st) +
            (-1 : ℝ) * (indT (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indT st)) := funext fun _ => by ring
        rw [hFun, hA]; ring
      rw [← sub_eq_zero, ← hSubC]
      refine condExp_zero_of_fiber_zero μ ℱ j _ ω fun ω' hH hPos' => ?_
      rw [hIndEq _ (fun i hi => step_placed_subset_of_fiber_pos spec hj ω ω' hH hPos' (hfPlAct i hi)), hIndEq st hfPlAct, sub_self]
    have hAbsC := oneStep_openTuple_abs_change_le hj spec (fun _ => rfl) (fun _ _ _ h => h.2.2.2.1) u ω hProb hNotAb hNonempty
      (fun t => hfOpAct (eOp t).1 (eOp t).2) hSlackAll (fun t d => hR1Le _)
      (fun t => ⟨(hSlAll (u t) (hfOpAct (eOp t).1 (eOp t).2)).2.2.1, (hSlAll (u t) (hfOpAct (eOp t).1 (eOp t).2)).2.2.2⟩) σ_r
    dsimp only at hAbsC
    have hExitB : |-conResHExit hn M_dir RB2 r j * indF f st| ≤ conResHExit hn M_dir RB2 r j := by
      rw [abs_mul, abs_neg, abs_of_nonneg hHE0]
      have hI1 : |indF f st| ≤ 1 := by dsimp [indF]; split_ifs <;> norm_num
      nlinarith
    have hProB : |∑ t : Fin m, ∑ d : PaperBand1DirIdx p.R0,
          if σ_r (t, d) = true then rVec (t, d) * (if ∀ t' : Fin m, f (eOp t').1 ∈ st.openSet ∧ ∀ d', siteStateSig st (f (eOp t').1) d' = Function.update σ_r (t, d) false (t', d') then 1 else 0) else 0| ≤
        (m : ℝ) * (D : ℝ) * R1_max := by
      have hTerm : ∀ t : Fin m, ∀ d : PaperBand1DirIdx p.R0,
          |if σ_r (t, d) = true then rVec (t, d) * (if ∀ t' : Fin m, f (eOp t').1 ∈ st.openSet ∧ ∀ d', siteStateSig st (f (eOp t').1) d' = Function.update σ_r (t, d) false (t', d') then 1 else 0) else 0| ≤ R1_max := fun t d => by
        have hCell : u t ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r.template.region (eOp t).1)) :=
          band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hRegF (eOp t).1 (Finset.mem_filter.mp (eOp t).2).2)
        have hEqR : rVec (t, d) = spec.targetRate j (band1LineOfPtDir d (u t)) :=
          (concretePaperSpecFull_targetRate_on_cell hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j _ hCell d).symm
        have hR0 : 0 ≤ rVec (t, d) := band1BlockTargetRate_nonneg _ _ _ _ _
        have hRLe : rVec (t, d) ≤ R1_max := hEqR ▸ hR1Le _
        split_ifs <;> simp [abs_of_nonneg hR0, hRLe, hR1NN]
      calc |∑ t : Fin m, ∑ d : PaperBand1DirIdx p.R0,
              if σ_r (t, d) = true then rVec (t, d) * (if ∀ t' : Fin m, f (eOp t').1 ∈ st.openSet ∧ ∀ d', siteStateSig st (f (eOp t').1) d' = Function.update σ_r (t, d) false (t', d') then 1 else 0) else 0|
          ≤ ∑ t : Fin m, |∑ d : PaperBand1DirIdx p.R0,
              if σ_r (t, d) = true then rVec (t, d) * (if ∀ t' : Fin m, f (eOp t').1 ∈ st.openSet ∧ ∀ d', siteStateSig st (f (eOp t').1) d' = Function.update σ_r (t, d) false (t', d') then 1 else 0) else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin m, ∑ d : PaperBand1DirIdx p.R0,
              |if σ_r (t, d) = true then rVec (t, d) * (if ∀ t' : Fin m, f (eOp t').1 ∈ st.openSet ∧ ∀ d', siteStateSig st (f (eOp t').1) d' = Function.update σ_r (t, d) false (t', d') then 1 else 0) else 0| := Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t : Fin m, ∑ _d : PaperBand1DirIdx p.R0, R1_max := Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun d _ => hTerm t d
        _ = (m : ℝ) * (D : ℝ) * R1_max := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [D]; ring
    rw [hCondEq]
    have hT1 := abs_sub (μ.condExp ℱ j (fun ω' => indT (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indT st) ω)
      (-conResHExit hn M_dir RB2 r j * indF f st + ∑ t : Fin m, ∑ d : PaperBand1DirIdx p.R0,
        if σ_r (t, d) = true then rVec (t, d) * (if ∀ t' : Fin m, f (eOp t').1 ∈ st.openSet ∧ ∀ d', siteStateSig st (f (eOp t').1) d' = Function.update σ_r (t, d) false (t', d') then 1 else 0) else 0)
    have hT2 := abs_add_le (-conResHExit hn M_dir RB2 r j * indF f st)
      (∑ t : Fin m, ∑ d : PaperBand1DirIdx p.R0,
        if σ_r (t, d) = true then rVec (t, d) * (if ∀ t' : Fin m, f (eOp t').1 ∈ st.openSet ∧ ∀ d', siteStateSig st (f (eOp t').1) d' = Function.update σ_r (t, d) false (t', d') then 1 else 0) else 0)
    linarith
  -- Combine `F_B3` + `F_B2` sums!
  let termF : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → ℝ := fun f =>
    μ.condExp ℱ j (fun ω' => indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st) ω -
      (-conResHExit hn M_dir RB2 r j * indF f st +
       ∑ t : Fin m, ∑ d : PaperBand1DirIdx p.R0,
         if σ_r (t, d) = true then
           rVec (t, d) * (if ∀ t' : Fin m, f (eOp t').1 ∈ st.openSet ∧ ∀ d', siteStateSig st (f (eOp t').1) d' = Function.update σ_r (t, d) false (t', d') then 1 else 0)
         else 0)
  have hTri := abs_add_le (∑ f ∈ F_B3, termF f) (∑ f ∈ F_B2, termF f)
  have hSumB3 : |∑ f ∈ F_B3, termF f| ≤
      (m : ℝ) * δ_B3_max * conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st +
      ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * conResVScale hn M_dir RB2 R_bdy hm D₀ r j) *
        ((m : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm : ℝ) ^ 3) * pairCap) := by
    have hIndSub : ∑ f ∈ F_B3, indF f st ≤ conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st := by
      rw [hVRawEq]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by dsimp [indF]; split_ifs <;> norm_num
    have hF3Le : (F_B3.card : ℝ) ≤ (F_pl.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    have hErrNN : 0 ≤ (m : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm : ℝ) ^ 3) * pairCap := by
      have hPNN : 0 ≤ pairCap := add_nonneg (add_nonneg hColNN (div_nonneg (by linarith [hM4NN, hMconeNN]) hQPos.le))
        (mul_nonneg (by norm_num) (sq_nonneg _))
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hHslNN hPthinNN))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)) hPNN)
    calc |∑ f ∈ F_B3, termF f| ≤ ∑ f ∈ F_B3, |termF f| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ f ∈ F_B3, ((m : ℝ) * δ_B3_max * indF f st + ((m : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm : ℝ) ^ 3) * pairCap)) :=
          Finset.sum_le_sum hB3Term
      _ = (m : ℝ) * δ_B3_max * (∑ f ∈ F_B3, indF f st) + (F_B3.card : ℝ) * ((m : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm : ℝ) ^ 3) * pairCap) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hIndSub (mul_nonneg (Nat.cast_nonneg _) hδB3NN))
          (mul_le_mul_of_nonneg_right (le_trans hF3Le hFplCard) hErrNN)
  have hSumB2 : |∑ f ∈ F_B2, termF f| ≤
      (((m : ℝ) ^ 2) * (500000 * (max 64 C_stk1) ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) *
        conResVScale hn M_dir RB2 R_bdy hm D₀ r j) *
      ((m : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + conResHExit hn M_dir RB2 r j + (m : ℝ) * (D : ℝ) * R1_max) := by
    have hErrNN : 0 ≤ (m : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + conResHExit hn M_dir RB2 r j + (m : ℝ) * (D : ℝ) * R1_max :=
      add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hR1NN) hHslNN) hPthinNN)) hHE0)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hR1NN)
    calc |∑ f ∈ F_B2, termF f| ≤ ∑ f ∈ F_B2, |termF f| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _f ∈ F_B2, _ := Finset.sum_le_sum hB2Term
      _ = (F_B2.card : ℝ) * _ := (Finset.sum_const _).trans (nsmul_eq_mul _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hFB2Card hErrNN
  rw [hVRawEq, hUnion23] at hSumB3
  exact le_trans hTri (add_le_add hSumB3 hSumB2)

/-! #### 4d. Creation One-Step Markov Drift (`conRes_oneStep_create_drift_upper`, `_lower`) -/


end NoThreeInLine.Closure
