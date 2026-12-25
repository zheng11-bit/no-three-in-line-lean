import NoThreeInLine.Closure.ConcreteConSeqLoCore
import NoThreeInLine.Closure.ConcreteConSeqLateGrid

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] ConResIdx.pathLen

private lemma alg_rb2_binv (e1 r l e2 : ℝ) :
    8 * e1 * (r * l * e2) = 8 * r * l * (e1 * e2) := by ring
private lemma alg_low_binv {a b r l e c : ℝ}
    (h : (r * l) * (a * b * e) ≤ (r * l) * c) :
    a * b * (r * l * e) ≤ r * l * c :=
  (le_of_eq (by ring)).trans (h.trans_eq (by ring))
private lemma alg_coll_binv {a b r l e c : ℝ}
    (h : (r * l) * (a * b * e) ≤ (r * l) * c) :
    a * (b * (r * l * e)) ≤ r * l * c :=
  (le_of_eq (by ring)).trans (h.trans_eq (by ring))
private lemma alg_sav64_1 (a c l1 l2 e s : ℝ) :
    64 * (a * c * l1 * e * (l2 / s)) = (64 * a * c / s * (l1 * l2)) * e := by ring
private lemma alg_sav64_2 (a c l1 e l2 s g : ℝ) :
    a * (c * l1 * e * ((l2 / s) * g)) = (a * c * l1 * e * (l2 / s)) * g := by ring
private lemma alg_sav_chain {A X Y R L E V C : ℝ}
    (h1 : A * (X * Y) * V ≤ A * (R * L * E) * V)
    (h2 : A * R * L * E * V ≤ C * L * E * V) :
    A * X * Y * V ≤ C * L * E * V :=
  (le_of_eq (by ring)).trans ((h1.trans_eq (by ring)).trans h2)
private lemma alg_sav_div_chain {A B X Y R L E V C : ℝ}
    (h1 : A * (B * X * Y) * V ≤ A * (R * L * E) * V)
    (h2 : A * R * L * E * V ≤ C * L * E * V) :
    A * X * Y * V * B ≤ C * L * E * V :=
  (le_of_eq (by ring)).trans ((h1.trans_eq (by ring)).trans h2)
private lemma alg_sav_div2_chain {A B X R L E V C : ℝ}
    (h1 : A * (B * X) * V ≤ A * (R * L * E) * V)
    (h2 : A * R * L * E * V ≤ C * L * E * V) :
    A * X * V * B ≤ C * L * E * V :=
  (le_of_eq (by ring)).trans ((h1.trans_eq (by ring)).trans h2)
private lemma alg_kv_prod (e l c g l7 eps : ℝ) :
    (e * ((l / c) * g)) * (e * l7 * eps * ((l / c) * g)) =
      (e / c) ^ 2 * (l7 * l ^ 2) * eps * g ^ 2 := by ring
private lemma alg_coll_eq (a b c d e : ℝ) :
    (a * (b / c) * d) * e = (a * b) * ((1 / c) * d) * e := by ring
private lemma alg_par_div (p a l c : ℝ) :
    p / a * (l / c) = (p / c * l) / a := by ring
private lemma alg_par_dist (a b c g : ℝ) :
    (a + b) * (c * g) = (a * c + b * c) * g := by ring
private lemma alg_base_vs {b p t q r : ℝ} (h : t * (b * p * q) ≤ r) :
    b * p * (t * q) ≤ r := (le_of_eq (by ring)).trans h
private lemma alg_fac_eq (ka inv pr kb pb : ℝ) :
    (ka * (inv * pr)) * (kb * pb) = (ka * kb) * inv * (pr * pb) := by ring
private lemma alg_main_eq (b k inv pf : ℝ) :
    b * (k * inv * pf) = k * (b * inv) * pf := by ring
private lemma alg_v_eq (k t vs pf : ℝ) :
    k * (t * vs) * pf = (t * k) * (pf * vs) := by ring
private lemma alg_c1_div (c d l s : ℝ) : c * (1 / d) * (l / s) = (c / s * l) / d := by ring
private lemma alg_c1_64 (c s l : ℝ) : 64 * (c / s * l) = 64 * c / s * l := by ring
private lemma alg_kv_coef (kv a l1 d b l2 : ℝ) :
    kv * (a * l1 / d) * (b * l2) = (kv * b * a * (l1 * l2)) / d := by ring
private lemma alg_kv_g (kv a l1 e g b l2 : ℝ) :
    kv * (a * l1 * e * g) * (b * l2) = (kv * (a * l1 * e) * (b * l2)) * g := by ring
private lemma alg_lin_div (m q d l s : ℝ) :
    (8 * m * (10 * (1 / d)) + 4 * (q * (1 / d))) * (l / s) = ((80 * m + 4 * q) / s * l) / d := by ring
private lemma alg_p2_div (a d l s : ℝ) :
    a * (10 * (1 / d)) * (l / s) = (a * 10 / s * l) / d := by ring
private lemma alg_p2_64 (a s l : ℝ) :
    64 * (a * 10 / s * l) = 64 * a * 10 / s * l := by ring
private lemma alg_diag_eq (m p2 kf bp invn binv v : ℝ) :
    (m * p2 * kf * bp * invn * binv) * v = m * ((p2 * kf * bp) * (invn * binv) * v) := by ring
private lemma alg_mul_swap (p m s : ℝ) : p * (m * s) = m * p * s := by ring

set_option maxHeartbeats 16000000 in
/-- Shared 9-polynomial compiler + bounder + microscopic lower sandwich for `conRes_late_lo_discharge`
    (`M = p.Mstk`), parameterized by `(m_l1, s1Slot, s1Dir, Base_good)` to handle BOTH `k₀ = 0` and `k₀ > 0`! -/
private theorem conRes_late_lo_build9
    {n M_dir RB2 R_bdy m_micro D₀ M k₀ k m₁ m_l1 : ℕ}
    (hn100 : 100 ≤ n) (hn : 0 < n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2Pos : 1 ≤ RB2) (hRB2LeRbdy : RB2 ≤ R_bdy) (hRbdyLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB219 : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRB2Graz : (RB2 : ℝ) ≤ (n : ℝ) ^ ((9999 / 100000 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hLogRB2 : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (hk0Lt : k₀ < k) (hkLeN : k ≤ Nat.floor (certMass * (n : ℝ))) (hm1Eq : m₁ = k - k₀)
    (hBetaCap : ∀ (d : PaperBand1DirIdx certScheduleBaseActual.R0) (b : ℤ),
      band1CumLoadStep M_dir n k₀ d.1 b ≤ 2 - 0.45 * certEpsDir)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) (Nat.floor (certMass * (n : ℝ))))
    (pref₀ : Fin (k₀ + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hInit0 : k₀ = 0 → pref₀ (Fin.last k₀) = initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hInv0 : StateInvariant k₀ (pref₀ (Fin.last k₀)).toProcessState)
    (hDisj0 : Disjoint (pref₀ (Fin.last k₀)).openSet (pref₀ (Fin.last k₀)).placed)
    (hInv1_0 : FullBand1Invariant (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) (pref₀ (Fin.last k₀)))
    (hNotB1_0 : ¬ ruleGloBand1LineOpenTrack hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 ⟨k₀, Nat.lt_succ_of_le (le_trans hk0Lt.le hkLeN)⟩ pref₀)
    (hNotHaz0 : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 ⟨k₀, Nat.lt_succ_of_le (le_trans hk0Lt.le hkLeN)⟩ pref₀)
    (hNotSubst0 : ¬ ruleExtBand2SubstOpen hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 ⟨k₀, Nat.lt_succ_of_le (le_trans hk0Lt.le hkLeN)⟩ pref₀)
    (hNotGraz0 : ¬ ruleExtBand2CornerGrazing hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 ⟨k₀, Nat.lt_succ_of_le (le_trans hk0Lt.le hkLeN)⟩ pref₀)
    (hHS0 : HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k₀ (pref₀ (Fin.last k₀)))
    (hPre0 : PreExtBoundAt hn M_dir RB2 k₀ (pref₀ (Fin.last k₀)))
    (hCon0 : ConTierBoundAt hn M_dir RB2 R_bdy m_micro D₀ M hm
      ((330000 : ℝ) ^ certScheduleBaseActual.Mstk + 2) k₀ (pref₀ (Fin.last k₀)))
    (hConAux0 : ∀ M', certScheduleBaseActual.Maux ≤ M' → M' < certScheduleBaseActual.Mstk →
      ConTierBoundAt hn M_dir RB2 R_bdy m_micro D₀ M' hm
        ((330000 : ℝ) ^ certScheduleBaseActual.Mstk + 2) k₀ (pref₀ (Fin.last k₀)))
    (hStk1_0 : StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm
      (28 * (2 : ℝ) ^ (2 * Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)) *
        ((330000 : ℝ) ^ certScheduleBaseActual.Mstk + 2)) k₀ (pref₀ (Fin.last k₀)))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k₀ ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k₀ c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomRB2 : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (RB2 : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hQSlWinK : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      (1 / 2 : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c ≤ concreteQSlCell hn M_dir RB2 k c)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hrLen : 3 * certScheduleBaseActual.Maux + 4 ≤ r.pathLen)
    (hBdyLive0 : match r with
      | .tier0 v z _ => v ∉ (pref₀ (Fin.last k₀)).placed ∧ z ∉ (pref₀ (Fin.last k₀)).placed
      | .tier1 L₁ z _ => ((pref₀ (Fin.last k₀)).placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ (pref₀ (Fin.last k₀)).placed
      | .tier2 L₁ L₂ _ => ((pref₀ (Fin.last k₀)).placed ∩ bdyLinePts L₁).card < 2 ∧ ((pref₀ (Fin.last k₀)).placed ∩ bdyLinePts L₂).card < 2)
    (P_old P_new : Finset (Fin r.pathLen))
    (hPartP : P_old ∪ P_new = Finset.univ.filter (fun j : Fin r.pathLen => r.template.midPlaced j = true))
    (hDisjP : Disjoint P_old P_new)
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k₀ ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (A_win : Finset (PaperRefinedCell certScheduleBaseActual.R0))
    (hAWin : ∀ t : Fin m₁, (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur (k₀ + t.1) ⊆ A_win)
    (hASub : A_win ⊆ (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k₀)
    (hFNe : ∀ c ∈ A_win, ((pref₀ (Fin.last k₀)).openSet ∩ (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).cellPts c).Nonempty)
    (L_lo L_mid : {c : PaperRefinedCell certScheduleBaseActual.R0 // c ∈ A_win} → ℕ)
    (p_c : {c : PaperRefinedCell certScheduleBaseActual.R0 // c ∈ A_win} → ℝ)
    (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → PaperBand1LineIdx n certScheduleBaseActual.R0 → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    (ρ_min : ℝ) (D_lo D_hi : {c : PaperRefinedCell certScheduleBaseActual.R0 // c ∈ A_win} → ℕ)
    (s1Slot : Fin m_l1 → Fin (2 * r.pathLen + 1))
    (s1Dir : Fin m_l1 → PaperBand1DirIdx certScheduleBaseActual.R0)
    (hS1Mem : ∀ e : Fin m_l1, s1Slot e ∈ r.freeOpenSlots ∧ r.template.sig (s1Slot e) (s1Dir e) = true)
    (hS1Inj : Function.Injective (fun e => (s1Slot e, s1Dir e)))
    (hS1Zero : k₀ = 0 → ∀ i ∈ r.freeOpenSlots, ∀ d_i : PaperBand1DirIdx certScheduleBaseActual.R0, r.template.sig i d_i = true → ∃ e : Fin m_l1, s1Slot e = i ∧ s1Dir e = d_i)
    (hS1Pos : k₀ ≠ 0 → m_l1 = 0)
    (Base_good : Finset (Fin (2 * r.pathLen + 1) → Fin n × Fin n))
    (hBgSub : Base_good ⊆ (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt (pref₀ (Fin.last k₀)) P_old i (f i)) ∧ ¬ IsConBaseBad r (pref₀ (Fin.last k₀)) P_new f)
    (hBgK0 : k₀ ≠ 0 → ∀ f ∈ Base_good, ∀ i ∈ r.freeOpenSlots, siteStateSig (pref₀ (Fin.last k₀)) (f i) = r.template.sig i)
    {K_fac B_inv C_e0 C_sav0 C_lo_loss C_lo_E C_lo_Ep : ℝ}
    (hKfac1 : 1 ≤ K_fac) (hBinv1 : 1 ≤ B_inv) (hCe0_0 : 0 ≤ C_e0) (hCsav0_0 : 0 ≤ C_sav0)
    (hCloLoss0 : 0 ≤ C_lo_loss) (hCloE0 : 0 ≤ C_lo_E) (hCloEp0 : 0 ≤ C_lo_Ep)
    (hCe0LeE : C_e0 ≤ C_lo_E) (hCsavLeEp : C_sav0 ≤ C_lo_Ep)
    (hInvProd :
      let S1 := r.freeOpenSlots.sigma fun i =>
        Finset.univ.filter fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true
      (∀ i ∈ r.template.placedSlots, 0 < concreteRhoCell n k (band3RegionResCell (r.template.region i))) ∧
      (∀ e ∈ S1, 0 < concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) ∧
      (∀ (P_sub : Finset (Fin (2 * r.pathLen + 1))) (S1_sub : Finset (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx certScheduleBaseActual.R0)),
        P_sub ⊆ r.template.placedSlots → S1_sub ⊆ S1 →
        (∏ i ∈ P_sub, 1 / concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
        (∏ e ∈ S1_sub, 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) ≤ B_inv))
    (hPtFacLo : ∀ (j : Fin r.pathLen), j ∈ P_new → ∀ (x : Fin n × Fin n)
      (hxA : x ∈ seqGridActiveOpen (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) (pref₀ (Fin.last k₀)) A_win),
      x ∈ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir (band3RegionResCell (r.template.region (midSlot j))) →
      (seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) (pref₀ (Fin.last k₀)) m₁ A_win).symm)
        (loWitCoord (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) (pref₀ (Fin.last k₀)) m₁ A_win false (Sum.inl x) hxA) ≤
        K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))))
    (hWitSumLo : ∀ (e : Fin m_l1) f, f ∈ Base_good →
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st₀ := pref₀ (Fin.last k₀)
      let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
      (∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter (seqGridWitActive spec st₀ A_win)).attach,
        pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) ≤
      K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e))
    (hPtWtSum : ∀ (c) (hc : c ∈ A_win), ∀ (w : Fin n × Fin n) (hw : w ∈ (pref₀ (Fin.last k₀)).openSet ∩ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c),
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st₀ := pref₀ (Fin.last k₀)
      let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
      let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0))
      (∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b (Sum.inl w) (Finset.mem_biUnion.mpr ⟨c, hc, hw⟩))) ≤
        (2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c))
    (hWitSumAll : ∀ (l : PaperBand1LineIdx n certScheduleBaseActual.R0) (excl : Finset (Fin n × Fin n)),
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st₀ := pref₀ (Fin.last k₀)
      let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
      let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0))
      let C_b1_late : ℝ := 2 * ((paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt +
        2 * (certMaxStageRate / (0.225 * certEpsDir))
      (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
        ∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b w.1 (Finset.mem_filter.mp w.2).2)) ≤ C_b1_late * ((m₁ : ℝ) / (n : ℝ)))
    (hThinMax : ∀ v : Fin n × Fin n,
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st₀ := pref₀ (Fin.last k₀)
      let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
      pLo (loThinCoord spec st₀ m₁ A_win v) ≤
        (20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 + certAlphaDiscDerivMax) *
          (Real.log (n : ℝ) / (n : ℝ)) * (m₁ : ℝ))
    (hEnvS : ∀ s : SeqGridSample (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1)
        (pref₀ (Fin.last k₀)) n k₀ m₁ (Nat.floor (certMass * (n : ℝ)) - k₀) A_win L_lo L_mid,
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st₀ := pref₀ (Fin.last k₀)
      let N := Nat.floor (certMass * (n : ℝ))
      let hmLe : m₁ ≤ N - k₀ := hm1Eq ▸ Nat.sub_le_sub_right hkLeN k₀
      let μ_grid := seqGridProbSpace spec st₀ n k₀ m₁ (N - k₀) A_win hAWin hFNe
        L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
      0 < μ_grid.prob s →
      k ≤ prefixStop rStop (gluePrefixSuffix ⟨k₀, Nat.lt_succ_of_le (le_trans hk0Lt.le hkLeN)⟩ pref₀ (fun i => (s.ω_seq i).st)) →
      SeqGridGoodDensAll hmLe ρ_min s ∧
      (∀ (t : Fin m₁) (l : PaperBand1LineIdx n certScheduleBaseActual.R0),
        (((s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st.lineState l).1 < 2) →
        pVirtLo t l ≤ pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ∧
        pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ≤
          1 - (1 - pVirtLo t l) * (1 - pVirtDel t l)) ∧
      (∀ (t : Fin m₁) (v : Fin n × Fin n),
        pThinOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st v ≤ pThinHi t v))
    (hRates :
      let p := certScheduleBaseActual
      let γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
      let δ : ℝ := γ / 2
      let ε_win : ℝ := (n : ℝ) ^ (-δ)
      let D := Fintype.card (PaperBand1DirIdx p.R0)
      let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
      let C_con : ℝ := (330000 : ℝ) ^ p.Mstk + 2
      let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * D) * C_con
      let C_w : ℝ := max 64 C_stk1
      let C_prev : ℝ := (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
      let C_gbAll : ℝ := 4096 + 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
      let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
      let C_bdy : ℝ := 2 * (D : ℝ) + 18 * p.C0 * p.eta1 + 6 * (K_ref : ℝ)
      let C_low : ℝ := 16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk)
      let C_gbPin : ℝ := 16384 * (C_prev * (C_bdy + 1) + C_gbT * C_w ^ p.Mstk)
      let C_col : ℝ := 3145728 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * C_w ^ p.Mstk + 786432 * C_prev * C_w ^ p.Mstk
      let C_pin_max : ℝ := max ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * 2) (40000 * C_w ^ p.Mstk)
      let C_pin_pref : ℝ := (2 : ℝ) ^ (2 * p.Mstk + 1) * (K_fac ^ q.Mfac)
      let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ D)
      let B_pt : ℝ := max 1 (2 * C_pt)
      let C_b1_late : ℝ := 2 * (K_ref : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt + 2 * (certMaxStageRate / (0.225 * certEpsDir))
      let C_th : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax
      let C_gb : ℝ := 1 + (10 * (D : ℝ)) / (0.225 * certEpsDir) + 576 * p.C0 * p.eta1 + (K_ref : ℝ) * C_stk1
      let C_line : ℝ := 64 + 10 * (p.R0 : ℝ) / (0.225 * certEpsDir)
      let C_d4 : ℝ := (D : ℝ) * (C_line * (K_ref : ℝ)) ^ 2 + 16 * (64 * (K_ref : ℝ)) ^ 2 + (K_ref : ℝ) ^ 2 * C_stk1
      let K_sl : ℝ := 2 * (p.Mstk : ℝ) + 1 + (q.Mfac : ℝ)
      let wtMax : ℝ := max 1 (max ((2 * (p.Mstk : ℝ) + 1) * (D : ℝ)) (K_sl * (D : ℝ)))
      let C_S : ℝ := K_sl * ((D : ℝ) + 1) * (C_th + C_b1_late + 2 * C_pt + (K_ref : ℝ) * C_gb * (2 * C_pt) + C_d4 * (2 * C_pt) ^ 2 + (K_ref : ℝ) * C_line * (2 * C_pt) + 1)
      let d : ℕ := q.Mfac + 2
      let P_lo : ℝ := wtMax * ((d : ℝ) ^ 2 + 1) * (K_sl ^ 3 + 1) * ((D : ℝ) ^ 2 + 1)
      let S1 := r.freeOpenSlots.sigma fun i => Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
      let P_fac : ℝ := (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
        (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)
      let V : ℝ := P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k
      let G : ℝ := conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k
      let S_sav : ℝ := C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * V
      let lam : ℝ := (2 * (d : ℝ) + 20) * Real.log (n : ℝ)
      ((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ) ≤ ε_win ∧
      ε_win ≤ 1 ∧
      S_sav ≤ C_sav0 * ε_win * V ∧
      (((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max * (1 / (RB2 : ℝ)) * B_inv * V ≤ S_sav) ∧
      (C_pin_pref * C_low * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * B_inv * V ≤ S_sav / (RB2 : ℝ)) ∧
      ((C_pin_pref * B_pt) * ((1 / (n : ℝ)) * B_inv) * V ≤ S_sav / (RB2 : ℝ)) ∧
      (C_pin_pref * (C_low + C_col + C_gbPin) * (1 / (RB2 : ℝ)) * B_inv * V ≤ S_sav) ∧
      (50 * P_lo * (C_S + 1) ^ 2 * (C_e0 + C_sav0) ≤ C_lo_loss) ∧
      (C_lo_loss ≤ C_lo_Ep) ∧
      (C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win ≤ C_lo_E) ∧
      (C_lo_loss * ε_win * V ≤ (1 / 64 : ℝ) * G) ∧
      (kvConst d * Real.sqrt ((C_lo_E * V) * (C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V)) * lam ^ d ≤ (1 / 36 : ℝ) * G))
    (hBase0 :
      let p := certScheduleBaseActual
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let st₀ := pref₀ (Fin.last k₀)
      let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
      let candWit := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
        seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
      let I_base := (Base_good.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
        (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
        (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
      let S1 := r.freeOpenSlots.sigma fun i => Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
      let P_fac : ℝ := (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
        (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)
      (∑ fw ∈ I_base, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_e0 * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k))
    (hMean0 :
      let p := certScheduleBaseActual
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let st₀ := pref₀ (Fin.last k₀)
      let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
      let candWit := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
        seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
      let I_base := (Base_good.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
        (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
        (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
      |(∑ fw ∈ I_base, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) -
        conResVRef hn M_dir RB2 R_bdy hm D₀ r k| ≤
        (1 / 8 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k)
    (hColl0 :
      let p := certScheduleBaseActual
      let D := Fintype.card (PaperBand1DirIdx p.R0)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let st₀ := pref₀ (Fin.last k₀)
      let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
      let candWit := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
        seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
      let I_base := (Base_good.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
        (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
        (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
      let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ D)
      let B_pt : ℝ := max 1 (2 * C_pt)
      let C_pin_pref : ℝ := (2 : ℝ) ^ (2 * p.Mstk + 1) * (K_fac ^ q.Mfac)
      let S1 := r.freeOpenSlots.sigma fun i => Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
      let P_fac : ℝ := (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
        (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)
      ∀ (e₀ : Fin m_l1) (I_sub : Finset _), I_sub ⊆ I_base →
        (∀ fw ∈ I_sub, ∃ x : Fin n × Fin n, fw.2 e₀ = Sum.inl x) →
        (∀ fw₁ ∈ I_sub, ∀ fw₂ ∈ I_sub, fw₁.1 = fw₂.1 → (∀ e, e ≠ e₀ → fw₁.2 e = fw₂.2 e) → fw₁.2 e₀ = fw₂.2 e₀) →
        (∑ fw ∈ I_sub, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
          (C_pin_pref * B_pt) * ((1 / (n : ℝ)) * B_inv) * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k)) :
    let p := certScheduleBaseActual
    let d : ℕ := q.Mfac + 2
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st₀ := pref₀ (Fin.last k₀)
    let hmLe : m₁ ≤ N - k₀ := hm1Eq ▸ Nat.sub_le_sub_right hkLeN k₀
    let μ_grid := seqGridProbSpace spec st₀ n k₀ m₁ (N - k₀) A_win hAWin hFNe
      L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
    let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
    let lam : ℝ := (2 * (d : ℝ) + 20) * Real.log (n : ℝ)
    let G : ℝ := conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k
    ∃ (H_lo : Fin (8 + 1) → Finset (Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))))
      (w_lo : Fin (8 + 1) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) → ℝ)
      (E_lo E'_lo : Fin (8 + 1) → ℝ),
      (∀ j, ∀ e ∈ H_lo j, 0 ≤ w_lo j e) ∧ (∀ j, ∀ e ∈ H_lo j, e.card ≤ d) ∧
      (∀ j, 0 ≤ E'_lo j) ∧ (∀ j, E'_lo j ≤ E_lo j) ∧
      (∀ j, partialExpect pLo (H_lo j) (w_lo j) ∅ ≤ E_lo j) ∧
      (∀ j, ∀ A, A.Nonempty → partialExpect pLo (H_lo j) (w_lo j) A ≤ E'_lo j) ∧
      (∀ j, kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam ^ d ≤ (1 / 36 : ℝ) * G) ∧
      (|partialExpect pLo (H_lo 0) (w_lo 0) ∅ - conResVRef hn M_dir RB2 R_bdy hm D₀ r k| ≤ (1 / 8 : ℝ) * G) ∧
      ((∑ j : Fin 8, partialExpect pLo (H_lo j.succ) (w_lo j.succ) ∅) ≤ (1 / 8 : ℝ) * G) ∧
      (∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
        0 < μ_grid.prob s →
        k ≤ prefixStop rStop (gluePrefixSuffix ⟨k₀, Nat.lt_succ_of_le (le_trans hk0Lt.le hkLeN)⟩ pref₀ (fun i => (s.ω_seq i).st)) →
        ¬ conResRetired r k (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
        ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
        hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) -
          (∑ j : Fin 8, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) ≤
          conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st) := by
  intro p d N spec st₀ hmLe μ_grid pLo lam G
  have hCmsrPos : 0 < certMaxStageRate := certMaxStageRate_pos
  have hn8 : 8 ≤ n := le_trans (by decide : 8 ≤ 100) hn100
  have hn3 : 3 ≤ n := le_trans (by decide : 3 ≤ 100) hn100
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 100) hn100)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one hn3
  have hM60 : 60 ≤ p.Maux := p.Maux_ge_60
  have hMstkEq : p.Mstk = 3 * p.Maux + 6 := rfl
  have hPathLe : r.pathLen ≤ p.Mstk := by dsimp only [p] at *; cases r <;> dsimp [ConResIdx.pathLen] <;> omega
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set K_ref := (paperRefinedCellFinset p.R0 M_dir).card
  set γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
  set δ : ℝ := γ / 2
  set ε_win : ℝ := (n : ℝ) ^ (-δ)
  set C_con : ℝ := (330000 : ℝ) ^ p.Mstk + 2
  set C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * D) * C_con
  set C_w : ℝ := max 64 C_stk1
  set C_prev : ℝ := (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
  set C_gbAll : ℝ := 4096 + 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
  set C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
  set C_bdy : ℝ := 2 * (D : ℝ) + 18 * p.C0 * p.eta1 + 6 * (K_ref : ℝ)
  set C_low : ℝ := 16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk)
  set C_gbPin : ℝ := 16384 * (C_prev * (C_bdy + 1) + C_gbT * C_w ^ p.Mstk)
  set C_col : ℝ := 3145728 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * C_w ^ p.Mstk + 786432 * C_prev * C_w ^ p.Mstk
  set C_pin_max : ℝ := max ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * 2) (40000 * C_w ^ p.Mstk)
  set C_pin_pref : ℝ := (2 : ℝ) ^ (2 * p.Mstk + 1) * (K_fac ^ q.Mfac)
  set C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ D)
  set B_pt : ℝ := max 1 (2 * C_pt)
  set C_b1_late : ℝ := 2 * (K_ref : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt + 2 * (certMaxStageRate / (0.225 * certEpsDir))
  set C_th : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax
  set C_gb : ℝ := 1 + (10 * (D : ℝ)) / (0.225 * certEpsDir) + 576 * p.C0 * p.eta1 + (K_ref : ℝ) * C_stk1
  set C_line : ℝ := 64 + 10 * (p.R0 : ℝ) / (0.225 * certEpsDir)
  set C_d4 : ℝ := (D : ℝ) * (C_line * (K_ref : ℝ)) ^ 2 + 16 * (64 * (K_ref : ℝ)) ^ 2 + (K_ref : ℝ) ^ 2 * C_stk1
  set K_sl : ℝ := 2 * (p.Mstk : ℝ) + 1 + (q.Mfac : ℝ)
  set wtMax : ℝ := max 1 (max ((2 * (p.Mstk : ℝ) + 1) * (D : ℝ)) (K_sl * (D : ℝ)))
  set scaleRej : ℝ := (1 / 2 : ℝ) * K_sl * (D : ℝ)
  set C_S : ℝ := K_sl * ((D : ℝ) + 1) * (C_th + C_b1_late + 2 * C_pt + (K_ref : ℝ) * C_gb * (2 * C_pt) + C_d4 * (2 * C_pt) ^ 2 + (K_ref : ℝ) * C_line * (2 * C_pt) + 1)
  set P_lo : ℝ := wtMax * ((d : ℝ) ^ 2 + 1) * (K_sl ^ 3 + 1) * ((D : ℝ) ^ 2 + 1)
  set S1 := r.freeOpenSlots.sigma fun i => Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
  set S0 := r.freeOpenSlots.sigma fun i => Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = false
  set P_fac : ℝ := (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
    (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)
  set V : ℝ := P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k
  set S_sav : ℝ := C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * V
  rcases hRates with ⟨hm₁LogDivN, hEpsLe1, hSavLeEps, hEpLeSav, hPinLowSav, hCollSav, hPinMainSav, hPToLoss, hLossLeEp, hEpToE, hLossTo64, hKvCore⟩
  have hPfacPos : 0 < P_fac := mul_pos (Finset.prod_pos hInvProd.1) (Finset.prod_pos hInvProd.2.1)
  have hV0 : 0 ≤ V := mul_nonneg hPfacPos.le (by
    unfold conResVScale
    have hFl0 : 0 ≤ conResGeoFloor r := by
      have hLog0 : 0 ≤ Real.log (n : ℝ) := le_trans zero_le_one hLogGe1
      cases r with
      | tier0 _ _ _ =>
        unfold conResGeoFloor
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (pow_nonneg (mul_nonneg (sq_nonneg _) hLog0) _)
      | tier1 _ _ _ =>
        unfold conResGeoFloor
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hnPos.le) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (by norm_num)) (Nat.cast_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (pow_nonneg (mul_nonneg (sq_nonneg _) hLog0) _)
      | tier2 _ _ _ =>
        unfold conResGeoFloor
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (add_nonneg (Nat.cast_nonneg _) zero_le_one))) (by norm_num)) (Nat.cast_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (pow_nonneg (mul_nonneg (sq_nonneg _) hLog0) _)
    exact mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card) hFl0)
      (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
  have hSsav0 : 0 ≤ S_sav := mul_nonneg (mul_nonneg (mul_nonneg hCsav0_0 (pow_nonneg (le_trans zero_le_one hLGe1) _)) (Real.rpow_nonneg hnPos.le _)) hV0
  have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2Pos
  have hSavDivRB2 : S_sav / (RB2 : ℝ) ≤ S_sav := div_le_self hSsav0 hRB2Ge1
  have hm₁DivEps : (m₁ : ℝ) / (n : ℝ) ≤ ε_win := le_trans (le_mul_of_one_le_right (div_nonneg (Nat.cast_nonneg _) hnPos.le) hLogGe1) hm₁LogDivN
  have hpLo0 : ∀ a, 0 ≤ pLo a := fun a => (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).1
  have hDisjCells : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂) :=
    fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hMidInj : Function.Injective (midSlot (m := r.pathLen)) := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hPlEq : r.template.placedSlots = (P_old ∪ P_new).image (midSlot (m := r.pathLen)) := by
    ext i; simp only [Band3PathTemplateRes.placedSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hPartP]
    constructor
    · intro hPl; rcases (isPlaced_iff_midPlaced_slot r.template i).mp hPl with ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; rwa [Band3PathTemplateRes.isPlaced_midSlot]
  have hDisjFO : Disjoint r.freeOpenSlots (P_new.image (midSlot (m := r.pathLen))) := Finset.disjoint_left.mpr fun i h1 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
    have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    rw [Band3PathTemplateRes.isPlaced_midSlot] at hF
    have : j ∈ P_old ∪ P_new := Finset.mem_union_right _ hj; rw [hPartP] at this; rw [(Finset.mem_filter.mp this).2] at hF; cases hF
  have hPNewLePl : P_new.card ≤ r.template.placedSlots.card := by
    rw [← Finset.card_image_of_injective P_new hMidInj, hPlEq]
    exact Finset.card_le_card (Finset.image_subset_image Finset.subset_union_right)
  have hS1CardEq : S1.card = r.freeState1Count := by dsimp only [S1]; rw [Finset.card_sigma]; rfl
  have hCardPlS1 : r.template.placedSlots.card + S1.card ≤ q.Mfac := by rw [hS1CardEq]; exact conRes_fac_le_Mfac q hQD hMHi r
  have hCardMl1 : m_l1 ≤ S1.card := by
    have hInj' : Function.Injective (fun e : Fin m_l1 => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0)) :=
      fun a b h => hS1Inj (Prod.ext (congrArg Sigma.fst h) (congrArg (fun z : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0 => z.2) h))
    calc m_l1 = ((Finset.univ : Finset (Fin m_l1)).image (fun e => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0))).card := by
          rw [Finset.card_image_of_injective _ hInj', Finset.card_univ, Fintype.card_fin]
      _ ≤ S1.card := Finset.card_le_card fun _ hx => by
          rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
          exact Finset.mem_sigma.mpr ⟨(hS1Mem e).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS1Mem e).2⟩⟩
  have hDegBase : P_new.card + m_l1 + 2 ≤ d := by dsimp only [d]; clear * - hPNewLePl hCardMl1 hCardPlS1; omega
  let m_l0 : ℕ := S0.card
  let eS0 : Fin m_l0 ≃ {x // x ∈ S0} := S0.equivFin.symm
  let s0Slot : Fin m_l0 → Fin (2 * r.pathLen + 1) := fun e => (eS0 e).1.1
  let s0Dir : Fin m_l0 → PaperBand1DirIdx p.R0 := fun e => (eS0 e).1.2
  have hS0Mem : ∀ e : Fin m_l0, s0Slot e ∈ r.freeOpenSlots ∧ r.template.sig (s0Slot e) (s0Dir e) = false := fun e =>
    ⟨(Finset.mem_sigma.mp (eS0 e).2).1, (Finset.mem_filter.mp (Finset.mem_sigma.mp (eS0 e).2).2).2⟩
  have hCardMl0 : (m_l0 : ℝ) ≤ (2 * (p.Mstk : ℝ) + 1) * (D : ℝ) := by
    have hOpLe : r.freeOpenSlots.card ≤ 2 * p.Mstk + 1 := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hPathLe) 1)
    have hS0Le : m_l0 ≤ (2 * p.Mstk + 1) * D := by
      dsimp only [m_l0, S0]; rw [Finset.card_sigma]
      calc _ ≤ ∑ _i ∈ r.freeOpenSlots, D := Finset.sum_le_sum fun _ _ => Finset.card_le_univ _
        _ = r.freeOpenSlots.card * D := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * p.Mstk + 1) * D := Nat.mul_le_mul_right D hOpLe
    exact_mod_cast hS0Le
  let placedNewPts : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Finset (Fin n × Fin n) := fun f => P_new.image fun j => f (midSlot j)
  let openPts : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Finset (Fin n × Fin n) := fun f => r.freeOpenSlots.image f
  let reqLine1 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l1 → PaperBand1LineIdx n p.R0 := fun f e => band1LineOfPtDir (s1Dir e) (f (s1Slot e))
  let excl1 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l1 → Finset (Fin n × Fin n) := fun f e => {f (s1Slot e)}
  let reqLine0 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l0 → PaperBand1LineIdx n p.R0 := fun f e₀ => band1LineOfPtDir (s0Dir e₀) (f (s0Slot e₀))
  let excl0 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l0 → Finset (Fin n × Fin n) := fun f e₀ => {f (s0Slot e₀)}
  let candWit1 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (excl1 f e)
  let candWit0 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e₀ : Fin m_l0) => seqGridCandWit spec st₀ m₁ (reqLine0 f e₀) (excl0 f e₀)
  let mustPts := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
    placedNewPts f ∪ realWitPts seqGridWitRealPt w
  let I_base := (Base_good.sigma fun f => distinctWitTuples (candWit1 f)).filter fun fw =>
    (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
  have hBgSubAct : Base_good ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      ∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st₀ P_old i (f i) := fun f hf => by
    rcases Finset.mem_filter.mp (hBgSub hf) with ⟨hG, hA, _⟩; exact Finset.mem_filter.mpr ⟨hG, hA⟩
  have hSlotNotPin : ∀ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ¬ r.isPinnedSlot i := fun i hi => by
    rcases Finset.mem_union.mp hi with hiOp | hiNew
    · exact (Finset.mem_filter.mp hiOp).2
    · rcases Finset.mem_image.mp hiNew with ⟨j, _, rfl⟩; cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega
  have hBgGeo : ∀ f ∈ Base_good, Function.Injective f ∧
      (∀ i ∈ r.freeOpenSlots, f i ∈ st₀.openSet) ∧
      (∀ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)),
       ∀ j ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), i ≠ j → p.R0 < bdyLineHeight (f i, f j)) := fun f hf => by
    rcases Finset.mem_filter.mp (hBgSub hf) with ⟨hG, hA, _⟩
    refine ⟨(Finset.mem_filter.mp hG).2.1, fun i hi => ?_, fun i hi j hj hne =>
      (Finset.mem_filter.mp hG).2.2.2.2.1 i j hne (fun h => hSlotNotPin i hi h.1)⟩
    have hAi := hA i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, fun _ h => (Finset.notMem_empty _ h).elim⟩)
    dsimp only [IsSlotActiveAt] at hAi
    rw [if_neg (fun ⟨j, hjO, hEq⟩ => by
      have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2; rw [hEq, Band3PathTemplateRes.isPlaced_midSlot] at hF
      have : j ∈ P_old ∪ P_new := Finset.mem_union_left _ hjO; rw [hPartP] at this; rw [(Finset.mem_filter.mp this).2] at hF; cases hF)] at hAi
    exact hAi
  have hEpsDirPos_b9 : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hCcon0_b9 : 0 ≤ C_con := add_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
  have hCstk10_b9 : 0 ≤ C_stk1 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) hCcon0_b9
  have hCpt0_b9 : 0 ≤ C_pt := div_nonneg (by norm_num) (pow_nonneg (mul_nonneg (by norm_num) hEpsDirPos_b9.le) _)
  have hCb10_b9 : 0 ≤ C_b1_late :=
    add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hEpsDirPos_b9.le))) hCpt0_b9)
      (mul_nonneg (by norm_num) (div_nonneg hCmsrPos.le (mul_nonneg (by norm_num) hEpsDirPos_b9.le)))
  have hCgb0_b9 : 0 ≤ C_gb :=
    add_nonneg
      (add_nonneg
        (add_nonneg zero_le_one (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (by norm_num) hEpsDirPos_b9.le)))
        (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le))
      (mul_nonneg (Nat.cast_nonneg _) hCstk10_b9)
  have hCth0_b9 : 0 ≤ C_th :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.uMax_pos.le) p.eta1_pos.le) (by unfold certAlphaDiscDerivMax; norm_num)
  have hCline0_b9 : 0 ≤ C_line :=
    add_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (by norm_num) hEpsDirPos_b9.le))
  have hCd40_b9 : 0 ≤ C_d4 :=
    add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))) (mul_nonneg (sq_nonneg _) hCstk10_b9)
  have hEps0_b9 : 0 ≤ ε_win := Real.rpow_nonneg hnPos.le _
  have hKsl0_b9 : 0 ≤ K_sl := add_nonneg (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_one) (Nat.cast_nonneg _)
  have hScale0_b9 : 0 ≤ scaleRej := mul_nonneg (mul_nonneg (by norm_num) hKsl0_b9) (Nat.cast_nonneg _)
  have hLogPos_b9 : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hLPos_b9 : 0 < egloL n := lt_of_lt_of_le zero_lt_one hLGe1
  -- Pointwise `hPtSumMax` and `hGBSum`:
  have hPtSumMax : ∀ (u : Fin n × Fin n) (hu : u ∈ seqGridActiveOpen spec st₀ A_win),
      (∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b u hu)) ≤ (2 * C_pt) * ε_win := fun u hu => by
    rcases (mem_seqGridActiveOpen_iff spec st₀ A_win u).mp hu with ⟨⟨c, hcA⟩, huC⟩
    have hcP := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) (lt_of_lt_of_le hk0Lt hkLeN) (hASub hcA)
    have hQLo := hQSlLo c hcP.2.2.1 hcP.2.2.2
    have hDen : (n : ℝ) ≤ ((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c := by
      have h1 : (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) = ((n : ℝ) ^ 2) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
        rw [← Real.rpow_two (n : ℝ), ← Real.rpow_add hnPos]; congr 1; ring
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := by
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
      exact le_trans (h1 ▸ h2) (mul_le_mul_of_nonneg_left hQLo (sq_nonneg _))
    calc (∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b u hu))
        ≤ (2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c) := hPtWtSum c hcA u huC
      _ ≤ (2 * C_pt * (m₁ : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two hCpt0_b9) (Nat.cast_nonneg _)) hnPos hDen
      _ = (2 * C_pt) * ((m₁ : ℝ) / (n : ℝ)) := by ring
      _ ≤ (2 * C_pt) * ε_win := mul_le_mul_of_nonneg_left hm₁DivEps (mul_nonneg zero_le_two hCpt0_b9)
  have hGBSum : ∀ x : Fin n × Fin n, x ∉ st₀.placed →
      (∑ w₁ ∈ ((seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x).attach,
        ∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b w₁.1 (Finset.mem_filter.mp w₁.2).1)) ≤
      ((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win := fun x hxNP => by
    let fW : Fin n × Fin n → ℝ := fun w₁ =>
      if h : w₁ ∈ seqGridActiveOpen spec st₀ A_win then ∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b w₁ h) else 0
    have hEqS : (∑ w₁ ∈ ((seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x).attach,
        ∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b w₁.1 (Finset.mem_filter.mp w₁.2).1)) =
        ∑ w₁ ∈ (seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x, fW w₁ := by
      rw [← Finset.sum_attach ((seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x)]
      exact Finset.sum_congr rfl fun w₁ _ => by dsimp [fW]; rw [dif_pos (Finset.mem_filter.mp w₁.2).1]
    rw [hEqS]
    have hSub : ((seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x) ⊆
        A_win.biUnion fun c => (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st₀.placed x := fun w₁ hw₁ => by
      rcases Finset.mem_filter.mp hw₁ with ⟨hA, hGB⟩
      rcases (mem_seqGridActiveOpen_iff spec st₀ A_win w₁).mp hA with ⟨⟨c, hcA⟩, hwC⟩
      exact Finset.mem_biUnion.mpr ⟨c, hcA, Finset.mem_inter.mpr ⟨hwC, hGB⟩⟩
    have hfW0 : ∀ w₁, 0 ≤ fW w₁ := fun w₁ => by dsimp [fW]; split_ifs; exact Finset.sum_nonneg fun _ _ => hpLo0 _; exact le_rfl
    have hPerC : ∀ c ∈ A_win, (∑ w₁ ∈ (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st₀.placed x, fW w₁) ≤
        (C_gb * (2 * C_pt)) * ε_win := fun c hcA => by
      have hCardGB := card_activeCell_geomBlocked_le hn3 hR0RB2 hRB2Pos (le_trans hRB2LeRbdy hRbdyLeN) hm hRB2Graz
        hBetaCap hCstk10_b9 (lt_of_lt_of_le hk0Lt hkLeN) hDisj0 hInv1_0
        hNotB1_0 hNotHaz0 hNotSubst0 hNotGraz0 hStk1_0 hQSlLo hMomRB2 c (hASub hcA) x hxNP
      have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c := Real.exp_pos _
      calc ∑ w₁ ∈ (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st₀.placed x, fW w₁
          ≤ ∑ _w₁ ∈ (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st₀.placed x,
              (2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c) := Finset.sum_le_sum fun w₁ hw₁ => by
            have hwC := (Finset.mem_inter.mp hw₁).1; dsimp only [fW]
            have hwAO : w₁ ∈ seqGridActiveOpen spec st₀ A_win := (mem_seqGridActiveOpen_iff spec st₀ A_win w₁).mpr ⟨⟨c, hcA⟩, hwC⟩
            rw [dif_pos hwAO]; exact hPtWtSum c hcA w₁ hwC
        _ = ((((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st₀.placed x).card : ℝ)) *
              ((2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_gb * (n : ℝ) * Real.log (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c) *
              ((2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c)) :=
            mul_le_mul_of_nonneg_right hCardGB (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hCpt0_b9) (Nat.cast_nonneg _)) (mul_nonneg (sq_nonneg _) hQPos.le))
        _ = (C_gb * (2 * C_pt)) * (((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := by field_simp [hnPos.ne', hQPos.ne'] <;> ring
        _ ≤ (C_gb * (2 * C_pt)) * ε_win := mul_le_mul_of_nonneg_left hm₁LogDivN (mul_nonneg hCgb0_b9 (mul_nonneg zero_le_two hCpt0_b9))
    have hACard : (A_win.card : ℝ) ≤ (K_ref : ℝ) := by
      exact_mod_cast Finset.card_le_card fun c hc => (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) (lt_of_lt_of_le hk0Lt hkLeN) (hASub hc)).1
    calc _ ≤ ∑ c ∈ A_win, ∑ w₁ ∈ (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st₀.placed x, fW w₁ :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => hfW0 _) (Finset.sum_biUnion_le fun _ _ => hfW0 _)
      _ ≤ (A_win.card : ℝ) * ((C_gb * (2 * C_pt)) * ε_win) := le_trans (Finset.sum_le_sum hPerC) (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ ((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win := by
          have := mul_le_mul_of_nonneg_right hACard (mul_nonneg (mul_nonneg hCgb0_b9 (mul_nonneg zero_le_two hCpt0_b9)) hEps0_b9)
          exact this.trans_eq (by ring)
  -- Nonempty-`A` base bound `≤ S_sav` via `con_base_partialExpect_nonempty_le`:
  have hBaseNE : ∀ A' : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))), A'.Nonempty → A'.card ≤ d →
      (∑ fw ∈ I_base.filter (fun fw => A' ⊆ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2),
        ∏ i ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2 \ A', pLo i) ≤ S_sav := fun A' hA' hCard => by
    have hB := con_base_partialExpect_nonempty_le (k₀ := k₀) (k_eval := k) (m₁ := m₁) hn8 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
      hm hmRB2LeN hRB219 hRbdyLo hRbdyHi hCstk10_b9 hCcon0_b9
      q hQD hInv0 hDisj0 hHS0 hStk1_0 hPre0 hCon0 hQSlLo hMomMicro hMomBdy hQSlWinK (Nat.le_of_succ_le hMLo) hMHi r (by cases r <;> exact hBdyLive0)
      P_old P_new hPartP hDisjP hLive A_win (loWitCoord spec st₀ m₁ A_win false) (fun h1 h2 hEq => (loWitCoord_injective h1 h2 hEq).2)
      s1Slot s1Dir hS1Mem hS1Inj Base_good hBgSubAct pLo hpLo0 hKfac1 hPtFacLo hWitSumLo hBinv1 hInvProd A' hA'
    have hIeq : I_base = (Base_good.sigma fun f => distinctWitTuples (candWit1 f)).filter fun fw =>
        (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e)) := by
      ext fw; simp only [I_base, Finset.mem_filter, placedNewPts]
      exact and_congr_right fun _ => and_congr_left fun _ => by simp only [Finset.mem_image]; exact ⟨fun h j hj => h (fw.1 (midSlot j)) ⟨j, hj, rfl⟩, fun h u hu => by rcases hu with ⟨j, hj, rfl⟩; exact h j hj⟩
    have hEdEq : ∀ fw ∈ I_base, seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2 =
        ((P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
            (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then loWitCoord spec st₀ m₁ A_win false (Sum.inl (fw.1 (midSlot j.1))) h else hA'.choose) ∪
          ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
            (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then loWitCoord spec st₀ m₁ A_win false (fw.2 e) h else hA'.choose)) := fun fw _ => by
      ext a; unfold seqGridLoBaseEdge; simp only [placedNewPts, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
      constructor
      · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
        · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
          refine ⟨⟨j, hj⟩, hjEq.symm ▸ huA, ?_⟩; rw [dif_pos huA, dif_pos (hjEq.symm ▸ huA)]; simp_rw [← hjEq]; rfl
        · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
      · rintro (⟨j, hjA, rfl⟩ | ⟨e, heA, rfl⟩)
        · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hjA, ?_⟩; rw [dif_pos hjA, dif_pos hjA]; rfl
        · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
    let edgeR := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
        ((P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
            (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then loWitCoord spec st₀ m₁ A_win false (Sum.inl (fw.1 (midSlot j.1))) h else hA'.choose) ∪
          ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
            (fun (e : Fin m_l1) => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then loWitCoord spec st₀ m₁ A_win false (fw.2 e) h else hA'.choose))
    have hSumEq : (∑ fw ∈ I_base.filter (fun fw => A' ⊆ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2),
          ∏ i ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2 \ A', pLo i) =
        ∑ fw ∈ ((Base_good.sigma fun f => distinctWitTuples (candWit1 f)).filter fun fw =>
            (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))).filter
          (fun fw => A' ⊆ edgeR fw), ∏ i ∈ edgeR fw \ A', pLo i :=
      Finset.sum_congr (by ext fw; simp only [Finset.mem_filter, ← hIeq]; exact and_congr_right fun hfw => by rw [hEdEq fw hfw])
        fun fw hfw => by rw [hEdEq fw (hIeq.symm ▸ (Finset.mem_filter.mp hfw).1)]
    rw [hSumEq]
    have hAC : (A'.card : ℝ) ^ q.Mfac ≤ (d : ℝ) ^ q.Mfac := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hCard) _
    have hCw1_b9 : (1 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left 64 C_stk1)
    have hCpinM0 : 0 ≤ max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M) :=
      le_trans (mul_nonneg (by norm_num) (pow_nonneg (le_trans zero_le_one hCw1_b9) M)) (le_max_right _ _)
    have hCpinLe : max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M) ≤ C_pin_max := by
      have h2Pow : (2 : ℝ) ^ (D * (2 * M + 1)) ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hMHi) 1))
      have h24Pow : (24 : ℝ) ^ M ≤ (24 : ℝ) ^ p.Mstk := pow_le_pow_right₀ (by norm_num) hMHi
      have hLeft : (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2 ≤
          (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right h2Pow hCcon0_b9)
            (add_le_add (mul_le_mul_of_nonneg_left h24Pow (by norm_num : (0 : ℝ) ≤ 600)) le_rfl)
            (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 600) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 24) M)) zero_le_one)
            (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (D * (2 * p.Mstk + 1))) hCcon0_b9)) zero_le_two
      have hRight : 40000 * (max 64 C_stk1) ^ M ≤ 40000 * C_w ^ p.Mstk :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hCw1_b9 hMHi) (by norm_num)
      exact max_le (le_trans hLeft (le_max_left _ _)) (le_trans hRight (le_max_right _ _))
    have hAC_Cpin : (A'.card : ℝ) ^ q.Mfac * max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M) ≤
        (d : ℝ) ^ q.Mfac * C_pin_max :=
      mul_le_mul hAC hCpinLe hCpinM0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac)
    refine le_trans hB (le_trans ?_ hEpLeSav)
    have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAC_Cpin (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (q.Mfac + 2 * p.Mstk + 2)) (pow_nonneg (le_trans zero_le_one hKfac1) q.Mfac))) (div_nonneg zero_le_one (Nat.cast_nonneg RB2))) (le_trans zero_le_one hBinv1)) hV0
    exact (le_of_eq (by dsimp only [D, V, P_fac, S1]; ring)).trans (hM.trans_eq (by ring))
  -- All 6 pinning bounds from `conRes_lo_pin_bundle`:
  rcases conRes_lo_pin_bundle hn8 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN hm hmRB2LeN hRB219 hRbdyHi hLogRB2 hMLo hMHi
      hCstk10_b9 hCcon0_b9 q hQD (le_trans hk0Lt.le hkLeN)
      hInv0 hDisj0 hHS0 hStk1_0 hPre0 hNotHaz0 hConAux0 hQSlLo hMomMicro hMomBdy hQSlWinK r hrLen (by cases r <;> exact hBdyLive0)
      P_old P_new hPartP hDisjP hLive A_win s1Slot s1Dir hS1Mem hS1Inj Base_good hBgSubAct pLo hpLo0
      hKfac1 hBinv1 hPtFacLo hWitSumLo hInvProd with
    ⟨hPinB1Raw, hPinPtRaw, hPinLowRaw, hPinAnyRaw, hPinColRaw, hPinGBRaw, _⟩
  have hCw0_b9 : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCwM0_b9 : 0 ≤ C_w ^ p.Mstk := pow_nonneg hCw0_b9 _
  have hCprev0_b9 : 0 ≤ C_prev := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hCcon0_b9) (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)
  have hCbdy0_b9 : 0 ≤ C_bdy := add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hCgbT0_b9 : 0 ≤ C_gbT := add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hClow0_b9 : 0 ≤ C_low := mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0_b9 (by norm_num)) (mul_nonneg (by norm_num) hCwM0_b9))
  have hCcol0_b9 : 0 ≤ C_col := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0_b9 (by norm_num)) (mul_nonneg (by norm_num) hCwM0_b9))) hCwM0_b9) (mul_nonneg (mul_nonneg (by norm_num) hCprev0_b9) hCwM0_b9)
  have hCgbPin0_b9 : 0 ≤ C_gbPin := mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0_b9 (add_nonneg hCbdy0_b9 zero_le_one)) (mul_nonneg hCgbT0_b9 hCwM0_b9))
  have hCpinPref0_b9 : 0 ≤ C_pin_pref := mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (le_trans zero_le_one hKfac1) _)
  have hPinAnySav : C_pin_pref * C_low * (1 / (RB2 : ℝ)) * B_inv * V ≤ S_sav :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [hCcol0_b9, hCgbPin0_b9]) hCpinPref0_b9) (div_nonneg zero_le_one (Nat.cast_nonneg _))) (le_trans zero_le_one hBinv1)) hV0) hPinMainSav
  have hPinColSav : C_pin_pref * C_col * (1 / (RB2 : ℝ)) * B_inv * V ≤ S_sav :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [hClow0_b9, hCgbPin0_b9]) hCpinPref0_b9) (div_nonneg zero_le_one (Nat.cast_nonneg _))) (le_trans zero_le_one hBinv1)) hV0) hPinMainSav
  have hPinGBSav : C_pin_pref * C_gbPin * (1 / (RB2 : ℝ)) * B_inv * V ≤ S_sav :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [hClow0_b9, hCcol0_b9]) hCpinPref0_b9) (div_nonneg zero_le_one (Nat.cast_nonneg _))) (le_trans zero_le_one hBinv1)) hV0) hPinMainSav
  have hCb10_pre : 0 ≤ C_b1_late := hCb10_b9
  -- Instantiate ALL 8 loss families `(I_0..I_7)` via our 6 polymorphic masters!
  -- **Loss 0 (`D1` thinning)**:
  have hL0 := seqGrid_lossD1_partialExpect_le (d_max := d) hn st₀ A_win r.freeOpenSlots P_new Base_good s1Slot s1Dir
    pLo hpLo0 (B_thin := C_th * ε_win) (E_base := C_e0 * V) (E'_base := S_sav) (B_pinPt := S_sav) (B_collWit := S_sav)
    (mul_nonneg hCth0_b9 hEps0_b9)
    (mul_nonneg hCe0_0 hV0) hSsav0 hSsav0 hSsav0
    (fun v => le_trans (hThinMax v) (by
      have hEq : (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) * (m₁ : ℝ) = C_th * (((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := by dsimp [C_th]; ring
      rw [hEq]; exact mul_le_mul_of_nonneg_left hm₁LogDivN hCth0_b9))
    (by clear * - hDegBase; omega) hBase0 hBaseNE (fun i hi u => le_trans (hPinPtRaw i hi u) (le_trans hPinLowSav hSavDivRB2))
    (fun e₀ I_sub hS hR hU => le_trans (hColl0 e₀ I_sub hS hR hU) (le_trans hCollSav hSavDivRB2))
  let I_0 := I_base.sigma fun fw => openPts fw.1 ∪ mustPts fw.1 fw.2
  let ed_0 : (Σ _ : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁), Fin n × Fin n) →
      Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) :=
    fun x => insert (loThinCoord spec st₀ m₁ A_win x.2) (seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts x.1.1) x.1.2)
  -- **Loss 1 (`D2_one`)**:
  let L_fam1 : Finset (Fin (2 * r.pathLen + 1) × PaperBand1DirIdx p.R0) := Finset.univ.image fun e : Fin m_l1 => (s1Slot e, s1Dir e)
  let extraWits_1 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
    (Finset.univ : Finset (Fin m_l1)).biUnion fun e => (candWit1 f e).erase (w e)
  have hL1 := seqGrid_lossSingleBand1_partialExpect_le (d_max := d) hn st₀ A_win r.freeOpenSlots P_new Base_good
    (fun f hf => ⟨(hBgGeo f hf).1, (hBgGeo f hf).2.2⟩) s1Slot s1Dir (fun e => (hS1Mem e).1) L_fam1
    (fun sd hsd => by rcases Finset.mem_image.mp hsd with ⟨e, _, rfl⟩; exact Finset.mem_union_left _ (hS1Mem e).1)
    extraWits_1 (fun f _ w u hu => by
      rcases Finset.mem_biUnion.mp hu with ⟨e, _, huE⟩; rcases Finset.mem_erase.mp huE with ⟨hNe, hIn⟩
      refine ⟨(s1Slot e, s1Dir e), Finset.mem_image_of_mem _ (Finset.mem_univ _), hIn, fun e' h1 h2 => ?_⟩
      exact (hS1Inj (Prod.ext h1 h2)) ▸ hNe)
    (wtC := (m_l1 : ℝ)) (Nat.cast_nonneg _) pLo hpLo0 (B_b1 := C_b1_late * ε_win) (E_base := C_e0 * V) (E'_base := S_sav) (B_pinB1 := S_sav) (B_collWit := S_sav)
    (mul_nonneg hCb10_pre hEps0_b9) (mul_nonneg hCe0_0 hV0) hSsav0 hSsav0 hSsav0
    (fun f _ sd _ => le_trans (hWitSumAll _ _) (mul_le_mul_of_nonneg_left hm₁DivEps hCb10_pre))
    (by clear * - hDegBase; omega) hBase0 hBaseNE (fun i hi l => le_trans (hPinB1Raw i hi l) (le_trans hPinLowSav hSavDivRB2))
    (fun e₀ I_sub hS hR hU => le_trans (hColl0 e₀ I_sub hS hR hU) (le_trans hCollSav hSavDivRB2))
  let I_1 := I_base.sigma fun fw => ((extraWits_1 fw.1 fw.2).filter (seqGridWitActive spec st₀ A_win)) ×ˢ (Finset.univ : Finset Bool)
  -- **Loss 2 (`D2_zero`)**:
  let L_fam2 : Finset (Fin (2 * r.pathLen + 1) × PaperBand1DirIdx p.R0) := Finset.univ.image fun e₀ : Fin m_l0 => (s0Slot e₀, s0Dir e₀)
  let extraWits_2 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (_ : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
    (Finset.univ : Finset (Fin m_l0)).biUnion fun e₀ => candWit0 f e₀
  have hL2 := seqGrid_lossSingleBand1_partialExpect_le (d_max := d) hn st₀ A_win r.freeOpenSlots P_new Base_good
    (fun f hf => ⟨(hBgGeo f hf).1, (hBgGeo f hf).2.2⟩) s1Slot s1Dir (fun e => (hS1Mem e).1) L_fam2
    (fun sd hsd => by rcases Finset.mem_image.mp hsd with ⟨e₀, _, rfl⟩; exact Finset.mem_union_left _ (hS0Mem e₀).1)
    extraWits_2 (fun f _ _ u hu => by
      rcases Finset.mem_biUnion.mp hu with ⟨e₀, _, hIn⟩
      refine ⟨(s0Slot e₀, s0Dir e₀), Finset.mem_image_of_mem _ (Finset.mem_univ _), hIn, fun e h1 h2 => by
        have hT := (hS1Mem e).2; have hF := (hS0Mem e₀).2; rw [← h1, ← h2, hF] at hT; cases hT⟩)
    (wtC := (m_l0 : ℝ)) (Nat.cast_nonneg _) pLo hpLo0 (B_b1 := C_b1_late * ε_win) (E_base := C_e0 * V) (E'_base := S_sav) (B_pinB1 := S_sav) (B_collWit := S_sav)
    (mul_nonneg hCb10_pre hEps0_b9) (mul_nonneg hCe0_0 hV0) hSsav0 hSsav0 hSsav0
    (fun f _ sd _ => le_trans (hWitSumAll _ _) (mul_le_mul_of_nonneg_left hm₁DivEps hCb10_pre))
    (by clear * - hDegBase; omega) hBase0 hBaseNE (fun i hi l => le_trans (hPinB1Raw i hi l) (le_trans hPinLowSav hSavDivRB2))
    (fun e₀ I_sub hS hR hU => le_trans (hColl0 e₀ I_sub hS hR hU) (le_trans hCollSav hSavDivRB2))
  let I_2 := I_base.sigma fun fw => ((extraWits_2 fw.1 fw.2).filter (seqGridWitActive spec st₀ A_win)) ×ˢ (Finset.univ : Finset Bool)
  -- **Loss 3 (`D2_rej`)**:
  let otherLines := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (pt : Fin n × Fin n) =>
    ((Finset.univ : Finset (PaperBand1DirIdx p.R0)).image fun d_i => band1LineOfPtDir d_i pt).filter fun l =>
      st₀.lineState l = 0 ∧ (∀ e : Fin m_l1, reqLine1 f e ≠ l) ∧ (∀ e₀ : Fin m_l0, reqLine0 f e₀ ≠ l)
  let extraPairs_3 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
    (mustPts f w).biUnion fun pt => (otherLines f pt).biUnion fun l =>
      let Ω := seqGridCandWit spec st₀ m₁ l {pt}
      Ω.biUnion fun w₁ => (Ω.erase w₁).image fun w₂ => (w₁, w₂)
  have hL3 := seqGrid_lossD2Rej_partialExpect_le hn st₀ A_win r.freeOpenSlots P_new Base_good
    (fun f hf => ⟨(hBgGeo f hf).1, (hBgGeo f hf).2.2⟩) s1Slot s1Dir (fun e => (hS1Mem e).1) otherLines
    (fun f _ pt l hl => by
      rcases Finset.mem_filter.mp hl with ⟨hlImg, _, hNe1, _⟩; rcases Finset.mem_image.mp hlImg with ⟨d_i, _, rfl⟩
      exact ⟨mem_latticeLinePts_band1LineOfPtDir d_i pt, fun e => (hNe1 e).symm⟩)
    scaleRej hScale0_b9 pLo hpLo0 (B_b1 := C_b1_late * ε_win) (E_base := C_e0 * V) (E'_base := S_sav) (B_pinB1 := S_sav) (B_collWit := S_sav)
    (mul_nonneg hCb10_pre hEps0_b9) (mul_nonneg hCe0_0 hV0) hSsav0 hSsav0 hSsav0
    (fun l => le_trans (hWitSumAll l ∅) (mul_le_mul_of_nonneg_left hm₁DivEps hCb10_pre))
    hDegBase hBase0 hBaseNE (fun i hi l => le_trans (hPinB1Raw i (Finset.mem_union_right _ hi) l) (le_trans hPinLowSav hSavDivRB2))
    (fun e₀ I_sub hS hR hU => le_trans (hColl0 e₀ I_sub hS hR hU) (le_trans hCollSav hSavDivRB2))
  let I_3 := I_base.sigma fun fw => ((extraPairs_3 fw.1 fw.2).filter fun pr => seqGridWitActive spec st₀ A_win pr.1 ∧ seqGridWitActive spec st₀ A_win pr.2) ×ˢ ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))
  -- **Loss 4 (`D34_self`)**:
  have hL4 := seqGrid_lossD34Self_partialExpect_le (d_max := d) hn st₀ A_win r.freeOpenSlots P_new hDisjFO Base_good
    (fun f hf => ⟨(hBgGeo f hf).1, fun i hi j hj hne => (hBgGeo f hf).2.2 i (Finset.mem_union_left _ hi) j (Finset.mem_union_left _ hj) hne⟩)
    s1Slot s1Dir (fun e => (hS1Mem e).1) pLo hpLo0 (B_ptMax := (2 * C_pt) * ε_win) (E_base := C_e0 * V) (E'_base := S_sav) (B_pinPt := S_sav)
    (mul_nonneg (mul_nonneg zero_le_two hCpt0_b9) hEps0_b9) (mul_nonneg hCe0_0 hV0) hSsav0 hSsav0 hPtSumMax
    (by clear * - hDegBase; omega) hBase0 hBaseNE (fun i hi u => le_trans (hPinPtRaw i (Finset.mem_union_left _ hi) u) (le_trans hPinLowSav hSavDivRB2))
  let I_4 := I_base.sigma fun fw => (((openPts fw.1).image (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)).filter (seqGridWitActive spec st₀ A_win)) ×ˢ (Finset.univ : Finset Bool)
  -- **Loss 5 (`D34_old`, carrying `hw1NotBdy` inside `extraPred_5`!)**:
  let w1NotBdy : (Fin n × Fin n) → Prop := fun w₁ => match r with
    | .tier0 v z _ => w₁ ≠ v ∧ w₁ ≠ z
    | .tier1 L₁ z _ => (∀ u ∈ st₀.placed, ¬ (u ∈ bdyLinePts L₁ ∧ w₁ ∈ bdyLinePts L₁)) ∧ w₁ ≠ z
    | .tier2 L₁ L₂ _ =>
        (∀ u ∈ st₀.placed, ¬ (u ∈ bdyLinePts L₁ ∧ w₁ ∈ bdyLinePts L₁)) ∧
        (∀ u ∈ st₀.placed, ¬ (u ∈ bdyLinePts L₂ ∧ w₁ ∈ bdyLinePts L₂))
  haveI : DecidablePred w1NotBdy := fun w₁ => by unfold w1NotBdy; cases r <;> infer_instance
  let extraPred_5 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (w₁ : Fin n × Fin n) =>
    k₀ ≠ 0 ∧ w₁ ∈ seqGridActiveOpen spec st₀ A_win ∧ w₁ ∉ openPts f ∧ w1NotBdy w₁ ∧
    ∃ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)),
      w₁ ≠ f i ∧ ∃ u ∈ st₀.placed, u ≠ f i ∧ u ≠ w₁ ∧ Collinear (Process.toZ u) (Process.toZ w₁) (Process.toZ (f i))
  let extraWits_5 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) =>
    ((seqGridActiveOpen spec st₀ A_win).filter (extraPred_5 f)).image (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)
  let I_5 := I_base.sigma fun fw => ((extraWits_5 fw.1).filter (seqGridWitActive spec st₀ A_win)) ×ˢ (Finset.univ : Finset Bool)
  let ed_single : (Σ _ : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁),
      SeqGridWit n (PaperBand1LineIdx n p.R0) m₁ × Bool) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) :=
    fun x => (if h : seqGridWitActive spec st₀ A_win x.2.1 then {loWitCoord spec st₀ m₁ A_win x.2.2 x.2.1 h} else ∅) ∪
      seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts x.1.1) x.1.2
  have hL5 : (∑ x ∈ I_5, (1 : ℝ) * ∏ i ∈ ed_single x, pLo i) ≤ (2 * (r.pathLen : ℝ) + 1) * (((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win) * (C_e0 * V) ∧
      ∀ A : Finset _, A.Nonempty → (∑ x ∈ I_5.filter (fun x => A ⊆ ed_single x), (1 : ℝ) * ∏ i ∈ ed_single x \ A, pLo i) ≤
        (d : ℝ) * max ((2 * (r.pathLen : ℝ) + 1) * S_sav) S_sav + ((2 * (r.pathLen : ℝ) + 1) * (((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win)) * S_sav := by
    by_cases hk0Z' : k₀ = 0
    · have hEmp5 : I_5 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx).2).1).1 with ⟨w₁, hw₁, _⟩
        exact (Finset.mem_filter.mp hw₁).2.1 hk0Z'
      rw [hEmp5]; simp only [Finset.sum_empty, Finset.filter_empty]
      have hF5_0 : 0 ≤ (2 * (r.pathLen : ℝ) + 1) * (((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win) :=
        mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) zero_le_one)
          (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCgb0_b9) (mul_nonneg (by norm_num) hCpt0_b9)) hEps0_b9)
      refine ⟨mul_nonneg hF5_0 (mul_nonneg hCe0_0 hV0),
        fun _ _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_trans hSsav0 (le_max_right _ _))) (mul_nonneg hF5_0 hSsav0)⟩
    · have hm0 : m_l1 = 0 := hS1Pos hk0Z'
      clear I_4 hL4 I_3 hL3 extraPairs_3 otherLines I_2 hL2 extraWits_2 L_fam2 I_1 hL1 extraWits_1 L_fam1 I_0 ed_0 hL0 hColl0
      subst hm0
      have hNotBad5 : ∀ f ∈ Base_good, Function.Injective f ∧
          (∀ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), f i ∉ st₀.placed) ∧
          ∀ j ∈ P_new, ∀ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), i ≠ midSlot j →
            ∀ u ∈ st₀.placed, u ≠ f i → u ≠ f (midSlot j) → ¬ Collinear (Process.toZ u) (Process.toZ (f (midSlot j))) (Process.toZ (f i)) := fun f hf => by
        rcases Finset.mem_filter.mp (hBgSub hf) with ⟨hG, hA, hNB⟩
        refine ⟨(Finset.mem_filter.mp hG).2.1, fun i hi => ?_, fun j hj i hi hne u hu hui huj hCol => hNB (Or.inr (Or.inl ⟨j, hj, i, hi, hne, u, hu, hui, huj, hCol⟩))⟩
        have hAi := hA i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSlotNotPin i hi, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        dsimp only [IsSlotActiveAt] at hAi
        rw [if_neg (fun ⟨j, hjO, hEq⟩ => by
          rcases Finset.mem_union.mp hi with hiOp | hiNew
          · have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2; rw [hEq, Band3PathTemplateRes.isPlaced_midSlot] at hF
            have : j ∈ P_old ∪ P_new := Finset.mem_union_left _ hjO; rw [hPartP] at this; rw [(Finset.mem_filter.mp this).2] at hF; cases hF
          · rcases Finset.mem_image.mp hiNew with ⟨j', hjN, hEq'⟩
            exact Finset.disjoint_left.mp hDisjP hjO (hMidInj (hEq.symm.trans hEq'.symm) ▸ hjN))] at hAi
        exact Finset.disjoint_left.mp hDisj0 hAi
      have hIbase5 : ∀ fw, fw ∈ I_base ↔
          fw.1 ∈ Base_good ∧
          ∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win := fun fw => by
        simp only [I_base, placedNewPts, Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset]
        exact ⟨fun ⟨⟨h1, _, _⟩, h2, _⟩ => ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨⟨h1, fun e => Fin.elim0 e, fun a => Fin.elim0 a⟩, h2, fun e => Fin.elim0 e⟩⟩
      exact conSeq_lossD34Old_partialExpect_le_gen (d_max := d) hn st₀ A_win r.freeOpenSlots P_new Base_good hNotBad5 extraPred_5
        (fun f _ w₁ ⟨_, hAct, hNO, _, i, hi, hne, u, hu, hui, huw, hCol⟩ => ⟨hAct, hNO, i, hi, hne, u, hu, hui, huw, hCol⟩)
        pLo hpLo0 (B_gbSum := ((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win) (E_base := C_e0 * V) (E'_base := S_sav) (B_pinGB := S_sav)
        (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCgb0_b9) (mul_nonneg zero_le_two hCpt0_b9)) hEps0_b9)
        (mul_nonneg hCe0_0 hV0) hSsav0 hSsav0 hGBSum (by clear * - hDegBase; omega)
        I_base hIbase5 hBase0
        (fun A' hA' hC => hBaseNE A' hA' hC)
        (fun i hi w₁ ⟨_, _, _, hwAct, _, hw1NB, _⟩ => by
          have hw1Open : w₁ ∈ st₀.openSet := by rcases (mem_seqGridActiveOpen_iff spec st₀ A_win w₁).mp hwAct with ⟨_, hwC⟩; exact (Finset.mem_inter.mp hwC).1
          exact le_trans (hPinGBRaw i hi w₁ (Finset.disjoint_left.mp hDisj0 hw1Open) hw1NB) hPinGBSav)
        I_5 (fun x => by
          simp only [I_5, extraWits_5, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, and_true, and_assoc]
          exact Iff.rfl)
        ed_single (fun _ => rfl)
  -- **Loss 6 (`D34_new`, with `exclExtra` & `pairOk` = `hwNotBdy`!)**:
  let exclExtra : Finset (Fin n × Fin n) := match r with
    | .tier0 v z _ => {v, z} | .tier1 _ z _ => {z} | .tier2 _ _ _ => ∅
  let pairOk : (Fin n × Fin n) → (Fin n × Fin n) → Prop := fun w₁ w₂ => match r with
    | .tier0 _ _ _ => True
    | .tier1 L₁ _ _ => ¬ (w₁ ∈ bdyLinePts L₁ ∧ w₂ ∈ bdyLinePts L₁)
    | .tier2 L₁ L₂ _ => ¬ (w₁ ∈ bdyLinePts L₁ ∧ w₂ ∈ bdyLinePts L₁) ∧ ¬ (w₁ ∈ bdyLinePts L₂ ∧ w₂ ∈ bdyLinePts L₂)
  haveI : DecidableRel pairOk := fun w₁ w₂ => by unfold pairOk; cases r <;> infer_instance
  have hPairSymm : ∀ w₁ w₂, pairOk w₁ w₂ → pairOk w₂ w₁ := fun w₁ w₂ h => by
    cases r with
    | tier0 _ _ _ => trivial
    | tier1 _ _ _ => exact fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    | tier2 _ _ _ => exact ⟨fun ⟨h1, h2⟩ => h.1 ⟨h2, h1⟩, fun ⟨h1, h2⟩ => h.2 ⟨h2, h1⟩⟩
  let U_ext := seqGridActiveOpen spec st₀ A_win \ exclExtra
  let ptSet := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
    openPts f ∪ mustPts f w
  let extraPairs_6 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
    (ptSet f w).biUnion fun pt => U_ext.biUnion fun w₁ =>
      (U_ext.filter fun w₂ => w₁ ≠ w₂ ∧ w₁ ≠ pt ∧ w₂ ≠ pt ∧ Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ pt) ∧ pairOk w₁ w₂).image fun w₂ =>
        ((Sum.inl w₁, Sum.inl w₂) : SeqGridWit n (PaperBand1LineIdx n p.R0) m₁ × SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)
  have hL6 := seqGrid_lossD34New_partialExpect_le hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN hm hmRB2LeN hRB2Graz
    hBetaCap hCstk10_b9 (lt_of_lt_of_le hk0Lt hkLeN) hDisj0 hInv1_0
    hNotB1_0 hNotSubst0 hNotGraz0 hHS0 hStk1_0 hQSlLo hMomMicro hMomBdy
    A_win hASub exclExtra pairOk hPairSymm r.freeOpenSlots P_new hDisjFO Base_good hBgGeo
    (fun f hf j₁ hj1 j₂ hj2 hne i hi h1 h2 hCol => (Finset.mem_filter.mp (hBgSub hf)).2.2 (Or.inr (Or.inr ⟨j₁, hj1, j₂, hj2, hne, i, hi, h1, h2, hCol⟩)))
    s1Slot s1Dir (fun e => (hS1Mem e).1)
    (fun f hf e₁ e₂ hne => conGeo_band1Line_ne_of_pair_ne hn hm r (Finset.mem_filter.mp (hBgSub hf)).1
      (Finset.mem_filter.mp (hS1Mem e₁).1).2 (fun h => hne (hS1Inj h)))
    pLo hpLo0 (B_w := 2 * C_pt * (m₁ : ℝ)) (E_base := C_e0 * V) (E'_base := S_sav)
    (B_pinAny := S_sav) (B_pinLow := S_sav / (RB2 : ℝ)) (B_pinB1 := S_sav / (RB2 : ℝ)) (B_pinColPair := S_sav) (B_collWit := S_sav / (RB2 : ℝ))
    (mul_nonneg (mul_nonneg zero_le_two hCpt0_b9) (Nat.cast_nonneg _)) (mul_nonneg hCe0_0 hV0) hSsav0 hSsav0 (div_nonneg hSsav0 (Nat.cast_nonneg _)) (div_nonneg hSsav0 (Nat.cast_nonneg _)) hSsav0 (div_nonneg hSsav0 (Nat.cast_nonneg _))
    hPtWtSum hDegBase hBase0 hBaseNE
    (fun i hi w₁ w₂ hne hPOk => le_trans (hPinAnyRaw i hi w₁ w₂ hne hPOk) hPinAnySav)
    (fun i hi w₁ w₂ hne hLow => le_trans (hPinLowRaw i hi w₁ w₂ hne hLow) hPinLowSav)
    (fun i hi l => le_trans (hPinB1Raw i (Finset.mem_union_left _ hi) l) hPinLowSav)
    (fun j₁ hj1 i₂ hi2 hne w₂ hw2 => by
      have hw2E : match r with | .tier0 v z _ => w₂ ≠ v ∧ w₂ ≠ z | .tier1 _ z _ => w₂ ≠ z | .tier2 _ _ _ => True := by
        cases r <;> simp [exclExtra] at hw2 ⊢; exact hw2; exact hw2
      have hSub5 : I_base.filter (fun fw => fw.1 (midSlot j₁) ≠ w₂ ∧ fw.1 i₂ ≠ w₂ ∧ Collinear (Process.toZ (fw.1 (midSlot j₁))) (Process.toZ (fw.1 i₂)) (Process.toZ w₂)) ⊆
          I_base.filter (fun fw => ¬ IsConBaseBadPart0 r P_new fw.1 ∧ fw.1 (midSlot j₁) ≠ w₂ ∧ fw.1 i₂ ≠ w₂ ∧ Collinear (Process.toZ (fw.1 (midSlot j₁))) (Process.toZ (fw.1 i₂)) (Process.toZ w₂)) := fun fw hfw => by
        rcases Finset.mem_filter.mp hfw with ⟨hI, hC⟩
        have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp hI).1).1
        exact Finset.mem_filter.mpr ⟨hI, fun h0 => (Finset.mem_filter.mp (hBgSub hfB)).2.2 (Or.inl h0), hC⟩
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub5 fun _ _ _ => Finset.prod_nonneg fun _ _ => hpLo0 _)
        (le_trans (hPinColRaw j₁ hj1 i₂ hi2 hne w₂ hw2E) hPinColSav))
    (fun e₀ I_sub hS hR hU => le_trans (hColl0 e₀ I_sub hS hR hU) hCollSav)
  let I_6 := I_base.sigma fun fw => ((extraPairs_6 fw.1 fw.2).filter fun pr => seqGridWitActive spec st₀ A_win pr.1 ∧ seqGridWitActive spec st₀ A_win pr.2) ×ˢ ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))
  -- **Loss 7 (`D5` preClosedEvent, active only when `k₀ > 0`)**:
  let L_fam7 : Finset (Fin (2 * r.pathLen + 1) × PaperBand1DirIdx p.R0) :=
    (r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))) ×ˢ (Finset.univ : Finset (PaperBand1DirIdx p.R0))
  let extraWits_7 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (_ : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
    if k₀ = 0 then ∅ else
      (r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).biUnion fun i =>
        ((Finset.univ : Finset (PaperBand1DirIdx p.R0)).filter fun d_i => st₀.lineState (band1LineOfPtDir d_i (f i)) = 1).biUnion fun d_i =>
          seqGridCandWit spec st₀ m₁ (band1LineOfPtDir d_i (f i)) {f i}
  have hL7 := seqGrid_lossSingleBand1_partialExpect_le (d_max := d) hn st₀ A_win r.freeOpenSlots P_new Base_good
    (fun f hf => ⟨(hBgGeo f hf).1, (hBgGeo f hf).2.2⟩) s1Slot s1Dir (fun e => (hS1Mem e).1) L_fam7
    (fun sd hsd => (Finset.mem_product.mp hsd).1) extraWits_7
    (fun f _ _ u hu => by
      dsimp only [extraWits_7] at hu; split_ifs at hu with hkZ
      · exact absurd hu (Finset.notMem_empty _)
      · rcases Finset.mem_biUnion.mp hu with ⟨i, hi, h1⟩; rcases Finset.mem_biUnion.mp h1 with ⟨d_i, _, hIn⟩
        refine ⟨(i, d_i), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, hIn, fun e => Fin.elim0 (hS1Pos hkZ ▸ e)⟩)
    (wtC := 1) zero_le_one pLo hpLo0 (B_b1 := C_b1_late * ε_win) (E_base := C_e0 * V) (E'_base := S_sav) (B_pinB1 := S_sav) (B_collWit := S_sav)
    (mul_nonneg hCb10_pre hEps0_b9) (mul_nonneg hCe0_0 hV0) hSsav0 hSsav0 hSsav0
    (fun f _ sd _ => le_trans (hWitSumAll _ _) (mul_le_mul_of_nonneg_left hm₁DivEps hCb10_pre))
    (by clear * - hDegBase; omega) hBase0 hBaseNE (fun i hi l => le_trans (hPinB1Raw i hi l) (le_trans hPinLowSav hSavDivRB2))
    (fun e₀ I_sub hS hR hU => le_trans (hColl0 e₀ I_sub hS hR hU) (le_trans hCollSav hSavDivRB2))
  let I_7 := I_base.sigma fun fw => ((extraWits_7 fw.1 fw.2).filter (seqGridWitActive spec st₀ A_win)) ×ˢ (Finset.univ : Finset Bool)
  -- Compile all 9 polynomials via `compile_seqGrid_lower_base_and_losses`:
  let ed_dbl : (Σ _ : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁),
      (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁ × SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) × (Bool × Bool)) →
      Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) :=
    fun x => (if h1 : seqGridWitActive spec st₀ A_win x.2.1.1 then {loWitCoord spec st₀ m₁ A_win x.2.2.1 x.2.1.1 h1} else ∅) ∪
      ((if h2 : seqGridWitActive spec st₀ A_win x.2.1.2 then {loWitCoord spec st₀ m₁ A_win x.2.2.2 x.2.1.2 h2} else ∅) ∪
        seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts x.1.1) x.1.2)
  let I_loss : Fin 8 → Finset (StkLoLossIdx n p.R0 r.pathLen m₁ m_l1) :=
    ![I_0.image Sum.inl, I_1.image (Sum.inr ∘ Sum.inl), I_2.image (Sum.inr ∘ Sum.inl), I_3.image (Sum.inr ∘ Sum.inr),
      I_4.image (Sum.inr ∘ Sum.inl), I_5.image (Sum.inr ∘ Sum.inl), I_6.image (Sum.inr ∘ Sum.inr), I_7.image (Sum.inr ∘ Sum.inl)]
  let wt_loss : Fin 8 → StkLoLossIdx n p.R0 r.pathLen m₁ m_l1 → ℝ :=
    ![fun _ => (1 : ℝ), fun _ => (m_l1 : ℝ), fun _ => (m_l0 : ℝ), fun _ => scaleRej,
      fun _ => (1 : ℝ), fun _ => (1 : ℝ), fun _ => (1 : ℝ), fun _ => (1 : ℝ)]
  let edge_loss : Fin 8 → StkLoLossIdx n p.R0 r.pathLen m₁ m_l1 → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) :=
    fun _ x => match x with | Sum.inl y => ed_0 y | Sum.inr (Sum.inl y) => ed_single y | Sum.inr (Sum.inr y) => ed_dbl y
  let edgeBase := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
    seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2
  rcases conSeq_compile_seqGrid_lower_base_and_losses_ex spec st₀ n k₀ m₁ (N - k₀) A_win hDisjCells L_lo L_mid
    (m_l1 := m_l1) (K_loss := 8) (d_max := d) Base_good (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    placedNewPts (fun f _ => by have h1 : (placedNewPts f).card ≤ P_new.card := Finset.card_image_le; clear * - h1 hDegBase; omega)
    reqLine1 excl1 I_loss wt_loss (fun j _ _ => by fin_cases j <;> dsimp [wt_loss] <;> first | exact zero_le_one | exact Nat.cast_nonneg _ | exact hScale0_b9)
    edge_loss (fun j a ha => by
      have hCardB : ∀ f ∈ Base_good, ∀ w, (seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts f) w).card ≤ P_new.card + m_l1 := fun _ _ _ =>
        le_trans (seqGridLoBaseEdge_card_le spec st₀ m₁ A_win _ _) (Nat.add_le_add_right Finset.card_image_le _)
      have hSing : ∀ (P : Prop) [Decidable P] (v : P → Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))),
          (if h : P then ({v h} : Finset _) else ∅).card ≤ 1 := fun P _ v => by split_ifs <;> simp
      have h10 : P_new.card + m_l1 + 1 ≤ d := le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) hDegBase
      have h11 : 1 + (P_new.card + m_l1) ≤ d := by rw [Nat.add_comm]; exact h10
      have h12 : 1 + (1 + (P_new.card + m_l1)) ≤ d := by rw [← Nat.add_assoc, Nat.add_comm]; exact hDegBase
      fin_cases j <;> (rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩; have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1).1; dsimp only [edge_loss, ed_0, ed_single, ed_dbl])
      · exact le_trans (Finset.card_insert_le _ _) (le_trans (Nat.add_le_add_right (hCardB _ hfB y.1.2) 1) h10)
      · exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add (hSing _ _) (hCardB _ hfB y.1.2)) h11)
      · exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add (hSing _ _) (hCardB _ hfB y.1.2)) h11)
      · exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add (hSing _ _) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add (hSing _ _) (hCardB _ hfB y.1.2)))) h12)
      · exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add (hSing _ _) (hCardB _ hfB y.1.2)) h11)
      · exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add (hSing _ _) (hCardB _ hfB y.1.2)) h11)
      · exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add (hSing _ _) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add (hSing _ _) (hCardB _ hfB y.1.2)))) h12)
      · exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add (hSing _ _) (hCardB _ hfB y.1.2)) h11)) with
    ⟨H_lo, w_lo, hCompW0, hCompDeg, hCompPE0_raw, hCompPELoss_raw, hCompEval⟩
  have hCompPE0 : ∀ (pLo : Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)) → ℝ)
      (A : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))),
      partialExpect pLo (H_lo 0) (w_lo 0) A =
        ∑ fw ∈ I_base.filter (fun fw => A ⊆ edgeBase fw), (1 : ℝ) * ∏ i ∈ edgeBase fw \ A, pLo i := fun pLo A =>
    (hCompPE0_raw I_base edgeBase (fun fw => by
      simp only [I_base, Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, candWit1, placedNewPts, and_assoc]) (fun _ => rfl) pLo A).trans
      (Finset.sum_congr (by ext fw; simp only [Finset.mem_filter]) fun _ _ => rfl)
  have hCompPELoss : ∀ (j : Fin 8) (pLo : Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)) → ℝ)
      (A : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))),
      partialExpect pLo (H_lo j.succ) (w_lo j.succ) A =
        ∑ a ∈ (I_loss j).filter (fun a => A ⊆ edge_loss j a), wt_loss j a * ∏ i ∈ edge_loss j a \ A, pLo i := fun j pLo A =>
    (hCompPELoss_raw j pLo A).trans (Finset.sum_congr (by ext a; simp only [Finset.mem_filter]) fun _ _ => rfl)
  let E_lo : Fin (8 + 1) → ℝ := fun _ => C_lo_E * V
  let E'_lo : Fin (8 + 1) → ℝ := fun _ => C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V
  -- Uniform algebraic helpers for the 16 loss bounds:
  have hAllSlotsLe : ((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) ≤ 2 * (p.Mstk : ℝ) + 1 := by
    exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hPathLe) 1)
  have hMl1Le : (m_l1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (le_trans hCardMl1 (le_trans (Nat.le_add_left _ _) hCardPlS1))
  have hPNewLe : (P_new.card : ℝ) ≤ 2 * (p.Mstk : ℝ) + 1 := by exact_mod_cast le_trans hPNewLePl (le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hPathLe) 1))
  have hPathLeR : 2 * (r.pathLen : ℝ) + 1 ≤ K_sl := by dsimp only [K_sl]; have hR : (r.pathLen : ℝ) ≤ (p.Mstk : ℝ) := (by exact_mod_cast hPathLe); linarith only [hR, Nat.cast_nonneg (α := ℝ) q.Mfac]
  have hKptsLe : (2 * (r.pathLen : ℝ) + 1) + (m_l1 : ℝ) ≤ K_sl := by have hR : (r.pathLen : ℝ) ≤ (p.Mstk : ℝ) := (by exact_mod_cast hPathLe); dsimp only [K_sl]; linarith only [hR, hMl1Le]
  have hKmpLe : (P_new.card : ℝ) + (m_l1 : ℝ) ≤ K_sl := by dsimp only [K_sl]; linarith only [hPNewLe, hMl1Le]
  have hKptLe : ((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ) ≤ K_sl := by dsimp only [K_sl]; linarith only [hAllSlotsLe, hMl1Le]
  have hMl1LeKsl : (m_l1 : ℝ) ≤ K_sl := by dsimp only [K_sl]; linarith only [hMl1Le, Nat.cast_nonneg (α := ℝ) p.Mstk]
  have hAllLeKsl : ((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) ≤ K_sl := by dsimp only [K_sl]; linarith only [hAllSlotsLe, Nat.cast_nonneg (α := ℝ) q.Mfac]
  have hPNewLeKsl : (P_new.card : ℝ) ≤ K_sl := by dsimp only [K_sl]; linarith only [hPNewLe, Nat.cast_nonneg (α := ℝ) q.Mfac]
  have hMl1LeWt : (m_l1 : ℝ) ≤ wtMax := by
    have hOpLe : r.freeOpenSlots.card ≤ 2 * p.Mstk + 1 := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hPathLe) 1)
    have hS1Le : m_l1 ≤ (2 * p.Mstk + 1) * D := by
      have : S1.card ≤ (2 * p.Mstk + 1) * D := by
        dsimp only [S1]; rw [Finset.card_sigma]
        calc _ ≤ ∑ _i ∈ r.freeOpenSlots, D := Finset.sum_le_sum fun _ _ => Finset.card_le_univ _
          _ = r.freeOpenSlots.card * D := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (2 * p.Mstk + 1) * D := Nat.mul_le_mul_right D hOpLe
      exact le_trans hCardMl1 this
    exact le_trans (by exact_mod_cast hS1Le) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hMl0LeWt : (m_l0 : ℝ) ≤ wtMax := le_trans hCardMl0 (le_trans (le_max_left _ _) (le_max_right _ _))
  have hScaleLeWt : scaleRej ≤ wtMax := le_trans (by dsimp only [scaleRej]; linarith only [mul_nonneg hKsl0_b9 (Nat.cast_nonneg (α := ℝ) D)]) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hOneLeWt : (1 : ℝ) ≤ wtMax := le_max_left _ _
  have hD_pos : (1 : ℝ) ≤ (D : ℝ) := by
    have h1 : 1 ≤ D := by dsimp only [D]; rw [Fintype.card_coe]; exact (paperBand1DirFinset_nonempty_of_one_le p.R0_pos).card_pos
    exact_mod_cast h1
  have hKsl1 : (1 : ℝ) ≤ K_sl := by dsimp only [K_sl]; linarith only [Nat.cast_nonneg (α := ℝ) p.Mstk, Nat.cast_nonneg (α := ℝ) q.Mfac]
  have hDmax1 : (1 : ℝ) ≤ (d : ℝ) := by dsimp [d]; exact_mod_cast (by clear * -; omega : 1 ≤ q.Mfac + 2)
  have hLFam1Card : (L_fam1.card : ℝ) ≤ K_sl * (D : ℝ) :=
    le_trans (Nat.cast_le.mpr (le_trans Finset.card_image_le (by simp))) (le_trans hMl1LeKsl (le_mul_of_one_le_right hKsl0_b9 hD_pos))
  have hLFam2Card : (L_fam2.card : ℝ) ≤ K_sl * (D : ℝ) :=
    le_trans (Nat.cast_le.mpr (le_trans Finset.card_image_le (by simp))) (le_trans hCardMl0 (mul_le_mul_of_nonneg_right (by dsimp only [K_sl]; linarith only [Nat.cast_nonneg (α := ℝ) q.Mfac]) (Nat.cast_nonneg _)))
  have hLFam7Card : (L_fam7.card : ℝ) ≤ K_sl * (D : ℝ) := by
    have h1 : (L_fam7.card : ℝ) = ((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * (D : ℝ) := by
      dsimp only [L_fam7, D]; rw [Finset.card_product, Finset.card_univ]; push_cast; rfl
    rw [h1]; exact mul_le_mul_of_nonneg_right hAllLeKsl (Nat.cast_nonneg _)
  have hPullSum : ∀ {β : Type} [DecidableEq β] (emb : β → StkLoLossIdx n p.R0 r.pathLen m₁ m_l1)
      (hInj : Function.Injective emb) (I : Finset β) (c : ℝ)
      (ed : β → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
      (edL : StkLoLossIdx n p.R0 r.pathLen m₁ m_l1 → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
      (hEd : ∀ y, edL (emb y) = ed y) (A : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
      [DecidablePred (fun a => A ⊆ edL a)] [DecidablePred (fun y => A ⊆ ed y)],
      (∑ a ∈ (I.image emb).filter (fun a => A ⊆ edL a), c * ∏ i ∈ edL a \ A, pLo i) =
      ∑ y ∈ I.filter (fun y => A ⊆ ed y), c * ∏ i ∈ ed y \ A, pLo i := fun emb hInj I c ed edL hEd A _ _ => by
    have hF : (I.image emb).filter (fun a => A ⊆ edL a) = (I.filter (fun y => A ⊆ ed y)).image emb := by
      ext a; simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨⟨y, hy, hEq⟩, hA⟩ => ⟨y, ⟨hy, hEd y ▸ hEq ▸ hA⟩, hEq⟩, fun ⟨y, ⟨hy, hA⟩, hEq⟩ => ⟨⟨y, hy, hEq⟩, hEq ▸ (hEd y).symm ▸ hA⟩⟩
    rw [hF, Finset.sum_image (fun a _ b _ h => hInj h)]; exact Finset.sum_congr rfl fun y _ => by rw [hEd y]
  have hPullSumLe : ∀ {β : Type} [DecidableEq β] (emb : β → StkLoLossIdx n p.R0 r.pathLen m₁ m_l1)
      (hInj : Function.Injective emb) (I : Finset β) (c : ℝ)
      (ed : β → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
      (edL : StkLoLossIdx n p.R0 r.pathLen m₁ m_l1 → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
      (hEd : ∀ y, edL (emb y) = ed y) (A : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
      [DecidablePred (fun a => A ⊆ edL a)] [DecidablePred (fun y => A ⊆ ed y)] {B : ℝ},
      (∑ y ∈ I.filter (fun y => A ⊆ ed y), c * ∏ i ∈ ed y \ A, pLo i) ≤ B →
      (∑ a ∈ (I.image emb).filter (fun a => A ⊆ edL a), c * ∏ i ∈ edL a \ A, pLo i) ≤ B :=
    fun emb hInj I c ed edL hEd A _ _ _ hB => (hPullSum emb hInj I c ed edL hEd A).trans_le hB
  have hCth0 : 0 ≤ C_th := hCth0_b9
  have hCb10 : 0 ≤ C_b1_late := hCb10_b9
  have hCpt0 : 0 ≤ C_pt := hCpt0_b9
  have hCgb0 : 0 ≤ C_gb := hCgb0_b9
  have hCline0 : 0 ≤ C_line := hCline0_b9
  have hCd40 : 0 ≤ C_d4 := hCd40_b9
  have hEps0 : 0 ≤ ε_win := hEps0_b9
  have hKsl0 : 0 ≤ K_sl := le_trans zero_le_one hKsl1
  have hWt0 : 0 ≤ wtMax := le_trans zero_le_one hOneLeWt
  have hKD_ge1 : (1 : ℝ) ≤ K_sl * (D : ℝ) := one_le_mul_of_one_le_of_one_le hKsl1 hD_pos
  have hDK_ge1 : (1 : ℝ) ≤ (D : ℝ) * K_sl := one_le_mul_of_one_le_of_one_le hD_pos hKsl1
  have hCS1 : (1 : ℝ) ≤ C_S := by
    have hSum1 : (1 : ℝ) ≤ C_th + C_b1_late + 2 * C_pt + (K_ref : ℝ) * C_gb * (2 * C_pt) + C_d4 * (2 * C_pt) ^ 2 + (K_ref : ℝ) * C_line * (2 * C_pt) + 1 := by
      linarith only [hCth0, hCb10, hCpt0, mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) K_ref) hCgb0) (mul_nonneg zero_le_two hCpt0),
        mul_nonneg hCd40 (sq_nonneg (2 * C_pt)), mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) K_ref) hCline0) (mul_nonneg zero_le_two hCpt0)]
    have hKD1 : (1 : ℝ) ≤ K_sl * ((D : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hKsl1 (by linarith only [hD_pos])
    dsimp only [C_S]; exact one_le_mul_of_one_le_of_one_le hKD1 hSum1
  have hCS0 : 0 ≤ C_S := le_trans zero_le_one hCS1
  have hSumNN : ∀ (t : ℝ), t ≤ C_th + C_b1_late + 2 * C_pt + (K_ref : ℝ) * C_gb * (2 * C_pt) + C_d4 * (2 * C_pt) ^ 2 + (K_ref : ℝ) * C_line * (2 * C_pt) + 1 →
      0 ≤ t → K_sl * (D : ℝ) * t ≤ C_S := fun t ht ht0 => by
    dsimp only [C_S]
    have hKD : K_sl * (D : ℝ) ≤ K_sl * ((D : ℝ) + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hKsl0
    exact mul_le_mul hKD ht ht0 (mul_nonneg hKsl0 (by linarith only [hD_pos]))
  have hSumOne : ∀ (t : ℝ), t ≤ C_th + C_b1_late + 2 * C_pt + (K_ref : ℝ) * C_gb * (2 * C_pt) + C_d4 * (2 * C_pt) ^ 2 + (K_ref : ℝ) * C_line * (2 * C_pt) + 1 →
      0 ≤ t → K_sl * t ≤ C_S := fun t ht ht0 =>
    le_trans ((le_mul_of_one_le_right (mul_nonneg hKsl0 ht0) hD_pos).trans_eq (by ring)) (hSumNN t ht ht0)
  have hTermGb0 : 0 ≤ (K_ref : ℝ) * C_gb * (2 * C_pt) := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCgb0) (mul_nonneg zero_le_two hCpt0)
  have hTermD40 : 0 ≤ C_d4 * (2 * C_pt) ^ 2 := mul_nonneg hCd40 (sq_nonneg _)
  have hTermLn0 : 0 ≤ (K_ref : ℝ) * C_line * (2 * C_pt) := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCline0) (mul_nonneg zero_le_two hCpt0)
  have hCS_th : K_sl * C_th ≤ C_S := hSumOne C_th (by linarith only [hCb10, hCpt0, hTermGb0, hTermD40, hTermLn0]) hCth0
  have hCS_b1 : K_sl * (D : ℝ) * C_b1_late ≤ C_S := hSumNN C_b1_late (by linarith only [hCth0, hCpt0, hTermGb0, hTermD40, hTermLn0]) hCb10
  have hCS_b1_alone : C_b1_late ≤ C_S := le_trans (le_mul_of_one_le_left hCb10 hKD_ge1) hCS_b1
  have hCS_pt : K_sl * (2 * C_pt) ≤ C_S := hSumOne (2 * C_pt) (by linarith only [hCth0, hCb10, hTermGb0, hTermD40, hTermLn0]) (mul_nonneg zero_le_two hCpt0)
  have hCS_gb : K_sl * ((K_ref : ℝ) * C_gb * (2 * C_pt)) ≤ C_S := hSumOne _ (by linarith only [hCth0, hCb10, hCpt0, hTermD40, hTermLn0]) hTermGb0
  have hCS_d4 : K_sl * (C_d4 * (2 * C_pt) ^ 2) ≤ C_S := hSumOne _ (by linarith only [hCth0, hCb10, hCpt0, hTermGb0, hTermLn0]) hTermD40
  have hCS_line : K_sl * ((K_ref : ℝ) * C_line * (2 * C_pt)) ≤ C_S := hSumOne _ (by linarith only [hCth0, hCb10, hCpt0, hTermGb0, hTermD40]) hTermLn0
  have hCS_line_alone : (K_ref : ℝ) * C_line * (2 * C_pt) ≤ C_S := le_trans (le_mul_of_one_le_left hTermLn0 hKsl1) hCS_line
  have hD_sq1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 + 1 := by linarith only [sq_nonneg (d : ℝ)]
  have hK_cu1 : (1 : ℝ) ≤ K_sl ^ 3 + 1 := by linarith only [pow_nonneg hKsl0 3]
  have hDir_sq1 : (1 : ℝ) ≤ (D : ℝ) ^ 2 + 1 := by linarith only [sq_nonneg (D : ℝ)]
  have hPlo1 : (1 : ℝ) ≤ P_lo := by
    dsimp only [P_lo]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeWt hD_sq1) hK_cu1) hDir_sq1
  have hPlo0 : 0 ≤ P_lo := le_trans zero_le_one hPlo1
  have hP50_0 : 0 ≤ 50 * P_lo * (C_S + 1) ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hPlo0) (sq_nonneg _)
  have hP50e0_0 : 0 ≤ 50 * P_lo * (C_S + 1) ^ 2 * C_e0 := mul_nonneg hP50_0 hCe0_0
  have hMonLePlo : ∀ (w' a' k' d' : ℝ), 0 ≤ w' → w' ≤ wtMax → 0 ≤ a' → a' ≤ (d : ℝ) ^ 2 + 1 →
      0 ≤ k' → k' ≤ K_sl ^ 3 + 1 → 0 ≤ d' → d' ≤ (D : ℝ) ^ 2 + 1 → w' * a' * k' * d' ≤ P_lo := fun _ _ _ _ _ hw ha0 ha hk0 hk hd0 hd =>
    mul_le_mul (mul_le_mul (mul_le_mul hw ha ha0 hWt0) hk hk0 (mul_nonneg hWt0 (le_trans zero_le_one hD_sq1))) hd hd0
      (mul_nonneg (mul_nonneg hWt0 (le_trans zero_le_one hD_sq1)) (le_trans zero_le_one hK_cu1))
  have hSsavLeEpsL : S_sav ≤ C_sav0 * (egloL n) ^ (7 * q.Mfac) * ε_win * V := by
    have hExp : (n : ℝ) ^ (-(p.eta1 / 12)) ≤ ε_win := Real.rpow_le_rpow_of_exponent_le hn1 (by
      dsimp only [δ, γ]; have hM1 : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 66) q.Mfac_ge_66)
      have h32 : p.eta1 / (16 * (q.Mfac : ℝ)) / 2 ≤ p.eta1 / 32 := by rw [div_div]; exact div_le_div_of_nonneg_left p.eta1_pos.le (by norm_num) (by linarith only [hM1])
      linarith only [h32, p.eta1_pos])
    dsimp only [S_sav]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (mul_nonneg hCsav0_0 (pow_nonneg hLPos_b9.le _))) hV0
  have hSavLeEps_op : S_sav ≤ C_sav0 * ε_win * V := hSavLeEps
  have hPToLoss_op : 50 * P_lo * (C_S + 1) ^ 2 * (C_e0 + C_sav0) ≤ C_lo_loss := hPToLoss
  have hEpToE_op : C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win ≤ C_lo_E := hEpToE
  have hLossTo64_op : C_lo_loss * ε_win * V ≤ (1 / 64 : ℝ) * G := hLossTo64
  have hKvCore_op : kvConst d * Real.sqrt ((C_lo_E * V) * (C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V)) * lam ^ d ≤ (1 / 36 : ℝ) * G := hKvCore
  have hBase0_op : (∑ fw ∈ I_base, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2, pLo a) ≤ C_e0 * V := hBase0
  have hScaleEq_op : scaleRej = (1 / 2 : ℝ) * K_sl * (D : ℝ) := rfl
  have hm₁LogDivN_op : ((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ) ≤ ε_win := hm₁LogDivN
  have hEpsLe1_op : ε_win ≤ 1 := hEpsLe1
  clear hSavLeEps hPToLoss hEpToE hLossTo64 hKvCore hBase0 hm₁LogDivN hEpsLe1 hEpLeSav hPinLowSav hCollSav hPinMainSav hColl0
  clear_value P_lo C_S wtMax K_sl scaleRej S_sav V ε_win
  have hFinEmpty : ∀ (val cA cB : ℝ), val ≤ cA * (ε_win * V) + cB * S_sav → 0 ≤ cB →
      cA ≤ 50 * P_lo * (C_S + 1) ^ 2 * C_e0 → cB ≤ 50 * P_lo * (C_S + 1) ^ 2 →
      val ≤ C_lo_loss * ε_win * V := fun val cA cB hV hB0 hA hB => by
    have hSum : cA + cB * C_sav0 ≤ C_lo_loss := le_trans (add_le_add hA (mul_le_mul_of_nonneg_right hB hCsav0_0))
      (le_trans (mul_add (50 * P_lo * (C_S + 1) ^ 2) C_e0 C_sav0).symm.le hPToLoss_op)
    calc val ≤ cA * (ε_win * V) + cB * (C_sav0 * ε_win * V) :=
          le_trans hV (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hSavLeEps_op hB0))
      _ = (cA + cB * C_sav0) * (ε_win * V) := by ring
      _ ≤ C_lo_loss * ε_win * V :=
          (mul_le_mul_of_nonneg_right hSum (mul_nonneg hEps0 hV0)).trans_eq (by ring)
  have hFinNE : ∀ (val cA cB : ℝ), val ≤ cA * (ε_win * V) + cB * S_sav → 0 ≤ cA → 0 ≤ cB →
      cA ≤ 50 * P_lo * (C_S + 1) ^ 2 * C_e0 → cB ≤ 50 * P_lo * (C_S + 1) ^ 2 →
      val ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V := fun val cA cB hV hA0 hB0 hA hB => by
    have hSum : cA + cB * C_sav0 ≤ C_lo_Ep := le_trans (le_trans (add_le_add hA (mul_le_mul_of_nonneg_right hB hCsav0_0))
      (le_trans (mul_add (50 * P_lo * (C_S + 1) ^ 2) C_e0 C_sav0).symm.le hPToLoss_op)) hLossLeEp
    have hE1 : ε_win * V ≤ (egloL n) ^ (7 * q.Mfac) * ε_win * V :=
      (le_mul_of_one_le_left (mul_nonneg hEps0 hV0) (one_le_pow₀ (n := 7 * q.Mfac) hLGe1)).trans_eq (by ring)
    calc val ≤ cA * ((egloL n) ^ (7 * q.Mfac) * ε_win * V) + cB * (C_sav0 * (egloL n) ^ (7 * q.Mfac) * ε_win * V) :=
          le_trans hV (add_le_add (mul_le_mul_of_nonneg_left hE1 hA0) (mul_le_mul_of_nonneg_left hSsavLeEpsL hB0))
      _ = (cA + cB * C_sav0) * ((egloL n) ^ (7 * q.Mfac) * ε_win * V) := by ring
      _ ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V :=
          (mul_le_mul_of_nonneg_right hSum (mul_nonneg (mul_nonneg (pow_nonneg hLPos_b9.le (7 * q.Mfac)) hEps0) hV0)).trans_eq (by ring)
  have hD_le : (d : ℝ) ≤ (d : ℝ) ^ 2 + 1 := by have h1 := sq_nonneg ((d : ℝ) - 1); linarith only [h1]
  have hD_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) hDmax1
  have hK_le_sq : K_sl ≤ K_sl ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hKsl0 hKsl1
  have hK1_le : K_sl ≤ K_sl ^ 3 + 1 := by
    have h1 : K_sl ≤ K_sl ^ 3 := le_trans hK_le_sq (by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hKsl1)
    linarith only [h1]
  have hK2_le : K_sl ^ 2 ≤ K_sl ^ 3 + 1 := by
    have h1 : K_sl ^ 2 ≤ K_sl ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hKsl1
    linarith only [h1]
  have hK3_le : K_sl ^ 3 ≤ K_sl ^ 3 + 1 := le_add_of_nonneg_right zero_le_one
  have hD1_le : (D : ℝ) ≤ (D : ℝ) ^ 2 + 1 := by have h1 := sq_nonneg ((D : ℝ) - 1); linarith only [h1]
  have hD2_le : (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 + 1 := le_add_of_nonneg_right zero_le_one
  have hCS_sq : C_S ≤ (C_S + 1) ^ 2 :=
    le_trans (le_add_of_nonneg_right zero_le_one) (by rw [sq]; exact le_mul_of_one_le_right (add_nonneg hCS0 zero_le_one) (le_add_of_nonneg_left hCS0))
  have hCS2_sq : C_S ^ 2 ≤ (C_S + 1) ^ 2 := pow_le_pow_left₀ hCS0 (le_add_of_nonneg_right zero_le_one) 2
  have h1_sq : (1 : ℝ) ≤ (C_S + 1) ^ 2 := one_le_pow₀ (le_add_of_nonneg_left hCS0)
  have hPloCS_ge : ∀ (c : ℝ), 0 ≤ c → c ≤ 50 → c * P_lo * (C_S + 1) ^ 2 ≤ 50 * P_lo * (C_S + 1) ^ 2 := fun _ _ hc =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hPlo0) (sq_nonneg _)
  have hCS_le_P50 : C_S * C_e0 ≤ 50 * P_lo * (C_S + 1) ^ 2 * C_e0 := by
    have h1 : C_S ≤ P_lo * (C_S + 1) ^ 2 := le_trans hCS_sq (le_mul_of_one_le_left (sq_nonneg _) hPlo1)
    have h2 : C_S ≤ 50 * P_lo * (C_S + 1) ^ 2 := le_trans h1 ((le_mul_of_one_le_left (mul_nonneg hPlo0 (sq_nonneg (C_S + 1))) (by norm_num : (1 : ℝ) ≤ 50)).trans_eq (by ring))
    exact mul_le_mul_of_nonneg_right h2 hCe0_0
  have hWtLePlo : wtMax ≤ P_lo := (hMonLePlo wtMax 1 1 1 hWt0 le_rfl zero_le_one hD_sq1 zero_le_one hK_cu1 zero_le_one hDir_sq1).trans_eq' (by ring)
  have hDLePlo : (d : ℝ) ≤ P_lo := (hMonLePlo 1 (d : ℝ) 1 1 zero_le_one hOneLeWt (Nat.cast_nonneg _) hD_le zero_le_one hK_cu1 zero_le_one hDir_sq1).trans_eq' (by ring)
  have hD34_Sdbl : (((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) *
      C_d4 * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) ^ 2 * Real.log (n : ℝ) ≤ C_S * ε_win := by
    have hEq : (((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) *
        C_d4 * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) ^ 2 * Real.log (n : ℝ) =
        ((((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (C_d4 * (2 * C_pt) ^ 2)) *
        (((m₁ : ℝ) / (n : ℝ)) * (((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ))) := by
      generalize hcd : C_d4 = xcd; generalize hcp : C_pt = xcp; ring
    have hProd : ((m₁ : ℝ) / (n : ℝ)) * (((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) ≤ ε_win :=
      le_trans (mul_le_mul hm₁DivEps hm₁LogDivN_op (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hnPos.le) hLogPos_b9.le) hEps0) (mul_le_of_le_one_left hEps0 hEpsLe1_op)
    rw [hEq]
    exact mul_le_mul (le_trans (mul_le_mul_of_nonneg_right hKptLe hTermD40) hCS_d4) hProd (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hnPos.le) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hnPos.le) hLogPos_b9.le)) hCS0
  have hD34_Sone : (((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) *
      (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) ≤ C_S * ε_win := by
    rw [show (((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) =
      ((((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * ((K_ref : ℝ) * C_line * (2 * C_pt))) * ((m₁ : ℝ) / (n : ℝ)) by
        generalize hcl : C_line = xcl; generalize hcp : C_pt = xcp; ring]
    exact mul_le_mul (le_trans (mul_le_mul_of_nonneg_right hKptLe hTermLn0) hCS_line) hm₁DivEps (div_nonneg (Nat.cast_nonneg _) hnPos.le) hCS0
  -- **ALL 8 EMPTY-SET LOSS BOUNDS (`hLossEmpty`)**:
  have hLossEmpty : ∀ j : Fin 8, partialExpect pLo (H_lo j.succ) (w_lo j.succ) ∅ ≤ C_lo_loss * ε_win * V := fun j => by
    rw [hCompPELoss j pLo ∅]
    fin_cases j
    · change (∑ a ∈ (I_0.image Sum.inl).filter (fun a => ∅ ⊆ edge_loss 0 a), (1 : ℝ) * ∏ i ∈ edge_loss 0 a \ ∅, pLo i) ≤ C_lo_loss * ε_win * V
      rw [hPullSum Sum.inl Sum.inl_injective I_0 1 ed_0 (edge_loss 0) (fun _ => rfl) ∅]
      rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      refine hFinEmpty _ (C_S * C_e0) 0 (le_trans hL0.1 (by
        have h1 := mul_le_mul_of_nonneg_right hKptsLe hCth0
        have h2 := mul_le_mul_of_nonneg_right (le_trans h1 hCS_th) (mul_nonneg hEps0 (mul_nonneg hCe0_0 hV0))
        exact (le_of_eq (by ring)).trans (h2.trans_eq (by ring)))) le_rfl hCS_le_P50 hP50_0
    · change (∑ a ∈ (I_1.image (Sum.inr ∘ Sum.inl)).filter (fun a => ∅ ⊆ edge_loss 1 a), (m_l1 : ℝ) * ∏ i ∈ edge_loss 1 a \ ∅, pLo i) ≤ C_lo_loss * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_1 (m_l1 : ℝ) ed_single (edge_loss 1) (fun _ => rfl) ∅]
      rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      refine hFinEmpty _ (wtMax * C_S * C_e0) (wtMax * K_sl ^ 2 * (D : ℝ)) (le_trans hL1.1 (by
        have hT1 : (L_fam1.card : ℝ) * (C_b1_late * ε_win) * (C_e0 * V) ≤ C_S * C_e0 * (ε_win * V) :=
          (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hLFam1Card hCb10) hCS_b1)
            (mul_nonneg hEps0 (mul_nonneg hCe0_0 hV0))).trans_eq (by ring))
        have hT2 : (L_fam1.card : ℝ) * (m_l1 : ℝ) * S_sav ≤ (K_sl ^ 2 * (D : ℝ)) * S_sav :=
          (mul_le_mul_of_nonneg_right (mul_le_mul hLFam1Card hMl1LeKsl (Nat.cast_nonneg _) (mul_nonneg hKsl0 (Nat.cast_nonneg _))) hSsav0).trans_eq (by ring)
        exact (mul_le_mul hMl1LeWt (add_le_add hT1 hT2) (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCb10 hEps0)) (mul_nonneg hCe0_0 hV0)) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hSsav0)) hWt0).trans_eq (by ring))) (mul_nonneg (mul_nonneg hWt0 (sq_nonneg _)) (Nat.cast_nonneg _))
        (by have h1 : wtMax * C_S ≤ P_lo * (C_S + 1) ^ 2 := mul_le_mul hWtLePlo hCS_sq hCS0 hPlo0
            exact mul_le_mul_of_nonneg_right (le_trans h1 (by linarith only [mul_nonneg hPlo0 (sq_nonneg (C_S + 1))])) hCe0_0)
        (by have hP : wtMax * K_sl ^ 2 * (D : ℝ) ≤ P_lo :=
              (hMonLePlo wtMax 1 (K_sl ^ 2) (D : ℝ) hWt0 le_rfl zero_le_one hD_sq1 (sq_nonneg _) hK2_le (Nat.cast_nonneg _) hD1_le).trans_eq' (by ring)
            exact le_trans (mul_le_mul hP h1_sq zero_le_one hPlo0 |> fun h => (le_of_eq (by ring)).trans h) (by linarith only [mul_nonneg hPlo0 (sq_nonneg (C_S + 1))]))
    · change (∑ a ∈ (I_2.image (Sum.inr ∘ Sum.inl)).filter (fun a => ∅ ⊆ edge_loss 2 a), (m_l0 : ℝ) * ∏ i ∈ edge_loss 2 a \ ∅, pLo i) ≤ C_lo_loss * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_2 (m_l0 : ℝ) ed_single (edge_loss 2) (fun _ => rfl) ∅]
      rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      refine hFinEmpty _ (wtMax * C_S * C_e0) (wtMax * K_sl ^ 2 * (D : ℝ)) (le_trans hL2.1 (by
        have hT1 : (L_fam2.card : ℝ) * (C_b1_late * ε_win) * (C_e0 * V) ≤ C_S * C_e0 * (ε_win * V) :=
          (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hLFam2Card hCb10) hCS_b1)
            (mul_nonneg hEps0 (mul_nonneg hCe0_0 hV0))).trans_eq (by ring))
        have hT2 : (L_fam2.card : ℝ) * (m_l1 : ℝ) * S_sav ≤ (K_sl ^ 2 * (D : ℝ)) * S_sav :=
          (mul_le_mul_of_nonneg_right (mul_le_mul hLFam2Card hMl1LeKsl (Nat.cast_nonneg _) (mul_nonneg hKsl0 (Nat.cast_nonneg _))) hSsav0).trans_eq (by ring)
        exact (mul_le_mul hMl0LeWt (add_le_add hT1 hT2) (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCb10 hEps0)) (mul_nonneg hCe0_0 hV0)) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hSsav0)) hWt0).trans_eq (by ring))) (mul_nonneg (mul_nonneg hWt0 (sq_nonneg _)) (Nat.cast_nonneg _))
        (by have h1 : wtMax * C_S ≤ P_lo * (C_S + 1) ^ 2 := mul_le_mul hWtLePlo hCS_sq hCS0 hPlo0
            exact mul_le_mul_of_nonneg_right (le_trans h1 (by linarith only [mul_nonneg hPlo0 (sq_nonneg (C_S + 1))])) hCe0_0)
        (by have hP : wtMax * K_sl ^ 2 * (D : ℝ) ≤ P_lo :=
              (hMonLePlo wtMax 1 (K_sl ^ 2) (D : ℝ) hWt0 le_rfl zero_le_one hD_sq1 (sq_nonneg _) hK2_le (Nat.cast_nonneg _) hD1_le).trans_eq' (by ring)
            exact le_trans (mul_le_mul hP h1_sq zero_le_one hPlo0 |> fun h => (le_of_eq (by ring)).trans h) (by linarith only [mul_nonneg hPlo0 (sq_nonneg (C_S + 1))]))
    · change (∑ a ∈ (I_3.image (Sum.inr ∘ Sum.inr)).filter (fun a => ∅ ⊆ edge_loss 3 a), scaleRej * ∏ i ∈ edge_loss 3 a \ ∅, pLo i) ≤ C_lo_loss * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) I_3 scaleRej ed_dbl (edge_loss 3) (fun _ => rfl) ∅]
      rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      refine hFinEmpty _ (wtMax * C_S ^ 2 * C_e0) (9 * wtMax * (d : ℝ) ^ 2 * K_sl ^ 2 * (D : ℝ) ^ 2 * C_S) (by
        have hL3' := hL3.1; simp only [mul_one] at hL3'; refine le_trans hL3' ?_
        have hT1 : ((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * (C_b1_late * ε_win) ^ 2 * (C_e0 * V) ≤ C_S ^ 2 * C_e0 * (ε_win * V) := by
          have h1 : ((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * C_b1_late ≤ C_S :=
            le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKmpLe (Nat.cast_nonneg _)) hCb10) hCS_b1
          have h2 : (((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * C_b1_late) * C_b1_late ≤ C_S ^ 2 := by
            rw [sq]; exact mul_le_mul h1 hCS_b1_alone hCb10 hCS0
          have hEpsSq : ε_win ^ 2 ≤ ε_win := by rw [sq]; exact mul_le_of_le_one_left hEps0 hEpsLe1_op
          exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (mul_le_mul h2 hEpsSq (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hCe0_0 hV0)).trans_eq (by ring))
        have hT2 : (2 * (D : ℝ) * (d : ℝ) * (C_b1_late * ε_win) + (d : ℝ) ^ 2) * ((D : ℝ) * (2 * (P_new.card : ℝ) * (m_l1 : ℝ) + (m_l1 : ℝ) ^ 2) * S_sav) ≤ (9 * (d : ℝ) ^ 2 * K_sl ^ 2 * (D : ℝ) ^ 2 * C_S) * S_sav := by
          have hA : 2 * (D : ℝ) * (d : ℝ) * (C_b1_late * ε_win) + (d : ℝ) ^ 2 ≤ 3 * (d : ℝ) ^ 2 * (D : ℝ) * C_S := by
            have h1 : C_b1_late * ε_win ≤ C_S := le_trans (mul_le_of_le_one_right hCb10 hEpsLe1_op) hCS_b1_alone
            have hTerm1 : 2 * (D : ℝ) * (d : ℝ) * (C_b1_late * ε_win) ≤ 2 * (d : ℝ) ^ 2 * (D : ℝ) * C_S :=
              (mul_le_mul (mul_le_mul_of_nonneg_left hD_le_sq (mul_nonneg zero_le_two (Nat.cast_nonneg D))) h1 (mul_nonneg hCb10 hEps0) (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg D)) (sq_nonneg (d : ℝ)))).trans_eq (by ring)
            have hTerm2 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 * (D : ℝ) * C_S :=
              (le_mul_of_one_le_right (sq_nonneg (d : ℝ)) (one_le_mul_of_one_le_of_one_le hD_pos hCS1)).trans_eq (by ring)
            linarith only [hTerm1, hTerm2]
          have hB : (D : ℝ) * (2 * (P_new.card : ℝ) * (m_l1 : ℝ) + (m_l1 : ℝ) ^ 2) ≤ 3 * (D : ℝ) * K_sl ^ 2 := by
            have h1 : (P_new.card : ℝ) * (m_l1 : ℝ) ≤ K_sl ^ 2 := by rw [sq]; exact mul_le_mul hPNewLeKsl hMl1LeKsl (Nat.cast_nonneg _) hKsl0
            have h2 : (m_l1 : ℝ) ^ 2 ≤ K_sl ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hMl1LeKsl 2
            exact (mul_le_mul_of_nonneg_left (show 2 * (P_new.card : ℝ) * (m_l1 : ℝ) + (m_l1 : ℝ) ^ 2 ≤ 3 * K_sl ^ 2 by linarith only [h1, h2]) (Nat.cast_nonneg D)).trans_eq (by ring)
          exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (mul_le_mul hA hB (mul_nonneg (Nat.cast_nonneg D) (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _))) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg _)) hCS0)) hSsav0).trans_eq (by ring))
        exact (mul_le_mul hScaleLeWt (add_le_add hT1 hT2) (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)) (mul_nonneg hCe0_0 hV0)) (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (mul_nonneg hCb10 hEps0)) (sq_nonneg _)) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _))) hSsav0))) hWt0).trans_eq (by ring)) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hWt0) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) hCS0)
        (by have h1 : wtMax * C_S ^ 2 ≤ P_lo * (C_S + 1) ^ 2 := mul_le_mul hWtLePlo hCS2_sq (sq_nonneg _) hPlo0
            exact mul_le_mul_of_nonneg_right (le_trans h1 (by linarith only [mul_nonneg hPlo0 (sq_nonneg (C_S + 1))])) hCe0_0)
        (by have hP := hMonLePlo wtMax ((d : ℝ) ^ 2) (K_sl ^ 2) ((D : ℝ) ^ 2) hWt0 le_rfl (sq_nonneg _) (le_add_of_nonneg_right zero_le_one) (sq_nonneg _) hK2_le (sq_nonneg _) hD2_le
            have h1 := mul_le_mul hP hCS_sq hCS0 hPlo0
            exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 9)).trans (by linarith only [mul_nonneg hPlo0 (sq_nonneg (C_S + 1))])))
    · change (∑ a ∈ (I_4.image (Sum.inr ∘ Sum.inl)).filter (fun a => ∅ ⊆ edge_loss 4 a), (1 : ℝ) * ∏ i ∈ edge_loss 4 a \ ∅, pLo i) ≤ C_lo_loss * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_4 1 ed_single (edge_loss 4) (fun _ => rfl) ∅]
      rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      refine hFinEmpty _ (C_S * C_e0) 0 (le_trans hL4.1 (by
        have h1 := le_trans (mul_le_mul_of_nonneg_right hPathLeR (mul_nonneg zero_le_two hCpt0)) hCS_pt
        exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right h1 (mul_nonneg hEps0 (mul_nonneg hCe0_0 hV0))).trans_eq (by ring)))) le_rfl hCS_le_P50 hP50_0
    · change (∑ a ∈ (I_5.image (Sum.inr ∘ Sum.inl)).filter (fun a => ∅ ⊆ edge_loss 5 a), (1 : ℝ) * ∏ i ∈ edge_loss 5 a \ ∅, pLo i) ≤ C_lo_loss * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_5 1 ed_single (edge_loss 5) (fun _ => rfl) ∅]
      rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      refine hFinEmpty _ (C_S * C_e0) 0 (le_trans hL5.1 (by
        have h1 := le_trans (mul_le_mul_of_nonneg_right hPathLeR hTermGb0) hCS_gb
        exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right h1 (mul_nonneg hEps0 (mul_nonneg hCe0_0 hV0))).trans_eq (by ring)))) le_rfl hCS_le_P50 hP50_0
    · change (∑ a ∈ (I_6.image (Sum.inr ∘ Sum.inr)).filter (fun a => ∅ ⊆ edge_loss 6 a), (1 : ℝ) * ∏ i ∈ edge_loss 6 a \ ∅, pLo i) ≤ C_lo_loss * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) I_6 1 ed_dbl (edge_loss 6) (fun _ => rfl) ∅]
      rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      refine hFinEmpty _ (3 * (d : ℝ) * C_S * C_e0) (2 * (d : ℝ) ^ 2 * K_sl ^ 3) (le_trans hL6.1 (by
        have hT1 : (((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) *
            C_d4 * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) ^ 2 * Real.log (n : ℝ) * (C_e0 * V) ≤ C_S * C_e0 * (ε_win * V) :=
          (mul_le_mul_of_nonneg_right hD34_Sdbl (mul_nonneg hCe0_0 hV0)).trans_eq (by ring)
        have hT2 : 2 * (d : ℝ) * ((((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) *
            (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ))) * (C_e0 * V) ≤ (2 * (d : ℝ) * C_S * C_e0) * (ε_win * V) :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD34_Sone (mul_nonneg zero_le_two (Nat.cast_nonneg d))) (mul_nonneg hCe0_0 hV0)).trans_eq (by ring)
        have hT3 : (d : ℝ) ^ 2 * ((m_l1 : ℝ) * ((((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) ^ 2 + (m_l1 : ℝ))) * (S_sav / (RB2 : ℝ)) ≤ (2 * (d : ℝ) ^ 2 * K_sl ^ 3) * S_sav := by
          have hK2 : ((((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) ^ 2 + (m_l1 : ℝ)) ≤ 2 * K_sl ^ 2 := by
            have ha := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hKptLe 2
            have hb : (m_l1 : ℝ) ≤ K_sl ^ 2 := le_trans hMl1LeKsl hK_le_sq
            linarith only [ha, hb]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hMl1LeKsl hK2 (add_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hKsl0) (sq_nonneg (d : ℝ))) hSavDivRB2 (div_nonneg hSsav0 (Nat.cast_nonneg _)) (mul_nonneg (sq_nonneg _) (mul_nonneg hKsl0 (mul_nonneg zero_le_two (sq_nonneg _))))).trans_eq (by ring)
        have h1d : C_S * C_e0 * (ε_win * V) ≤ ((d : ℝ) * C_S * C_e0) * (ε_win * V) :=
          (le_mul_of_one_le_left (mul_nonneg (mul_nonneg hCS0 hCe0_0) (mul_nonneg hEps0 hV0)) hDmax1).trans_eq (by ring)
        exact (add_le_add (add_le_add (le_trans hT1 h1d) hT2) hT3).trans_eq (by ring))) (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (pow_nonneg hKsl0 3))
        (by have h1 : (d : ℝ) * C_S ≤ P_lo * (C_S + 1) ^ 2 := mul_le_mul hDLePlo hCS_sq hCS0 hPlo0
            have h2 : 3 * (d : ℝ) * C_S ≤ 50 * P_lo * (C_S + 1) ^ 2 := by linarith only [h1, mul_nonneg hPlo0 (sq_nonneg (C_S + 1))]
            exact mul_le_mul_of_nonneg_right h2 hCe0_0)
        (by have hP : (d : ℝ) ^ 2 * K_sl ^ 3 ≤ P_lo :=
              (hMonLePlo 1 ((d : ℝ) ^ 2) (K_sl ^ 3) 1 zero_le_one hOneLeWt (sq_nonneg _) (le_add_of_nonneg_right zero_le_one) (pow_nonneg hKsl0 3) hK3_le zero_le_one hDir_sq1).trans_eq' (by ring)
            have h1 : (d : ℝ) ^ 2 * K_sl ^ 3 ≤ P_lo * (C_S + 1) ^ 2 := (le_of_eq (by ring)).trans (mul_le_mul hP h1_sq zero_le_one hPlo0)
            linarith only [h1, mul_nonneg hPlo0 (sq_nonneg (C_S + 1))])
    · change (∑ a ∈ (I_7.image (Sum.inr ∘ Sum.inl)).filter (fun a => ∅ ⊆ edge_loss 7 a), (1 : ℝ) * ∏ i ∈ edge_loss 7 a \ ∅, pLo i) ≤ C_lo_loss * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_7 1 ed_single (edge_loss 7) (fun _ => rfl) ∅]
      rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      refine hFinEmpty _ (C_S * C_e0) (K_sl ^ 2 * (D : ℝ)) (le_trans hL7.1 (by
        rw [one_mul]
        have hT1 : (L_fam7.card : ℝ) * (C_b1_late * ε_win) * (C_e0 * V) ≤ C_S * C_e0 * (ε_win * V) :=
          (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hLFam7Card hCb10) hCS_b1)
            (mul_nonneg hEps0 (mul_nonneg hCe0_0 hV0))).trans_eq (by ring))
        have hT2 : (L_fam7.card : ℝ) * (m_l1 : ℝ) * S_sav ≤ (K_sl ^ 2 * (D : ℝ)) * S_sav :=
          (mul_le_mul_of_nonneg_right (mul_le_mul hLFam7Card hMl1LeKsl (Nat.cast_nonneg _) (mul_nonneg hKsl0 (Nat.cast_nonneg _))) hSsav0).trans_eq (by ring)
        linarith only [hT1, hT2])) (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hCS_le_P50
        (by have hP : K_sl ^ 2 * (D : ℝ) ≤ P_lo :=
              (hMonLePlo 1 1 (K_sl ^ 2) (D : ℝ) zero_le_one hOneLeWt zero_le_one hD_sq1 (sq_nonneg _) hK2_le (Nat.cast_nonneg _) hD1_le).trans_eq' (by ring)
            have h1 : K_sl ^ 2 * (D : ℝ) ≤ P_lo * (C_S + 1) ^ 2 := (le_of_eq (by ring)).trans (mul_le_mul hP h1_sq zero_le_one hPlo0)
            linarith only [h1, mul_nonneg hPlo0 (sq_nonneg (C_S + 1))])
  -- **ALL 8 NONEMPTY-`A` LOSS BOUNDS (`hLossNE`)**:
  have hLossNE : ∀ j : Fin 8, ∀ A : Finset _, A.Nonempty → partialExpect pLo (H_lo j.succ) (w_lo j.succ) A ≤ E'_lo j.succ := fun j A hANE => by
    rw [hCompPELoss j pLo A]
    have hDKS_le : (d : ℝ) * K_sl + C_S ≤ 50 * P_lo * (C_S + 1) ^ 2 := by
      have hP1 : (d : ℝ) * K_sl ≤ P_lo :=
        (hMonLePlo 1 (d : ℝ) K_sl 1 zero_le_one hOneLeWt (Nat.cast_nonneg _) hD_le hKsl0 hK1_le zero_le_one hDir_sq1).trans_eq' (by ring)
      have h1 : (d : ℝ) * K_sl ≤ P_lo * (C_S + 1) ^ 2 := (le_of_eq (by ring)).trans (mul_le_mul hP1 h1_sq zero_le_one hPlo0)
      have h2 : C_S ≤ P_lo * (C_S + 1) ^ 2 := le_trans hCS_sq (le_mul_of_one_le_left (sq_nonneg _) hPlo1)
      linarith only [h1, h2, mul_nonneg hPlo0 (sq_nonneg (C_S + 1))]
    have hWtDKD_le : wtMax * ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) ≤ 50 * P_lo * (C_S + 1) ^ 2 := by
      have hP1 := hMonLePlo wtMax (d : ℝ) K_sl (D : ℝ) hWt0 le_rfl (Nat.cast_nonneg _) hD_le hKsl0 hK1_le (Nat.cast_nonneg _) hD1_le
      have hP2 : wtMax * (d : ℝ) ≤ P_lo :=
        (hMonLePlo wtMax (d : ℝ) 1 1 hWt0 le_rfl (Nat.cast_nonneg _) hD_le zero_le_one hK_cu1 zero_le_one hDir_sq1).trans_eq' (by ring)
      have h1 : wtMax * ((d : ℝ) * K_sl * (D : ℝ)) ≤ P_lo * (C_S + 1) ^ 2 := (le_of_eq (by ring)).trans (mul_le_mul hP1 h1_sq zero_le_one hPlo0)
      have h2 : wtMax * C_S ≤ P_lo * (C_S + 1) ^ 2 := mul_le_mul hWtLePlo hCS_sq hCS0 hPlo0
      have h3 : wtMax * (d : ℝ) ≤ P_lo * (C_S + 1) ^ 2 := (le_of_eq (by ring)).trans (mul_le_mul hP2 h1_sq zero_le_one hPlo0)
      have hEq : wtMax * ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) = wtMax * ((d : ℝ) * K_sl * (D : ℝ)) + wtMax * C_S + wtMax * (d : ℝ) := by ring
      linarith only [hEq, h1, h2, h3, mul_nonneg hPlo0 (sq_nonneg (C_S + 1))]
    fin_cases j
    · change (∑ a ∈ (I_0.image Sum.inl).filter (fun a => A ⊆ edge_loss 0 a), (1 : ℝ) * ∏ i ∈ edge_loss 0 a \ A, pLo i) ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V
      rw [hPullSum Sum.inl Sum.inl_injective I_0 1 ed_0 (edge_loss 0) (fun _ => rfl) A]
      refine hFinNE _ 0 ((d : ℝ) * K_sl + C_S) (le_trans (hL0.2 A hANE) (by
        rw [zero_mul, zero_add]
        have hB1 : max ((2 * (r.pathLen : ℝ) + 1) * S_sav + (m_l1 : ℝ) * S_sav) S_sav ≤ K_sl * S_sav := max_le
          ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hKptsLe hSsav0)) (le_mul_of_one_le_left hSsav0 hKsl1)
        have hB2 : ((2 * (r.pathLen : ℝ) + 1) + (m_l1 : ℝ)) * (C_th * ε_win) ≤ C_S :=
          (le_of_eq (by simp only [mul_assoc])).trans (le_trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hKptsLe hCth0) hCS_th) hEps0) (mul_le_of_le_one_right hCS0 hEpsLe1_op))
        have hM1 := mul_le_mul_of_nonneg_left hB1 (Nat.cast_nonneg d); simp only [← mul_assoc] at hM1
        have hM2 := mul_le_mul_of_nonneg_right hB2 hSsav0
        linarith only [hM1, hM2, show ((d : ℝ) * K_sl + C_S) * S_sav = (d : ℝ) * K_sl * S_sav + C_S * S_sav by ring])) le_rfl (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hKsl0) hCS0) hP50e0_0 hDKS_le
    · change (∑ a ∈ (I_1.image (Sum.inr ∘ Sum.inl)).filter (fun a => A ⊆ edge_loss 1 a), (m_l1 : ℝ) * ∏ i ∈ edge_loss 1 a \ A, pLo i) ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_1 (m_l1 : ℝ) ed_single (edge_loss 1) (fun _ => rfl) A]
      refine hFinNE _ 0 (wtMax * ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ))) (le_trans (hL1.2 A hANE) (by
        rw [zero_mul, zero_add]
        have hB1 : max ((L_fam1.card : ℝ) * S_sav) S_sav ≤ (K_sl * (D : ℝ)) * S_sav := max_le (mul_le_mul_of_nonneg_right hLFam1Card hSsav0) (le_mul_of_one_le_left hSsav0 hKD_ge1)
        have hB2 : (L_fam1.card : ℝ) * (C_b1_late * ε_win) ≤ C_S :=
          (le_of_eq (by rw [← mul_assoc])).trans (le_trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hLFam1Card hCb10) hCS_b1) hEps0) (mul_le_of_le_one_right hCS0 hEpsLe1_op))
        have hIn : (d : ℝ) * max ((L_fam1.card : ℝ) * S_sav) S_sav + ((L_fam1.card : ℝ) * (C_b1_late * ε_win) + (d : ℝ)) * S_sav ≤ ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) * S_sav := by
          have hM1 := mul_le_mul_of_nonneg_left hB1 (Nat.cast_nonneg d); simp only [← mul_assoc] at hM1
          have hM2 := mul_le_mul_of_nonneg_right (add_le_add hB2 (le_refl (d : ℝ))) hSsav0
          linarith only [hM1, hM2, show ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) * S_sav = (d : ℝ) * K_sl * (D : ℝ) * S_sav + (C_S + (d : ℝ)) * S_sav by ring]
        exact (mul_le_mul hMl1LeWt hIn (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_trans hSsav0 (le_max_right _ _))) (mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCb10 hEps0)) (Nat.cast_nonneg _)) hSsav0)) hWt0).trans_eq (by ring))) le_rfl (mul_nonneg hWt0 (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKsl0) (Nat.cast_nonneg _)) hCS0) (Nat.cast_nonneg _))) hP50e0_0 hWtDKD_le
    · change (∑ a ∈ (I_2.image (Sum.inr ∘ Sum.inl)).filter (fun a => A ⊆ edge_loss 2 a), (m_l0 : ℝ) * ∏ i ∈ edge_loss 2 a \ A, pLo i) ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_2 (m_l0 : ℝ) ed_single (edge_loss 2) (fun _ => rfl) A]
      refine hFinNE _ 0 (wtMax * ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ))) (le_trans (hL2.2 A hANE) (by
        rw [zero_mul, zero_add]
        have hB1 : max ((L_fam2.card : ℝ) * S_sav) S_sav ≤ (K_sl * (D : ℝ)) * S_sav := max_le (mul_le_mul_of_nonneg_right hLFam2Card hSsav0) (le_mul_of_one_le_left hSsav0 hKD_ge1)
        have hB2 : (L_fam2.card : ℝ) * (C_b1_late * ε_win) ≤ C_S :=
          (le_of_eq (by rw [← mul_assoc])).trans (le_trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hLFam2Card hCb10) hCS_b1) hEps0) (mul_le_of_le_one_right hCS0 hEpsLe1_op))
        have hIn : (d : ℝ) * max ((L_fam2.card : ℝ) * S_sav) S_sav + ((L_fam2.card : ℝ) * (C_b1_late * ε_win) + (d : ℝ)) * S_sav ≤ ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) * S_sav := by
          have hM1 := mul_le_mul_of_nonneg_left hB1 (Nat.cast_nonneg d); simp only [← mul_assoc] at hM1
          have hM2 := mul_le_mul_of_nonneg_right (add_le_add hB2 (le_refl (d : ℝ))) hSsav0
          linarith only [hM1, hM2, show ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) * S_sav = (d : ℝ) * K_sl * (D : ℝ) * S_sav + (C_S + (d : ℝ)) * S_sav by ring]
        exact (mul_le_mul hMl0LeWt hIn (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_trans hSsav0 (le_max_right _ _))) (mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCb10 hEps0)) (Nat.cast_nonneg _)) hSsav0)) hWt0).trans_eq (by ring))) le_rfl (mul_nonneg hWt0 (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKsl0) (Nat.cast_nonneg _)) hCS0) (Nat.cast_nonneg _))) hP50e0_0 hWtDKD_le
    · change (∑ a ∈ (I_3.image (Sum.inr ∘ Sum.inr)).filter (fun a => A ⊆ edge_loss 3 a), scaleRej * ∏ i ∈ edge_loss 3 a \ A, pLo i) ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) I_3 scaleRej ed_dbl (edge_loss 3) (fun _ => rfl) A]
      refine hFinNE _ 0 (10 * P_lo * (C_S + 1) ^ 2) (by
        have hL3' := hL3.2 A hANE; simp only [mul_one] at hL3'; refine le_trans hL3' ?_; rw [zero_mul, zero_add]
        have hFixL : (D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav) ≤ (D : ℝ) * K_sl * S_sav :=
          (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKmpLe hSsav0) (Nat.cast_nonneg D)).trans_eq (by ring))
        have hBb1LeCS : C_b1_late * ε_win ≤ C_S := le_trans (mul_le_of_le_one_right hCb10 hEpsLe1_op) hCS_b1_alone
        have hDBb1 : (D : ℝ) * (C_b1_late * ε_win) ≤ C_S :=
          (le_of_eq (by rw [← mul_assoc])).trans (le_trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg D) hKsl1) hCb10) hCS_b1) hEps0) (mul_le_of_le_one_right hCS0 hEpsLe1_op))
        have hT1 : (d : ℝ) ^ 2 * max (scaleRej * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * S_sav) ≤ P_lo * (C_S + 1) ^ 2 * S_sav := by
          have hM : max (scaleRej * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * S_sav) ≤ wtMax * K_sl * (D : ℝ) * S_sav := max_le
            ((mul_le_mul hScaleLeWt hFixL (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hSsav0) (mul_nonneg (Nat.cast_nonneg _) hSsav0))) hWt0).trans_eq (by ring))
            ((mul_le_mul hScaleLeWt (le_mul_of_one_le_left hSsav0 hKD_ge1) hSsav0 hWt0).trans_eq (by ring))
          have hP := hMonLePlo wtMax ((d : ℝ) ^ 2) K_sl (D : ℝ) hWt0 le_rfl (sq_nonneg _) (le_add_of_nonneg_right zero_le_one) hKsl0 hK1_le (Nat.cast_nonneg _) hD1_le
          have hA1 : (d : ℝ) ^ 2 * max (scaleRej * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * S_sav) ≤
              (wtMax * (d : ℝ) ^ 2 * K_sl * (D : ℝ)) * 1 * S_sav :=
            (mul_le_mul_of_nonneg_left hM (sq_nonneg (d : ℝ))).trans_eq (by ring)
          have hA2 : (wtMax * (d : ℝ) ^ 2 * K_sl * (D : ℝ)) * 1 * S_sav ≤ P_lo * (C_S + 1) ^ 2 * S_sav :=
            mul_le_mul_of_nonneg_right (mul_le_mul hP h1_sq zero_le_one hPlo0) hSsav0
          exact le_trans hA1 hA2
        have hT2 : 2 * (d : ℝ) * max (scaleRej * (D : ℝ) * (C_b1_late * ε_win) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * (D : ℝ) * (C_b1_late * ε_win) * S_sav) ≤ 2 * P_lo * (C_S + 1) ^ 2 * S_sav := by
          have hScDB : scaleRej * (D : ℝ) * (C_b1_late * ε_win) ≤ wtMax * C_S :=
            (le_of_eq (by rw [mul_assoc])).trans (mul_le_mul hScaleLeWt hDBb1 (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCb10 hEps0)) hWt0)
          have hM : max (scaleRej * (D : ℝ) * (C_b1_late * ε_win) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * (D : ℝ) * (C_b1_late * ε_win) * S_sav) ≤ wtMax * C_S * ((D : ℝ) * K_sl * S_sav) := max_le
            (mul_le_mul hScDB hFixL (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hSsav0) (mul_nonneg (Nat.cast_nonneg _) hSsav0))) (mul_nonneg hWt0 hCS0))
            (mul_le_mul hScDB (le_mul_of_one_le_left hSsav0 hDK_ge1) hSsav0 (mul_nonneg hWt0 hCS0))
          have hP := hMonLePlo wtMax (d : ℝ) K_sl (D : ℝ) hWt0 le_rfl (Nat.cast_nonneg _) hD_le hKsl0 hK1_le (Nat.cast_nonneg _) hD1_le
          have hA1 : 2 * (d : ℝ) * max (scaleRej * (D : ℝ) * (C_b1_late * ε_win) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * (D : ℝ) * (C_b1_late * ε_win) * S_sav) ≤
              2 * ((wtMax * (d : ℝ) * K_sl * (D : ℝ)) * C_S) * S_sav :=
            (mul_le_mul_of_nonneg_left hM (mul_nonneg zero_le_two (Nat.cast_nonneg d))).trans_eq (by ring)
          have hA2 : 2 * ((wtMax * (d : ℝ) * K_sl * (D : ℝ)) * C_S) * S_sav ≤ 2 * P_lo * (C_S + 1) ^ 2 * S_sav :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hP hCS_sq hCS0 hPlo0) zero_le_two) hSsav0).trans_eq (by ring)
          exact le_trans hA1 hA2
        have hT3 : scaleRej * ((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * (C_b1_late * ε_win) ^ 2 * S_sav ≤ P_lo * (C_S + 1) ^ 2 * S_sav := by
          have h1 : ((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * (C_b1_late * ε_win) ^ 2 ≤ C_S ^ 2 := by
            have ha : ((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * (C_b1_late * ε_win) ≤ C_S :=
              (le_of_eq (by rw [← mul_assoc])).trans (le_trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKmpLe (Nat.cast_nonneg _)) hCb10) hCS_b1) hEps0) (mul_le_of_le_one_right hCS0 hEpsLe1_op))
            exact (le_of_eq (by rw [sq, ← mul_assoc])).trans ((mul_le_mul ha hBb1LeCS (mul_nonneg hCb10 hEps0) hCS0).trans_eq (sq C_S).symm)
          have hA1 : scaleRej * ((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * (C_b1_late * ε_win) ^ 2 * S_sav ≤ wtMax * C_S ^ 2 * S_sav :=
            (le_of_eq (by simp only [mul_assoc])).trans (mul_le_mul_of_nonneg_right (mul_le_mul hScaleLeWt h1 (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)) hWt0) hSsav0)
          exact le_trans hA1 (mul_le_mul_of_nonneg_right (mul_le_mul hWtLePlo hCS2_sq (sq_nonneg _) hPlo0) hSsav0)
        have hT4 : 2 * ((d : ℝ) * max (scaleRej * (d : ℝ) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * (d : ℝ) * S_sav) +
            scaleRej * (d : ℝ) * (D : ℝ) * (C_b1_late * ε_win) * S_sav) ≤ 4 * P_lo * (C_S + 1) ^ 2 * S_sav := by
          have hM1 : (d : ℝ) * max (scaleRej * (d : ℝ) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * (d : ℝ) * S_sav) ≤ P_lo * (C_S + 1) ^ 2 * S_sav := by
            have hMm : max (scaleRej * (d : ℝ) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * (d : ℝ) * S_sav) ≤ wtMax * (d : ℝ) * ((D : ℝ) * K_sl * S_sav) := max_le
              (mul_le_mul (mul_le_mul_of_nonneg_right hScaleLeWt (Nat.cast_nonneg d)) hFixL (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hSsav0) (mul_nonneg (Nat.cast_nonneg _) hSsav0))) (mul_nonneg hWt0 (Nat.cast_nonneg _)))
              (mul_le_mul (mul_le_mul_of_nonneg_right hScaleLeWt (Nat.cast_nonneg d)) (le_mul_of_one_le_left hSsav0 hDK_ge1) hSsav0 (mul_nonneg hWt0 (Nat.cast_nonneg _)))
            have hP := hMonLePlo wtMax ((d : ℝ) ^ 2) K_sl (D : ℝ) hWt0 le_rfl (sq_nonneg _) (le_add_of_nonneg_right zero_le_one) hKsl0 hK1_le (Nat.cast_nonneg _) hD1_le
            have hA1 : (d : ℝ) * max (scaleRej * (d : ℝ) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * (d : ℝ) * S_sav) ≤
                (wtMax * (d : ℝ) ^ 2 * K_sl * (D : ℝ)) * 1 * S_sav :=
              (mul_le_mul_of_nonneg_left hMm (Nat.cast_nonneg d)).trans_eq (by ring)
            have hA2 : (wtMax * (d : ℝ) ^ 2 * K_sl * (D : ℝ)) * 1 * S_sav ≤ P_lo * (C_S + 1) ^ 2 * S_sav :=
              mul_le_mul_of_nonneg_right (mul_le_mul hP h1_sq zero_le_one hPlo0) hSsav0
            exact le_trans hA1 hA2
          have hM2 : scaleRej * (d : ℝ) * (D : ℝ) * (C_b1_late * ε_win) * S_sav ≤ P_lo * (C_S + 1) ^ 2 * S_sav := by
            have hP2 : wtMax * (d : ℝ) ≤ P_lo :=
              (hMonLePlo wtMax (d : ℝ) 1 1 hWt0 le_rfl (Nat.cast_nonneg _) hD_le zero_le_one hK_cu1 zero_le_one hDir_sq1).trans_eq' (by ring)
            have hA1 : scaleRej * (d : ℝ) * (D : ℝ) * (C_b1_late * ε_win) * S_sav ≤ (wtMax * (d : ℝ)) * C_S * S_sav :=
              (le_of_eq (by simp only [mul_assoc])).trans (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hScaleLeWt (Nat.cast_nonneg d)) hDBb1 (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCb10 hEps0)) (mul_nonneg hWt0 (Nat.cast_nonneg _))) hSsav0)
            exact le_trans hA1 (mul_le_mul_of_nonneg_right (mul_le_mul hP2 hCS_sq hCS0 hPlo0) hSsav0)
          linarith only [hM1, hM2]
        have hT5 : scaleRej * (d : ℝ) ^ 2 * S_sav ≤ P_lo * (C_S + 1) ^ 2 * S_sav := by
          have hP2 : wtMax * (d : ℝ) ^ 2 ≤ P_lo :=
            (hMonLePlo wtMax ((d : ℝ) ^ 2) 1 1 hWt0 le_rfl (sq_nonneg _) (le_add_of_nonneg_right zero_le_one) zero_le_one hK_cu1 zero_le_one hDir_sq1).trans_eq' (by ring)
          exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScaleLeWt (sq_nonneg (d : ℝ))) hSsav0)
            ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (mul_le_mul hP2 h1_sq zero_le_one hPlo0) hSsav0))
        linarith only [hT1, hT2, hT3, hT4, hT5, mul_nonneg (mul_nonneg hPlo0 (sq_nonneg (C_S + 1))) hSsav0]) le_rfl (mul_nonneg (mul_nonneg (by norm_num) hPlo0) (sq_nonneg _)) hP50e0_0 (hPloCS_ge 10 (by norm_num) (by norm_num))
    · change (∑ a ∈ (I_4.image (Sum.inr ∘ Sum.inl)).filter (fun a => A ⊆ edge_loss 4 a), (1 : ℝ) * ∏ i ∈ edge_loss 4 a \ A, pLo i) ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_4 1 ed_single (edge_loss 4) (fun _ => rfl) A]
      refine hFinNE _ 0 ((d : ℝ) * K_sl + C_S) (le_trans (hL4.2 A hANE) (by
        rw [zero_mul, zero_add]
        have hB1 : max ((2 * (r.pathLen : ℝ) + 1) * S_sav) S_sav ≤ K_sl * S_sav := max_le (mul_le_mul_of_nonneg_right hPathLeR hSsav0) (le_mul_of_one_le_left hSsav0 hKsl1)
        have hB2 : (2 * (r.pathLen : ℝ) + 1) * (2 * C_pt * ε_win) ≤ C_S :=
          (le_of_eq (by rw [← mul_assoc])).trans (le_trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hPathLeR (mul_nonneg zero_le_two hCpt0)) hCS_pt) hEps0) (mul_le_of_le_one_right hCS0 hEpsLe1_op))
        have hM1 := mul_le_mul_of_nonneg_left hB1 (Nat.cast_nonneg d); simp only [← mul_assoc] at hM1
        have hM2 := mul_le_mul_of_nonneg_right hB2 hSsav0
        linarith only [hM1, hM2, show ((d : ℝ) * K_sl + C_S) * S_sav = (d : ℝ) * K_sl * S_sav + C_S * S_sav by ring])) le_rfl (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hKsl0) hCS0) hP50e0_0 hDKS_le
    · change (∑ a ∈ (I_5.image (Sum.inr ∘ Sum.inl)).filter (fun a => A ⊆ edge_loss 5 a), (1 : ℝ) * ∏ i ∈ edge_loss 5 a \ A, pLo i) ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_5 1 ed_single (edge_loss 5) (fun _ => rfl) A]
      refine hFinNE _ 0 ((d : ℝ) * K_sl + C_S) (le_trans (hL5.2 A hANE) (by
        rw [zero_mul, zero_add]
        have hB1 : max ((2 * (r.pathLen : ℝ) + 1) * S_sav) S_sav ≤ K_sl * S_sav := max_le (mul_le_mul_of_nonneg_right hPathLeR hSsav0) (le_mul_of_one_le_left hSsav0 hKsl1)
        have hB2 : (2 * (r.pathLen : ℝ) + 1) * ((K_ref : ℝ) * C_gb * (2 * C_pt) * ε_win) ≤ C_S :=
          (le_of_eq (by rw [← mul_assoc])).trans (le_trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hPathLeR hTermGb0) hCS_gb) hEps0) (mul_le_of_le_one_right hCS0 hEpsLe1_op))
        have hM1 := mul_le_mul_of_nonneg_left hB1 (Nat.cast_nonneg d); simp only [← mul_assoc] at hM1
        have hM2 := mul_le_mul_of_nonneg_right hB2 hSsav0
        linarith only [hM1, hM2, show ((d : ℝ) * K_sl + C_S) * S_sav = (d : ℝ) * K_sl * S_sav + C_S * S_sav by ring])) le_rfl (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hKsl0) hCS0) hP50e0_0 hDKS_le
    · change (∑ a ∈ (I_6.image (Sum.inr ∘ Sum.inr)).filter (fun a => A ⊆ edge_loss 6 a), (1 : ℝ) * ∏ i ∈ edge_loss 6 a \ A, pLo i) ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) I_6 1 ed_dbl (edge_loss 6) (fun _ => rfl) A]
      refine hFinNE _ (2 * (d : ℝ) * C_S * C_e0) (35 * P_lo * (C_S + 1) ^ 2) (le_trans (hL6.2 A hANE) (by
        have hRB2PosR : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2Pos
        have hBp : max (((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * S_sav + (m_l1 : ℝ) * (S_sav / (RB2 : ℝ) + S_sav / (RB2 : ℝ))) S_sav ≤ 2 * K_sl * S_sav := max_le
          (by have h1 := mul_le_mul_of_nonneg_left (add_le_add hSavDivRB2 hSavDivRB2) (Nat.cast_nonneg m_l1)
              have h2 := mul_le_mul_of_nonneg_right (show ((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + 2 * (m_l1 : ℝ) ≤ 2 * K_sl by linarith only [hKptLe, hMl1LeKsl]) hSsav0
              linarith only [h1, h2, show ((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * S_sav + (m_l1 : ℝ) * (S_sav + S_sav) = (((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + 2 * (m_l1 : ℝ)) * S_sav by ring])
          (le_mul_of_one_le_left hSsav0 (by linarith only [hKsl1]))
        have hB1s : max ((((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line *
              (2 * C_pt * (m₁ : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * (C_e0 * V) +
              4 * (RB2 : ℝ) * (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) *
                (((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * (S_sav / (RB2 : ℝ)) +
                  (m_l1 : ℝ) * (S_sav / (RB2 : ℝ) + S_sav / (RB2 : ℝ))))
            (((((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line *
              (2 * C_pt * (m₁ : ℝ) / (n : ℝ))) * S_sav) ≤ C_S * C_e0 * (ε_win * V) + 8 * K_sl * C_S * S_sav := max_le (by
          have hA1 : 2 * C_pt * (m₁ : ℝ) / ((n : ℝ) * (RB2 : ℝ)) ≤ 2 * C_pt * (m₁ : ℝ) / (n : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two hCpt0) (Nat.cast_nonneg _)) hnPos (le_mul_of_one_le_right hnPos.le hRB2Ge1)
          have hP1 : ((((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line *
              (2 * C_pt * (m₁ : ℝ) / ((n : ℝ) * (RB2 : ℝ)))) * (C_e0 * V) ≤ C_S * C_e0 * (ε_win * V) :=
            (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left hA1 (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hCline0)) hD34_Sone) (mul_nonneg hCe0_0 hV0)).trans_eq (by ring)
          have hP2 : 4 * (RB2 : ℝ) * (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) *
              (((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * (S_sav / (RB2 : ℝ)) +
                (m_l1 : ℝ) * (S_sav / (RB2 : ℝ) + S_sav / (RB2 : ℝ))) ≤ 8 * K_sl * C_S * S_sav := by
            have hCanc : 4 * (RB2 : ℝ) * (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) *
                (((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * (S_sav / (RB2 : ℝ)) + (m_l1 : ℝ) * (S_sav / (RB2 : ℝ) + S_sav / (RB2 : ℝ))) =
                4 * ((K_ref : ℝ) * C_line * (2 * C_pt)) * ((m₁ : ℝ) / (n : ℝ)) * (((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + 2 * (m_l1 : ℝ)) * S_sav := by
              generalize hcl : C_line = xcl; generalize hcp : C_pt = xcp
              field_simp [hRB2PosR.ne', hnPos.ne']; ring
            rw [hCanc]
            have h1 : 4 * ((K_ref : ℝ) * C_line * (2 * C_pt)) * ((m₁ : ℝ) / (n : ℝ)) ≤ 4 * C_S := by
              have h40 : (0 : ℝ) ≤ 4 * ((K_ref : ℝ) * C_line * (2 * C_pt)) := mul_nonneg (by norm_num) hTermLn0
              exact le_trans (mul_le_of_le_one_right h40 (le_trans hm₁DivEps hEpsLe1_op)) (by linarith only [hCS_line_alone])
            exact (mul_le_mul_of_nonneg_right (mul_le_mul h1 (show ((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + 2 * (m_l1 : ℝ) ≤ 2 * K_sl by linarith only [hKptLe, hMl1LeKsl]) (add_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two (Nat.cast_nonneg _))) (mul_nonneg (by norm_num) hCS0)) hSsav0).trans_eq (by ring)
          exact add_le_add hP1 hP2)
          (by have h1 := mul_le_mul_of_nonneg_right (le_trans hD34_Sone (mul_le_of_le_one_right hCS0 hEpsLe1_op)) hSsav0
              have h2 : C_S * S_sav ≤ 8 * K_sl * C_S * S_sav :=
                (le_mul_of_one_le_left (mul_nonneg hCS0 hSsav0) (by linarith only [hKsl1] : (1 : ℝ) ≤ 8 * K_sl)).trans_eq (by ring)
              have h3 : 0 ≤ C_S * C_e0 * (ε_win * V) := mul_nonneg (mul_nonneg hCS0 hCe0_0) (mul_nonneg hEps0 hV0)
              linarith only [h1, h2, h3])
        have hBcs : max ((d : ℝ) * ((P_new.card : ℝ) * ((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * S_sav +
            2 * (m_l1 : ℝ) * ((((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (S_sav / (RB2 : ℝ)) + S_sav / (RB2 : ℝ)))) ((d : ℝ) * S_sav) ≤ 5 * (d : ℝ) * K_sl ^ 2 * S_sav := max_le (by
          have h1 : (P_new.card : ℝ) * ((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) ≤ K_sl ^ 2 := by rw [sq]; exact mul_le_mul hPNewLeKsl hAllLeKsl (Nat.cast_nonneg _) hKsl0
          have h2 : 2 * (m_l1 : ℝ) * ((((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (S_sav / (RB2 : ℝ)) + S_sav / (RB2 : ℝ)) ≤ 4 * K_sl ^ 2 * S_sav := by
            have ha : (((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (S_sav / (RB2 : ℝ)) + S_sav / (RB2 : ℝ) ≤ 2 * K_sl * S_sav := by
              have hA1 := mul_le_mul hKptLe hSavDivRB2 (div_nonneg hSsav0 (Nat.cast_nonneg _)) hKsl0
              have hA2 := le_trans hSavDivRB2 (le_mul_of_one_le_left hSsav0 hKsl1)
              linarith only [hA1, hA2]
            exact (mul_le_mul (mul_le_mul_of_nonneg_left hMl1LeKsl zero_le_two) ha (add_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (div_nonneg hSsav0 (Nat.cast_nonneg _))) (div_nonneg hSsav0 (Nat.cast_nonneg _))) (mul_nonneg zero_le_two hKsl0)).trans_eq (by ring)
          exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h1 hSsav0) h2) (Nat.cast_nonneg d)).trans_eq (by ring))
          (by have h5K : (1 : ℝ) ≤ 5 * K_sl ^ 2 := by nlinarith only [hKsl1]
              exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hSsav0 h5K) (Nat.cast_nonneg d)).trans_eq (by ring))
        have hSd1 := mul_le_mul_of_nonneg_right (le_trans hD34_Sdbl (mul_le_of_le_one_right hCS0 hEpsLe1_op)) hSsav0
        have hSo1 := mul_le_mul_of_nonneg_right (le_trans hD34_Sone (mul_le_of_le_one_right hCS0 hEpsLe1_op)) hSsav0
        have hDK2 : (d : ℝ) ^ 2 * K_sl ^ 2 ≤ P_lo :=
          (hMonLePlo 1 ((d : ℝ) ^ 2) (K_sl ^ 2) 1 zero_le_one hOneLeWt (sq_nonneg _) (le_add_of_nonneg_right zero_le_one) (sq_nonneg _) hK2_le zero_le_one hDir_sq1).trans_eq' (by ring)
        have hTermSum : 2 * (d : ℝ) ^ 2 * K_sl + 16 * (d : ℝ) * K_sl * C_S + C_S + 10 * (d : ℝ) ^ 2 * K_sl ^ 2 + 2 * (d : ℝ) * C_S + (d : ℝ) ^ 2 ≤ 35 * P_lo * (C_S + 1) ^ 2 := by
          have ha : (d : ℝ) ^ 2 * K_sl ≤ P_lo * (C_S + 1) ^ 2 :=
            (le_of_eq (by ring)).trans (mul_le_mul (le_trans (mul_le_mul_of_nonneg_left hK_le_sq (sq_nonneg _)) hDK2) h1_sq zero_le_one hPlo0)
          have hb : (d : ℝ) * K_sl * C_S ≤ P_lo * (C_S + 1) ^ 2 :=
            mul_le_mul (le_trans (mul_le_mul hD_le_sq hK_le_sq hKsl0 (sq_nonneg _)) hDK2) hCS_sq hCS0 hPlo0
          have hc : C_S ≤ P_lo * (C_S + 1) ^ 2 := le_trans hCS_sq (le_mul_of_one_le_left (sq_nonneg _) hPlo1)
          have hd : (d : ℝ) ^ 2 * K_sl ^ 2 ≤ P_lo * (C_S + 1) ^ 2 := (le_of_eq (by ring)).trans (mul_le_mul hDK2 h1_sq zero_le_one hPlo0)
          have he : (d : ℝ) * C_S ≤ P_lo * (C_S + 1) ^ 2 := mul_le_mul hDLePlo hCS_sq hCS0 hPlo0
          have hf : (d : ℝ) ^ 2 ≤ P_lo * (C_S + 1) ^ 2 :=
            (le_of_eq (by ring)).trans (mul_le_mul (le_trans (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hKsl1)) hDK2) h1_sq zero_le_one hPlo0)
          linarith only [ha, hb, hc, hd, he, hf, mul_nonneg hPlo0 (sq_nonneg (C_S + 1))]
        have hM1 : (d : ℝ) ^ 2 * max (((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * S_sav + (m_l1 : ℝ) * (S_sav / (RB2 : ℝ) + S_sav / (RB2 : ℝ))) S_sav ≤ 2 * (d : ℝ) ^ 2 * K_sl * S_sav :=
          (mul_le_mul_of_nonneg_left hBp (sq_nonneg (d : ℝ))).trans_eq (by ring)
        have hM2 : 2 * (d : ℝ) * max ((((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line *
              (2 * C_pt * (m₁ : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * (C_e0 * V) +
              4 * (RB2 : ℝ) * (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) *
                (((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * (S_sav / (RB2 : ℝ)) +
                  (m_l1 : ℝ) * (S_sav / (RB2 : ℝ) + S_sav / (RB2 : ℝ))))
            (((((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line *
              (2 * C_pt * (m₁ : ℝ) / (n : ℝ))) * S_sav) ≤ 2 * (d : ℝ) * C_S * C_e0 * (ε_win * V) + 16 * (d : ℝ) * K_sl * C_S * S_sav :=
          (mul_le_mul_of_nonneg_left hB1s (mul_nonneg zero_le_two (Nat.cast_nonneg d))).trans_eq (by ring)
        have hM3' := mul_le_mul_of_nonneg_left hBcs (Nat.cast_nonneg d)
        have hM4' := mul_le_mul_of_nonneg_left hSo1 (Nat.cast_nonneg d)
        rw [← mul_assoc] at hM4'
        have hM34 : 2 * ((d : ℝ) * max ((d : ℝ) * ((P_new.card : ℝ) * ((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * S_sav +
            2 * (m_l1 : ℝ) * ((((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (S_sav / (RB2 : ℝ)) + S_sav / (RB2 : ℝ)))) ((d : ℝ) * S_sav) +
            (d : ℝ) * ((((r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ))) * S_sav) ≤
            10 * (d : ℝ) ^ 2 * K_sl ^ 2 * S_sav + 2 * (d : ℝ) * C_S * S_sav :=
          (mul_le_mul_of_nonneg_left (add_le_add hM3' hM4') zero_le_two).trans_eq (by ring)
        have hM5 := mul_le_mul_of_nonneg_right hTermSum hSsav0
        have hAdd5 := add_le_add (add_le_add (add_le_add (add_le_add hM1 hM2) hSd1) hM34) (le_refl ((d : ℝ) ^ 2 * S_sav))
        exact hAdd5.trans ((le_of_eq (by ring)).trans (add_le_add le_rfl hM5)))) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hCS0) hCe0_0) (mul_nonneg (mul_nonneg (by norm_num) hPlo0) (sq_nonneg _))
        (by have h1 : (d : ℝ) * C_S ≤ P_lo * (C_S + 1) ^ 2 := mul_le_mul hDLePlo hCS_sq hCS0 hPlo0
            have h2 : 2 * (d : ℝ) * C_S ≤ 50 * P_lo * (C_S + 1) ^ 2 := by linarith only [h1, mul_nonneg hPlo0 (sq_nonneg (C_S + 1))]
            exact mul_le_mul_of_nonneg_right h2 hCe0_0)
        (hPloCS_ge 35 (by norm_num) (by norm_num))
    · change (∑ a ∈ (I_7.image (Sum.inr ∘ Sum.inl)).filter (fun a => A ⊆ edge_loss 7 a), (1 : ℝ) * ∏ i ∈ edge_loss 7 a \ A, pLo i) ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_7 1 ed_single (edge_loss 7) (fun _ => rfl) A]
      refine hFinNE _ 0 ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) (le_trans (hL7.2 A hANE) (by
        rw [one_mul, zero_mul, zero_add]
        have hB1 : max ((L_fam7.card : ℝ) * S_sav) S_sav ≤ (K_sl * (D : ℝ)) * S_sav := max_le (mul_le_mul_of_nonneg_right hLFam7Card hSsav0) (le_mul_of_one_le_left hSsav0 hKD_ge1)
        have hB2 : (L_fam7.card : ℝ) * (C_b1_late * ε_win) ≤ C_S :=
          (le_of_eq (by rw [← mul_assoc])).trans (le_trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hLFam7Card hCb10) hCS_b1) hEps0) (mul_le_of_le_one_right hCS0 hEpsLe1_op))
        have hM1 := mul_le_mul_of_nonneg_left hB1 (Nat.cast_nonneg d); simp only [← mul_assoc] at hM1
        have hM2 := mul_le_mul_of_nonneg_right (add_le_add hB2 (le_refl (d : ℝ))) hSsav0
        linarith only [hM1, hM2, show ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) * S_sav = (d : ℝ) * K_sl * (D : ℝ) * S_sav + (C_S + (d : ℝ)) * S_sav by ring])) le_rfl (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKsl0) (Nat.cast_nonneg _)) hCS0) (Nat.cast_nonneg _)) hP50e0_0
        (by have hP1 : (d : ℝ) * K_sl * (D : ℝ) ≤ P_lo :=
              (hMonLePlo 1 (d : ℝ) K_sl (D : ℝ) zero_le_one hOneLeWt (Nat.cast_nonneg _) hD_le hKsl0 hK1_le (Nat.cast_nonneg _) hD1_le).trans_eq' (by ring)
            have h1 : (d : ℝ) * K_sl * (D : ℝ) ≤ P_lo * (C_S + 1) ^ 2 := (le_of_eq (by ring)).trans (mul_le_mul hP1 h1_sq zero_le_one hPlo0)
            have h2 : C_S ≤ P_lo * (C_S + 1) ^ 2 := le_trans hCS_sq (le_mul_of_one_le_left (sq_nonneg _) hPlo1)
            have h3 : (d : ℝ) ≤ P_lo * (C_S + 1) ^ 2 := (le_of_eq (by ring)).trans (mul_le_mul hDLePlo h1_sq zero_le_one hPlo0)
            linarith only [h1, h2, h3, mul_nonneg hPlo0 (sq_nonneg (C_S + 1))])
  -- **MICROSCOPIC LOWER SANDWICH (`hSandLo`)**:
  have hSandLo : ∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
      0 < μ_grid.prob s →
      k ≤ prefixStop rStop (gluePrefixSuffix ⟨k₀, Nat.lt_succ_of_le (le_trans hk0Lt.le hkLeN)⟩ pref₀ (fun i => (s.ω_seq i).st)) →
      ¬ conResRetired r k (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
      ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
      hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) - (∑ j : Fin 8, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) ≤
        conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st := by
    intro s hPosS hStop hNotRetS hNotFailS
    let stEnd := (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st
    have hEnv := hEnvS s hPosS hStop
    have hInvEnd := seqGridSample_disjoint_and_fullBand1Invariant hmLe hn hPosS hEnv.1 hNotFailS hDisj0 hInv1_0 m₁ le_rfl
    have hBdyEnd := (conRes_bdyLive_of_not_retired r k stEnd hNotRetS).2
    let otherBand1Lines : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → (Fin n × Fin n) → Finset (Finset (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)) :=
      fun f pt => (otherLines f pt).image fun l => seqGridCandWit spec st₀ m₁ l {pt}
    let colEvent : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → (Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Prop := fun f w =>
      (∃ w₁ ∈ seqGridActiveOpen spec st₀ A_win, extraPred_5 f w₁ ∧ seqGridPtHi s w₁ = true) ∨
      (∃ pr ∈ extraPairs_6 f w, seqGridWitHi s pr.1 = true ∧ seqGridWitHi s pr.2 = true)
    let preClosedEvent : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → (Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Prop := fun f w =>
      ∃ u ∈ extraWits_7 f w, seqGridWitHi s u = true
    haveI : ∀ f w, Decidable (colEvent f w) := fun _ _ => Classical.propDecidable _
    haveI : ∀ f w, Decidable (preClosedEvent f w) := fun _ _ => Classical.propDecidable _
    have hMicro := seqGridSample_lower_microscopic_sandwich (m_l1 := m_l1) (m_l0 := m_l0) hmLe hn hPosS
      hEnv.1 hNotFailS hEnv.2.1 hEnv.2.2 hDisj0 Base_good (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      openPts placedNewPts
      (fun f hf z hz => by rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩; exact (hBgGeo f hf).2.1 i hi)
      reqLine1 excl1 reqLine0 excl0
      (fun f _ e => by
        by_cases hkZ : k₀ = 0
        · dsimp only [st₀]; rw [hInit0 hkZ]; rfl
        · exact Fin.elim0 (hS1Pos hkZ ▸ e))
      (fun f hf e₀ => by
        by_cases hkZ : k₀ = 0
        · dsimp only [st₀]; rw [hInit0 hkZ]; rfl
        · have hSig := hBgK0 hkZ f hf (s0Slot e₀) (hS0Mem e₀).1
          have hF : siteStateSig st₀ (f (s0Slot e₀)) (s0Dir e₀) = false := by rw [hSig]; exact (hS0Mem e₀).2
          have hNot2 : st₀.lineState (reqLine0 f e₀) ≠ 2 := fun h2 => Finset.disjoint_left.mp (hInv1_0.1 _ h2) ((hBgGeo f hf).2.1 _ (hS0Mem e₀).1) (mem_latticeLinePts_band1LineOfPtDir _ _)
          have hNe1 : (st₀.lineState (reqLine0 f e₀)).1 ≠ 1 := by unfold siteStateSig at hF; simp only [decide_eq_false_iff_not] at hF; exact fun h => hF (Fin.ext h)
          have hLt3 := (st₀.lineState (reqLine0 f e₀)).2; have hNe2 : (st₀.lineState (reqLine0 f e₀)).1 ≠ 2 := fun h => hNot2 (Fin.ext h)
          exact Fin.ext (by clear * - hLt3 hNe1 hNe2; omega))
      (fun f _ e u hu => by rw [Finset.mem_singleton.mp hu]; exact Finset.mem_image_of_mem _ (hS1Mem e).1)
      (fun f _ e₀ u hu => by rw [Finset.mem_singleton.mp hu]; exact Finset.mem_image_of_mem _ (hS0Mem e₀).1)
      (fun f hf z hz l hzl => by
        rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
        have hlEq : l = band1LineOfPtDir l.dirIdx (f i) := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l (f i)).mp hzl
        cases hSig : r.template.sig i l.dirIdx
        · right; left
          have hMem0 : (⟨i, l.dirIdx⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) ∈ S0 := Finset.mem_sigma.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSig⟩⟩
          exact ⟨eS0.symm ⟨⟨i, l.dirIdx⟩, hMem0⟩, by dsimp only [reqLine0, s0Slot, s0Dir]; rw [Equiv.apply_symm_apply]; exact hlEq.symm⟩
        · by_cases hkZ : k₀ = 0
          · left; rcases hS1Zero hkZ i hi l.dirIdx hSig with ⟨e, h1, h2⟩; exact ⟨e, by dsimp only [reqLine1]; rw [h1, h2, ← hlEq]⟩
          · right; right; have hT : siteStateSig st₀ (f i) l.dirIdx = true := by rw [hBgK0 hkZ f hf i hi]; exact hSig
            unfold siteStateSig at hT; simp only [decide_eq_true_eq] at hT; rw [hlEq]; exact hT)
      otherBand1Lines
      (fun f _ pt l hptL hL0 hNe1 hNe0 => Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨l.dirIdx, Finset.mem_univ _, ((mem_latticeLinePts_iff_eq_band1LineOfPtDir l pt).mp hptL).symm⟩, hL0, hNe1, hNe0⟩, rfl⟩)
      colEvent
      (fun f _ w _ x hx hC => by
        rcases hC with ⟨u, huPl, w₁, hw1Hi, hw1End, hw1NO, huNeX, hw1NeX, hCol⟩ | ⟨w₁, hw1Hi, w₂, hw2Hi, hw1End, hw2End, _, _, hw12Ne, hw1NeX, hw2NeX, hCol⟩
        · left
          have hkNZ : k₀ ≠ 0 := fun hkZ => by dsimp only [st₀] at huPl; rw [hInit0 hkZ] at huPl; exact Finset.notMem_empty u huPl
          have hm0 : m_l1 = 0 := hS1Pos hkNZ
          have hw1PtHi : seqGridPtHi s w₁ = true := (mem_seqGridPlacedHi_iff_ptHi s w₁).mp hw1Hi
          have hw1AO : w₁ ∈ seqGridActiveOpen spec st₀ A_win := by by_contra hNA; rw [seqGridPtHi_eq_false_of_notMem_activeOpen s hNA] at hw1PtHi; cases hw1PtHi
          have hw1Open : w₁ ∈ st₀.openSet := by rcases (mem_seqGridActiveOpen_iff spec st₀ A_win w₁).mp hw1AO with ⟨_, hC⟩; exact (Finset.mem_inter.mp hC).1
          have huNeW1 : u ≠ w₁ := fun h => Finset.disjoint_left.mp hDisj0 hw1Open (h ▸ huPl)
          have hw1NB : w1NotBdy w₁ := by
            have hSubTwo : ∀ (L : Band3BdyLineIdx n), (stEnd.placed ∩ bdyLinePts L).card < 2 → ∀ u' ∈ st₀.placed, ¬ (u' ∈ bdyLinePts L ∧ w₁ ∈ bdyLinePts L) :=
              fun L hLt u' hu' ⟨hu'L, hw1L⟩ => by
                have hNe' : u' ≠ w₁ := fun h => Finset.disjoint_left.mp hDisj0 hw1Open (h ▸ hu')
                have h2 : ({u', w₁} : Finset (Fin n × Fin n)) ⊆ stEnd.placed ∩ bdyLinePts L := fun z hz => by
                  rcases Finset.mem_insert.mp hz with rfl | h2'
                  · exact Finset.mem_inter.mpr ⟨hInvEnd.2.2.1 hu', hu'L⟩
                  · rw [Finset.mem_singleton.mp h2']; exact Finset.mem_inter.mpr ⟨hw1End, hw1L⟩
                have hC2 := Finset.card_le_card h2; rw [Finset.card_pair hNe'] at hC2; exact absurd (lt_of_le_of_lt hC2 hLt) (Nat.lt_irrefl 2)
            cases r with
            | tier0 v z T => exact ⟨fun h => hBdyEnd.1 (h ▸ hw1End), fun h => hBdyEnd.2 (h ▸ hw1End)⟩
            | tier1 L₁ z T => exact ⟨hSubTwo L₁ hBdyEnd.1, fun h => hBdyEnd.2 (h ▸ hw1End)⟩
            | tier2 L₁ L₂ T => exact ⟨hSubTwo L₁ hBdyEnd.1, hSubTwo L₂ hBdyEnd.2⟩
          have hxSlot : ∃ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), f i = x := by
            rcases Finset.mem_union.mp hx with hOp | hMu
            · rcases Finset.mem_image.mp hOp with ⟨i, hi, rfl⟩; exact ⟨i, Finset.mem_union_left _ hi, rfl⟩
            · rcases Finset.mem_union.mp hMu with hPl | hRw
              · rcases Finset.mem_image.mp hPl with ⟨j, hj, rfl⟩; exact ⟨midSlot j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj), rfl⟩
              · unfold realWitPts at hRw; rcases Finset.mem_biUnion.mp hRw with ⟨e, _, _⟩; exact Fin.elim0 (hm0 ▸ e)
          rcases hxSlot with ⟨i, hi, rfl⟩
          exact ⟨w₁, hw1AO, ⟨hkNZ, hw1AO, hw1NO, hw1NB, i, hi, hw1NeX, u, huPl, huNeX, huNeW1, hCol⟩, hw1PtHi⟩
        · right
          have hw1PtHi : seqGridPtHi s w₁ = true := (mem_seqGridPlacedHi_iff_ptHi s w₁).mp hw1Hi
          have hw2PtHi : seqGridPtHi s w₂ = true := (mem_seqGridPlacedHi_iff_ptHi s w₂).mp hw2Hi
          have hw1AO : w₁ ∈ seqGridActiveOpen spec st₀ A_win := by by_contra hNA; rw [seqGridPtHi_eq_false_of_notMem_activeOpen s hNA] at hw1PtHi; cases hw1PtHi
          have hw2AO : w₂ ∈ seqGridActiveOpen spec st₀ A_win := by by_contra hNA; rw [seqGridPtHi_eq_false_of_notMem_activeOpen s hNA] at hw2PtHi; cases hw2PtHi
          have hNotExcl : ∀ w', w' ∈ stEnd.placed → w' ∉ exclExtra := fun w' hw' => by
            cases r with
            | tier0 v z T => simp only [exclExtra, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => hBdyEnd.1 (h ▸ hw'), fun h => hBdyEnd.2 (h ▸ hw')⟩
            | tier1 L₁ z T => simp only [exclExtra, Finset.mem_singleton]; exact fun h => hBdyEnd.2 (h ▸ hw')
            | tier2 _ _ _ => exact Finset.notMem_empty w'
          have hPOk : pairOk w₁ w₂ := by
            have hNotBoth : ∀ (L : Band3BdyLineIdx n), (stEnd.placed ∩ bdyLinePts L).card < 2 → ¬ (w₁ ∈ bdyLinePts L ∧ w₂ ∈ bdyLinePts L) :=
              fun L hLt ⟨h1L, h2L⟩ => by
                have h2 : ({w₁, w₂} : Finset (Fin n × Fin n)) ⊆ stEnd.placed ∩ bdyLinePts L := fun z hz => by
                  rcases Finset.mem_insert.mp hz with rfl | h2'
                  · exact Finset.mem_inter.mpr ⟨hw1End, h1L⟩
                  · rw [Finset.mem_singleton.mp h2']; exact Finset.mem_inter.mpr ⟨hw2End, h2L⟩
                have hC2 := Finset.card_le_card h2; rw [Finset.card_pair hw12Ne] at hC2; exact absurd (lt_of_le_of_lt hC2 hLt) (Nat.lt_irrefl 2)
            cases r with | tier0 _ _ _ => trivial | tier1 L₁ _ _ => exact hNotBoth L₁ hBdyEnd.1 | tier2 L₁ L₂ _ => exact ⟨hNotBoth L₁ hBdyEnd.1, hNotBoth L₂ hBdyEnd.2⟩
          refine ⟨(Sum.inl w₁, Sum.inl w₂), Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr ⟨w₁, Finset.mem_sdiff.mpr ⟨hw1AO, hNotExcl w₁ hw1End⟩,
            Finset.mem_image.mpr ⟨w₂, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw2AO, hNotExcl w₂ hw2End⟩, hw12Ne, hw1NeX, hw2NeX, hCol, hPOk⟩, rfl⟩⟩⟩, hw1PtHi, hw2PtHi⟩)
      preClosedEvent
      (fun f _ _ _ ⟨x, hx, l, hxl, hl1, a, haNe, hWa⟩ => by
        have hkNZ : k₀ ≠ 0 := fun hkZ => by dsimp only [st₀] at hl1; rw [hInit0 hkZ] at hl1; cases hl1
        have hm0 : m_l1 = 0 := hS1Pos hkNZ
        have hxSlot : ∃ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), f i = x := by
          rcases Finset.mem_union.mp hx with hOp | hMu
          · rcases Finset.mem_image.mp hOp with ⟨i, hi, rfl⟩; exact ⟨i, Finset.mem_union_left _ hi, rfl⟩
          · rcases Finset.mem_union.mp hMu with hPl | hRw
            · rcases Finset.mem_image.mp hPl with ⟨j, hj, rfl⟩; exact ⟨midSlot j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj), rfl⟩
            · unfold realWitPts at hRw; rcases Finset.mem_biUnion.mp hRw with ⟨e, _, _⟩; exact Fin.elim0 (hm0 ▸ e)
        rcases hxSlot with ⟨i, hi, rfl⟩
        have hlEq : l = band1LineOfPtDir l.dirIdx (f i) := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l (f i)).mp hxl
        rcases mem_seqGridCandWit_of_lineWitnessHi hWa (fun z hz hMem => haNe (hz.trans (congrArg Sum.inl (Finset.mem_singleton.mp hMem)))) with ⟨hMemC, hHi⟩
        refine ⟨seqGridToWit l a, ?_, hHi⟩
        dsimp only [extraWits_7]; rw [if_neg hkNZ]
        exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨l.dirIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlEq ▸ hl1⟩, hlEq ▸ hMemC⟩⟩)
      (conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r stEnd)
      (by
        rw [conResRawCount_eq_sum_filter hn hm r stEnd]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun f hf => ?_) fun _ _ _ => zero_le_one
        rcases Finset.mem_filter.mp hf with ⟨hfB, hOpEnd, hPlEnd, hL1End, hL0End⟩
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hBgSub hfB)).1, (conRes_isBand3StateValidRes_iff hn r stEnd hInvEnd.2.1 f).mpr ⟨hOpEnd, fun u hu => ?_, fun i hi d_i hSigT => ?_, fun i hi d_i hSigF => ?_⟩⟩
        · rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩; rw [hPlEq] at hi; rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
          rcases Finset.mem_union.mp hj with hjO | hjN
          · have hA0 := (Finset.mem_filter.mp (hBgSub hfB)).2.1 (midSlot j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            dsimp only [IsSlotActiveAt] at hA0; rw [if_pos ⟨j, hjO, rfl⟩] at hA0; exact hInvEnd.2.2.1 hA0
          · exact hPlEnd _ (Finset.mem_image_of_mem _ hjN)
        · by_cases hkZ : k₀ = 0
          · rcases hS1Zero hkZ i hi d_i hSigT with ⟨e, h1, h2⟩; have := hL1End e; dsimp only [reqLine1] at this; rwa [h1, h2] at this
          · have hT : siteStateSig st₀ (f i) d_i = true := by rw [hBgK0 hkZ f hfB i hi]; exact hSigT
            unfold siteStateSig at hT; simp only [decide_eq_true_eq] at hT
            have hMono := hInvEnd.2.2.2 (band1LineOfPtDir d_i (f i))
            have hNot2 : stEnd.lineState (band1LineOfPtDir d_i (f i)) ≠ 2 := fun h2 =>
              Finset.disjoint_left.mp (hInvEnd.2.1.1 _ h2) (hOpEnd _ (Finset.mem_image_of_mem _ hi)) (mem_latticeLinePts_band1LineOfPtDir _ _)
            have hLt3 := (stEnd.lineState (band1LineOfPtDir d_i (f i))).2; have hNe2 : (stEnd.lineState (band1LineOfPtDir d_i (f i))).1 ≠ 2 := fun h => hNot2 (Fin.ext h)
            rw [hT] at hMono; exact le_antisymm (Nat.lt_succ_iff.mp (lt_of_le_of_ne (Nat.lt_succ_iff.mp hLt3) hNe2)) hMono
        · have hMem0 : (⟨i, d_i⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) ∈ S0 := Finset.mem_sigma.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSigF⟩⟩
          have := hL0End (eS0.symm ⟨⟨i, d_i⟩, hMem0⟩); dsimp only [reqLine0, s0Slot, s0Dir] at this; rwa [Equiv.apply_symm_apply] at this)
    rcases hCompEval s with ⟨hBaseEq, hLossEq⟩
    have hPullEval : ∀ {β : Type} [DecidableEq β] (emb : β → StkLoLossIdx n p.R0 r.pathLen m₁ m_l1)
        (hInj : Function.Injective emb) (I : Finset β) (c : ℝ)
        (ed : β → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))) (j : Fin 8),
        I_loss j = I.image emb → (∀ a ∈ I_loss j, wt_loss j a = c) → (∀ y, edge_loss j (emb y) = ed y) →
        (∑ y ∈ I, c * ∏ i ∈ ed y, bitReal (seqGridPiLoFin s i)) = hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s) :=
      fun emb hInj I c ed j hI hW hE => by
        rw [← hLossEq j]
        refine ((Finset.sum_congr rfl fun y hy => by rw [hW _ (hI ▸ Finset.mem_image_of_mem _ hy), hE y]).trans
          (Finset.sum_image (g := emb) (fun _ _ _ _ h => hInj h)).symm).trans (Finset.sum_congr hI.symm fun _ _ => rfl)
    have hB_D1 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
        ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
        (∑ pt ∈ openPts f ∪ mustPts f w, bitReal (seqGridThinHi s pt))) ≤ hypergraphPoly (H_lo (0 : Fin 8).succ) (w_lo (0 : Fin 8).succ) (seqGridPiLoFin s) := by
      rw [lossD1_eq_compiled_sum hDisjCells s Base_good (fun _ => (1 : ℝ)) placedNewPts openPts reqLine1 excl1]
      exact le_of_eq (hPullEval Sum.inl Sum.inl_injective I_0 1 ed_0 0 rfl (fun _ _ => rfl) (fun _ => rfl))
    have hB_D21 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
        ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
        (∑ e : Fin m_l1, ∑ w' ∈ (candWit1 f e).erase (w e), bitReal (seqGridWitHi s w'))) ≤ hypergraphPoly (H_lo (1 : Fin 8).succ) (w_lo (1 : Fin 8).succ) (seqGridPiLoFin s) := by
      have hStep1 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ e : Fin m_l1, ∑ w' ∈ (candWit1 f e).erase (w e), bitReal (seqGridWitHi s w'))) ≤ ∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (m_l1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ u ∈ extraWits_1 f w, bitReal (seqGridWitHi s u)) := Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun w _ => by
        have hIn : (∑ e : Fin m_l1, ∑ w' ∈ (candWit1 f e).erase (w e), bitReal (seqGridWitHi s w')) ≤ (m_l1 : ℝ) * ∑ u ∈ extraWits_1 f w, bitReal (seqGridWitHi s u) := by
          calc _ ≤ ∑ _e : Fin m_l1, ∑ u ∈ extraWits_1 f w, bitReal (seqGridWitHi s u) := Finset.sum_le_sum fun e _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hu⟩) fun _ _ _ => bitReal_nonneg _
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hP0 : 0 ≤ (∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e))) :=
          mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _) (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)
        have hM := mul_le_mul_of_nonneg_left hIn hP0
        rw [one_mul]; exact hM.trans_eq (alg_mul_swap _ _ _)
      exact le_trans hStep1 (le_trans (loss_singleWit_le_compiled_sum hDisjCells s Base_good (fun _ => (m_l1 : ℝ)) (fun _ _ => Nat.cast_nonneg _) placedNewPts reqLine1 excl1 extraWits_1)
        (le_of_eq (hPullEval (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_1 (m_l1 : ℝ) ed_single 1 rfl (fun _ _ => rfl) (fun _ => rfl))))
    have hB_D20 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
        ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
        (∑ e₀ : Fin m_l0, ∑ w' ∈ candWit0 f e₀, bitReal (seqGridWitHi s w'))) ≤ hypergraphPoly (H_lo (2 : Fin 8).succ) (w_lo (2 : Fin 8).succ) (seqGridPiLoFin s) := by
      have hStep1 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ e₀ : Fin m_l0, ∑ w' ∈ candWit0 f e₀, bitReal (seqGridWitHi s w'))) ≤ ∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (m_l0 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ u ∈ extraWits_2 f w, bitReal (seqGridWitHi s u)) := Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun w _ => by
        have hIn : (∑ e₀ : Fin m_l0, ∑ w' ∈ candWit0 f e₀, bitReal (seqGridWitHi s w')) ≤ (m_l0 : ℝ) * ∑ u ∈ extraWits_2 f w, bitReal (seqGridWitHi s u) := by
          calc _ ≤ ∑ _e₀ : Fin m_l0, ∑ u ∈ extraWits_2 f w, bitReal (seqGridWitHi s u) := Finset.sum_le_sum fun e₀ _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => Finset.mem_biUnion.mpr ⟨e₀, Finset.mem_univ _, hu⟩) fun _ _ _ => bitReal_nonneg _
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hP0 : 0 ≤ (∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e))) :=
          mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _) (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)
        have hM := mul_le_mul_of_nonneg_left hIn hP0
        rw [one_mul]; exact hM.trans_eq (alg_mul_swap _ _ _)
      exact le_trans hStep1 (le_trans (loss_singleWit_le_compiled_sum hDisjCells s Base_good (fun _ => (m_l0 : ℝ)) (fun _ _ => Nat.cast_nonneg _) placedNewPts reqLine1 excl1 extraWits_2)
        (le_of_eq (hPullEval (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_2 (m_l0 : ℝ) ed_single 2 rfl (fun _ _ => rfl) (fun _ => rfl))))
    have hB_D2r : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
        ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
        ((1 / 2 : ℝ) * ∑ pt ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f pt,
          ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂))) ≤ hypergraphPoly (H_lo (3 : Fin 8).succ) (w_lo (3 : Fin 8).succ) (seqGridPiLoFin s) := by
      have hStep1 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          ((1 / 2 : ℝ) * ∑ pt ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f pt,
            ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂))) ≤ ∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (scaleRej * ∑ pr ∈ extraPairs_3 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) :=
        Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by
          have hMustC : ((mustPts f w).card : ℝ) ≤ K_sl := by
            have hReal : (realWitPts seqGridWitRealPt w).card ≤ m_l1 := by
              unfold realWitPts
              calc _ ≤ ∑ _e : Fin m_l1, 1 := le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun e _ => by cases seqGridWitRealPt (w e) <;> simp)
                _ = m_l1 := by simp
            exact le_trans (Nat.cast_le.mpr (le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_image_le hReal))) (by push_cast; exact hKmpLe)
          have hPerPt : ∀ pt ∈ mustPts f w, (∑ Ω' ∈ otherBand1Lines f pt, ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂)) ≤
              (D : ℝ) * ∑ pr ∈ extraPairs_3 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) := fun pt hpt => by
            refine le_trans (Finset.sum_image_le_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _)) ?_
            have hOthC : ((otherLines f pt).card : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_trans (Finset.card_filter_le _ _) (le_trans Finset.card_image_le (by rw [Finset.card_univ]))
            calc _ ≤ ∑ _l ∈ otherLines f pt, ∑ pr ∈ extraPairs_3 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) := Finset.sum_le_sum fun l hl => by
                  set Ω := seqGridCandWit spec st₀ m₁ l {pt}
                  have hEqBi : (∑ w₁ ∈ Ω, ∑ w₂ ∈ Ω.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂)) =
                      ∑ pr ∈ Ω.biUnion (fun w₁ => (Ω.erase w₁).image fun w₂ => (w₁, w₂)), bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) := by
                    rw [Finset.sum_biUnion (fun a _ b _ hne => Finset.disjoint_left.mpr fun pr h1 h2 => by rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩; exact hne (congrArg Prod.fst hEq).symm)]
                    exact Finset.sum_congr rfl fun w₁ _ => (Finset.sum_image (f := fun pr => bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) (g := fun w₂ => (w₁, w₂)) (fun _ _ _ _ h => congrArg Prod.snd h)).symm
                  rw [hEqBi]; exact Finset.sum_le_sum_of_subset_of_nonneg (fun pr hpr => Finset.mem_biUnion.mpr ⟨pt, hpt, Finset.mem_biUnion.mpr ⟨l, hl, hpr⟩⟩) fun _ _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _)
              _ ≤ (D : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hOthC (Finset.sum_nonneg fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _))
          have hS : (∑ pt ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f pt, ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂)) ≤ K_sl * ((D : ℝ) * ∑ pr ∈ extraPairs_3 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) :=
            le_trans (Finset.sum_le_sum hPerPt) (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hMustC (mul_nonneg (Nat.cast_nonneg D) (Finset.sum_nonneg fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _))))
          rw [hScaleEq_op]; linarith only [mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 1 / 2)])
          (mul_nonneg zero_le_one (mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _) (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)))
      refine le_trans hStep1 (le_trans (loss_doubleWit_le_compiled_sum hDisjCells s Base_good (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) placedNewPts reqLine1 excl1 extraPairs_3 scaleRej hScale0_b9) ?_)
      simp only [mul_one]; exact le_of_eq (hPullEval (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) I_3 scaleRej ed_dbl 3 rfl (fun _ _ => rfl) (fun _ => rfl))
    have hB_D34 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
        ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
        ((∑ z ∈ openPts f, bitReal (seqGridPtHi s z)) + (if colEvent f w then 1 else 0))) ≤ hypergraphPoly (H_lo (4 : Fin 8).succ) (w_lo (4 : Fin 8).succ) (seqGridPiLoFin s) +
        hypergraphPoly (H_lo (5 : Fin 8).succ) (w_lo (5 : Fin 8).succ) (seqGridPiLoFin s) +
        hypergraphPoly (H_lo (6 : Fin 8).succ) (w_lo (6 : Fin 8).succ) (seqGridPiLoFin s) := by
      have hSplit : ∀ f w, (∑ z ∈ openPts f, bitReal (seqGridPtHi s z)) + (if colEvent f w then (1 : ℝ) else 0) ≤
          (∑ u ∈ (openPts f).image (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁), bitReal (seqGridWitHi s u)) +
          (∑ u ∈ extraWits_5 f, bitReal (seqGridWitHi s u)) +
          (1 * ∑ pr ∈ extraPairs_6 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) := fun f w => by
        have h4 : (∑ z ∈ openPts f, bitReal (seqGridPtHi s z)) = ∑ u ∈ (openPts f).image (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁), bitReal (seqGridWitHi s u) := by
          rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]; rfl
        have h56 : (if colEvent f w then (1 : ℝ) else 0) ≤ (∑ u ∈ extraWits_5 f, bitReal (seqGridWitHi s u)) + (1 * ∑ pr ∈ extraPairs_6 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) := by
          split_ifs with hCE
          · rcases hCE with ⟨w₁, hw1AO, hw1P, hw1Hi⟩ | ⟨pr, hpr6, h1, h2⟩
            · have h1Le : (1 : ℝ) ≤ ∑ u ∈ extraWits_5 f, bitReal (seqGridWitHi s u) := by
                calc (1 : ℝ) = bitReal (seqGridWitHi s (Sum.inl w₁)) := by change (1 : ℝ) = bitReal (seqGridPtHi s w₁); rw [hw1Hi]; rfl
                  _ ≤ ∑ u ∈ extraWits_5 f, bitReal (seqGridWitHi s u) := Finset.single_le_sum (f := fun u => bitReal (seqGridWitHi s u)) (fun _ _ => bitReal_nonneg _) (Finset.mem_image.mpr ⟨w₁, Finset.mem_filter.mpr ⟨hw1AO, hw1P⟩, rfl⟩)
              exact le_add_of_le_of_nonneg h1Le (mul_nonneg zero_le_one (Finset.sum_nonneg fun _ (_ : _ ∈ extraPairs_6 f w) => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _)))
            · have h2Le : (1 : ℝ) ≤ 1 * ∑ pr ∈ extraPairs_6 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) := by
                rw [one_mul]
                calc (1 : ℝ) = bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) := by rw [h1, h2]; norm_num [bitReal]
                  _ ≤ ∑ pr ∈ extraPairs_6 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) := Finset.single_le_sum (f := fun pr => bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) (fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _)) hpr6
              exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ (_ : _ ∈ extraWits_5 f) => bitReal_nonneg _) h2Le
          · exact add_nonneg (Finset.sum_nonneg fun _ _ => bitReal_nonneg _) (mul_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _)))
        linarith only [h4, h56]
      have hSum3 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) * ((∑ z ∈ openPts f, bitReal (seqGridPtHi s z)) + (if colEvent f w then 1 else 0))) ≤ (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) * (∑ u ∈ (openPts f).image (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁), bitReal (seqGridWitHi s u))) +
          (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) * (∑ u ∈ extraWits_5 f, bitReal (seqGridWitHi s u))) +
          (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) * (1 * ∑ pr ∈ extraPairs_6 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2))) := by
        simp_rw [← Finset.sum_add_distrib, ← mul_add]; exact Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hSplit f w) (mul_nonneg zero_le_one (mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _) (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)))
      have hC4 := le_trans (loss_singleWit_le_compiled_sum hDisjCells s Base_good (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) placedNewPts reqLine1 excl1 (fun f _ => (openPts f).image Sum.inl))
        (le_of_eq (hPullEval (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_4 1 ed_single 4 rfl (fun _ _ => rfl) (fun _ => rfl)))
      have hC5 := le_trans (loss_singleWit_le_compiled_sum hDisjCells s Base_good (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) placedNewPts reqLine1 excl1 (fun f _ => extraWits_5 f))
        (le_of_eq (hPullEval (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_5 1 ed_single 5 rfl (fun _ _ => rfl) (fun _ => rfl)))
      have hC6 := le_trans (loss_doubleWit_le_compiled_sum hDisjCells s Base_good (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) placedNewPts reqLine1 excl1 extraPairs_6 1 zero_le_one)
        (by simp only [mul_one]; exact le_of_eq (hPullEval (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) I_6 1 ed_dbl 6 rfl (fun _ _ => rfl) (fun _ => rfl)))
      linarith only [hSum3, hC4, hC5, hC6]
    have hB_D5 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
        ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
        (if preClosedEvent f w then 1 else 0)) ≤ hypergraphPoly (H_lo (7 : Fin 8).succ) (w_lo (7 : Fin 8).succ) (seqGridPiLoFin s) := by
      have hStep1 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (if preClosedEvent f w then 1 else 0)) ≤ ∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ u ∈ extraWits_7 f w, bitReal (seqGridWitHi s u)) := Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (by
          split_ifs with hPC
          · rcases hPC with ⟨u, hu7, huHi⟩
            calc (1 : ℝ) = bitReal (seqGridWitHi s u) := by rw [huHi]; rfl
              _ ≤ ∑ u ∈ extraWits_7 f w, bitReal (seqGridWitHi s u) := Finset.single_le_sum (f := fun u => bitReal (seqGridWitHi s u)) (fun _ _ => bitReal_nonneg _) hu7
          · exact Finset.sum_nonneg fun _ _ => bitReal_nonneg _)
          (mul_nonneg zero_le_one (mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _) (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)))
      exact le_trans hStep1 (le_trans (loss_singleWit_le_compiled_sum hDisjCells s Base_good (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) placedNewPts reqLine1 excl1 extraWits_7)
        (le_of_eq (hPullEval (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_7 1 ed_single 7 rfl (fun _ _ => rfl) (fun _ => rfl))))
    have hSum8 : (∑ j : Fin 8, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) =
        hypergraphPoly (H_lo (0 : Fin 8).succ) (w_lo (0 : Fin 8).succ) (seqGridPiLoFin s) +
        hypergraphPoly (H_lo (1 : Fin 8).succ) (w_lo (1 : Fin 8).succ) (seqGridPiLoFin s) +
        hypergraphPoly (H_lo (2 : Fin 8).succ) (w_lo (2 : Fin 8).succ) (seqGridPiLoFin s) +
        hypergraphPoly (H_lo (3 : Fin 8).succ) (w_lo (3 : Fin 8).succ) (seqGridPiLoFin s) +
        hypergraphPoly (H_lo (4 : Fin 8).succ) (w_lo (4 : Fin 8).succ) (seqGridPiLoFin s) +
        hypergraphPoly (H_lo (5 : Fin 8).succ) (w_lo (5 : Fin 8).succ) (seqGridPiLoFin s) +
        hypergraphPoly (H_lo (6 : Fin 8).succ) (w_lo (6 : Fin 8).succ) (seqGridPiLoFin s) +
        hypergraphPoly (H_lo (7 : Fin 8).succ) (w_lo (7 : Fin 8).succ) (seqGridPiLoFin s) := by simp [Fin.sum_univ_eight]
    have hLossSumLe :
        (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ pt ∈ openPts f ∪ mustPts f w, bitReal (seqGridThinHi s pt))) +
        (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ e : Fin m_l1, ∑ w' ∈ (candWit1 f e).erase (w e), bitReal (seqGridWitHi s w'))) +
        (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ e₀ : Fin m_l0, ∑ w' ∈ candWit0 f e₀, bitReal (seqGridWitHi s w'))) +
        (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          ((1 / 2 : ℝ) * ∑ pt ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f pt,
            ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂))) +
        (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          ((∑ z ∈ openPts f, bitReal (seqGridPtHi s z)) + (if colEvent f w then 1 else 0))) +
        (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (if preClosedEvent f w then 1 else 0)) ≤
        ∑ j : Fin 8, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s) := by
      rw [hSum8]
      exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hB_D1 hB_D21) hB_D20) hB_D2r) hB_D34) hB_D5).trans_eq (by ring)
    dsimp only at hMicro
    refine le_trans (sub_le_sub (le_of_eq hBaseEq.symm) hLossSumLe) (le_trans (le_of_eq ?_) hMicro)
    dsimp only [candWit1, candWit0, mustPts]
    refine congrArg₂ Sub.sub
      (Finset.sum_congr rfl fun f _ => Finset.sum_congr (by congr! 3) fun w _ => rfl)
      (congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd
        (Finset.sum_congr rfl fun f _ => Finset.sum_congr (by congr! 3) fun w _ => by congr 1)
        (Finset.sum_congr rfl fun f _ => Finset.sum_congr (by congr! 3) fun w _ => by congr 1))
        (Finset.sum_congr rfl fun f _ => Finset.sum_congr (by congr! 3) fun w _ => by congr 1))
        (Finset.sum_congr rfl fun f _ => Finset.sum_congr (by congr! 3) fun w _ => by congr 2))
        (Finset.sum_congr rfl fun f _ => Finset.sum_congr (by congr! 3) fun w _ => by congr 2; split_ifs <;> rfl))
        (Finset.sum_congr rfl fun f _ => Finset.sum_congr (by congr! 3) fun w _ => by congr 1; split_ifs <;> rfl))
  have hE0_0 : partialExpect pLo (H_lo 0) (w_lo 0) ∅ = ∑ fw ∈ I_base, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2, pLo a := by
    rw [hCompPE0 pLo ∅]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty, one_mul]; rfl
  exact ⟨H_lo, w_lo, E_lo, E'_lo,
    hCompW0,
    hCompDeg,
    fun _ => mul_nonneg (mul_nonneg (mul_nonneg hCloEp0 (pow_nonneg hLPos_b9.le (7 * q.Mfac))) hEps0_b9) hV0,
    fun _ => by dsimp only [E_lo, E'_lo]; exact mul_le_mul_of_nonneg_right hEpToE_op hV0,
    fun j => Fin.cases (by rw [hE0_0]; exact le_trans hBase0_op (mul_le_mul_of_nonneg_right hCe0LeE hV0))
      (fun j' => le_trans (hLossEmpty j') (by
        have h1 : C_lo_loss * ε_win * V ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V := by
          have hL7 : (1 : ℝ) ≤ (egloL n) ^ (7 * q.Mfac) := one_le_pow₀ hLGe1
          have := mul_le_mul hLossLeEp hL7 zero_le_one hCloEp0
          have := mul_le_mul_of_nonneg_right this (mul_nonneg hEps0_b9 hV0); exact (le_of_eq (by ring)).trans (this.trans_eq (by ring))
        exact le_trans h1 (mul_le_mul_of_nonneg_right hEpToE_op hV0))) j,
    fun j A hANE => Fin.cases (by
      rw [hCompPE0 pLo A]
      by_cases hAd : d < A.card
      · have hEmp : I_base.filter (fun fw => A ⊆ edgeBase fw) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw => by
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeBase fw).card ≤ P_new.card + m_l1 := le_trans (seqGridLoBaseEdge_card_le spec st₀ m₁ A_win _ _) (Nat.add_le_add_right Finset.card_image_le _)
          exact absurd (le_trans h1 (le_trans h2 (le_trans (Nat.le_add_right _ 2) hDegBase))) (not_le.mpr hAd)
        rw [hEmp, Finset.sum_empty]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCloEp0 (pow_nonneg hLPos_b9.le (7 * q.Mfac))) hEps0_b9) hV0
      · simp only [one_mul]
        exact le_trans (hBaseNE A hANE (not_lt.mp hAd)) (le_trans hSsavLeEpsL
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCsavLeEp (pow_nonneg hLPos_b9.le (7 * q.Mfac))) hEps0_b9) hV0)))
      (fun j' => hLossNE j' A hANE) j,
    fun _ => hKvCore_op,
    by rw [hE0_0]; exact hMean0,
    by calc ∑ j : Fin 8, partialExpect pLo (H_lo j.succ) (w_lo j.succ) ∅
          ≤ ∑ _j : Fin 8, C_lo_loss * ε_win * V := Finset.sum_le_sum fun j _ => hLossEmpty j
        _ = 8 * (C_lo_loss * ε_win * V) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
        _ ≤ 8 * ((1 / 64 : ℝ) * G) := mul_le_mul_of_nonneg_left hLossTo64_op (by norm_num)
        _ = (1 / 8 : ℝ) * G := by ring,
    hSandLo⟩



noncomputable def conResLateLoProp
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) (C_g : ℝ) (hCg : 2 ≤ C_g) : Prop :=
    let p := certScheduleBaseActual
    let d : ℕ := q.Mfac + 2
    let C_con : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * Fintype.card (PaperBand1DirIdx p.R0)) * C_con
    let γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
    let δ : ℝ := γ / 2
    ∃ N_llo : ℕ, 100 ≤ N_llo ∧ ∀ n ≥ N_llo, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let R_bdy := Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let lam : ℝ := (2 * (d : ℝ) + 20) * Real.log (n : ℝ)
      let ε_win : ℝ := (n : ℝ) ^ (-δ)
      ∀ (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
        (∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
          ∀ k ≤ paperRefinedCellExitTick n p.R0 c,
            (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k c) →
        ∀ {M : ℕ} (hMLo : p.Maux + 1 ≤ M) (hMHi : M ≤ p.Mstk)
          (r : ConResIdx n p.R0 M_dir m_micro D₀ M)
          (hrLen : 3 * p.Maux + 4 ≤ r.pathLen)
          (hElig : ConResIsEligible (RB2 := RB2) (R_bdy := R_bdy) hn hm r)
          (kFin : Fin (N + 1))
          (hk0Lt : conResK0 r < kFin.1)
          (hkLeAct : kFin.1 ≤ conResKAct (N := N) q r)
          (hk1Lt : conResK0 r + Nat.floor (((conResKAct (N := N) q r - conResK0 r : ℕ) : ℝ) / (egloL n) ^ 4) < kFin.1),
          let k₀ := conResK0 r
          let k := kFin.1
          let k₀Fin : Fin (N + 1) := ⟨k₀, Nat.lt_succ_of_le (le_trans hk0Lt.le (Nat.le_of_lt_succ kFin.2))⟩
          ∀ (pref₀ : Fin (k₀ + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
            let st₀ := pref₀ (Fin.last k₀)
            let m₁ := k - k₀
            let hmLe : m₁ ≤ N - k₀ := Nat.sub_le_sub_right (Nat.le_of_lt_succ kFin.2) k₀
            let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun j =>
              r.template.midPlaced j = true ∧ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀
            let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true ∧ j ∉ P_old
            0 < prefixFiberProb (markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N) k₀Fin pref₀ →
            ¬ ruleGloBand1LineOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀Fin pref₀ →
            ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 k₀Fin pref₀ →
            ¬ ruleExtBand2SubstOpen hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀Fin pref₀ →
            ¬ ruleExtBand2CornerGrazing hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀Fin pref₀ →
            HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k₀ st₀ →
            PreExtBoundAt hn M_dir RB2 k₀ st₀ →
            ConTierBoundAt hn M_dir RB2 R_bdy m_micro D₀ M hm C_con k₀ st₀ →
            (∀ M', p.Maux ≤ M' → M' < p.Mstk → ConTierBoundAt hn M_dir RB2 R_bdy m_micro D₀ M' hm C_con k₀ st₀) →
            StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k₀ st₀ →
            (0 < k₀ → ∀ τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0,
              let rPar := conResMkParent r P_old P_new τ
              |conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ rPar st₀ -
                conResVRef hn M_dir RB2 R_bdy hm D₀ rPar k₀| ≤
                conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ rPar k₀ +
                C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ rPar k₀) →
            ¬ conResRetired r k st₀ →
            ∀ (A_win : Finset (PaperRefinedCell p.R0))
              (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
              (hASub : A_win ⊆ spec.A_cur k₀)
              (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
              (L_lo L_mid : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ)
              (p_c : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℝ)
              (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
              (pVirtLo pVirtDel : Fin m₁ → PaperBand1LineIdx n p.R0 → ℝ)
              (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
              (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
              (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
              (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
              (ρ_min : ℝ) (D_lo D_hi : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ),
              let μ_grid := seqGridProbSpace spec st₀ n k₀ m₁ (N - k₀) A_win hAWin hFNe
                L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
              let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
              let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0))
              let C_b1_late : ℝ := 2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt +
                2 * (certMaxStageRate / (0.225 * certEpsDir))
              (∀ j ∈ P_new,
                let c := band3RegionResCell (r.template.region (midSlot j))
                ∃ (hcA : c ∈ A_win),
                  let p_j := 1 - (1 - p_c ⟨c, hcA⟩) ^ (L_lo ⟨c, hcA⟩)
                  let ideal := (concreteRhoCell n k c / (n : ℝ)) /
                    ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c)
                  (1 - 10 * ε_win) * ideal ≤ p_j ∧ p_j ≤ (1 + 10 * ε_win) * ideal) →
              (∀ (c) (hc : c ∈ A_win), ∀ (w : Fin n × Fin n) (hw : w ∈ st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c),
                let hwA : seqGridWitActive spec st₀ A_win (Sum.inl w) := Finset.mem_biUnion.mpr ⟨c, hc, hw⟩
                (∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b (Sum.inl w) hwA)) ≤
                  (2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c)) →
              (k₀ = 0 → ∀ (i : Fin (2 * r.pathLen + 1)), i ∈ r.freeOpenSlots →
                ∀ (d_i : PaperBand1DirIdx p.R0), r.template.sig i d_i = true →
                ∀ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r,
                  let l := band1LineOfPtDir d_i (f i)
                  let c := band3RegionResCell (r.template.region i)
                  (1 - 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i ≤
                    (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win)).attach,
                      pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) ∧
                  (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win)).attach,
                      pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) ≤
                    (1 + 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i) →
              (∀ (l : PaperBand1LineIdx n p.R0) (excl : Finset (Fin n × Fin n)),
                (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
                  ∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b w.1 (Finset.mem_filter.mp w.2).2)) ≤
                  C_b1_late * ((m₁ : ℝ) / (n : ℝ))) →
              (∀ v : Fin n × Fin n, pLo (loThinCoord spec st₀ m₁ A_win v) ≤
                (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) * (m₁ : ℝ)) →
              (∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
                0 < μ_grid.prob s →
                k ≤ prefixStop rStop (gluePrefixSuffix k₀Fin pref₀ (fun i => (s.ω_seq i).st)) →
                SeqGridGoodDensAll hmLe ρ_min s ∧
                (∀ (t : Fin m₁) (l : PaperBand1LineIdx n p.R0),
                  (((s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st.lineState l).1 < 2) →
                  pVirtLo t l ≤ pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ∧
                  pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ≤
                    1 - (1 - pVirtLo t l) * (1 - pVirtDel t l)) ∧
                (∀ (t : Fin m₁) (v : Fin n × Fin n),
                  pThinOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st v ≤ pThinHi t v)) →
              ∃ (H_lo : Fin (8 + 1) → Finset (Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))))
                (w_lo : Fin (8 + 1) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) → ℝ)
                (E_lo E'_lo : Fin (8 + 1) → ℝ),
                (∀ j, ∀ e ∈ H_lo j, 0 ≤ w_lo j e) ∧ (∀ j, ∀ e ∈ H_lo j, e.card ≤ d) ∧
                (∀ j, 0 ≤ E'_lo j) ∧ (∀ j, E'_lo j ≤ E_lo j) ∧
                (∀ j, partialExpect pLo (H_lo j) (w_lo j) ∅ ≤ E_lo j) ∧
                (∀ j, ∀ A, A.Nonempty → partialExpect pLo (H_lo j) (w_lo j) A ≤ E'_lo j) ∧
                (∀ j, kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam ^ d ≤ (1 / 36 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k) ∧
                (|partialExpect pLo (H_lo 0) (w_lo 0) ∅ - conResVRef hn M_dir RB2 R_bdy hm D₀ r k| ≤ (1 / 8 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k) ∧
                ((∑ j : Fin 8, partialExpect pLo (H_lo j.succ) (w_lo j.succ) ∅) ≤ (1 / 8 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k) ∧
                (∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
                  0 < μ_grid.prob s →
                  k ≤ prefixStop rStop (gluePrefixSuffix k₀Fin pref₀ (fun i => (s.ω_seq i).st)) →
                  ¬ conResRetired r k (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
                  ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
                  hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) -
                    (∑ j : Fin 8, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) ≤
                    conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st)

set_option maxHeartbeats 16000000 in
/-- **LATE-WINDOW (`k₁ < k ≤ k_act`) LOWER 9-POLYNOMIAL DISCHARGE FOR `E_con` (`M = p.Mstk`,
    `conRes_late_lo_discharge`)**:
    Given the shared `conRes_late_grid_setup` grid `(L_lo, L_mid, p_c, pVirtLo, pVirtDel, pThinHi)`,
    builds `(H_lo : Fin 9 → ..., w_lo, E_lo, E'_lo)` via `conRes_late_lo_build9` in BOTH branches
    `k₀ = 0` (`con_k0_zero_mean_match` + `con_diag_partialExpect_le` + `con_base_singleWit_collapse_le`
    + `conRes_lo_pin_bundle`) AND `k₀ > 0` (`con_parent_mean_match` + `conRes_lo_pin_bundle`)! -/
theorem conRes_late_lo_discharge
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) (C_g : ℝ) (hCg : 2 ≤ C_g) :
    conResLateLoProp hM hDiv80k hMSize q hQD D₀ C_g hCg := by
  unfold conResLateLoProp
  intro p d C_con C_stk1 γ δ
  have hCg0 : 0 ≤ C_g := le_trans (by norm_num) hCg
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set K_ref := (paperRefinedCellFinset p.R0 M_dir).card
  set c_step_g : ℝ := (2 * Real.exp q.K1) ^ (-(q.Mfac : ℤ))
  set C_rat : ℝ := max 1 (certMaxStageRate / certBeta1LoConst)
  have hCmsrPos : 0 < certMaxStageRate := certMaxStageRate_pos
  have hcStepPos : 0 < c_step_g := zpow_pos (mul_pos zero_lt_two (Real.exp_pos _)) _
  obtain ⟨_, _, N_cal4, _, _, hNcal100, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨N_reg, _, hReg⟩ := conRes_window_regime_data hM hDiv80k hMSize q hQD
  -- Exact matching constants for `conRes_late_lo_build9` & `conRes_lo_pin_bundle`:
  let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ D)
  let B_pt : ℝ := max 1 (2 * C_pt)
  let C_b1_late : ℝ := 2 * (K_ref : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt + 2 * (certMaxStageRate / (0.225 * certEpsDir))
  let K_fac : ℝ := max 2 (2 / ((0.225 * certEpsDir) ^ D))
  let c_old : ℝ := min 1 (min (1 / (20000 * (certMassDen : ℝ))) (certBeta1LoConst / (2 * (certMassDen : ℝ))))
  let C_w : ℝ := max 64 C_stk1
  let C_prev : ℝ := (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
  let C_gbAll : ℝ := 4096 + 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
  let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
  let C_bdy : ℝ := 2 * (D : ℝ) + 18 * p.C0 * p.eta1 + 6 * (K_ref : ℝ)
  let C_low : ℝ := 16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk)
  let C_gbPin : ℝ := 16384 * (C_prev * (C_bdy + 1) + C_gbT * C_w ^ p.Mstk)
  let C_col : ℝ := 3145728 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * C_w ^ p.Mstk + 786432 * C_prev * C_w ^ p.Mstk
  let C_bad_con : ℝ := (2 * (p.Mstk : ℝ) + 1) ^ 3 *
    (6291456 * (C_prev * (C_bdy + 4) + (C_gbAll + 64 * (K_ref : ℝ) * C_stk1 + 3) * C_w ^ p.Mstk) * C_w ^ p.Mstk +
      1572864 * C_prev * (C_gbAll + 64 * (K_ref : ℝ) * C_stk1 + 1) * C_w ^ p.Mstk)
  let C_pin_max : ℝ := max ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * 2) (40000 * C_w ^ p.Mstk)
  let C_pin_pref : ℝ := (2 : ℝ) ^ (2 * p.Mstk + 1) * (K_fac ^ q.Mfac)
  let C_th : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax
  let C_gb : ℝ := 1 + (10 * (D : ℝ)) / (0.225 * certEpsDir) + 576 * p.C0 * p.eta1 + (K_ref : ℝ) * C_stk1
  let C_line : ℝ := 64 + 10 * (p.R0 : ℝ) / (0.225 * certEpsDir)
  let C_d4 : ℝ := (D : ℝ) * (C_line * (K_ref : ℝ)) ^ 2 + 16 * (64 * (K_ref : ℝ)) ^ 2 + (K_ref : ℝ) ^ 2 * C_stk1
  let K_sl : ℝ := 2 * (p.Mstk : ℝ) + 1 + (q.Mfac : ℝ)
  let wtMax : ℝ := max 1 (max ((2 * (p.Mstk : ℝ) + 1) * (D : ℝ)) (K_sl * (D : ℝ)))
  let C_S : ℝ := K_sl * ((D : ℝ) + 1) * (C_th + C_b1_late + 2 * C_pt + (K_ref : ℝ) * C_gb * (2 * C_pt) + C_d4 * (2 * C_pt) ^ 2 + (K_ref : ℝ) * C_line * (2 * C_pt) + 1)
  let P_lo : ℝ := wtMax * ((d : ℝ) ^ 2 + 1) * (K_sl ^ 3 + 1) * ((D : ℝ) ^ 2 + 1)
  let C_e0 : ℝ := max ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac)
    (((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_con * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac))
  let C_ep_base : ℝ := ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max * (8 * (2 * C_rat) ^ q.Mfac)
  let C_pin_sav : ℝ := C_pin_pref * (C_bad_con + C_low + C_col + C_gbPin + B_pt) * (16 * (2 * C_rat) ^ q.Mfac)
  let C_sav0 : ℝ := max C_ep_base C_pin_sav
  have hExCloLoss : ∃ x : ℝ, (1 : ℝ) ≤ x ∧ C_sav0 ≤ x ∧ 50 * P_lo * (C_S + 1) ^ 2 * (C_e0 + C_sav0) ≤ x :=
    ⟨max 1 (max C_sav0 (50 * P_lo * (C_S + 1) ^ 2 * (C_e0 + C_sav0))),
      le_max_left 1 _, le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩
  rcases hExCloLoss with ⟨C_lo_loss, hClo1, hCloSav, hClo50⟩
  have hExCloE : ∃ x : ℝ, C_e0 ≤ x ∧ C_lo_loss ≤ x := ⟨max C_e0 C_lo_loss, le_max_left _ _, le_max_right _ _⟩
  rcases hExCloE with ⟨C_lo_E, hCe0LeE_top, hCloLeE⟩
  let C_lo_Ep : ℝ := C_lo_loss
  have hClo0 : (0 : ℝ) ≤ C_lo_loss := le_trans zero_le_one hClo1
  have hCloE0_top : (0 : ℝ) ≤ C_lo_E := le_trans hClo0 hCloLeE
  let c_min_rho : ℝ := 1 / (20000 * (certMassDen : ℝ))
  let c_min_b1 : ℝ := certBeta1LoConst / (2 * (certMassDen : ℝ))
  let C_par : ℝ := ((330000 : ℝ) ^ q.Mfac + C_g) * ((2 : ℝ) ^ (D * p.Mstk)) * (2 ^ (2 * p.Mstk + 1)) *
    (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) * (1 / (min 1 (min c_min_rho c_min_b1)) ^ q.Mfac)
  have hcOldPos : 0 < c_old := lt_min zero_lt_one (lt_min (div_pos zero_lt_one (mul_pos (by norm_num) (by unfold certMassDen; norm_num))) (div_pos certBeta1LoConst_pos (mul_pos zero_lt_two (by unfold certMassDen; norm_num))))
  have hKfac1 : (1 : ℝ) ≤ K_fac := le_trans (by norm_num) (le_max_left 2 _)
  have hEpsDirPos_lo : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hCpinMax0 : 0 ≤ C_pin_max := le_trans (mul_nonneg (by norm_num) (pow_nonneg (le_trans (by norm_num) (le_max_left (64 : ℝ) C_stk1)) _)) (le_max_right _ _)
  have hCe0_0 : 0 ≤ C_e0 := le_trans (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (le_trans zero_le_one hKfac1) _)) (le_max_left _ _)
  have hCrat0_lo : 0 ≤ C_rat := le_trans zero_le_one (le_max_left 1 _)
  have hCsav0_0 : 0 ≤ C_sav0 := le_trans (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (le_trans zero_le_one hKfac1) _)) (pow_nonneg (Nat.cast_nonneg _) _)) hCpinMax0) (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg (by norm_num) hCrat0_lo) _))) (le_max_left _ _)
  have hCloLoss0 : 0 ≤ C_lo_loss := hClo0
  have hCloE0 : 0 ≤ C_lo_E := hCloE0_top
  have hCg0_lo : 0 ≤ C_g := hCg0
  have hCpt0_lo : 0 ≤ C_pt := div_nonneg (by norm_num) (pow_nonneg (mul_nonneg (by norm_num) hEpsDirPos_lo.le) _)
  have hCcon0_lo : 0 ≤ C_con := add_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
  have hCstk10_lo : 0 ≤ C_stk1 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) hCcon0_lo
  have hCpar0_lo : 0 ≤ C_par :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (pow_nonneg (by norm_num) _) hCg0) (pow_nonneg (by norm_num) _)) (pow_nonneg (by norm_num) _))
      (div_nonneg zero_le_one (pow_nonneg (mul_nonneg (by norm_num) hEpsDirPos_lo.le) _)))
      (div_nonneg zero_le_one (pow_nonneg hcOldPos.le _))
  -- Asymptotic thresholds:
  let C_mm : ℝ := 64 * (80 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 32 * (p.Mstk : ℝ) + 12) * 10 / c_step_g +
    64 * C_lo_loss / c_step_g + 160 * ((q.Mfac : ℝ) + (2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 2) + 1
  have hGammaPos_lo : 0 < γ := div_pos p.eta1_pos (mul_pos (by norm_num) q.Mfac_pos)
  have hDeltaPos_lo : 0 < δ := div_pos hGammaPos_lo zero_lt_two
  obtain ⟨N_mm, _, hNmm⟩ := exists_N_const_mul_log_pow_le_rpow (C := C_mm) (δ := δ)
    hDeltaPos_lo (4 * q.Mfac + 1)
  obtain ⟨N_fv, _, hNfv⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 64 * C_par / c_step_g + 1) (δ := p.eta1 / 800) (div_pos p.eta1_pos (by norm_num)) 1
  obtain ⟨N_sav, _, hNsav⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 64 * ((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 / c_step_g + 1) (δ := p.eta1 / 12 - δ)
    (by dsimp only [δ, γ]; have hM1 : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 66) q.Mfac_ge_66)
        have h32 : p.eta1 / (16 * (q.Mfac : ℝ)) / 2 ≤ p.eta1 / 32 := by rw [div_div]; exact div_le_div_of_nonneg_left p.eta1_pos.le (by norm_num) (by linarith only [hM1])
        linarith only [h32, p.eta1_pos]) (4 * q.Mfac + 1)
  let C_qsl_b : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip + certMaxStageRate + 1
  have hCqslb0_lo : 0 ≤ C_qsl_b :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.uMax_pos.le) p.eta1_pos.le) (by unfold certAlphaDiscDerivMax; norm_num)) (by unfold certAlphaDiscStepLip; norm_num)) hCmsrPos.le) zero_le_one
  obtain ⟨N_qsl, _, hNqsl⟩ := exists_N_const_mul_log_pow_le_rpow (C := C_qsl_b + 1) (δ := δ)
    hDeltaPos_lo 2
  let c_min_s : ℝ := min (0.225 * certEpsDir / (1 + 10 / (0.45 * certEpsDir))) (certBeta1LoConst / (2 * (certMassDen : ℝ)))
  let C_lip_s : ℝ := (5 / certEpsDir) * certMaxStageRate / c_min_s
  obtain ⟨N_sig, _, hNsig⟩ := exists_N_const_mul_log_pow_le_rpow (C := 2 * ((D : ℝ) + 1) * C_lip_s + 1) (δ := δ)
    hDeltaPos_lo 1
  let C_kv_lo : ℝ := 36 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (max C_lo_E C_lo_Ep / c_step_g + 1)
  obtain ⟨N_kv, _, hNkv⟩ := exists_N_const_mul_log_pow_le_rpow (C := C_kv_lo) (δ := δ / 2)
    (div_pos hDeltaPos_lo zero_lt_two) (d + 4 * q.Mfac + 1)
  obtain ⟨N_log, _, hNlog⟩ := exists_N_const_mul_log_pow_le_rpow (C := 1) (δ := (1 / 100 : ℝ) * certEps0)
    (mul_pos (by norm_num) (by unfold certEps0; norm_num)) 1
  let N_llo : ℕ := max (max N_cal4 N_reg) (max (max N_mm N_fv) (max (max N_sav N_qsl) (max (max N_sig N_kv) N_log)))
  refine ⟨N_llo, le_trans hNcal100 (le_trans (le_max_left _ _) (le_max_left _ _)), fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 R_bdy spec lam ε_win rStop hQSlLo M hMLo hMHi r hrLen hElig kFin hk0Lt hkLeAct hk1Lt k₀ k k₀Fin pref₀ st₀ m₁ hmLe P_old P_new hPos0 hNotB1_0 hNotHaz0 hNotSubst0 hNotGraz0 hHS0 hPre0 hCon0 hConAux0 hStk1_0 hParTrack hNotRet0 A_win hAWin hASub hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 ρ_min D_lo D_hi μ_grid pLo _ _ hPtApprox hPtWtSum hWitApprox0 hWitSumAll hThinMax hEnvS
  rcases prefixFiberProb_pos_invariants hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 le_rfl hPos0 with
    ⟨hInit0, hInv0, hDisj0, hInv1_0, _⟩
  have hnL : max N_cal4 N_reg ≤ n := le_trans (le_max_left _ _) hnGe
  have hnR : max (max N_mm N_fv) (max (max N_sav N_qsl) (max (max N_sig N_kv) N_log)) ≤ n := le_trans (le_max_right _ _) hnGe
  have hnCal : N_cal4 ≤ n := le_trans (le_max_left _ _) hnL
  have hnReg : N_reg ≤ n := le_trans (le_max_right _ _) hnL
  have hnMm : N_mm ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR)
  have hnFv : N_fv ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR)
  have hnR2 : max (max N_sav N_qsl) (max (max N_sig N_kv) N_log) ≤ n := le_trans (le_max_right _ _) hnR
  have hnSav : N_sav ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR2)
  have hnQsl : N_qsl ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR2)
  have hnR3 : max (max N_sig N_kv) N_log ≤ n := le_trans (le_max_right _ _) hnR2
  have hnSig : N_sig ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR3)
  have hnKv : N_kv ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR3)
  have hnLog : N_log ≤ n := le_trans (le_max_right _ _) hnR3
  have hn100 : 100 ≤ n := le_trans hNcal100 hnCal
  have hn3 : 3 ≤ n := le_trans (by decide : 3 ≤ 100) hn100
  have hn8 : 8 ≤ n := le_trans (by decide : 8 ≤ 100) hn100
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 100) hn100)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one hn3
  have hLPos : 0 < egloL n := lt_of_lt_of_le zero_lt_one hLGe1
  have hLogRB2 : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 / 100 : ℝ) * certEps0) := by
    have h := hNlog n hnLog; simpa using h
  rcases hCal4 n hnCal hn with ⟨hR0RB2, hRB2Pos, hRB2LeRbdy, hRbdyLeN, hmRB2LeN, hRB2Graz, hRB219, _,
    hMicroSqDiv, hMomMicro, hMomBdy, hMomRB2, hSn, hnDen, hLBig, _, _, _, hBetaCap, _, hQslSmall, _, _, hRbdyLo, hRbdyHi, _⟩
  set m_hi := Nat.floor ((n : ℝ) ^ (1 - γ))
  set B_inv : ℝ := (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)
  have hBinv1 : 1 ≤ B_inv := by
    have h1 : (1 : ℝ) ≤ (2 * C_rat) ^ q.Mfac := one_le_pow₀ (by dsimp only [C_rat]; linarith only [le_max_left (1 : ℝ) (certMaxStageRate / certBeta1LoConst)])
    have h2 : (1 : ℝ) ≤ (egloL n) ^ (7 * q.Mfac) := one_le_pow₀ hLGe1
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 4) := Real.one_le_rpow hn1 (div_nonneg p.eta1_pos.le (by norm_num))
    dsimp only [B_inv]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  rcases hReg n hnReg hn hm hMHi r hElig with ⟨hmGap, hk0AddN, hk0Lt1, hk1LeAct, hkActLe, _, hAllReg, _, hInvProdAll⟩
  change conResKAct (N := N) q r ≤ k₀ + m_hi at hkActLe
  have hm₁LeMhi : m₁ ≤ m_hi := Nat.sub_le_of_le_add (by rw [add_comm]; exact le_trans hkLeAct hkActLe)
  have hm₁LeGap : m₁ + 2 ≤ n / certMassDen := le_trans (Nat.add_le_add_right hm₁LeMhi 2) hmGap
  have hkLeN : k ≤ N := le_trans hkLeAct (le_trans hkActLe hk0AddN)
  have hk0LtN : k₀ < N := lt_of_lt_of_le hk0Lt hkLeN
  have hPathLe : r.pathLen ≤ p.Mstk := by dsimp only [p] at *; cases r <;> dsimp [ConResIdx.pathLen] <;> omega
  have hDisjCells : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂) :=
    fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hpLo0 : ∀ i, 0 ≤ pLo i := fun i =>
    (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).1
  set S1 := r.freeOpenSlots.sigma fun i =>
    Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
  set P_fac : ℝ := (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
    (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)
  set V : ℝ := P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k
  set G : ℝ := conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k
  have hFl0 : 0 ≤ conResGeoFloor r := by
    have hLog0 : 0 ≤ Real.log (n : ℝ) := le_trans zero_le_one hLogGe1
    cases r with
    | tier0 _ _ _ =>
      unfold conResGeoFloor
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (pow_nonneg (mul_nonneg (sq_nonneg _) hLog0) _)
    | tier1 _ _ _ =>
      unfold conResGeoFloor
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hnPos.le) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (by norm_num)) (Nat.cast_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (pow_nonneg (mul_nonneg (sq_nonneg _) hLog0) _)
    | tier2 _ _ _ =>
      unfold conResGeoFloor
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (add_nonneg (Nat.cast_nonneg _) zero_le_one))) (by norm_num)) (Nat.cast_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (pow_nonneg (mul_nonneg (sq_nonneg _) hLog0) _)
  have hVScale0 : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k := by
    unfold conResVScale; exact mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card) hFl0)
      (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hPfac0 : 0 ≤ P_fac := mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k hk0Lt hkLeAct).1 i hi).le)
    (Finset.prod_nonneg fun e he => ((hAllReg k hk0Lt hkLeAct).2.1 e he).le)
  have hV0 : 0 ≤ V := mul_nonneg hPfac0 hVScale0
  have hGPos : 0 ≤ G := by
    dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1, (hAllReg k hk0Lt hkLeAct).2.2.2.2]
    exact mul_nonneg (le_trans (div_nonneg hcStepPos.le hLPos.le) (hAllReg k hk0Lt hkLeAct).2.2.1) hV0
  have hVToG : V ≤ (egloL n / c_step_g) * G := by
    have hGVLo : c_step_g / egloL n ≤ conResGV q r k := (hAllReg k hk0Lt hkLeAct).2.2.1
    dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1, (hAllReg k hk0Lt hkLeAct).2.2.2.2]
    have hM := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGVLo hV0) (div_nonneg hLPos.le hcStepPos.le)
    have hEq : (egloL n / c_step_g) * (c_step_g / egloL n * V) = V := by field_simp [hcStepPos.ne', hLPos.ne']
    linarith only [hM, hEq]
  have hQSlWinK : ∀ c : PaperRefinedCell p.R0, (1 / 2 : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c ≤ concreteQSlCell hn M_dir RB2 k c := fun c =>
    (concreteQSlCell_window_ratio hn3 M_dir RB2 k₀ m₁ (by dsimp only [m₁]; rw [Nat.add_sub_of_le hk0Lt.le]; exact hkLeN) c (by
      have h1 : (m₁ : ℝ) ≤ (m_hi : ℝ) := Nat.cast_le.mpr hm₁LeMhi
      have hB0 : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)) :=
        mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.uMax_pos.le) p.eta1_pos.le) (by unfold certAlphaDiscDerivMax; norm_num)) (div_nonneg (by unfold certAlphaDiscStepLip; norm_num) (mul_nonneg (by norm_num) hnPos.le))) (div_nonneg hLogPos.le hnPos.le)
      exact le_trans (mul_le_mul_of_nonneg_right h1 hB0) (le_trans (le_trans hQslSmall (min_le_left _ _)) (by norm_num)))
      k hk0Lt.le (by dsimp only [m₁]; rw [Nat.add_sub_of_le hk0Lt.le])).1
  -- Partition & liveness helpers for `r`, `P_old`, `P_new`:
  have hMidInj : Function.Injective (midSlot (m := r.pathLen)) := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hMidNP : ∀ j : Fin r.pathLen, ¬ r.isPinnedSlot (midSlot j) := fun j => by
    cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega
  have hPartP : P_old ∪ P_new = Finset.univ.filter (fun j : Fin r.pathLen => r.template.midPlaced j = true) := by
    ext j; simp only [P_old, P_new, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hO : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀
      · exact Or.inl ⟨h, hO⟩
      · exact Or.inr ⟨h, fun hM => hO hM.2⟩
  have hDisjP : Disjoint P_old P_new := Finset.disjoint_left.mpr fun j hjO hjN => (Finset.mem_filter.mp hjN).2.2 hjO
  have hPlEq : r.template.placedSlots = (P_old ∪ P_new).image (midSlot (m := r.pathLen)) := by
    ext i; simp only [Band3PathTemplateRes.placedSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hPartP]
    constructor
    · intro hPl; rcases (isPlaced_iff_midPlaced_slot r.template i).mp hPl with ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; rwa [Band3PathTemplateRes.isPlaced_midSlot]
  have hCardPlS1 : r.template.placedSlots.card + S1.card ≤ q.Mfac := by
    have hEq : S1.card = r.freeState1Count := by dsimp only [S1]; rw [Finset.card_sigma]; rfl
    rw [hEq]; exact conRes_fac_le_Mfac q hQD hMHi r
  rcases conRes_bdyLive_of_not_retired r k st₀ hNotRet0 with ⟨hLiveOpK, hBdyLive0⟩
  have hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∧
      k₀ ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i)) := fun i hi hNotO => by
    have hNP : ¬ r.isPinnedSlot i := (Finset.mem_filter.mp hi).2.1
    by_cases hPl : r.template.isPlaced i = true
    · have hiPl : i ∈ r.template.placedSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩
      have hLv := hElig.2.2 i hiPl
      rcases (isPlaced_iff_midPlaced_slot r.template i).mp hPl with ⟨j, hjT, rfl⟩
      have hEntLe : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) ≤ k₀ :=
        Finset.le_sup (f := fun i => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i))) hiPl
      have hEntGe : k₀ ≤ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) := by
        by_contra hLt; exact hNotO ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjT, not_le.mp hLt⟩, rfl⟩
      have hCons := conResGeo_nonempty_phase1_consistent hn hm r hElig.1 (midSlot j) hNP
      have hGap := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) (band3RegionResCell (r.template.region (midSlot j))) hLv
      exact ⟨hLv, le_trans hEntGe (le_trans (Nat.le_add_right _ _) hGap)⟩
    · have hiOp : i ∈ r.freeOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hPl⟩, hNP⟩
      exact ⟨(hLiveOpK i hiOp).1, le_trans hk0Lt.le (hLiveOpK i hiOp).2⟩
  -- Core saving & rate bounds for `hRates`:
  have hEps0_lo : 0 ≤ ε_win := Real.rpow_nonneg hnPos.le _
  have hCmmQ0 : 0 ≤ ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) :=
    add_nonneg (add_nonneg (mul_nonneg (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_one) (Nat.cast_nonneg _)) (mul_nonneg zero_le_two (Nat.cast_nonneg _))) zero_le_one
  have hCmmP1 : 0 ≤ 64 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) + 32 * (p.Mstk : ℝ) + 12) * 10 / c_step_g :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (by norm_num) hCmmQ0)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (by norm_num))) (by norm_num)) hcStepPos.le
  have hCmmP2 : 0 ≤ 64 * C_lo_loss / c_step_g := div_nonneg (mul_nonneg (by norm_num) hCloLoss0) hcStepPos.le
  have hCmmP3 : 0 ≤ 160 * ((q.Mfac : ℝ) + (2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 2) :=
    mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_one) (Nat.cast_nonneg _))) (mul_nonneg zero_le_two (Nat.cast_nonneg _))) (by norm_num))
  have hCmm0_lo : 0 ≤ C_mm := add_nonneg (add_nonneg (add_nonneg hCmmP1 hCmmP2) hCmmP3) zero_le_one
  have h2CratPow0 : 0 ≤ (2 * C_rat) ^ q.Mfac := pow_nonneg (mul_nonneg zero_le_two hCrat0_lo) _
  have hLogPowGe1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := one_le_pow₀ hLogGe1
  have hLogLeRpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
    have hB := hNmm n hnMm
    have hC1 : (1 : ℝ) ≤ C_mm := by dsimp only [C_mm]; linarith only [hCmmP1, hCmmP2, hCmmP3]
    have hLP : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) :=
      ((pow_one (Real.log (n : ℝ))).symm.le.trans (pow_le_pow_right₀ hLogGe1 (by clear * -; omega)))
    exact le_trans (le_mul_of_one_le_left hLogPos.le hC1) (le_trans (mul_le_mul_of_nonneg_left hLP (le_trans zero_le_one hC1)) hB)
  have hm₁DivN : (m₁ : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
    have h1 : (m₁ : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr hm₁LeMhi) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
    rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne']; simpa [sub_eq_add_neg, add_comm] using h1
  have hm₁LogDivN : ((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ) ≤ ε_win := by
    have h2 : (n : ℝ) ^ (-γ) * (n : ℝ) ^ δ = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
    exact le_trans (mul_le_mul hm₁DivN hLogLeRpow hLogPos.le (Real.rpow_nonneg hnPos.le _)) h2.le
  have hEpsSmall : 10 * ε_win ≤ 1 / 4 := by
    have hB := hNmm n hnMm
    have h1 : (40 : ℝ) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by norm_num) hLogPowGe1)
      (le_trans (mul_le_mul_of_nonneg_right (by dsimp only [C_mm]; have hM66 : (66 : ℝ) ≤ (q.Mfac : ℝ) := (by exact_mod_cast q.Mfac_ge_66); linarith only [hM66, hCmmP1, hCmmP2, hCmmQ0]) (pow_nonneg hLogPos.le _)) hB)
    have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp only [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
    rw [hEq, mul_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h1]
  have hEpsLe1 : ε_win ≤ 1 := by linarith only [hEpsSmall, hEps0_lo]
  have hL7LeLog : (egloL n) ^ (7 * q.Mfac) ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by
    calc (egloL n) ^ (7 * q.Mfac) ≤ (egloL n) ^ (2 * (4 * q.Mfac + 1)) := pow_le_pow_right₀ hLGe1 (by clear * -; omega)
      _ = ((egloL n) ^ 2) ^ (4 * q.Mfac + 1) := by rw [pow_mul]
      _ = (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by rw [egloL_sq_eq_log (le_trans (by decide : 1 ≤ 100) hn100)]
  have hRB2InvBinv : (1 / (RB2 : ℝ)) * B_inv ≤
      8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) := by
    have hM1 : (1 : ℝ) ≤ (m_micro : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
    have h1 : 1 / (RB2 : ℝ) ≤ (m_micro : ℝ) ^ 2 / (RB2 : ℝ) := div_le_div_of_nonneg_right hM1 (Nat.cast_nonneg _)
    have hExp : (n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4) = (n : ℝ) ^ (-(p.eta1 / 12)) := by
      rw [← Real.rpow_add hnPos]; congr 1; ring
    calc (1 / (RB2 : ℝ)) * B_inv ≤ (8 * (n : ℝ) ^ (-(p.eta1 / 3))) * B_inv := mul_le_mul_of_nonneg_right (le_trans h1 hMicroSqDiv) (le_trans zero_le_one hBinv1)
      _ = 8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4)) := by dsimp only [B_inv]; exact alg_rb2_binv _ _ _ _
      _ = _ := by rw [hExp]
  have hLowBinv : (RB2 : ℝ) * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * B_inv ≤
      (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) := by
    have hEta25 : (n : ℝ) ^ (p.eta1 / 4) ≤ (n : ℝ) ^ ((25 / 100 : ℝ) * certEps0) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by have hE : p.eta1 ≤ certEps0 := p.eta1_le_eps0; linarith only [hE])
    have hProd3 : (RB2 : ℝ) * (n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0) * (n : ℝ) ^ (p.eta1 / 4) ≤ (n : ℝ) ^ (-(p.eta1 / 12)) := by
      calc (RB2 : ℝ) * (n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0) * (n : ℝ) ^ (p.eta1 / 4)
          ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) * (n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((25 / 100 : ℝ) * certEps0) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hRB219 (Real.rpow_nonneg hnPos.le _)) hEta25 (Real.rpow_nonneg hnPos.le _) (mul_nonneg (Real.rpow_nonneg hnPos.le _) (Real.rpow_nonneg hnPos.le _))
        _ = (n : ℝ) ^ (-(32 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
        _ ≤ (n : ℝ) ^ (-(p.eta1 / 12)) := Real.rpow_le_rpow_of_exponent_le hn1 (by have hE : p.eta1 ≤ certEps0 := p.eta1_le_eps0; unfold certEps0 at *; linarith only [hE])
    have hM := mul_le_mul_of_nonneg_left hProd3 (mul_nonneg h2CratPow0 (pow_nonneg hLPos.le (7 * q.Mfac)))
    dsimp only [B_inv]; exact alg_low_binv hM
  have hCollBinv : (RB2 : ℝ) * ((1 / (n : ℝ)) * B_inv) ≤
      (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) := by
    have hRB2Quarter : (RB2 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      le_trans hRB2Graz (Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num))
    have hProd3 : (RB2 : ℝ) * (1 / (n : ℝ)) * (n : ℝ) ^ (p.eta1 / 4) ≤ (n : ℝ) ^ (-(p.eta1 / 12)) := by
      calc (RB2 : ℝ) * (1 / (n : ℝ)) * (n : ℝ) ^ (p.eta1 / 4)
          ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (p.eta1 / 4) := by
            rw [Real.rpow_neg hnPos.le, Real.rpow_one, one_div]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRB2Quarter (inv_nonneg.mpr hnPos.le)) (Real.rpow_nonneg hnPos.le _)
        _ = (n : ℝ) ^ (-(3 / 4 : ℝ) + p.eta1 / 4) := by rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
        _ ≤ (n : ℝ) ^ (-(p.eta1 / 12)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [p.eta1_lt_one_div_seven])
    have hM := mul_le_mul_of_nonneg_left hProd3 (mul_nonneg h2CratPow0 (pow_nonneg hLPos.le (7 * q.Mfac)))
    dsimp only [B_inv]; exact alg_coll_binv hM
  set S_sav : ℝ := C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * V
  have hSsav0 : 0 ≤ S_sav := mul_nonneg (mul_nonneg (mul_nonneg hCsav0_0 (pow_nonneg (le_trans zero_le_one hLGe1) _)) (Real.rpow_nonneg hnPos.le _)) hV0
  have hSavTo64 : ((q.Mfac : ℝ) ^ q.Mfac + 1) * S_sav ≤ (1 / 64 : ℝ) * G := by
    have hSav := hNsav n hnSav
    have hL71 : (egloL n) ^ (7 * q.Mfac) * egloL n ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by
      calc (egloL n) ^ (7 * q.Mfac) * egloL n = (egloL n) ^ (7 * q.Mfac + 1) := (pow_succ _ _).symm
        _ ≤ (egloL n) ^ (2 * (4 * q.Mfac + 1)) := pow_le_pow_right₀ hLGe1 (by clear * -; omega)
        _ = ((egloL n) ^ 2) ^ (4 * q.Mfac + 1) := by rw [pow_mul]
        _ = (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by rw [egloL_sq_eq_log (le_trans (by decide : 1 ≤ 100) hn100)]
    have hC1 : 64 * ((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 / c_step_g * ((egloL n) ^ (7 * q.Mfac) * egloL n) ≤ (n : ℝ) ^ (p.eta1 / 12 - δ) :=
      le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hL71 (mul_nonneg (pow_nonneg hLPos.le _) hLPos.le) (add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) zero_le_one)) hCsav0_0) hcStepPos.le) zero_le_one)) hSav
    have hExp : (n : ℝ) ^ (p.eta1 / 12 - δ) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ 1 := by
      rw [← Real.rpow_add hnPos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith only [hDeltaPos_lo])
    have hFrac : ((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (egloL n / c_step_g) ≤ 1 / 64 := by
      have h1 : 64 * (((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (egloL n / c_step_g)) ≤ 1 := by
        calc _ = (64 * ((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 / c_step_g * ((egloL n) ^ (7 * q.Mfac) * egloL n)) * (n : ℝ) ^ (-(p.eta1 / 12)) := alg_sav64_1 _ _ _ _ _ _
          _ ≤ (n : ℝ) ^ (p.eta1 / 12 - δ) * (n : ℝ) ^ (-(p.eta1 / 12)) := mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hnPos.le _)
          _ ≤ 1 := hExp
      linarith only [h1]
    calc ((q.Mfac : ℝ) ^ q.Mfac + 1) * S_sav
        ≤ ((q.Mfac : ℝ) ^ q.Mfac + 1) * (C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * ((egloL n / c_step_g) * G)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVToG (mul_nonneg (mul_nonneg hCsav0_0 (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _))) (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) zero_le_one)
      _ = (((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (egloL n / c_step_g)) * G := alg_sav64_2 _ _ _ _ _ _ _
      _ ≤ (1 / 64 : ℝ) * G := mul_le_mul_of_nonneg_right hFrac hGPos
  have hSavG64 : S_sav ≤ (1 / 64 : ℝ) * G := le_trans (le_mul_of_one_le_left hSsav0 (le_add_of_nonneg_left (pow_nonneg (Nat.cast_nonneg _) _))) hSavTo64
  have hCw0_lo : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCwM0_lo : 0 ≤ C_w ^ p.Mstk := pow_nonneg hCw0_lo _
  have hCcon0_lo : 0 ≤ C_con := add_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
  have hCstk10_lo : 0 ≤ C_stk1 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) hCcon0_lo
  have hCprev0_lo : 0 ≤ C_prev := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hCcon0_lo) (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)
  have hCbdy0_lo : 0 ≤ C_bdy := add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hCgbAll0_lo : 0 ≤ C_gbAll := add_nonneg (add_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hCgbT0_lo : 0 ≤ C_gbT := add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hBpt0_lo : 0 ≤ B_pt := le_trans zero_le_one (le_max_left 1 _)
  have hClow0_lo : 0 ≤ C_low := mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0_lo (by norm_num)) (mul_nonneg (by norm_num) hCwM0_lo))
  have hCcol0_lo : 0 ≤ C_col := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0_lo (by norm_num)) (mul_nonneg (by norm_num) hCwM0_lo))) hCwM0_lo) (mul_nonneg (mul_nonneg (by norm_num) hCprev0_lo) hCwM0_lo)
  have hCgbPin0_lo : 0 ≤ C_gbPin := mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0_lo (add_nonneg hCbdy0_lo zero_le_one)) (mul_nonneg hCgbT0_lo hCwM0_lo))
  have hCbad0_lo : 0 ≤ C_bad_con := mul_nonneg (pow_nonneg (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_one) _) (add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0_lo (add_nonneg hCbdy0_lo (by norm_num))) (mul_nonneg (add_nonneg (add_nonneg hCgbAll0_lo (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCstk10_lo)) (by norm_num)) hCwM0_lo))) hCwM0_lo)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCprev0_lo) (add_nonneg (add_nonneg hCgbAll0_lo (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCstk10_lo)) zero_le_one)) hCwM0_lo))
  have hCpinPref0_lo : 0 ≤ C_pin_pref := mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (le_trans zero_le_one hKfac1) _)
  have hPinSumNN : 0 ≤ C_bad_con + C_low + C_col + C_gbPin + B_pt := add_nonneg (add_nonneg (add_nonneg (add_nonneg hCbad0_lo hClow0_lo) hCcol0_lo) hCgbPin0_lo) hBpt0_lo
  have hBadSav : C_pin_pref * C_bad_con * (1 / (RB2 : ℝ)) * B_inv * V ≤ S_sav := by
    have hCLe : C_pin_pref * C_bad_con * (8 * (2 * C_rat) ^ q.Mfac) ≤ C_sav0 := by
      refine le_trans ?_ (le_max_right C_ep_base C_pin_sav); dsimp only [C_pin_sav]
      have h1 : C_bad_con ≤ C_bad_con + C_low + C_col + C_gbPin + B_pt :=
        le_trans (le_add_of_nonneg_right hClow0_lo) (le_trans (le_add_of_nonneg_right hCcol0_lo) (le_trans (le_add_of_nonneg_right hCgbPin0_lo) (le_add_of_nonneg_right hBpt0_lo)))
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCpinPref0_lo) (mul_le_mul_of_nonneg_right (by norm_num) h2CratPow0) (mul_nonneg (by norm_num) h2CratPow0) (mul_nonneg hCpinPref0_lo hPinSumNN)
    have hM1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRB2InvBinv (mul_nonneg hCpinPref0_lo hCbad0_lo)) hV0
    have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (pow_nonneg hLPos.le (7 * q.Mfac))) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hV0
    dsimp only [S_sav]; exact alg_sav_chain hM1 hM2
  have hRates :
      ((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ) ≤ ε_win ∧
      ε_win ≤ 1 ∧
      S_sav ≤ C_sav0 * ε_win * V ∧
      (((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max * (1 / (RB2 : ℝ)) * B_inv * V ≤ S_sav) ∧
      (C_pin_pref * C_low * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * B_inv * V ≤ S_sav / (RB2 : ℝ)) ∧
      ((C_pin_pref * B_pt) * ((1 / (n : ℝ)) * B_inv) * V ≤ S_sav / (RB2 : ℝ)) ∧
      (C_pin_pref * (C_low + C_col + C_gbPin) * (1 / (RB2 : ℝ)) * B_inv * V ≤ S_sav) ∧
      (50 * P_lo * (C_S + 1) ^ 2 * (C_e0 + C_sav0) ≤ C_lo_loss) ∧
      (C_lo_loss ≤ C_lo_Ep) ∧
      (C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win ≤ C_lo_E) ∧
      (C_lo_loss * ε_win * V ≤ (1 / 64 : ℝ) * G) ∧
      (kvConst d * Real.sqrt ((C_lo_E * V) * (C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V)) * lam ^ d ≤ (1 / 36 : ℝ) * G) := by
    refine ⟨hm₁LogDivN, hEpsLe1, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
    · -- `S_sav ≤ C_sav0 * ε_win * V`
      have hSav := hNsav n hnSav
      have h1 : (egloL n) ^ (7 * q.Mfac) ≤ (n : ℝ) ^ (p.eta1 / 12 - δ) :=
        le_trans hL7LeLog (le_trans (le_mul_of_one_le_left (pow_nonneg hLogPos.le _) (le_add_of_nonneg_left (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) zero_le_one)) hCsav0_0) hcStepPos.le))) hSav)
      have h2 : (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ ε_win := by
        have hM := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))
        rw [← Real.rpow_add hnPos, show p.eta1 / 12 - δ + -(p.eta1 / 12) = -δ by ring] at hM; exact hM
      have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCsav0_0) hV0
      dsimp only [S_sav]; rw [mul_assoc C_sav0]; exact hM
    · -- `hEpLeSav`
      have hCLe : ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max * (8 * (2 * C_rat) ^ q.Mfac) ≤ C_sav0 :=
        le_max_left C_ep_base C_pin_sav
      have hM1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRB2InvBinv (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (q.Mfac + 2 * p.Mstk + 2)) (pow_nonneg (le_trans zero_le_one hKfac1) q.Mfac)) (pow_nonneg (Nat.cast_nonneg d) q.Mfac)) hCpinMax0)) hV0
      have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (pow_nonneg hLPos.le (7 * q.Mfac))) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hV0
      dsimp only [S_sav]; exact alg_sav_chain hM1 hM2
    · -- `hPinLowSav`
      rw [le_div_iff₀ (Nat.cast_pos.mpr hRB2Pos)]
      have hCLe : C_pin_pref * C_low * ((2 * C_rat) ^ q.Mfac) ≤ C_sav0 := by
        refine le_trans ?_ (le_max_right C_ep_base C_pin_sav); dsimp only [C_pin_sav]
        have h1 : C_low ≤ C_bad_con + C_low + C_col + C_gbPin + B_pt :=
          le_trans (le_add_of_nonneg_left hCbad0_lo) (le_trans (le_add_of_nonneg_right hCcol0_lo) (le_trans (le_add_of_nonneg_right hCgbPin0_lo) (le_add_of_nonneg_right hBpt0_lo)))
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCpinPref0_lo) (le_mul_of_one_le_left h2CratPow0 (by norm_num)) h2CratPow0 (mul_nonneg hCpinPref0_lo hPinSumNN)
      have hM1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLowBinv (mul_nonneg hCpinPref0_lo hClow0_lo)) hV0
      have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (pow_nonneg hLPos.le (7 * q.Mfac))) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hV0
      dsimp only [S_sav]; exact alg_sav_div_chain hM1 hM2
    · -- `hCollSav`
      rw [le_div_iff₀ (Nat.cast_pos.mpr hRB2Pos)]
      have hCLe : C_pin_pref * B_pt * ((2 * C_rat) ^ q.Mfac) ≤ C_sav0 := by
        refine le_trans ?_ (le_max_right C_ep_base C_pin_sav); dsimp only [C_pin_sav]
        have h1 : B_pt ≤ C_bad_con + C_low + C_col + C_gbPin + B_pt :=
          le_add_of_nonneg_left (add_nonneg (add_nonneg (add_nonneg hCbad0_lo hClow0_lo) hCcol0_lo) hCgbPin0_lo)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCpinPref0_lo) (le_mul_of_one_le_left h2CratPow0 (by norm_num)) h2CratPow0 (mul_nonneg hCpinPref0_lo hPinSumNN)
      have hM1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCollBinv (mul_nonneg hCpinPref0_lo hBpt0_lo)) hV0
      have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (pow_nonneg hLPos.le (7 * q.Mfac))) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hV0
      dsimp only [S_sav]; exact alg_sav_div2_chain hM1 hM2
    · -- `hPinMainSav`
      have hCLe : C_pin_pref * (C_low + C_col + C_gbPin) * (8 * (2 * C_rat) ^ q.Mfac) ≤ C_sav0 := by
        refine le_trans ?_ (le_max_right C_ep_base C_pin_sav); dsimp only [C_pin_sav]
        have h1 : C_low + C_col + C_gbPin ≤ C_bad_con + C_low + C_col + C_gbPin + B_pt :=
          le_trans (add_le_add (add_le_add (le_add_of_nonneg_left hCbad0_lo) le_rfl) le_rfl) (le_add_of_nonneg_right hBpt0_lo)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCpinPref0_lo) (mul_le_mul_of_nonneg_right (by norm_num) h2CratPow0) (mul_nonneg (by norm_num) h2CratPow0) (mul_nonneg hCpinPref0_lo hPinSumNN)
      have hM1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRB2InvBinv (mul_nonneg hCpinPref0_lo (add_nonneg (add_nonneg hClow0_lo hCcol0_lo) hCgbPin0_lo))) hV0
      have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (pow_nonneg hLPos.le (7 * q.Mfac))) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hV0
      dsimp only [S_sav]; exact alg_sav_chain hM1 hM2
    · exact hClo50
    · -- `C_lo_Ep * (egloL n)^(7 * q.Mfac) * ε_win ≤ C_lo_E`
      have hB := hNmm n hnMm
      have h1 : (egloL n) ^ (7 * q.Mfac) ≤ (n : ℝ) ^ δ :=
        le_trans hL7LeLog (le_trans (le_mul_of_one_le_left (pow_nonneg hLogPos.le _) (by dsimp only [C_mm]; linarith only [hCmmP1, hCmmP2, hCmmP3])) hB)
      have hProd1 : (egloL n) ^ (7 * q.Mfac) * ε_win ≤ 1 := by
        dsimp only [ε_win]; rw [Real.rpow_neg hnPos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnPos _), one_mul]; exact h1
      calc C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win = C_lo_Ep * ((egloL n) ^ (7 * q.Mfac) * ε_win) := mul_assoc _ _ _
        _ ≤ C_lo_Ep * 1 := mul_le_mul_of_nonneg_left hProd1 hCloLoss0
        _ ≤ C_lo_E := by rw [mul_one]; exact hCloLeE
    · -- `C_lo_loss * ε_win * V ≤ (1 / 64) * G`
      have hB := hNmm n hnMm
      have hLLog : egloL n ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by
        have hSq := egloL_sq_eq_log (le_trans (by decide : 1 ≤ 100) hn100)
        exact le_trans (by nlinarith only [hSq, hLGe1] : egloL n ≤ Real.log (n : ℝ)) (((pow_one (Real.log (n : ℝ))).symm.le.trans (pow_le_pow_right₀ hLogGe1 (by clear * -; omega))))
      have hC1 : 64 * C_lo_loss / c_step_g * egloL n ≤ (n : ℝ) ^ δ :=
        le_trans (mul_le_mul (by dsimp only [C_mm]; linarith only [hCmmP1, hCmmP3]) hLLog hLPos.le hCmm0_lo) hB
      have hCoef : C_lo_loss * ε_win * (egloL n / c_step_g) ≤ 1 / 64 := by
        have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp only [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
        rw [hEq, alg_c1_div, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
        linarith only [hC1, alg_c1_64 C_lo_loss c_step_g (egloL n)]
      calc C_lo_loss * ε_win * V ≤ C_lo_loss * ε_win * ((egloL n / c_step_g) * G) := mul_le_mul_of_nonneg_left hVToG (mul_nonneg hCloLoss0 hEps0_lo)
        _ = (C_lo_loss * ε_win * (egloL n / c_step_g)) * G := (mul_assoc _ _ _).symm
        _ ≤ (1 / 64 : ℝ) * G := mul_le_mul_of_nonneg_right hCoef hGPos
    · -- `hKvCore`
      have hKvB := hNkv n hnKv
      have hM : max C_lo_E C_lo_Ep = C_lo_E := max_eq_left hCloLeE
      have hProd : (C_lo_E * V) * (C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V) ≤
          ((C_lo_E / c_step_g) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (-(δ / 2)) * G) ^ 2 := by
        have hRpowSq : ((n : ℝ) ^ (-(δ / 2))) ^ 2 = ε_win := by
          dsimp only [ε_win]; rw [← Real.rpow_natCast ((n : ℝ) ^ (-(δ / 2))) 2, ← Real.rpow_mul hnPos.le]; congr 1; push_cast; ring
        have hLogSq : (egloL n) ^ (7 * q.Mfac) * (egloL n) ^ 2 ≤ ((Real.log (n : ℝ)) ^ (4 * q.Mfac + 1)) ^ 2 := by
          calc (egloL n) ^ (7 * q.Mfac) * (egloL n) ^ 2 = (egloL n) ^ (7 * q.Mfac + 2) := (pow_add _ _ _).symm
            _ ≤ (egloL n) ^ (4 * (4 * q.Mfac + 1)) := pow_le_pow_right₀ hLGe1 (by clear * -; omega)
            _ = (((egloL n) ^ 2) ^ (4 * q.Mfac + 1)) ^ 2 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
            _ = ((Real.log (n : ℝ)) ^ (4 * q.Mfac + 1)) ^ 2 := by rw [egloL_sq_eq_log (le_trans (by decide : 1 ≤ 100) hn100)]
        calc (C_lo_E * V) * (C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V)
            ≤ (C_lo_E * ((egloL n / c_step_g) * G)) * (C_lo_E * (egloL n) ^ (7 * q.Mfac) * ε_win * ((egloL n / c_step_g) * G)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hVToG hCloE0)
                (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCloLeE (pow_nonneg hLPos.le _)) hEps0_lo) hVToG hV0 (mul_nonneg (mul_nonneg hCloE0 (pow_nonneg hLPos.le _)) hEps0_lo))
                (mul_nonneg (mul_nonneg (mul_nonneg hCloLoss0 (pow_nonneg hLPos.le _)) hEps0_lo) hV0) (mul_nonneg hCloE0 (mul_nonneg (div_nonneg hLPos.le hcStepPos.le) hGPos))
          _ = (C_lo_E / c_step_g) ^ 2 * ((egloL n) ^ (7 * q.Mfac) * (egloL n) ^ 2) * ε_win * G ^ 2 := alg_kv_prod _ _ _ _ _ _
          _ ≤ (C_lo_E / c_step_g) ^ 2 * ((Real.log (n : ℝ)) ^ (4 * q.Mfac + 1)) ^ 2 * ε_win * G ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogSq (sq_nonneg _)) hEps0_lo) (sq_nonneg _)
          _ = ((C_lo_E / c_step_g) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (-(δ / 2)) * G) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, hRpowSq]
      have hSqrt := le_trans (Real.sqrt_le_sqrt hProd) (by rw [Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hCloE0 hcStepPos.le) (pow_nonneg hLogPos.le _)) (Real.rpow_nonneg hnPos.le _)) hGPos)])
      have hLamEq : lam ^ d = ((2 * (d : ℝ) + 20) ^ d) * (Real.log (n : ℝ)) ^ d := by dsimp only [lam]; rw [mul_pow]
      have hStep1 : 36 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_lo_E / c_step_g) * ((Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (Real.log (n : ℝ)) ^ d) ≤ (n : ℝ) ^ (δ / 2) := by
        rw [← pow_add, add_comm (4 * q.Mfac + 1) d]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hLogPos.le _)) hKvB
        dsimp only [C_kv_lo]; rw [hM]
        have h1 : C_lo_E / c_step_g ≤ C_lo_E / c_step_g + 1 := le_add_of_nonneg_right zero_le_one
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 36) (kvConst_nonneg d)) (pow_nonneg (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg d)) (by norm_num : (0 : ℝ) ≤ 20)) d))
        linarith only [h2]
      have hCoef : kvConst d * ((C_lo_E / c_step_g) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (-(δ / 2))) * (((2 * (d : ℝ) + 20) ^ d) * (Real.log (n : ℝ)) ^ d) ≤ 1 / 36 := by
        rw [Real.rpow_neg hnPos.le, ← div_eq_mul_inv]
        rw [alg_kv_coef, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [hStep1]
      calc kvConst d * Real.sqrt ((C_lo_E * V) * (C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V)) * lam ^ d
          ≤ kvConst d * ((C_lo_E / c_step_g) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (-(δ / 2)) * G) * (((2 * (d : ℝ) + 20) ^ d) * (Real.log (n : ℝ)) ^ d) := by
            rw [hLamEq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrt (kvConst_nonneg d)) (mul_nonneg (pow_nonneg (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (by norm_num)) _) (pow_nonneg hLogPos.le _))
        _ = (kvConst d * ((C_lo_E / c_step_g) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (-(δ / 2))) * (((2 * (d : ℝ) + 20) ^ d) * (Real.log (n : ℝ)) ^ d)) * G := alg_kv_g _ _ _ _ _ _ _
        _ ≤ (1 / 36 : ℝ) * G := mul_le_mul_of_nonneg_right hCoef hGPos
  -- Pointwise lower-grid placement probability factor bound `hPtFacLo`:
  have hPtFacLo : ∀ (j : Fin r.pathLen), j ∈ P_new → ∀ (x : Fin n × Fin n)
      (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
      x ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r.template.region (midSlot j))) →
      pLo (loWitCoord spec st₀ m₁ A_win false (Sum.inl x) hxA) ≤
        K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) := fun j hj x hxA hxCell => by
    rcases hPtApprox j hj with ⟨hcA, _, hUp⟩
    rcases (mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hxA with ⟨⟨c', hc'A⟩, hxC'⟩
    have hcEq : c' = band3RegionResCell (r.template.region (midSlot j)) := by
      by_contra hne
      exact Finset.disjoint_left.mp (hDisjCells c' hc'A _ hcA hne) (Finset.mem_inter.mp hxC').2 hxCell
    subst hcEq
    set c' := band3RegionResCell (r.template.region (midSlot j))
    rw [show loWitCoord spec st₀ m₁ A_win false (Sum.inl x) hxA = loPtCoord spec st₀ m₁ A_win false x hxA from rfl]; dsimp only [pLo]
    rw [pLo_loPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi false ⟨c', hc'A⟩ x hxC' hxA]
    have hBetaProd : (0.225 * certEpsDir) ^ D ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c'.band1Band d) := by
      rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
      exact Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (by norm_num) hEpsDirPos_lo.le) fun d _ =>
        betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) (hBetaCap k₀ hk0LtN.le d (c'.band1Band d))
    have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c' := Real.exp_pos _
    have hBtPos : 0 < (0.225 * certEpsDir) ^ D := pow_pos (mul_pos (by norm_num) hEpsDirPos_lo) D
    have hIdealLe : (concreteRhoCell n k c' / (n : ℝ)) /
          ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c'.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c') ≤
        (1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c' / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c' := by
      calc _ ≤ (concreteRhoCell n k c' / (n : ℝ)) / ((0.225 * certEpsDir) ^ D * concreteQSlCell hn M_dir RB2 k₀ c') :=
            div_le_div_of_nonneg_left (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (mul_pos hBtPos hQPos) (mul_le_mul_of_nonneg_right hBetaProd hQPos.le)
        _ = _ := by field_simp [hBtPos.ne', hQPos.ne', hnPos.ne']
    calc 1 - (1 - p_c ⟨c', hc'A⟩) ^ (L_lo ⟨c', hc'A⟩)
        ≤ (1 + 10 * ε_win) * ((concreteRhoCell n k c' / (n : ℝ)) /
            ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c'.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c')) := hUp
      _ ≤ 2 * ((1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c' / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c') :=
          mul_le_mul (by linarith only [hEpsSmall]) hIdealLe (div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
            (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) hQPos.le)) (by norm_num)
      _ = (2 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c' / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c' := by ring
      _ ≤ K_fac * (concreteRhoCell n k c' / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c' :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 2 _) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) hQPos.le
  -- Now invoke `conRes_late_lo_build9` in BOTH branches (`k₀ = 0` vs `k₀ > 0`)!
  by_cases hk0Z : k₀ = 0
  · -- **BRANCH 1: `k₀ = 0` (`m_l1 = S1.card`, `st₀ = initFullState`)**
    have hSt0Eq : st₀ = initFullState n (PaperBand1LineIdx n p.R0) := hInit0 hk0Z
    have hPoldEmp : P_old = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
      have h := (Finset.mem_filter.mp hj).2.2; rw [hk0Z] at h; exact Nat.not_lt_zero _ h
    have hPnewEq : P_new = Finset.univ.filter fun j => r.template.midPlaced j = true := by
      ext j; simp [P_new, hPoldEmp]
    let m_l1 : ℕ := S1.card
    let eS1 : Fin m_l1 ≃ {x // x ∈ S1} := S1.equivFin.symm
    let s1Slot : Fin m_l1 → Fin (2 * r.pathLen + 1) := fun e => (eS1 e).1.1
    let s1Dir : Fin m_l1 → PaperBand1DirIdx p.R0 := fun e => (eS1 e).1.2
    have hS1Mem : ∀ e : Fin m_l1, s1Slot e ∈ r.freeOpenSlots ∧ r.template.sig (s1Slot e) (s1Dir e) = true := fun e =>
      ⟨(Finset.mem_sigma.mp (eS1 e).2).1, (Finset.mem_filter.mp (Finset.mem_sigma.mp (eS1 e).2).2).2⟩
    have hS1Inj : Function.Injective (fun e : Fin m_l1 => (s1Slot e, s1Dir e)) := fun a b h =>
      eS1.injective (Subtype.ext (Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)))
    have hS1Zero : k₀ = 0 → ∀ i ∈ r.freeOpenSlots, ∀ d_i : PaperBand1DirIdx p.R0, r.template.sig i d_i = true →
        ∃ e : Fin m_l1, s1Slot e = i ∧ s1Dir e = d_i := fun _ i hi d_i hT => by
      have hM : (⟨i, d_i⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) ∈ S1 :=
        Finset.mem_sigma.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩⟩
      exact ⟨eS1.symm ⟨⟨i, d_i⟩, hM⟩, by dsimp only [s1Slot, s1Dir]; rw [Equiv.apply_symm_apply], by dsimp only [s1Slot, s1Dir]; rw [Equiv.apply_symm_apply]⟩
    let Base_all := conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r
    let Base_good := Base_all.filter fun f => ¬ IsConBaseBad r st₀ P_new f
    have hBallSub : Base_all ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        ∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st₀ P_old i (f i) := fun f hf =>
      Finset.mem_filter.mpr ⟨hf, fun i _ => by
        dsimp only [IsSlotActiveAt]; split_ifs with hO
        · rcases hO with ⟨j, hj, _⟩; exact absurd hj (hPoldEmp ▸ Finset.notMem_empty j)
        · rw [hSt0Eq]; exact Finset.mem_univ _⟩
    have hBgSub : Base_good ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st₀ P_old i (f i)) ∧ ¬ IsConBaseBad r st₀ P_new f := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hG, hNB⟩
      exact Finset.mem_filter.mpr ⟨hG, (Finset.mem_filter.mp (hBallSub hG)).2, hNB⟩
    have hWitSumLoAll : ∀ (e : Fin m_l1) f, f ∈ Base_all →
        (∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter (seqGridWitActive spec st₀ A_win)).attach,
          pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) ≤
        K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e) := fun e f hf =>
      le_trans (hWitApprox0 hk0Z (s1Slot e) (hS1Mem e).1 (s1Dir e) (hS1Mem e).2 f hf).2
        (mul_le_mul_of_nonneg_right (le_trans (by linarith only [hEpsSmall]) (le_max_left 2 _)) ((hAllReg k hk0Lt hkLeAct).2.1 ⟨s1Slot e, s1Dir e⟩ (eS1 e).2).le)
    have hPin7All := (conRes_lo_pin_bundle hn8 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN hm hmRB2LeN hRB219 hRbdyHi hLogRB2 hMLo hMHi
      hCstk10_lo hCcon0_lo q hQD hk0LtN.le
      hInv0 hDisj0 hHS0 hStk1_0 hPre0 hNotHaz0 hConAux0 (fun c hL hEx => hQSlLo c hL k₀ hEx)
      hMomMicro hMomBdy hQSlWinK r hrLen (by cases r <;> exact hBdyLive0) P_old P_new hPartP hDisjP hLive A_win s1Slot s1Dir hS1Mem hS1Inj
      Base_all hBallSub pLo hpLo0 hKfac1 hBinv1 hPtFacLo hWitSumLoAll
      ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩).2.2.2.2.2.2
    have hPtMax0 : ∀ (x : Fin n × Fin n) (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
        pLo (loWitCoord spec st₀ m₁ A_win false (Sum.inl x) hxA) ≤ B_pt / (n : ℝ) := fun x hxA => by
      rcases (mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hxA with ⟨⟨c, hcA⟩, hxC⟩
      have hSum := hPtWtSum c hcA x hxC
      rw [show concreteQSlCell hn M_dir RB2 k₀ c = 1 by rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2], mul_one] at hSum
      have hLeSum : pLo (loWitCoord spec st₀ m₁ A_win false (Sum.inl x) hxA) ≤
          ∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b (Sum.inl x) hxA) :=
        Finset.single_le_sum (fun _ _ => hpLo0 _) (Finset.mem_univ false)
      have hm1LeN : (m₁ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_trans hm₁LeMhi (le_trans (Nat.le_add_right m_hi 2) hmGap)) (Nat.div_le_self n certMassDen)
      calc pLo (loWitCoord spec st₀ m₁ A_win false (Sum.inl x) hxA)
          ≤ (2 * C_pt * (m₁ : ℝ)) / ((n : ℝ) ^ 2) := le_trans hLeSum hSum
        _ ≤ (2 * C_pt * (n : ℝ)) / ((n : ℝ) ^ 2) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm1LeN (mul_nonneg zero_le_two hCpt0_lo)) (sq_nonneg _)
        _ = (2 * C_pt) / (n : ℝ) := by field_simp [hnPos.ne']
        _ ≤ B_pt / (n : ℝ) := div_le_div_of_nonneg_right (le_max_right 1 _) hnPos.le
    -- Clean `stZ = initFullState` transport for `con_diag_partialExpect_le` & `con_base_singleWit_collapse_le`:
    have hZeroBundle :
        let candWit := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
          seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
        let I_all := (Base_all.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
          (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
        let I_diag := (Base_all.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
          (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
        (∑ fw ∈ I_diag, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
          ((q.Mfac : ℝ) ^ q.Mfac) * S_sav ∧
        (∀ (e₀ : Fin m_l1) (I_sub : Finset _), I_sub ⊆ I_all →
          (∀ fw ∈ I_sub, ∃ x : Fin n × Fin n, fw.2 e₀ = Sum.inl x) →
          (∀ fw₁ ∈ I_sub, ∀ fw₂ ∈ I_sub, fw₁.1 = fw₂.1 → (∀ e, e ≠ e₀ → fw₁.2 e = fw₂.2 e) → fw₁.2 e₀ = fw₂.2 e₀) →
          (∑ fw ∈ I_sub, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
            (C_pin_pref * B_pt) * ((1 / (n : ℝ)) * B_inv) * V) := by
      have hGen : ∀ (stZ : FullProcessState n (PaperBand1LineIdx n p.R0))
          (hZ : stZ = initFullState n (PaperBand1LineIdx n p.R0))
          (pLoZ : Fin (Fintype.card (SeqGridLoIdx spec stZ m₁ A_win)) → ℝ)
          (hpLoZ0 : ∀ a, 0 ≤ pLoZ a)
          (hPtMaxZ : ∀ (x : Fin n × Fin n) (hxA : x ∈ seqGridActiveOpen spec stZ A_win),
            pLoZ (loWitCoord spec stZ m₁ A_win false (Sum.inl x) hxA) ≤ B_pt / (n : ℝ))
          (hPtFacZ : ∀ (j : Fin r.pathLen), r.template.midPlaced j = true → ∀ (x : Fin n × Fin n)
            (hxA : x ∈ seqGridActiveOpen spec stZ A_win),
            x ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r.template.region (midSlot j))) →
            pLoZ (loWitCoord spec stZ m₁ A_win false (Sum.inl x) hxA) ≤
              K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)))
          (hWitSumZ : ∀ (e : Fin m_l1) f, f ∈ Base_all →
            (∑ w ∈ ((seqGridCandWit spec stZ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter (seqGridWitActive spec stZ A_win)).attach,
              pLoZ (loWitCoord spec stZ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) ≤
            K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)),
          let candWit := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
            seqGridCandWit spec stZ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
          let I_all := (Base_all.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
            (∀ u ∈ (Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec stZ A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec stZ A_win (fw.2 e))
          let I_diag := (Base_all.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
            (∀ u ∈ (Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec stZ A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec stZ A_win (fw.2 e))
          (∑ fw ∈ I_diag, ∏ a ∈ seqGridLoBaseEdge spec stZ m₁ A_win ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2, pLoZ a) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * S_sav ∧
          (∀ (e₀ : Fin m_l1) (I_sub : Finset _), I_sub ⊆ I_all →
            (∀ fw ∈ I_sub, ∃ x : Fin n × Fin n, fw.2 e₀ = Sum.inl x) →
            (∀ fw₁ ∈ I_sub, ∀ fw₂ ∈ I_sub, fw₁.1 = fw₂.1 → (∀ e, e ≠ e₀ → fw₁.2 e = fw₂.2 e) → fw₁.2 e₀ = fw₂.2 e₀) →
            (∑ fw ∈ I_sub, ∏ a ∈ seqGridLoBaseEdge spec stZ m₁ A_win ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2, pLoZ a) ≤
              (C_pin_pref * B_pt) * ((1 / (n : ℝ)) * B_inv) * V) := by
        intro stZ hZ; rcases hZ with rfl
        intro pLoZ hpLoZ0 hPtMaxZ hPtFacZ hWitSumZ candWit I_all I_diag
        have hU_NE : (Finset.univ : Finset (Fin (Fintype.card (SeqGridLoIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)))).Nonempty :=
          ⟨loThinCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
        have hEdgeEq : ∀ (fw : Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)
            (S : Finset (Fin n × Fin n)) (hS : ∀ u, u ∈ S ↔ ∃ j ∈ Finset.univ.filter (fun j : Fin r.pathLen => r.template.midPlaced j = true), fw.1 (midSlot j) = u),
            seqGridLoBaseEdge spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win S fw.2 =
            if h : (Finset.univ : Finset _).Nonempty then
              (((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).attach.filter
                (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win)).image
                  (fun (j : {x // x ∈ Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true}) => if h' : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win then
                    loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false (Sum.inl (fw.1 (midSlot j.1))) h' else h.choose)) ∪
              ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))).image
                (fun e => if h' : seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e) then
                  loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false (fw.2 e) h' else h.choose) else ∅ := fun fw S hS => by
          rw [dif_pos hU_NE]; ext a; unfold seqGridLoBaseEdge
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
          constructor
          · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
            · left; rcases (hS u.1).mp u.2 with ⟨j, hj, hjEq⟩
              refine ⟨⟨j, hj⟩, hjEq.symm ▸ huA, ?_⟩; rw [dif_pos huA, dif_pos (hjEq.symm ▸ huA)]; simp_rw [← hjEq]; rfl
            · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
          · rintro (⟨j, hjA, rfl⟩ | ⟨e, heA, rfl⟩)
            · left; refine ⟨⟨fw.1 (midSlot j.1), (hS _).mpr ⟨j.1, j.2, rfl⟩⟩, hjA, ?_⟩; rw [dif_pos hjA, dif_pos hjA]; rfl
            · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
        have hIallEq : I_all = (Base_all.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
            (∀ j ∈ Finset.univ.filter (fun j : Fin r.pathLen => r.template.midPlaced j = true), fw.1 (midSlot j) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e)) := by
          ext fw; dsimp only [I_all]; rw [Finset.mem_filter]; conv_rhs => rw [Finset.mem_filter]
          exact and_congr_right fun _ => and_congr_left fun _ => by simp only [Finset.mem_image]; exact ⟨fun h j hj => h (fw.1 (midSlot j)) ⟨j, hj, rfl⟩, fun h u hu => by rcases hu with ⟨j, hj, rfl⟩; exact h j hj⟩
        have hIdiagEq : I_diag = (Base_all.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
            (∀ j ∈ Finset.univ.filter (fun j : Fin r.pathLen => r.template.midPlaced j = true), fw.1 (midSlot j) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e)) := by
          ext fw; dsimp only [I_diag]; rw [Finset.mem_filter]; conv_rhs => rw [Finset.mem_filter]
          exact and_congr_right fun _ => and_congr_left fun _ => by simp only [Finset.mem_image]; exact ⟨fun h j hj => h (fw.1 (midSlot j)) ⟨j, hj, rfl⟩, fun h u hu => by rcases hu with ⟨j, hj, rfl⟩; exact h j hj⟩
        constructor
        · have hDiag := (con_diag_partialExpect_le (k_eval := k) (m₁ := m₁) hn8 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
            hm hmRB2LeN hRB219 hRbdyLo hRbdyHi hCstk10_lo q hQD
            (fun c hL hEx => hQSlLo c hL 0 hEx) hMomMicro hMomBdy (fun c => by have h := hQSlWinK c; rw [hk0Z] at h; exact h)
            (by have h := hHS0; rw [hSt0Eq, hk0Z] at h; exact h) (by have h := hStk1_0; rw [hSt0Eq, hk0Z] at h; exact h) (by have h := hPre0; rw [hSt0Eq, hk0Z] at h; exact h) (Nat.le_of_succ_le hMLo) hMHi
            r (fun i hi => by have := hLive i hi (fun ⟨j, hj, _⟩ => absurd hj (hPoldEmp ▸ Finset.notMem_empty j)); exact ⟨this.1, by rw [← hk0Z]; exact this.2⟩)
            A_win (loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false)
            (fun h1 h2 hEq => (loWitCoord_injective h1 h2 hEq).2)
            s1Slot s1Dir hS1Mem hS1Inj pLoZ hpLoZ0 hKfac1 (le_max_left 1 _)
            hPtMaxZ hPtFacZ hWitSumZ hBinv1 ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩ ∅).1 rfl
          let S_diagR := (Base_all.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
            (∀ j ∈ Finset.univ.filter (fun j : Fin r.pathLen => r.template.midPlaced j = true), fw.1 (midSlot j) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))
          let eDiagR := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
            if h : (Finset.univ : Finset (Fin (Fintype.card (SeqGridLoIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)))).Nonempty then
              (((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).attach.filter
                (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win)).image
                  (fun (j : {x // x ∈ Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true}) => if h' : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win then
                    loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false (Sum.inl (fw.1 (midSlot j.1))) h' else h.choose)) ∪
              ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))).image
                (fun e => if h' : seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e) then
                  loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false (fw.2 e) h' else h.choose) else ∅
          have hSumEq : (∑ fw ∈ I_diag, ∏ a ∈ seqGridLoBaseEdge spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2, pLoZ a) =
              ∑ fw ∈ S_diagR, ∏ a ∈ eDiagR fw, pLoZ a :=
            Finset.sum_congr hIdiagEq fun fw _ => by rw [hEdgeEq fw _ (fun _ => Finset.mem_image)]
          rw [hSumEq]; refine le_trans hDiag ?_
          have hSavDivRB2 : S_sav / (RB2 : ℝ) ≤ S_sav := div_le_self hSsav0 (by exact_mod_cast hRB2Pos)
          have hM := mul_le_mul_of_nonneg_left (le_trans hRates.2.2.2.2.2.1 hSavDivRB2) (pow_nonneg (Nat.cast_nonneg q.Mfac) q.Mfac)
          dsimp only [C_pin_pref, V] at hM; exact (le_of_eq (alg_diag_eq _ _ _ _ _ _ _)).trans hM
        · intro e₀ I_sub hSub hR hU
          have hColl := con_base_singleWit_collapse_le (k_eval := k) (m₁ := m₁) hn3 hm q hQD hMHi (fun c => by have h := hQSlWinK c; rw [hk0Z] at h; exact h)
            r A_win (loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false)
            (fun h1 h2 hEq => (loWitCoord_injective h1 h2 hEq).2)
            s1Slot s1Dir hS1Mem hS1Inj Base_all Finset.Subset.rfl pLoZ hpLoZ0 hKfac1
            hBpt0_lo hPtMaxZ hPtFacZ hWitSumZ hBinv1
            ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩
            e₀ I_sub (hIallEq ▸ hSub) hR hU
          let eCollR := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
            if h : (Finset.univ : Finset (Fin (Fintype.card (SeqGridLoIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)))).Nonempty then
              (((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).attach.filter
                (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win)).image
                  (fun (j : {x // x ∈ Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true}) => if h' : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win then
                    loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false (Sum.inl (fw.1 (midSlot j.1))) h' else h.choose)) ∪
              ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))).image
                (fun e => if h' : seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e) then
                  loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false (fw.2 e) h' else h.choose) else ∅
          have hSumEq : (∑ fw ∈ I_sub, ∏ a ∈ seqGridLoBaseEdge spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2, pLoZ a) =
              ∑ fw ∈ I_sub, ∏ a ∈ eCollR fw, pLoZ a :=
            Finset.sum_congr rfl fun fw _ => by rw [hEdgeEq fw _ (fun _ => Finset.mem_image)]
          rw [hSumEq]; exact hColl.trans_eq (alg_coll_eq C_pin_pref B_pt (n : ℝ) B_inv V)
      have hG := hGen st₀ hSt0Eq pLo hpLo0 hPtMax0 (fun j hj x hxA hxC => by
        have h1 := hPtFacLo j (hPnewEq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) x hxA hxC
        rwa [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at h1) hWitSumLoAll
      simpa only [← hPnewEq] using hG
    let candWit := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
      seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
    let I_all := (Base_all.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
      (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_diag := (Base_all.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
      (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_good := (Base_good.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
      (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let pF : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin (2 * r.pathLen + 1) → ℝ := fun f i =>
      if h : f i ∈ seqGridActiveOpen spec st₀ A_win then pLo (loPtCoord spec st₀ m₁ A_win false (f i) h) else 0
    let wF : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) → ℝ := fun f e =>
      ∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir e.2 (f e.1)) {f e.1}).filter (seqGridWitActive spec st₀ A_win)).attach,
        pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)
    have hNewInAO : ∀ f ∈ Base_all, ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win := fun f hf j hj => by
      rcases hPtApprox j hj with ⟨hcA, _, _⟩
      exact Finset.mem_biUnion.mpr ⟨band3RegionResCell (r.template.region (midSlot j)), hcA,
        Finset.mem_inter.mpr ⟨by rw [hSt0Eq]; exact Finset.mem_univ _, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j) (hMidNP j))⟩⟩
    let E_diag' : ℝ := ∑ fw ∈ I_diag, (∏ j ∈ P_new, pF fw.1 (midSlot j)) *
      (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) h) else 0)
    have hEdiag'0 : 0 ≤ E_diag' := Finset.sum_nonneg fun _ _ => mul_nonneg
      (Finset.prod_nonneg fun _ _ => by dsimp only [pF]; split_ifs; exact hpLo0 _; exact le_rfl)
      (Finset.prod_nonneg fun _ _ => by split_ifs; exact hpLo0 _; exact le_rfl)
    have hEdiag'Le : E_diag' ≤ ((q.Mfac : ℝ) ^ q.Mfac) * S_sav := by
      refine le_trans ?_ hZeroBundle.1
      refine Finset.sum_le_sum fun fw hfw => ?_
      rcases Finset.mem_filter.mp hfw with ⟨hSig, ⟨_, hWA⟩⟩
      rcases Finset.mem_sigma.mp hSig with ⟨hfB, hwD⟩
      have hfInj : Function.Injective fw.1 := (Finset.mem_filter.mp hfB).2.1
      have hPtNeW : ∀ j ∈ P_new, ∀ e : Fin m_l1, Sum.inl (fw.1 (midSlot j)) ≠ fw.2 e := fun j hj e hEq => by
        have hwMem := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hwD).1) e
        rw [← hEq] at hwMem
        rcases Finset.mem_union.mp hwMem with hR | hV
        · rcases Finset.mem_image.mp hR with ⟨x, hx, hxEq⟩
          have := Sum.inl.inj hxEq; subst this
          have hSlotNe : midSlot j ≠ s1Slot e := fun h => by
            have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e).1).1).2
            rw [← h, Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp hj).2.1] at hF; cases hF
          exact conGeo_band1Line_ne_of_ne hn hm r hfB hSlotNe (fun ⟨h1', _⟩ => hMidNP j h1') (s1Dir e) (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).1
        · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
      let S_p := P_new.attach.image fun j => loPtCoord spec st₀ m₁ A_win false (fw.1 (midSlot j.1)) (hNewInAO fw.1 hfB j.1 j.2)
      let S_w := (Finset.univ : Finset (Fin m_l1)).image fun e => loWitCoord spec st₀ m₁ A_win false (fw.2 e) (hWA e)
      have hEqEd : seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2 = S_p ∪ S_w := by
        ext a; unfold seqGridLoBaseEdge; dsimp only [S_p, S_w]
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
        constructor
        · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
          · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
            refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]
          · right; refine ⟨e, ?_⟩; rw [dif_pos heA]
        · rintro (⟨j, rfl⟩ | ⟨e, rfl⟩)
          · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hNewInAO fw.1 hfB j.1 j.2, ?_⟩; rw [dif_pos (hNewInAO fw.1 hfB j.1 j.2)]
          · right; refine ⟨e, hWA e, ?_⟩; rw [dif_pos (hWA e)]
      have hDisjSW : Disjoint S_p S_w := Finset.disjoint_left.mpr fun a ha1 ha2 => by
        rcases Finset.mem_image.mp ha1 with ⟨j, _, rfl⟩
        rcases Finset.mem_image.mp ha2 with ⟨e, _, hEq⟩
        exact loPtCoord_ne_loWitCoord _ _ (hPtNeW j.1 j.2 e) hEq.symm
      rw [hEqEd, Finset.prod_union hDisjSW]
      have hPEq : (∏ j ∈ P_new, pF fw.1 (midSlot j)) = ∏ a ∈ S_p, pLo a := by
        dsimp only [S_p]
        rw [Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (loPtCoord_injective _ _ h).2)))]
        rw [← Finset.prod_attach P_new]
        exact Finset.prod_congr rfl fun j _ => by dsimp only [pF]; rw [dif_pos (hNewInAO fw.1 hfB j.1 j.2)]
      have hWLe : (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) h) else 0) ≤
          ∏ a ∈ S_w, pLo a := by
        have hF : ∀ e : Fin m_l1, (if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) h) else 0) =
            pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) (hWA e)) := fun e => dif_pos (hWA e)
        rw [Finset.prod_congr rfl fun e _ => hF e]
        have hpLo1 : ∀ a, pLo a ≤ 1 := fun a => (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).2
        have hByImg : ∀ (T : Finset (Fin m_l1)), (∏ e ∈ T, pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) (hWA e))) ≤
            ∏ a ∈ T.image (fun e => loWitCoord spec st₀ m₁ A_win false (fw.2 e) (hWA e)), pLo a := fun T => by
          induction T using Finset.induction_on with
          | empty => simp
          | insert e s hes ih =>
            rw [Finset.prod_insert hes, Finset.image_insert]
            by_cases hMem : loWitCoord spec st₀ m₁ A_win false (fw.2 e) (hWA e) ∈ s.image (fun e => loWitCoord spec st₀ m₁ A_win false (fw.2 e) (hWA e))
            · rw [Finset.insert_eq_of_mem hMem]
              calc _ ≤ 1 * ∏ e' ∈ s, pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e') (hWA e')) :=
                    mul_le_mul_of_nonneg_right (hpLo1 _) (Finset.prod_nonneg fun _ _ => hpLo0 _)
                _ ≤ _ := by rw [one_mul]; exact ih
            · rw [Finset.prod_insert hMem]; exact mul_le_mul_of_nonneg_left ih (hpLo0 _)
        exact hByImg Finset.univ
      rw [hPEq]; exact mul_le_mul_of_nonneg_left hWLe (Finset.prod_nonneg fun _ _ => hpLo0 _)
    have hValSplitEq : (∑ fw ∈ I_all, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) + E_diag' =
        ∑ f ∈ Base_all, (∏ i ∈ r.template.placedSlots, pF f i) * (∏ e ∈ S1, wF f e) := by
      have hEq1 : (∑ fw ∈ I_all, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) =
          ∑ fw ∈ I_all, (∏ j ∈ P_new, pF fw.1 (midSlot j)) *
            (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) h) else 0) :=
        Finset.sum_congr rfl fun fw hfw => by
          rcases Finset.mem_filter.mp hfw with ⟨hSig, ⟨_, hWA⟩⟩
          rcases Finset.mem_sigma.mp hSig with ⟨hfB, hwD⟩
          have hfInj : Function.Injective fw.1 := (Finset.mem_filter.mp hfB).2.1
          have hwInj : Function.Injective fw.2 := (mem_distinctWitTuples_parts hwD).2
          let S_p := P_new.attach.image fun j => loPtCoord spec st₀ m₁ A_win false (fw.1 (midSlot j.1)) (hNewInAO fw.1 hfB j.1 j.2)
          let S_w := (Finset.univ : Finset (Fin m_l1)).image fun e => loWitCoord spec st₀ m₁ A_win false (fw.2 e) (hWA e)
          have hEqEd : seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2 = S_p ∪ S_w := by
            ext a; unfold seqGridLoBaseEdge; dsimp only [S_p, S_w]
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
            constructor
            · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
              · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
                refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]
              · right; refine ⟨e, ?_⟩; rw [dif_pos heA]
            · rintro (⟨j, rfl⟩ | ⟨e, rfl⟩)
              · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hNewInAO fw.1 hfB j.1 j.2, ?_⟩; rw [dif_pos (hNewInAO fw.1 hfB j.1 j.2)]
              · right; refine ⟨e, hWA e, ?_⟩; rw [dif_pos (hWA e)]
          have hDisjSW : Disjoint S_p S_w := Finset.disjoint_left.mpr fun a ha1 ha2 => by
            rcases Finset.mem_image.mp ha1 with ⟨j, _, rfl⟩
            rcases Finset.mem_image.mp ha2 with ⟨e, _, hEq⟩
            refine loPtCoord_ne_loWitCoord _ _ (fun hEqW => ?_) hEq.symm
            have hwMem := (Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts hwD).1) e
            rw [← hEqW] at hwMem
            rcases Finset.mem_union.mp hwMem with hR | hV
            · rcases Finset.mem_image.mp hR with ⟨x, hx, hxEq⟩
              have := Sum.inl.inj hxEq; subst this
              have hSlotNe : midSlot j.1 ≠ s1Slot e := fun h => by
                have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e).1).1).2
                rw [← h, Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp j.2).2.1] at hF; cases hF
              exact conGeo_band1Line_ne_of_ne hn hm r hfB hSlotNe (fun ⟨h1', _⟩ => hMidNP j.1 h1') (s1Dir e) (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).1
            · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
          rw [hEqEd, Finset.prod_union hDisjSW]
          congr 1
          · dsimp only [S_p]
            rw [Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (loPtCoord_injective _ _ h).2)))]
            rw [← Finset.prod_attach P_new]
            exact Finset.prod_congr rfl fun j _ => by dsimp only [pF]; rw [dif_pos (hNewInAO fw.1 hfB j.1 j.2)]
          · dsimp only [S_w]
            rw [Finset.prod_image (fun e₁ _ e₂ _ h => hwInj (loWitCoord_injective _ _ h).2)]
            exact Finset.prod_congr rfl fun e _ => by rw [dif_pos (hWA e)]
      rw [hEq1]; dsimp only [E_diag']
      have hDisjAD : Disjoint I_all I_diag := Finset.disjoint_left.mpr fun fw h1 h2 =>
        (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h2).1).2).2
          (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp h1).1).2).2
      have hUnionAD : I_all ∪ I_diag = (Base_all.sigma fun f => Fintype.piFinset (candWit f)).filter fun fw =>
          ∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e) := by
        ext fw; simp only [I_all, I_diag, distinctWitTuples, Finset.mem_union, Finset.mem_filter, Finset.mem_sigma]
        constructor
        · rintro (⟨⟨hf, hw, _⟩, _, hWA⟩ | ⟨⟨hf, hw, _⟩, _, hWA⟩) <;> exact ⟨⟨hf, hw⟩, hWA⟩
        · rintro ⟨⟨hf, hw⟩, hWA⟩
          have hP : ∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win := fun u hu => by
            rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩; exact hNewInAO fw.1 hf j hj
          by_cases hI : Function.Injective fw.2
          · left; exact ⟨⟨hf, hw, hI⟩, hP, hWA⟩
          · right; exact ⟨⟨hf, hw, hI⟩, hP, hWA⟩
      rw [← Finset.sum_union hDisjAD, hUnionAD]
      have hDropF : (∑ fw ∈ (Base_all.sigma fun f => Fintype.piFinset (candWit f)).filter (fun fw => ∀ e, seqGridWitActive spec st₀ A_win (fw.2 e)),
            (∏ j ∈ P_new, pF fw.1 (midSlot j)) *
              (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) h) else 0)) =
          ∑ fw ∈ Base_all.sigma (fun f => Fintype.piFinset (candWit f)),
            (∏ j ∈ P_new, pF fw.1 (midSlot j)) *
              (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) h) else 0) :=
        Finset.sum_subset (Finset.filter_subset _ _) fun fw hfw hNot => by
          have hEx : ∃ e, ¬ seqGridWitActive spec st₀ A_win (fw.2 e) := by
            by_contra hAll; push Not at hAll; exact hNot (Finset.mem_filter.mpr ⟨hfw, hAll⟩)
          rcases hEx with ⟨e₀, he0⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ e₀) (dif_neg he0), mul_zero]
      rw [hDropF, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun f _ => ?_
      dsimp only; rw [← Finset.mul_sum]
      congr 1
      · rw [hPlEq, hPoldEmp, Finset.empty_union]; symm
        exact (Finset.prod_congr (by ext i; simp only [Finset.mem_image]) fun _ _ => rfl).trans
          (Finset.prod_image (s := P_new) (f := pF f) (g := midSlot (m := r.pathLen)) (fun _ _ _ _ h => hMidInj h))
      · rw [(Finset.prod_univ_sum (candWit f)
            (fun _ w => if h : seqGridWitActive spec st₀ A_win w then pLo (loWitCoord spec st₀ m₁ A_win false w h) else 0)).symm, ← Finset.prod_attach S1]
        refine Fintype.prod_equiv eS1 _ _ fun e => ?_
        dsimp only [wF, candWit, s1Slot, s1Dir]
        symm
        calc ∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (eS1 e).1.2 (f (eS1 e).1.1)) {f (eS1 e).1.1}).filter (seqGridWitActive spec st₀ A_win)).attach,
              pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)
            = ∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (eS1 e).1.2 (f (eS1 e).1.1)) {f (eS1 e).1.1}).filter (seqGridWitActive spec st₀ A_win)).attach,
                if h : seqGridWitActive spec st₀ A_win w.1 then pLo (loWitCoord spec st₀ m₁ A_win false w.1 h) else 0 :=
              Finset.sum_congr rfl fun w _ => by rw [dif_pos (Finset.mem_filter.mp w.2).2]
          _ = ∑ x ∈ (seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (eS1 e).1.2 (f (eS1 e).1.1)) {f (eS1 e).1.1}).filter (seqGridWitActive spec st₀ A_win),
                if h : seqGridWitActive spec st₀ A_win x then pLo (loWitCoord spec st₀ m₁ A_win false x h) else 0 :=
              Finset.sum_attach ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (eS1 e).1.2 (f (eS1 e).1.1)) {f (eS1 e).1.1}).filter (seqGridWitActive spec st₀ A_win))
                (fun x => if h : seqGridWitActive spec st₀ A_win x then pLo (loWitCoord spec st₀ m₁ A_win false x h) else 0)
          _ = ∑ x ∈ seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (eS1 e).1.2 (f (eS1 e).1.1)) {f (eS1 e).1.1},
                if h : seqGridWitActive spec st₀ A_win x then pLo (loWitCoord spec st₀ m₁ A_win false x h) else 0 :=
              Finset.sum_subset (Finset.filter_subset _ _) fun x hx hNot => dif_neg fun hA => hNot (Finset.mem_filter.mpr ⟨hx, hA⟩)
    have hBase0All : (∑ fw ∈ I_all, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) ≤ C_e0 * V := by
      have hSumB : (∑ f ∈ Base_all, (∏ i ∈ r.template.placedSlots, pF f i) * (∏ e ∈ S1, wF f e)) ≤
          (Base_all.card : ℝ) * ((∏ i ∈ r.template.placedSlots, K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ))) *
            (∏ e ∈ S1, K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun f hf => mul_le_mul
          (Finset.prod_le_prod₀ (fun _ _ => by dsimp only [pF]; split_ifs; exact hpLo0 _; exact le_rfl) fun i hi => by
            have hiImg : i ∈ P_new.image (midSlot (m := r.pathLen)) := by rwa [hPlEq, hPoldEmp, Finset.empty_union] at hi
            rcases Finset.mem_image.mp hiImg with ⟨j, hj, rfl⟩
            have hxA := hNewInAO f hf j hj
            dsimp only [pF]; rw [dif_pos hxA]
            have hPF := hPtFacLo j hj (f (midSlot j)) hxA (band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j) (hMidNP j)))
            rwa [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at hPF)
          (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hpLo0 _) fun e he =>
            le_trans (hWitApprox0 hk0Z e.1 (Finset.mem_sigma.mp he).1 e.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp he).2).2 f hf).2
              (mul_le_mul_of_nonneg_right (le_trans (by linarith only [hEpsSmall]) (le_max_left 2 _)) ((hAllReg k hk0Lt hkLeAct).2.1 e he).le))
          (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hpLo0 _)
          (Finset.prod_nonneg fun _ _ => mul_nonneg (le_trans zero_le_one hKfac1) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le))
      have hQ1Lo : (1 / 2 : ℝ) ^ (2 * p.Mstk + 1) ≤ ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := by
        have hOpLe : r.freeOpenSlots.card ≤ 2 * p.Mstk + 1 := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hPathLe) 1)
        calc (1 / 2 : ℝ) ^ (2 * p.Mstk + 1) ≤ (1 / 2 : ℝ) ^ r.freeOpenSlots.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hOpLe
          _ = ∏ _i ∈ r.freeOpenSlots, (1 / 2 : ℝ) := (Finset.prod_const _).symm
          _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => by
              have hW := hQSlWinK (band3RegionResCell (r.template.region i)); rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, mul_one] at hW; exact hW
      have hBaseLeVS : (Base_all.card : ℝ) * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) ≤
          (2 : ℝ) ^ (2 * p.Mstk + 1) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k := by
        have h2Inv : (2 : ℝ) ^ (2 * p.Mstk + 1) * (1 / 2 : ℝ) ^ (2 * p.Mstk + 1) = 1 := by rw [← mul_pow]; norm_num
        unfold conResVScale
        calc (Base_all.card : ℝ) * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ))
            = ((Base_all.card : ℝ) * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ))) * ((2 : ℝ) ^ (2 * p.Mstk + 1) * (1 / 2 : ℝ) ^ (2 * p.Mstk + 1)) := by rw [h2Inv, mul_one]
          _ ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) * ((((Base_all.card : ℝ) + conResGeoFloor r) *
                (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ))) *
                (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) := by
              have hProdInv0 : 0 ≤ ∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ) := Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le
              have hM := mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hFl0 : (Base_all.card : ℝ) ≤ (Base_all.card : ℝ) + conResGeoFloor r)
                hProdInv0) hQ1Lo (pow_nonneg (by norm_num) _) (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hFl0) hProdInv0)
              exact alg_base_vs (mul_le_mul_of_nonneg_left hM (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * p.Mstk + 1)))
      have hKPow : K_fac ^ r.template.placedSlots.card * K_fac ^ S1.card ≤ K_fac ^ q.Mfac := by
        rw [← pow_add]; exact pow_le_pow_right₀ hKfac1 hCardPlS1
      have hFac : (∏ i ∈ r.template.placedSlots, K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ))) *
            (∏ e ∈ S1, K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) =
          (K_fac ^ r.template.placedSlots.card * K_fac ^ S1.card) *
            (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) * P_fac := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const]
        have hDiv : (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
            (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) * ∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) := by
          rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => by ring
        rw [hDiv]; dsimp only [P_fac]; exact alg_fac_eq _ _ _ _ _
      have hMain : (∑ fw ∈ I_all, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) ≤
          (Base_all.card : ℝ) * ((K_fac ^ r.template.placedSlots.card * K_fac ^ S1.card) *
            (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) * P_fac) := by rw [← hFac]; linarith only [hValSplitEq, hSumB, hEdiag'0]
      calc _ ≤ (K_fac ^ r.template.placedSlots.card * K_fac ^ S1.card) * ((Base_all.card : ℝ) * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ))) * P_fac := hMain.trans_eq (alg_main_eq _ _ _ _)
        _ ≤ (K_fac ^ q.Mfac) * ((2 : ℝ) ^ (2 * p.Mstk + 1) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) * P_fac :=
            mul_le_mul_of_nonneg_right (mul_le_mul hKPow hBaseLeVS (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le)) (pow_nonneg (le_trans zero_le_one hKfac1) _)) hPfac0
        _ = ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac) * V := by dsimp only [V]; exact alg_v_eq _ _ _ _
        _ ≤ C_e0 * V := mul_le_mul_of_nonneg_right (le_max_left _ _) hV0
    have hMeanGood0 : |(∑ fw ∈ I_good, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) -
        conResVRef hn M_dir RB2 R_bdy hm D₀ r k| ≤ (1 / 8 : ℝ) * G := by
      have hkDiv : (k : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
        have hkLeMhi : k ≤ m_hi := by dsimp only [m₁] at hm₁LeMhi; rw [hk0Z, Nat.sub_zero] at hm₁LeMhi; exact hm₁LeMhi
        have h1 : (k : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr hkLeMhi) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
        rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne']; simpa [sub_eq_add_neg, add_comm] using h1
      have hB0Close : ∀ i ∈ r.freeOpenSlots, ∀ d_i : PaperBand1DirIdx p.R0, r.template.sig i d_i = false →
          1 - ε_win ≤ band1Beta0Step M_dir n k d_i.1 ((band3RegionResCell (r.template.region i)).band1Band d_i) := fun i _ d_i _ => by
        set Λ := band1CumLoadStep M_dir n k d_i.1 ((band3RegionResCell (r.template.region i)).band1Band d_i)
        have hΛ0 : 0 ≤ Λ := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
        have hΛCap : Λ ≤ 2 - 0.45 * certEpsDir := hBetaCap k hkLeN d_i _
        have hSumEq : band1Cap (band1ParamOfLoad Λ) = 2 - Λ :=
          band1Cap_band1ParamOfLoad hΛ0 (by unfold certEpsDir at hΛCap; linarith only [hΛCap])
        have hTotLe1 : band1BetaTotStep M_dir n k d_i.1 ((band3RegionResCell (r.template.region i)).band1Band d_i) ≤ 1 :=
          betaTotOf_band1ParamOfLoad_le_one Λ
        have hLamLe : Λ ≤ ε_win := by
          have hStep := band1CumLoadStep_le_steps_mul_rate hn3 M_dir k hkLeN d_i.1 ((band3RegionResCell (r.template.region i)).band1Band d_i)
          have hQslB := hNqsl n hnQsl
          have hCLe : certMaxStageRate * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
            have h1 : certMaxStageRate ≤ C_qsl_b + 1 := by dsimp only [C_qsl_b]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have h20 : 0 ≤ 20 * p.C0 * p.uMax * p.eta1 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.uMax_pos.le) p.eta1_pos.le; linarith only [h20]
            exact le_trans (mul_le_mul h1 (by nlinarith only [hLogGe1] : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2) hLogPos.le (add_nonneg hCqslb0_lo zero_le_one)) hQslB
          have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
          calc Λ ≤ certMaxStageRate * ((k : ℝ) / (n : ℝ)) := by linarith only [hStep]
            _ ≤ (certMaxStageRate * Real.log (n : ℝ)) * ((k : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right certMaxStageRate_pos.le hLogGe1) (div_nonneg (Nat.cast_nonneg _) hnPos.le)
            _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul hCLe hkDiv (div_nonneg (Nat.cast_nonneg _) hnPos.le) (Real.rpow_nonneg hnPos.le _)
            _ = ε_win := h2
        unfold band1Cap at hSumEq
        unfold band1BetaTotStep band1BetaTotStepGen betaTotOf at hTotLe1
        unfold band1Beta0Step band1Beta0StepGen beta0Of
        dsimp only [Λ] at hSumEq hLamLe; unfold band1CumLoadStep at hSumEq hLamLe; linarith only [hSumEq, hTotLe1, hLamLe]
      have hQSlClose : ∀ i ∈ r.freeOpenSlots, 1 - ε_win ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := fun i _ => by
        have hW := concreteQSlHat_window_lower hn3 p.R0 M_dir RB2 p.C0 p.uMax p.eta1 0 k (by simpa using hkLeN) (band3RegionResCell (r.template.region i))
        change Real.exp (-((k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))))) *
            concreteQSlCell hn M_dir RB2 0 (band3RegionResCell (r.template.region i)) ≤
            concreteQSlCell hn M_dir RB2 (0 + k) (band3RegionResCell (r.template.region i)) at hW
        rw [zero_add, concreteQSlCell_zero_eq_one hn M_dir RB2, mul_one] at hW
        have hExp : 1 - (k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤
            Real.exp (-((k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))))) := by
          linarith only [Real.add_one_le_exp (-((k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)))))]
        have hSmall : (k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤ ε_win := by
          have hQslB := hNqsl n hnQsl
          have hBLe : 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ C_qsl_b := by
            dsimp only [C_qsl_b]; have hL0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
            linarith only [div_le_self hL0 (by linarith only [hn1] : (1 : ℝ) ≤ 2 * (n : ℝ)), certMaxStageRate_pos]
          have hCLe : C_qsl_b * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ :=
            le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) (by nlinarith only [hLogGe1] : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2) hLogPos.le (add_nonneg hCqslb0_lo zero_le_one)) hQslB
          have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
          calc _ = (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * Real.log (n : ℝ) * ((k : ℝ) / (n : ℝ)) := by ring
            _ ≤ (C_qsl_b * Real.log (n : ℝ)) * (n : ℝ) ^ (-γ) := mul_le_mul (mul_le_mul_of_nonneg_right hBLe hLogPos.le) hkDiv (div_nonneg (Nat.cast_nonneg _) hnPos.le) (mul_nonneg hCqslb0_lo hLogPos.le)
            _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_right hCLe (Real.rpow_nonneg hnPos.le _)
            _ = ε_win := h2
        exact le_trans (by linarith only [hSmall]) (le_trans hExp hW)
      have hMM := con_k0_zero_mean_match hn3 hM hDiv80k hMSize hm hMHi q hQD r Base_all Finset.Subset.rfl
        (ε_m := 10 * ε_win) (mul_nonneg (by norm_num) hEps0_lo)
        (by
          have hB := hNmm n hnMm
          have h1 : 40 * (q.Mfac : ℝ) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hLogPowGe1)
            (le_trans (mul_le_mul_of_nonneg_right (by dsimp only [C_mm]; have hM0 : (0 : ℝ) ≤ (q.Mfac : ℝ) := Nat.cast_nonneg _; have hMstk0 : (0 : ℝ) ≤ (p.Mstk : ℝ) := Nat.cast_nonneg _; linarith only [hCmmP1, hCmmP2, hM0, hCmmQ0, hMstk0]) (pow_nonneg hLogPos.le _)) hB)
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp only [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, show (q.Mfac : ℝ) * (10 * (1 / (n : ℝ) ^ δ)) = (10 * (q.Mfac : ℝ)) / (n : ℝ) ^ δ by ring, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h1])
        (δ_b0 := ε_win) hEps0_lo
        (by
          have hB := hNmm n hnMm
          have h1 : 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) hCmmQ0) hLogPowGe1)
            (le_trans (mul_le_mul_of_nonneg_right (by dsimp only [C_mm]; have hM0 : (0 : ℝ) ≤ (q.Mfac : ℝ) := Nat.cast_nonneg _; have hMstk0 : (0 : ℝ) ≤ (p.Mstk : ℝ) := Nat.cast_nonneg _; linarith only [hCmmP1, hCmmP2, hM0, hCmmQ0, hMstk0]) (pow_nonneg hLogPos.le _)) hB)
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp only [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, mul_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h1])
        hB0Close hQSlClose (∑ fw ∈ I_all, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) E_diag' 0 hEdiag'0 le_rfl
        ⟨pF, wF, hValSplitEq, fun f hf i hi => by
          have hiImg : i ∈ P_new.image (midSlot (m := r.pathLen)) := by rwa [hPlEq, hPoldEmp, Finset.empty_union] at hi
          rcases Finset.mem_image.mp hiImg with ⟨j, hj, rfl⟩
          rcases hPtApprox j hj with ⟨hcA, hLoJ, hUpJ⟩
          have hxA := hNewInAO f hf j hj
          have hxCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j) (hMidNP j))
          have hxF : f (midSlot j) ∈ st₀.openSet ∩ spec.cellPts (band3RegionResCell (r.template.region (midSlot j))) :=
            Finset.mem_inter.mpr ⟨by rw [hSt0Eq]; exact Finset.mem_univ _, hxCell⟩
          have hEqP : pF f (midSlot j) = 1 - (1 - p_c ⟨_, hcA⟩) ^ (L_lo ⟨_, hcA⟩) := by
            dsimp only [pF, pLo]; rw [dif_pos hxA, pLo_loPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi false ⟨_, hcA⟩ _ hxF hxA]; rfl
          have hBeta0 : ∀ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 ((band3RegionResCell (r.template.region (midSlot j))).band1Band d) = 1 := fun d => by
            rw [hk0Z]; exact band1BetaTotStepGen_zero _ _ _ _ _ _ _
          rw [hEqP]; rw [Finset.prod_eq_one (fun d _ => hBeta0 d), one_mul, hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at hLoJ hUpJ
          exact ⟨hLoJ, hUpJ⟩,
          fun f hf e he => hWitApprox0 hk0Z e.1 (Finset.mem_sigma.mp he).1 e.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp he).2).2 f hf⟩
        (by rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul])
      have hLinErr : (8 * (q.Mfac : ℝ) * (10 * ε_win) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win)) *
          conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k ≤ (1 / 64 : ℝ) * G := by
        rw [(hAllReg k hk0Lt hkLeAct).2.2.2.2]
        have hB := hNmm n hnMm
        have hLLog : egloL n ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by
          have hSq := egloL_sq_eq_log (le_trans (by decide : 1 ≤ 100) hn100)
          exact le_trans (by nlinarith only [hSq, hLGe1] : egloL n ≤ Real.log (n : ℝ)) (((pow_one (Real.log (n : ℝ))).symm.le.trans (pow_le_pow_right₀ hLogGe1 (by clear * -; omega))))
        have hCLe : 64 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g ≤ C_mm := by
          dsimp only [C_mm]
          have h1 := div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) p.Mstk, Nat.cast_nonneg (α := ℝ) q.Mfac, hCmmQ0] :
            64 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) ≤
            64 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) + 32 * (p.Mstk : ℝ) + 12) * 10) hcStepPos.le
          linarith only [h1, hCmmP2, hCmmP3]
        have h1 : 64 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g * egloL n ≤ (n : ℝ) ^ δ :=
          le_trans (mul_le_mul hCLe hLLog hLPos.le hCmm0_lo) hB
        have hCoef : (8 * (q.Mfac : ℝ) * (10 * ε_win) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win)) * (egloL n / c_step_g) ≤ 1 / 64 := by
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp only [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, alg_lin_div, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
          linarith only [h1, alg_c1_64 (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) c_step_g (egloL n)]
        calc _ ≤ (8 * (q.Mfac : ℝ) * (10 * ε_win) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win)) * ((egloL n / c_step_g) * G) :=
              mul_le_mul_of_nonneg_left hVToG (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (by norm_num) hEps0_lo)) (mul_nonneg (by norm_num) (mul_nonneg hCmmQ0 hEps0_lo)))
          _ = ((8 * (q.Mfac : ℝ) * (10 * ε_win) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win)) * (egloL n / c_step_g)) * G := (mul_assoc _ _ _).symm
          _ ≤ (1 / 64 : ℝ) * G := mul_le_mul_of_nonneg_right hCoef hGPos
      have hSplitGoodBad : (∑ fw ∈ I_all, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) =
          (∑ fw ∈ I_good, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) +
          (∑ fw ∈ I_all.filter (fun fw => IsConBaseBad r st₀ P_new fw.1), ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) := by
        have hEqG : I_good = I_all.filter fun fw => ¬ IsConBaseBad r st₀ P_new fw.1 := by
          ext fw; simp only [I_good, I_all, Base_good, Finset.mem_filter, Finset.mem_sigma]
          exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩, fun ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
        exact (Finset.sum_filter_add_sum_filter_not I_all (fun fw => IsConBaseBad r st₀ P_new fw.1) _).symm.trans (by rw [add_comm]; exact congrArg (· + _) (Finset.sum_congr hEqG.symm fun _ _ => rfl))
      have hBadLe : (∑ fw ∈ I_all.filter (fun fw => IsConBaseBad r st₀ P_new fw.1), ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) ≤ (1 / 64 : ℝ) * G :=
        le_trans hPin7All (le_trans hBadSav hSavG64)
      have hBad0 : 0 ≤ ∑ fw ∈ I_all.filter (fun fw => IsConBaseBad r st₀ P_new fw.1), ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a :=
        Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hpLo0 _
      have hEdiag64 : E_diag' ≤ (1 / 64 : ℝ) * G := le_trans hEdiag'Le (le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hSsav0) hSavTo64)
      rw [abs_le] at hMM ⊢; constructor <;> linarith only [hMM.1, hMM.2, hLinErr, hSplitGoodBad, hBadLe, hBad0, hEdiag64]
    have hIgoodSub : I_good ⊆ I_all := fun fw hfw => by
      rcases Finset.mem_filter.mp hfw with ⟨hSig, hA⟩
      rcases Finset.mem_sigma.mp hSig with ⟨hfG, hw⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨(Finset.mem_filter.mp hfG).1, hw⟩, hA⟩
    exact conRes_late_lo_build9 hn100 hn hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN hm hmRB2LeN hRB219 hRB2Graz hRbdyLo hRbdyHi hLogRB2 hMLo hMHi
      q hQD hk0Lt hkLeN rfl (fun d b => hBetaCap k₀ hk0LtN.le d b) rStop pref₀ hInit0 hInv0 hDisj0 hInv1_0
      hNotB1_0 hNotHaz0 hNotSubst0 hNotGraz0 hHS0 hPre0 hCon0 hConAux0 hStk1_0
      (fun c hL hEx => hQSlLo c hL k₀ hEx) hMomMicro hMomBdy hMomRB2 hQSlWinK r hrLen (by cases r <;> exact hBdyLive0) P_old P_new hPartP hDisjP hLive
      A_win hAWin hASub hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 ρ_min D_lo D_hi
      s1Slot s1Dir hS1Mem hS1Inj hS1Zero (fun h => absurd hk0Z h) Base_good hBgSub (fun h => absurd hk0Z h)
      hKfac1 hBinv1 hCe0_0 hCsav0_0 hCloLoss0 hCloE0 hCloLoss0 hCe0LeE_top hCloSav
      ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩
      hPtFacLo (fun e f hf => hWitSumLoAll e f (Finset.mem_filter.mp hf).1) hPtWtSum hWitSumAll hThinMax hEnvS hRates
      (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hIgoodSub fun _ _ _ => Finset.prod_nonneg fun _ _ => hpLo0 _) hBase0All)
      hMeanGood0 (fun e₀ I_sub hS hR hU => hZeroBundle.2 e₀ I_sub (Finset.Subset.trans hS hIgoodSub) hR hU)
  · -- **BRANCH 2: `k₀ > 0` (`m_l1 = 0`, `Base_k0` filtered by `¬ IsConBaseBad`)**
    have hk0Pos : 0 < k₀ := Nat.pos_of_ne_zero hk0Z
    let Base_all := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      ∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st₀ P_old i (f i)
    let Base_k0 := Base_all.filter fun f => ∀ i ∈ r.freeOpenSlots, siteStateSig st₀ (f i) = r.template.sig i
    let Base_good := Base_k0.filter fun f => ¬ IsConBaseBad r st₀ P_new f
    have hBk0Sub : Base_k0 ⊆ Base_all := Finset.filter_subset _ _
    have hBgSub : Base_good ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st₀ P_old i (f i)) ∧ ¬ IsConBaseBad r st₀ P_new f := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfK, hNB⟩
      rcases Finset.mem_filter.mp (hBk0Sub hfK) with ⟨hG, hA⟩
      exact Finset.mem_filter.mpr ⟨hG, hA, hNB⟩
    have hPin7K0 := (conRes_lo_pin_bundle hn8 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN hm hmRB2LeN hRB219 hRbdyHi hLogRB2 hMLo hMHi
      hCstk10_lo hCcon0_lo q hQD hk0LtN.le
      hInv0 hDisj0 hHS0 hStk1_0 hPre0 hNotHaz0 hConAux0 (fun c hL hEx => hQSlLo c hL k₀ hEx)
      hMomMicro hMomBdy hQSlWinK r hrLen (by cases r <;> exact hBdyLive0) P_old P_new hPartP hDisjP hLive A_win
      (m_l1 := 0) Fin.elim0 Fin.elim0 (fun e => Fin.elim0 e) (fun a => Fin.elim0 a)
      Base_k0 hBk0Sub pLo hpLo0 hKfac1 hBinv1 hPtFacLo (fun e => Fin.elim0 e)
      ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩).2.2.2.2.2.2
    let pFac : Fin r.pathLen → ℝ := fun j =>
      if hj : j ∈ P_new then 1 - (1 - p_c ⟨band3RegionResCell (r.template.region (midSlot j)), (hPtApprox j hj).choose⟩) ^
        (L_lo ⟨band3RegionResCell (r.template.region (midSlot j)), (hPtApprox j hj).choose⟩) else 1
    let candWit0 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin 0) =>
      seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (Fin.elim0 e) (f (Fin.elim0 e))) {f (Fin.elim0 e)}
    let I_k0 := (Base_k0.sigma fun f => distinctWitTuples (candWit0 f)).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
      (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_good := (Base_good.sigma fun f => distinctWitTuples (candWit0 f)).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
      (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e))
    have hNewAO : ∀ f ∈ Base_k0, ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win := fun f hf j hj => by
      have hfAll := hBk0Sub hf
      have hAct := (Finset.mem_filter.mp hfAll).2 (midSlot j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMidNP j, fun _ h => absurd h (Finset.notMem_empty _)⟩)
      dsimp only [IsSlotActiveAt] at hAct
      rw [if_neg (fun ⟨j', hj', hEq⟩ => Finset.disjoint_left.mp hDisjP hj' (hMidInj hEq ▸ hj))] at hAct
      exact Finset.mem_biUnion.mpr ⟨_, (hPtApprox j hj).choose,
        Finset.mem_inter.mpr ⟨hAct, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp (Finset.mem_filter.mp hfAll).1).2.2.2.1 (midSlot j) (hMidNP j))⟩⟩
    have hVk0Eq : (∑ fw ∈ I_k0, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) =
        (Base_k0.card : ℝ) * ∏ j ∈ P_new, pFac j := by
      have hBij : I_k0 = Base_k0.image (fun f => (⟨f, Fin.elim0⟩ : Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin 0 → _)) := by
        ext fw; simp only [I_k0, distinctWitTuples, Finset.mem_filter, Finset.mem_sigma, Finset.mem_image, Fintype.mem_piFinset]
        constructor
        · rintro ⟨⟨hf, _⟩, _⟩; exact ⟨fw.1, hf, Sigma.ext rfl (heq_of_eq (funext fun e => Fin.elim0 e))⟩
        · rintro ⟨f, hf, rfl⟩
          exact ⟨⟨hf, fun e => Fin.elim0 e, fun a => Fin.elim0 a⟩,
            fun u hu => by rcases hu with ⟨j, hj, rfl⟩; exact hNewAO f hf j hj, fun e => Fin.elim0 e⟩
      refine ((Finset.sum_congr hBij fun _ _ => rfl).trans (Finset.sum_image (g := fun f => (⟨f, Fin.elim0⟩ : Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)) (fun f₁ _ f₂ _ h => congrArg Sigma.fst h))).trans ?_
      have hPer : ∀ f ∈ Base_k0, (∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => f (midSlot j)) Fin.elim0, pLo a) = ∏ j ∈ P_new, pFac j := by
        intro f hf
        have hfG := (Finset.mem_filter.mp (hBk0Sub hf)).1
        have hfInj : Function.Injective f := (Finset.mem_filter.mp hfG).2.1
        have hEdEq : seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => f (midSlot j)) Fin.elim0 =
            P_new.attach.image (fun j => loPtCoord spec st₀ m₁ A_win false (f (midSlot j.1)) (hNewAO f hf j.1 j.2)) := by
          ext a; unfold seqGridLoBaseEdge
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ, IsEmpty.exists_iff, or_false]
          constructor
          · rintro ⟨u, huA, rfl⟩; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
            refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]
          · rintro ⟨j, rfl⟩; refine ⟨⟨f (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hNewAO f hf j.1 j.2, ?_⟩; rw [dif_pos (hNewAO f hf j.1 j.2)]
        rw [hEdEq, Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (loPtCoord_injective _ _ h).2)))]
        rw [← Finset.prod_attach P_new]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hAct := (Finset.mem_filter.mp (hBk0Sub hf)).2 (midSlot j.1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMidNP j.1, fun _ h => absurd h (Finset.notMem_empty _)⟩)
        dsimp only [IsSlotActiveAt] at hAct
        rw [if_neg (fun ⟨j', hj', hEq⟩ => Finset.disjoint_left.mp hDisjP hj' (hMidInj hEq ▸ j.2))] at hAct
        have hxF := Finset.mem_inter.mpr ⟨hAct, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j.1) (hMidNP j.1))⟩
        dsimp only [pLo]; rw [pLo_loPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi false ⟨_, (hPtApprox j.1 j.2).choose⟩ _ hxF (hNewAO f hf j.1 j.2)]
        dsimp only [pFac]; rw [dif_pos j.2]; rfl
      exact (Finset.sum_congr rfl fun f hf => hPer f hf).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    have hOldGe : ∀ j ∈ P_old, c_old ≤ concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) := fun j hj => by
      have hjPl : midSlot j ∈ r.template.placedSlots := by rw [hPlEq]; exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hj)
      have hLv := hElig.2.2 (midSlot j) hjPl
      have hEntLt : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀ := (Finset.mem_filter.mp hj).2.2
      obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup r.template.placedSlots ⟨midSlot j, hjPl⟩
        (fun i => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)))
      have hFrz := concreteRhoCell_frozen_of_lt_entryTick hnDen hLv (hElig.2.2 iStar hiStar)
        (conResGeo_nonempty_phase1_consistent hn hm r hElig.1 (midSlot j) (hMidNP j))
        (by rw [← hSup]; exact hEntLt)
      exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (hFrz.2 k (by rw [← hSup]; exact hk0Lt.le) hkLeN)
    have hS1Ge : ∀ i ∈ r.freeOpenSlots, ∀ d_i : PaperBand1DirIdx p.R0, r.template.sig i d_i = true →
        c_old ≤ concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d_i := fun i _ d_i _ => by
      have hPlNE : r.template.placedSlots.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr fun hE => by
          have hZ : k₀ = 0 := by dsimp only [k₀]; unfold conResK0; rw [hE, Finset.sup_empty]; rfl
          exact absurd hZ (ne_of_gt hk0Pos)
      obtain ⟨iStarK0, hiStarK0, hSupK0⟩ := Finset.exists_mem_eq_sup r.template.placedSlots hPlNE
        (fun i' => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i')))
      have hEntEqK0 : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region iStarK0)) = k₀ := hSupK0.symm
      exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _))
        (concreteBeta1Cell_ge_lo_of_pos_entryTick hn3 hM hDiv80k hMSize hSn hnDen
          (band3RegionResCell (r.template.region iStarK0)) (hElig.2.2 iStarK0 hiStarK0)
          (by rw [hEntEqK0]; exact hk0Pos) (band3RegionResCell (r.template.region i)) d_i
          (by rw [hEntEqK0]; exact hk0Lt.le) hkLeN)
    have hBase0K0 : (∑ fw ∈ I_k0, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) ≤ C_e0 * V := by
      rw [hVk0Eq]
      have hUnp := con_base_unpinned_expect_le (k₀ := k₀) (k_eval := k) hn3 hm hMHi hCcon0_lo q hQD
        hCon0 hQSlWinK r (by cases r <;> exact hBdyLive0) P_old P_new hPartP hDisjP
        (fun i hNP hNO => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNP, fun _ h => absurd h (Finset.notMem_empty _)⟩) hNO)
        Base_k0 (fun f hf => by
          rcases Finset.mem_filter.mp (hBk0Sub hf) with ⟨hG, hA⟩
          exact Finset.mem_filter.mpr ⟨hG, fun i hNP => hA i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNP, fun _ h => absurd h (Finset.notMem_empty _)⟩)⟩)
        hKfac1 hcOldPos (min_le_left _ _) hOldGe hS1Ge
      have hProdLe : (∏ j ∈ P_new, pFac j) ≤ ∏ j ∈ P_new, K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) :=
        Finset.prod_le_prod₀ (fun j hj => by dsimp only [pFac]; rw [dif_pos hj]; exact sub_nonneg.mpr (pow_le_one₀ (by linarith only [hpc1 ⟨_, (hPtApprox j hj).choose⟩]) (by linarith only [hpc0 ⟨_, (hPtApprox j hj).choose⟩]))) fun j hj => by
          dsimp only [pFac]; rw [dif_pos hj]
          have hU := (hPtApprox j hj).choose_spec.2
          set c := band3RegionResCell (r.template.region (midSlot j))
          have hBetaProd : (0.225 * certEpsDir) ^ D ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d) := by
            rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
            exact Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (by norm_num) hEpsDirPos_lo.le) fun d _ =>
              betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) (hBetaCap k₀ hk0LtN.le d (c.band1Band d))
          have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c := Real.exp_pos _
          have hBtPos : 0 < (0.225 * certEpsDir) ^ D := pow_pos (mul_pos (by norm_num) hEpsDirPos_lo) D
          have hIdealLe : (concreteRhoCell n k c / (n : ℝ)) /
                ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c) ≤
              (1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by
            calc _ ≤ (concreteRhoCell n k c / (n : ℝ)) / ((0.225 * certEpsDir) ^ D * concreteQSlCell hn M_dir RB2 k₀ c) :=
                  div_le_div_of_nonneg_left (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (mul_pos hBtPos hQPos) (mul_le_mul_of_nonneg_right hBetaProd hQPos.le)
              _ = _ := by field_simp [hBtPos.ne', hQPos.ne', hnPos.ne']
          calc _ ≤ (1 + 10 * ε_win) * _ := hU
            _ ≤ 2 * ((1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c) :=
                mul_le_mul (by linarith only [hEpsSmall]) hIdealLe (div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
                  (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) hQPos.le)) (by norm_num)
            _ = (2 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by ring
            _ ≤ K_fac * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) hQPos.le
      exact le_trans (mul_le_mul_of_nonneg_left hProdLe (Nat.cast_nonneg _)) (le_trans hUnp (mul_le_mul_of_nonneg_right (le_max_right _ _) hV0))
    have hMeanGoodPos : |(∑ fw ∈ I_good, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) -
        conResVRef hn M_dir RB2 R_bdy hm D₀ r k| ≤ (1 / 8 : ℝ) * G := by
      have hmDiv : ((k - k₀ : ℕ) : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := hm₁DivN
      have hPM := con_parent_mean_match hn3 hM hDiv80k hMSize hSn hnDen hm hMHi q hQD r
        (fun i hi => ⟨hElig.2.2 i hi, conResGeo_nonempty_phase1_consistent hn hm r hElig.1 i (r.not_isPinnedSlot_of_mem_placedSlots hi)⟩)
        k hk0Pos hk0Lt hkLeN
        (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm₁LeMhi) (mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.uMax_pos.le) p.eta1_pos.le) (by unfold certAlphaDiscDerivMax; norm_num)) (div_nonneg (by unfold certAlphaDiscStepLip; norm_num) (mul_nonneg (by norm_num) hnPos.le))) (div_nonneg hLogPos.le hnPos.le)))
          (le_trans (le_trans hQslSmall (min_le_left _ _)) (by norm_num)))
        (ε_p := 10 * ε_win) (mul_nonneg (by norm_num) hEps0_lo)
        (by
          have hB := hNmm n hnMm
          have hPathLeR' : (r.pathLen : ℝ) ≤ (p.Mstk : ℝ) := by exact_mod_cast hPathLe
          have h1 : 40 * (2 * (p.Mstk : ℝ) + 1) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_one)) hLogPowGe1)
            (le_trans (mul_le_mul_of_nonneg_right (by dsimp only [C_mm]; have hM0 : (0 : ℝ) ≤ (q.Mfac : ℝ) := Nat.cast_nonneg _; have hMstk0 : (0 : ℝ) ≤ (p.Mstk : ℝ) := Nat.cast_nonneg _; have hQD0 : (0 : ℝ) ≤ (2 * (p.Mstk : ℝ) + 1) * (q.D : ℝ) := mul_nonneg (add_nonneg (mul_nonneg zero_le_two hMstk0) zero_le_one) (Nat.cast_nonneg _); linarith only [hCmmP1, hCmmP2, hM0, hQD0, hMstk0]) (pow_nonneg hLogPos.le _)) hB)
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp only [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, show (2 * (r.pathLen : ℝ) + 1) * (10 * (1 / (n : ℝ) ^ δ)) = (10 * (2 * (r.pathLen : ℝ) + 1)) / (n : ℝ) ^ δ by ring, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h1, hPathLeR'])
        (st₀ := st₀) pFac (fun j => by dsimp only [pFac]; split_ifs with h; exact sub_nonneg.mpr (pow_le_one₀ (by linarith only [hpc1 ⟨_, (hPtApprox j h).choose⟩]) (by linarith only [hpc0 ⟨_, (hPtApprox j h).choose⟩])); exact zero_le_one)
        (fun j hjT hjEnt => by
          have hjN : j ∈ P_new := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjT, fun hO => by have hLt := (Finset.mem_filter.mp hO).2.2; exact absurd hLt (not_lt.mpr hjEnt.ge)⟩
          dsimp only [pFac]; rw [dif_pos hjN]; exact (hPtApprox j hjN).choose_spec)
        (by
          have hS := hNsig n hnSig; rw [pow_one] at hS
          have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
          have hClip0 : 0 ≤ C_lip_s := div_nonneg (mul_nonneg (div_nonneg (by norm_num) hEpsDirPos_lo.le) hCmsrPos.le) (le_min (div_nonneg (mul_nonneg (by norm_num) hEpsDirPos_lo.le) (add_nonneg zero_le_one (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hEpsDirPos_lo.le)))) (div_nonneg certBeta1LoConst_pos.le (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
          have hDLe : 2 * (D : ℝ) * C_lip_s ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hClip0) hLogGe1)
            (le_trans (mul_le_mul_of_nonneg_right (by linarith only [hClip0]) hLogPos.le) hS)
          constructor
          · calc 2 * (D : ℝ) * C_lip_s * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul hDLe hmDiv (div_nonneg (Nat.cast_nonneg _) hnPos.le) (Real.rpow_nonneg hnPos.le _)
              _ = ε_win := h2
              _ ≤ 10 * ε_win := by dsimp only [ε_win]; linarith only [Real.rpow_pos_of_pos hnPos (-δ)]
          · have hD1Le : 2 * ((D : ℝ) + 1) * C_lip_s ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (mul_nonneg (mul_nonneg zero_le_two (add_nonneg (Nat.cast_nonneg _) zero_le_one)) hClip0) hLogGe1)
              (le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hLogPos.le) hS)
            have hNG : (n : ℝ) ^ (-γ) ≤ (n : ℝ) ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp only [δ]; linarith only [hGammaPos_lo])
            have hInv : (n : ℝ) ^ (-δ) = 1 / (n : ℝ) ^ δ := by rw [Real.rpow_neg hnPos.le, one_div]
            calc C_lip_s * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) ≤ C_lip_s * (1 / (n : ℝ) ^ δ) := mul_le_mul_of_nonneg_left (hInv ▸ le_trans hmDiv hNG) hClip0
              _ ≤ C_lip_s * (1 / (2 * ((D : ℝ) + 1) * C_lip_s)) := by
                  by_cases hC0 : C_lip_s = 0; · rw [hC0]; simp
                  · exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (mul_pos (mul_pos zero_lt_two (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)) (lt_of_le_of_ne hClip0 (Ne.symm hC0))) hD1Le) hClip0
              _ ≤ 1 / (2 * ((D : ℝ) + 1)) := by
                  by_cases hC0 : C_lip_s = 0; · rw [hC0, zero_mul]; exact div_nonneg zero_le_one (mul_nonneg zero_le_two (add_nonneg (Nat.cast_nonneg _) zero_le_one))
                  · rw [show C_lip_s * (1 / (2 * ((D : ℝ) + 1) * C_lip_s)) = 1 / (2 * ((D : ℝ) + 1)) by field_simp [hC0]])
        (by
          have hQslB := hNqsl n hnQsl
          have hBLe : 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ C_qsl_b := by
            dsimp only [C_qsl_b]; have hL0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
            linarith only [div_le_self hL0 (by linarith only [hn1] : (1 : ℝ) ≤ 2 * (n : ℝ)), certMaxStageRate_pos]
          have hCLe : C_qsl_b * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ :=
            le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) (by nlinarith only [hLogGe1] : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2) hLogPos.le (add_nonneg hCqslb0_lo zero_le_one)) hQslB
          have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
          calc _ = (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * Real.log (n : ℝ) * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) := by ring
            _ ≤ (C_qsl_b * Real.log (n : ℝ)) * (n : ℝ) ^ (-γ) := mul_le_mul (mul_le_mul_of_nonneg_right hBLe hLogPos.le) hmDiv (div_nonneg (Nat.cast_nonneg _) hnPos.le) (mul_nonneg hCqslb0_lo hLogPos.le)
            _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_right hCLe (Real.rpow_nonneg hnPos.le _)
            _ = ε_win := h2
            _ ≤ 10 * ε_win := by dsimp only [ε_win]; linarith only [Real.rpow_pos_of_pos hnPos (-δ)])
        hLBig hCg (hParTrack hk0Pos)
      have hBaseK0Eq : Base_k0 = (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i : Fin (2 * r.pathLen + 1), ¬ r.isPinnedSlot i → IsSlotActiveAt st₀ P_old i (f i)) ∧
          (∀ i ∈ r.freeOpenSlots, siteStateSig st₀ (f i) = r.template.sig i) := by
        ext f; simp only [Base_k0, Base_all, conFreeSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, false_implies, implies_true, and_true]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      dsimp only at hPM; rw [← hBaseK0Eq] at hPM
      have hLinErr : ((32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) + C_par * conResFV n k₀) *
          conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k ≤ (1 / 32 : ℝ) * G := by
        rw [(hAllReg k hk0Lt hkLeAct).2.2.2.2]
        have hPathLeR' : (r.pathLen : ℝ) ≤ (p.Mstk : ℝ) := by exact_mod_cast hPathLe
        have hT1 : (32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) * (egloL n / c_step_g) ≤ 1 / 64 := by
          have hB := hNmm n hnMm
          have hLLog : egloL n ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by
            have hSq := egloL_sq_eq_log (le_trans (by decide : 1 ≤ 100) hn100)
            exact le_trans (by nlinarith only [hSq, hLGe1] : egloL n ≤ Real.log (n : ℝ)) (((pow_one (Real.log (n : ℝ))).symm.le.trans (pow_le_pow_right₀ hLogGe1 (by clear * -; omega))))
          have hCLe : 64 * (32 * (p.Mstk : ℝ) + 12) * 10 / c_step_g ≤ C_mm := by
            dsimp only [C_mm]
            have h1 := div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) q.Mfac, hCmmQ0] :
              64 * (32 * (p.Mstk : ℝ) + 12) * 10 ≤ 64 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) + 32 * (p.Mstk : ℝ) + 12) * 10) hcStepPos.le
            linarith only [h1, hCmmP2, hCmmP3]
          have h1 : 64 * (32 * (r.pathLen : ℝ) + 12) * 10 / c_step_g * egloL n ≤ (n : ℝ) ^ δ :=
            le_trans (mul_le_mul (le_trans (div_le_div_of_nonneg_right (by linarith only [hPathLeR']) hcStepPos.le) hCLe) hLLog hLPos.le hCmm0_lo) hB
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp only [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, alg_p2_div, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
          linarith only [h1, alg_p2_64 (32 * (r.pathLen : ℝ) + 12) c_step_g (egloL n)]
        have hT2 : C_par * conResFV n k₀ * (egloL n / c_step_g) ≤ 1 / 64 := by
          have hEClockLe : egloEClock p n k₀ ≤ (n : ℝ) ^ (-(p.eta1 / 8)) :=
            (egloEClock_bounds p (lt_of_lt_of_le (by decide : 1 < 100) hn100) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hk0LtN.le)).2.1
          have hFVLe : conResFV n k₀ ≤ (n : ℝ) ^ (-(p.eta1 / 800)) := by
            unfold conResFV
            calc (egloEClock p n k₀) ^ ((1 : ℝ) / 100)
                ≤ ((n : ℝ) ^ (-(p.eta1 / 8))) ^ ((1 : ℝ) / 100) := Real.rpow_le_rpow (egloEClock_pos _ _ _).le hEClockLe (by norm_num)
              _ = (n : ℝ) ^ (-(p.eta1 / 800)) := by rw [← Real.rpow_mul hnPos.le]; congr 1; ring
          have hFvB := hNfv n hnFv; rw [pow_one] at hFvB
          have hLLeLog : egloL n ≤ Real.log (n : ℝ) := by have hSq := egloL_sq_eq_log (le_trans (by decide : 1 ≤ 100) hn100); nlinarith only [hSq, hLGe1, hLogGe1]
          have h1 : 64 * C_par / c_step_g * egloL n ≤ (n : ℝ) ^ (p.eta1 / 800) :=
            le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hLLeLog hLPos.le (add_nonneg (div_nonneg (mul_nonneg (by norm_num) hCpar0_lo) hcStepPos.le) zero_le_one)) hFvB
          have h2 : C_par * (n : ℝ) ^ (-(p.eta1 / 800)) * (egloL n / c_step_g) ≤ 1 / 64 := by
            rw [Real.rpow_neg hnPos.le, ← div_eq_mul_inv, alg_par_div C_par ((n : ℝ) ^ (p.eta1 / 800)) (egloL n) c_step_g, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h1, alg_c1_64 C_par c_step_g (egloL n)]
          have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFVLe hCpar0_lo) (div_nonneg hLPos.le hcStepPos.le)
          linarith only [h2, h3]
        have hCoef0 : 0 ≤ (32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) + C_par * conResFV n k₀ :=
          add_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)) (mul_nonneg (by norm_num) (Real.rpow_nonneg hnPos.le _)))
            (mul_nonneg hCpar0_lo (Real.rpow_nonneg (egloEClock_pos _ _ _).le _))
        calc _ ≤ ((32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) + C_par * conResFV n k₀) * ((egloL n / c_step_g) * G) :=
              mul_le_mul_of_nonneg_left hVToG hCoef0
          _ = ((32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) * (egloL n / c_step_g) + C_par * conResFV n k₀ * (egloL n / c_step_g)) * G := alg_par_dist _ _ _ _
          _ ≤ (1 / 32 : ℝ) * G := mul_le_mul_of_nonneg_right (by linarith only [hT1, hT2]) hGPos
      have hSplitGoodBad : (∑ fw ∈ I_k0, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) =
          (∑ fw ∈ I_good, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) +
          (∑ fw ∈ I_k0.filter (fun fw => IsConBaseBad r st₀ P_new fw.1), ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) := by
        have hEqG : I_good = I_k0.filter fun fw => ¬ IsConBaseBad r st₀ P_new fw.1 := by
          ext fw; simp only [I_good, I_k0, Base_good, Finset.mem_filter, Finset.mem_sigma]
          exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩, fun ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
        exact (Finset.sum_filter_add_sum_filter_not I_k0 (fun fw => IsConBaseBad r st₀ P_new fw.1) _).symm.trans (by rw [add_comm]; exact congrArg (· + _) (Finset.sum_congr hEqG.symm fun _ _ => rfl))
      have hBadLe : (∑ fw ∈ I_k0.filter (fun fw => IsConBaseBad r st₀ P_new fw.1), ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) ≤ (1 / 64 : ℝ) * G :=
        le_trans hPin7K0 (le_trans hBadSav hSavG64)
      have hBad0 : 0 ≤ ∑ fw ∈ I_k0.filter (fun fw => IsConBaseBad r st₀ P_new fw.1), ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a :=
        Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hpLo0 _
      have hPM' : |(∑ fw ∈ I_k0, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) -
          conResVRef hn M_dir RB2 R_bdy hm D₀ r k| ≤ (1 / 32 : ℝ) * G := by
        rw [← hVk0Eq] at hPM; exact le_trans hPM hLinErr
      rw [abs_le] at hPM' ⊢; constructor <;> linarith only [hPM'.1, hPM'.2, hSplitGoodBad, hBadLe, hBad0, hGPos]
    have hIgoodSub : I_good ⊆ I_k0 := fun fw hfw => by
      rcases Finset.mem_filter.mp hfw with ⟨hSig, hA⟩
      rcases Finset.mem_sigma.mp hSig with ⟨hfG, hw⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨(Finset.mem_filter.mp hfG).1, hw⟩, hA⟩
    exact conRes_late_lo_build9 hn100 hn hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN hm hmRB2LeN hRB219 hRB2Graz hRbdyLo hRbdyHi hLogRB2 hMLo hMHi
      q hQD hk0Lt hkLeN rfl (fun d b => hBetaCap k₀ hk0LtN.le d b) rStop pref₀ hInit0 hInv0 hDisj0 hInv1_0
      hNotB1_0 hNotHaz0 hNotSubst0 hNotGraz0 hHS0 hPre0 hCon0 hConAux0 hStk1_0
      (fun c hL hEx => hQSlLo c hL k₀ hEx) hMomMicro hMomBdy hMomRB2 hQSlWinK r hrLen (by cases r <;> exact hBdyLive0) P_old P_new hPartP hDisjP hLive
      A_win hAWin hASub hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 ρ_min D_lo D_hi
      (m_l1 := 0) Fin.elim0 Fin.elim0 (fun e => Fin.elim0 e) (fun a => Fin.elim0 a)
      (fun h => absurd h hk0Z) (fun _ => rfl) Base_good hBgSub (fun _ f hf => (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2)
      hKfac1 hBinv1 hCe0_0 hCsav0_0 hCloLoss0 hCloE0 hCloLoss0 hCe0LeE_top hCloSav
      ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩
      hPtFacLo (fun e => Fin.elim0 e) hPtWtSum hWitSumAll hThinMax hEnvS hRates
      (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hIgoodSub fun _ _ _ => Finset.prod_nonneg fun _ _ => hpLo0 _) hBase0K0)
      hMeanGoodPos (fun e₀ => Fin.elim0 e₀)



end NoThreeInLine.Closure
