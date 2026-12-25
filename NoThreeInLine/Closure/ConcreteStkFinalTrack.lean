import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteConFinalDischarge
import NoThreeInLine.Closure.ConcreteStkCharEnergyDischarge
import NoThreeInLine.Closure.ConcreteStkDevCore
import NoThreeInLine.Closure.ConcreteStkFinalPairs
namespace NoThreeInLine.Closure

set_option maxRecDepth 131072
attribute [local implicit_reducible] StkResIdx.pathLen

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

set_option maxHeartbeats 2600000

/-! ### 1. Complete `I_stk` Stopping Rule & Depth-1 `EgloRSDepth1StkBound` Constant -/

/-- **COMPLETE ACTUAL `I_stk` STOPPING RULE (`ruleStkFullActual`)**:
    Combines:
    1. `ruleStkResDevWinActual` (prefix-centered activation-window tracking for `stkResDev`),
    2. `ruleStkResPostActual` (post-activation two-sided supermartingale tracking for `stkResDev`),
    3. `ruleStkCharIntFrozen` (stage-wise `2^D`-state `L²` character-energy rule), and
    4. `ruleZeroProbPrefix μ` (measure-zero prefix-fiber guard)! -/
noncomputable def ruleStkFullActual {n : ℕ} (hn : 0 < n) (M_dir RB2 D₀ : ℕ)
    (q : certScheduleBaseActual.DEMParams) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))) :=
  let p := certScheduleBaseActual
  let N := Nat.floor (certMass * (n : ℝ))
  let m_micro := egloMicroGridM p n
  let hm : 0 < m_micro := egloMicroGridM_pos p n
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
  or4FailureRule
    (ruleStkResDevWinActual hn M_dir RB2 m_micro D₀ hm q)
    (ruleStkResPostActual hn M_dir RB2 m_micro D₀ hm q)
    (ruleStkCharIntFrozen hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (charEnergyPhiSq M_dir D₀ q n))
    (ruleZeroProbPrefix μ)

/-- Explicit `n`-independent depth-1 stacking constant `C_stk` for `EgloRSDepth1StkBound` at `A_stk := 8`. -/
noncomputable def stkDepth1EgloConst (M_dir : ℕ) (q : certScheduleBaseActual.DEMParams) : ℝ :=
  let p := certScheduleBaseActual
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let K_ref : ℕ := (paperRefinedCellFinset p.R0 M_dir).card
  let c_beta : ℝ := (0.225 * certEpsDir) ^ D
  let C_B3 : ℝ := (K_ref : ℝ) ^ 2 * (2 : ℝ) ^ D * (2 * p.uMax / c_beta) * 320001 * 25 + 2
  max C_B3 (25 * 320001) * (q.Bstk : ℝ) ^ (p.Mstk - 1)

lemma stkDepth1EgloConst_nonneg (M_dir : ℕ) (q : certScheduleBaseActual.DEMParams) :
    0 ≤ stkDepth1EgloConst M_dir q := by
  unfold stkDepth1EgloConst
  have h1 : (0 : ℝ) ≤ 25 * 320001 := by norm_num
  have h2 : (0 : ℝ) ≤ (q.Bstk : ℝ) := by exact_mod_cast q.Bstk_pos.le
  exact mul_nonneg (le_trans h1 (le_max_right _ _)) (pow_nonneg h2 _)

/-! ### 2. Deterministic Extractions from `¬ ruleStkFullActual` -/

/-- **UNIFIED `¬ ruleStkFullActual` EXTRACTION (`stkTrackAt_and_depth1_of_not_stkFullActual`)**:
    For all `n ≥ N_ext`, along ANY prefix `pref` at tick `k ≤ N` where `∀ j ≤ k, ¬ ruleStkFullActual j pref_j`
    and `PreExtBoundAt 0 (pref 0)` holds, extracts simultaneously:
    1. `0 < prefixFiberProb μ k pref` and `∃ ω, pathPrefix ω k = pref ∧ 0 < μ.prob ω`,
    2. `∀ j (hj : j ≤ k.1), StkTrackAt q ... j (pref ⟨j, _⟩)`,
    3. `StkDepth1BoundAt ... C_stk1 k.1 (pref (Fin.last k.1))`,
    4. `StkResBoundAt ... C_stk_all k.1 (pref (Fin.last k.1))`, AND
    5. Exact Freedman initial condition `stkResPostZProc q r sgn k_act ≤ -stkResWCrit q r k_act`! -/
theorem stkTrackAt_and_depth1_of_not_stkFullActual
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D) :
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_con : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * D) * C_con
    let C_stk_all : ℝ := (9000000 : ℝ) ^ p.Mstk
    ∃ N_ext : ℕ, 100 ≤ N_ext ∧ ∀ n ≥ N_ext, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      ∀ (D₀ : ℕ) (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
        PreExtBoundAt hn M_dir RB2 0 (pref 0) →
        (∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
          0 ≤ paperRefinedCellExitTick n p.R0 c →
          (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 0 c) →
        (∀ j : Fin (N + 1), (hj : j ≤ k) →
          ¬ ruleStkFullActual hn M_dir RB2 D₀ q j
            (fun i => pref ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
        0 < prefixFiberProb μ k pref ∧
        (∀ (j : ℕ) (hj : j ≤ k.1),
          StkTrackAt q hn M_dir RB2 m_micro D₀ hm j (pref ⟨j, Nat.lt_succ_of_le hj⟩)) ∧
        StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k.1 (pref (Fin.last k.1)) ∧
        StkResBoundAt hn M_dir RB2 m_micro D₀ p.Mstk hm C_stk_all k.1 (pref (Fin.last k.1)) ∧
        (∀ r : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk, IsGoodStkIdx r →
          ∀ (hActLe : stkResKAct (N := N) q r ≤ k.1) (sgn : Bool),
            stkResPostZProc q hn M_dir RB2 hm D₀ p.Mstk r sgn
              ⟨stkResKAct (N := N) q r, Nat.lt_succ_of_le (le_trans hActLe (Nat.le_of_lt_succ k.2))⟩
              (fun i => pref ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) hActLe)⟩) ≤
              -stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r (stkResKAct (N := N) q r)) := by
  intro p D C_con C_stk1 C_stk_all
  obtain ⟨_, _, N_cal4, _, _, hNcal100, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨N_tr, _, hTr⟩ := stkTrackAt_and_init_of_not_devWin_and_post hM hDiv80k hMSize q hQD
  obtain ⟨N_bd, _, hBd⟩ := stkResBoundAt_and_depth1_of_stkTrackAt q hQD hM hDiv80k hMSize
  refine ⟨max (max 100 N_cal4) (max N_tr N_bd), by omega,
    fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 spec μ D₀ k pref hPre0 hQSl0 hNotFullAll
  have hnCal : N_cal4 ≤ n := by omega
  have hnTr : N_tr ≤ n := by omega
  have hnBd : N_bd ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  rcases hCal4 n hnCal hn with ⟨hR0RB2, hRB2Pos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hNeZero : prefixFiberProb μ k pref ≠ 0 := fun h0 =>
    hNotFullAll k le_rfl (Or.inr (Or.inr (Or.inr h0)))
  have hPos : 0 < prefixFiberProb μ k pref :=
    lt_of_le_of_ne (by unfold prefixFiberProb; exact Finset.sum_nonneg fun _ _ => μ.prob_nonneg _) hNeZero.symm
  have hExW : ∃ ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0), pathPrefix ω k = pref ∧ 0 < μ.prob ω := by
    unfold prefixFiberProb at hPos; by_contra hNone; push Not at hNone
    have hZ : ∑ ω ∈ Finset.univ.filter (fun ω => pathPrefix ω k = pref), μ.prob ω = 0 :=
      Finset.sum_eq_zero fun ω hω => le_antisymm (hNone ω (Finset.mem_filter.mp hω).2) (μ.prob_nonneg ω)
    exact (ne_of_gt hPos) hZ
  rcases hExW with ⟨ω, hPrefEq, hWPos⟩
  have hNotWin : ∀ j : Fin (N + 1), (hj : j ≤ k) →
      ¬ ruleStkResDevWinActual hn M_dir RB2 m_micro D₀ hm q j
        (fun i => pref ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩) :=
    fun j hj h => hNotFullAll j hj (Or.inl h)
  have hPost : ∀ j : Fin (N + 1), (hj : j ≤ k) →
      ∀ r : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk, IsGoodStkIdx r →
        stkResKAct (N := N) q r < j.1 → ¬ stkResRetired r j.1 (pref ⟨j.1, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hj)⟩) →
        |stkResDev hn M_dir RB2 hm D₀ p.Mstk r j.1 (pref ⟨j.1, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hj)⟩)| ≤
          stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j.1 := fun j hj r hGood hkAct hNR => by
    have hPJ : pathPrefix ω j = fun i => pref ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩ := by
      funext i; have h := congrFun hPrefEq ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩
      simpa [pathPrefix] using h
    have hωJ : ω j = pref ⟨j.1, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hj)⟩ := by
      have h := congrFun hPrefEq ⟨j.1, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hj)⟩; simpa [pathPrefix] using h
    rw [← hωJ]
    exact stkResPost_barrier_of_not_post hn3 hm q r hGood j hkAct ω hWPos (hωJ.symm ▸ hNR)
      (fun hP => hNotFullAll j hj (Or.inr (Or.inl (hPJ ▸ hP))))
  rcases hTr n hnTr hn D₀ k pref hPos hPre0 hQSl0 hNotWin hPost with ⟨hTrackAll, hInitAll⟩
  have hBdK := hBd n hnBd hn RB2 m_micro D₀ k.1 hm hR0RB2 hRB2Pos (Nat.le_of_lt_succ k.2) (pref (Fin.last k.1))
    (hTrackAll k.1 le_rfl)
  exact ⟨hPos, hTrackAll, hBdK.1, hBdK.2, hInitAll⟩

private lemma stkFinal_const_mul {x y b l e f : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hb : 0 ≤ b) (hl : 0 ≤ l) (he : 0 ≤ e)
    (hf : f ≤ b * l * e) : x * f ≤ y * b * l * e := by
  calc
    x * f ≤ x * (b * l * e) := mul_le_mul_of_nonneg_left hf hx
    _ ≤ y * (b * l * e) := mul_le_mul_of_nonneg_right hxy (mul_nonneg (mul_nonneg hb hl) he)
    _ = _ := by rw [← mul_assoc, ← mul_assoc]

private lemma stkFinal_qprod_nonneg {x y z a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ (x + y * z) * a * b :=
  mul_nonneg (mul_nonneg (add_nonneg hx (mul_nonneg hy hz)) ha) hb

private lemma stkFinal_qdiv_nonneg {x y z n b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hn : 0 ≤ n) (hb : 0 ≤ b) : 0 ≤ ((x + y * z) / n) * b :=
  mul_nonneg (div_nonneg (add_nonneg hx (mul_nonneg hy hz)) hn) hb

private lemma stkFinal_res_comm {n D₀ : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (S : Finset (Fin n × Fin n)) (σ : Band1StateSig certScheduleBaseActual.R0)
    (res : Fin D₀ × Fin D₀) :
    stateLabeledOpenSet st (residueSubFinset D₀ S res) σ =
      residueSubFinset D₀ (stateLabeledOpenSet st S σ) res := by
  ext x; simp [stateLabeledOpenSet, residueSubFinset] <;> tauto

private lemma stkFinal_hStk3_step {n M_dir RB2 m D₀ : ℕ}
    (hn3 : 3 ≤ n) (hn : 0 < n) (hRB2Pos : 1 ≤ RB2) (hm : 0 < m)
    (hMstk1 : 0 < certScheduleBaseActual.Mstk) (q : certScheduleBaseActual.DEMParams)
    {j : ℕ} {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    {c₁ c₂ : PaperRefinedCell certScheduleBaseActual.R0}
    (hc₁ : c₁ ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir)
    (hc₂ : c₂ ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir)
    {v : Fin n × Fin n} {σ₁ σ₂ : Band1StateSig certScheduleBaseActual.R0}
    (hLog0 : 0 ≤ Real.log (n : ℝ)) (hFV0 : 0 ≤ 320001 * stkResFV q n 1 j)
    (hC25 : 25 * (320001 * stkResFV q n 1 j) ≤
      stkDepth1EgloConst M_dir q * (Real.log (n : ℝ)) ^ 8 * egloEClock certScheduleBaseActual n j)
    (hP :
      let p := certScheduleBaseActual
      let reg₁ : Band3RegionRes p.R0 M_dir m D₀ := (Sum.inl ⟨c₁, hc₁⟩, none)
      let reg₂ : Band3RegionRes p.R0 M_dir m D₀ := (Sum.inl ⟨c₂, hc₂⟩, none)
      let r1 := stkResDepth1OpenIdx (M_stk := p.Mstk) hMstk1 v reg₁ reg₂ σ₁ σ₂
      |(band3CollinearPairs RB2 v
          (stateLabeledOpenSet st (band3RegionResPts hn p.R0 M_dir hm D₀ reg₁) σ₁)
          (stateLabeledOpenSet st (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) σ₂) : ℝ) -
        (band3CollinearPairs RB2 v
          (band3RegionResPts hn p.R0 M_dir hm D₀ reg₁)
          (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) *
          (band1SigProbStep M_dir n j (band3RegionResCell reg₁) σ₁ * concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₁)) *
          (band1SigProbStep M_dir n j (band3RegionResCell reg₂) σ₂ * concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₂))| ≤
        320001 * stkResFV q n 1 j *
          ((band3CollinearPairs RB2 v
              (band3RegionResPts hn p.R0 M_dir hm D₀ reg₁)
              (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) +
            stkResGeoFloor p.R0 M_dir m D₀ p.Mstk r1) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₁) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₂)) :
    let p := certScheduleBaseActual
    let ε_j : ℝ := stkDepth1EgloConst M_dir q * (Real.log (n : ℝ)) ^ 8 * egloEClock p n j
    |(band3CollinearPairs RB2 v
        (stateLabeledOpenSet st (paperRefinedCellPts hn p.R0 M_dir c₁) σ₁)
        (stateLabeledOpenSet st (paperRefinedCellPts hn p.R0 M_dir c₂) σ₂) : ℝ) -
      (band3CollinearPairs RB2 v
        (paperRefinedCellPts hn p.R0 M_dir c₁)
        (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) *
        (band1SigProbStep M_dir n j c₁ σ₁ * concreteQSlCell hn M_dir RB2 j c₁) *
        (band1SigProbStep M_dir n j c₂ σ₂ * concreteQSlCell hn M_dir RB2 j c₂)| ≤
      ε_j * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) *
        concreteQSlCell hn M_dir RB2 j c₁ * concreteQSlCell hn M_dir RB2 j c₂ := by
  dsimp only [band3RegionResPts, band3RegionPts, band3RegionResCell, band3RegionCell] at hP ⊢
  have hFlEq : stkResGeoFloor certScheduleBaseActual.R0 M_dir m D₀ certScheduleBaseActual.Mstk
      (stkResDepth1OpenIdx (M_stk := certScheduleBaseActual.Mstk) hMstk1 v (Sum.inl ⟨c₁, hc₁⟩, none) (Sum.inl ⟨c₂, hc₂⟩, none) σ₁ σ₂) =
      (n : ℝ) ^ 2 * Real.log (n : ℝ) := by unfold stkResGeoFloor; simp [stkResDepth1OpenIdx, StkResIdx.pathLen]
  rw [hFlEq] at hP
  have hGeo24 : (band3CollinearPairs RB2 v (paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c₁) (paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c₂) : ℝ) ≤
      24 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by rw [← mul_assoc]; exact band3CollinearPairs_le_24_sq_log hn3 hRB2Pos v _ _
  have hBase := stkFinal_macro_scale hGeo24 hFV0 (mul_nonneg (sq_nonneg _) hLog0) hC25
  exact hP.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBase (Real.exp_pos _).le) (Real.exp_pos _).le)

private lemma stkFinal_hStk2_step {n M_dir RB2 m D₀ : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (hMstk1 : 0 < certScheduleBaseActual.Mstk) (q : certScheduleBaseActual.DEMParams)
    {j : ℕ} {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    {c₁ : PaperRefinedCell certScheduleBaseActual.R0} {B₃ : MicroSubCell certScheduleBaseActual.R0 m}
    (hc₁ : c₁ ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir)
    (hB₃ : B₃.cell ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir)
    {w : Fin n × Fin n} {σ₁ σ₃ : Band1StateSig certScheduleBaseActual.R0}
    (hLog0 : 0 ≤ Real.log (n : ℝ))
    (hC1 : 320001 * stkResFV q n 1 j ≤
      stkDepth1EgloConst M_dir q * (Real.log (n : ℝ)) ^ 8 * egloEClock certScheduleBaseActual n j)
    (hP :
      let p := certScheduleBaseActual
      let reg₁ : Band3RegionRes p.R0 M_dir m D₀ := (Sum.inl ⟨c₁, hc₁⟩, none)
      let reg₂ : Band3RegionRes p.R0 M_dir m D₀ := (Sum.inr (⟨B₃.cell, hB₃⟩, B₃.ix, B₃.iy), none)
      let r1 := stkResDepth1OpenIdx (M_stk := p.Mstk) hMstk1 w reg₁ reg₂ σ₁ σ₃
      |(band3CollinearPairs RB2 w
          (stateLabeledOpenSet st (band3RegionResPts hn p.R0 M_dir hm D₀ reg₁) σ₁)
          (stateLabeledOpenSet st (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) σ₃) : ℝ) -
        (band3CollinearPairs RB2 w
          (band3RegionResPts hn p.R0 M_dir hm D₀ reg₁)
          (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) *
          (band1SigProbStep M_dir n j (band3RegionResCell reg₁) σ₁ * concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₁)) *
          (band1SigProbStep M_dir n j (band3RegionResCell reg₂) σ₃ * concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₂))| ≤
        320001 * stkResFV q n 1 j *
          ((band3CollinearPairs RB2 w
              (band3RegionResPts hn p.R0 M_dir hm D₀ reg₁)
              (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) +
            stkResGeoFloor p.R0 M_dir m D₀ p.Mstk r1) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₁) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₂)) :
    let p := certScheduleBaseActual
    let ε_j : ℝ := stkDepth1EgloConst M_dir q * (Real.log (n : ℝ)) ^ 8 * egloEClock p n j
    |(band3CollinearPairs RB2 w
        (stateLabeledOpenSet st (paperRefinedCellPts hn p.R0 M_dir c₁) σ₁)
        (stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃) σ₃) : ℝ) -
      (band3CollinearPairs RB2 w
        (paperRefinedCellPts hn p.R0 M_dir c₁)
        (microSubCellPts hn p.R0 M_dir hm B₃) : ℝ) *
        (band1SigProbStep M_dir n j c₁ σ₁ * concreteQSlCell hn M_dir RB2 j c₁) *
        (band1SigProbStep M_dir n j B₃.cell σ₃ * concreteQSlCell hn M_dir RB2 j B₃.cell)| ≤
      ε_j * ((band3CollinearPairs RB2 w
          (paperRefinedCellPts hn p.R0 M_dir c₁)
          (microSubCellPts hn p.R0 M_dir hm B₃) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) *
        concreteQSlCell hn M_dir RB2 j c₁ * concreteQSlCell hn M_dir RB2 j B₃.cell := by
  dsimp only [band3RegionResPts, band3RegionPts, band3RegionResCell, band3RegionCell] at hP ⊢
  have hFlEq : stkResGeoFloor certScheduleBaseActual.R0 M_dir m D₀ certScheduleBaseActual.Mstk
      (stkResDepth1OpenIdx (M_stk := certScheduleBaseActual.Mstk) hMstk1 w (Sum.inl ⟨c₁, hc₁⟩, none) (Sum.inr (⟨B₃.cell, hB₃⟩, B₃.ix, B₃.iy), none) σ₁ σ₃) =
      egloScaleB n m * Real.log (n : ℝ) := by unfold stkResGeoFloor; simp [stkResDepth1OpenIdx]
  rw [hFlEq] at hP
  have hRest0 := stkFinal_qprod_nonneg (Nat.cast_nonneg (band3CollinearPairs RB2 w (paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c₁) (microSubCellPts hn certScheduleBaseActual.R0 M_dir hm B₃)))
    (egloScaleB_pos n m).le hLog0 (concreteQSlCell_pos hn M_dir RB2 j c₁).le (concreteQSlCell_pos hn M_dir RB2 j B₃.cell).le
  have hStep := mul_le_mul_of_nonneg_right hC1 hRest0
  refine hP.trans ?_
  simpa only [mul_assoc] using hStep

private lemma stkFinal_hStk2Res_step {n M_dir RB2 m D₀ : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (hMstk1 : 0 < certScheduleBaseActual.Mstk) (q : certScheduleBaseActual.DEMParams)
    {j : ℕ} {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    {c₁ : PaperRefinedCell certScheduleBaseActual.R0} {B₃ : MicroSubCell certScheduleBaseActual.R0 m}
    (hc₁ : c₁ ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir)
    (hB₃ : B₃.cell ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir)
    {w : Fin n × Fin n} {σ₁ σ₃ : Band1StateSig certScheduleBaseActual.R0} {res : Fin D₀ × Fin D₀}
    (hLog0 : 0 ≤ Real.log (n : ℝ))
    (hC1 : 320001 * stkResFV q n 1 j ≤
      stkDepth1EgloConst M_dir q * (Real.log (n : ℝ)) ^ 8 * egloEClock certScheduleBaseActual n j)
    (hP :
      let p := certScheduleBaseActual
      let reg₁ : Band3RegionRes p.R0 M_dir m D₀ := (Sum.inl ⟨c₁, hc₁⟩, none)
      let reg₂ : Band3RegionRes p.R0 M_dir m D₀ := (Sum.inr (⟨B₃.cell, hB₃⟩, B₃.ix, B₃.iy), some res)
      let r1 := stkResDepth1OpenIdx (M_stk := p.Mstk) hMstk1 w reg₁ reg₂ σ₁ σ₃
      |(band3CollinearPairs RB2 w
          (stateLabeledOpenSet st (band3RegionResPts hn p.R0 M_dir hm D₀ reg₁) σ₁)
          (stateLabeledOpenSet st (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) σ₃) : ℝ) -
        (band3CollinearPairs RB2 w
          (band3RegionResPts hn p.R0 M_dir hm D₀ reg₁)
          (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) *
          (band1SigProbStep M_dir n j (band3RegionResCell reg₁) σ₁ * concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₁)) *
          (band1SigProbStep M_dir n j (band3RegionResCell reg₂) σ₃ * concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₂))| ≤
        320001 * stkResFV q n 1 j *
          ((band3CollinearPairs RB2 w
              (band3RegionResPts hn p.R0 M_dir hm D₀ reg₁)
              (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) +
            stkResGeoFloor p.R0 M_dir m D₀ p.Mstk r1) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₁) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₂)) :
    let p := certScheduleBaseActual
    let ε_j : ℝ := stkDepth1EgloConst M_dir q * (Real.log (n : ℝ)) ^ 8 * egloEClock p n j
    |(band3CollinearPairs RB2 w
        (stateLabeledOpenSet st (paperRefinedCellPts hn p.R0 M_dir c₁) σ₁)
        (residueSubFinset D₀ (stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃) σ₃) res) : ℝ) -
      (band3CollinearPairs RB2 w
        (paperRefinedCellPts hn p.R0 M_dir c₁)
        (residueSubFinset D₀ (microSubCellPts hn p.R0 M_dir hm B₃) res) : ℝ) *
        (band1SigProbStep M_dir n j c₁ σ₁ * concreteQSlCell hn M_dir RB2 j c₁) *
        (band1SigProbStep M_dir n j B₃.cell σ₃ * concreteQSlCell hn M_dir RB2 j B₃.cell)| ≤
      ε_j * ((band3CollinearPairs RB2 w
          (paperRefinedCellPts hn p.R0 M_dir c₁)
          (residueSubFinset D₀ (microSubCellPts hn p.R0 M_dir hm B₃) res) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) *
        concreteQSlCell hn M_dir RB2 j c₁ * concreteQSlCell hn M_dir RB2 j B₃.cell := by
  dsimp only [band3RegionResPts, band3RegionPts, band3RegionResCell, band3RegionCell] at hP ⊢
  have hFlEq : stkResGeoFloor certScheduleBaseActual.R0 M_dir m D₀ certScheduleBaseActual.Mstk
      (stkResDepth1OpenIdx (M_stk := certScheduleBaseActual.Mstk) hMstk1 w (Sum.inl ⟨c₁, hc₁⟩, none) (Sum.inr (⟨B₃.cell, hB₃⟩, B₃.ix, B₃.iy), some res) σ₁ σ₃) =
      egloScaleB n m * Real.log (n : ℝ) := by unfold stkResGeoFloor; simp [stkResDepth1OpenIdx]
  rw [hFlEq, stkFinal_res_comm] at hP
  have hRest0 := stkFinal_qprod_nonneg (Nat.cast_nonneg (band3CollinearPairs RB2 w (paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c₁) (residueSubFinset D₀ (microSubCellPts hn certScheduleBaseActual.R0 M_dir hm B₃) res)))
    (egloScaleB_pos n m).le hLog0 (concreteQSlCell_pos hn M_dir RB2 j c₁).le (concreteQSlCell_pos hn M_dir RB2 j B₃.cell).le
  have hStep := mul_le_mul_of_nonneg_right hC1 hRest0
  refine hP.trans ?_
  simpa only [mul_assoc] using hStep

private lemma stkFinal_hStkS3_step {n M_dir RB2 m D₀ : ℕ}
    (hn3 : 3 ≤ n) (hn : 0 < n) (hRB2Pos : 1 ≤ RB2) (hm : 0 < m)
    (hMstk1 : 0 < certScheduleBaseActual.Mstk) (q : certScheduleBaseActual.DEMParams)
    {j : ℕ} {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    {c₁ c₂ : PaperRefinedCell certScheduleBaseActual.R0}
    (hc₁ : c₁ ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir)
    (hc₂ : c₂ ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir)
    {v : Fin n × Fin n} {σ₂ : Band1StateSig certScheduleBaseActual.R0}
    (hnPos : (0 : ℝ) < (n : ℝ)) (hLog0 : 0 ≤ Real.log (n : ℝ)) (hFV0 : 0 ≤ 320001 * stkResFV q n 1 j)
    (hC25 : 25 * (320001 * stkResFV q n 1 j) ≤
      stkDepth1EgloConst M_dir q * (Real.log (n : ℝ)) ^ 8 * egloEClock certScheduleBaseActual n j)
    (hP :
      let p := certScheduleBaseActual
      let reg₂ : Band3RegionRes p.R0 M_dir m D₀ := (Sum.inl ⟨c₂, hc₂⟩, none)
      let r1 := stkResDepth1PlacedIdx (M_stk := p.Mstk) hMstk1 v ⟨c₁, hc₁⟩ reg₂ σ₂
      |(band3CollinearPairs RB2 v
          (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁)
          (stateLabeledOpenSet st (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) σ₂) : ℝ) -
        (concreteRhoCell n j c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 v
          (paperRefinedCellPts hn p.R0 M_dir c₁)
          (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) *
          (band1SigProbStep M_dir n j (band3RegionResCell reg₂) σ₂ * concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₂))| ≤
        320001 * stkResFV q n 1 j *
          (((band3CollinearPairs RB2 v
              (paperRefinedCellPts hn p.R0 M_dir c₁)
              (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) +
            stkResGeoFloor p.R0 M_dir m D₀ p.Mstk r1) / (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₂)) :
    let p := certScheduleBaseActual
    let ε_j : ℝ := stkDepth1EgloConst M_dir q * (Real.log (n : ℝ)) ^ 8 * egloEClock p n j
    |(band3CollinearPairs RB2 v
        (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁)
        (stateLabeledOpenSet st (paperRefinedCellPts hn p.R0 M_dir c₂) σ₂) : ℝ) -
      (concreteRhoCell n j c₁ / (n : ℝ)) *
      (band3CollinearPairs RB2 v
        (paperRefinedCellPts hn p.R0 M_dir c₁)
        (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) *
        (band1SigProbStep M_dir n j c₂ σ₂ * concreteQSlCell hn M_dir RB2 j c₂)| ≤
      ε_j * ((n : ℝ) * Real.log (n : ℝ)) * concreteQSlCell hn M_dir RB2 j c₂ := by
  dsimp only [band3RegionResPts, band3RegionPts, band3RegionResCell, band3RegionCell] at hP ⊢
  have hFlEq : stkResGeoFloor certScheduleBaseActual.R0 M_dir m D₀ certScheduleBaseActual.Mstk
      (stkResDepth1PlacedIdx (M_stk := certScheduleBaseActual.Mstk) hMstk1 v ⟨c₁, hc₁⟩ (Sum.inl ⟨c₂, hc₂⟩, none) σ₂) =
      (n : ℝ) ^ 2 * Real.log (n : ℝ) := by unfold stkResGeoFloor; simp [stkResDepth1PlacedIdx, StkResIdx.pathLen]
  rw [hFlEq] at hP
  have hGeo24 : (band3CollinearPairs RB2 v (paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c₁) (paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c₂) : ℝ) ≤
      24 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by rw [← mul_assoc]; exact band3CollinearPairs_le_24_sq_log hn3 hRB2Pos v _ _
  have hBase := stkFinal_macro_scale hGeo24 hFV0 (mul_nonneg (sq_nonneg _) hLog0) hC25
  have hDiv := div_le_div_of_nonneg_right hBase hnPos.le
  rw [mul_div_assoc, mul_div_assoc, show (n : ℝ) ^ 2 * Real.log (n : ℝ) / (n : ℝ) = (n : ℝ) * Real.log (n : ℝ) by field_simp [hnPos.ne']] at hDiv
  exact hP.trans (mul_le_mul_of_nonneg_right hDiv (Real.exp_pos _).le)

private lemma stkFinal_hStkS2_step {n M_dir RB2 m D₀ : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (hMstk1 : 0 < certScheduleBaseActual.Mstk) (q : certScheduleBaseActual.DEMParams)
    {j : ℕ} {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    {c₁ : PaperRefinedCell certScheduleBaseActual.R0} {B₃ : MicroSubCell certScheduleBaseActual.R0 m}
    (hc₁ : c₁ ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir)
    (hB₃ : B₃.cell ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir)
    {w : Fin n × Fin n} {σ₃ : Band1StateSig certScheduleBaseActual.R0}
    (hnPos : (0 : ℝ) < (n : ℝ)) (hLog0 : 0 ≤ Real.log (n : ℝ))
    (hC1 : 320001 * stkResFV q n 1 j ≤
      stkDepth1EgloConst M_dir q * (Real.log (n : ℝ)) ^ 8 * egloEClock certScheduleBaseActual n j)
    (hP :
      let p := certScheduleBaseActual
      let reg₂ : Band3RegionRes p.R0 M_dir m D₀ := (Sum.inr (⟨B₃.cell, hB₃⟩, B₃.ix, B₃.iy), none)
      let r1 := stkResDepth1PlacedIdx (M_stk := p.Mstk) hMstk1 w ⟨c₁, hc₁⟩ reg₂ σ₃
      |(band3CollinearPairs RB2 w
          (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁)
          (stateLabeledOpenSet st (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) σ₃) : ℝ) -
        (concreteRhoCell n j c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 w
          (paperRefinedCellPts hn p.R0 M_dir c₁)
          (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) *
          (band1SigProbStep M_dir n j (band3RegionResCell reg₂) σ₃ * concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₂))| ≤
        320001 * stkResFV q n 1 j *
          (((band3CollinearPairs RB2 w
              (paperRefinedCellPts hn p.R0 M_dir c₁)
              (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) +
            stkResGeoFloor p.R0 M_dir m D₀ p.Mstk r1) / (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₂)) :
    let p := certScheduleBaseActual
    let ε_j : ℝ := stkDepth1EgloConst M_dir q * (Real.log (n : ℝ)) ^ 8 * egloEClock p n j
    |(band3CollinearPairs RB2 w
        (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁)
        (stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃) σ₃) : ℝ) -
      (concreteRhoCell n j c₁ / (n : ℝ)) *
      (band3CollinearPairs RB2 w
        (paperRefinedCellPts hn p.R0 M_dir c₁)
        (microSubCellPts hn p.R0 M_dir hm B₃) : ℝ) *
        (band1SigProbStep M_dir n j B₃.cell σ₃ * concreteQSlCell hn M_dir RB2 j B₃.cell)| ≤
      ε_j * (((band3CollinearPairs RB2 w
          (paperRefinedCellPts hn p.R0 M_dir c₁)
          (microSubCellPts hn p.R0 M_dir hm B₃) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ)) *
        concreteQSlCell hn M_dir RB2 j B₃.cell := by
  dsimp only [band3RegionResPts, band3RegionPts, band3RegionResCell, band3RegionCell] at hP ⊢
  have hFlEq : stkResGeoFloor certScheduleBaseActual.R0 M_dir m D₀ certScheduleBaseActual.Mstk
      (stkResDepth1PlacedIdx (M_stk := certScheduleBaseActual.Mstk) hMstk1 w ⟨c₁, hc₁⟩ (Sum.inr (⟨B₃.cell, hB₃⟩, B₃.ix, B₃.iy), none) σ₃) =
      egloScaleB n m * Real.log (n : ℝ) := by unfold stkResGeoFloor; simp [stkResDepth1PlacedIdx]
  rw [hFlEq] at hP
  have hRest0 := stkFinal_qdiv_nonneg (Nat.cast_nonneg (band3CollinearPairs RB2 w (paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c₁) (microSubCellPts hn certScheduleBaseActual.R0 M_dir hm B₃)))
    (egloScaleB_pos n m).le hLog0 hnPos.le (concreteQSlCell_pos hn M_dir RB2 j B₃.cell).le
  have hStep := mul_le_mul_of_nonneg_right hC1 hRest0
  refine hP.trans ?_
  simpa only [mul_assoc] using hStep

private lemma stkFinal_hStkS2Res_step {n M_dir RB2 m D₀ : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (hMstk1 : 0 < certScheduleBaseActual.Mstk) (q : certScheduleBaseActual.DEMParams)
    {j : ℕ} {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    {c₁ : PaperRefinedCell certScheduleBaseActual.R0} {B₃ : MicroSubCell certScheduleBaseActual.R0 m}
    (hc₁ : c₁ ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir)
    (hB₃ : B₃.cell ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir)
    {w : Fin n × Fin n} {σ₃ : Band1StateSig certScheduleBaseActual.R0} {res : Fin D₀ × Fin D₀}
    (hnPos : (0 : ℝ) < (n : ℝ)) (hLog0 : 0 ≤ Real.log (n : ℝ))
    (hC1 : 320001 * stkResFV q n 1 j ≤
      stkDepth1EgloConst M_dir q * (Real.log (n : ℝ)) ^ 8 * egloEClock certScheduleBaseActual n j)
    (hP :
      let p := certScheduleBaseActual
      let reg₂ : Band3RegionRes p.R0 M_dir m D₀ := (Sum.inr (⟨B₃.cell, hB₃⟩, B₃.ix, B₃.iy), some res)
      let r1 := stkResDepth1PlacedIdx (M_stk := p.Mstk) hMstk1 w ⟨c₁, hc₁⟩ reg₂ σ₃
      |(band3CollinearPairs RB2 w
          (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁)
          (stateLabeledOpenSet st (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) σ₃) : ℝ) -
        (concreteRhoCell n j c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 w
          (paperRefinedCellPts hn p.R0 M_dir c₁)
          (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) *
          (band1SigProbStep M_dir n j (band3RegionResCell reg₂) σ₃ * concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₂))| ≤
        320001 * stkResFV q n 1 j *
          (((band3CollinearPairs RB2 w
              (paperRefinedCellPts hn p.R0 M_dir c₁)
              (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) +
            stkResGeoFloor p.R0 M_dir m D₀ p.Mstk r1) / (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₂)) :
    let p := certScheduleBaseActual
    let ε_j : ℝ := stkDepth1EgloConst M_dir q * (Real.log (n : ℝ)) ^ 8 * egloEClock p n j
    |(band3CollinearPairs RB2 w
        (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁)
        (residueSubFinset D₀ (stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃) σ₃) res) : ℝ) -
      (concreteRhoCell n j c₁ / (n : ℝ)) *
      (band3CollinearPairs RB2 w
        (paperRefinedCellPts hn p.R0 M_dir c₁)
        (residueSubFinset D₀ (microSubCellPts hn p.R0 M_dir hm B₃) res) : ℝ) *
        (band1SigProbStep M_dir n j B₃.cell σ₃ * concreteQSlCell hn M_dir RB2 j B₃.cell)| ≤
      ε_j * (((band3CollinearPairs RB2 w
          (paperRefinedCellPts hn p.R0 M_dir c₁)
          (residueSubFinset D₀ (microSubCellPts hn p.R0 M_dir hm B₃) res) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ)) *
        concreteQSlCell hn M_dir RB2 j B₃.cell := by
  dsimp only [band3RegionResPts, band3RegionPts, band3RegionResCell, band3RegionCell] at hP ⊢
  have hFlEq : stkResGeoFloor certScheduleBaseActual.R0 M_dir m D₀ certScheduleBaseActual.Mstk
      (stkResDepth1PlacedIdx (M_stk := certScheduleBaseActual.Mstk) hMstk1 w ⟨c₁, hc₁⟩ (Sum.inr (⟨B₃.cell, hB₃⟩, B₃.ix, B₃.iy), some res) σ₃) =
      egloScaleB n m * Real.log (n : ℝ) := by unfold stkResGeoFloor; simp [stkResDepth1PlacedIdx]
  rw [hFlEq, stkFinal_res_comm] at hP
  have hRest0 := stkFinal_qdiv_nonneg (Nat.cast_nonneg (band3CollinearPairs RB2 w (paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c₁) (residueSubFinset D₀ (microSubCellPts hn certScheduleBaseActual.R0 M_dir hm B₃) res)))
    (egloScaleB_pos n m).le hLog0 hnPos.le (concreteQSlCell_pos hn M_dir RB2 j B₃.cell).le
  have hStep := mul_le_mul_of_nonneg_right hC1 hRest0
  refine hP.trans ?_
  simpa only [mul_assoc] using hStep

set_option maxHeartbeats 2600000 in
/-- **MASTER `EgloRSDepth1StkBound` EXPORT (`egloRSDepth1StkBound_of_not_stkFullActual`)**:
    For all `n ≥ N_eglo`, whenever `rStop` covers `ruleStkFullActual`, `ruleGloEgloQ`, and
    `PreExtBoundAt 0`, produces ALL 7 fields of
    `EgloRSDepth1StkBound hn3 M_dir RB2 D₀ (stkDepth1EgloConst M_dir q) 8 rStop`! -/
theorem egloRSDepth1StkBound_of_not_stkFullActual
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {N_qSl : ℕ} (hNqSl3 : 3 ≤ N_qSl)
    (hQSlLive : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let p := certScheduleBaseActual
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c) :
    let p := certScheduleBaseActual
    ∃ N_eglo : ℕ, 100 ≤ N_eglo ∧ ∀ n ≥ N_eglo, ∀ (hn3 : 3 ≤ n),
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      ∀ (D₀ : ℕ) (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
        (∀ k pref, ¬ rStop k pref → ¬ ruleStkFullActual hn M_dir RB2 D₀ q k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) k pref) →
        (∀ k pref, ¬ rStop k pref → PreExtBoundAt hn M_dir RB2 k.1 (pref (Fin.last k.1))) →
        EgloRSDepth1StkBound hn3 M_dir RB2 D₀ (stkDepth1EgloConst M_dir q) 8 rStop := by
  intro p
  obtain ⟨N_ext, _, hExt⟩ := stkTrackAt_and_depth1_of_not_stkFullActual hM hDiv80k hMSize q hQD
  obtain ⟨N_d1, _, hD1⟩ := stkResBarrierExact_depth1_le q hQD hM hDiv80k hMSize
  obtain ⟨N_b3, _, hB3⟩ := band3DelProb_pt_err_of_stkTrackAt q hQD hM hDiv80k hMSize
  obtain ⟨N_core, _, hCoreCal⟩ := exists_N_gloCore_calibration_gen p certScheduleBaseActual_T le_rfl hM hDiv80k hMSize q
  obtain ⟨_, _, N_cal4, _, _, hNcal100, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨N_area_cert, _, hAreaCert⟩ := exists_N_certAreaErrConst hM
  refine ⟨max (max (max 100 N_qSl) (max N_ext N_d1)) (max (max N_b3 N_core) (max N_cal4 N_area_cert)), le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro n hnGe hn3 hn N RB2 D₀ rStop hCovStk hCovQ hCovPre
  have hLeft := max_le_iff.mp (max_le_iff.mp hnGe).1
  have hRight := max_le_iff.mp (max_le_iff.mp hnGe).2
  have hnQSl : N_qSl ≤ n := (max_le_iff.mp hLeft.1).2
  have hnExt : N_ext ≤ n := (max_le_iff.mp hLeft.2).1
  have hnD1 : N_d1 ≤ n := (max_le_iff.mp hLeft.2).2
  have hnB3 : N_b3 ≤ n := (max_le_iff.mp hRight.1).1
  have hnCore : N_core ≤ n := (max_le_iff.mp hRight.1).2
  have hnCal4 : N_cal4 ≤ n := (max_le_iff.mp hRight.2).1
  have hnAreaCert : N_area_cert ≤ n := (max_le_iff.mp hRight.2).2
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLog0 := le_trans (by norm_num : (0 : ℝ) ≤ 1) hLogGe1
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 3) hn3
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one hn3
  have hL15Le8 : (egloL n) ^ 15 ≤ (Real.log (n : ℝ)) ^ 8 := by
    calc (egloL n) ^ 15 ≤ (egloL n) ^ 16 := pow_le_pow_right₀ hLGe1 (by decide)
      _ = ((egloL n) ^ 2) ^ 8 := by rw [← pow_mul]
      _ = (Real.log (n : ℝ)) ^ 8 := by rw [egloL_sq_eq_log hn]
  have hFV1Le : ∀ j : ℕ, stkResFV q n 1 j ≤ (q.Bstk : ℝ) ^ (p.Mstk - 1) * (Real.log (n : ℝ)) ^ 8 * egloEClock p n j := fun j => by
    unfold stkResFV stkCV
    have hB0 : 0 ≤ (q.Bstk : ℝ) ^ (p.Mstk - 1) := pow_nonneg q.Bstk_pos.le _
    have hE0 := (egloEClock_pos p n j).le
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL15Le8 hB0) hE0
    exact h1.trans_eq (congrArg (fun a => a * egloEClock p n j) (mul_comm _ _))
  rcases hCoreCal n hnCore hn with ⟨hScaleSum, _, _⟩
  rcases hCal4 n hnCal4 hn with ⟨hR0RB2, hRB2Pos, _⟩
  have hCover : ∀ u : Fin n × Fin n, paperRefinedCellOfPt hn p.R0 M_dir u ∈ paperRefinedCellFinset p.R0 M_dir :=
    fun u => paperRefinedCellOfPt_mem_finset hn p.R0 M_dir u
  have hAreaAcc : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
      0 < polyArea p.R0 M_dir c ∧
      |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) - 1| ≤
        certAreaErrConst M_dir / (n : ℝ) := hAreaCert n hnAreaCert hn
  have hQSlLo : ∀ j ≤ N, ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
      j ≤ paperRefinedCellExitTick n p.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 j c := fun j hjN c hcL hjEx => by
    have h1 := hQSlLive n hnQSl hn c hcL j hjN hjEx
    have hEq : (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) =
        Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) := by
      rw [Real.rpow_def_of_pos hnPos]; congr 1; ring
    rw [hEq]; exact h1
  let m := egloMicroGridM p n
  have hm : 0 < m := egloMicroGridM_pos p n
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1

  have hMstk1 : 0 < p.Mstk := Nat.lt_of_lt_of_le (by decide : 0 < 20) p.Mstk_ge_20
  -- Helper extracting `FullBand1Invariant`, `StateInvariant`, `Disjoint`, `StkTrackAt`, and `¬ ruleGloEgloQ` at `j < prefixStop rStop ω`:
  have hAtJ : ∀ (j : ℕ) (hj : j < N) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
      j < prefixStop rStop ω →
      let jFin : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      let st := ω jFin
      FullBand1Invariant spec st ∧ StateInvariant j st.toProcessState ∧ Disjoint st.openSet st.placed ∧
      ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) jFin (pathPrefix ω jFin) ∧
      StkTrackAt q hn M_dir RB2 m D₀ hm j st := fun j hj ω hjStop => by
    let jFin : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
    have hNSAll : ∀ t : Fin (N + 1), (ht : t ≤ jFin) →
        ¬ rStop t (fun i => pathPrefix ω jFin ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp ht))⟩) :=
      fun t ht => by
        have hEq : (fun i : Fin (t.1 + 1) => pathPrefix ω jFin ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp ht))⟩) =
            pathPrefix ω t := by funext i; rfl
        rw [hEq]; exact not_rule_of_lt_prefixStop rStop ω hjStop t (Fin.le_iff_val_le_val.mp ht)
    have hPre0 : PreExtBoundAt hn M_dir RB2 0 (pathPrefix ω jFin 0) :=
      hCovPre ⟨0, Nat.zero_lt_succ N⟩ (pathPrefix ω ⟨0, Nat.zero_lt_succ N⟩)
        (not_rule_of_lt_prefixStop rStop ω hjStop ⟨0, Nat.zero_lt_succ N⟩ (Nat.zero_le _))
    rcases hExt n hnExt hn D₀ jFin (pathPrefix ω jFin) hPre0 (fun c hcL hEx => hQSlLo 0 (Nat.zero_le N) c hcL hEx)
        (fun t ht => hCovStk t (pathPrefix ω t) (hNSAll t ht)) with ⟨hPosJ, hTrackAll, _, _, _⟩
    rcases prefixFiberProb_pos_invariants hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 le_rfl hPosJ with
      ⟨_, hInvSt, hDisj, hInv1, _⟩
    exact ⟨hInv1, hInvSt, hDisj, hCovQ jFin (pathPrefix ω jFin) (hNSAll jFin le_rfl), hTrackAll j le_rfl⟩
  -- Helper extracting the depth-1 open/placed tracking inequality from `StkTrackAt` + `stkResBarrierExact_depth1_le`:
  have hOpenPair := stkFinal_open_pair (N := N) (M_dir := M_dir) (D₀ := D₀) q hn hm hR0RB2 hMstk1
    (fun j => hD1 n hnD1 hn RB2 m D₀ j hm)
  have hPlacedPair := stkFinal_placed_pair (N := N) (M_dir := M_dir) (D₀ := D₀) q hn hm hR0RB2 hMstk1
    (fun j => hD1 n hnD1 hn RB2 m D₀ j hm)
  let C3 : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 2 * (2 : ℝ) ^ Fintype.card (PaperBand1DirIdx p.R0) *
      (2 * p.uMax / (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)) * 320001 * 25 + 2
  have hBp : 0 ≤ (q.Bstk : ℝ) ^ (p.Mstk - 1) := pow_nonneg q.Bstk_pos.le _
  have hLp : 0 ≤ (Real.log (n : ℝ)) ^ 8 := pow_nonneg hLog0 _
  have hC30 : 0 ≤ C3 := by
    have hu := le_trans (by norm_num : (0 : ℝ) ≤ 1) p.huMax_ge1
    have hd : 0 < certEpsDir := by unfold certEpsDir; norm_num
    dsimp only [C3]
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))
      (div_nonneg (mul_nonneg (by norm_num) hu)
        (pow_nonneg (mul_nonneg (by norm_num) hd.le) _))) (by norm_num)) (by norm_num)) (by norm_num)
  have hConstB3 : ∀ j : ℕ,
      let D := Fintype.card (PaperBand1DirIdx p.R0)
      let K_ref : ℕ := (paperRefinedCellFinset p.R0 M_dir).card
      let c_beta : ℝ := (0.225 * certEpsDir) ^ D
      let C_B3 : ℝ := (K_ref : ℝ) ^ 2 * (2 : ℝ) ^ D * (2 * p.uMax / c_beta) * 320001 * 25 + 2
      C_B3 * stkResFV q n 1 j * (Real.log (n : ℝ) / (n : ℝ)) ≤
        stkDepth1EgloConst M_dir q * (Real.log (n : ℝ)) ^ 8 * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j := fun j => by
    have h12 := stkFinal_const_mul hC30 (le_max_left C3 (25 * 320001)) hBp hLp
      (egloEClock_pos p n j).le (hFV1Le j)
    have h3 := mul_le_mul_of_nonneg_right h12 (div_nonneg hLog0 hnPos.le)
    exact h3.trans_eq (mul_right_comm _ _ _)
  have hConst320k : ∀ j : ℕ, 320001 * stkResFV q n 1 j ≤ stkDepth1EgloConst M_dir q * (Real.log (n : ℝ)) ^ 8 * egloEClock p n j ∧
      25 * (320001 * stkResFV q n 1 j) ≤ stkDepth1EgloConst M_dir q * (Real.log (n : ℝ)) ^ 8 * egloEClock p n j := fun j => by
    have h25 : 25 * (320001 * stkResFV q n 1 j) ≤ stkDepth1EgloConst M_dir q * (Real.log (n : ℝ)) ^ 8 * egloEClock p n j := by
      rw [← mul_assoc]
      exact stkFinal_const_mul (by norm_num) (le_max_right C3 (25 * 320001)) hBp hLp
        (egloEClock_pos p n j).le (hFV1Le j)
    have hFV0 : 0 ≤ 320001 * stkResFV q n 1 j :=
      mul_nonneg (by norm_num) (mul_nonneg (stkCV_pos q hn2 1).le (egloEClock_pos p n j).le)
    exact ⟨(le_mul_of_one_le_left hFV0 (by norm_num : (1 : ℝ) ≤ 25)).trans h25, h25⟩
  -- Assemble all 7 fields of `EgloRSDepth1StkBound`:
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `hB3Pt`:
    intro j hj ω hjStop
    dsimp only
    intro u hu
    rcases hAtJ j hj ω hjStop with ⟨hInv1, hInvSt, _, hNotQ, hTrack⟩
    have hPt := hB3 n hnB3 hn RB2 m D₀ hR0RB2 hRB2Pos hm hCover hAreaAcc hScaleSum hQSlLo
      ⟨j, Nat.lt_succ_of_le hj.le⟩ hj (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩) hInv1 hInvSt hNotQ hTrack u hu
    exact le_trans hPt (hConstB3 j)
  · -- 2. `hStk3`:
    intro j hj ω hjStop
    dsimp only
    intro c₁ c₂ hc₁ hc₂ hL1 hL2 hE1 hE2 v hv σ₁ σ₂
    rcases hAtJ j hj ω hjStop with ⟨_, _, hDisj, _, hTrack⟩
    have hFV0 : 0 ≤ 320001 * stkResFV q n 1 j := mul_nonneg (by norm_num) (mul_nonneg (stkCV_pos q hn2 1).le (egloEClock_pos p n j).le)
    exact stkFinal_hStk3_step hn3 hn hRB2Pos hm hMstk1 q hc₁ hc₂ hLog0 hFV0 (hConst320k j).2
      (hOpenPair j hj _ hDisj hTrack v hv (Sum.inl ⟨c₁, hc₁⟩, none) (Sum.inl ⟨c₂, hc₂⟩, none) hL1 hE1 hL2 hE2 σ₁ σ₂)
  · -- 3. `hStk2`:
    intro j hj ω hjStop
    dsimp only
    intro c₁ B₃ hc₁ hB₃ hL1 hL2 hE1 hE2 w hw σ₁ σ₃
    rcases hAtJ j hj ω hjStop with ⟨_, _, hDisj, _, hTrack⟩
    exact stkFinal_hStk2_step hn hm hMstk1 q hc₁ hB₃ hLog0 (hConst320k j).1
      (hOpenPair j hj _ hDisj hTrack w hw (Sum.inl ⟨c₁, hc₁⟩, none) (Sum.inr (⟨B₃.cell, hB₃⟩, B₃.ix, B₃.iy), none) hL1 hE1 hL2 hE2 σ₁ σ₃)
  · -- 4. `hStk2Res`:
    intro j hj ω hjStop
    dsimp only
    intro c₁ B₃ hc₁ hB₃ hL1 hL2 hE1 hE2 w hw σ₁ σ₃ res
    rcases hAtJ j hj ω hjStop with ⟨_, _, hDisj, _, hTrack⟩
    exact stkFinal_hStk2Res_step hn hm hMstk1 q hc₁ hB₃ hLog0 (hConst320k j).1
      (hOpenPair j hj _ hDisj hTrack w hw (Sum.inl ⟨c₁, hc₁⟩, none) (Sum.inr (⟨B₃.cell, hB₃⟩, B₃.ix, B₃.iy), some res) hL1 hE1 hL2 hE2 σ₁ σ₃)
  · -- 5. `hStkS3`:
    intro j hj ω hjStop
    dsimp only
    intro c₁ c₂ hc₁ hc₂ hL2 hE2 v hv σ₂
    rcases hAtJ j hj ω hjStop with ⟨_, _, hDisj, _, hTrack⟩
    have hFV0 : 0 ≤ 320001 * stkResFV q n 1 j := mul_nonneg (by norm_num) (mul_nonneg (stkCV_pos q hn2 1).le (egloEClock_pos p n j).le)
    exact stkFinal_hStkS3_step hn3 hn hRB2Pos hm hMstk1 q hc₁ hc₂ hnPos hLog0 hFV0 (hConst320k j).2
      (hPlacedPair j hj _ hDisj hTrack v hv c₁ hc₁ (Sum.inl ⟨c₂, hc₂⟩, none) hL2 hE2 σ₂)
  · -- 6. `hStkS2`:
    intro j hj ω hjStop
    dsimp only
    intro c₁ B₃ hc₁ hB₃ hL2 hE2 w hw σ₃
    rcases hAtJ j hj ω hjStop with ⟨_, _, hDisj, _, hTrack⟩
    exact stkFinal_hStkS2_step hn hm hMstk1 q hc₁ hB₃ hnPos hLog0 (hConst320k j).1
      (hPlacedPair j hj _ hDisj hTrack w hw c₁ hc₁ (Sum.inr (⟨B₃.cell, hB₃⟩, B₃.ix, B₃.iy), none) hL2 hE2 σ₃)
  · -- 7. `hStkS2Res`:
    intro j hj ω hjStop
    dsimp only
    intro c₁ B₃ hc₁ hB₃ hL2 hE2 w hw σ₃ res
    rcases hAtJ j hj ω hjStop with ⟨_, _, hDisj, _, hTrack⟩
    exact stkFinal_hStkS2Res_step hn hm hMstk1 q hc₁ hB₃ hnPos hLog0 (hConst320k j).1
      (hPlacedPair j hj _ hDisj hTrack w hw c₁ hc₁ (Sum.inr (⟨B₃.cell, hB₃⟩, B₃.ix, B₃.iy), some res) hL2 hE2 σ₃)

/-- **MASTER `EgloQHatCharEnergyBound` EXPORT (`egloQHatCharEnergyBound_of_not_stkFullActual`)**:
    1-line wrapper exporting `EgloQHatCharEnergyBound` directly from `¬ ruleStkFullActual`! -/
theorem egloQHatCharEnergyBound_of_not_stkFullActual
    {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 D₀ : ℕ)
    (q : certScheduleBaseActual.DEMParams)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))))
    (hCovStk : ∀ k pref, ¬ rStop k pref → ¬ ruleStkFullActual (by omega : 0 < n) M_dir RB2 D₀ q k pref) :
    EgloQHatCharEnergyBound hn3 M_dir RB2 D₀ q
      charEnergyCM (charEnergyCfl M_dir) (charEnergyCrho M_dir) rStop :=
  egloQHatCharEnergyBound_of_not_ruleStkCharIntFrozen hn3 M_dir RB2 D₀ q rStop
    (fun k pref hNS hCh => hCovStk k pref hNS (Or.inr (Or.inr (Or.inl hCh))))

end NoThreeInLine.Closure
