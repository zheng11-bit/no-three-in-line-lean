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
import NoThreeInLine.Closure.ConcreteStkSupport

namespace NoThreeInLine.Closure

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

/-! ### 1. Prefix-Centered Retirement-Guarded Active-Window `SeqGrid` Engine -/

/-- Retirement-guarded frozen-window failure rule with an `F_{k₀ r}`-measurable center `v_ref r pref₀`:
    fires at `k = k₁ r` iff `r` is NOT retired at `pref (Fin.last k.1)` and
    `tol r < |V_pref r (hk ▸ pref) - v_ref r (restrict pref to k₀ r)|`! -/
def ruleFrozenWindowActivePrefRef {S ι : Type*} {N : ℕ}
    (k₀ k₁ : ι → Fin (N + 1)) (hkLt : ∀ r, k₀ r < k₁ r)
    (isRetired : ι → S → Prop)
    (V_pref : (r : ι) → (Fin ((k₁ r).1 + 1) → S) → ℝ)
    (v_ref : (r : ι) → (Fin ((k₀ r).1 + 1) → S) → ℝ)
    (tol : ι → ℝ) : FailureRule S N :=
  fun k pref => ∃ r : ι, ∃ hk : k = k₁ r,
    ¬ isRetired r (pref (Fin.last k.1)) ∧
    tol r < |V_pref r (hk ▸ pref) -
      v_ref r (fun i => pref ⟨i.1, Nat.lt_succ_of_le
        (le_trans (Nat.le_of_lt_succ i.2) (hk ▸ (Fin.lt_iff_val_lt_val.mp (hkLt r)).le))⟩)|

/-! ### 2. `StkResDevWinIdx`, Exact `F_{k₀}`-Measurable Window Centers, Rules & Regime Data -/

/-- Exact eligibility predicate for `stkResDev` activation-window checks (includes `G(r) = ∅`
    whenever `G(r⁻) ≠ ∅`, while excluding non-live or Phase-1-inconsistent placed cells where
    both `stkResRawCount` and `stkResTV` vanish identically!). -/
def StkResDevEligible {n M_dir m_micro D₀ : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk) : Prop :=
  IsGoodStkIdx r ∧
  1 ≤ r.template.nonRootPlacedSlots.card + r.template.nonRootState1Count ∧
  (∀ i ∈ r.template.nonRootPlacedSlots,
    paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
    ∀ j₁ : Fin 10000,
      (band3RegionResCell (r.template.region i)).phase1Slice = some j₁ →
      (band3RegionResCell (r.template.region i)).coarseCell.2.1 < 150)

/-- Window index type for `ruleStkResRawWinActual`: all `StkResDevEligible` `(r, k)` with
    `stkResK0 r < k ≤ stkResKAct q r`. -/
abbrev StkResDevWinIdx (n M_dir m_micro D₀ : ℕ) (q : certScheduleBaseActual.DEMParams) :=
  { rk : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk ×
      Fin (Nat.floor (certMass * (n : ℝ)) + 1) //
    StkResDevEligible rk.1 ∧
    stkResK0 rk.1 < rk.2.1 ∧
    rk.2.1 ≤ stkResKAct (N := Nat.floor (certMass * (n : ℝ))) q rk.1 }

/-- Subtype of `StkResDevWinIdx` with depth `≥ 2` (`1 ≤ r.len.1`) for `ruleStkResTVWinActual`. -/
abbrev StkResTVWinIdx (n M_dir m_micro D₀ : ℕ) (q : certScheduleBaseActual.DEMParams) :=
  { rk : StkResDevWinIdx n M_dir m_micro D₀ q // 1 ≤ rk.1.1.len.1 }

noncomputable def stkResDevWinK0 {n M_dir m_micro D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    (rk : StkResDevWinIdx n M_dir m_micro D₀ q) : Fin (Nat.floor (certMass * (n : ℝ)) + 1) :=
  ⟨stkResK0 rk.1.1, Nat.lt_succ_of_le (le_trans rk.2.2.1.le (Nat.le_of_lt_succ rk.1.2.2))⟩

def stkResDevWinK1 {n M_dir m_micro D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    (rk : StkResDevWinIdx n M_dir m_micro D₀ q) : Fin (Nat.floor (certMass * (n : ℝ)) + 1) :=
  rk.1.2

lemma stkResDevWinK0_lt_k1 {n M_dir m_micro D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    (rk : StkResDevWinIdx n M_dir m_micro D₀ q) :
    stkResDevWinK0 rk < stkResDevWinK1 rk :=
  Fin.lt_def.mpr rk.2.2.1

def stkResDevWinRetired {n M_dir m_micro D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    (rk : StkResDevWinIdx n M_dir m_micro D₀ q)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : Prop :=
  stkResRetired rk.1.1 rk.1.2.1 st

/-- Placed-slot subsets `P_old` (`entryTick < k₀`) and `P_new` (`entryTick = k₀`) of `r` relative to `k₀`. -/
noncomputable def stkResPOld {n M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k₀ : ℕ) :
    Finset (Fin r.pathLen) :=
  Finset.univ.filter fun j =>
    r.template.midPlaced j = true ∧
    paperRefinedCellEntryTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀

noncomputable def stkResPNew {n M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k₀ : ℕ) :
    Finset (Fin r.pathLen) :=
  Finset.univ.filter fun j =>
    r.template.midPlaced j = true ∧ j ∉ stkResPOld r k₀

/-- Parent index `rPar τ` obtained by unplacing every `j ∈ stkResPNew r k₀` with Band-1 signature `τ j`. -/
noncomputable def stkResParentIdx {n M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k₀ : ℕ)
    (τ : {j : Fin r.pathLen // j ∈ stkResPNew r k₀} → Band1StateSig certScheduleBaseActual.R0) :
    StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk :=
  { root := r.root, len := r.len
    template :=
      { midPlaced := fun j => decide (j ∈ stkResPOld r k₀)
        region := r.template.region
        sig := fun i =>
          if h : ∃ j : {j : Fin r.pathLen // j ∈ stkResPNew r k₀}, i = midSlot j.1 then
            τ (Classical.choose h)
          else r.template.sig i } }

lemma stkResParentIdx_isGood {n M_dir m_micro D₀ M_stk : ℕ}
    {r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk} (hGood : IsGoodStkIdx r)
    (k₀ : ℕ) (τ : {j : Fin r.pathLen // j ∈ stkResPNew r k₀} → Band1StateSig certScheduleBaseActual.R0) :
    IsGoodStkIdx (stkResParentIdx r k₀ τ) := by
  refine ⟨hGood.1, fun hPl => ?_⟩
  have hMem : (⟨0, Nat.zero_lt_succ _⟩ : Fin r.pathLen) ∈ stkResPOld r k₀ := by
    simpa [stkResParentIdx] using hPl
  exact hGood.2 (Finset.mem_filter.mp hMem).2.1

/-- Exact deterministic ideal per-slot placement factor at `(k₀, k)` for `j ∈ stkResPNew r k₀`. -/
noncomputable def stkResIdealFac {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (k₀ k : ℕ) (j : Fin r.pathLen) : ℝ :=
  let c := band3RegionResCell (r.template.region (midSlot j))
  (concreteRhoCell n k c / (n : ℝ)) /
    ((∏ d : PaperBand1DirIdx certScheduleBaseActual.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) *
      concreteQSlCell hn M_dir RB2 k₀ c)

/-- Exact `F_{k₀}`-measurable raw-count window center `C_raw(r, k, st₀)`:
    equals `stkResVRef r k` at `k₀ = 0`, and `(∑_τ V_{k₀}(rPar τ)) * ∏_{P_new} idealFac` at `k₀ > 0`! -/
noncomputable def stkResRawWinCenter {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ)
    (st₀ : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : ℝ :=
  let k₀ := stkResK0 r
  if k₀ = 0 then
    stkResVRef hn M_dir RB2 hm D₀ M_stk r k
  else
    (∑ τ : ({j : Fin r.pathLen // j ∈ stkResPNew r k₀} → Band1StateSig certScheduleBaseActual.R0),
      stkResRawCount hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk (stkResParentIdx r k₀ τ) st₀) *
    (∏ j ∈ stkResPNew r k₀, stkResIdealFac hn M_dir RB2 r k₀ k j)

/-- Exact `F_{k₀}`-measurable tracking-center window center `C_TV(r, k, st₀)`:
    equals `stkResVRef r k` at `k₀ = 0` or `r.len.1 = 0`, and
    `(∑_{τ⁻} ∑_{f⁻ ∈ V_{k₀}(r⁻_par τ⁻)} V_ref(U(f⁻), k)) * ∏_{P_new⁻} idealFac` at `k₀ > 0`, `1 ≤ r.len.1`! -/
noncomputable def stkResTVWinCenter {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ)
    (st₀ : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : ℝ :=
  let k₀ := stkResK0 r
  if k₀ = 0 then
    stkResVRef hn M_dir RB2 hm D₀ M_stk r k
  else if hLen : 1 ≤ r.len.1 then
    let r_pre := stkResPrefix r hLen
    (∑ τ_pre : ({j : Fin r_pre.pathLen // j ∈ stkResPNew r_pre k₀} → Band1StateSig certScheduleBaseActual.R0),
      ∑ f_pre ∈ stkResValidSet hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk (stkResParentIdx r_pre k₀ τ_pre) st₀,
        stkResVRef hn M_dir RB2 hm D₀ M_stk
          (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) k) *
    (∏ j ∈ stkResPNew r_pre k₀, stkResIdealFac hn M_dir RB2 r_pre k₀ k j)
  else
    stkResVRef hn M_dir RB2 hm D₀ M_stk r k

noncomputable def stkResDevWinTol {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) (q : certScheduleBaseActual.DEMParams)
    (rk : StkResDevWinIdx n M_dir m_micro D₀ q) : ℝ :=
  (1 / 4 : ℝ) * stkResGVVScaleFull q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk rk.1.1 rk.1.2.1

/-- Prefix-centered raw-count window rule `ruleStkResRawWinActual`: checks
    `|stkResRawCount r st_k - stkResRawWinCenter r k st₀| ≤ (1/4) * stkResGVVScaleFull q r k`. -/
noncomputable def ruleStkResRawWinActual {n : ℕ} (hn : 0 < n) (M_dir RB2 m_micro D₀ : ℕ)
    (hm : 0 < m_micro) (q : certScheduleBaseActual.DEMParams) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))) :=
  ruleFrozenWindowActivePrefRef
    (stkResDevWinK0 (n := n) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (q := q))
    (stkResDevWinK1 (n := n) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (q := q))
    (stkResDevWinK0_lt_k1 (n := n) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (q := q))
    stkResDevWinRetired
    (fun rk pref =>
      stkResRawCount hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        rk.1.1 (pref (Fin.last rk.1.2.1)))
    (fun rk pref₀ =>
      stkResRawWinCenter hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        rk.1.1 rk.1.2.1 (pref₀ (Fin.last (stkResDevWinK0 rk).1)))
    (stkResDevWinTol hn M_dir RB2 hm D₀ q)

/-- Prefix-centered `stkResTV` window rule `ruleStkResTVWinActual` (for depth `≥ 2`): checks
    `|stkResTV r k st_k - stkResTVWinCenter r k st₀| ≤ (1/4) * stkResGVVScaleFull q r k`. -/
noncomputable def ruleStkResTVWinActual {n : ℕ} (hn : 0 < n) (M_dir RB2 m_micro D₀ : ℕ)
    (hm : 0 < m_micro) (q : certScheduleBaseActual.DEMParams) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))) :=
  ruleFrozenWindowActivePrefRef
    (fun rk : StkResTVWinIdx n M_dir m_micro D₀ q => stkResDevWinK0 rk.1)
    (fun rk : StkResTVWinIdx n M_dir m_micro D₀ q => stkResDevWinK1 rk.1)
    (fun rk : StkResTVWinIdx n M_dir m_micro D₀ q => stkResDevWinK0_lt_k1 rk.1)
    (fun rk => stkResDevWinRetired rk.1)
    (fun rk pref =>
      stkResTV hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        rk.1.1.1 rk.1.1.2.1 (pref (Fin.last rk.1.1.2.1)))
    (fun rk pref₀ =>
      stkResTVWinCenter hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        rk.1.1.1 rk.1.1.2.1 (pref₀ (Fin.last (stkResDevWinK0 rk.1).1)))
    (fun rk => stkResDevWinTol hn M_dir RB2 hm D₀ q rk.1)

/-- Combined `stkResDev` activation-window failure rule `ruleStkResDevWinActual`. -/
noncomputable def ruleStkResDevWinActual {n : ℕ} (hn : 0 < n) (M_dir RB2 m_micro D₀ : ℕ)
    (hm : 0 < m_micro) (q : certScheduleBaseActual.DEMParams) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))) :=
  orFailureRule
    (ruleStkResRawWinActual hn M_dir RB2 m_micro D₀ hm q)
    (ruleStkResTVWinActual hn M_dir RB2 m_micro D₀ hm q)

/-- Exact `O(n^4)` cardinality bound for `StkResDevWinIdx` and `StkResTVWinIdx`. -/
theorem card_stkResDevWinIdx_le (M_dir D₀ : ℕ) (q : certScheduleBaseActual.DEMParams) :
    let p := certScheduleBaseActual
    let C_win : ℝ := 3 * (p.Mstk : ℝ) *
      ((2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
        (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1)) *
      (5 : ℝ) ^ (2 * p.Mstk + 1)
    ∀ {n : ℕ} (hn3 : 3 ≤ n),
      let m_micro := egloMicroGridM p n
      (Fintype.card (StkResDevWinIdx n M_dir m_micro D₀ q) : ℝ) ≤ C_win * (n : ℝ) ^ 4 ∧
      (Fintype.card (StkResTVWinIdx n M_dir m_micro D₀ q) : ℝ) ≤ C_win * (n : ℝ) ^ 4 := by
  intro p C_win n hn3 m_micro
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hSub : Fintype.card (StkResDevWinIdx n M_dir m_micro D₀ q) ≤
      Fintype.card (StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk) * (Nat.floor (certMass * (n : ℝ)) + 1) := by
    calc _ ≤ Fintype.card (StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk × Fin (Nat.floor (certMass * (n : ℝ)) + 1)) :=
            Fintype.card_subtype_le _
      _ = _ := by rw [Fintype.card_prod, Fintype.card_fin]
  have hNLe : ((Nat.floor (certMass * (n : ℝ)) + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
    push_cast
    have h1 : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have h2 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith
  have hMicroLe : (m_micro : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 3) := Real.one_le_rpow hn1 (by have := p.eta1_pos; positivity)
    have hC := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 3) by positivity)).le
    unfold m_micro egloMicroGridM
    by_cases hM : 1 ≤ Nat.ceil ((n : ℝ) ^ (p.eta1 / 3))
    · rw [max_eq_right hM]; linarith
    · rw [max_eq_left (by omega)]; push_cast; linarith
  have hPowMicro : ((1 + m_micro ^ 2 : ℕ) : ℝ) ^ (2 * p.Mstk + 1) ≤ (5 : ℝ) ^ (2 * p.Mstk + 1) * (n : ℝ) := by
    have hOneM : (1 : ℝ) + (m_micro : ℝ) ^ 2 ≤ 5 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := by
      have hSq : (m_micro : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hMicroLe 2
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (p.eta1 / 3)) 2, ← Real.rpow_mul hnPos.le,
            show p.eta1 / 3 * (2 : ℕ) = (2 / 3 : ℝ) * p.eta1 by push_cast; ring] at h1
        linarith
      have hGe1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := Real.one_le_rpow hn1 (by have := p.eta1_pos; positivity)
      linarith
    have hExpLe1 : ((2 / 3 : ℝ) * p.eta1) * ((2 * p.Mstk + 1 : ℕ) : ℝ) ≤ 1 := by
      have hC3 := p.C3_mul_Vmax_sq_mul_eta1_le
      have hC3Ge := p.C3_ge_400
      have hEps1 := p.heps0_lt1
      have hVGe : ((2 * p.Mstk + 1 : ℕ) : ℝ) ≤ (p.Vmax : ℝ) ^ 2 := by
        have h1 : 2 * p.Mstk + 1 ≤ p.Vmax := by unfold ScheduleBase.Vmax; omega
        have h2 : (1 : ℝ) ≤ (p.Vmax : ℝ) := by exact_mod_cast (by have := p.Vmax_ge_86; omega : 1 ≤ p.Vmax)
        have h3 : ((2 * p.Mstk + 1 : ℕ) : ℝ) ≤ (p.Vmax : ℝ) := by exact_mod_cast h1
        nlinarith
      have h400 : 400 * ((p.Vmax : ℝ) ^ 2 * p.eta1) ≤ 0.01 * p.eps0 := by
        have := mul_le_mul_of_nonneg_right hC3Ge (mul_nonneg (sq_nonneg (p.Vmax : ℝ)) p.eta1_pos.le)
        linarith
      have hM := mul_le_mul_of_nonneg_right hVGe p.eta1_pos.le
      nlinarith [p.eta1_pos]
    calc ((1 + m_micro ^ 2 : ℕ) : ℝ) ^ (2 * p.Mstk + 1)
        = (1 + (m_micro : ℝ) ^ 2) ^ (2 * p.Mstk + 1) := by push_cast; rfl
      _ ≤ (5 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) ^ (2 * p.Mstk + 1) := pow_le_pow_left₀ (by positivity) hOneM _
      _ = (5 : ℝ) ^ (2 * p.Mstk + 1) * (n : ℝ) ^ (((2 / 3 : ℝ) * p.eta1) * ((2 * p.Mstk + 1 : ℕ) : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) (2 * p.Mstk + 1), ← Real.rpow_mul hnPos.le]
      _ ≤ (5 : ℝ) ^ (2 * p.Mstk + 1) * (n : ℝ) ^ (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hExpLe1) (by positivity)
      _ = (5 : ℝ) ^ (2 * p.Mstk + 1) * (n : ℝ) := by rw [Real.rpow_one]
  have hIdxR : (Fintype.card (StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk) : ℝ) ≤
      (n : ℝ) ^ 2 * (p.Mstk : ℝ) *
        ((2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
          (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1)) *
        ((1 + m_micro ^ 2 : ℕ) : ℝ) ^ (2 * p.Mstk + 1) := by exact_mod_cast card_stkResIdx_le n p.R0 M_dir m_micro D₀ p.Mstk
  have hDev : (Fintype.card (StkResDevWinIdx n M_dir m_micro D₀ q) : ℝ) ≤ C_win * (n : ℝ) ^ 4 := by
    calc (Fintype.card (StkResDevWinIdx n M_dir m_micro D₀ q) : ℝ)
        ≤ (Fintype.card (StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk) : ℝ) * ((Nat.floor (certMass * (n : ℝ)) + 1 : ℕ) : ℝ) := by
          exact_mod_cast hSub
      _ ≤ ((n : ℝ) ^ 2 * (p.Mstk : ℝ) *
            ((2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
              (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1)) *
            ((5 : ℝ) ^ (2 * p.Mstk + 1) * (n : ℝ))) * (3 * (n : ℝ)) :=
          mul_le_mul (le_trans hIdxR (mul_le_mul_of_nonneg_left hPowMicro (by positivity))) hNLe (Nat.cast_nonneg _) (by positivity)
      _ = C_win * (n : ℝ) ^ 4 := by dsimp only [C_win]; ring
  exact ⟨hDev, le_trans (by exact_mod_cast Fintype.card_subtype_le _) hDev⟩

/-- Exact twin of `stkRes_window_regime_data` under `StkResDevEligible` (handles `G(r) = ∅` cleanly!). -/
theorem stkRes_devWindow_regime_data
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D) :
    let p := certScheduleBaseActual
    let c_step_g : ℝ := (2 * Real.exp q.K1) ^ (-(q.Mfac : ℤ))
    let C_rat : ℝ := max 1 (certMaxStageRate / certBeta1LoConst)
    let c_cube : ℝ := 1 / (64 * C_rat * (C_rat * Real.exp q.K1) ^ (2 * q.Mfac))
    let C_eq : ℝ := 4 * (2 * Real.exp q.K1) ^ q.Mfac
    ∃ N_reg : ℕ, 8 ≤ N_reg ∧ ∀ n ≥ N_reg, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_hi : ℕ := Nat.floor ((n : ℝ) ^ (1 - p.eta1 / (16 * (q.Mfac : ℝ))))
      let B_inv : ℝ := (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)
      ∀ {RB2 m_micro D₀ : ℕ} (hm : 0 < m_micro)
        (r : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk),
        StkResDevEligible r →
        let k₀ := stkResK0 r
        let k_act := stkResKAct (N := N) q r
        let k₁ := k₀ + Nat.floor (((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4)
        let S1 := r.template.nonRootOpenSlots.sigma fun i =>
          Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
        let P_fac : ℕ → ℝ := fun k =>
          (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)
        m_hi + 2 ≤ n / certMassDen ∧
        k₀ + m_hi ≤ N ∧
        k₀ < k₁ ∧ k₁ ≤ k_act ∧ k_act ≤ k₀ + m_hi ∧
        (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) ≤ ((k₁ - k₀ : ℕ) : ℝ) ∧
        (∀ k, k₀ < k → k ≤ k_act →
          (∀ i ∈ r.template.nonRootPlacedSlots, 0 < concreteRhoCell n k (band3RegionResCell (r.template.region i))) ∧
          (∀ e ∈ S1, 0 < concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) ∧
          c_step_g / egloL n ≤ stkResGV q r k ∧
          stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r k =
            stkResGV q r k * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k ∧
          stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k =
            P_fac k * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) ∧
        (∀ k, k₀ < k → k ≤ k₁ →
          c_cube * (egloL n) ^ 3 ≤ stkResGV q r k ∧
          stkResGV q r k₁ * P_fac k₁ ≤ C_eq * (stkResGV q r k * P_fac k)) ∧
        (∀ k, k₁ ≤ k → k ≤ k_act →
          ∀ (P_sub : Finset (Fin (2 * r.pathLen + 1)))
            (S1_sub : Finset (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0)),
            P_sub ⊆ r.template.nonRootPlacedSlots → S1_sub ⊆ S1 →
            (∏ i ∈ P_sub, 1 / concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (∏ e ∈ S1_sub, 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) ≤ B_inv) := by

  intro p c_step_g C_rat c_cube C_eq
  obtain ⟨N_act, hN1, hAct⟩ := abstract_gV_activation_window_bounds hM hDiv80k hMSize q
  obtain ⟨N_el, hN2, hEl⟩ := abstract_gv_early_and_late_bounds hM hDiv80k hMSize q
  obtain ⟨N_ec, hN3, hEc⟩ := abstract_gv_early_lower_cube hM hDiv80k hMSize q
  let N_reg := max N_act (max N_el N_ec)
  refine ⟨N_reg, le_trans hN1 (le_max_left _ _), fun n hnGe hn => ?_⟩
  intro N m_hi B_inv RB2 m_micro D₀ hm r hElig k₀ k_act k₁ S1 P_fac
  have hnAct : N_act ≤ n := le_trans (le_max_left _ _) hnGe
  have hnEl : N_el ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnGe
  have hnEc : N_ec ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnGe
  have hS1Card : S1.card = r.template.nonRootState1Count := by dsimp only [S1]; rw [Finset.card_sigma]; rfl
  have hCard1 : 1 ≤ r.template.nonRootPlacedSlots.card + S1.card := by rw [hS1Card]; exact hElig.2.1
  have hCardLe : r.template.nonRootPlacedSlots.card + S1.card ≤ q.Mfac := by
    rw [hS1Card]
    have hPlLe : r.template.nonRootPlacedSlots.card ≤ p.Mstk := by
      rw [r.template.nonRootPlacedSlots_eq_placedSlots]
      exact le_trans r.template.placedSlots_card_le r.len.2
    have hOpLe : r.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r.len.2) 1)
    have hS1B : r.template.nonRootState1Count ≤ r.template.nonRootOpenSlots.card * q.D := by
      unfold Band3PathTemplateRes.nonRootState1Count
      calc _ ≤ ∑ _i ∈ r.template.nonRootOpenSlots, q.D := Finset.sum_le_sum fun _ _ => le_trans (Finset.card_le_univ _) hQD
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    unfold ScheduleBase.DEMParams.Mfac; have := Nat.mul_le_mul_right q.D hOpLe; nlinarith
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  have hBGe1 : (1 : ℝ) ≤ (q.Bstk : ℝ) := by
    have : 1 ≤ q.Bstk := by have := q.Bstk_pos; exact_mod_cast (show (0 : ℝ) < (q.Bstk : ℝ) from this)
    exact_mod_cast this
  have hCpre1 : (1 : ℝ) ≤ stkCV q n r.pathLen := by
    unfold stkCV; exact le_trans (by norm_num : (1 : ℝ) ≤ 1 * 1) (mul_le_mul (one_le_pow₀ hLGe1) (one_le_pow₀ hBGe1) zero_le_one (by positivity))
  have hCpreLe : stkCV q n r.pathLen ≤ (egloL n) ^ 15 * ((q.Bstk : ℝ) ^ p.Mstk) := by
    unfold stkCV; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hBGe1 (Nat.sub_le p.Mstk r.pathLen)) (by positivity)
  have hConsPl : ∀ i ∈ r.template.nonRootPlacedSlots, ∀ j₁ : Fin 10000,
      (band3RegionResCell (r.template.region i)).phase1Slice = some j₁ →
      (band3RegionResCell (r.template.region i)).coarseCell.2.1 < 150 := fun i hi =>
    (hElig.2.2 i hi).2
  have hGVEq : ∀ k, stkResGV q r k =
      stkCV q n r.pathLen * egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
        (∏ i ∈ r.template.nonRootPlacedSlots, localAmp q.K1 (Real.log (n : ℝ))
          (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (1 + 1 / concreteRhoCell n k (band3RegionResCell (r.template.region i)))) *
        (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ))
          (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) *
          (1 + 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)) := fun k => by
    unfold stkResGV; dsimp only [S1]; rw [Finset.prod_sigma]
  have hNotZero : ¬ (stkResK0 r = 0 ∧ r.template.nonRootPlacedSlots.card = 0 ∧ r.template.nonRootState1Count = 0) := by
    rintro ⟨_, h1, h2⟩; have := hElig.2.1; omega
  have hKActEq : k_act =
      (let S_act := (Finset.range (N + 1)).filter fun k => k₀ + 1 ≤ k ∧ stkResGV q r k ≤ 1 / egloL n
       if h : S_act.Nonempty then S_act.min' h else N) := by
    dsimp only [k_act]; unfold stkResKAct; rw [if_neg hNotZero]
  have hA := hAct n hnAct hn r.template.nonRootPlacedSlots (fun i => band3RegionResCell (r.template.region i))
    S1 (fun e => band3RegionResCell (r.template.region e.1)) (fun e => e.2) (stkCV q n r.pathLen)
    hCard1 hCardLe hCpre1 hCpreLe (fun i hi => (hElig.2.2 i hi).1) hConsPl
  let g : ℕ → ℝ := fun k =>
      stkCV q n r.pathLen * egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
        (∏ i ∈ r.template.nonRootPlacedSlots, localAmp q.K1 (Real.log (n : ℝ))
          (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (1 + 1 / concreteRhoCell n k (band3RegionResCell (r.template.region i)))) *
        (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ))
          (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) *
          (1 + 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2))
  have hg : stkResGV q r = g := funext hGVEq
  let Act := fun (v : ℕ → ℝ) =>
    let S := (Finset.range (N + 1)).filter fun k => k₀ + 1 ≤ k ∧ v k ≤ 1 / egloL n
    let ka := if h : S.Nonempty then S.min' h else N
    m_hi + 2 ≤ n / certMassDen ∧ k₀ + m_hi ≤ N ∧ S.Nonempty ∧ ka ≤ k₀ + m_hi ∧
      (n : ℝ) ^ (1 - (30 / 100 : ℝ) * p.eta1) ≤ ((ka - k₀ : ℕ) : ℝ) ∧
      c_step_g / egloL n ≤ v ka ∧
      (∀ k, k₀ < k → k < ka → 1 / egloL n < v k) ∧
      (∀ k, k₀ < k → k ≤ ka → c_step_g / egloL n ≤ v k ∧ P_fac k ≤ (1 / 100 : ℝ) * v k)
  have hActR : Act (stkResGV q r) := by rw [hg]; exact hA
  dsimp only [Act] at hActR
  rw [← hKActEq] at hActR
  rcases hActR with ⟨hmGap, hk0AddN, hSActNE, hkActLe, hkActGap, _, hGtBefore, hAllK⟩
  have hkActMem : k_act ∈ (Finset.range (N + 1)).filter fun k => k₀ + 1 ≤ k ∧ stkResGV q r k ≤ 1 / egloL n := by
    rw [hKActEq, dif_pos hSActNE]; exact Finset.min'_mem _ hSActNE
  have hk0LtAct : k₀ < k_act := by have := (Finset.mem_filter.mp hkActMem).2.1; omega
  have hgVActLe : stkResGV q r k_act ≤ 1 / egloL n := (Finset.mem_filter.mp hkActMem).2.2
  have hkActN : k_act ≤ N := le_trans hkActLe hk0AddN
  have hE := hEl n hnEl hn r.template.nonRootPlacedSlots (fun i => band3RegionResCell (r.template.region i))
    S1 (fun e => band3RegionResCell (r.template.region e.1)) (fun e => e.2) (stkCV q n r.pathLen)
    hCard1 hCardLe hCpre1 (fun i hi => (hElig.2.2 i hi).1) hConsPl k_act hmGap hk0LtAct hkActLe hkActN hkActGap
    (by rw [hg] at hgVActLe; exact hgVActLe) (by rw [hg] at hAllK; exact hAllK)
  rcases hE with ⟨hk0Lt1, hk1LeAct, hk1Gap, _, hInvL⟩
  have hPrevGt : 1 / egloL n < stkResGV q r (k_act - 1) := by
    have h2 : k₀ + 2 ≤ k_act := by
      have hL2 : (1 : ℝ) ≤ (egloL n) ^ 4 := one_le_pow₀ hLGe1
      have hG2 : (2 : ℝ) ≤ ((k_act - k₀ : ℕ) : ℝ) := by
        have h1 : (2 : ℝ) ≤ (n : ℝ) ^ (1 - (30 / 100 : ℝ) * p.eta1) := by
          have : (2 : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ)) := by
            have h8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 8 ≤ n)
            have : (4 : ℝ) ≤ (n : ℝ) := by linarith
            calc (2 : ℝ) = Real.sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt this
              _ = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
          exact le_trans this (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith [p.eta1_lt_one_div_seven]))
        linarith
      have : 2 ≤ k_act - k₀ := by exact_mod_cast hG2
      omega
    exact hGtBefore (k_act - 1) (by omega) (by omega)
  have hC := hEc n hnEc hn r.template.nonRootPlacedSlots (fun i => band3RegionResCell (r.template.region i))
    S1 (fun e => band3RegionResCell (r.template.region e.1)) (fun e => e.2) (stkCV q n r.pathLen)
    hCard1 hCardLe hCpre1 (fun i hi => (hElig.2.2 i hi).1) hConsPl k_act hmGap hk0LtAct hkActLe hkActN hkActGap
    (by rw [hg] at hPrevGt; exact hPrevGt)
  refine ⟨hmGap, hk0AddN, hk0Lt1, hk1LeAct, hkActLe, hk1Gap, ?_, ?_, fun k hk1 hkLe => (hInvL k hk1 hkLe).2.2⟩
  · intro k hk0 hkLe
    have hPos : (∀ i ∈ r.template.nonRootPlacedSlots, 0 < concreteRhoCell n k (band3RegionResCell (r.template.region i))) ∧
        (∀ e ∈ S1, 0 < concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) := by
      by_cases hk1 : k ≤ k₁
      · exact ⟨(hC.2.2 k hk0 hk1).1, (hC.2.2 k hk0 hk1).2.1⟩
      · exact ⟨(hInvL k (le_of_not_ge hk1) hkLe).1, (hInvL k (le_of_not_ge hk1) hkLe).2.1⟩
    refine ⟨hPos.1, hPos.2, (hAllK k hk0 hkLe).1, ?_, ?_⟩
    · exact stkResGVVScaleFull_eq_mul q hn M_dir RB2 hm D₀ p.Mstk r k hPos.1
        (fun i hi d hd => hPos.2 ⟨i, d⟩ (Finset.mem_sigma.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩))
    · unfold stkResVScaleFull; dsimp only [P_fac, S1]; rw [Finset.prod_sigma]; ring
  · intro k hk0 hk1
    rw [hg]
    exact ⟨(hC.2.2 k hk0 hk1).2.2.1, (hC.2.2 k hk0 hk1).2.2.2⟩

/-- Exact deterministic tail weight `stkResTailPFac r hLen k` (independent of the attachment vertex `y`!):
    satisfies `stkResVRef (stkResTail1 r hLen y) k = |G(U(y))| * stkResTailPFac r hLen k` identically! -/
noncomputable def stkResTailPFac {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hLen : 1 ≤ r.len.1) (k : ℕ) : ℝ :=
  let last_j : Fin r.pathLen := ⟨r.len.1, by unfold StkResIdx.pathLen; omega⟩
  let c_mid := band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)
  let c_end := band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)
  (if r.template.midPlaced last_j = true then
    concreteRhoCell n k c_mid / (n : ℝ)
  else
    band1SigProbStep M_dir n k c_mid (r.template.sig ⟨2 * r.len.1 + 1, by omega⟩) *
    concreteQSlCell hn M_dir RB2 k c_mid) *
  (band1SigProbStep M_dir n k c_end (r.template.sig ⟨2 * r.len.1 + 2, by omega⟩) *
   concreteQSlCell hn M_dir RB2 k c_end)

/-- Helper: `(1 ± δ)^M` elementary perturbation bound (`0 ≤ δ`, `M * δ ≤ 1 / 2`). -/
lemma one_pm_pow_pert {M : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hMd : (M : ℝ) * δ ≤ 1 / 2) :
    1 - 2 * (M : ℝ) * δ ≤ (1 - δ) ^ M ∧ (1 + δ) ^ M ≤ 1 + 2 * (M : ℝ) * δ := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hmR : (m : ℝ) * δ ≤ 1 / 2 := by
      have : ((m : ℝ) + 1) * δ ≤ 1 / 2 := by exact_mod_cast hMd
      nlinarith
    have hδHalf : δ ≤ 1 / 2 := by
      have : ((m : ℝ) + 1) * δ ≤ 1 / 2 := by exact_mod_cast hMd
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    rcases ih hmR with ⟨hLo, hHi⟩
    have hLoPos : 0 ≤ 1 - δ := by linarith
    have h1 : 1 - 2 * ((m + 1 : ℕ) : ℝ) * δ ≤ (1 - δ) ^ (m + 1) := by
      rw [pow_succ]; push_cast
      have hMul := mul_le_mul_of_nonneg_right hLo hLoPos
      linarith only [hMul, hδ0, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg δ)]
    have h2 : (1 + δ) ^ (m + 1) ≤ 1 + 2 * ((m + 1 : ℕ) : ℝ) * δ := by
      rw [pow_succ]; push_cast
      have hMul := mul_le_mul_of_nonneg_right hHi (by linarith : 0 ≤ 1 + δ)
      linarith only [hMul, mul_le_mul_of_nonneg_right hmR hδ0]
    exact ⟨h1, h2⟩

/-- Full single-template ideal slot probability factor `stkResFullPFac r k` (so `stkResVRef r k = |G(r)| * stkResFullPFac r k`). -/
noncomputable def stkResFullPFac {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) : ℝ :=
  (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
  (∏ i ∈ r.template.nonRootOpenSlots,
    band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
    concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))

/-! ### 3a. Unified Weighted Early-Window (`k₀ < k ≤ k₁`) `SeqGrid` Discharge -/

noncomputable def stkResWeightedEarlyProp
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) (C_wt_e C_ctr : ℝ) (hCwte : 1 ≤ C_wt_e) (hCctr : 1 ≤ C_ctr) : Prop :=
    let p := certScheduleBaseActual
    let d : ℕ := q.Mfac + 2
    let C_con : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * Fintype.card (PaperBand1DirIdx p.R0)) * C_con
    let C_stk_all : ℝ := (9000000 : ℝ) ^ p.Mstk
    ∃ N_early : ℕ, 100 ≤ N_early ∧ ∀ n ≥ N_early, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let N_hi := 2 * (n * n) + N * Fintype.card (PaperBand1LineIdx n p.R0)
      let N_lo := 3 * (n * n) + 2 * (N * Fintype.card (PaperBand1LineIdx n p.R0))
      let lam : ℝ := (2 * (d : ℝ) + 20) * Real.log (n : ℝ)
      let p_coup : ℝ := (n : ℝ) ^ (-20 : ℝ)
      ∀ (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
        (∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
          ∀ k ≤ paperRefinedCellExitTick n p.R0 c,
            (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k c) →
        (∀ (j : Fin (N + 1)) (pref : Fin (j.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
          ¬ rStop j pref →
          ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j pref ∧
          ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) j pref ∧
          ¬ ruleGloBand1LineOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j pref) →
        (∀ (j : Fin (N + 1)) (pref : Fin (j.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
          ¬ rStop j pref →
          HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm j.1 (pref (Fin.last j.1)) ∧
          PreExtBoundAt hn M_dir RB2 j.1 (pref (Fin.last j.1))) →
        ∀ (rk : StkResDevWinIdx n M_dir m_micro D₀ q)
          (r_tgt : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk)
          (hRel : StkResTargetRel rk.1.1 r_tgt)
          (wt : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → ℝ)
          (W_max v_center : ℝ)
          (pref₀ : Fin ((stkResDevWinK0 rk).1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
          let r_ref := rk.1.1
          let k₀ := stkResK0 r_ref
          let k := rk.1.2.1
          let k_act := stkResKAct (N := N) q r_ref
          let k₁ := k₀ + Nat.floor (((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4)
          let st₀ := pref₀ (Fin.last k₀)
          let m₁ := k - k₀
          k ≤ k₁ →
          0 ≤ W_max →
          (∀ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt, 0 ≤ wt f ∧ wt f ≤ W_max) →
          W_max * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁ ≤
            C_wt_e * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_ref k₁ →
          0 ≤ v_center →
          v_center ≤ C_ctr * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_ref k →
          (∀ j : Fin (N + 1), (hj : j ≤ stkResDevWinK0 rk) →
            ¬ rStop j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
          0 < prefixFiberProb (markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N)
            (stkResDevWinK0 rk) pref₀ →
          StkResBoundAt hn M_dir RB2 m_micro D₀ p.Mstk hm C_stk_all k₀ st₀ →
          StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k₀ st₀ →
          ¬ stkResRetired r_ref k st₀ →
          ∃ (R_rej : ℕ) (A_win : Finset (PaperRefinedCell p.R0))
            (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
            (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
            (hCardHi : Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win) ≤ N_hi)
            (hCardLo : Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win) ≤ N_lo)
            (L_lo L_mid : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ)
            (p_c : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℝ)
            (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
            (pVirtLo pVirtDel : Fin m₁ → PaperBand1LineIdx n p.R0 → ℝ)
            (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
            (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
            (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
            (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
            (ρ_min : ℝ) (D_lo D_hi : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ)
            (H_hi : Fin 3 → Finset (Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))))
            (w_hi : Fin 3 → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) → ℝ)
            (H_lo : Fin (8 + 1) → Finset (Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))))
            (w_lo : Fin (8 + 1) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) → ℝ)
            (E_hi E'_hi : Fin 3 → ℝ) (E_lo E'_lo : Fin (8 + 1) → ℝ),
            let hmLe : m₁ ≤ N - k₀ := Nat.sub_le_sub_right (Nat.le_of_lt_succ rk.1.2.2) k₀
            let μ_grid := seqGridProbSpace spec st₀ R_rej k₀ m₁ (N - k₀) A_win hAWin hFNe
              L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
            let pHi := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridHiEquivFin spec st₀ m₁ A_win).symm
            let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
            let G : ℝ := stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r_ref k
            μ_grid.probOf (SeqGridFailEvent hmLe ρ_min D_lo D_hi) ≤ p_coup ∧
            (∀ j, ∀ e ∈ H_hi j, 0 ≤ w_hi j e) ∧ (∀ j, ∀ e ∈ H_hi j, e.card ≤ d) ∧
            (∀ j, ∀ e ∈ H_lo j, 0 ≤ w_lo j e) ∧ (∀ j, ∀ e ∈ H_lo j, e.card ≤ d) ∧
            (∀ j, 0 ≤ E'_hi j) ∧ (∀ j, E'_hi j ≤ E_hi j) ∧
            (∀ j, 0 ≤ E'_lo j) ∧ (∀ j, E'_lo j ≤ E_lo j) ∧
            (∀ j, partialExpect pHi (H_hi j) (w_hi j) ∅ ≤ E_hi j) ∧
            (∀ j, ∀ A, A.Nonempty → partialExpect pHi (H_hi j) (w_hi j) A ≤ E'_hi j) ∧
            (∀ j, partialExpect pLo (H_lo j) (w_lo j) ∅ ≤ E_lo j) ∧
            (∀ j, ∀ A, A.Nonempty → partialExpect pLo (H_lo j) (w_lo j) A ≤ E'_lo j) ∧
            (∀ j, kvConst d * Real.sqrt (E_hi j * E'_hi j) * lam ^ d ≤ (1 / 72 : ℝ) * G) ∧
            (∀ j, kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam ^ d ≤ (1 / 72 : ℝ) * G) ∧
            (|partialExpect pHi (H_hi 0) (w_hi 0) ∅ - v_center| ≤ (1 / 16 : ℝ) * G) ∧
            (partialExpect pHi (H_hi 1) (w_hi 1) ∅ + partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ (1 / 16 : ℝ) * G) ∧
            (|partialExpect pLo (H_lo 0) (w_lo 0) ∅ - v_center| ≤ (1 / 16 : ℝ) * G) ∧
            ((∑ j : Fin 8, partialExpect pLo (H_lo j.succ) (w_lo j.succ) ∅) ≤ (1 / 16 : ℝ) * G) ∧
            (∀ s : SeqGridSample spec st₀ R_rej k₀ m₁ (N - k₀) A_win L_lo L_mid,
              0 < μ_grid.prob s →
              k ≤ prefixStop rStop (gluePrefixSuffix (stkResDevWinK0 rk) pref₀ (fun i => (s.ω_seq i).st)) →
              ¬ stkResRetired r_ref k (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
              ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
              (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st, wt f) ≤
                hypergraphPoly (H_hi 0) (w_hi 0) (seqGridPiHiFin s) +
                hypergraphPoly (H_hi 1) (w_hi 1) (seqGridPiHiFin s) +
                hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s)) ∧
            (∀ s : SeqGridSample spec st₀ R_rej k₀ m₁ (N - k₀) A_win L_lo L_mid,
              0 < μ_grid.prob s →
              k ≤ prefixStop rStop (gluePrefixSuffix (stkResDevWinK0 rk) pref₀ (fun i => (s.ω_seq i).st)) →
              ¬ stkResRetired r_ref k (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
              ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
              hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) -
                (∑ j : Fin 8, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) ≤
                ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st, wt f)

lemma stkDev_not_rule_of_lt_prefixStop {S : Type*} {N j : ℕ}
    (r : FailureRule S N) (ω : Fin (N + 1) → S) (hjN : j ≤ N) (hjLt : j < prefixStop r ω) :
    ¬ r ⟨j, Nat.lt_succ_of_le hjN⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hjN⟩) :=
  fun hBad => Nat.not_le_of_lt hjLt
    ((firstFailure_le_iff (fun i => r i (pathPrefix ω i)) ⟨j, Nat.lt_succ_of_le hjN⟩).mpr ⟨_, le_rfl, hBad⟩)

theorem stkDev_compile_seqGrid_upper_polys_ex
    {n : ℕ} {C L_idx Cfg PromIdx : Type*} [Fintype L_idx] [DecidableEq C] [DecidableEq L_idx]
    [DecidableEq Cfg] [DecidableEq PromIdx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    {m_l1 d_base : ℕ}
    (Base : Finset Cfg) (wt : Cfg → ℝ) (hwt : ∀ f ∈ Base, 0 ≤ wt f)
    (placedNewPts : Cfg → Finset (Fin n × Fin n))
    (hCardP : ∀ f ∈ Base, (placedNewPts f).card + m_l1 ≤ d_base)
    (reqLine1 : Cfg → Fin m_l1 → L_idx)
    (exclPts : Cfg → Fin m_l1 → Finset (Fin n × Fin n))
    (I_prom : Finset PromIdx) (wt_prom : PromIdx → ℝ) (hwt_prom : ∀ a ∈ I_prom, 0 ≤ wt_prom a)
    (edge_prom : PromIdx → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))))
    (hDegProm : ∀ a ∈ I_prom, (edge_prom a).card ≤ d_base) :
    ∃ (H_hi : Fin 3 → Finset (Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))))
      (w_hi : Fin 3 → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) → ℝ),
      (∀ j, ∀ e ∈ H_hi j, 0 ≤ w_hi j e) ∧
      (∀ j, ∀ e ∈ H_hi j, e.card ≤ d_base) ∧
      (∀ (I_dist' : Finset (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁))
        (edgeFW' : (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁) → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        (∀ fw, edgeFW' fw = seqGridHiEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2) →
        (∀ fw, fw ∈ I_dist' ↔
          fw.1 ∈ Base ∧
          (∀ e : Fin m_l1, fw.2 e ∈ seqGridCandWit spec st₀ m₁ (reqLine1 fw.1 e) (exclPts fw.1 e)) ∧
          Function.Injective fw.2 ∧
          (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))) →
        ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
          (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
          partialExpect pHi (H_hi 0) (w_hi 0) A =
            ∑ fw ∈ I_dist'.filter (fun fw => A ⊆ edgeFW' fw),
              wt fw.1 * ∏ i ∈ edgeFW' fw \ A, pHi i) ∧
      (∀ (I_diag' : Finset (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁))
        (edgeFW' : (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁) → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        (∀ fw, edgeFW' fw = seqGridHiEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2) →
        (∀ fw, fw ∈ I_diag' ↔
          fw.1 ∈ Base ∧
          (∀ e : Fin m_l1, fw.2 e ∈ seqGridCandWit spec st₀ m₁ (reqLine1 fw.1 e) (exclPts fw.1 e)) ∧
          ¬ Function.Injective fw.2 ∧
          (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))) →
        ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
          (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
          partialExpect pHi (H_hi 1) (w_hi 1) A =
            ∑ fw ∈ I_diag'.filter (fun fw => A ⊆ edgeFW' fw),
              wt fw.1 * ∏ i ∈ edgeFW' fw \ A, pHi i) ∧
      (∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
          (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        partialExpect pHi (H_hi 2) (w_hi 2) A =
          ∑ a ∈ I_prom.filter (fun a => A ⊆ edge_prom a), wt_prom a * ∏ i ∈ edge_prom a \ A, pHi i) ∧
      (∀ s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid,
        (∑ f ∈ Base, ∑ w ∈ distinctWitTuples (fun e => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e)),
          wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtHi s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitHi s (w e))))) =
            hypergraphPoly (H_hi 0) (w_hi 0) (seqGridPiHiFin s) ∧
        (∑ f ∈ Base, ∑ w ∈ (Fintype.piFinset (fun e => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e))).filter (fun w => ¬ Function.Injective w),
          wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtHi s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitHi s (w e))))) =
            hypergraphPoly (H_hi 1) (w_hi 1) (seqGridPiHiFin s) ∧
        (∑ a ∈ I_prom, wt_prom a * ∏ i ∈ edge_prom a, bitReal (seqGridPiHiFin s i)) =
          hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s)) := by
  have h := compile_seqGrid_upper_polys spec st₀ R_rej k₀ m₁ mFull A_win hDisj L_lo L_mid
    Base wt hwt placedNewPts hCardP reqLine1 exclPts I_prom wt_prom hwt_prom edge_prom hDegProm
  refine ⟨_, _, h.1, h.2.1, ?_, ?_, ?_, ?_⟩
  · intro I_dist' edgeFW' hEd hI pHi A
    rw [h.2.2.1 pHi A]
    refine Finset.sum_congr ?_ fun fw _ => by rw [hEd fw]
    ext fw; simp only [Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, hI, hEd, and_assoc]
  · intro I_diag' edgeFW' hEd hI pHi A
    rw [h.2.2.2.1 pHi A]
    refine Finset.sum_congr ?_ fun fw _ => by rw [hEd fw]
    ext fw; simp only [Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, hI, hEd, and_assoc]
  · intro pHi A
    exact h.2.2.2.2.1 pHi A
  · intro s
    rcases h.2.2.2.2.2 s with ⟨hE0, hE1, hE2⟩
    refine ⟨?_, ?_, hE2⟩
    · rw [← hE0]
    · rw [← hE1]

theorem stkDev_compile_seqGrid_lower_base_and_losses_ex
    {n : ℕ} {C L_idx Cfg LossIdx : Type*} [Fintype L_idx] [DecidableEq C] [DecidableEq L_idx]
    [DecidableEq Cfg] [DecidableEq LossIdx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    {m_l1 K_loss d_max : ℕ}
    (Base : Finset Cfg) (wt : Cfg → ℝ) (hwt : ∀ f ∈ Base, 0 ≤ wt f)
    (placedNewPts : Cfg → Finset (Fin n × Fin n))
    (hCardP : ∀ f ∈ Base, (placedNewPts f).card + m_l1 ≤ d_max)
    (reqLine1 : Cfg → Fin m_l1 → L_idx)
    (exclPts : Cfg → Fin m_l1 → Finset (Fin n × Fin n))
    (I_loss : Fin K_loss → Finset LossIdx)
    (wt_loss : Fin K_loss → LossIdx → ℝ)
    (hwt_loss : ∀ j, ∀ a ∈ I_loss j, 0 ≤ wt_loss j a)
    (edge_loss : Fin K_loss → LossIdx → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
    (hDegLoss : ∀ j, ∀ a ∈ I_loss j, (edge_loss j a).card ≤ d_max) :
    ∃ (H_lo : Fin (K_loss + 1) → Finset (Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))))
      (w_lo : Fin (K_loss + 1) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) → ℝ),
      (∀ j, ∀ e ∈ H_lo j, 0 ≤ w_lo j e) ∧
      (∀ j, ∀ e ∈ H_lo j, e.card ≤ d_max) ∧
      (∀ (I_base' : Finset (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁))
        (edgeBase' : (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))),
        (∀ fw, edgeBase' fw = seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2) →
        (∀ fw, fw ∈ I_base' ↔
          fw.1 ∈ Base ∧
          (∀ e : Fin m_l1, fw.2 e ∈ seqGridCandWit spec st₀ m₁ (reqLine1 fw.1 e) (exclPts fw.1 e)) ∧
          Function.Injective fw.2 ∧
          (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))) →
        ∀ (pLo : Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)) → ℝ)
          (A : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))),
          partialExpect pLo (H_lo 0) (w_lo 0) A =
            ∑ fw ∈ I_base'.filter (fun fw => A ⊆ edgeBase' fw),
              wt fw.1 * ∏ i ∈ edgeBase' fw \ A, pLo i) ∧
      (∀ (j : Fin K_loss) (pLo : Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)) → ℝ)
          (A : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))),
        partialExpect pLo (H_lo j.succ) (w_lo j.succ) A =
          ∑ a ∈ (I_loss j).filter (fun a => A ⊆ edge_loss j a), wt_loss j a * ∏ i ∈ edge_loss j a \ A, pLo i) ∧
      (∀ s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid,
        (∑ f ∈ Base, ∑ w ∈ distinctWitTuples (fun e => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e)),
          wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e))))) =
            hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) ∧
        (∀ j : Fin K_loss,
          (∑ a ∈ I_loss j, wt_loss j a * ∏ i ∈ edge_loss j a, bitReal (seqGridPiLoFin s i)) =
            hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s))) := by
  have h := compile_seqGrid_lower_base_and_losses spec st₀ R_rej k₀ m₁ mFull A_win hDisj L_lo L_mid
    Base wt hwt placedNewPts hCardP reqLine1 exclPts I_loss wt_loss hwt_loss edge_loss hDegLoss
  refine ⟨_, _, h.1, h.2.1, ?_, ?_, ?_⟩
  · intro I_base' edgeBase' hEd hI pLo A
    rw [h.2.2.1 pLo A]
    refine Finset.sum_congr ?_ fun fw _ => by rw [hEd fw]
    ext fw; simp only [Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, hI, hEd, and_assoc]
  · intro j pLo A
    exact h.2.2.2.1 j pLo A
  · intro s
    rcases h.2.2.2.2 s with ⟨hE0, hEL⟩
    refine ⟨?_, hEL⟩
    rw [← hE0]

theorem stkDev_lossD34Old_partialExpect_le_gen
    {n M_dir RB2 m₁ m d_max : ℕ} (hn : 0 < n)
    (st₀ : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (A_win : Finset (PaperRefinedCell certScheduleBaseActual.R0))
    (freeOpenSlots : Finset (Fin (2 * m + 1))) (P_new : Finset (Fin m))
    (Base : Finset (Fin (2 * m + 1) → Fin n × Fin n))
    (hBaseNotBad : ∀ f ∈ Base, Function.Injective f ∧
      (∀ i ∈ freeOpenSlots ∪ P_new.image (midSlot (m := m)), f i ∉ st₀.placed) ∧
      ∀ j ∈ P_new, ∀ i ∈ freeOpenSlots ∪ P_new.image (midSlot (m := m)), i ≠ midSlot j →
        ∀ u ∈ st₀.placed, u ≠ f i → u ≠ f (midSlot j) →
          ¬ Collinear (Process.toZ u) (Process.toZ (f (midSlot j))) (Process.toZ (f i)))
    (extraPred : (Fin (2 * m + 1) → Fin n × Fin n) → (Fin n × Fin n) → Prop)
    (hExtraSub : ∀ f ∈ Base, ∀ w₁, extraPred f w₁ →
      w₁ ∈ seqGridActiveOpen (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win ∧
      w₁ ∉ freeOpenSlots.image f ∧
      ∃ i ∈ freeOpenSlots ∪ P_new.image (midSlot (m := m)),
        w₁ ≠ f i ∧ ∃ u ∈ st₀.placed, u ≠ f i ∧ u ≠ w₁ ∧ Collinear (Process.toZ u) (Process.toZ w₁) (Process.toZ (f i)))
    (pLo : Fin (Fintype.card (SeqGridLoIdx (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ m₁ A_win)) → ℝ)
    (hpLo0 : ∀ i, 0 ≤ pLo i)
    {B_gbSum E_base E'_base B_pinGB : ℝ}
    (hBgb0 : 0 ≤ B_gbSum) (hEb0 : 0 ≤ E_base) (hE'b0 : 0 ≤ E'_base) (hBpGB0 : 0 ≤ B_pinGB)
    (hGBSum : ∀ x : Fin n × Fin n, x ∉ st₀.placed →
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      (∑ w₁ ∈ ((seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x).attach,
        ∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b w₁.1 (Finset.mem_filter.mp w₁.2).1)) ≤ B_gbSum)
    (hDegBase : P_new.card + 1 ≤ d_max)
    (I_base' : Finset (Σ _ : Fin (2 * m + 1) → Fin n × Fin n,
      Fin 0 → SeqGridWit n (PaperBand1LineIdx n certScheduleBaseActual.R0) m₁))
    (hIbase' : ∀ fw, fw ∈ I_base' ↔
      fw.1 ∈ Base ∧
      ∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)),
        u ∈ seqGridActiveOpen (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win)
    (hBase0 :
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      (∑ fw ∈ I_base', ∏ i ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo i) ≤ E_base)
    (hBaseNE :
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      ∀ A' : Finset _, A'.Nonempty → A'.card ≤ d_max →
        (∑ fw ∈ I_base'.filter (fun fw => A' ⊆ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2),
          ∏ i ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2 \ A', pLo i) ≤ E'_base)
    (hPinGB :
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      ∀ i ∈ freeOpenSlots ∪ P_new.image (midSlot (m := m)), ∀ w₁ : Fin n × Fin n,
        (∃ f ∈ Base, extraPred f w₁) →
        (∑ fw ∈ I_base'.filter (fun fw => fw.1 i ≠ w₁ ∧ fw.1 i ∈ geometricBlocked st₀.placed w₁ ∧ w₁ ∉ freeOpenSlots.image fw.1),
          ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤ B_pinGB)
    (I_ext' : Finset (Σ _ : (Σ _ : Fin (2 * m + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n certScheduleBaseActual.R0) m₁),
      SeqGridWit n (PaperBand1LineIdx n certScheduleBaseActual.R0) m₁ × Bool))
    (edgeExt' : (Σ _ : (Σ _ : Fin (2 * m + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n certScheduleBaseActual.R0) m₁),
      SeqGridWit n (PaperBand1LineIdx n certScheduleBaseActual.R0) m₁ × Bool) →
      Finset (Fin (Fintype.card (SeqGridLoIdx (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ m₁ A_win))))
    (hIext' :
      let p := certScheduleBaseActual
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      ∀ x, x ∈ I_ext' ↔
        x.1 ∈ I_base' ∧
        (∃ w₁, (w₁ ∈ seqGridActiveOpen spec st₀ A_win ∧ extraPred x.1.1 w₁) ∧ Sum.inl w₁ = x.2.1) ∧
        seqGridWitActive spec st₀ A_win x.2.1)
    (hEdgeExt' :
      let p := certScheduleBaseActual
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      ∀ x, edgeExt' x =
        (if h : seqGridWitActive spec st₀ A_win x.2.1 then {loWitCoord spec st₀ m₁ A_win x.2.2 x.2.1 h} else ∅) ∪
        seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => x.1.1 (midSlot j))) x.1.2) :
    (∑ x ∈ I_ext', (1 : ℝ) * ∏ i ∈ edgeExt' x, pLo i) ≤ ((2 * (m : ℝ) + 1) * B_gbSum) * E_base ∧
    (∀ A : Finset (Fin (Fintype.card (SeqGridLoIdx (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ m₁ A_win))),
      A.Nonempty →
      (∑ x ∈ I_ext'.filter (fun x => A ⊆ edgeExt' x), (1 : ℝ) * ∏ i ∈ edgeExt' x \ A, pLo i) ≤
        (d_max : ℝ) * max ((2 * (m : ℝ) + 1) * B_pinGB) E'_base + ((2 * (m : ℝ) + 1) * B_gbSum) * E'_base) := by
  have hEqB : I_base' = (Base.sigma fun _ => distinctWitTuples (fun e : Fin 0 => Fin.elim0 e)).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)),
        u ∈ seqGridActiveOpen (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win) ∧
      (∀ e : Fin 0, seqGridWitActive (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win (fw.2 e)) := by
    ext fw; simp only [hIbase', Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun e => Fin.elim0 e, fun a => Fin.elim0 a⟩, h2, fun e => Fin.elim0 e⟩,
      fun ⟨⟨h1, _, _⟩, h2, _⟩ => ⟨h1, h2⟩⟩
  subst hEqB
  have hRaw := seqGrid_lossD34Old_partialExpect_le hn st₀ A_win freeOpenSlots P_new Base hBaseNotBad
    extraPred hExtraSub pLo hpLo0 hBgb0 hEb0 hE'b0 hBpGB0 hGBSum hDegBase hBase0 hBaseNE hPinGB
  have hEqI : I_ext' = ((Base.sigma fun _ => distinctWitTuples (fun e : Fin 0 => Fin.elim0 e)).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)),
        u ∈ seqGridActiveOpen (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win) ∧
      (∀ e : Fin 0, seqGridWitActive (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win (fw.2 e))).sigma fun fw =>
      ((((seqGridActiveOpen (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win).filter (extraPred fw.1)).image
        (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n certScheduleBaseActual.R0) m₁)).filter
        (seqGridWitActive (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win)) ×ˢ (Finset.univ : Finset Bool) := by
    ext x; simp only [hIext', Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, and_true]
  constructor
  · refine (Finset.sum_congr hEqI fun x _ => by rw [hEdgeExt' x]).trans_le hRaw.1
  · intro A hANE
    refine (Finset.sum_congr ?_ fun x _ => by rw [hEdgeExt' x]).trans_le (hRaw.2 A hANE)
    ext x; simp only [Finset.mem_filter, hEqI, hEdgeExt' x]

end NoThreeInLine.Closure
