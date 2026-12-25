import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteConSeqStaticPin

/-!
# Dynamic `k₀ > 0` Geometric Pinning, Multi-Pinning (`Lemma 6.1(iv)`) & Parent Bounds (`ConcreteConSeqGeoPin`)

Completes the dynamic (`k₀ > 0`) geometric pinning and parent-control layer for BOTH `StkResIdx`
(`ConcreteStkSeqDischarge`, `ConcreteStkFinalDischarge`) and `ConResIdx` (`ConcreteConSeqDischarge`,
`ConcreteConFinalDischarge`), with **ZERO `sorry`, ZERO `native_decide`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`**:

1. **State-Level Control Predicates & Zero-Floor Line/Pre-Extension Ratios**:
   - `HighSlopeLineResBoundAt`, `StkDepth1BoundAt`, `PreExtBoundAt`, `ConTierBoundAt`, `StkResBoundAt`;
   - `open_primLinePts_inter_region_le`: zero-floor high-slope line open-site bounds retaining
     `1 / (m_micro * RB2)` on micro-subcells and `1 / min R_bdy r_∞` on high/boundary lines;
   - `fourCycleBaseScale_div_normal_le` (`≤ 10 * n^{-0.955 ε₀}`),
     `coneBaseScale_div_normal_le` (`≤ 3 * n^{-0.955 ε₀}`),
     `coneBaseScale_bdy_div_normal_le` (`≤ 6 * n^{-0.755 ε₀}`),
     `coneBaseScale_band1_div_normal_le` (`≤ 3 * n^{-0.955 ε₀}`);
2. **Dynamic Rooted-Chain Pinning & Block-Enhanced Segment Walk (`StkResIdx`)**:
   - `card_stkBase_depth1_pin_le`, `card_walk_pin_simple_le`, `card_walk_pin_block_le`,
     `card_stkBase_pin_le`, and `stk_parent_bound_at_k0`;
3. **Dynamic Two-Endpoint Multi-Pinning (`ConResIdx`, Lemma 6.1(iv)) & Parent Bound**:
   - `card_conSeg_pin_split_le`, `card_conSeg_pin_many_le`, `card_conSeg_pin_any_le`,
     `card_conSeg_pin_interior_le`, `card_conBase_pin_le`, and `con_parent_bound_at_k0`;
4. **Stage-Boundary Automatic Activation & `StkDepth1BoundAt` Extraction**:
   - `stkRes_stageBoundary_active`, `conRes_stageBoundary_active`, and
     `stkDepth1BoundAt_of_stkResBoundAt`.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. State-Level Control Predicates, Zero-Floor Line Bounds & Pre-Extension Ratios -/

private lemma mem_filter_any {α : Type*} {s : Finset α} {p : α → Prop} {inst : DecidablePred p} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := by
  letI := inst
  exact Finset.mem_filter

private lemma filter_eq_of_iff_any {α : Type*} {s : Finset α} {p q : α → Prop}
    {inst1 : DecidablePred p} {inst2 : DecidablePred q}
    (h : ∀ a ∈ s, p a ↔ q a) :
    @Finset.filter α p inst1 s = @Finset.filter α q inst2 s := by
  ext a
  rw [mem_filter_any, mem_filter_any]
  exact and_congr_right (h a)

private lemma collinear_rev {a b c : ℤ × ℤ} (h : Collinear a b c) : Collinear c b a := by
  unfold Collinear at h ⊢
  linarith [show (b.1 - c.1) * (a.2 - c.2) - (b.2 - c.2) * (a.1 - c.1) =
      -((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) by ring]

private lemma collinear_swap12 {a b c : ℤ × ℤ} (h : Collinear a b c) : Collinear b a c := by
  unfold Collinear at h ⊢
  linarith [show (a.1 - b.1) * (c.2 - b.2) - (a.2 - b.2) * (c.1 - b.1) =
      -((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) by ring]

private lemma collinear_swap23 {a b c : ℤ × ℤ} (h : Collinear a b c) : Collinear a c b := by
  unfold Collinear at h ⊢
  linarith [show (c.1 - a.1) * (b.2 - a.2) - (c.2 - a.2) * (b.1 - a.1) =
      -((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) by ring]

lemma band3RegionResCell_mem {R0 M_dir m_micro D₀ : ℕ}
    (reg : Band3RegionRes R0 M_dir m_micro D₀) :
    band3RegionResCell reg ∈ paperRefinedCellFinset R0 M_dir := by
  rcases reg with ⟨c | ⟨c, _, _⟩, _⟩
  · exact c.2
  · exact c.2

lemma bdyLinePts_eq_primLinePts {n : ℕ} (L : Band3BdyLineIdx n) :
    bdyLinePts L = primLinePts L.1 L.2 := rfl

lemma bdyLineHeight_symm {n : ℕ} (a b : Fin n × Fin n) :
    bdyLineHeight (a, b) = bdyLineHeight (b, a) := by
  unfold bdyLineHeight Process.toZ; dsimp only
  by_cases hab : a = b
  · subst hab; simp
  · have h1 : ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ)) ≠ (0, 0) := fun h => hab
      (Prod.ext (Fin.ext (by (try dsimp only); have := congrArg Prod.fst h; omega)) (Fin.ext (by (try dsimp only); have := congrArg Prod.snd h; omega)))
    have h2 : ((a.1 : ℤ) - (b.1 : ℤ), (a.2 : ℤ) - (b.2 : ℤ)) ≠ (0, 0) := fun h => hab
      (Prod.ext (Fin.ext (by (try dsimp only); have := congrArg Prod.fst h; omega)) (Fin.ext (by (try dsimp only); have := congrArg Prod.snd h; omega)))
    exact primVec_rInf_eq_of_det2_zero h1 h2 (by unfold det2; dsimp only; ring)

/-- State-level high-slope line open-site bound (direct negation of `ruleExtHighSlopeLineRes`). -/
def HighSlopeLineResBoundAt {n : ℕ} (hn : 0 < n) (M_dir RB2 m_micro D₀ : ℕ) (hm : 0 < m_micro)
    (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : Prop :=
  ∀ (u v : Fin n × Fin n), u ≠ v →
    RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
    ∀ (reg : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀),
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell reg) →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell reg) →
      ((st.openSet ∩ primLinePts u v ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ reg).card : ℝ) ≤
        16 * ((((primLinePts u v ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ reg).card : ℝ) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg)) +
          (extMomentOrder n : ℝ))

/-- State-level depth-1 open-open and placed-open collinear-pair bounds from any non-placed root `v`. -/
def StkDepth1BoundAt {n : ℕ} (hn : 0 < n) (M_dir RB2 m_micro D₀ : ℕ) (hm : 0 < m_micro)
    (C_stk1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : Prop :=
  (∀ (v : Fin n × Fin n), v ∉ st.placed →
    ∀ (reg₁ reg₂ : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀),
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell reg₁) →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell reg₁) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell reg₂) →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell reg₂) →
      (band3CollinearPairs RB2 v
        (st.openSet ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ reg₁)
        (st.openSet ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ reg₂) : ℝ) ≤
        C_stk1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₁) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂)) ∧
  (∀ (v : Fin n × Fin n), v ∉ st.placed →
    ∀ (c₁ : PaperRefinedCell certScheduleBaseActual.R0),
      c₁ ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir →
      ∀ (reg₂ : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀),
        paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell reg₂) →
        k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell reg₂) →
        (band3CollinearPairs RB2 v
          (st.placed ∩ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c₁)
          (st.openSet ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ reg₂) : ℝ) ≤
          C_stk1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            ((1 : ℝ) / (n : ℝ)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂))

/-- State-level composite pre-extension bound (direct negation of `ruleExtPreExtActual`). -/
def PreExtBoundAt {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) (k : ℕ)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : Prop :=
  let p := certScheduleBaseActual
  have _hpLblk : p.Lblk = certScheduleBaseActual.Lblk := rfl
  have _hpMstk : p.Mstk = certScheduleBaseActual.Mstk := rfl
  have _hpKpin : p.Kpin = certScheduleBaseActual.Kpin := rfl
  have _hpMaux : p.Maux = certScheduleBaseActual.Maux := rfl
  have _hpMaux60 : 60 ≤ p.Maux := p.Maux_ge_60
  (∀ (ℓ : ℕ), p.Lblk ≤ ℓ → ℓ ≤ p.Mstk → ∀ (x₀ x_ℓ : Fin n × Fin n), x₀ ≠ x_ℓ →
    ∀ (midPlaced : Fin ℓ → Bool) (cellOf : Fin (2 * ℓ - 1) → PaperRefinedCell p.R0),
      (∀ i, cellOf i ∈ paperRefinedCellFinset p.R0 M_dir) →
      (∀ i, bridgeIsPl midPlaced i = false →
        paperRefinedCellIsLive p.R0 (cellOf i) ∧ k ≤ paperRefinedCellExitTick n p.R0 (cellOf i)) →
      ((preExtRealized (bridgeFamily hn p.R0 M_dir RB2 ℓ x₀ x_ℓ cellOf)
        (bridgeIsPl midPlaced) st).card : ℝ) ≤
        ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * bridgeBaseScale hn M_dir RB2 k ℓ midPlaced cellOf) ∧
  (∀ (a p₁ p₂ : Fin n × Fin n), p₁ ≠ p₂ → ¬ Collinear (Process.toZ p₁) (Process.toZ p₂) (Process.toZ a) →
    ∀ (isPl : Fin 2 → Bool) (c₀ c₁ : PaperRefinedCell p.R0),
      c₀ ∈ paperRefinedCellFinset p.R0 M_dir → c₁ ∈ paperRefinedCellFinset p.R0 M_dir →
      (isPl 0 = false → paperRefinedCellIsLive p.R0 c₀ ∧ k ≤ paperRefinedCellExitTick n p.R0 c₀) →
      (isPl 1 = false → paperRefinedCellIsLive p.R0 c₁ ∧ k ≤ paperRefinedCellExitTick n p.R0 c₁) →
      ((preExtRealized (coneClosingFamily hn p.R0 M_dir RB2 a p₁ p₂ c₀ c₁) isPl st).card : ℝ) ≤
        ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * coneBaseScale hn M_dir RB2 k p₁ p₂ isPl c₀ c₁) ∧
  (∀ (a b : Fin n × Fin n), a ≠ b →
    ∀ (midPlaced : Fin 2 → Bool) (c₀ c₁ c₂ : PaperRefinedCell p.R0),
      c₀ ∈ paperRefinedCellFinset p.R0 M_dir → c₁ ∈ paperRefinedCellFinset p.R0 M_dir →
      c₂ ∈ paperRefinedCellFinset p.R0 M_dir →
      (midPlaced 0 = false → paperRefinedCellIsLive p.R0 c₀ ∧ k ≤ paperRefinedCellExitTick n p.R0 c₀) →
      (paperRefinedCellIsLive p.R0 c₁ ∧ k ≤ paperRefinedCellExitTick n p.R0 c₁) →
      (midPlaced 1 = false → paperRefinedCellIsLive p.R0 c₂ ∧ k ≤ paperRefinedCellExitTick n p.R0 c₂) →
      ((preExtRealized (fourCycleBridgeFamily hn p.R0 M_dir RB2 a b c₀ c₁ c₂)
        (fourCycleIsPl midPlaced) st).card : ℝ) ≤
        ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * fourCycleBaseScale hn M_dir RB2 k midPlaced c₀ c₁ c₂)

/-- State-level 3-tier `ConResIdx` upper bound at fixed path length `M`. -/
def ConTierBoundAt {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ M : ℕ) (hm : 0 < m_micro)
    (C_con : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : Prop :=
  ∀ r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M,
    (∀ i ∈ r.freeOpenSlots,
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) →
    (match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2) →
    conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r st ≤
      C_con * conResVScale hn M_dir RB2 R_bdy hm D₀ r k

/-- State-level `StkResIdx` upper bound across all depths `1 ≤ m ≤ M_stk` for root-good templates
    (`midPlaced 0 = true → region 1` is macro). -/
def StkResBoundAt {n : ℕ} (hn : 0 < n) (M_dir RB2 m_micro D₀ M_stk : ℕ) (hm : 0 < m_micro)
    (C_stk : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : Prop :=
  ∀ r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk,
    (r.template.midPlaced ⟨0, by omega⟩ = true → (r.template.region ⟨1, by omega⟩).1.isLeft) →
    r.root ∉ st.placed →
    (∀ i ∈ r.template.nonRootOpenSlots,
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) →
    stkResRawCount hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r st ≤
      C_stk * stkResVScale hn M_dir RB2 hm D₀ M_stk r k

/-- Zero-floor high-slope line open-site bound on macro and micro `Band3RegionRes`, retaining
    `1 / (m_micro * RB2)` on micro-subcells and `1 / min R_bdy r_∞` on high/boundary lines! -/
theorem open_primLinePts_inter_region_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn : 0 < n) (hRB2 : 0 < RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hHS : HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    {u v : Fin n × Fin n} (huv : u ≠ v)
    (hGt : RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))))
    (reg : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (hLive : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell reg))
    (hEx : k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell reg)) :
    let q := concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg)
    let hEff := min R_bdy (rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))))
    (((st.openSet ∩ primLinePts u v ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ reg).card : ℝ) ≤
      (if reg.1.isRight then 64 * ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * q
       else 64 * ((n : ℝ) / (RB2 : ℝ)) * q)) ∧
    (((st.openSet ∩ primLinePts u v ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ reg).card : ℝ) ≤
      96 * ((n : ℝ) / (hEff : ℝ)) * q) := by
  intro q hEff
  have hBase := hHS u v huv hGt reg hLive hEx
  have hQPos : 0 < q := Real.exp_pos _
  have hQLo : (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ q := hQSlLo _ hLive hEx
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hmPos : (0 : ℝ) < (m_micro : ℝ) := Nat.cast_pos.mpr hm
  have hRPos : (0 : ℝ) < (R_bdy : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hRB2 hRB2LeR)
  constructor
  · have hCard := card_primLinePts_inter_band3RegionResPts_le (D₀ := D₀) hn hm hRB2 huv hGt reg
    split_ifs at hCard ⊢ with hMicro
    · have h1Le : (1 : ℝ) ≤ (n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ)) := by
        rw [one_le_div (by positivity)]; exact_mod_cast hmRB2LeN
      have hC3 : ((primLinePts u v ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ reg).card : ℝ) ≤
          3 * ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) := by
        have hEq : 2 * (n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ)) = 2 * ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) := by ring
        linarith
      have hMomLe : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * q :=
        le_trans hMomMicro (mul_le_mul_of_nonneg_left hQLo (by positivity))
      have hMul := mul_le_mul_of_nonneg_right hC3 hQPos.le
      linarith
    · have hRB2LeN : RB2 ≤ n := le_trans (Nat.le_mul_of_pos_left RB2 hm) hmRB2LeN
      have h1Le : (1 : ℝ) ≤ (n : ℝ) / (RB2 : ℝ) := by rw [one_le_div hRB2Pos]; exact_mod_cast hRB2LeN
      have hC3 : ((primLinePts u v ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ reg).card : ℝ) ≤
          3 * ((n : ℝ) / (RB2 : ℝ)) := by
        have hEq : 2 * (n : ℝ) / (RB2 : ℝ) = 2 * ((n : ℝ) / (RB2 : ℝ)) := by ring
        linarith
      have hDivLe : (n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ)) ≤ (n : ℝ) / (RB2 : ℝ) := by
        apply div_le_div_of_nonneg_left hnPos.le hRB2Pos
        have hm1 : (1 : ℝ) ≤ (m_micro : ℝ) := by exact_mod_cast hm
        nlinarith
      have hMomLe : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (RB2 : ℝ)) * q :=
        le_trans hMomMicro (mul_le_mul hDivLe hQLo (by positivity) (by positivity))
      have hMul := mul_le_mul_of_nonneg_right hC3 hQPos.le
      linarith
  · have hEffPos : 0 < hEff := lt_min (lt_of_lt_of_le hRB2 hRB2LeR) (lt_trans hRB2 hGt)
    have hEffPosR : (0 : ℝ) < (hEff : ℝ) := Nat.cast_pos.mpr hEffPos
    have hEffLeN : hEff ≤ n := le_trans (Nat.min_le_left _ _) hRLeN
    have hEffLeR : (hEff : ℝ) ≤ (R_bdy : ℝ) := by exact_mod_cast Nat.min_le_left _ _
    have h1Le : (1 : ℝ) ≤ (n : ℝ) / (hEff : ℝ) := by rw [one_le_div hEffPosR]; exact_mod_cast hEffLeN
    have hLine5 : ((primLinePts u v).card : ℝ) ≤ 5 * ((n : ℝ) / (hEff : ℝ)) := by
      by_cases hEq1 : hEff = 1
      · have h1 := card_primLinePts_le_of_rInf_gt hRB2 huv hGt
        have h1LeR : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
        have hD : 2 * (n : ℝ) / (RB2 : ℝ) ≤ 2 * (n : ℝ) / (hEff : ℝ) := by
          rw [hEq1]; simp; rw [div_le_iff₀ hRB2Pos]; nlinarith
        have hEq : 2 * (n : ℝ) / (hEff : ℝ) = 2 * ((n : ℝ) / (hEff : ℝ)) := by ring
        linarith
      · have hSubPos : 0 < hEff - 1 := by omega
        have hGt2 : hEff - 1 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) := by
          have : hEff ≤ rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) := Nat.min_le_right _ _
          omega
        have hLineSub := card_primLinePts_le_of_rInf_gt hSubPos huv hGt2
        have hDiv2 : 2 * (n : ℝ) / ((hEff - 1 : ℕ) : ℝ) ≤ 4 * ((n : ℝ) / (hEff : ℝ)) := by
          have hGe : (hEff : ℝ) ≤ 2 * ((hEff - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : hEff ≤ 2 * (hEff - 1))
          have hSubR : (0 : ℝ) < ((hEff - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hSubPos
          have hEqR : 4 * ((n : ℝ) / (hEff : ℝ)) = 4 * (n : ℝ) / (hEff : ℝ) := by ring
          rw [hEqR, div_le_div_iff₀ hSubR hEffPosR]; nlinarith
        linarith
    have hCardSub : ((primLinePts u v ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ reg).card : ℝ) ≤
        5 * ((n : ℝ) / (hEff : ℝ)) :=
      le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hLine5
    have hMomLe : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (hEff : ℝ)) * q := by
      have hDivLe : (n : ℝ) / (R_bdy : ℝ) ≤ (n : ℝ) / (hEff : ℝ) :=
        div_le_div_of_nonneg_left hnPos.le hEffPosR hEffLeR
      exact le_trans hMomBdy (mul_le_mul hDivLe hQLo (by positivity) (by positivity))
    have hMul := mul_le_mul_of_nonneg_right hCardSub hQPos.le
    linarith

/-- Helper: `192 * (n / (h + 1)) * q` bound on a valid boundary line `IsValidBdyLine RB2 R_bdy L`. -/
lemma open_bdyLinePts_inter_region_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn : 0 < n) (hRB2 : 0 < RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hHS : HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    {L : Band3BdyLineIdx n} (hVal : IsValidBdyLine RB2 R_bdy L)
    (reg : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (hLive : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell reg))
    (hEx : k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell reg)) :
    ((st.openSet ∩ bdyLinePts L ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ reg).card : ℝ) ≤
      192 * ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg) := by
  have hB := (open_primLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
    hVal.1 hVal.2.1 reg hLive hEx).2
  have hMin : min R_bdy (bdyLineHeight L) = bdyLineHeight L := Nat.min_eq_right hVal.2.2
  change ((st.openSet ∩ primLinePts L.1 L.2 ∩ _).card : ℝ) ≤ _
  have hMin' : min R_bdy (rInfVec (primVec ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ)))) =
      bdyLineHeight L := hMin
  rw [hMin'] at hB
  have hHPos : 0 < bdyLineHeight L := lt_trans hRB2 hVal.2.1
  have hH1 : (bdyLineHeight L : ℝ) + 1 ≤ 2 * (bdyLineHeight L : ℝ) := by
    have : (1 : ℝ) ≤ (bdyLineHeight L : ℝ) := by exact_mod_cast hHPos
    linarith
  have hDiv : (n : ℝ) / (bdyLineHeight L : ℝ) ≤ 2 * ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) := by
    have hEq : 2 * ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) = 2 * (n : ℝ) / ((bdyLineHeight L : ℝ) + 1) := by ring
    rw [hEq, div_le_div_iff₀ (Nat.cast_pos.mpr hHPos) (by positivity)]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hQ0 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg) := (Real.exp_pos _).le
  calc _ ≤ 96 * ((n : ℝ) / (bdyLineHeight L : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg) := hB
    _ ≤ 96 * (2 * ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1))) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDiv (by norm_num)) hQ0
    _ = _ := by ring

/-- **4-Cycle Pre-Extension Ratio (`fourCycleBaseScale_div_normal_le`)**:
    `n^{0.005 ε₀} * fourCycleBaseScale ≤ 10 * n^{-0.955 ε₀} * n³ * w₀ * q₁ * w₂`! -/
theorem fourCycleBaseScale_div_normal_le {n M_dir RB2 k : ℕ} (hn : 1 ≤ n) (hRB2 : 1 ≤ RB2)
    (midPlaced : Fin 2 → Bool) (c₀ c₁ c₂ : PaperRefinedCell certScheduleBaseActual.R0)
    (hQ₀ : midPlaced 0 = false →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c₀)
    (hQ₁ : (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c₁)
    (hQ₂ : midPlaced 1 = false →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c₂) :
    let hn0 : 0 < n := by omega
    let w₀ : ℝ := if midPlaced 0 then 1 / (n : ℝ) else concreteQSlCell hn0 M_dir RB2 k c₀
    let q₁ : ℝ := concreteQSlCell hn0 M_dir RB2 k c₁
    let w₂ : ℝ := if midPlaced 1 then 1 / (n : ℝ) else concreteQSlCell hn0 M_dir RB2 k c₂
    (midPlaced 1 = false →
      ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * fourCycleBaseScale hn0 M_dir RB2 k midPlaced c₀ c₁ c₂ ≤
        10 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 3) * w₀ * q₁ * w₂) := by
  intro hn0 w₀ q₁ w₂ hM1F
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hEpsLt1 : certEps0 < 1 := by unfold certEps0; norm_num
  have hPowGe1 : (1 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) :=
    Real.one_le_rpow hn1 (by positivity)
  have hPowLeN : (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (show (96 / 100 : ℝ) * certEps0 ≤ 1 by linarith)
  have hNQ : ∀ q : ℝ, (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ q →
      (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) * q := fun q hq => by
    have hEq : (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) =
        (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
      conv_lhs => rw [show (96 / 100 : ℝ) * certEps0 = 1 + -(1 - (96 / 100 : ℝ) * certEps0) by ring]
      rw [Real.rpow_add hnPos, Real.rpow_one]
    rw [hEq]; exact mul_le_mul_of_nonneg_left hq hnPos.le
  have hNW0 : (1 : ℝ) ≤ (n : ℝ) * w₀ := by
    dsimp only [w₀]; split_ifs with h
    · rw [mul_one_div_cancel hnPos.ne']
    · exact le_trans hPowGe1 (hNQ _ (hQ₀ (Bool.eq_false_iff.mpr h)))
  have hNQ1 : (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) * q₁ := hNQ q₁ hQ₁
  have hNW2 : (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) * w₂ := by
    dsimp only [w₂]; rw [if_neg (by simp [hM1F])]; exact hNQ _ (hQ₂ hM1F)
  have hW0Pos : 0 ≤ w₀ := by dsimp only [w₀]; split_ifs; positivity; exact (Real.exp_pos _).le
  have hQ1Pos : 0 ≤ q₁ := (Real.exp_pos _).le
  have hW2Pos : 0 ≤ w₂ := by dsimp only [w₂]; split_ifs; positivity; exact (Real.exp_pos _).le
  have hDivRB2 : (n : ℝ) / (RB2 : ℝ) ≤ (n : ℝ) := div_le_self hnPos.le hRB2Ge1
  -- Show `n^{0.96 ε₀} * fourCycleBaseScale ≤ 7 * n³ * w₀ * q₁ * w₂`!
  set P : ℝ := (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0)
  have hT1 : P * 1 ≤ (n : ℝ) ^ 3 * w₀ * q₁ * w₂ := by
    have h12 : 1 * P ≤ ((n : ℝ) * w₀) * ((n : ℝ) * q₁) := mul_le_mul hNW0 hNQ1 (by positivity) (by positivity)
    have h123 : (1 * P) * 1 ≤ (((n : ℝ) * w₀) * ((n : ℝ) * q₁)) * ((n : ℝ) * w₂) :=
      mul_le_mul h12 (le_trans hPowGe1 hNW2) zero_le_one (by positivity)
    linarith [show (((n : ℝ) * w₀) * ((n : ℝ) * q₁)) * ((n : ℝ) * w₂) = (n : ℝ) ^ 3 * w₀ * q₁ * w₂ by ring]
  have hT2 : P * ((n : ℝ) ^ 2 * w₀ * q₁ * w₂) ≤ (n : ℝ) ^ 3 * w₀ * q₁ * w₂ := by
    have := mul_le_mul_of_nonneg_right hPowLeN (show 0 ≤ (n : ℝ) ^ 2 * w₀ * q₁ * w₂ by positivity)
    linarith [show (n : ℝ) * ((n : ℝ) ^ 2 * w₀ * q₁ * w₂) = (n : ℝ) ^ 3 * w₀ * q₁ * w₂ by ring]
  have hT3 : P * (((n : ℝ) / (RB2 : ℝ)) * q₁ * w₀) ≤ (n : ℝ) ^ 3 * w₀ * q₁ * w₂ := by
    have h1 : P * (((n : ℝ) / (RB2 : ℝ)) * q₁ * w₀) ≤ P * ((n : ℝ) * q₁ * w₀) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDivRB2 hQ1Pos) hW0Pos) (by positivity)
    have h2 : P * ((n : ℝ) * q₁ * w₀) ≤ ((n : ℝ) * w₂) * ((n : ℝ) * q₁ * w₀) :=
      mul_le_mul_of_nonneg_right hNW2 (by positivity)
    have h3 : (n : ℝ) ^ 2 * w₀ * q₁ * w₂ ≤ (n : ℝ) ^ 3 * w₀ * q₁ * w₂ := by
      have : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn1 (by decide)
      nlinarith [mul_nonneg (mul_nonneg hW0Pos hQ1Pos) hW2Pos]
    linarith [show ((n : ℝ) * w₂) * ((n : ℝ) * q₁ * w₀) = (n : ℝ) ^ 2 * w₀ * q₁ * w₂ by ring]
  have hT4 : P * (((n : ℝ) / (RB2 : ℝ)) * q₁ * w₂) ≤ (n : ℝ) ^ 3 * w₀ * q₁ * w₂ := by
    have h1 : P * (((n : ℝ) / (RB2 : ℝ)) * q₁ * w₂) ≤ (n : ℝ) * ((n : ℝ) * q₁ * w₂) :=
      mul_le_mul hPowLeN (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDivRB2 hQ1Pos) hW2Pos)
        (by positivity) hnPos.le
    have h2 : (n : ℝ) * ((n : ℝ) * q₁ * w₂) * 1 ≤ (n : ℝ) * ((n : ℝ) * q₁ * w₂) * ((n : ℝ) * w₀) :=
      mul_le_mul_of_nonneg_left hNW0 (by positivity)
    linarith [show (n : ℝ) * ((n : ℝ) * q₁ * w₂) * ((n : ℝ) * w₀) = (n : ℝ) ^ 3 * w₀ * q₁ * w₂ by ring]
  have hT5 : P * (((n : ℝ) / (RB2 : ℝ)) * w₀) ≤ (n : ℝ) ^ 3 * w₀ * q₁ * w₂ := by
    have h1 : P * (((n : ℝ) / (RB2 : ℝ)) * w₀) ≤ ((n : ℝ) * q₁) * ((n : ℝ) * w₀) :=
      mul_le_mul hNQ1 (mul_le_mul_of_nonneg_right hDivRB2 hW0Pos) (by positivity) (by positivity)
    have h2 : (((n : ℝ) * q₁) * ((n : ℝ) * w₀)) * 1 ≤ (((n : ℝ) * q₁) * ((n : ℝ) * w₀)) * ((n : ℝ) * w₂) :=
      mul_le_mul_of_nonneg_left (le_trans hPowGe1 hNW2) (by positivity)
    linarith [show (((n : ℝ) * q₁) * ((n : ℝ) * w₀)) * ((n : ℝ) * w₂) = (n : ℝ) ^ 3 * w₀ * q₁ * w₂ by ring]
  have hT6 : P * (((n : ℝ) / (RB2 : ℝ)) * w₂) ≤ (n : ℝ) ^ 3 * w₀ * q₁ * w₂ := by
    have h1 : P * (((n : ℝ) / (RB2 : ℝ)) * w₂) ≤ ((n : ℝ) * q₁) * ((n : ℝ) * w₂) :=
      mul_le_mul hNQ1 (mul_le_mul_of_nonneg_right hDivRB2 hW2Pos) (by positivity) (by positivity)
    have h2 : (((n : ℝ) * q₁) * ((n : ℝ) * w₂)) * 1 ≤ (((n : ℝ) * q₁) * ((n : ℝ) * w₂)) * ((n : ℝ) * w₀) :=
      mul_le_mul_of_nonneg_left hNW0 (by positivity)
    linarith [show (((n : ℝ) * q₁) * ((n : ℝ) * w₂)) * ((n : ℝ) * w₀) = (n : ℝ) ^ 3 * w₀ * q₁ * w₂ by ring]
  have hT7 : P * ((((n : ℝ) / (RB2 : ℝ)) ^ 2) * w₀ * w₂) ≤ (n : ℝ) ^ 3 * w₀ * q₁ * w₂ := by
    have hSq : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hDivRB2 2
    have h1 : P * ((((n : ℝ) / (RB2 : ℝ)) ^ 2) * w₀ * w₂) ≤ ((n : ℝ) * q₁) * ((n : ℝ) ^ 2 * w₀ * w₂) :=
      mul_le_mul hNQ1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSq hW0Pos) hW2Pos)
        (by positivity) (by positivity)
    linarith [show ((n : ℝ) * q₁) * ((n : ℝ) ^ 2 * w₀ * w₂) = (n : ℝ) ^ 3 * w₀ * q₁ * w₂ by ring]
  have hBase7 : P * fourCycleBaseScale hn0 M_dir RB2 k midPlaced c₀ c₁ c₂ ≤
      7 * ((n : ℝ) ^ 3 * w₀ * q₁ * w₂) := by
    unfold fourCycleBaseScale; dsimp only
    have hExp : P * (1 + (n : ℝ) ^ 2 * w₀ * q₁ * w₂ + (n : ℝ) / (RB2 : ℝ) * (q₁ + 1) * (w₀ + w₂) +
        ((n : ℝ) / (RB2 : ℝ)) ^ 2 * w₀ * w₂) =
        P * 1 + P * ((n : ℝ) ^ 2 * w₀ * q₁ * w₂) +
        P * (((n : ℝ) / (RB2 : ℝ)) * q₁ * w₀) + P * (((n : ℝ) / (RB2 : ℝ)) * q₁ * w₂) +
        P * (((n : ℝ) / (RB2 : ℝ)) * w₀) + P * (((n : ℝ) / (RB2 : ℝ)) * w₂) +
        P * ((((n : ℝ) / (RB2 : ℝ)) ^ 2) * w₀ * w₂) := by ring
    change P * (1 + (n : ℝ) ^ 2 * w₀ * q₁ * w₂ + (n : ℝ) / (RB2 : ℝ) * (q₁ + 1) * (w₀ + w₂) +
        ((n : ℝ) / (RB2 : ℝ)) ^ 2 * w₀ * w₂) ≤ _
    rw [hExp]; linarith
  have hFactor : ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) =
      ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * P := by
    dsimp only [P]; rw [← Real.rpow_add hnPos]; congr 1; ring
  rw [hFactor, mul_assoc]
  have hM := mul_le_mul_of_nonneg_left hBase7 (Real.rpow_pos_of_pos hnPos (-(955 / 1000 : ℝ) * certEps0)).le
  have hNonneg : 0 ≤ (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * ((n : ℝ) ^ 3 * w₀ * q₁ * w₂) := by positivity
  linarith [show (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (7 * ((n : ℝ) ^ 3 * w₀ * q₁ * w₂)) = 7 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * ((n : ℝ) ^ 3 * w₀ * q₁ * w₂)) by ring,
    show 10 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 3) * w₀ * q₁ * w₂ = 10 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * ((n : ℝ) ^ 3 * w₀ * q₁ * w₂)) by ring]

/-- **Cone-Closing Pre-Extension Ratio (General & Band-1 Partner, `coneBaseScale_band1_div_normal_le`)**:
    For ANY `p₁ ≠ p₂`, `isPl 0 = false` (`q₀ ≥ n^{-(1 - 0.96 ε₀)}`), and `w₁ ∈ {1/n, q₁}` (`w₁ ≥ 1/n`):
    `n^{0.005 ε₀} * coneBaseScale ≤ 3 * n^{-0.955 ε₀} * n² * q₀ * w₁`! -/
theorem coneBaseScale_band1_div_normal_le {n M_dir RB2 k : ℕ} (hn : 1 ≤ n) (hRB2 : 1 ≤ RB2)
    (p₁ p₂ : Fin n × Fin n) (isPl : Fin 2 → Bool)
    (c₀ c₁ : PaperRefinedCell certScheduleBaseActual.R0)
    (hIsPl0 : isPl 0 = false)
    (hQ₀ : (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c₀)
    (hQ₁ : isPl 1 = false →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c₁) :
    let hn0 : 0 < n := by omega
    let q₀ : ℝ := concreteQSlCell hn0 M_dir RB2 k c₀
    let w₁ : ℝ := if isPl 1 then 1 / (n : ℝ) else concreteQSlCell hn0 M_dir RB2 k c₁
    ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * coneBaseScale hn0 M_dir RB2 k p₁ p₂ isPl c₀ c₁ ≤
      3 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2) * q₀ * w₁ := by
  intro hn0 q₀ w₁
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hEpsLt1 : certEps0 < 1 := by unfold certEps0; norm_num
  set P : ℝ := (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0)
  have hPowGe1 : (1 : ℝ) ≤ P := Real.one_le_rpow hn1 (by positivity)
  have hPowLeN : P ≤ (n : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (show (96 / 100 : ℝ) * certEps0 ≤ 1 by linarith)
  have hNQ0 : P ≤ (n : ℝ) * q₀ := by
    have hEq : P = (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
      dsimp only [P]
      conv_lhs => rw [show (96 / 100 : ℝ) * certEps0 = 1 + -(1 - (96 / 100 : ℝ) * certEps0) by ring]
      rw [Real.rpow_add hnPos, Real.rpow_one]
    rw [hEq]; exact mul_le_mul_of_nonneg_left hQ₀ hnPos.le
  have hNW1 : (1 : ℝ) ≤ (n : ℝ) * w₁ := by
    dsimp only [w₁]; split_ifs with h
    · rw [mul_one_div_cancel hnPos.ne']
    · have hEq : P = (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
        dsimp only [P]
        conv_lhs => rw [show (96 / 100 : ℝ) * certEps0 = 1 + -(1 - (96 / 100 : ℝ) * certEps0) by ring]
        rw [Real.rpow_add hnPos, Real.rpow_one]
      exact le_trans hPowGe1 (hEq ▸ mul_le_mul_of_nonneg_left (hQ₁ (Bool.eq_false_iff.mpr h)) hnPos.le)
  have hQ0Pos : 0 ≤ q₀ := (Real.exp_pos _).le
  have hW1Pos : 0 ≤ w₁ := by dsimp only [w₁]; split_ifs; positivity; exact (Real.exp_pos _).le
  set rL : ℕ := max 1 (rInfVec (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))))
  have hMinGe1 : (1 : ℝ) ≤ ((min RB2 rL : ℕ) : ℝ) := by
    have : 1 ≤ min RB2 rL := le_min hRB2 (le_max_left _ _)
    exact_mod_cast this
  have hDivMin : (n : ℝ) / ((min RB2 rL : ℕ) : ℝ) ≤ (n : ℝ) := div_le_self hnPos.le hMinGe1
  have hDivRB2 : (n : ℝ) / (RB2 : ℝ) ≤ (n : ℝ) := div_le_self hnPos.le hRB2Ge1
  have hT1 : P * 1 ≤ (n : ℝ) ^ 2 * q₀ * w₁ := by
    have h := mul_le_mul hNQ0 hNW1 zero_le_one (by positivity)
    linarith [show ((n : ℝ) * q₀) * ((n : ℝ) * w₁) = (n : ℝ) ^ 2 * q₀ * w₁ by ring]
  have hT2 : P * (((n : ℝ) / ((min RB2 rL : ℕ) : ℝ)) * q₀ * w₁) ≤ (n : ℝ) ^ 2 * q₀ * w₁ := by
    have h := mul_le_mul hPowLeN (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDivMin hQ0Pos) hW1Pos)
      (by positivity) hnPos.le
    linarith [show (n : ℝ) * ((n : ℝ) * q₀ * w₁) = (n : ℝ) ^ 2 * q₀ * w₁ by ring]
  have hT3 : P * (((n : ℝ) / (RB2 : ℝ)) * w₁) ≤ (n : ℝ) ^ 2 * q₀ * w₁ := by
    have h := mul_le_mul hNQ0 (mul_le_mul_of_nonneg_right hDivRB2 hW1Pos) (by positivity) (by positivity)
    linarith [show ((n : ℝ) * q₀) * ((n : ℝ) * w₁) = (n : ℝ) ^ 2 * q₀ * w₁ by ring]
  have hBase3 : P * coneBaseScale hn0 M_dir RB2 k p₁ p₂ isPl c₀ c₁ ≤ 3 * ((n : ℝ) ^ 2 * q₀ * w₁) := by
    unfold coneBaseScale; dsimp only
    rw [if_neg (by simp [hIsPl0])]
    change P * (1 + (n : ℝ) / ((min RB2 rL : ℕ) : ℝ) * q₀ * w₁ + (n : ℝ) / (RB2 : ℝ) * w₁) ≤ _
    have hExp : P * (1 + (n : ℝ) / ((min RB2 rL : ℕ) : ℝ) * q₀ * w₁ + (n : ℝ) / (RB2 : ℝ) * w₁) =
        P * 1 + P * (((n : ℝ) / ((min RB2 rL : ℕ) : ℝ)) * q₀ * w₁) + P * (((n : ℝ) / (RB2 : ℝ)) * w₁) := by ring
    rw [hExp]; linarith
  have hFactor : ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) =
      ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * P := by
    dsimp only [P]; rw [← Real.rpow_add hnPos]; congr 1; ring
  rw [hFactor, mul_assoc]
  have hM := mul_le_mul_of_nonneg_left hBase3 (Real.rpow_pos_of_pos hnPos (-(955 / 1000 : ℝ) * certEps0)).le
  linarith [show (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (3 * ((n : ℝ) ^ 2 * q₀ * w₁)) = 3 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2) * q₀ * w₁ by ring]

/-- **Boundary-Line Cone-Closing Ratio (`coneBaseScale_bdy_div_normal_le`)**:
    For a valid boundary line `L₁` with `(bdyLineHeight L₁ : ℝ) + 1 ≤ 2 * n^{0.20 ε₀}`:
    `n^{0.005 ε₀} * coneBaseScale ≤ 6 * n^{-0.755 ε₀} * (n² / (h₁ + 1)) * q₀ * q₁`! -/
theorem coneBaseScale_bdy_div_normal_le {n M_dir RB2 k : ℕ} (hn : 1 ≤ n) (hRB2 : 1 ≤ RB2)
    (L₁ : Band3BdyLineIdx n) (hHLe : (bdyLineHeight L₁ : ℝ) + 1 ≤ 2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (c₀ c₁ : PaperRefinedCell certScheduleBaseActual.R0)
    (hQ₀ : (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c₀)
    (hQ₁ : (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c₁) :
    let hn0 : 0 < n := by omega
    ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
        coneBaseScale hn0 M_dir RB2 k L₁.1 L₁.2 (fun _ => false) c₀ c₁ ≤
      6 * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) *
        ((n : ℝ) ^ 2 / ((bdyLineHeight L₁ : ℝ) + 1)) *
        concreteQSlCell hn0 M_dir RB2 k c₀ * concreteQSlCell hn0 M_dir RB2 k c₁ := by
  intro hn0
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have h1 := coneBaseScale_band1_div_normal_le hn hRB2 L₁.1 L₁.2 (fun _ => false) c₀ c₁ rfl hQ₀ (fun _ => hQ₁)
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  set h1R : ℝ := (bdyLineHeight L₁ : ℝ) + 1
  have hh1Pos : 0 < h1R := by dsimp only [h1R]; positivity
  have hPowComb : ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * (2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0)) =
      2 * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) := by
    calc _ = 2 * (((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0)) := by ring
      _ = 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0 + (20 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]
      _ = _ := by congr 2; ring
  have hRewrite : 3 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2) *
        concreteQSlCell hn0 M_dir RB2 k c₀ * concreteQSlCell hn0 M_dir RB2 k c₁ =
      3 * (((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * h1R) *
        ((n : ℝ) ^ 2 / h1R) * concreteQSlCell hn0 M_dir RB2 k c₀ * concreteQSlCell hn0 M_dir RB2 k c₁ := by
    field_simp [hh1Pos.ne'] <;> ring
  refine le_trans h1 ?_
  rw [hRewrite]
  have hScale : ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * h1R ≤
      2 * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) :=
    hPowComb ▸ mul_le_mul_of_nonneg_left hHLe (Real.rpow_pos_of_pos hnPos _).le
  have hTailNN : 0 ≤ ((n : ℝ) ^ 2 / h1R) * concreteQSlCell hn0 M_dir RB2 k c₀ *
      concreteQSlCell hn0 M_dir RB2 k c₁ :=
    mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
  calc _ ≤ 3 * (2 * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0))) *
        (((n : ℝ) ^ 2 / h1R) * concreteQSlCell hn0 M_dir RB2 k c₀ * concreteQSlCell hn0 M_dir RB2 k c₁) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScale (by norm_num : (0 : ℝ) ≤ 3)) hTailNN
          linarith
    _ = _ := by ring

/-! ### 2. Dynamic Rooted-Chain Pinning & Block-Enhanced Segment Walk (`StkResIdx`) -/

/-- State membership predicate at tick `k₀` for a template whose already-frozen placed midpoint
    indices are `P_old ⊆ Fin m`: slots in `P_old` must lie in `st.placed`, all other non-pinned
    slots (including spine vertices, template-open midpoints, AND newly turning-on midpoints
    `P_new`) must lie in `st.openSet`! -/
def IsSlotActiveAt {n R0 m : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (P_old : Finset (Fin m)) (i : Fin (2 * m + 1)) (pt : Fin n × Fin n) : Prop :=
  if ∃ j ∈ P_old, i = midSlot j then pt ∈ st.placed else pt ∈ st.openSet

/-- Matching per-slot scale weight at tick `k₀`: `1 / n` on `P_old` midpoints, `qSl(k₀, cell)` elsewhere! -/
noncomputable def slotWtAt {n : ℕ} (hn : 0 < n) (M_dir RB2 k m_micro D₀ m : ℕ)
    (P_old : Finset (Fin m))
    (reg : Fin (2 * m + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (i : Fin (2 * m + 1)) : ℝ :=
  if ∃ j ∈ P_old, i = midSlot j then (1 : ℝ) / (n : ℝ)
  else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg i))

lemma slotWtAt_pos {n : ℕ} (hn : 0 < n) (M_dir RB2 k m_micro D₀ m : ℕ)
    (P_old : Finset (Fin m))
    (reg : Fin (2 * m + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (i : Fin (2 * m + 1)) :
    0 < slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i := by
  unfold slotWtAt; split_ifs
  · positivity
  · exact Real.exp_pos _

lemma slotWtAt_spineSlot {n : ℕ} (hn : 0 < n) (M_dir RB2 k m_micro D₀ m : ℕ)
    (P_old : Finset (Fin m))
    (reg : Fin (2 * m + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (j : Fin (m + 1)) :
    slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg (spineSlot j) =
      concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg (spineSlot j))) := by
  unfold slotWtAt; rw [if_neg]; rintro ⟨j', _, hEq⟩
  have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega

lemma isSlotActiveAt_spineSlot {n R0 m : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (P_old : Finset (Fin m)) (j : Fin (m + 1)) (pt : Fin n × Fin n) :
    IsSlotActiveAt st P_old (spineSlot j) pt ↔ pt ∈ st.openSet := by
  unfold IsSlotActiveAt; rw [if_neg]; rintro ⟨j', _, hEq⟩
  have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega

lemma isSlotActiveAt_midSlot {n R0 m : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (P_old : Finset (Fin m)) (j : Fin m) (pt : Fin n × Fin n) :
    IsSlotActiveAt st P_old (midSlot j) pt ↔ (if j ∈ P_old then pt ∈ st.placed else pt ∈ st.openSet) := by
  unfold IsSlotActiveAt
  have hIff : (∃ j' ∈ P_old, midSlot j = midSlot j') ↔ j ∈ P_old := by
    constructor
    · rintro ⟨j', hj', hEq⟩
      have : j = j' := Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega)
      exact this ▸ hj'
    · intro hj; exact ⟨j, hj, rfl⟩
  simp [hIff]

lemma slotWtAt_midSlot {n : ℕ} (hn : 0 < n) (M_dir RB2 k m_micro D₀ m : ℕ)
    (P_old : Finset (Fin m))
    (reg : Fin (2 * m + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (j : Fin m) :
    slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg (midSlot j) =
      if j ∈ P_old then (1 : ℝ) / (n : ℝ)
      else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg (midSlot j))) := by
  unfold slotWtAt
  have hIff : (∃ j' ∈ P_old, midSlot j = midSlot j') ↔ j ∈ P_old := by
    constructor
    · rintro ⟨j', hj', hEq⟩
      have : j = j' := Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega)
      exact this ▸ hj'
    · intro hj; exact ⟨j, hj, rfl⟩
  simp [hIff]

/-- Pure rooted-walk geometric family of length `r` starting at `a` with per-slot regions `reg`. -/
noncomputable def geoWalkFamily {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ r : ℕ)
    (a : Fin n × Fin n)
    (reg : Fin (2 * r + 1) → Band3RegionRes R0 M_dir m_micro D₀) :
    Finset (Fin (2 * r + 1) → Fin n × Fin n) :=
  Finset.univ.filter fun f =>
    Function.Injective f ∧
    f (spineSlot (0 : Fin (r + 1))) = a ∧
    (∀ i : Fin (2 * r + 1), i.1 ≠ 0 → f i ∈ band3RegionResPts hn R0 M_dir hm D₀ (reg i)) ∧
    (∀ j : Fin r,
      Collinear (Process.toZ (f (spineSlot j.castSucc)))
        (Process.toZ (f (midSlot j))) (Process.toZ (f (spineSlot j.succ))) ∧
      RB2 < bdyLineHeight (f (spineSlot j.castSucc), f (spineSlot j.succ))) ∧
    (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ →
      ¬ Collinear (Process.toZ (f (spineSlot j₁.castSucc)))
          (Process.toZ (f (spineSlot j₁.succ))) (Process.toZ (f (spineSlot j₂.castSucc))) ∨
      ¬ Collinear (Process.toZ (f (spineSlot j₁.castSucc)))
          (Process.toZ (f (spineSlot j₁.succ))) (Process.toZ (f (spineSlot j₂.succ))))

/-- Non-root unpinned slot index set `[1, 2*r] \ midSlot(S)`. -/
def walkFreeSlots {r : ℕ} (S : Finset (Fin r)) : Finset (Fin (2 * r + 1)) :=
  (Finset.univ : Finset (Fin (2 * r + 1))).filter fun i =>
    i.1 ≠ 0 ∧ ∀ j ∈ S, i ≠ midSlot j

/-- **DYNAMIC DEPTH-1 MICRO-PRESERVING PINNING (`card_stkBase_depth1_pin_le`)**:
    For depth-1 `StkResIdx` (`r.len.1 = 0`) at `k > 0`, pinning the unique midpoint `0` to `x₀`
    preserves `1 / (m_micro * RB2)` on micro-subcells! -/
theorem card_stkBase_depth1_pin_le {n M_dir RB2 R_bdy m_micro D₀ M_stk k : ℕ}
    (hn : 0 < n) (hRB2 : 0 < RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hHS : HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (hLen0 : r.len.1 = 0)
    (hLive2 : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region ⟨2, by omega⟩)))
    (hEx2 : k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region ⟨2, by omega⟩)))
    (x₀ : Fin n × Fin n) :
    (((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
        f ⟨2, by omega⟩ ∈ st.openSet ∧
        f (midSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1))) = x₀).card : ℝ) ≤
      (if (r.template.region ⟨2, by omega⟩).1.isRight then
        64 * ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2, by omega⟩))
       else
        64 * ((n : ℝ) / (RB2 : ℝ)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2, by omega⟩))) := by
  set F := (stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
    f ⟨2, by omega⟩ ∈ st.openSet ∧ f (midSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1))) = x₀
  by_cases hEmp : F = ∅
  · rw [hEmp, Finset.card_empty, Nat.cast_zero]
    have hQ0 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2, by omega⟩)) := (Real.exp_pos _).le
    split_ifs <;> positivity
  · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
    have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
    have hf00 : f₀ (midSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1))) = x₀ := (Finset.mem_filter.mp hf₀).2.2
    have hNe : r.root ≠ x₀ := fun h => by
      have := congrArg Fin.val (hG0.1 (hG0.2.1.trans (h.trans hf00.symm)))
      simp only [spineSlot, midSlot, Fin.val_zero, Fin.val_mk] at this; omega
    have hZNe : f₀ ⟨2, by omega⟩ ≠ r.root := fun h => by
      have := congrArg Fin.val (hG0.1 (h.trans hG0.2.1.symm)); simp only [spineSlot, Fin.val_zero, Fin.val_mk] at this; omega
    have hHS0 : RB2 < rInfVec (primVec ((x₀.1 : ℤ) - (r.root.1 : ℤ), (x₀.2 : ℤ) - (r.root.2 : ℤ))) := by
      have hT0 := hG0.2.2.2.2.1 ⟨0, by omega⟩
      have h0 : spineSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)).castSucc = spineSlot (0 : Fin (r.len.1 + 2)) := rfl
      have h2 : spineSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)).succ = ⟨2, by omega⟩ := Fin.ext rfl
      rw [h0, hG0.2.1, h2, hf00] at hT0
      rw [primVec_collinear_rInfVec_eq hNe.symm hZNe hT0.1]
      exact hT0.2
    have hInj : Set.InjOn (fun f : Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n => f ⟨2, by omega⟩) (F : Set _) := by
      intro f₁ hf₁ f₂ hf₂ hEq
      have hR1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2.2.1
      have hR2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2.2.1
      have hM1 := (Finset.mem_filter.mp hf₁).2.2
      have hM2 := (Finset.mem_filter.mp hf₂).2.2
      funext i
      have hi : i.1 < 3 := by have := i.2; omega
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h0 | h1 | h2
      · have hiE : i = spineSlot (0 : Fin (r.len.1 + 2)) := Fin.ext h0; rw [hiE, hR1, hR2]
      · have hiE : i = midSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)) := Fin.ext h1; rw [hiE, hM1, hM2]
      · have hiE : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hiE]; exact hEq
    have hSub : F.image (fun f => f ⟨2, by omega⟩) ⊆
        st.openSet ∩ primLinePts r.root x₀ ∩
          band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ (r.template.region ⟨2, by omega⟩) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨f, hf, rfl⟩
      have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      have hOp := (Finset.mem_filter.mp hf).2.1
      have hMf := (Finset.mem_filter.mp hf).2.2
      have hT0 := (hGf.2.2.2.2.1 ⟨0, by omega⟩).1
      have h0 : spineSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)).castSucc = spineSlot (0 : Fin (r.len.1 + 2)) := rfl
      have h2 : spineSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)).succ = ⟨2, by omega⟩ := Fin.ext rfl
      rw [h0, hGf.2.1, hMf, h2] at hT0
      exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hOp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT0⟩⟩,
        hGf.2.2.1 ⟨2, by omega⟩ (by simp)⟩
    have hC : F.card ≤ (st.openSet ∩ primLinePts r.root x₀ ∩
        band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ (r.template.region ⟨2, by omega⟩)).card := by
      rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
    exact le_trans (by exact_mod_cast hC)
      (open_primLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
        hNe hHS0 _ hLive2 hEx2).1

set_option maxHeartbeats 800000 in
/-- **SIMPLE DYNAMIC ROOTED-WALK PINNING (`card_walk_pin_simple_le`)**:
    For ANY `r ≥ 0`, root `a ∉ st.placed`, `P_old`, `S ⊆ Fin r` (`Disjoint P_old S`),
    gives `(max 64 C_stk1)^r * (1 / RB2)^|S| * ((n² ln n)^r / n^|S|) * ∏_{i ∈ walkFreeSlots S} w_i`! -/
theorem card_walk_pin_simple_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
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
    let C_w : ℝ := max 64 C_stk1
    ∀ (r : ℕ) (a : Fin n × Fin n), a ∉ st.placed →
      ∀ (P_old S : Finset (Fin r))
        (reg : Fin (2 * r + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀),
        (∀ i ∈ walkFreeSlots S, ¬ (∃ j ∈ P_old, i = midSlot j) →
          paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg i)) ∧
          k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg i))) →
        ∀ (ψ : Fin r → Fin n × Fin n),
          (((geoWalkFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ r a reg).filter fun f =>
              (∀ i ∈ walkFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧
              (∀ j ∈ S, f (midSlot j) = ψ j)).card : ℝ) ≤
            (C_w ^ r) * ((1 / (RB2 : ℝ)) ^ S.card) *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r / ((n : ℝ) ^ S.card)) *
              ∏ i ∈ walkFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ r P_old reg i := by
  intro hn C_w
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith
  have hCw64 : (64 : ℝ) ≤ C_w := le_max_left _ _
  have hCwStk : C_stk1 ≤ C_w := le_max_right _ _
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) hCw64
  intro r
  induction r with
  | zero =>
    intro a _ P_old S reg _ ψ
    have hSEmp : S = ∅ := Finset.eq_empty_of_isEmpty S
    have hWEmp : walkFreeSlots S = ∅ := by
      ext i; simp only [walkFreeSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h0, _⟩; have := i.2; omega
    rw [hWEmp, hSEmp, Finset.card_empty, pow_zero, pow_zero, pow_zero, pow_zero, div_one, Finset.prod_empty]
    simp only [mul_one, one_mul]
    have hLe1 : ((geoWalkFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ 0 a reg).filter fun f =>
        (∀ i ∈ (∅ : Finset (Fin 1)), IsSlotActiveAt st P_old i (f i)) ∧
        (∀ j ∈ (∅ : Finset (Fin 0)), f (midSlot j) = ψ j)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro f₁ hf₁ f₂ hf₂; funext i
      have hi : i = spineSlot (0 : Fin 1) := Fin.ext (by have := i.2; dsimp [spineSlot]; omega)
      rw [hi]
      exact ((Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2.2.1).trans
        ((Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2.2.1).symm
    exact_mod_cast hLe1
  | succ r' ih =>
    intro a ha P_old S reg hLive ψ
    set F := (geoWalkFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ (r' + 1) a reg).filter fun f =>
      (∀ i ∈ walkFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧ (∀ j ∈ S, f (midSlot j) = ψ j)
    let P_pre : Finset (Fin r') := Finset.univ.filter fun j => j.castSucc ∈ P_old
    let S_pre : Finset (Fin r') := Finset.univ.filter fun j => j.castSucc ∈ S
    let reg_pre : Fin (2 * r' + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀ :=
      fun i => reg ⟨i.1, by have := i.2; omega⟩
    let ψ_pre : Fin r' → Fin n × Fin n := fun j => ψ j.castSucc
    let jL : Fin (r' + 1) := Fin.last r'
    let spPrev : Fin (2 * (r' + 1) + 1) := spineSlot jL.castSucc
    let midL : Fin (2 * (r' + 1) + 1) := midSlot jL
    let spL : Fin (2 * (r' + 1) + 1) := spineSlot jL.succ
    let preOf : (Fin (2 * (r' + 1) + 1) → Fin n × Fin n) → (Fin (2 * r' + 1) → Fin n × Fin n) :=
      fun f i => f ⟨i.1, by have := i.2; omega⟩
    let F_pre := (geoWalkFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ r' a reg_pre).filter fun g =>
      (∀ i ∈ walkFreeSlots S_pre, IsSlotActiveAt st P_pre i (g i)) ∧ (∀ j ∈ S_pre, g (midSlot j) = ψ_pre j)
    have hLivePre : ∀ i ∈ walkFreeSlots S_pre, ¬ (∃ j ∈ P_pre, i = midSlot j) →
        paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg_pre i)) ∧
        k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg_pre i)) := by
      intro i hi hNotPl
      have hi' : (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1)) ∈ walkFreeSlots S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1, fun j hj hEq => ?_⟩
        have hjLt : j.1 < r' := by
          have hV := congrArg Fin.val hEq; dsimp [midSlot] at hV; have := i.2; omega
        have hjIn : (⟨j.1, hjLt⟩ : Fin r') ∈ S_pre :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by convert hj using 1; exact Fin.ext rfl)⟩
        exact (Finset.mem_filter.mp hi).2.2 ⟨j.1, hjLt⟩ hjIn
          (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
      refine hLive ⟨i.1, by have := i.2; omega⟩ hi' ?_
      rintro ⟨j, hjP, hEq⟩
      have hjLt : j.1 < r' := by
        have hV := congrArg Fin.val hEq; dsimp [midSlot] at hV; have := i.2; omega
      exact hNotPl ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by convert hjP using 1; exact Fin.ext rfl)⟩,
        Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
    have hPreMem : ∀ f ∈ F, preOf f ∈ F_pre := by
      intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfPin⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hRoot, hReg, hTrip, hDist⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hRoot, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro i₁ i₂ hEq; have := congrArg Fin.val (hInj hEq); dsimp at this; exact Fin.ext this
      · intro i hi0; exact hReg ⟨i.1, by have := i.2; omega⟩ hi0
      · intro j; exact hTrip j.castSucc
      · intro j₁ j₂ hne; exact hDist j₁.castSucc j₂.castSucc (fun h => hne (Fin.castSucc_injective _ h))
      · intro i hi
        have hi' : (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1)) ∈ walkFreeSlots S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1, fun j hj hEq => ?_⟩
          have hjLt : j.1 < r' := by
            have hV := congrArg Fin.val hEq; dsimp [midSlot] at hV; have := i.2; omega
          have hjIn : (⟨j.1, hjLt⟩ : Fin r') ∈ S_pre :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by convert hj using 1; exact Fin.ext rfl)⟩
          exact (Finset.mem_filter.mp hi).2.2 ⟨j.1, hjLt⟩ hjIn
            (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
        have hA := hfAct ⟨i.1, by have := i.2; omega⟩ hi'
        have hIff : (∃ j ∈ P_pre, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1)) = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨j.castSucc, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot])⟩
          · rintro ⟨j, hj, hEq⟩
            have hjLt : j.1 < r' := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
            exact ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by convert hj using 1; exact Fin.ext rfl)⟩,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
        unfold IsSlotActiveAt at hA ⊢; dsimp only [preOf]; simp only [hIff]; exact hA
      · intro j hj; exact hfPin j.castSucc (Finset.mem_filter.mp hj).2
    have hIH := ih a ha P_pre S_pre reg_pre hLivePre ψ_pre
    have hPart : (F.card : ℝ) ≤ ∑ g ∈ F_pre, ((F.filter fun f => preOf f = g).card : ℝ) := by
      have hSub : F ⊆ F_pre.biUnion (fun g => F.filter fun f => preOf f = g) := fun f hf =>
        Finset.mem_biUnion.mpr ⟨preOf f, hPreMem f hf, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    -- Last spine vertex of `g ∈ F_pre` is NOT in `st.placed`!
    have hLastNotPl : ∀ g ∈ F_pre, g (spineSlot (Fin.last r')) ∉ st.placed := fun g hg => by
      by_cases hr0 : r' = 0
      · subst hr0
        have hR : g (spineSlot (Fin.last 0)) = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2.2.1
        rw [hR]; exact ha
      · have hMem : spineSlot (Fin.last r') ∈ walkFreeSlots S_pre := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [spineSlot]; omega, fun j _ hEq => ?_⟩
          have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega
        have hOp := (isSlotActiveAt_spineSlot st P_pre (Fin.last r') _).mp ((Finset.mem_filter.mp hg).2.1 _ hMem)
        exact Finset.disjoint_left.mp hDisj hOp
    -- Check `spL ∈ walkFreeSlots S` and live:
    have hSpLMem : spL ∈ walkFreeSlots S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [spL, spineSlot]; omega, fun j _ hEq => ?_⟩
      have := congrArg Fin.val hEq; dsimp [spL, spineSlot, midSlot] at this; omega
    have hSpLLive := hLive spL hSpLMem (by
      rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spL, spineSlot, midSlot] at this; omega)
    -- Product splitting on `walkFreeSlots S`:
    have hProdPreEq : (∏ i ∈ walkFreeSlots S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ r' P_pre reg_pre i) =
        ∏ i ∈ (walkFreeSlots S_pre).image (fun i : Fin (2 * r' + 1) => (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1))),
          slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg i := by
      rw [Finset.prod_image (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hIff : (∃ j ∈ P_pre, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1)) = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨j.castSucc, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot])⟩
        · rintro ⟨j, hj, hEq⟩
          have hjLt : j.1 < r' := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
          exact ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by convert hj using 1; exact Fin.ext rfl)⟩,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
      unfold slotWtAt; dsimp only [reg_pre]; simp only [hIff]
    by_cases hjL : jL ∈ S
    · -- `jL ∈ S`: `f midL = ψ jL` is PINNED, `f spL ∈ st.openSet ∩ primLinePts z_r' (ψ jL) ∩ reg spL`!
      have hCardS : S.card = S_pre.card + 1 := by
        have hEq : S = insert jL (S_pre.image Fin.castSucc) := by
          ext j; simp only [Finset.mem_insert, Finset.mem_image, S_pre, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hj
            by_cases hE : j = jL
            · exact Or.inl hE
            · have hLt : j.1 < r' := by have := j.2; have hNeV : j.1 ≠ r' := fun h => hE (Fin.ext (by simpa [jL] using h)); omega
              exact Or.inr ⟨⟨j.1, hLt⟩, (by convert hj using 1; exact Fin.ext rfl), Fin.ext rfl⟩
          · rintro (rfl | ⟨j', hj', rfl⟩); exact hjL; exact hj'
        rw [hEq, Finset.card_insert_of_notMem (by
          intro hIn; rcases Finset.mem_image.mp hIn with ⟨j', _, hEq'⟩
          have := congrArg Fin.val hEq'; dsimp [jL] at this; have := j'.2; omega),
          Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
      have hWalkEq : walkFreeSlots S = insert spL ((walkFreeSlots S_pre).image
          (fun i : Fin (2 * r' + 1) => (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1)))) := by
        ext i; simp only [walkFreeSlots, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hi0, hiS⟩
          by_cases hE : i = spL
          · exact Or.inl hE
          · have hNeMid : i ≠ midL := hiS jL hjL
            have hiLt : i.1 < 2 * r' + 1 := by
              have h1 : i.1 ≠ 2 * r' + 2 := fun h => hE (Fin.ext (by dsimp [spL, spineSlot, jL]; omega))
              have h2 : i.1 ≠ 2 * r' + 1 := fun h => hNeMid (Fin.ext (by dsimp [midL, midSlot, jL]; omega))
              have := i.2; omega
            refine Or.inr ⟨⟨i.1, hiLt⟩, ⟨hi0, fun j hj hEq => hiS j.castSucc (Finset.mem_filter.mp hj).2
              (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))⟩, Fin.ext rfl⟩
        · rintro (rfl | ⟨i', ⟨hi0, hiS⟩, rfl⟩)
          · exact ⟨by dsimp [spL, spineSlot]; omega, fun j _ hEq => by
              have := congrArg Fin.val hEq; dsimp [spL, spineSlot, midSlot] at this; omega⟩
          · refine ⟨hi0, fun j hj hEq => ?_⟩
            have hjLt : j.1 < r' := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i'.2; omega
            exact hiS ⟨j.1, hjLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by convert hj using 1; exact Fin.ext rfl)⟩)
              (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
      have hProdSplit : (∏ i ∈ walkFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg i) =
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg spL)) *
          ∏ i ∈ walkFreeSlots S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ r' P_pre reg_pre i := by
        rw [hWalkEq, Finset.prod_insert (by
          intro hIn; rcases Finset.mem_image.mp hIn with ⟨i', _, hEq⟩
          have := congrArg Fin.val hEq; dsimp [spL, spineSlot, jL] at this; have := i'.2; omega),
          ← hProdPreEq, slotWtAt_spineSlot]
      have hFib : ∀ g ∈ F_pre, ((F.filter fun f => preOf f = g).card : ℝ) ≤
          C_w * (1 / (RB2 : ℝ)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / (n : ℝ)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg spL)) := fun g _ => by
        set Fib := F.filter fun f => preOf f = g
        by_cases hEmp : Fib = ∅
        · rw [hEmp, Finset.card_empty, Nat.cast_zero]
          have hQ0 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg spL)) := (Real.exp_pos _).le
          positivity
        · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
          have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).1).2
          have hPre0 := (Finset.mem_filter.mp hf₀).2
          set zPrev := g (spineSlot (Fin.last r'))
          have hf0Prev : f₀ spPrev = zPrev := by
            have h := congrFun hPre0 (spineSlot (Fin.last r'))
            dsimp only [preOf] at h; convert h using 2; exact Fin.ext (by simp [spPrev, spineSlot, jL])
          have hf0Mid : f₀ midL = ψ jL := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2 jL hjL
          have hNe : zPrev ≠ ψ jL := fun h => by
            have := congrArg Fin.val (hG0.1 (hf0Prev.trans (h.trans hf0Mid.symm)))
            dsimp [spPrev, midL, spineSlot, midSlot, jL] at this; omega
          have hZNe : f₀ spL ≠ zPrev := fun h => by
            have := congrArg Fin.val (hG0.1 (h.trans hf0Prev.symm))
            dsimp [spL, spPrev, spineSlot, jL] at this; omega
          have hHS0 : RB2 < rInfVec (primVec (((ψ jL).1 : ℤ) - (zPrev.1 : ℤ), ((ψ jL).2 : ℤ) - (zPrev.2 : ℤ))) := by
            have hT := hG0.2.2.2.1 jL
            change Collinear (Process.toZ (f₀ spPrev)) (Process.toZ (f₀ midL)) (Process.toZ (f₀ spL)) ∧
              RB2 < bdyLineHeight (f₀ spPrev, f₀ spL) at hT
            rw [hf0Prev, hf0Mid] at hT
            rw [primVec_collinear_rInfVec_eq hNe.symm hZNe hT.1]
            exact hT.2
          have hInj : Set.InjOn (fun f : Fin (2 * (r' + 1) + 1) → Fin n × Fin n => f spL) (Fib : Set _) := by
            intro f₁ hf₁ f₂ hf₂ hEq
            have hp1 := (Finset.mem_filter.mp hf₁).2; have hp2 := (Finset.mem_filter.mp hf₂).2
            have hm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2.2 jL hjL
            have hm2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2.2 jL hjL
            funext i
            by_cases hLt : i.1 < 2 * r' + 1
            · exact (congrFun hp1 ⟨i.1, hLt⟩).trans (congrFun hp2 ⟨i.1, hLt⟩).symm
            · have hi : i.1 = 2 * r' + 1 ∨ i.1 = 2 * r' + 2 := by have := i.2; omega
              rcases hi with h1 | h2
              · have : i = midL := Fin.ext (by dsimp [midL, midSlot, jL]; omega); rw [this, hm1, hm2]
              · have : i = spL := Fin.ext (by dsimp [spL, spineSlot, jL]; omega); rw [this]; exact hEq
          have hSub : Fib.image (fun f => f spL) ⊆
              st.openSet ∩ primLinePts zPrev (ψ jL) ∩
                band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ (reg spL) := by
            intro z hz; rcases Finset.mem_image.mp hz with ⟨f, hf, rfl⟩
            have hfF := (Finset.mem_filter.mp hf).1
            have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2
            have hOp := (isSlotActiveAt_spineSlot st P_old jL.succ _).mp ((Finset.mem_filter.mp hfF).2.1 spL hSpLMem)
            have hPreF : f spPrev = zPrev := by
              have h := congrFun (Finset.mem_filter.mp hf).2 (spineSlot (Fin.last r'))
              dsimp only [preOf] at h; convert h using 2; exact Fin.ext (by simp [spPrev, spineSlot, jL])
            have hMidF : f midL = ψ jL := (Finset.mem_filter.mp hfF).2.2 jL hjL
            have hCol := (hGf.2.2.2.1 jL).1
            change Collinear (Process.toZ (f spPrev)) (Process.toZ (f midL)) (Process.toZ (f spL)) at hCol
            rw [hPreF, hMidF] at hCol
            exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hOp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩⟩,
              hGf.2.2.1 spL (by dsimp [spL, spineSlot]; omega)⟩
          have hC : Fib.card ≤ (st.openSet ∩ primLinePts zPrev (ψ jL) ∩
              band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ (reg spL)).card := by
            rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
          have hOpenBd := (open_primLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
            hMomMicro hMomBdy hNe hHS0 (reg spL) hSpLLive.1 hSpLLive.2).1
          have h64 : ((Fib.card : ℝ)) ≤ 64 * ((n : ℝ) / (RB2 : ℝ)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg spL)) := by
            refine le_trans (by exact_mod_cast hC) (le_trans hOpenBd ?_)
            split_ifs
            · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              apply div_le_div_of_nonneg_left hnPos.le hRB2Pos
              have hm1 : (1 : ℝ) ≤ (m_micro : ℝ) := by exact_mod_cast hm
              nlinarith
            · exact le_rfl
          have hStep : 64 * ((n : ℝ) / (RB2 : ℝ)) ≤
              C_w * (1 / (RB2 : ℝ)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / (n : ℝ)) := by
            have hEq : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) / (n : ℝ) = (n : ℝ) * Real.log (n : ℝ) := by
              field_simp [hnPos.ne']
            rw [hEq]
            have h1 : 64 * ((n : ℝ) / (RB2 : ℝ)) = 64 * (1 / (RB2 : ℝ)) * ((n : ℝ) * 1) := by ring
            rw [h1]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hCw64 (by positivity))
              (mul_le_mul_of_nonneg_left hLogGe1 hnPos.le) (by positivity) (by positivity)
          exact le_trans h64 (mul_le_mul_of_nonneg_right hStep (Real.exp_pos _).le)
      calc (F.card : ℝ)
          ≤ ∑ _g ∈ F_pre, (C_w * (1 / (RB2 : ℝ)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / (n : ℝ)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg spL))) :=
            le_trans hPart (Finset.sum_le_sum hFib)
        _ = (F_pre.card : ℝ) * (C_w * (1 / (RB2 : ℝ)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / (n : ℝ)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg spL))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((C_w ^ r') * ((1 / (RB2 : ℝ)) ^ S_pre.card) *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r' / ((n : ℝ) ^ S_pre.card)) *
              ∏ i ∈ walkFreeSlots S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ r' P_pre reg_pre i) *
              (C_w * (1 / (RB2 : ℝ)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / (n : ℝ)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg spL))) :=
            mul_le_mul_of_nonneg_right hIH (by
              have hQ0 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg spL)) := (Real.exp_pos _).le
              positivity)
        _ = (C_w ^ (r' + 1)) * ((1 / (RB2 : ℝ)) ^ S.card) *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (r' + 1) / ((n : ℝ) ^ S.card)) *
              ∏ i ∈ walkFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg i := by
            rw [hCardS, hProdSplit, pow_succ, pow_succ, pow_succ, pow_succ]; ring
    · -- `jL ∉ S`: unpinned triple `(f midL, f spL)` bounded by `hStk1` (open-open or placed-open)!
      have hCardS : S.card = S_pre.card := by
        have hEq : S = S_pre.image Fin.castSucc := by
          ext j; simp only [Finset.mem_image, S_pre, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hj
            have hNe : j ≠ jL := fun h => hjL (h ▸ hj)
            have hLt : j.1 < r' := by have := j.2; have hNeV : j.1 ≠ r' := fun h => hNe (Fin.ext (by simpa [jL] using h)); omega
            exact ⟨⟨j.1, hLt⟩, (by convert hj using 1; exact Fin.ext rfl), Fin.ext rfl⟩
          · rintro ⟨j', hj', rfl⟩; exact hj'
        rw [hEq, Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
      have hMidLMem : midL ∈ walkFreeSlots S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [midL, midSlot]; omega, fun j hj hEq => ?_⟩
        have : j = jL := Fin.ext (by have := congrArg Fin.val hEq; simp only [midL, midSlot, jL, Fin.val_last, Fin.val_mk] at this ⊢; omega)
        exact hjL (this ▸ hj)
      have hWalkEq : walkFreeSlots S = insert spL (insert midL ((walkFreeSlots S_pre).image
          (fun i : Fin (2 * r' + 1) => (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1))))) := by
        ext i; simp only [walkFreeSlots, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hi0, hiS⟩
          by_cases hE : i = spL
          · exact Or.inl hE
          · by_cases hM : i = midL
            · exact Or.inr (Or.inl hM)
            · have hiLt : i.1 < 2 * r' + 1 := by
                have h1 : i.1 ≠ 2 * r' + 2 := fun h => hE (Fin.ext (by dsimp [spL, spineSlot, jL]; omega))
                have h2 : i.1 ≠ 2 * r' + 1 := fun h => hM (Fin.ext (by dsimp [midL, midSlot, jL]; omega))
                have := i.2; omega
              refine Or.inr (Or.inr ⟨⟨i.1, hiLt⟩, ⟨hi0, fun j hj hEq => hiS j.castSucc (Finset.mem_filter.mp hj).2
                (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))⟩, Fin.ext rfl⟩)
        · rintro (rfl | rfl | ⟨i', ⟨hi0, hiS⟩, rfl⟩)
          · exact (Finset.mem_filter.mp hSpLMem).2
          · exact (Finset.mem_filter.mp hMidLMem).2
          · refine ⟨hi0, fun j hj hEq => ?_⟩
            have hjLt : j.1 < r' := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i'.2; omega
            exact hiS ⟨j.1, hjLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by convert hj using 1; exact Fin.ext rfl)⟩)
              (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
      have hProdSplit : (∏ i ∈ walkFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg i) =
          slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg midL *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg spL)) *
          ∏ i ∈ walkFreeSlots S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ r' P_pre reg_pre i := by
        rw [hWalkEq, Finset.prod_insert (by
          simp only [Finset.mem_insert, Finset.mem_image, not_or]; constructor
          · intro h; have := congrArg Fin.val h; dsimp [spL, midL, spineSlot, midSlot, jL] at this; omega
          · rintro ⟨i', _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spL, spineSlot, jL] at this; have := i'.2; omega),
          Finset.prod_insert (by
            intro hIn; rcases Finset.mem_image.mp hIn with ⟨i', _, hEq⟩; have := congrArg Fin.val hEq; simp only [midL, midSlot, jL, Fin.val_last, Fin.val_mk] at this; have := i'.2; omega),
          ← hProdPreEq, slotWtAt_spineSlot]; ring
      have hFib : ∀ g ∈ F_pre, ((F.filter fun f => preOf f = g).card : ℝ) ≤
          C_w * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg midL *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg spL)) := fun g hg => by
        set Fib := F.filter fun f => preOf f = g
        set zPrev := g (spineSlot (Fin.last r'))
        have hzNotPl : zPrev ∉ st.placed := hLastNotPl g hg
        let proj : (Fin (2 * (r' + 1) + 1) → Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n) :=
          fun f => (f midL, f spL)
        have hInj : Set.InjOn proj (Fib : Set _) := by
          intro f₁ hf₁ f₂ hf₂ hEq
          have hp1 := (Finset.mem_filter.mp hf₁).2; have hp2 := (Finset.mem_filter.mp hf₂).2
          funext i
          by_cases hLt : i.1 < 2 * r' + 1
          · exact (congrFun hp1 ⟨i.1, hLt⟩).trans (congrFun hp2 ⟨i.1, hLt⟩).symm
          · rcases (by have := i.2; omega : i.1 = 2 * r' + 1 ∨ i.1 = 2 * r' + 2) with h1 | h2
            · have : i = midL := Fin.ext (by dsimp [midL, midSlot, jL]; omega); rw [this]; exact congrArg Prod.fst hEq
            · have : i = spL := Fin.ext (by dsimp [spL, spineSlot, jL]; omega); rw [this]; exact congrArg Prod.snd hEq
        rw [slotWtAt_midSlot]
        by_cases hjOld : jL ∈ P_old
        · rw [if_pos hjOld]
          have hSub : Fib.image proj ⊆
              (Finset.univ.filter fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
                p.1 ∈ st.placed ∩ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir (band3RegionResCell (reg midL)) ∧
                p.2 ∈ st.openSet ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ (reg spL) ∧
                zPrev ≠ p.1 ∧ zPrev ≠ p.2 ∧ p.1 ≠ p.2 ∧
                Collinear (Process.toZ zPrev) (Process.toZ p.1) (Process.toZ p.2) ∧
                RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (zPrev.1 : ℤ), (p.1.2 : ℤ) - (zPrev.2 : ℤ)))) := by
            intro p hp; rcases Finset.mem_image.mp hp with ⟨f, hf, rfl⟩
            have hfF := (Finset.mem_filter.mp hf).1
            have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2
            have hPreF : f spPrev = zPrev := by
              have h := congrFun (Finset.mem_filter.mp hf).2 (spineSlot (Fin.last r'))
              dsimp only [preOf] at h; convert h using 2; exact Fin.ext (by simp [spPrev, spineSlot, jL])
            have hMidPl : f midL ∈ st.placed := by
              have := (isSlotActiveAt_midSlot st P_old jL _).mp ((Finset.mem_filter.mp hfF).2.1 midL hMidLMem)
              rwa [if_pos hjOld] at this
            have hSpOp : f spL ∈ st.openSet :=
              (isSlotActiveAt_spineSlot st P_old jL.succ _).mp ((Finset.mem_filter.mp hfF).2.1 spL hSpLMem)
            have hT := hGf.2.2.2.1 jL
            change Collinear (Process.toZ (f spPrev)) (Process.toZ (f midL)) (Process.toZ (f spL)) ∧
              RB2 < bdyLineHeight (f spPrev, f spL) at hT
            rw [hPreF] at hT
            have h1 : zPrev ≠ f midL := fun h => by
              have := congrArg Fin.val (hGf.1 (hPreF.trans h)); dsimp [spPrev, midL, spineSlot, midSlot, jL] at this; omega
            have h2 : zPrev ≠ f spL := fun h => by
              have := congrArg Fin.val (hGf.1 (hPreF.trans h)); dsimp [spPrev, spL, spineSlot, jL] at this; omega
            have h3 : f midL ≠ f spL := fun h => by
              have := congrArg Fin.val (hGf.1 h); dsimp [midL, spL, spineSlot, midSlot, jL] at this; omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_inter.mpr ⟨hMidPl, band3RegionResPts_subset_cell hn _ M_dir hm D₀ _ (hGf.2.2.1 midL (by dsimp [midL, midSlot]; omega))⟩,
              Finset.mem_inter.mpr ⟨hSpOp, hGf.2.2.1 spL (by dsimp [spL, spineSlot]; omega)⟩,
              h1, h2, h3, hT.1, ?_⟩
            rw [primVec_collinear_rInfVec_eq h1.symm h2.symm hT.1]; exact hT.2
          have hC : Fib.card ≤ band3CollinearPairs RB2 zPrev
              (st.placed ∩ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir (band3RegionResCell (reg midL)))
              (st.openSet ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ (reg spL)) := by
            rw [← Finset.card_image_of_injOn hInj]
            refine le_trans (Finset.card_le_card hSub) (Finset.card_le_card fun p hp => ?_)
            rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, h3, h4, h5, h6, h7⟩
          have hB := hStk1.2 zPrev hzNotPl (band3RegionResCell (reg midL)) (band3RegionResCell_mem _)
            (reg spL) hSpLLive.1 hSpLLive.2
          refine le_trans (le_trans (by exact_mod_cast hC) hB) ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCwStk (by positivity)) (by positivity)) (Real.exp_pos _).le
        · rw [if_neg hjOld]
          have hMidLive := hLive midL hMidLMem (by
            rintro ⟨j, hjP, hEq⟩
            have : j = jL := Fin.ext (by have := congrArg Fin.val hEq; simp only [midL, midSlot, jL, Fin.val_last, Fin.val_mk] at this ⊢; omega)
            exact hjOld (this ▸ hjP))
          have hSub : Fib.image proj ⊆
              (Finset.univ.filter fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
                p.1 ∈ st.openSet ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ (reg midL) ∧
                p.2 ∈ st.openSet ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ (reg spL) ∧
                zPrev ≠ p.1 ∧ zPrev ≠ p.2 ∧ p.1 ≠ p.2 ∧
                Collinear (Process.toZ zPrev) (Process.toZ p.1) (Process.toZ p.2) ∧
                RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (zPrev.1 : ℤ), (p.1.2 : ℤ) - (zPrev.2 : ℤ)))) := by
            intro p hp; rcases Finset.mem_image.mp hp with ⟨f, hf, rfl⟩
            have hfF := (Finset.mem_filter.mp hf).1
            have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2
            have hPreF : f spPrev = zPrev := by
              have h := congrFun (Finset.mem_filter.mp hf).2 (spineSlot (Fin.last r'))
              dsimp only [preOf] at h; convert h using 2; exact Fin.ext (by simp [spPrev, spineSlot, jL])
            have hMidOp : f midL ∈ st.openSet := by
              have := (isSlotActiveAt_midSlot st P_old jL _).mp ((Finset.mem_filter.mp hfF).2.1 midL hMidLMem)
              rwa [if_neg hjOld] at this
            have hSpOp : f spL ∈ st.openSet :=
              (isSlotActiveAt_spineSlot st P_old jL.succ _).mp ((Finset.mem_filter.mp hfF).2.1 spL hSpLMem)
            have hT := hGf.2.2.2.1 jL
            change Collinear (Process.toZ (f spPrev)) (Process.toZ (f midL)) (Process.toZ (f spL)) ∧
              RB2 < bdyLineHeight (f spPrev, f spL) at hT
            rw [hPreF] at hT
            have h1 : zPrev ≠ f midL := fun h => by
              have := congrArg Fin.val (hGf.1 (hPreF.trans h)); dsimp [spPrev, midL, spineSlot, midSlot, jL] at this; omega
            have h2 : zPrev ≠ f spL := fun h => by
              have := congrArg Fin.val (hGf.1 (hPreF.trans h)); dsimp [spPrev, spL, spineSlot, jL] at this; omega
            have h3 : f midL ≠ f spL := fun h => by
              have := congrArg Fin.val (hGf.1 h); dsimp [midL, spL, spineSlot, midSlot, jL] at this; omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_inter.mpr ⟨hMidOp, hGf.2.2.1 midL (by dsimp [midL, midSlot]; omega)⟩,
              Finset.mem_inter.mpr ⟨hSpOp, hGf.2.2.1 spL (by dsimp [spL, spineSlot]; omega)⟩,
              h1, h2, h3, hT.1, ?_⟩
            rw [primVec_collinear_rInfVec_eq h1.symm h2.symm hT.1]; exact hT.2
          have hC : Fib.card ≤ band3CollinearPairs RB2 zPrev
              (st.openSet ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ (reg midL))
              (st.openSet ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ (reg spL)) := by
            rw [← Finset.card_image_of_injOn hInj]
            refine le_trans (Finset.card_le_card hSub) (Finset.card_le_card fun p hp => ?_)
            rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, h3, h4, h5, h6, h7⟩
          have hB := hStk1.1 zPrev hzNotPl (reg midL) (reg spL) hMidLive.1 hMidLive.2 hSpLLive.1 hSpLLive.2
          refine le_trans (le_trans (by exact_mod_cast hC) hB) ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCwStk (by positivity)) (Real.exp_pos _).le) (Real.exp_pos _).le
      calc (F.card : ℝ)
          ≤ ∑ _g ∈ F_pre, (C_w * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
              slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg midL *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg spL))) :=
            le_trans hPart (Finset.sum_le_sum hFib)
        _ = (F_pre.card : ℝ) * (C_w * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
              slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg midL *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg spL))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((C_w ^ r') * ((1 / (RB2 : ℝ)) ^ S_pre.card) *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r' / ((n : ℝ) ^ S_pre.card)) *
              ∏ i ∈ walkFreeSlots S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ r' P_pre reg_pre i) *
              (C_w * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
              slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg midL *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg spL))) :=
            mul_le_mul_of_nonneg_right hIH (by
              have hW0 : 0 ≤ slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg midL := (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
              have hQ0 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg spL)) := (Real.exp_pos _).le
              positivity)
        _ = (C_w ^ (r' + 1)) * ((1 / (RB2 : ℝ)) ^ S.card) *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (r' + 1) / ((n : ℝ) ^ S.card)) *
              ∏ i ∈ walkFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg i := by
            rw [hCardS, hProdSplit, pow_succ, pow_succ]; ring

/-- Predicate asserting that `B_blk ⊆ S` is a 2-separated set of interior block anchors
    (`1 ≤ j` and `|j₁ - j₂| ≥ 2` for `j₁ ≠ j₂`), so the 2-triple blocks `(j - 1, j)` are pairwise disjoint! -/
def IsTwoSepBlockAnchors {r : ℕ} (S B_blk : Finset (Fin r)) : Prop :=
  B_blk ⊆ S ∧
  (∀ j ∈ B_blk, 1 ≤ j.1) ∧
  (∀ j₁ ∈ B_blk, ∀ j₂ ∈ B_blk, j₁ ≠ j₂ → j₁.1 + 1 < j₂.1 ∨ j₂.1 + 1 < j₁.1)

/-- Parity selection: any `S_int ⊆ {j : Fin r | 1 ≤ j.1}` admits a 2-separated subset `B_blk ⊆ S_int`
    with `S_int.card ≤ 2 * B_blk.card`! -/
lemma exists_twoSepBlockAnchors_half {r : ℕ} {S S_int : Finset (Fin r)}
    (hSub : S_int ⊆ S) (hGe1 : ∀ j ∈ S_int, 1 ≤ j.1) :
    ∃ B_blk : Finset (Fin r), IsTwoSepBlockAnchors S B_blk ∧ S_int.card ≤ 2 * B_blk.card := by
  let S_ev := S_int.filter fun j => j.1 % 2 = 0
  let S_od := S_int.filter fun j => j.1 % 2 = 1
  have hDisj : Disjoint S_ev S_od := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hUn : S_ev ∪ S_od = S_int := by
    ext j; simp only [S_ev, S_od, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases Nat.mod_two_eq_zero_or_one j.1 with hm | hm
      · exact Or.inl ⟨h, hm⟩
      · exact Or.inr ⟨h, hm⟩
  have hAdd : S_ev.card + S_od.card = S_int.card := by
    rw [← Finset.card_union_of_disjoint hDisj, hUn]
  by_cases hCmp : S_od.card ≤ S_ev.card
  · refine ⟨S_ev, ⟨Finset.Subset.trans (Finset.filter_subset _ _) hSub,
      fun j hj => hGe1 j (Finset.mem_filter.mp hj).1, fun j₁ hj₁ j₂ hj₂ hne => ?_⟩, by omega⟩
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    have hNeV : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
    omega
  · refine ⟨S_od, ⟨Finset.Subset.trans (Finset.filter_subset _ _) hSub,
      fun j hj => hGe1 j (Finset.mem_filter.mp hj).1, fun j₁ hj₁ j₂ hj₂ hne => ?_⟩, by omega⟩
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    have hNeV : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
    omega

set_option maxHeartbeats 1600000 in
/-- **BLOCK-ENHANCED DYNAMIC ROOTED-WALK PINNING (`card_walk_pin_block_le`)**:
    Walks `[0, r)` from fixed `a ∉ st.placed` by strong induction on `r`, collapsing each anchor
    `j ∈ B_blk` together with `j - 1` into a 2-triple block bounded by `ruleExtFourCycleBridge`
    (if `j - 1 ∉ S`) or `ruleExtConeClosing` (if `j - 1 ∈ S`), saving `n^{-0.955 ε₀}` per block! -/
theorem card_walk_pin_block_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) :
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    ∀ (r : ℕ) (a : Fin n × Fin n), a ∉ st.placed →
      ∀ (P_old S B_blk : Finset (Fin r)), IsTwoSepBlockAnchors S B_blk →
        ∀ (reg : Fin (2 * r + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀),
        (∀ i ∈ walkFreeSlots S, ¬ (∃ j ∈ P_old, i = midSlot j) →
          paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg i)) ∧
          k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg i))) →
        ∀ (ψ : Fin r → Fin n × Fin n),
          (((geoWalkFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ r a reg).filter fun f =>
              (∀ i ∈ walkFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧
              (∀ j ∈ S, f (midSlot j) = ψ j)).card : ℝ) ≤
            (C_w ^ r) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ B_blk.card *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r / ((n : ℝ) ^ S.card)) *
              ∏ i ∈ walkFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ r P_old reg i := by
  intro hn C_w
  have hn1 : 1 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith
  have hCw64 : (64 : ℝ) ≤ C_w := le_max_left _ _
  have hCwStk : C_stk1 ≤ C_w := le_max_right _ _
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) hCw64
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro a ha P_old S B_blk hBBlk reg hLive ψ
    cases r with
    | zero =>
      have hBEmp : B_blk = ∅ := Finset.eq_empty_of_isEmpty B_blk
      have hSEmp : S = ∅ := Finset.eq_empty_of_isEmpty S
      have hSimp := card_walk_pin_simple_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
        hQSlLo hMomMicro hMomBdy 0 a ha P_old S reg hLive ψ
      simp only [hBEmp, hSEmp, Finset.card_empty, pow_zero, div_one, mul_one, one_mul] at hSimp ⊢
      exact hSimp
    | succ r' =>
      set F := (geoWalkFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ (r' + 1) a reg).filter fun f =>
        (∀ i ∈ walkFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧ (∀ j ∈ S, f (midSlot j) = ψ j)
      let jL : Fin (r' + 1) := Fin.last r'
      by_cases hjB : jL ∈ B_blk
      · -- `jL ∈ B_blk` (`r' ≥ 1` and `jL - 1 ∉ B_blk`!): peel the LAST 2 triples `(r' - 1, r')` via 4-cycle or cone!
        have hr'1 : 1 ≤ r' := hBBlk.2.1 jL hjB
        have hjLS : jL ∈ S := hBBlk.1 hjB
        set r2 : ℕ := r' - 1
        have hrEq : r' + 1 = r2 + 2 := by omega
        let jPrev : Fin (r' + 1) := ⟨r2, by omega⟩
        have hjPrevNotB : jPrev ∉ B_blk := fun hIn => by
          have hNe : jPrev ≠ jL := fun h => by have := congrArg Fin.val h; dsimp [jPrev, jL] at this; omega
          rcases hBBlk.2.2 jPrev hIn jL hjB hNe with h1 | h2 <;> (dsimp [jPrev, jL] at *; omega)
        let P_pre : Finset (Fin r2) := Finset.univ.filter fun j => (⟨j.1, by omega⟩ : Fin (r' + 1)) ∈ P_old
        let S_pre : Finset (Fin r2) := Finset.univ.filter fun j => (⟨j.1, by omega⟩ : Fin (r' + 1)) ∈ S
        let B_pre : Finset (Fin r2) := Finset.univ.filter fun j => (⟨j.1, by omega⟩ : Fin (r' + 1)) ∈ B_blk
        let reg_pre : Fin (2 * r2 + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀ :=
          fun i => reg ⟨i.1, by have := i.2; omega⟩
        let ψ_pre : Fin r2 → Fin n × Fin n := fun j => ψ ⟨j.1, by omega⟩
        let pre2Of : (Fin (2 * (r' + 1) + 1) → Fin n × Fin n) → (Fin (2 * r2 + 1) → Fin n × Fin n) :=
          fun f i => f ⟨i.1, by have := i.2; omega⟩
        let F_pre := (geoWalkFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ r2 a reg_pre).filter fun g =>
          (∀ i ∈ walkFreeSlots S_pre, IsSlotActiveAt st P_pre i (g i)) ∧ (∀ j ∈ S_pre, g (midSlot j) = ψ_pre j)
        have hBPre : IsTwoSepBlockAnchors S_pre B_pre := by
          refine ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBBlk.1 (Finset.mem_filter.mp hj).2⟩,
            fun j hj => hBBlk.2.1 _ (Finset.mem_filter.mp hj).2,
            fun j₁ hj₁ j₂ hj₂ hne => hBBlk.2.2 _ (Finset.mem_filter.mp hj₁).2 _ (Finset.mem_filter.mp hj₂).2
              (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩
        have hCardB : B_blk.card = B_pre.card + 1 := by
          have hEq : B_blk = insert jL (B_pre.image fun j : Fin r2 => (⟨j.1, by omega⟩ : Fin (r' + 1))) := by
            ext j; simp only [Finset.mem_insert, Finset.mem_image, B_pre, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hj
              by_cases hE : j = jL
              · exact Or.inl hE
              · have hNeP : j ≠ jPrev := fun h => hjPrevNotB (h ▸ hj)
                have hjLt : j.1 < r2 := by
                  have h1 : j.1 ≠ r' := fun h => hE (Fin.ext (by dsimp [jL]; omega))
                  have h2 : j.1 ≠ r2 := fun h => hNeP (Fin.ext (by dsimp [jPrev]; omega))
                  have := j.2; omega
                exact Or.inr ⟨⟨j.1, hjLt⟩, hj, Fin.ext rfl⟩
            · rintro (rfl | ⟨j', hj', rfl⟩); exact hjB; exact hj'
          rw [hEq, Finset.card_insert_of_notMem (by
            intro hIn; rcases Finset.mem_image.mp hIn with ⟨j', _, hEq'⟩
            have := congrArg Fin.val hEq'; dsimp [jL] at this; have := j'.2; omega),
            Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
        have hLivePre : ∀ i ∈ walkFreeSlots S_pre, ¬ (∃ j ∈ P_pre, i = midSlot j) →
            paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg_pre i)) ∧
            k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg_pre i)) := by
          intro i hi hNotPl
          have hi' : (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1)) ∈ walkFreeSlots S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1, fun j hj hEq => ?_⟩
            have hjLt : j.1 < r2 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
            exact (Finset.mem_filter.mp hi).2.2 ⟨j.1, hjLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
              (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
          refine hLive ⟨i.1, by have := i.2; omega⟩ hi' ?_
          rintro ⟨j, hjP, hEq⟩
          have hjLt : j.1 < r2 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
          exact hNotPl ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjP⟩,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
        have hPreMem : ∀ f ∈ F, pre2Of f ∈ F_pre := by
          intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfPin⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hRoot, hReg, hTrip, hDist⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hRoot, ?_, ?_, ?_⟩, ?_, ?_⟩
          · intro i₁ i₂ hEq; have := congrArg Fin.val (hInj hEq); dsimp at this; exact Fin.ext this
          · intro i hi0; exact hReg ⟨i.1, by have := i.2; omega⟩ hi0
          · intro j; exact hTrip ⟨j.1, by have := j.2; omega⟩
          · intro j₁ j₂ hne; exact hDist ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩
              (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
          · intro i hi
            have hi' : (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1)) ∈ walkFreeSlots S := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1, fun j hj hEq => ?_⟩
              have hjLt : j.1 < r2 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
              exact (Finset.mem_filter.mp hi).2.2 ⟨j.1, hjLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
                (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
            have hA := hfAct ⟨i.1, by have := i.2; omega⟩ hi'
            have hIff : (∃ j ∈ P_pre, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1)) = midSlot j) := by
              constructor
              · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot])⟩
              · rintro ⟨j, hj, hEq⟩
                have hjLt : j.1 < r2 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
                exact ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
                  Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
            unfold IsSlotActiveAt at hA ⊢; dsimp only [pre2Of]; simp only [hIff]; exact hA
          · intro j hj; exact hfPin ⟨j.1, by omega⟩ (Finset.mem_filter.mp hj).2
        have hIH := ih r2 (by omega) a ha P_pre S_pre B_pre hBPre reg_pre hLivePre ψ_pre
        have hPart : (F.card : ℝ) ≤ ∑ g ∈ F_pre, ((F.filter fun f => pre2Of f = g).card : ℝ) := by
          have hSub : F ⊆ F_pre.biUnion (fun g => F.filter fun f => pre2Of f = g) := fun f hf =>
            Finset.mem_biUnion.mpr ⟨pre2Of f, hPreMem f hf, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
          exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
        let sp0 : Fin (2 * (r' + 1) + 1) := spineSlot ⟨r2, by omega⟩
        let mid0 : Fin (2 * (r' + 1) + 1) := midSlot jPrev
        let sp1 : Fin (2 * (r' + 1) + 1) := spineSlot jL.castSucc
        let mid1 : Fin (2 * (r' + 1) + 1) := midSlot jL
        let sp2 : Fin (2 * (r' + 1) + 1) := spineSlot jL.succ
        have hSp1Mem : sp1 ∈ walkFreeSlots S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [sp1, spineSlot, jL]; omega, fun j _ hEq => ?_⟩
          have := congrArg Fin.val hEq; dsimp [sp1, spineSlot, midSlot] at this; omega
        have hSp2Mem : sp2 ∈ walkFreeSlots S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [sp2, spineSlot, jL]; omega, fun j _ hEq => ?_⟩
          have := congrArg Fin.val hEq; dsimp [sp2, spineSlot, midSlot] at this; omega
        have hSp1Live := hLive sp1 hSp1Mem (by
          rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [sp1, spineSlot, midSlot] at this; omega)
        have hSp2Live := hLive sp2 hSp2Mem (by
          rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [sp2, spineSlot, midSlot] at this; omega)
        have hProdPreEq : (∏ i ∈ walkFreeSlots S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ r2 P_pre reg_pre i) =
            ∏ i ∈ (walkFreeSlots S_pre).image (fun i : Fin (2 * r2 + 1) => (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1))),
              slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg i := by
          rw [Finset.prod_image (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hIff : (∃ j ∈ P_pre, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1)) = midSlot j) := by
            constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot])⟩
            · rintro ⟨j, hj, hEq⟩
              have hjLt : j.1 < r2 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
              exact ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
                Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
          unfold slotWtAt; dsimp only [reg_pre]; simp only [hIff]
        by_cases hjPS : jPrev ∈ S
        · -- Subcase A: `jPrev ∈ S` and `jL ∈ S` (consecutive pinned pair!) → `ruleExtConeClosing` on `(sp1, sp2)`!
          have hCardS : S.card = S_pre.card + 2 := by
            have hEq : S = insert jL (insert jPrev (S_pre.image fun j : Fin r2 => (⟨j.1, by omega⟩ : Fin (r' + 1)))) := by
              ext j; simp only [Finset.mem_insert, Finset.mem_image, S_pre, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hj
                by_cases h1 : j = jL
                · exact Or.inl h1
                · by_cases h2 : j = jPrev
                  · exact Or.inr (Or.inl h2)
                  · have hjLt : j.1 < r2 := by
                      have h1' : j.1 ≠ r' := fun h => h1 (Fin.ext (by dsimp [jL]; omega))
                      have h2' : j.1 ≠ r2 := fun h => h2 (Fin.ext (by dsimp [jPrev]; omega))
                      have := j.2; omega
                    exact Or.inr (Or.inr ⟨⟨j.1, hjLt⟩, hj, Fin.ext rfl⟩)
              · rintro (rfl | rfl | ⟨j', hj', rfl⟩); exact hjLS; exact hjPS; exact hj'
            rw [hEq, Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_image, not_or]; constructor
              · intro h; have := congrArg Fin.val h; dsimp [jL, jPrev] at this; omega
              · rintro ⟨j', _, hEq'⟩; have := congrArg Fin.val hEq'; dsimp [jL] at this; have := j'.2; omega),
              Finset.card_insert_of_notMem (by
                intro hIn; rcases Finset.mem_image.mp hIn with ⟨j', _, hEq'⟩; have := congrArg Fin.val hEq'; simp only [jPrev, Fin.val_last, Fin.val_mk] at this; have := j'.2; omega),
              Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
          have hWalkEq : walkFreeSlots S = insert sp2 (insert sp1 ((walkFreeSlots S_pre).image
              (fun i : Fin (2 * r2 + 1) => (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1))))) := by
            ext i; simp only [walkFreeSlots, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hi0, hiS⟩
              by_cases h2 : i = sp2
              · exact Or.inl h2
              · by_cases h1 : i = sp1
                · exact Or.inr (Or.inl h1)
                · have hM1 : i ≠ mid1 := hiS jL hjLS
                  have hM0 : i ≠ mid0 := hiS jPrev hjPS
                  have hiLt : i.1 < 2 * r2 + 1 := by
                    have : i.1 ≠ 2 * r' + 2 := fun h => h2 (Fin.ext (by dsimp [sp2, spineSlot, jL]; omega))
                    have : i.1 ≠ 2 * r' + 1 := fun h => hM1 (Fin.ext (by dsimp [mid1, midSlot, jL]; omega))
                    have : i.1 ≠ 2 * r' := fun h => h1 (Fin.ext (by dsimp [sp1, spineSlot, jL]; omega))
                    have : i.1 ≠ 2 * r2 + 1 := fun h => hM0 (Fin.ext (by dsimp [mid0, midSlot, jPrev]; omega))
                    have := i.2; omega
                  refine Or.inr (Or.inr ⟨⟨i.1, hiLt⟩, ⟨hi0, fun j hj hEq => hiS ⟨j.1, by omega⟩ (Finset.mem_filter.mp hj).2
                    (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))⟩, Fin.ext rfl⟩)
            · rintro (rfl | rfl | ⟨i', ⟨hi0, hiS⟩, rfl⟩)
              · exact (Finset.mem_filter.mp hSp2Mem).2
              · exact (Finset.mem_filter.mp hSp1Mem).2
              · refine ⟨hi0, fun j hj hEq => ?_⟩
                have hjLt : j.1 < r2 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i'.2; omega
                exact hiS ⟨j.1, hjLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
                  (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
          have hProdSplit : (∏ i ∈ walkFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg i) =
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp1)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2)) *
              ∏ i ∈ walkFreeSlots S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ r2 P_pre reg_pre i := by
            rw [hWalkEq, Finset.prod_insert (by
              simp only [Finset.mem_insert, Finset.mem_image, not_or]; constructor
              · intro h; have := congrArg Fin.val h; dsimp [sp2, sp1, spineSlot, jL] at this; omega
              · rintro ⟨i', _, hEq⟩; have := congrArg Fin.val hEq; dsimp [sp2, spineSlot, jL] at this; have := i'.2; omega),
              Finset.prod_insert (by
                intro hIn; rcases Finset.mem_image.mp hIn with ⟨i', _, hEq⟩; have := congrArg Fin.val hEq; simp only [sp1, spineSlot, jL, Fin.val_castSucc, Fin.val_last, Fin.val_mk] at this; have := i'.2; omega),
              ← hProdPreEq, slotWtAt_spineSlot, slotWtAt_spineSlot]; ring
          have hFib : ∀ g ∈ F_pre, ((F.filter fun f => pre2Of f = g).card : ℝ) ≤
              (C_w ^ 2) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) *
                ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ 2) / ((n : ℝ) ^ 2)) *
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp1)) *
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2)) := fun g _ => by
            set Fib := F.filter fun f => pre2Of f = g
            by_cases hEmp : Fib = ∅
            · rw [hEmp, Finset.card_empty, Nat.cast_zero]
              have hQ1 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp1)) := (Real.exp_pos _).le
              have hQ2 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2)) := (Real.exp_pos _).le
              positivity
            · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
              have hf0F := (Finset.mem_filter.mp hf₀).1
              have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf0F).1).2
              set z0 := g (spineSlot (Fin.last r2))
              have hf0z0 : f₀ sp0 = z0 := by
                have h := congrFun (Finset.mem_filter.mp hf₀).2 (spineSlot (Fin.last r2))
                dsimp only [pre2Of] at h; convert h using 2; exact Fin.ext (by simp [sp0, spineSlot])
              have hf0m0 : f₀ mid0 = ψ jPrev := (Finset.mem_filter.mp hf0F).2.2 jPrev hjPS
              have hf0m1 : f₀ mid1 = ψ jL := (Finset.mem_filter.mp hf0F).2.2 jL hjLS
              have hpNe : z0 ≠ ψ jPrev := fun h => by
                have := congrArg Fin.val (hG0.1 (hf0z0.trans (h.trans hf0m0.symm)))
                dsimp [sp0, mid0, spineSlot, midSlot, jPrev] at this; omega
              have hNotCol : ¬ Collinear (Process.toZ z0) (Process.toZ (ψ jPrev)) (Process.toZ (ψ jL)) := by
                intro hColM1
                have hT0 := (hG0.2.2.2.1 jPrev).1
                have hT1 := (hG0.2.2.2.1 jL).1
                have hDist01 := hG0.2.2.2.2 jPrev jL (fun h => by have := congrArg Fin.val h; dsimp [jPrev, jL] at this; omega)
                have hSp0 : spineSlot jPrev.castSucc = sp0 := Fin.ext (by dsimp [sp0, spineSlot, jPrev])
                have hSp1 : spineSlot jPrev.succ = sp1 := Fin.ext (by dsimp [sp1, spineSlot, jPrev, jL]; omega)
                have hSp1' : spineSlot jL.castSucc = sp1 := rfl
                have hSp2' : spineSlot jL.succ = sp2 := rfl
                rw [hSp0, hSp1, hf0z0, hf0m0] at hT0
                rw [hSp1', hSp2', hf0m1] at hT1
                rw [hSp0, hSp1, hSp1', hSp2', hf0z0] at hDist01
                rcases hDist01 with hNS1 | hNS2
                · exact hNS1 (by unfold Collinear; ring)
                · apply hNS2
                  have hZ0Ne : Process.toZ z0 ≠ Process.toZ (ψ jPrev) := fun h => hpNe (toZ_injective h)
                  have hZ0S1 : Process.toZ z0 ≠ Process.toZ (f₀ sp1) := fun h => by
                    have := congrArg Fin.val (hG0.1 (hf0z0.trans (toZ_injective h)))
                    dsimp [sp0, sp1, spineSlot, jL] at this; omega
                  have hS1M1 : Process.toZ (f₀ sp1) ≠ Process.toZ (ψ jL) := fun h => by
                    have := congrArg Fin.val (hG0.1 ((toZ_injective h).trans hf0m1.symm))
                    dsimp [sp1, mid1, spineSlot, midSlot, jL] at this; omega
                  have hColZ0S1M1 : Collinear (Process.toZ z0) (Process.toZ (f₀ sp1)) (Process.toZ (ψ jL)) :=
                    collinear_trans_of_ne hZ0Ne hT0 hColM1
                  have hColS1M1Z0 : Collinear (Process.toZ (f₀ sp1)) (Process.toZ (ψ jL)) (Process.toZ z0) :=
                    (collinear_symm_123 hColZ0S1M1).2.2.2.1
                  have hColS1Z0S2 : Collinear (Process.toZ (f₀ sp1)) (Process.toZ z0) (Process.toZ (f₀ sp2)) :=
                    collinear_trans_of_ne hS1M1 hColS1M1Z0 hT1
                  exact (collinear_symm_123 hColS1Z0S2).1
              let proj : (Fin (2 * (r' + 1) + 1) → Fin n × Fin n) → (Fin 2 → Fin n × Fin n) :=
                fun f idx => if idx.1 = 0 then f sp1 else f sp2
              have hInj : Set.InjOn proj (Fib : Set _) := by
                intro f₁ hf₁ f₂ hf₂ hEq
                have hp1 := (Finset.mem_filter.mp hf₁).2; have hp2 := (Finset.mem_filter.mp hf₂).2
                have hm01 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2.2 jPrev hjPS
                have hm02 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2.2 jPrev hjPS
                have hm11 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2.2 jL hjLS
                have hm12 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2.2 jL hjLS
                funext i
                by_cases hLt : i.1 < 2 * r2 + 1
                · exact (congrFun hp1 ⟨i.1, hLt⟩).trans (congrFun hp2 ⟨i.1, hLt⟩).symm
                · rcases (by have := i.2; omega : i.1 = 2 * r2 + 1 ∨ i.1 = 2 * r' ∨ i.1 = 2 * r' + 1 ∨ i.1 = 2 * r' + 2) with hA | hB | hC | hD
                  · have : i = mid0 := Fin.ext (by dsimp [mid0, midSlot, jPrev]; omega); rw [this, hm01, hm02]
                  · have : i = sp1 := Fin.ext (by dsimp [sp1, spineSlot, jL]; omega); rw [this]; exact congrFun hEq 0
                  · have : i = mid1 := Fin.ext (by dsimp [mid1, midSlot, jL]; omega); rw [this, hm11, hm12]
                  · have : i = sp2 := Fin.ext (by dsimp [sp2, spineSlot, jL]; omega); rw [this]; exact congrFun hEq 1
              have hSub : Fib.image proj ⊆ preExtRealized
                  (coneClosingFamily hn certScheduleBaseActual.R0 M_dir RB2 (ψ jL) z0 (ψ jPrev)
                    (band3RegionResCell (reg sp1)) (band3RegionResCell (reg sp2))) (fun _ => false) st := by
                intro w hw; rcases Finset.mem_image.mp hw with ⟨f, hf, rfl⟩
                have hfF := (Finset.mem_filter.mp hf).1
                have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2
                have hfz0 : f sp0 = z0 := by
                  have h := congrFun (Finset.mem_filter.mp hf).2 (spineSlot (Fin.last r2))
                  dsimp only [pre2Of] at h; convert h using 2; exact Fin.ext (by simp [sp0, spineSlot])
                have hfm0 : f mid0 = ψ jPrev := (Finset.mem_filter.mp hfF).2.2 jPrev hjPS
                have hfm1 : f mid1 = ψ jL := (Finset.mem_filter.mp hfF).2.2 jL hjLS
                have hOp1 : f sp1 ∈ st.openSet :=
                  (isSlotActiveAt_spineSlot st P_old jL.castSucc _).mp ((Finset.mem_filter.mp hfF).2.1 sp1 hSp1Mem)
                have hOp2 : f sp2 ∈ st.openSet :=
                  (isSlotActiveAt_spineSlot st P_old jL.succ _).mp ((Finset.mem_filter.mp hfF).2.1 sp2 hSp2Mem)
                have hT0 := hGf.2.2.2.1 jPrev
                have hT1 := hGf.2.2.2.1 jL
                have hSp0 : spineSlot jPrev.castSucc = sp0 := Fin.ext (by dsimp [sp0, spineSlot, jPrev])
                have hSp1 : spineSlot jPrev.succ = sp1 := Fin.ext (by dsimp [sp1, spineSlot, jPrev, jL]; omega)
                rw [hSp0, hSp1, hfz0, hfm0] at hT0
                change Collinear (Process.toZ (f sp1)) (Process.toZ (f mid1)) (Process.toZ (f sp2)) ∧
                  RB2 < bdyLineHeight (f sp1, f sp2) at hT1
                rw [hfm1] at hT1
                have h1NeM : f sp1 ≠ ψ jL := fun h => by
                  have := congrArg Fin.val (hGf.1 (h.trans hfm1.symm)); dsimp [sp1, mid1, spineSlot, midSlot, jL] at this; omega
                have h2NeM : f sp2 ≠ ψ jL := fun h => by
                  have := congrArg Fin.val (hGf.1 (h.trans hfm1.symm)); dsimp [sp2, mid1, spineSlot, midSlot, jL] at this; omega
                have h1Ne2 : f sp1 ≠ f sp2 := fun h => by
                  have := congrArg Fin.val (hGf.1 h); dsimp [sp1, sp2, spineSlot, jL] at this; omega
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h1NeM, h2NeM,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT0.1⟩,
                  band3RegionResPts_subset_cell hn _ M_dir hm D₀ _ (hGf.2.2.1 sp1 (by dsimp [sp1, spineSlot, jL]; omega)),
                  band3RegionResPts_subset_cell hn _ M_dir hm D₀ _ (hGf.2.2.1 sp2 (by dsimp [sp2, spineSlot, jL]; omega)),
                  (collinear_symm_123 hT1.1).1, ?_⟩, ⟨fun _ hT => Bool.noConfusion hT, fun i _ => ?_⟩⟩
                · intro i₁ i₂ hEq; fin_cases i₁ <;> fin_cases i₂ <;> simp [proj] at hEq ⊢
                  · exact (h1Ne2 hEq).elim
                  · exact (h1Ne2 hEq.symm).elim
                · have hR1 := primVec_collinear_rInfVec_eq h1NeM.symm (Ne.symm h1Ne2) hT1.1
                  have hRev : rInfVec (primVec (((f sp1).1 : ℤ) - ((ψ jL).1 : ℤ), ((f sp1).2 : ℤ) - ((ψ jL).2 : ℤ))) =
                      bdyLineHeight (ψ jL, f sp1) := rfl
                  change RB2 < rInfVec (primVec (((f sp1).1 : ℤ) - ((ψ jL).1 : ℤ), ((f sp1).2 : ℤ) - ((ψ jL).2 : ℤ)))
                  rw [hRev, bdyLineHeight_symm]
                  change RB2 < rInfVec (primVec (((ψ jL).1 : ℤ) - ((f sp1).1 : ℤ), ((ψ jL).2 : ℤ) - ((f sp1).2 : ℤ)))
                  rw [hR1]; exact hT1.2
                · fin_cases i <;> simp [proj, hOp1, hOp2]
              have hC : Fib.card ≤ (preExtRealized (coneClosingFamily hn certScheduleBaseActual.R0 M_dir RB2
                  (ψ jL) z0 (ψ jPrev) (band3RegionResCell (reg sp1)) (band3RegionResCell (reg sp2)))
                  (fun _ => false) st).card := by
                rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
              have hCone := hPreExt.2.1 (ψ jL) z0 (ψ jPrev) hpNe hNotCol (fun _ => false)
                (band3RegionResCell (reg sp1)) (band3RegionResCell (reg sp2))
                (band3RegionResCell_mem _) (band3RegionResCell_mem _) (fun _ => hSp1Live) (fun _ => hSp2Live)
              have hRat := coneBaseScale_band1_div_normal_le hn1 hRB2 z0 (ψ jPrev) (fun _ => false)
                (band3RegionResCell (reg sp1)) (band3RegionResCell (reg sp2)) rfl
                (hQSlLo _ hSp1Live.1 hSp1Live.2) (fun _ => hQSlLo _ hSp2Live.1 hSp2Live.2)
              simp only [Bool.false_eq_true, ↓reduceIte] at hRat
              refine le_trans (le_trans (by exact_mod_cast hC) (le_trans hCone hRat)) ?_
              have hEq : (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ 2) / ((n : ℝ) ^ 2) =
                  ((n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ 2 := by field_simp [hnPos.ne'] <;> ring
              rw [hEq]
              have h3Le : (3 : ℝ) ≤ C_w ^ 2 := by nlinarith
              have hLogSq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ hLogGe1
              have hM := mul_le_mul h3Le hLogSq zero_le_one (by positivity)
              have hRest : 0 ≤ (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ 2 *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp1)) *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2)) := by
                have hQ1 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp1)) := (Real.exp_pos _).le
                have hQ2 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2)) := (Real.exp_pos _).le
                positivity
              have hMM := mul_le_mul_of_nonneg_right hM hRest
              linarith only [hMM]
          calc (F.card : ℝ)
              ≤ ∑ _g ∈ F_pre, ((C_w ^ 2) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) *
                  ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ 2) / ((n : ℝ) ^ 2)) *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp1)) *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2))) :=
                le_trans hPart (Finset.sum_le_sum hFib)
            _ = (F_pre.card : ℝ) * ((C_w ^ 2) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) *
                  ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ 2) / ((n : ℝ) ^ 2)) *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp1)) *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2))) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((C_w ^ r2) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ B_pre.card *
                  (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r2 / ((n : ℝ) ^ S_pre.card)) *
                  ∏ i ∈ walkFreeSlots S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ r2 P_pre reg_pre i) *
                  ((C_w ^ 2) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) *
                  ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ 2) / ((n : ℝ) ^ 2)) *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp1)) *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2))) :=
                mul_le_mul_of_nonneg_right hIH (by
                  have hQ1 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp1)) := (Real.exp_pos _).le
                  have hQ2 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2)) := (Real.exp_pos _).le
                  positivity)
            _ = (C_w ^ (r' + 1)) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ B_blk.card *
                  (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (r' + 1) / ((n : ℝ) ^ S.card)) *
                  ∏ i ∈ walkFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg i := by
                have hPow1 : C_w ^ (r' + 1) = C_w ^ r2 * C_w ^ 2 := by rw [hrEq, pow_add]
                have hPow2 : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (r' + 1) =
                    ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ 2 := by rw [hrEq, pow_add]
                rw [hPow1, hPow2, hCardB, hCardS, hProdSplit, pow_succ _ B_pre.card, pow_add (n : ℝ) S_pre.card 2]; ring
        · -- Subcase B: `jPrev ∉ S` and `jL ∈ S` (isolated pin!) → `ruleExtFourCycleBridge` on `(mid0, sp1, sp2)`!
          have hCardS : S.card = S_pre.card + 1 := by
            have hEq : S = insert jL (S_pre.image fun j : Fin r2 => (⟨j.1, by omega⟩ : Fin (r' + 1))) := by
              ext j; simp only [Finset.mem_insert, Finset.mem_image, S_pre, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hj
                by_cases h1 : j = jL
                · exact Or.inl h1
                · have h2 : j ≠ jPrev := fun h => hjPS (h ▸ hj)
                  have hjLt : j.1 < r2 := by
                    have h1' : j.1 ≠ r' := fun h => h1 (Fin.ext (by dsimp [jL]; omega))
                    have h2' : j.1 ≠ r2 := fun h => h2 (Fin.ext (by dsimp [jPrev]; omega))
                    have := j.2; omega
                  exact Or.inr ⟨⟨j.1, hjLt⟩, hj, Fin.ext rfl⟩
              · rintro (rfl | ⟨j', hj', rfl⟩); exact hjLS; exact hj'
            rw [hEq, Finset.card_insert_of_notMem (by
              intro hIn; rcases Finset.mem_image.mp hIn with ⟨j', _, hEq'⟩; have := congrArg Fin.val hEq'; simp only [jL, Fin.val_castSucc, Fin.val_last, Fin.val_mk] at this; have := j'.2; omega),
              Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
          have hMid0Mem : mid0 ∈ walkFreeSlots S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [mid0, midSlot]; omega, fun j hj hEq => ?_⟩
            have : j = jPrev := Fin.ext (by have := congrArg Fin.val hEq; simp only [mid0, midSlot, jPrev, Fin.val_mk] at this ⊢; omega)
            exact hjPS (this ▸ hj)
          have hWalkEq : walkFreeSlots S = insert sp2 (insert sp1 (insert mid0 ((walkFreeSlots S_pre).image
              (fun i : Fin (2 * r2 + 1) => (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1)))))) := by
            ext i; simp only [walkFreeSlots, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hi0, hiS⟩
              by_cases h2 : i = sp2
              · exact Or.inl h2
              · by_cases h1 : i = sp1
                · exact Or.inr (Or.inl h1)
                · by_cases h0 : i = mid0
                  · exact Or.inr (Or.inr (Or.inl h0))
                  · have hM1 : i ≠ mid1 := hiS jL hjLS
                    have hiLt : i.1 < 2 * r2 + 1 := by
                      have : i.1 ≠ 2 * r' + 2 := fun h => h2 (Fin.ext (by dsimp [sp2, spineSlot, jL]; omega))
                      have : i.1 ≠ 2 * r' + 1 := fun h => hM1 (Fin.ext (by dsimp [mid1, midSlot, jL]; omega))
                      have : i.1 ≠ 2 * r' := fun h => h1 (Fin.ext (by dsimp [sp1, spineSlot, jL]; omega))
                      have : i.1 ≠ 2 * r2 + 1 := fun h => h0 (Fin.ext (by dsimp [mid0, midSlot, jPrev]; omega))
                      have := i.2; omega
                    refine Or.inr (Or.inr (Or.inr ⟨⟨i.1, hiLt⟩, ⟨hi0, fun j hj hEq => hiS ⟨j.1, by omega⟩ (Finset.mem_filter.mp hj).2
                      (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))⟩, Fin.ext rfl⟩))
            · rintro (rfl | rfl | rfl | ⟨i', ⟨hi0, hiS⟩, rfl⟩)
              · exact (Finset.mem_filter.mp hSp2Mem).2
              · exact (Finset.mem_filter.mp hSp1Mem).2
              · exact (Finset.mem_filter.mp hMid0Mem).2
              · refine ⟨hi0, fun j hj hEq => ?_⟩
                have hjLt : j.1 < r2 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i'.2; omega
                exact hiS ⟨j.1, hjLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
                  (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
          have hProdSplit : (∏ i ∈ walkFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg i) =
              slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg mid0 *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp1)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2)) *
              ∏ i ∈ walkFreeSlots S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ r2 P_pre reg_pre i := by
            rw [hWalkEq, Finset.prod_insert (by
              simp only [Finset.mem_insert, Finset.mem_image, not_or]; refine ⟨?_, ?_, ?_⟩
              · intro h; have := congrArg Fin.val h; dsimp [sp2, sp1, spineSlot, jL] at this; omega
              · intro h; have := congrArg Fin.val h; dsimp [sp2, mid0, spineSlot, midSlot, jL, jPrev] at this; omega
              · rintro ⟨i', _, hEq⟩; have := congrArg Fin.val hEq; dsimp [sp2, spineSlot, jL] at this; have := i'.2; omega),
              Finset.prod_insert (by
                simp only [Finset.mem_insert, Finset.mem_image, not_or]; constructor
                · intro h; have := congrArg Fin.val h; dsimp [sp1, mid0, spineSlot, midSlot, jL, jPrev] at this; omega
                · rintro ⟨i', _, hEq⟩; have := congrArg Fin.val hEq; dsimp [sp1, spineSlot, jL] at this; have := i'.2; omega),
              Finset.prod_insert (by
                intro hIn; rcases Finset.mem_image.mp hIn with ⟨i', _, hEq⟩; have := congrArg Fin.val hEq; simp only [mid0, midSlot, jPrev, Fin.val_last, Fin.val_mk] at this; have := i'.2; omega),
              ← hProdPreEq, slotWtAt_spineSlot, slotWtAt_spineSlot]; ring
          have hFib : ∀ g ∈ F_pre, ((F.filter fun f => pre2Of f = g).card : ℝ) ≤
              (C_w ^ 2) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) *
                ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ 2) / (n : ℝ)) *
                slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg mid0 *
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp1)) *
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2)) := fun g _ => by
            set Fib := F.filter fun f => pre2Of f = g
            by_cases hEmp : Fib = ∅
            · rw [hEmp, Finset.card_empty, Nat.cast_zero]
              have hW0 : 0 ≤ slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg mid0 := (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
              have hQ1 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp1)) := (Real.exp_pos _).le
              have hQ2 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2)) := (Real.exp_pos _).le
              positivity
            · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
              have hf0F := (Finset.mem_filter.mp hf₀).1
              have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf0F).1).2
              set z0 := g (spineSlot (Fin.last r2))
              have hf0z0 : f₀ sp0 = z0 := by
                have h := congrFun (Finset.mem_filter.mp hf₀).2 (spineSlot (Fin.last r2))
                dsimp only [pre2Of] at h; convert h using 2; exact Fin.ext (by simp [sp0, spineSlot])
              have hf0m1 : f₀ mid1 = ψ jL := (Finset.mem_filter.mp hf0F).2.2 jL hjLS
              have hab : z0 ≠ ψ jL := fun h => by
                have := congrArg Fin.val (hG0.1 (hf0z0.trans (h.trans hf0m1.symm)))
                dsimp [sp0, mid1, spineSlot, midSlot, jL] at this; omega
              let mp : Fin 2 → Bool := fun idx => if idx.1 = 0 then decide (jPrev ∈ P_old) else false
              let proj : (Fin (2 * (r' + 1) + 1) → Fin n × Fin n) → (Fin 3 → Fin n × Fin n) :=
                fun f idx => if idx.1 = 0 then f mid0 else if idx.1 = 1 then f sp1 else f sp2
              have hInj : Set.InjOn proj (Fib : Set _) := by
                intro f₁ hf₁ f₂ hf₂ hEq
                have hp1 := (Finset.mem_filter.mp hf₁).2; have hp2 := (Finset.mem_filter.mp hf₂).2
                have hm11 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2.2 jL hjLS
                have hm12 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2.2 jL hjLS
                funext i
                by_cases hLt : i.1 < 2 * r2 + 1
                · exact (congrFun hp1 ⟨i.1, hLt⟩).trans (congrFun hp2 ⟨i.1, hLt⟩).symm
                · rcases (by have := i.2; omega : i.1 = 2 * r2 + 1 ∨ i.1 = 2 * r' ∨ i.1 = 2 * r' + 1 ∨ i.1 = 2 * r' + 2) with hA | hB | hC | hD
                  · have : i = mid0 := Fin.ext (by dsimp [mid0, midSlot, jPrev]; omega); rw [this]; exact congrFun hEq 0
                  · have : i = sp1 := Fin.ext (by dsimp [sp1, spineSlot, jL]; omega); rw [this]; exact congrFun hEq 1
                  · have : i = mid1 := Fin.ext (by dsimp [mid1, midSlot, jL]; omega); rw [this, hm11, hm12]
                  · have : i = sp2 := Fin.ext (by dsimp [sp2, spineSlot, jL]; omega); rw [this]; exact congrFun hEq 2
              have hSub : Fib.image proj ⊆ preExtRealized
                  (fourCycleBridgeFamily hn certScheduleBaseActual.R0 M_dir RB2 z0 (ψ jL)
                    (band3RegionResCell (reg mid0)) (band3RegionResCell (reg sp1)) (band3RegionResCell (reg sp2)))
                  (fourCycleIsPl mp) st := by
                intro w hw; rcases Finset.mem_image.mp hw with ⟨f, hf, rfl⟩
                have hfF := (Finset.mem_filter.mp hf).1
                have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2
                have hfz0 : f sp0 = z0 := by
                  have h := congrFun (Finset.mem_filter.mp hf).2 (spineSlot (Fin.last r2))
                  dsimp only [pre2Of] at h; convert h using 2; exact Fin.ext (by simp [sp0, spineSlot])
                have hfm1 : f mid1 = ψ jL := (Finset.mem_filter.mp hfF).2.2 jL hjLS
                have hAct0 := (isSlotActiveAt_midSlot st P_old jPrev _).mp ((Finset.mem_filter.mp hfF).2.1 mid0 hMid0Mem)
                have hOp1 : f sp1 ∈ st.openSet :=
                  (isSlotActiveAt_spineSlot st P_old jL.castSucc _).mp ((Finset.mem_filter.mp hfF).2.1 sp1 hSp1Mem)
                have hOp2 : f sp2 ∈ st.openSet :=
                  (isSlotActiveAt_spineSlot st P_old jL.succ _).mp ((Finset.mem_filter.mp hfF).2.1 sp2 hSp2Mem)
                have hT0 := hGf.2.2.2.1 jPrev
                have hT1 := hGf.2.2.2.1 jL
                have hDist01 := hGf.2.2.2.2 jPrev jL (fun h => by have := congrArg Fin.val h; dsimp [jPrev, jL] at this; omega)
                have hSp0 : spineSlot jPrev.castSucc = sp0 := Fin.ext (by dsimp [sp0, spineSlot, jPrev])
                have hSp1 : spineSlot jPrev.succ = sp1 := Fin.ext (by dsimp [sp1, spineSlot, jPrev, jL]; omega)
                rw [hSp0, hSp1, hfz0] at hT0 hDist01
                change Collinear (Process.toZ (f sp1)) (Process.toZ (f mid1)) (Process.toZ (f sp2)) ∧
                  RB2 < bdyLineHeight (f sp1, f sp2) at hT1
                rw [hfm1] at hT1
                have h0NeA : f mid0 ≠ z0 := fun h => by
                  have := congrArg Fin.val (hGf.1 (h.trans hfz0.symm)); dsimp [mid0, sp0, spineSlot, midSlot, jPrev] at this; omega
                have h1NeA : f sp1 ≠ z0 := fun h => by
                  have := congrArg Fin.val (hGf.1 (h.trans hfz0.symm)); dsimp [sp1, sp0, spineSlot, jL] at this; omega
                have h1NeB : f sp1 ≠ ψ jL := fun h => by
                  have := congrArg Fin.val (hGf.1 (h.trans hfm1.symm)); dsimp [sp1, mid1, spineSlot, midSlot, jL] at this; omega
                have h2NeB : f sp2 ≠ ψ jL := fun h => by
                  have := congrArg Fin.val (hGf.1 (h.trans hfm1.symm)); dsimp [sp2, mid1, spineSlot, midSlot, jL] at this; omega
                have hNotCol : ¬ Collinear (Process.toZ z0) (Process.toZ (ψ jL)) (Process.toZ (f sp1)) := by
                  intro hC
                  rcases hDist01 with hNS1 | hNS2
                  · exact hNS1 (by unfold Collinear; ring)
                  · apply hNS2
                    have hS1B : Process.toZ (f sp1) ≠ Process.toZ (ψ jL) := fun h => h1NeB (toZ_injective h)
                    have hColS1BZ0 : Collinear (Process.toZ (f sp1)) (Process.toZ (ψ jL)) (Process.toZ z0) :=
                      (collinear_symm_123 hC).2.2.1
                    have hColS1Z0S2 : Collinear (Process.toZ (f sp1)) (Process.toZ z0) (Process.toZ (f sp2)) :=
                      collinear_trans_of_ne hS1B hColS1BZ0 hT1.1
                    exact (collinear_symm_123 hColS1Z0S2).1
                have hR1 : RB2 < rInfVec (primVec (((f sp1).1 : ℤ) - ((ψ jL).1 : ℤ), ((f sp1).2 : ℤ) - ((ψ jL).2 : ℤ))) := by
                  have h1Ne2 : f sp1 ≠ f sp2 := fun h => by
                    have := congrArg Fin.val (hGf.1 h); dsimp [sp1, sp2, spineSlot, jL] at this; omega
                  have hE := primVec_collinear_rInfVec_eq h1NeB.symm h1Ne2.symm hT1.1
                  have hRev : rInfVec (primVec (((f sp1).1 : ℤ) - ((ψ jL).1 : ℤ), ((f sp1).2 : ℤ) - ((ψ jL).2 : ℤ))) =
                      bdyLineHeight (ψ jL, f sp1) := rfl
                  rw [hRev, bdyLineHeight_symm]
                  change RB2 < rInfVec (primVec (((ψ jL).1 : ℤ) - ((f sp1).1 : ℤ), ((ψ jL).2 : ℤ) - ((f sp1).2 : ℤ)))
                  rw [hE]; exact hT1.2
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
                  h0NeA, h1NeA, h1NeB, h2NeB,
                  band3RegionResPts_subset_cell hn _ M_dir hm D₀ _ (hGf.2.2.1 mid0 (by dsimp [mid0, midSlot]; omega)),
                  band3RegionResPts_subset_cell hn _ M_dir hm D₀ _ (hGf.2.2.1 sp1 (by dsimp [sp1, spineSlot, jL]; omega)),
                  band3RegionResPts_subset_cell hn _ M_dir hm D₀ _ (hGf.2.2.1 sp2 (by dsimp [sp2, spineSlot, jL]; omega)),
                  hNotCol, hT0.1, (collinear_symm_123 hT1.1).2.2.2.1, hT0.2, hR1⟩, ?_, ?_⟩
                · intro i₁ i₂ hEq
                  fin_cases i₁ <;> fin_cases i₂ <;> simp [proj] at hEq ⊢
                  · have := congrArg Fin.val (hGf.1 hEq); dsimp [mid0, sp1, spineSlot, midSlot, jPrev, jL] at this; omega
                  · have := congrArg Fin.val (hGf.1 hEq); dsimp [mid0, sp2, spineSlot, midSlot, jPrev, jL] at this; omega
                  · have := congrArg Fin.val (hGf.1 hEq); dsimp [mid0, sp1, spineSlot, midSlot, jPrev, jL] at this; omega
                  · have := congrArg Fin.val (hGf.1 hEq); dsimp [sp1, sp2, spineSlot, jL] at this; omega
                  · have := congrArg Fin.val (hGf.1 hEq); dsimp [mid0, sp2, spineSlot, midSlot, jPrev, jL] at this; omega
                  · have := congrArg Fin.val (hGf.1 hEq); dsimp [sp1, sp2, spineSlot, jL] at this; omega
                · intro i hT; fin_cases i <;> simp [fourCycleIsPl, mp, proj] at hT ⊢
                  rwa [if_pos hT] at hAct0
                · intro i hF; fin_cases i <;> simp [fourCycleIsPl, mp, proj] at hF ⊢
                  · rwa [if_neg hF] at hAct0
                  · exact hOp1
                  · exact hOp2
              have hC : Fib.card ≤ (preExtRealized (fourCycleBridgeFamily hn certScheduleBaseActual.R0 M_dir RB2 z0 (ψ jL)
                  (band3RegionResCell (reg mid0)) (band3RegionResCell (reg sp1)) (band3RegionResCell (reg sp2)))
                  (fourCycleIsPl mp) st).card := by
                rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
              have hMid0Live : mp 0 = false →
                  paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg mid0)) ∧
                  k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg mid0)) := fun hF => by
                have hNotOld : jPrev ∉ P_old := by simpa [mp] using hF
                exact hLive mid0 hMid0Mem (by
                  rintro ⟨j, hjP, hEq⟩
                  have : j = jPrev := Fin.ext (by have := congrArg Fin.val hEq; simp only [mid0, midSlot, jPrev, Fin.val_mk] at this ⊢; omega)
                  exact hNotOld (this ▸ hjP))
              have h4c := hPreExt.2.2 z0 (ψ jL) hab mp
                (band3RegionResCell (reg mid0)) (band3RegionResCell (reg sp1)) (band3RegionResCell (reg sp2))
                (band3RegionResCell_mem _) (band3RegionResCell_mem _) (band3RegionResCell_mem _)
                hMid0Live hSp1Live (fun _ => hSp2Live)
              have hRat := fourCycleBaseScale_div_normal_le hn1 hRB2 mp
                (band3RegionResCell (reg mid0)) (band3RegionResCell (reg sp1)) (band3RegionResCell (reg sp2))
                (fun hF => hQSlLo _ (hMid0Live hF).1 (hMid0Live hF).2)
                (hQSlLo _ hSp1Live.1 hSp1Live.2) (fun _ => hQSlLo _ hSp2Live.1 hSp2Live.2) rfl
              have hW0Eq : (if mp 0 then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg mid0))) =
                  slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg mid0 := by
                rw [slotWtAt_midSlot]; dsimp only [mp]; simp only [Fin.val_zero, ↓reduceIte, decide_eq_true_eq]; rfl
              have hW2Eq : (if mp 1 then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2))) =
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2)) := by simp [mp]
              rw [hW0Eq, hW2Eq] at hRat
              refine le_trans (le_trans (by exact_mod_cast hC) (le_trans h4c hRat)) ?_
              have hEq : (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ 2) / (n : ℝ) =
                  ((n : ℝ) ^ 3) * (Real.log (n : ℝ)) ^ 2 := by field_simp [hnPos.ne'] <;> ring
              rw [hEq]
              have h10Le : (10 : ℝ) ≤ C_w ^ 2 := by nlinarith
              have hLogSq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ hLogGe1
              have hM := mul_le_mul h10Le hLogSq zero_le_one (by positivity)
              have hRest : 0 ≤ (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ 3 *
                  slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg mid0 *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp1)) *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2)) := by
                have := (slotWtAt_pos hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg mid0).le
                have hQ1 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp1)) := (Real.exp_pos _).le
                have hQ2 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2)) := (Real.exp_pos _).le
                positivity
              have hMM := mul_le_mul_of_nonneg_right hM hRest
              linarith only [hMM]
          calc (F.card : ℝ)
              ≤ ∑ _g ∈ F_pre, ((C_w ^ 2) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) *
                  ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ 2) / (n : ℝ)) *
                  slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg mid0 *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp1)) *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2))) :=
                le_trans hPart (Finset.sum_le_sum hFib)
            _ = (F_pre.card : ℝ) * ((C_w ^ 2) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) *
                  ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ 2) / (n : ℝ)) *
                  slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg mid0 *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp1)) *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2))) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((C_w ^ r2) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ B_pre.card *
                  (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r2 / ((n : ℝ) ^ S_pre.card)) *
                  ∏ i ∈ walkFreeSlots S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ r2 P_pre reg_pre i) *
                  ((C_w ^ 2) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) *
                  ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ 2) / (n : ℝ)) *
                  slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg mid0 *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp1)) *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2))) :=
                mul_le_mul_of_nonneg_right hIH (by
                  have := (slotWtAt_pos hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg mid0).le
                  have hQ1 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp1)) := (Real.exp_pos _).le
                  have hQ2 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg sp2)) := (Real.exp_pos _).le
                  positivity)
            _ = (C_w ^ (r' + 1)) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ B_blk.card *
                  (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (r' + 1) / ((n : ℝ) ^ S.card)) *
                  ∏ i ∈ walkFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg i := by
                have hPow1 : C_w ^ (r' + 1) = C_w ^ r2 * C_w ^ 2 := by rw [hrEq, pow_add]
                have hPow2 : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (r' + 1) =
                    ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ 2 := by rw [hrEq, pow_add]
                rw [hPow1, hPow2, hCardB, hCardS, hProdSplit, pow_succ _ B_pre.card, pow_succ (n : ℝ) S_pre.card]; ring
      · -- `jL ∉ B_blk`: peel single last triple `jL` (identical to `card_walk_pin_simple_le`, using `1 / RB2 ≤ 1`)!
        let P_pre : Finset (Fin r') := Finset.univ.filter fun j => j.castSucc ∈ P_old
        let S_pre : Finset (Fin r') := Finset.univ.filter fun j => j.castSucc ∈ S
        let B_pre : Finset (Fin r') := Finset.univ.filter fun j => j.castSucc ∈ B_blk
        let reg_pre : Fin (2 * r' + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀ :=
          fun i => reg ⟨i.1, by have := i.2; omega⟩
        let ψ_pre : Fin r' → Fin n × Fin n := fun j => ψ j.castSucc
        let preOf : (Fin (2 * (r' + 1) + 1) → Fin n × Fin n) → (Fin (2 * r' + 1) → Fin n × Fin n) :=
          fun f i => f ⟨i.1, by have := i.2; omega⟩
        let F_pre := (geoWalkFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ r' a reg_pre).filter fun g =>
          (∀ i ∈ walkFreeSlots S_pre, IsSlotActiveAt st P_pre i (g i)) ∧ (∀ j ∈ S_pre, g (midSlot j) = ψ_pre j)
        have hBPre : IsTwoSepBlockAnchors S_pre B_pre :=
          ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBBlk.1 (Finset.mem_filter.mp hj).2⟩,
           fun j hj => hBBlk.2.1 _ (Finset.mem_filter.mp hj).2,
           fun j₁ hj₁ j₂ hj₂ hne => hBBlk.2.2 _ (Finset.mem_filter.mp hj₁).2 _ (Finset.mem_filter.mp hj₂).2
             (fun h => hne (Fin.castSucc_injective _ h))⟩
        have hCardB : B_blk.card = B_pre.card := by
          have hEq : B_blk = B_pre.image Fin.castSucc := by
            ext j; simp only [Finset.mem_image, B_pre, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hj
              have hNe : j ≠ jL := fun h => hjB (h ▸ hj)
              have hjLt : j.1 < r' := by have := j.2; have hNeV : j.1 ≠ r' := fun h => hNe (Fin.ext (by simpa [jL] using h)); omega
              exact ⟨⟨j.1, hjLt⟩, (by convert hj using 1; exact Fin.ext rfl), Fin.ext rfl⟩
            · rintro ⟨j', hj', rfl⟩; exact hj'
          rw [hEq, Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
        have hLivePre : ∀ i ∈ walkFreeSlots S_pre, ¬ (∃ j ∈ P_pre, i = midSlot j) →
            paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg_pre i)) ∧
            k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg_pre i)) := by
          intro i hi hNotPl
          have hi' : (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1)) ∈ walkFreeSlots S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1, fun j hj hEq => ?_⟩
            have hjLt : j.1 < r' := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
            exact (Finset.mem_filter.mp hi).2.2 ⟨j.1, hjLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by convert hj using 1; exact Fin.ext rfl)⟩)
              (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
          refine hLive ⟨i.1, by have := i.2; omega⟩ hi' ?_
          rintro ⟨j, hjP, hEq⟩
          have hjLt : j.1 < r' := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
          exact hNotPl ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by convert hjP using 1; exact Fin.ext rfl)⟩,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
        have hPreMem : ∀ f ∈ F, preOf f ∈ F_pre := by
          intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfPin⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hRoot, hReg, hTrip, hDist⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hRoot, ?_, ?_, ?_⟩, ?_, ?_⟩
          · intro i₁ i₂ hEq; have := congrArg Fin.val (hInj hEq); dsimp at this; exact Fin.ext this
          · intro i hi0; exact hReg ⟨i.1, by have := i.2; omega⟩ hi0
          · intro j; exact hTrip j.castSucc
          · intro j₁ j₂ hne; exact hDist j₁.castSucc j₂.castSucc (fun h => hne (Fin.castSucc_injective _ h))
          · intro i hi
            have hi' : (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1)) ∈ walkFreeSlots S := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1, fun j hj hEq => ?_⟩
              have hjLt : j.1 < r' := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
              exact (Finset.mem_filter.mp hi).2.2 ⟨j.1, hjLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by convert hj using 1; exact Fin.ext rfl)⟩)
                (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
            have hA := hfAct ⟨i.1, by have := i.2; omega⟩ hi'
            have hIff : (∃ j ∈ P_pre, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1)) = midSlot j) := by
              constructor
              · rintro ⟨j, hj, rfl⟩; exact ⟨j.castSucc, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot])⟩
              · rintro ⟨j, hj, hEq⟩
                have hjLt : j.1 < r' := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
                exact ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by convert hj using 1; exact Fin.ext rfl)⟩,
                  Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
            unfold IsSlotActiveAt at hA ⊢; dsimp only [preOf]; simp only [hIff]; exact hA
          · intro j hj; exact hfPin j.castSucc (Finset.mem_filter.mp hj).2
        have hIH := ih r' (Nat.lt_succ_self r') a ha P_pre S_pre B_pre hBPre reg_pre hLivePre ψ_pre
        have hPart : (F.card : ℝ) ≤ ∑ g ∈ F_pre, ((F.filter fun f => preOf f = g).card : ℝ) := by
          have hSub : F ⊆ F_pre.biUnion (fun g => F.filter fun f => preOf f = g) := fun f hf =>
            Finset.mem_biUnion.mpr ⟨preOf f, hPreMem f hf, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
          exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
        let spPrev : Fin (2 * (r' + 1) + 1) := spineSlot jL.castSucc
        let midL : Fin (2 * (r' + 1) + 1) := midSlot jL
        let spL : Fin (2 * (r' + 1) + 1) := spineSlot jL.succ
        have hSpLMem : spL ∈ walkFreeSlots S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [spL, spineSlot]; omega, fun j _ hEq => ?_⟩
          have := congrArg Fin.val hEq; dsimp [spL, spineSlot, midSlot] at this; omega
        have hSpLLive := hLive spL hSpLMem (by
          rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spL, spineSlot, midSlot] at this; omega)
        have hProdPreEq : (∏ i ∈ walkFreeSlots S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ r' P_pre reg_pre i) =
            ∏ i ∈ (walkFreeSlots S_pre).image (fun i : Fin (2 * r' + 1) => (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1))),
              slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg i := by
          rw [Finset.prod_image (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hIff : (∃ j ∈ P_pre, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1)) = midSlot j) := by
            constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨j.castSucc, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot])⟩
            · rintro ⟨j, hj, hEq⟩
              have hjLt : j.1 < r' := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
              exact ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by convert hj using 1; exact Fin.ext rfl)⟩,
                Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
          unfold slotWtAt; dsimp only [reg_pre]; simp only [hIff]
        -- Bound each fiber over `g ∈ F_pre` via 1-step `card_walk_pin_simple_le`!
        let S1 : Finset (Fin 1) := if jL ∈ S then {0} else ∅
        let P1 : Finset (Fin 1) := if jL ∈ P_old then {0} else ∅
        let reg1 : Fin 3 → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀ :=
          fun i => if i.1 = 0 then reg spPrev else if i.1 = 1 then reg midL else reg spL
        have hStep1 : ∀ g ∈ F_pre, ((F.filter fun f => preOf f = g).card : ℝ) ≤
            C_w * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / ((n : ℝ) ^ S1.card)) *
              ∏ i ∈ walkFreeSlots S1, slotWtAt hn M_dir RB2 k m_micro D₀ 1 P1 reg1 i := fun g hg => by
          set zPrev := g (spineSlot (Fin.last r'))
          have hzNotPl : zPrev ∉ st.placed := by
            by_cases hr0 : r' = 0
            · subst hr0; have hR : g (spineSlot (Fin.last 0)) = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2.2.1; dsimp only [zPrev]; rw [hR]; exact ha
            · have hMem : spineSlot (Fin.last r') ∈ walkFreeSlots S_pre := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [spineSlot]; omega, fun j _ hEq => ?_⟩
                have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega
              exact Finset.disjoint_left.mp hDisj ((isSlotActiveAt_spineSlot st P_pre (Fin.last r') _).mp
                ((Finset.mem_filter.mp hg).2.1 _ hMem))
          have hLive1 : ∀ i ∈ walkFreeSlots S1, ¬ (∃ j ∈ P1, i = midSlot j) →
              paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg1 i)) ∧
              k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg1 i)) := by
            intro i hi hNotPl
            have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2.1
            rcases (by have := i.2; omega : i.1 = 1 ∨ i.1 = 2) with h1 | h2
            · have hR1 : reg1 i = reg midL := by dsimp only [reg1]; rw [if_neg (by omega), if_pos h1]
              rw [hR1]
              have hNotInS : jL ∉ S := fun hS =>
                (Finset.mem_filter.mp hi).2.2 0 (by simp [S1, hS]) (Fin.ext (by dsimp [midSlot]; omega))
              have hMidM : midL ∈ walkFreeSlots S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [midL, midSlot]; omega,
                fun j hj hEq => hNotInS ((Fin.ext (by have := congrArg Fin.val hEq; simp only [midL, midSlot, jL, Fin.val_last, Fin.val_mk] at this ⊢; omega) : j = jL) ▸ hj)⟩
              exact hLive midL hMidM (by
                rintro ⟨j, hjP, hEq⟩
                have hjE : j = jL := Fin.ext (by have := congrArg Fin.val hEq; simp only [midL, midSlot, jL, Fin.val_last, Fin.val_mk] at this ⊢; omega)
                exact hNotPl ⟨0, by simp [P1, hjE ▸ hjP], Fin.ext (by dsimp [midSlot]; omega)⟩)
            · have hR2 : reg1 i = reg spL := by dsimp only [reg1]; rw [if_neg (by omega), if_neg (by omega)]
              rw [hR2]; exact hSpLLive
          have h1Simp := card_walk_pin_simple_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
            hQSlLo hMomMicro hMomBdy 1 zPrev hzNotPl P1 S1 reg1 hLive1 (fun _ => ψ jL)
          have hRB2Le1 : (1 / (RB2 : ℝ)) ^ S1.card ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one hRB2Pos]; exact_mod_cast hRB2)
          let tail1 : (Fin (2 * (r' + 1) + 1) → Fin n × Fin n) → (Fin 3 → Fin n × Fin n) :=
            fun f i => if i.1 = 0 then f spPrev else if i.1 = 1 then f midL else f spL
          have hInj : Set.InjOn tail1 ((F.filter fun f => preOf f = g) : Set _) := by
            intro f₁ hf₁ f₂ hf₂ hEq
            have hp1 := (Finset.mem_filter.mp hf₁).2; have hp2 := (Finset.mem_filter.mp hf₂).2
            funext i
            by_cases hLt : i.1 < 2 * r' + 1
            · exact (congrFun hp1 ⟨i.1, hLt⟩).trans (congrFun hp2 ⟨i.1, hLt⟩).symm
            · rcases (by have := i.2; omega : i.1 = 2 * r' + 1 ∨ i.1 = 2 * r' + 2) with h1 | h2
              · have : i = midL := Fin.ext (by dsimp [midL, midSlot, jL]; omega); rw [this]; exact congrFun hEq 1
              · have : i = spL := Fin.ext (by dsimp [spL, spineSlot, jL]; omega); rw [this]; exact congrFun hEq 2
          have hSub : (F.filter fun f => preOf f = g).image tail1 ⊆
              (geoWalkFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ 1 zPrev reg1).filter fun h =>
                (∀ i ∈ walkFreeSlots S1, IsSlotActiveAt st P1 i (h i)) ∧ (∀ j ∈ S1, h (midSlot j) = ψ jL) := by
            intro h hh; rcases Finset.mem_image.mp hh with ⟨f, hf, rfl⟩
            have hfF := (Finset.mem_filter.mp hf).1
            have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2
            have hPreF : f spPrev = zPrev := by
              have h := congrFun (Finset.mem_filter.mp hf).2 (spineSlot (Fin.last r'))
              dsimp only [preOf] at h; convert h using 2; exact Fin.ext (by simp [spPrev, spineSlot, jL])
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simpa [tail1, spineSlot] using hPreF, ?_, ?_, ?_⟩, ?_, ?_⟩
            · intro i₁ i₂ hEq; fin_cases i₁ <;> fin_cases i₂ <;> simp [tail1] at hEq ⊢
              · have := congrArg Fin.val (hGf.1 hEq); dsimp [spPrev, midL, spineSlot, midSlot, jL] at this; omega
              · have := congrArg Fin.val (hGf.1 hEq); dsimp [spPrev, spL, spineSlot, jL] at this; omega
              · have := congrArg Fin.val (hGf.1 hEq); dsimp [spPrev, midL, spineSlot, midSlot, jL] at this; omega
              · have := congrArg Fin.val (hGf.1 hEq); dsimp [midL, spL, spineSlot, midSlot, jL] at this; omega
              · have := congrArg Fin.val (hGf.1 hEq); dsimp [spPrev, spL, spineSlot, jL] at this; omega
              · have := congrArg Fin.val (hGf.1 hEq); dsimp [midL, spL, spineSlot, midSlot, jL] at this; omega
            · intro i hi0; fin_cases i
              · exact (hi0 rfl).elim
              · exact hGf.2.2.1 midL (by dsimp [midL, midSlot]; omega)
              · exact hGf.2.2.1 spL (by dsimp [spL, spineSlot]; omega)
            · intro j; fin_cases j; exact hGf.2.2.2.1 jL
            · intro j₁ j₂ hne; exact (hne (Subsingleton.elim j₁ j₂)).elim
            · intro i hi; fin_cases i
              · exact ((Finset.mem_filter.mp hi).2.1 rfl).elim
              · have hNotInS : jL ∉ S := fun hS =>
                  (Finset.mem_filter.mp hi).2.2 0 (by simp [S1, hS]) (Fin.ext (by dsimp [midSlot]))
                have hMidM : midL ∈ walkFreeSlots S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [midL, midSlot]; omega,
                  fun j hj hEq => hNotInS ((Fin.ext (by have := congrArg Fin.val hEq; simp only [midL, midSlot, jL, Fin.val_last, Fin.val_mk] at this ⊢; omega) : j = jL) ▸ hj)⟩
                have hA := (isSlotActiveAt_midSlot st P_old jL _).mp ((Finset.mem_filter.mp hfF).2.1 midL hMidM)
                have hB := (isSlotActiveAt_midSlot st P1 (0 : Fin 1) (tail1 f 1)).mpr (by
                  by_cases hP : jL ∈ P_old <;> simp [P1, tail1, hP] at hA ⊢ <;> exact hA)
                exact hB
              · exact (isSlotActiveAt_spineSlot st P1 (Fin.last 1) _).mpr
                  ((isSlotActiveAt_spineSlot st P_old jL.succ _).mp ((Finset.mem_filter.mp hfF).2.1 spL hSpLMem))
            · intro j hj; have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
              have hjS : jL ∈ S := by by_contra hN; simp [S1, hN] at hj
              have h := (Finset.mem_filter.mp hfF).2.2 jL hjS
              change f midL = ψ jL at h
              simpa [tail1, midSlot] using h
          have hC := (Finset.card_image_of_injOn hInj).symm.le.trans (Finset.card_le_card hSub)
          have h1Simp' : (((geoWalkFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ 1 zPrev reg1).filter fun h =>
              (∀ i ∈ walkFreeSlots S1, IsSlotActiveAt st P1 i (h i)) ∧ (∀ j ∈ S1, h (midSlot j) = ψ jL)).card : ℝ) ≤
              C_w * (1 / (RB2 : ℝ)) ^ S1.card * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / (n : ℝ) ^ S1.card) *
              ∏ i ∈ walkFreeSlots S1, slotWtAt hn M_dir RB2 k m_micro D₀ 1 P1 reg1 i := by
            simpa only [pow_one] using h1Simp
          have hNN : 0 ≤ C_w * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / (n : ℝ) ^ S1.card) *
              ∏ i ∈ walkFreeSlots S1, slotWtAt hn M_dir RB2 k m_micro D₀ 1 P1 reg1 i :=
            mul_nonneg (mul_nonneg hCw0 (by positivity)) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
          have hDrop : C_w * (1 / (RB2 : ℝ)) ^ S1.card * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / (n : ℝ) ^ S1.card) *
              (∏ i ∈ walkFreeSlots S1, slotWtAt hn M_dir RB2 k m_micro D₀ 1 P1 reg1 i) ≤
              C_w * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / (n : ℝ) ^ S1.card) *
              (∏ i ∈ walkFreeSlots S1, slotWtAt hn M_dir RB2 k m_micro D₀ 1 P1 reg1 i) := by
            have hM := mul_le_mul_of_nonneg_right hRB2Le1 hNN
            linarith only [hM, show C_w * (1 / (RB2 : ℝ)) ^ S1.card * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / (n : ℝ) ^ S1.card) *
                (∏ i ∈ walkFreeSlots S1, slotWtAt hn M_dir RB2 k m_micro D₀ 1 P1 reg1 i) =
              (1 / (RB2 : ℝ)) ^ S1.card * (C_w * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / (n : ℝ) ^ S1.card) *
                (∏ i ∈ walkFreeSlots S1, slotWtAt hn M_dir RB2 k m_micro D₀ 1 P1 reg1 i)) by ring]
          exact le_trans (le_trans (by exact_mod_cast hC) h1Simp') hDrop
        have hCardS : S.card = S_pre.card + S1.card := by
          by_cases hjS : jL ∈ S
          · have h1 : S1.card = 1 := by simp [S1, hjS]
            have hEq : S = insert jL (S_pre.image Fin.castSucc) := by
              ext j; simp only [Finset.mem_insert, Finset.mem_image, S_pre, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hj
                by_cases hE : j = jL; exact Or.inl hE
                have hjLt : j.1 < r' := by have := j.2; have hNeV : j.1 ≠ r' := fun h => hE (Fin.ext (by simpa [jL] using h)); omega
                exact Or.inr ⟨⟨j.1, hjLt⟩, (by convert hj using 1; exact Fin.ext rfl), Fin.ext rfl⟩
              · rintro (rfl | ⟨j', hj', rfl⟩); exact hjS; exact hj'
            rw [h1, hEq, Finset.card_insert_of_notMem (by
              intro hIn; rcases Finset.mem_image.mp hIn with ⟨j', _, hEq'⟩; have := congrArg Fin.val hEq'; simp only [jL, Fin.val_castSucc, Fin.val_last, Fin.val_mk] at this; have := j'.2; omega),
              Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
          · have h0 : S1.card = 0 := by simp [S1, hjS]
            have hEq : S = S_pre.image Fin.castSucc := by
              ext j; simp only [Finset.mem_image, S_pre, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hj
                have hE : j ≠ jL := fun h => hjS (h ▸ hj)
                have hjLt : j.1 < r' := by have := j.2; have hNeV : j.1 ≠ r' := fun h => hE (Fin.ext (by simpa [jL] using h)); omega
                exact ⟨⟨j.1, hjLt⟩, (by convert hj using 1; exact Fin.ext rfl), Fin.ext rfl⟩
              · rintro ⟨j', hj', rfl⟩; exact hj'
            rw [h0, add_zero, hEq, Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
        have hProdSplit : (∏ i ∈ walkFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg i) =
            (∏ i ∈ walkFreeSlots S1, slotWtAt hn M_dir RB2 k m_micro D₀ 1 P1 reg1 i) *
            ∏ i ∈ walkFreeSlots S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ r' P_pre reg_pre i := by
          by_cases hjS : jL ∈ S
          · have hW1 : walkFreeSlots S1 = {⟨2, by omega⟩} := by
              ext i; fin_cases i <;> simp [walkFreeSlots, S1, hjS, midSlot]
            have hWS : walkFreeSlots S = insert spL ((walkFreeSlots S_pre).image
                (fun i : Fin (2 * r' + 1) => (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1)))) := by
              ext i; simp only [walkFreeSlots, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hi0, hiS⟩
                by_cases hE : i = spL; exact Or.inl hE
                have hM : i ≠ midL := hiS jL hjS
                have hiLt : i.1 < 2 * r' + 1 := by
                  have : i.1 ≠ 2 * r' + 2 := fun h => hE (Fin.ext (by dsimp [spL, spineSlot, jL]; omega))
                  have : i.1 ≠ 2 * r' + 1 := fun h => hM (Fin.ext (by dsimp [midL, midSlot, jL]; omega))
                  have := i.2; omega
                refine Or.inr ⟨⟨i.1, hiLt⟩, ⟨hi0, fun j hj hEq => hiS j.castSucc (Finset.mem_filter.mp hj).2
                  (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))⟩, Fin.ext rfl⟩
              · rintro (rfl | ⟨i', ⟨hi0, hiS⟩, rfl⟩)
                · exact (Finset.mem_filter.mp hSpLMem).2
                · refine ⟨hi0, fun j hj hEq => ?_⟩
                  have hjLt : j.1 < r' := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i'.2; omega
                  exact hiS ⟨j.1, hjLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by convert hj using 1; exact Fin.ext rfl)⟩)
                    (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
            rw [hW1, Finset.prod_singleton, hWS, Finset.prod_insert (by
              intro hIn; rcases Finset.mem_image.mp hIn with ⟨i', _, hEq⟩; have := congrArg Fin.val hEq; simp only [spL, spineSlot, jL, Fin.val_succ, Fin.val_last, Fin.val_mk] at this; have := i'.2; omega),
              ← hProdPreEq]
            congr 1
            have h2Eq : (⟨2, by omega⟩ : Fin 3) = spineSlot (Fin.last 1) := rfl
            rw [h2Eq, slotWtAt_spineSlot, slotWtAt_spineSlot]; simp [reg1, spL, spineSlot]
          · have hW1 : walkFreeSlots S1 = {⟨1, by omega⟩, ⟨2, by omega⟩} := by
              ext i; fin_cases i <;> simp [walkFreeSlots, S1, hjS]
            have hMidM : midL ∈ walkFreeSlots S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [midL, midSlot]; omega,
              fun j hj hEq => hjS ((Fin.ext (by have := congrArg Fin.val hEq; simp only [midL, midSlot, jL, Fin.val_last, Fin.val_mk] at this ⊢; omega) : j = jL) ▸ hj)⟩
            have hWS : walkFreeSlots S = insert spL (insert midL ((walkFreeSlots S_pre).image
                (fun i : Fin (2 * r' + 1) => (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (r' + 1) + 1))))) := by
              ext i; simp only [walkFreeSlots, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hi0, hiS⟩
                by_cases hE : i = spL; exact Or.inl hE
                by_cases hM : i = midL; exact Or.inr (Or.inl hM)
                have hiLt : i.1 < 2 * r' + 1 := by
                  have : i.1 ≠ 2 * r' + 2 := fun h => hE (Fin.ext (by dsimp [spL, spineSlot, jL]; omega))
                  have : i.1 ≠ 2 * r' + 1 := fun h => hM (Fin.ext (by dsimp [midL, midSlot, jL]; omega))
                  have := i.2; omega
                refine Or.inr (Or.inr ⟨⟨i.1, hiLt⟩, ⟨hi0, fun j hj hEq => hiS j.castSucc (Finset.mem_filter.mp hj).2
                  (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))⟩, Fin.ext rfl⟩)
              · rintro (rfl | rfl | ⟨i', ⟨hi0, hiS⟩, rfl⟩)
                · exact (Finset.mem_filter.mp hSpLMem).2
                · exact (Finset.mem_filter.mp hMidM).2
                · refine ⟨hi0, fun j hj hEq => ?_⟩
                  have hjLt : j.1 < r' := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i'.2; omega
                  exact hiS ⟨j.1, hjLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by convert hj using 1; exact Fin.ext rfl)⟩)
                    (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
            rw [hW1, Finset.prod_pair (fun h => by have := congrArg Fin.val h; simp at this), hWS, Finset.prod_insert (by
              simp only [Finset.mem_insert, Finset.mem_image, not_or]; constructor
              · intro h; have := congrArg Fin.val h; dsimp [spL, midL, spineSlot, midSlot, jL] at this; omega
              · rintro ⟨i', _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spL, spineSlot, jL] at this; have := i'.2; omega),
              Finset.prod_insert (by
                intro hIn; rcases Finset.mem_image.mp hIn with ⟨i', _, hEq⟩; have := congrArg Fin.val hEq; simp only [midL, midSlot, jL, Fin.val_last, Fin.val_mk] at this; have := i'.2; omega),
              ← hProdPreEq]
            have h1Eq : (⟨1, by omega⟩ : Fin 3) = midSlot (0 : Fin 1) := rfl
            have h2Eq : (⟨2, by omega⟩ : Fin 3) = spineSlot (Fin.last 1) := rfl
            rw [h1Eq, h2Eq, slotWtAt_midSlot, slotWtAt_midSlot, slotWtAt_spineSlot, slotWtAt_spineSlot]
            have hP1Iff : ((0 : Fin 1) ∈ P1) ↔ jL ∈ P_old := by by_cases h : jL ∈ P_old <;> simp [P1, h]
            have h1R : reg1 (midSlot (0 : Fin 1)) = reg midL := rfl
            have h2R : reg1 (spineSlot (Fin.last 1)) = reg spL := rfl
            rw [h1R, h2R]; simp only [hP1Iff]; ring
        calc (F.card : ℝ)
            ≤ ∑ _g ∈ F_pre, (C_w * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / ((n : ℝ) ^ S1.card)) *
                ∏ i ∈ walkFreeSlots S1, slotWtAt hn M_dir RB2 k m_micro D₀ 1 P1 reg1 i) :=
              le_trans hPart (Finset.sum_le_sum hStep1)
          _ = (F_pre.card : ℝ) * (C_w * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / ((n : ℝ) ^ S1.card)) *
                ∏ i ∈ walkFreeSlots S1, slotWtAt hn M_dir RB2 k m_micro D₀ 1 P1 reg1 i) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((C_w ^ r') * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ B_pre.card *
                (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r' / ((n : ℝ) ^ S_pre.card)) *
                ∏ i ∈ walkFreeSlots S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ r' P_pre reg_pre i) *
                (C_w * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / ((n : ℝ) ^ S1.card)) *
                ∏ i ∈ walkFreeSlots S1, slotWtAt hn M_dir RB2 k m_micro D₀ 1 P1 reg1 i) :=
              mul_le_mul_of_nonneg_right hIH (mul_nonneg (mul_nonneg hCw0 (by positivity))
                (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
          _ = (C_w ^ (r' + 1)) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ B_blk.card *
                (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (r' + 1) / ((n : ℝ) ^ S.card)) *
                ∏ i ∈ walkFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ (r' + 1) P_old reg i := by
              rw [hCardB, hCardS, hProdSplit, pow_succ C_w r', pow_succ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) r',
                pow_add (n : ℝ) S_pre.card S1.card]; ring

/-- **DYNAMIC `StkResIdx` MIDPOINT-PINNING MASTER THEOREM (`card_stkBase_pin_le`)**:
    For ANY `r : StkResIdx` (`r.root ∉ st.placed`), frozen placed midpoints `P_old`, and
    NONEMPTY pinned midpoints `S ⊆ Fin r.pathLen`, yields the sharp `1 / RB2` (and `1 / (m_micro * RB2)`
    at depth 1!) saving relative to `stkResGeoFloor r`! -/
theorem card_stkBase_pin_le {n M_dir RB2 R_bdy m_micro D₀ M_stk k : ℕ}
    (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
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
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hRoot : r.root ∉ st.placed)
    (P_old S : Finset (Fin r.pathLen)) (hSNE : S.Nonempty)
    (hLive : ∀ i ∈ walkFreeSlots S, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (ψ : Fin r.pathLen → Fin n × Fin n) :
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    (((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
        (∀ i ∈ walkFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧
        (∀ j ∈ S, f (midSlot j) = ψ j)).card : ℝ) ≤
      (C_w ^ r.pathLen) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) *
        (stkResGeoFloor certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk r / ((n : ℝ) ^ S.card)) *
        ∏ i ∈ walkFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn C_w
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hmPos : (0 : ℝ) < (m_micro : ℝ) := Nat.cast_pos.mpr hm
  have hmGe1 : (1 : ℝ) ≤ (m_micro : ℝ) := by exact_mod_cast hm
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hFlCmpAll : (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.pathLen ≤
      (m_micro : ℝ) ^ 2 * stkResGeoFloor certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk r := by
    unfold stkResGeoFloor; split_ifs with hMic
    · have hScaleBGe : ((n : ℝ) / (m_micro : ℝ)) ^ 2 ≤ egloScaleB n m_micro := by
        unfold egloScaleB
        have h1 : (n : ℝ) / (m_micro : ℝ) ≤ ((n / m_micro + 1 : ℕ) : ℝ) := by
          rw [div_le_iff₀ hmPos]; push_cast
          have := Nat.div_add_mod n m_micro; have := Nat.mod_lt n hm
          exact_mod_cast (by nlinarith : n ≤ (n / m_micro + 1) * m_micro)
        simpa using pow_le_pow_left₀ (by positivity) h1 2
      have hPath : r.pathLen = r.len.1 + 1 := rfl
      rw [hPath, pow_succ']
      calc ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.len.1
          = (m_micro : ℝ) ^ 2 * ((((n : ℝ) / (m_micro : ℝ)) ^ 2 * Real.log (n : ℝ)) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.len.1) := by
              field_simp [hmPos.ne']
        _ ≤ (m_micro : ℝ) ^ 2 * (egloScaleB n m_micro * Real.log (n : ℝ) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.len.1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScaleBGe (by linarith)) (by positivity)) (by positivity)
    · have hm2 : (1 : ℝ) ≤ (m_micro : ℝ) ^ 2 := one_le_pow₀ hmGe1
      calc (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.pathLen
          = 1 * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.pathLen := (one_mul _).symm
        _ ≤ (m_micro : ℝ) ^ 2 * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.pathLen :=
              mul_le_mul_of_nonneg_right hm2 (by positivity)
  by_cases hD1 : r.len.1 = 0 ∧ ((r.template.region ⟨1, by omega⟩).1.isRight ∨ (r.template.region ⟨2, by omega⟩).1.isRight)
  · -- Depth-1 with micro-subcell: `S = {0}`, use `card_stkBase_depth1_pin_le`!
    have hLen0 : r.len.1 = 0 := hD1.1
    have hPath1 : r.pathLen = 1 := by unfold StkResIdx.pathLen; omega
    have hS0 : (⟨0, by omega⟩ : Fin r.pathLen) ∈ S := by
      rcases hSNE with ⟨j, hj⟩
      have : j = ⟨0, by omega⟩ := Fin.ext (by (try dsimp only); have := j.2; omega)
      exact this ▸ hj
    have hSCard : S.card = 1 := le_antisymm
      (le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)) (Finset.card_pos.mpr hSNE)
    have h2Mem : (⟨2, by omega⟩ : Fin (2 * r.pathLen + 1)) ∈ walkFreeSlots S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, fun j _ hEq => ?_⟩
      have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
    have hW2 : walkFreeSlots S = {⟨2, by omega⟩} := by
      ext i; simp only [walkFreeSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hi : i.1 < 3 := by have := i.2; omega
      constructor
      · rintro ⟨hi0, hiS⟩
        have hNe1 : i.1 ≠ 1 := fun h1 => hiS ⟨0, by omega⟩ hS0 (Fin.ext (by dsimp [midSlot]; omega))
        exact Fin.ext (by dsimp; omega)
      · rintro rfl; exact (Finset.mem_filter.mp h2Mem).2
    have hLive2 := hLive ⟨2, by omega⟩ h2Mem (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega)
    have hSub : ((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
        (∀ i ∈ walkFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧ (∀ j ∈ S, f (midSlot j) = ψ j)) ⊆
        ((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
          f ⟨2, by omega⟩ ∈ st.openSet ∧ f (midSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1))) = ψ ⟨0, by omega⟩) := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfA, hfP⟩
      refine Finset.mem_filter.mpr ⟨hfG, ?_, hfP ⟨0, by omega⟩ hS0⟩
      have hSp : (⟨2, by omega⟩ : Fin (2 * r.pathLen + 1)) = spineSlot (⟨1, by omega⟩ : Fin (r.pathLen + 1)) :=
        Fin.ext (by dsimp [spineSlot])
      exact (isSlotActiveAt_spineSlot st P_old ⟨1, by omega⟩ _).mp (hSp ▸ hfA ⟨2, by omega⟩ h2Mem)
    have hD1B := card_stkBase_depth1_pin_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
      r hLen0 hLive2.1 hLive2.2 (ψ ⟨0, by omega⟩)
    have hFlEq : stkResGeoFloor certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk r =
        egloScaleB n m_micro * Real.log (n : ℝ) := by unfold stkResGeoFloor; rw [if_pos hD1.2, hLen0, pow_zero, mul_one]
    have hScaleBGe : ((n : ℝ) / (m_micro : ℝ)) ^ 2 ≤ egloScaleB n m_micro := by
      unfold egloScaleB
      have h1 : (n : ℝ) / (m_micro : ℝ) ≤ ((n / m_micro + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hmPos]; push_cast
        have := Nat.div_add_mod n m_micro; have := Nat.mod_lt n hm
        have : n ≤ (n / m_micro + 1) * m_micro := by nlinarith
        exact_mod_cast this
      have hSq := pow_le_pow_left₀ (by positivity) h1 2
      simpa using hSq
    have hProdEq : (∏ i ∈ walkFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i) =
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2, by omega⟩)) := by
      rw [hW2, Finset.prod_singleton]
      unfold slotWtAt; rw [if_neg]; rfl
      rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; simp only [midSlot, Fin.val_mk] at this; omega
    have hCw1 : C_w ^ r.pathLen = C_w := by rw [hPath1, pow_one]
    rw [hCw1, hSCard, pow_one, hFlEq, hProdEq]
    have h64Le : (if (r.template.region ⟨2, by omega⟩).1.isRight then
          64 * ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2, by omega⟩))
        else 64 * ((n : ℝ) / (RB2 : ℝ)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2, by omega⟩))) ≤
        64 * ((n : ℝ) / (RB2 : ℝ)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2, by omega⟩)) := by
      split_ifs
      · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact div_le_div_of_nonneg_left hnPos.le hRB2Pos (by nlinarith)
      · exact le_rfl
    refine le_trans (le_trans (by exact_mod_cast Finset.card_le_card hSub) (le_trans hD1B h64Le)) ?_
    have hRat : (n : ℝ) / (RB2 : ℝ) ≤ ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * (egloScaleB n m_micro * Real.log (n : ℝ) / (n : ℝ)) := by
      have h1 : (n : ℝ) / (RB2 : ℝ) = ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * ((((n : ℝ) / (m_micro : ℝ)) ^ 2) * 1 / (n : ℝ)) := by
        field_simp [hnPos.ne', hRB2Pos.ne', hmPos.ne'] <;> ring
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ hnPos.le
      exact mul_le_mul hScaleBGe hLogGe1 zero_le_one (by unfold egloScaleB; positivity)
    have hCw64 : (64 : ℝ) ≤ C_w := le_max_left _ _
    have hM := mul_le_mul hCw64 hRat (by positivity) (le_trans (by norm_num) hCw64)
    rw [← mul_assoc] at hM
    exact mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le
  · -- General case: direct from `card_walk_pin_simple_le` + `hFlCmpAll`!
    have hSub : ((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
        (∀ i ∈ walkFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧ (∀ j ∈ S, f (midSlot j) = ψ j)) ⊆
        ((geoWalkFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ r.pathLen r.root r.template.region).filter fun f =>
          (∀ i ∈ walkFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧ (∀ j ∈ S, f (midSlot j) = ψ j)) := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfA, hfP⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨h1, h2, h3, _, h5, h6⟩
      refine Finset.mem_filter.mpr ⟨?_, hfA, hfP⟩
      unfold geoWalkFamily
      exact mem_filter_any.mpr ⟨Finset.mem_univ _, h1, h2, h3, h5, h6⟩
    have hSimp := card_walk_pin_simple_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
      hQSlLo hMomMicro hMomBdy r.pathLen r.root hRoot P_old S r.template.region hLive ψ
    have hPowRB2 : (1 / (RB2 : ℝ)) ^ S.card ≤ 1 / (RB2 : ℝ) := by
      have hS1 : 1 ≤ S.card := Finset.card_pos.mpr hSNE
      simpa [pow_one] using pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / (RB2 : ℝ) by positivity) (by rw [div_le_one hRB2Pos]; exact_mod_cast hRB2) hS1
    refine le_trans (le_trans (by exact_mod_cast Finset.card_le_card hSub) hSimp) ?_
    have hCwNN : 0 ≤ C_w ^ r.pathLen := pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _
    have hWtNN : 0 ≤ ∏ i ∈ walkFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
      Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
    have hComb : (1 / (RB2 : ℝ)) ^ S.card * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.pathLen / (n : ℝ) ^ S.card) ≤
        ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * (stkResGeoFloor certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk r / (n : ℝ) ^ S.card) := by
      calc _ ≤ (1 / (RB2 : ℝ)) * (((m_micro : ℝ) ^ 2 * stkResGeoFloor certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk r) / (n : ℝ) ^ S.card) :=
            mul_le_mul hPowRB2 (div_le_div_of_nonneg_right hFlCmpAll (by positivity)) (by positivity) (by positivity)
        _ = _ := by ring
    have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hComb hCwNN) hWtNN
    linarith only [hM]

/-- **PARENT `r_parent` BOUND AT `k₀ > 0` FOR `StkResIdx` (`stk_parent_bound_at_k0`)**:
    Bounds `|{f ∈ stkGeo r | ∀ i ∈ nonRoot, IsSlotActiveAt st P_old i (f i)}|` directly via
    `StkResBoundAt` applied to the parent template (`P_new` flipped from placed to open, summed over
    the `2^{D * |P_new|}` Band-1 signatures on `P_new`)! -/
theorem stk_parent_bound_at_k0 {n M_dir RB2 m_micro D₀ M_stk k : ℕ}
    (hn : 0 < n) (hm : 0 < m_micro)
    {C_stk : ℝ} (hCstk : 0 ≤ C_stk)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hStk : StkResBoundAt hn M_dir RB2 m_micro D₀ M_stk hm C_stk k st)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hGood0 : r.template.midPlaced ⟨0, by omega⟩ = true → (r.template.region ⟨1, by omega⟩).1.isLeft)
    (hRoot : r.root ∉ st.placed)
    (P_old : Finset (Fin r.pathLen))
    (hSubP : ∀ j ∈ P_old, r.template.midPlaced j = true)
    (hLive : ∀ i : Fin (2 * r.pathLen + 1), i.1 ≠ 0 → ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) :
    let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
    let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true ∧ j ∉ P_old
    (((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
        (∀ i : Fin (2 * r.pathLen + 1), i.1 ≠ 0 → IsSlotActiveAt st P_old i (f i)) ∧
        (∀ i ∈ r.template.nonRootOpenSlots, siteStateSig st (f i) = r.template.sig i)).card : ℝ) ≤
      (((2 : ℝ) ^ (D * P_new.card)) * C_stk) *
        ((((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) +
          stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r) *
        ((1 / (n : ℝ)) ^ P_old.card) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
        (∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot j))))) := by
  intro D P_new
  have hPathDef : r.pathLen = r.len.1 + 1 := rfl
  let P_old' : Finset (Fin (r.len.1 + 1)) := P_old
  let P_new' : Finset (Fin (r.len.1 + 1)) := P_new
  set F := (stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
    (∀ i : Fin (2 * r.pathLen + 1), i.1 ≠ 0 → IsSlotActiveAt st P_old i (f i)) ∧
    (∀ i ∈ r.template.nonRootOpenSlots, siteStateSig st (f i) = r.template.sig i)
  -- Define `rParent τ` for each signature assignment `τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig`:
  let SigAssign := {j : Fin (r.len.1 + 1) // j ∈ P_new'} → Band1StateSig certScheduleBaseActual.R0
  let rParent : SigAssign → StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk := fun τ =>
    { root := r.root
      len := r.len
      template :=
        { midPlaced := fun j => decide (j ∈ P_old')
          region := r.template.region
          sig := fun i =>
            if h : ∃ j : {j : Fin (r.len.1 + 1) // j ∈ P_new'}, i = midSlot j.1 then
              τ (Classical.choose h)
            else r.template.sig i } }
  have hGeoEq : ∀ τ : SigAssign,
      stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk (rParent τ) =
      stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r := fun _ => rfl
  have hFlEq : ∀ τ : SigAssign,
      stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk (rParent τ) =
      stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r := fun _ => rfl
  have hPlParent : ∀ τ : SigAssign,
      (rParent τ).template.nonRootPlacedSlots = P_old'.image (midSlot (m := r.len.1 + 1)) := fun τ => by
    dsimp only [rParent]
    ext i; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hT, _⟩
      unfold Band3PathTemplateRes.isPlaced at hT
      split_ifs at hT with hOdd
      refine ⟨⟨i.1 / 2, by have := i.2; omega⟩, ?_, Fin.ext (by dsimp [midSlot]; omega)⟩
      simpa using hT
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by rw [Band3PathTemplateRes.isPlaced_midSlot]; simp [hj], by dsimp [midSlot]; omega⟩
  have hOpParent : ∀ τ : SigAssign,
      (rParent τ).template.nonRootOpenSlots = r.template.nonRootOpenSlots ∪ P_new'.image (midSlot (m := r.len.1 + 1)) := fun τ => by
    dsimp only [rParent]
    ext i; simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hF, hi0⟩
      by_cases hPlR : r.template.isPlaced i = true
      · right
        unfold Band3PathTemplateRes.isPlaced at hPlR hF
        split_ifs at hPlR with hOdd
        rw [dif_pos hOdd] at hF
        have hNotOld : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin (r.len.1 + 1)) ∉ P_old' := by simpa using hF
        refine ⟨⟨i.1 / 2, by have := i.2; omega⟩, ?_, Fin.ext (by dsimp [midSlot]; omega)⟩
        dsimp only [P_new', P_new]; exact mem_filter_any.mpr ⟨Finset.mem_univ _, hPlR, hNotOld⟩
      · left; exact ⟨Bool.eq_false_iff.mpr hPlR, hi0⟩
    · rintro (⟨hFR, hi0⟩ | ⟨j, hjNew, rfl⟩)
      · refine ⟨?_, hi0⟩
        unfold Band3PathTemplateRes.isPlaced at hFR ⊢
        split_ifs at hFR ⊢ with hOdd
        · simp only [decide_eq_false_iff_not]; intro hIn; rw [hSubP _ hIn] at hFR; cases hFR
        · rfl
      · have hjNotOld : j ∉ P_old' := by dsimp only [P_new', P_new] at hjNew; exact (mem_filter_any.mp hjNew).2.2
        exact ⟨by rw [Band3PathTemplateRes.isPlaced_midSlot]; simp [hjNotOld], by dsimp [midSlot]; omega⟩
  have hDisjOp : Disjoint r.template.nonRootOpenSlots (P_new'.image (midSlot (m := r.len.1 + 1))) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    rcases Finset.mem_image.mp hi2 with ⟨j, hj, rfl⟩
    have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).2
    rw [Band3PathTemplateRes.isPlaced_midSlot] at hF
    dsimp only [P_new', P_new] at hj; rw [(mem_filter_any.mp hj).2.1] at hF; cases hF
  have hMidInj : Function.Injective (midSlot (m := r.len.1 + 1)) := fun j₁ j₂ h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hScaleParent : ∀ τ : SigAssign,
      stkResVScale hn M_dir RB2 hm D₀ M_stk (rParent τ) k =
      (((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) +
        stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r) *
      ((1 / (n : ℝ)) ^ P_old.card) *
      (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
      (∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot j)))) := fun τ => by
    unfold stkResVScale
    have hPl' := hPlParent τ
    have hOp' := hOpParent τ
    dsimp only [rParent] at hPl' hOp' ⊢
    rw [hGeoEq τ, hFlEq τ, hPl', hOp',
        Finset.prod_const, Finset.card_image_of_injective _ hMidInj,
        Finset.prod_union hDisjOp, Finset.prod_image (fun _ _ _ _ h => hMidInj h)]
    dsimp only [P_old', P_new']; rw [← mul_assoc]; rfl
  have hCover : (F.card : ℝ) ≤ ∑ τ : SigAssign, stkResRawCount hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk (rParent τ) st := by
    have hRawEq : ∀ τ : SigAssign,
        stkResRawCount hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk (rParent τ) st =
        (((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).filter
          (IsStkStateValidRes (rParent τ).template st)).card : ℝ) := fun τ => by
      unfold stkResRawCount; rw [hGeoEq τ, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hRawEq]
    have hSub : F ⊆ Finset.univ.biUnion fun τ : SigAssign =>
        (stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).filter
          (IsStkStateValidRes (rParent τ).template st) := by
      intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfSig⟩
      let τ₀ : SigAssign := fun j => siteStateSig st (f (midSlot j.1))
      refine Finset.mem_biUnion.mpr ⟨τ₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hfG, ?_, ?_⟩⟩
      · intro i hi0 hPl
        have hiOld : ∃ j ∈ P_old', i = midSlot j := by
          unfold Band3PathTemplateRes.isPlaced at hPl; split_ifs at hPl with hOdd
          exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, by simpa [rParent] using hPl, Fin.ext (by dsimp [midSlot]; omega)⟩
        have hA : IsSlotActiveAt st P_old' i (f i) := hfAct i hi0
        unfold IsSlotActiveAt at hA; rwa [if_pos hiOld] at hA
      · intro i hi0 hOp
        have hNotOld : ¬ (∃ j ∈ P_old', i = midSlot j) := by
          rintro ⟨j, hj, rfl⟩
          change (rParent τ₀).template.isPlaced (midSlot (m := r.len.1 + 1) j) = false at hOp
          rw [Band3PathTemplateRes.isPlaced_midSlot] at hOp; simp [rParent, hj] at hOp
        have hA : IsSlotActiveAt st P_old' i (f i) := hfAct i hi0
        unfold IsSlotActiveAt at hA; rw [if_neg hNotOld] at hA
        refine ⟨hA, ?_⟩
        by_cases hNew : ∃ j : {j : Fin (r.len.1 + 1) // j ∈ P_new'}, i = midSlot j.1
        · dsimp only [rParent]; rw [dif_pos hNew]
          have hEq := Classical.choose_spec hNew
          dsimp only [τ₀]; rw [← hEq]
        · dsimp only [rParent]; rw [dif_neg hNew]
          have hiOpenR : i ∈ r.template.nonRootOpenSlots := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi0⟩
            by_contra hNotF
            have hT : r.template.isPlaced i = true := Bool.eq_true_of_not_eq_false hNotF
            unfold Band3PathTemplateRes.isPlaced at hT; split_ifs at hT with hOdd
            let j0 : Fin (r.len.1 + 1) := ⟨i.1 / 2, by have := i.2; omega⟩
            have hjNotOld : j0 ∉ P_old' := fun hIn => hNotOld ⟨j0, hIn, Fin.ext (by dsimp [midSlot, j0]; omega)⟩
            exact hNew ⟨⟨j0, by dsimp only [P_new', P_new]; exact mem_filter_any.mpr ⟨Finset.mem_univ _, hT, hjNotOld⟩⟩,
              Fin.ext (by dsimp [midSlot, j0]; omega)⟩
          exact hfSig i hiOpenR
    exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
  have hCardSig : (Fintype.card SigAssign : ℝ) = (2 : ℝ) ^ (D * P_new.card) := by
    have hNat : Fintype.card SigAssign = (2 ^ D) ^ P_new'.card := by
      dsimp only [SigAssign, Band1StateSig, D]
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe P_new']
    rw [hNat, ← pow_mul]; push_cast; rfl
  calc (F.card : ℝ)
      ≤ ∑ τ : SigAssign, C_stk * stkResVScale hn M_dir RB2 hm D₀ M_stk (rParent τ) k :=
        le_trans hCover (Finset.sum_le_sum fun τ _ => hStk (rParent τ)
          (fun h0 => hGood0 (hSubP ⟨0, by omega⟩ (of_decide_eq_true (show decide ((⟨0, by omega⟩ : Fin (r.len.1 + 1)) ∈ P_old') = true from h0))))
          hRoot (fun i hi => by
          have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2
          have hOp := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          refine hLive i hi0 ?_
          rintro ⟨j, hj, rfl⟩
          let j' : Fin (r.len.1 + 1) := j
          change (rParent τ).template.isPlaced (midSlot j') = false at hOp
          rw [Band3PathTemplateRes.isPlaced_midSlot] at hOp; simp [rParent, j'] at hOp; exact hOp hj))
    _ = ∑ _τ : SigAssign, C_stk *
          ((((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) +
            stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r) *
          ((1 / (n : ℝ)) ^ P_old.card) *
          (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
          (∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot j))))) :=
        Finset.sum_congr rfl fun τ _ => by rw [hScaleParent τ]
    _ = (Fintype.card SigAssign : ℝ) * (C_stk * _) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (((2 : ℝ) ^ (D * P_new.card)) * C_stk) * _ := by rw [hCardSig]; ring

/-! ### 3. Dynamic Two-Endpoint Multi-Pinning (`ConResIdx`, Lemma 6.1(iv)) & Parent Bound -/

/-- Pure two-endpoint segment geometric family of length `m` between fixed `a` and `b`
    with per-slot regions `reg` on internal slots `[1, 2*m - 1]`. -/
noncomputable def geoSegResFamily {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ m : ℕ)
    (a b : Fin n × Fin n)
    (reg : Fin (2 * m + 1) → Band3RegionRes R0 M_dir m_micro D₀) :
    Finset (Fin (2 * m + 1) → Fin n × Fin n) :=
  Finset.univ.filter fun f =>
    Function.Injective f ∧
    f (spineSlot (0 : Fin (m + 1))) = a ∧
    f (spineSlot (Fin.last m)) = b ∧
    (∀ i : Fin (2 * m + 1), i.1 ≠ 0 → i.1 ≠ 2 * m → f i ∈ band3RegionResPts hn R0 M_dir hm D₀ (reg i)) ∧
    (∀ j : Fin m,
      Collinear (Process.toZ (f (spineSlot j.castSucc)))
        (Process.toZ (f (midSlot j))) (Process.toZ (f (spineSlot j.succ))) ∧
      RB2 < bdyLineHeight (f (spineSlot j.castSucc), f (spineSlot j.succ))) ∧
    (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      ¬ Collinear (Process.toZ (f (spineSlot j₁.castSucc)))
          (Process.toZ (f (spineSlot j₁.succ))) (Process.toZ (f (spineSlot j₂.castSucc))) ∨
      ¬ Collinear (Process.toZ (f (spineSlot j₁.castSucc)))
          (Process.toZ (f (spineSlot j₁.succ))) (Process.toZ (f (spineSlot j₂.succ))))

/-- Internal unpinned slots `[1, 2*m - 1] \ midSlot(S)` of a two-endpoint segment. -/
def segFreeSlots {m : ℕ} (S : Finset (Fin m)) : Finset (Fin (2 * m + 1)) :=
  (Finset.univ : Finset (Fin (2 * m + 1))).filter fun i =>
    i.1 ≠ 0 ∧ i.1 ≠ 2 * m ∧ ∀ j ∈ S, i ≠ midSlot j

/-- Unpinned free slots of `r : ConResIdx ... M` outside `midSlot(S)`. -/
noncomputable def conFreeSlots {n R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M) (S : Finset (Fin r.pathLen)) :
    Finset (Fin (2 * r.pathLen + 1)) :=
  (Finset.univ : Finset (Fin (2 * r.pathLen + 1))).filter fun i =>
    ¬ r.isPinnedSlot i ∧ ∀ j ∈ S, i ≠ midSlot j

set_option maxHeartbeats 2000000 in
/-- **SPLIT-AND-BRIDGE SEGMENT PINNING (`card_conSeg_pin_split_le`)**:
    Given ANY unpinned window `[s, s + L_blk)` (`s + L_blk ≤ m`) disjoint from `S` and ANY
    2-separated block anchors `B_L ⊆ S_L` (left walk `[0, s)`) and `B_R ⊆ S_R` (reversed right walk
    `[s + L_blk, m)`), combines left/right `card_walk_pin_block_le` + middle `ruleExtUnpinnedPathBridge`! -/
theorem card_conSeg_pin_split_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    {m : ℕ} (hmLeMstk : m ≤ certScheduleBaseActual.Mstk)
    {a b : Fin n × Fin n} (_hab : a ≠ b) (ha : a ∉ st.placed) (hb : b ∉ st.placed)
    (P_old S : Finset (Fin m))
    (reg : Fin (2 * m + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (hLive : ∀ i ∈ segFreeSlots S, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg i)))
    (ψ : Fin m → Fin n × Fin n)
    {s : ℕ} (hsBound : s + certScheduleBaseActual.Lblk ≤ m)
    (hsDisj : ∀ j ∈ S, j.1 < s ∨ s + certScheduleBaseActual.Lblk ≤ j.1)
    (B_L : Finset (Fin s))
    (hBL : IsTwoSepBlockAnchors (Finset.univ.filter fun j : Fin s => (⟨j.1, by omega⟩ : Fin m) ∈ S) B_L)
    (B_R : Finset (Fin (m - (s + certScheduleBaseActual.Lblk))))
    (hBR : IsTwoSepBlockAnchors
      (Finset.univ.filter fun j : Fin (m - (s + certScheduleBaseActual.Lblk)) => (⟨m - 1 - j.1, by omega⟩ : Fin m) ∈ S) B_R) :
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    (((geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ m a b reg).filter fun f =>
        (∀ i ∈ segFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧
        (∀ j ∈ S, f (midSlot j) = ψ j)).card : ℝ) ≤
      (C_w ^ m) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ (B_L.card + B_R.card) *
        ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
        ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
        ∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i := by
  intro hn C_w
  let p := certScheduleBaseActual
  have _hpLblk : p.Lblk = certScheduleBaseActual.Lblk := rfl
  have _hpMstk : p.Mstk = certScheduleBaseActual.Mstk := rfl
  have _hpKpin : p.Kpin = certScheduleBaseActual.Kpin := rfl
  have _hpMaux : p.Maux = certScheduleBaseActual.Maux := rfl
  have _hpMaux60 : 60 ≤ p.Maux := p.Maux_ge_60
  let L : ℕ := p.Lblk
  let rR : ℕ := m - (s + L)
  have hLPos : 1 ≤ L := by
    have h4 := p.Lblk_ge_four_div_eps0
    rw [certScheduleBaseActual_eps0] at h4
    have h4' : (4 : ℝ) ≤ (L : ℝ) := le_trans (by unfold certEps0; norm_num) h4
    have : 4 ≤ L := (by exact_mod_cast h4'); omega
  have hLLeMstk : L ≤ p.Mstk := le_trans (by omega) hmLeMstk
  have hmSum : s + L + rR = m := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  set F := (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m a b reg).filter fun f =>
    (∀ i ∈ segFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧ (∀ j ∈ S, f (midSlot j) = ψ j)
  -- Left walk `[0, s)` parameters:
  let P_L : Finset (Fin s) := Finset.univ.filter fun j => (⟨j.1, by omega⟩ : Fin m) ∈ P_old
  let S_L : Finset (Fin s) := Finset.univ.filter fun j => (⟨j.1, by omega⟩ : Fin m) ∈ S
  let reg_L : Fin (2 * s + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg ⟨i.1, by have := i.2; omega⟩
  let ψ_L : Fin s → Fin n × Fin n := fun j => ψ ⟨j.1, by omega⟩
  let F_L := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ s a reg_L).filter fun g =>
    (∀ i ∈ walkFreeSlots S_L, IsSlotActiveAt st P_L i (g i)) ∧ (∀ j ∈ S_L, g (midSlot j) = ψ_L j)
  -- Reversed right walk `[s + L, m)` of length `rR` starting from `b`:
  let P_R : Finset (Fin rR) := Finset.univ.filter fun j => (⟨m - 1 - j.1, by omega⟩ : Fin m) ∈ P_old
  let S_R : Finset (Fin rR) := Finset.univ.filter fun j => (⟨m - 1 - j.1, by omega⟩ : Fin m) ∈ S
  let reg_R : Fin (2 * rR + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg ⟨2 * m - i.1, by have := i.2; omega⟩
  let ψ_R : Fin rR → Fin n × Fin n := fun j => ψ ⟨m - 1 - j.1, by omega⟩
  let F_R := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ rR b reg_R).filter fun g =>
    (∀ i ∈ walkFreeSlots S_R, IsSlotActiveAt st P_R i (g i)) ∧ (∀ j ∈ S_R, g (midSlot j) = ψ_R j)
  -- Projections from `F` onto `F_L ×ˢ F_R`:
  let leftOf : (Fin (2 * m + 1) → Fin n × Fin n) → (Fin (2 * s + 1) → Fin n × Fin n) :=
    fun f i => f ⟨i.1, by have := i.2; omega⟩
  let rightOf : (Fin (2 * m + 1) → Fin n × Fin n) → (Fin (2 * rR + 1) → Fin n × Fin n) :=
    fun f i => f ⟨2 * m - i.1, by have := i.2; omega⟩
  have hLiveL : ∀ i ∈ walkFreeSlots S_L, ¬ (∃ j ∈ P_L, i = midSlot j) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_L i)) ∧
      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_L i)) := by
    intro i hi hNotPl
    have hi' : (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m + 1)) ∈ segFreeSlots S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1, by (try dsimp only); have := i.2; omega, fun j hj hEq => ?_⟩
      have hjLt : j.1 < s := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
      exact (Finset.mem_filter.mp hi).2.2 ⟨j.1, hjLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
    refine hLive ⟨i.1, by have := i.2; omega⟩ hi' ?_
    rintro ⟨j, hjP, hEq⟩
    have hjLt : j.1 < s := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
    exact hNotPl ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjP⟩,
      Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
  have hLiveR : ∀ i ∈ walkFreeSlots S_R, ¬ (∃ j ∈ P_R, i = midSlot j) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_R i)) ∧
      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_R i)) := by
    intro i hi hNotPl
    have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2.1
    have hi' : (⟨2 * m - i.1, by have := i.2; omega⟩ : Fin (2 * m + 1)) ∈ segFreeSlots S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by (try dsimp only); have := i.2; omega, by (try dsimp only); omega, fun j hj hEq => ?_⟩
      have hVal : 2 * m - i.1 = 2 * j.1 + 1 := congrArg Fin.val hEq
      have hjGe : s + L ≤ j.1 := by have := i.2; omega
      let j' : Fin rR := ⟨m - 1 - j.1, by have := j.2; omega⟩
      have hj'In : j' ∈ S_R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        convert hj using 1; exact Fin.ext (by dsimp [j']; have := j.2; omega)⟩
      exact (Finset.mem_filter.mp hi).2.2 j' hj'In (Fin.ext (by dsimp [j', midSlot]; have := i.2; omega))
    refine hLive ⟨2 * m - i.1, by have := i.2; omega⟩ hi' ?_
    rintro ⟨j, hjP, hEq⟩
    have hVal : 2 * m - i.1 = 2 * j.1 + 1 := congrArg Fin.val hEq
    let j' : Fin rR := ⟨m - 1 - j.1, by have := j.2; have := i.2; omega⟩
    exact hNotPl ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      convert hjP using 1; exact Fin.ext (by dsimp [j']; have := j.2; omega)⟩,
      Fin.ext (by dsimp [j', midSlot]; have := i.2; omega)⟩
  have hLeftMem : ∀ f ∈ F, leftOf f ∈ F_L := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfPin⟩
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hA, _, hReg, hTrip, hDist⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hA, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i₁ i₂ hEq; exact Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp at this; exact this)
    · intro i hi0; exact hReg ⟨i.1, by (try dsimp only); have := i.2; omega⟩ hi0 (by (try dsimp only); have := i.2; omega)
    · intro j; exact hTrip ⟨j.1, by omega⟩
    · intro j₁ j₂ hne; exact hDist ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩
        (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    · intro i hi
      have hi' : (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m + 1)) ∈ segFreeSlots S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1, by (try dsimp only); have := i.2; omega, fun j hj hEq => ?_⟩
        have hjLt : j.1 < s := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
        exact (Finset.mem_filter.mp hi).2.2 ⟨j.1, hjLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
          (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
      have hA' := hfAct ⟨i.1, by have := i.2; omega⟩ hi'
      have hIff : (∃ j ∈ P_L, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m + 1)) = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot])⟩
        · rintro ⟨j, hj, hEq⟩
          have hjLt : j.1 < s := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
          exact ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
      unfold IsSlotActiveAt at hA' ⊢; dsimp only [leftOf]; simp only [hIff]; exact hA'
    · intro j hj; exact hfPin ⟨j.1, by omega⟩ (Finset.mem_filter.mp hj).2
  have hRightMem : ∀ f ∈ F, rightOf f ∈ F_R := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfPin⟩
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hB, hReg, hTrip, hDist⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i₁ i₂ hEq; exact Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp at this; have := i₁.2; have := i₂.2; omega)
    · simpa [rightOf, spineSlot] using hB
    · intro i hi0; exact hReg ⟨2 * m - i.1, by (try dsimp only); have := i.2; omega⟩ (by (try dsimp only); have := i.2; omega) (by (try dsimp only); omega)
    · intro j
      let j' : Fin m := ⟨m - 1 - j.1, by have := j.2; omega⟩
      have hS := hTrip j'
      have h0 : (⟨2 * m - (spineSlot j.castSucc).1, by omega⟩ : Fin (2 * m + 1)) = spineSlot j'.succ :=
        Fin.ext (by dsimp [spineSlot, j']; have := j.2; omega)
      have h1 : (⟨2 * m - (midSlot j).1, by omega⟩ : Fin (2 * m + 1)) = midSlot j' :=
        Fin.ext (by dsimp [midSlot, j']; have := j.2; omega)
      have h2 : (⟨2 * m - (spineSlot j.succ).1, by omega⟩ : Fin (2 * m + 1)) = spineSlot j'.castSucc :=
        Fin.ext (by dsimp [spineSlot, j']; have := j.2; omega)
      dsimp only [rightOf]; rw [h0, h1, h2]
      refine ⟨(collinear_symm_123 hS.1).2.2.1, ?_⟩
      rw [bdyLineHeight_symm]; exact hS.2
    · intro j₁ j₂ hne
      let j₁' : Fin m := ⟨m - 1 - j₁.1, by have := j₁.2; omega⟩
      let j₂' : Fin m := ⟨m - 1 - j₂.1, by have := j₂.2; omega⟩
      have hS := hDist j₁' j₂' (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [j₁', j₂'] at this; have := j₁.2; have := j₂.2; omega)))
      have ha0 : (⟨2 * m - (spineSlot j₁.castSucc).1, by omega⟩ : Fin (2 * m + 1)) = spineSlot j₁'.succ :=
        Fin.ext (by dsimp [spineSlot, j₁']; have := j₁.2; omega)
      have ha2 : (⟨2 * m - (spineSlot j₁.succ).1, by omega⟩ : Fin (2 * m + 1)) = spineSlot j₁'.castSucc :=
        Fin.ext (by dsimp [spineSlot, j₁']; have := j₁.2; omega)
      have hb0 : (⟨2 * m - (spineSlot j₂.castSucc).1, by omega⟩ : Fin (2 * m + 1)) = spineSlot j₂'.succ :=
        Fin.ext (by dsimp [spineSlot, j₂']; have := j₂.2; omega)
      have hb2 : (⟨2 * m - (spineSlot j₂.succ).1, by omega⟩ : Fin (2 * m + 1)) = spineSlot j₂'.castSucc :=
        Fin.ext (by dsimp [spineSlot, j₂']; have := j₂.2; omega)
      dsimp only [rightOf]; rw [ha0, ha2, hb0, hb2]
      rcases hS with hL1 | hR1
      · exact Or.inr fun h => hL1 (collinear_symm_123 h).1
      · exact Or.inl fun h => hR1 (collinear_symm_123 h).1
    · intro i hi
      have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2.1
      have hi' : (⟨2 * m - i.1, by have := i.2; omega⟩ : Fin (2 * m + 1)) ∈ segFreeSlots S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by (try dsimp only); have := i.2; omega, by (try dsimp only); omega, fun j hj hEq => ?_⟩
        have hVal : 2 * m - i.1 = 2 * j.1 + 1 := congrArg Fin.val hEq
        let j' : Fin rR := ⟨m - 1 - j.1, by have := j.2; have := i.2; omega⟩
        exact (Finset.mem_filter.mp hi).2.2 j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          convert hj using 1; exact Fin.ext (by dsimp [j']; have := j.2; omega)⟩)
          (Fin.ext (by dsimp [j', midSlot]; have := i.2; omega))
      have hA' := hfAct ⟨2 * m - i.1, by have := i.2; omega⟩ hi'
      have hIff : (∃ j ∈ P_R, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨2 * m - i.1, by have := i.2; omega⟩ : Fin (2 * m + 1)) = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨⟨m - 1 - j.1, by omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot]; have := j.2; omega)⟩
        · rintro ⟨j, hj, hEq⟩
          have hVal : 2 * m - i.1 = 2 * j.1 + 1 := congrArg Fin.val hEq
          let j' : Fin rR := ⟨m - 1 - j.1, by have := j.2; have := i.2; omega⟩
          exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            convert hj using 1; exact Fin.ext (by dsimp [j']; have := j.2; omega)⟩,
            Fin.ext (by dsimp [j', midSlot]; have := i.2; omega)⟩
      unfold IsSlotActiveAt at hA' ⊢; dsimp only [rightOf]; simp only [hIff]; exact hA'
    · intro j hj
      dsimp only [rightOf, ψ_R]
      have hEq : (⟨2 * m - (midSlot j).1, by omega⟩ : Fin (2 * m + 1)) = midSlot (⟨m - 1 - j.1, by omega⟩ : Fin m) :=
        Fin.ext (by dsimp [midSlot]; have := j.2; omega)
      rw [hEq]; exact hfPin _ (Finset.mem_filter.mp hj).2
  -- Partition `F` by `(gL, gR) ∈ F_L ×ˢ F_R`:
  have hPart : (F.card : ℝ) ≤ ∑ gr ∈ F_L ×ˢ F_R, ((F.filter fun f => leftOf f = gr.1 ∧ rightOf f = gr.2).card : ℝ) := by
    have hSub : F ⊆ (F_L ×ˢ F_R).biUnion (fun gr => F.filter fun f => leftOf f = gr.1 ∧ rightOf f = gr.2) := fun f hf =>
      Finset.mem_biUnion.mpr ⟨(leftOf f, rightOf f), Finset.mem_product.mpr ⟨hLeftMem f hf, hRightMem f hf⟩,
        Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩
    exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
  -- Bound each middle bridge fiber via `hPreExt.1` (`bridgeFamily` of length `L`)!
  let midPl : Fin L → Bool := fun j => decide ((⟨s + j.1, by omega⟩ : Fin m) ∈ P_old)
  let midCell : Fin (2 * L - 1) → PaperRefinedCell p.R0 :=
    fun i => band3RegionResCell (reg ⟨2 * s + 1 + i.1, by have := i.2; omega⟩)
  have hMidLive : ∀ i : Fin (2 * L - 1), bridgeIsPl midPl i = false →
      paperRefinedCellIsLive p.R0 (midCell i) ∧ k ≤ paperRefinedCellExitTick n p.R0 (midCell i) := by
    intro i hF
    let idxM : Fin (2 * m + 1) := ⟨2 * s + 1 + i.1, by have := i.2; omega⟩
    have hIdxMem : idxM ∈ segFreeSlots S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [idxM]; omega, by dsimp [idxM]; have := i.2; omega, fun j hj hEq => ?_⟩
      have hV := congrArg Fin.val hEq; dsimp [idxM, midSlot] at hV
      rcases hsDisj j hj with h1 | h2 <;> (have := i.2; omega)
    refine hLive idxM hIdxMem ?_
    rintro ⟨j, hjP, hEq⟩
    have hV := congrArg Fin.val hEq; dsimp [idxM, midSlot] at hV
    have hiEv : i.1 % 2 = 0 := by omega
    unfold bridgeIsPl at hF; rw [dif_pos hiEv] at hF
    have hjEq : (⟨s + i.1 / 2, by omega⟩ : Fin m) = j := Fin.ext (by (try dsimp only); omega)
    simp only [midPl, hjEq, decide_eq_false_iff_not] at hF
    exact hF hjP
  have hFib : ∀ gr ∈ F_L ×ˢ F_R,
      ((F.filter fun f => leftOf f = gr.1 ∧ rightOf f = gr.2).card : ℝ) ≤
        ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * bridgeBaseScale hn M_dir RB2 k L midPl midCell := fun gr _ => by
    set Fib := F.filter fun f => leftOf f = gr.1 ∧ rightOf f = gr.2
    by_cases hEmp : Fib = ∅
    · rw [hEmp, Finset.card_empty, Nat.cast_zero]
      have := bridgeBaseScale_pos (by omega) M_dir RB2 k L midPl midCell; positivity
    · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
      set x₀ := gr.1 (spineSlot (Fin.last s))
      set xL := gr.2 (spineSlot (Fin.last rR))
      have hf0x0 : f₀ ⟨2 * s, by omega⟩ = x₀ := by
        have h := congrFun (Finset.mem_filter.mp hf₀).2.1 (spineSlot (Fin.last s))
        dsimp only [leftOf, spineSlot] at h; exact h
      have hf0xL : f₀ ⟨2 * (s + L), by omega⟩ = xL := by
        have h := congrFun (Finset.mem_filter.mp hf₀).2.2 (spineSlot (Fin.last rR))
        dsimp only [rightOf] at h; convert h using 2; exact Fin.ext (by simp [spineSlot]; omega)
      have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).1).2
      have hNeEnd : x₀ ≠ xL := fun h => by
        have := congrArg Fin.val (hG0.1 (hf0x0.trans (h.trans hf0xL.symm)))
        dsimp at this; omega
      let midOf : (Fin (2 * m + 1) → Fin n × Fin n) → (Fin (2 * L - 1) → Fin n × Fin n) :=
        fun f i => f ⟨2 * s + 1 + i.1, by have := i.2; omega⟩
      have hInj : Set.InjOn midOf (Fib : Set _) := by
        intro f₁ hf₁ f₂ hf₂ hEq
        have hL1 := (Finset.mem_filter.mp hf₁).2.1; have hL2 := (Finset.mem_filter.mp hf₂).2.1
        have hR1 := (Finset.mem_filter.mp hf₁).2.2; have hR2 := (Finset.mem_filter.mp hf₂).2.2
        funext i
        by_cases h1 : i.1 < 2 * s + 1
        · exact (congrFun hL1 ⟨i.1, h1⟩).trans (congrFun hL2 ⟨i.1, h1⟩).symm
        · by_cases h2 : i.1 < 2 * (s + L)
          · have hIdx : (⟨2 * s + 1 + (i.1 - (2 * s + 1)), by omega⟩ : Fin (2 * m + 1)) = i := Fin.ext (by dsimp; omega)
            have hT := congrFun hEq ⟨i.1 - (2 * s + 1), by omega⟩
            dsimp only [midOf] at hT; rwa [hIdx] at hT
          · have hIdx : (⟨2 * m - (2 * m - i.1), by omega⟩ : Fin (2 * m + 1)) = i := Fin.ext (by have := i.2; dsimp; omega)
            have hT := (congrFun hR1 ⟨2 * m - i.1, by have := i.2; omega⟩).trans
              (congrFun hR2 ⟨2 * m - i.1, by have := i.2; omega⟩).symm
            dsimp only [rightOf] at hT; rwa [hIdx] at hT
      have hSub : Fib.image midOf ⊆ preExtRealized
          (bridgeFamily hn p.R0 M_dir RB2 L x₀ xL midCell) (bridgeIsPl midPl) st := by
        intro h hh; rcases Finset.mem_image.mp hh with ⟨f, hf, rfl⟩
        have hfF := (Finset.mem_filter.mp hf).1
        have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2
        have hfx0 : f ⟨2 * s, by omega⟩ = x₀ := by
          have h := congrFun (Finset.mem_filter.mp hf).2.1 (spineSlot (Fin.last s))
          dsimp only [leftOf, spineSlot] at h; exact h
        have hfxL : f ⟨2 * (s + L), by omega⟩ = xL := by
          have h := congrFun (Finset.mem_filter.mp hf).2.2 (spineSlot (Fin.last rR))
          dsimp only [rightOf] at h; convert h using 2; exact Fin.ext (by simp [spineSlot]; omega)
        have hExt : ∀ t : Fin (2 * L + 1), bridgeExt x₀ xL (midOf f) t = f ⟨2 * s + t.1, by have := t.2; omega⟩ := fun t => by
          unfold bridgeExt midOf
          by_cases h0 : t.1 = 0
          · simp [h0, ← hfx0]
          · by_cases hTL : t.1 = 2 * L
            · have hL0 : 2 * L ≠ 0 := by omega
              simp [hTL, hL0, ← hfxL, Nat.mul_add]
            · simp [h0, hTL]; congr 1; exact Fin.ext (by (try dsimp only); omega)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · intro i₁ i₂ hEq; exact Fin.ext (by have := congrArg Fin.val (hGf.1 hEq); dsimp at this; omega)
        · intro i; refine ⟨fun hEq => ?_, fun hEq => ?_,
            band3RegionResPts_subset_cell hn _ M_dir hm D₀ _ (hGf.2.2.2.1 ⟨2 * s + 1 + i.1, by (try dsimp only); have := i.2; omega⟩ (by (try dsimp only); omega) (by (try dsimp only); have := i.2; omega))⟩
          · have := congrArg Fin.val (hGf.1 (hEq.trans hfx0.symm)); dsimp at this; omega
          · have := congrArg Fin.val (hGf.1 (hEq.trans hfxL.symm)); dsimp at this; have := i.2; omega
        · intro j; simp_rw [hExt]
          have hT := hGf.2.2.2.2.1 ⟨s + j.1, by have := j.2; omega⟩
          have h0 : (⟨2 * s + (⟨2 * j.1, by omega⟩ : Fin (2 * L + 1)).1, by have := j.2; omega⟩ : Fin (2 * m + 1)) =
              spineSlot (⟨s + j.1, by have := j.2; omega⟩ : Fin m).castSucc := Fin.ext (by dsimp [spineSlot]; omega)
          have h1 : (⟨2 * s + (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * L + 1)).1, by have := j.2; omega⟩ : Fin (2 * m + 1)) =
              midSlot (⟨s + j.1, by have := j.2; omega⟩ : Fin m) := Fin.ext (by dsimp [midSlot]; omega)
          have h2 : (⟨2 * s + (⟨2 * j.1 + 2, by omega⟩ : Fin (2 * L + 1)).1, by have := j.2; omega⟩ : Fin (2 * m + 1)) =
              spineSlot (⟨s + j.1, by have := j.2; omega⟩ : Fin m).succ := Fin.ext (by dsimp [spineSlot]; omega)
          rw [h0, h1, h2]; exact hT
        · intro j₁ j₂ hne
          simp_rw [hExt]
          have hD := hGf.2.2.2.2.2 ⟨s + j₁.1, by have := j₁.2; omega⟩ ⟨s + j₂.1, by have := j₂.2; omega⟩
            (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
          have h10 : (⟨2 * s + (⟨2 * j₁.1, by omega⟩ : Fin (2 * L + 1)).1, by have := j₁.2; omega⟩ : Fin (2 * m + 1)) =
              spineSlot (⟨s + j₁.1, by have := j₁.2; omega⟩ : Fin m).castSucc := Fin.ext (by dsimp [spineSlot]; omega)
          have h12 : (⟨2 * s + (⟨2 * j₁.1 + 2, by omega⟩ : Fin (2 * L + 1)).1, by have := j₁.2; omega⟩ : Fin (2 * m + 1)) =
              spineSlot (⟨s + j₁.1, by have := j₁.2; omega⟩ : Fin m).succ := Fin.ext (by dsimp [spineSlot]; omega)
          have h20 : (⟨2 * s + (⟨2 * j₂.1, by omega⟩ : Fin (2 * L + 1)).1, by have := j₂.2; omega⟩ : Fin (2 * m + 1)) =
              spineSlot (⟨s + j₂.1, by have := j₂.2; omega⟩ : Fin m).castSucc := Fin.ext (by dsimp [spineSlot]; omega)
          have h22 : (⟨2 * s + (⟨2 * j₂.1 + 2, by omega⟩ : Fin (2 * L + 1)).1, by have := j₂.2; omega⟩ : Fin (2 * m + 1)) =
              spineSlot (⟨s + j₂.1, by have := j₂.2; omega⟩ : Fin m).succ := Fin.ext (by dsimp [spineSlot]; omega)
          rw [h10, h12, h20, h22]; exact hD
        · intro i hPl
          have hiEv : i.1 % 2 = 0 := by by_contra h; unfold bridgeIsPl at hPl; simp [h] at hPl
          unfold bridgeIsPl at hPl; rw [dif_pos hiEv] at hPl
          have hjOld : (⟨s + i.1 / 2, by omega⟩ : Fin m) ∈ P_old := by simpa [midPl] using hPl
          have hIdxMem : (⟨2 * s + 1 + i.1, by have := i.2; omega⟩ : Fin (2 * m + 1)) ∈ segFreeSlots S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by (try dsimp only); omega, by (try dsimp only); have := i.2; omega, fun j hj hEq => ?_⟩
            have hV := congrArg Fin.val hEq; dsimp [midSlot] at hV; rcases hsDisj j hj with h1 | h2 <;> (have := i.2; omega)
          have hA := (Finset.mem_filter.mp hfF).2.1 _ hIdxMem
          have hMidEq : (⟨2 * s + 1 + i.1, by have := i.2; omega⟩ : Fin (2 * m + 1)) = midSlot (⟨s + i.1 / 2, by omega⟩ : Fin m) :=
            Fin.ext (by dsimp [midSlot]; omega)
          rw [hMidEq] at hA; have hA' := (isSlotActiveAt_midSlot st P_old _ _).mp hA
          rw [if_pos hjOld] at hA'; simpa [midOf, hMidEq] using hA'
        · intro i hOp
          have hIdxMem : (⟨2 * s + 1 + i.1, by have := i.2; omega⟩ : Fin (2 * m + 1)) ∈ segFreeSlots S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by (try dsimp only); omega, by (try dsimp only); have := i.2; omega, fun j hj hEq => ?_⟩
            have hV := congrArg Fin.val hEq; dsimp [midSlot] at hV; rcases hsDisj j hj with h1 | h2 <;> (have := i.2; omega)
          have hA := (Finset.mem_filter.mp hfF).2.1 _ hIdxMem
          have hNotOld : ¬ (∃ j ∈ P_old, (⟨2 * s + 1 + i.1, by have := i.2; omega⟩ : Fin (2 * m + 1)) = midSlot j) := by
            rintro ⟨j, hjP, hEq⟩
            have hV := congrArg Fin.val hEq; dsimp [midSlot] at hV
            have hiEv : i.1 % 2 = 0 := by omega
            unfold bridgeIsPl at hOp; rw [dif_pos hiEv] at hOp
            have hjEq : (⟨s + i.1 / 2, by omega⟩ : Fin m) = j := Fin.ext (by (try dsimp only); omega)
            simp only [midPl, hjEq, decide_eq_false_iff_not] at hOp; exact hOp hjP
          unfold IsSlotActiveAt at hA; rw [if_neg hNotOld] at hA; exact hA
      have hC : Fib.card ≤ (preExtRealized (bridgeFamily hn p.R0 M_dir RB2 L x₀ xL midCell) (bridgeIsPl midPl) st).card := by
        rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
      exact le_trans (by exact_mod_cast hC)
        (hPreExt.1 L le_rfl hLLeMstk x₀ xL hNeEnd midPl midCell (fun _ => band3RegionResCell_mem _) hMidLive)
  -- Bound `F_L.card` and `F_R.card` via `card_walk_pin_block_le`!
  have hFLBd := card_walk_pin_block_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt
    hQSlLo hMomMicro hMomBdy s a ha P_L S_L B_L hBL reg_L hLiveL ψ_L
  have hFRBd := card_walk_pin_block_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt
    hQSlLo hMomMicro hMomBdy rR b hb P_R S_R B_R hBR reg_R hLiveR ψ_R
  -- Exact partition identities: `S_L.card + S_R.card = S.card` and product of weights!
  have hCardS : S_L.card + S_R.card = S.card := by
    let S_L' := S_L.image fun j : Fin s => (⟨j.1, by omega⟩ : Fin m)
    let S_R' := S_R.image fun j : Fin rR => (⟨m - 1 - j.1, by omega⟩ : Fin m)
    have hD : Disjoint S_L' S_R' := by
      rw [Finset.disjoint_left]; intro j h1 h2
      rcases Finset.mem_image.mp h1 with ⟨j1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j2, _, hEq⟩
      have := congrArg Fin.val hEq; dsimp at this; have := j1.2; have := j2.2; omega
    have hU : S_L' ∪ S_R' = S := by
      ext j; simp only [S_L', S_R', S_L, S_R, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨j1, hj1, rfl⟩ | ⟨j2, hj2, rfl⟩); exact hj1; exact hj2
      · intro hj; rcases hsDisj j hj with h1 | h2
        · exact Or.inl ⟨⟨j.1, h1⟩, hj, Fin.ext rfl⟩
        · exact Or.inr ⟨⟨m - 1 - j.1, by have := j.2; omega⟩, by convert hj using 1; exact Fin.ext (by (try dsimp only); have := j.2; omega),
            Fin.ext (by (try dsimp only); have := j.2; omega)⟩
    have h1 := Finset.card_image_of_injective S_L (f := fun j : Fin s => (⟨j.1, by omega⟩ : Fin m)) (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    have h2 := Finset.card_image_of_injective S_R (f := fun j : Fin rR => (⟨m - 1 - j.1, by omega⟩ : Fin m)) (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := j₁.2; have := j₂.2; omega))
    rw [← hU, Finset.card_union_of_disjoint hD]; dsimp [S_L', S_R']; rw [h1, h2]
  have hProdAll :
      (∏ i ∈ walkFreeSlots S_L, slotWtAt hn M_dir RB2 k m_micro D₀ s P_L reg_L i) *
      (∏ i ∈ walkFreeSlots S_R, slotWtAt hn M_dir RB2 k m_micro D₀ rR P_R reg_R i) *
      (∏ i : Fin (2 * L - 1), if bridgeIsPl midPl i then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (midCell i)) =
      ∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i := by
    let mapL : Fin (2 * s + 1) → Fin (2 * m + 1) := fun i => ⟨i.1, by have := i.2; omega⟩
    let mapM : Fin (2 * L - 1) → Fin (2 * m + 1) := fun i => ⟨2 * s + 1 + i.1, by have := i.2; omega⟩
    let mapR : Fin (2 * rR + 1) → Fin (2 * m + 1) := fun i => ⟨2 * m - i.1, by have := i.2; omega⟩
    let IL := (walkFreeSlots S_L).image mapL
    let IM := (Finset.univ : Finset (Fin (2 * L - 1))).image mapM
    let IR := (walkFreeSlots S_R).image mapR
    have hEqL : (∏ i ∈ walkFreeSlots S_L, slotWtAt hn M_dir RB2 k m_micro D₀ s P_L reg_L i) =
        ∏ i ∈ IL, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i := by
      rw [Finset.prod_image (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [mapL] at this; omega))]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hIff : (∃ j ∈ P_L, i = midSlot j) ↔ (∃ j ∈ P_old, mapL i = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [mapL, midSlot])⟩
        · rintro ⟨j, hj, hEq⟩
          have hjLt : j.1 < s := by have := congrArg Fin.val hEq; dsimp [mapL, midSlot] at this; have := i.2; omega
          exact ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [mapL, midSlot] at this ⊢; omega)⟩
      unfold slotWtAt; simp only [hIff]; dsimp only [reg_L, mapL]
    have hEqR : (∏ i ∈ walkFreeSlots S_R, slotWtAt hn M_dir RB2 k m_micro D₀ rR P_R reg_R i) =
        ∏ i ∈ IR, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i := by
      rw [Finset.prod_image (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [mapR] at this; have := i₁.2; have := i₂.2; omega))]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hIff : (∃ j ∈ P_R, i = midSlot j) ↔ (∃ j ∈ P_old, mapR i = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨⟨m - 1 - j.1, by omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [mapR, midSlot]; have := j.2; omega)⟩
        · rintro ⟨j, hj, hEq⟩
          have hV : 2 * m - i.1 = 2 * j.1 + 1 := congrArg Fin.val hEq
          let j' : Fin rR := ⟨m - 1 - j.1, by have := j.2; have := i.2; omega⟩
          exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hj using 1; exact Fin.ext (by dsimp [j']; have := j.2; omega)⟩,
            Fin.ext (by dsimp [j', midSlot]; have := i.2; omega)⟩
      unfold slotWtAt; simp only [hIff]; dsimp only [reg_R, mapR]
    have hEqM : (∏ i : Fin (2 * L - 1), if bridgeIsPl midPl i then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (midCell i)) =
        ∏ i ∈ IM, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i := by
      rw [Finset.prod_image (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [mapM] at this; omega))]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hIff : (bridgeIsPl midPl i = true) ↔ (∃ j ∈ P_old, mapM i = midSlot j) := by
        constructor
        · intro hT; unfold bridgeIsPl at hT; split_ifs at hT with hEv
          exact ⟨⟨s + i.1 / 2, by have := i.2; omega⟩, by simpa [midPl] using hT, Fin.ext (by dsimp [mapM, midSlot]; omega)⟩
        · rintro ⟨j, hj, hEq⟩
          have hV : 2 * s + 1 + i.1 = 2 * j.1 + 1 := congrArg Fin.val hEq
          unfold bridgeIsPl; rw [dif_pos (by omega : i.1 % 2 = 0)]
          have hjE : (⟨s + i.1 / 2, by omega⟩ : Fin m) = j := Fin.ext (by (try dsimp only); omega)
          simpa [midPl, hjE] using hj
      unfold slotWtAt; simp only [hIff]; dsimp only [midCell, mapM]
    have hD_LM : Disjoint IL IM := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨i2, _, hEq⟩
      have := congrArg Fin.val hEq; dsimp [mapL, mapM] at this; have := i1.2; omega
    have hD_LR : Disjoint IL IR := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨i2, _, hEq⟩
      have := congrArg Fin.val hEq; dsimp [mapL, mapR] at this; have := i1.2; have := i2.2; omega
    have hD_MR : Disjoint IM IR := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨i2, _, hEq⟩
      have := congrArg Fin.val hEq; dsimp [mapM, mapR] at this; have := i1.2; have := i2.2; omega
    have hUnion : (IL ∪ IR) ∪ IM = segFreeSlots S := by
      ext i; simp only [IL, IR, IM, Finset.mem_union, Finset.mem_image, walkFreeSlots, segFreeSlots,
        Finset.mem_filter, Finset.mem_univ, true_and, mapL, mapM, mapR]
      constructor
      · rintro ((⟨i1, ⟨h10, h1S⟩, rfl⟩ | ⟨i2, ⟨h20, h2S⟩, rfl⟩) | ⟨i3, rfl⟩)
        · refine ⟨h10, by (try dsimp only); have := i1.2; omega, fun j hj hEq => ?_⟩
          have hjLt : j.1 < s := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i1.2; omega
          exact h1S ⟨j.1, hjLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
            (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
        · refine ⟨by (try dsimp only); have := i2.2; omega, by (try dsimp only); omega, fun j hj hEq => ?_⟩
          have hV : 2 * m - i2.1 = 2 * j.1 + 1 := congrArg Fin.val hEq
          let j' : Fin rR := ⟨m - 1 - j.1, by have := j.2; have := i2.2; omega⟩
          exact h2S j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hj using 1; exact Fin.ext (by dsimp [j']; have := j.2; omega)⟩)
            (Fin.ext (by dsimp [j', midSlot]; have := i2.2; omega))
        · refine ⟨by (try dsimp only); omega, by (try dsimp only); have := i3.2; omega, fun j hj hEq => ?_⟩
          have hV : 2 * s + 1 + i3.1 = 2 * j.1 + 1 := congrArg Fin.val hEq
          rcases hsDisj j hj with h1 | h2 <;> (have := i3.2; omega)
      · rintro ⟨hi0, hiL, hiS⟩
        by_cases h1 : i.1 < 2 * s + 1
        · left; left
          refine ⟨⟨i.1, h1⟩, ⟨hi0, fun j hj hEq => hiS ⟨j.1, by (try dsimp only); omega⟩ (Finset.mem_filter.mp hj).2
            (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))⟩, Fin.ext rfl⟩
        · by_cases h2 : i.1 < 2 * (s + L)
          · right; exact ⟨⟨i.1 - (2 * s + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩
          · left; right
            refine ⟨⟨2 * m - i.1, by (try dsimp only); have := i.2; omega⟩, ⟨by (try dsimp only); have := i.2; omega, fun j hj hEq => ?_⟩,
              Fin.ext (by have := i.2; dsimp; omega)⟩
            have hV : 2 * m - i.1 = 2 * j.1 + 1 := congrArg Fin.val hEq
            exact hiS ⟨m - 1 - j.1, by omega⟩ (Finset.mem_filter.mp hj).2
              (Fin.ext (by dsimp [midSlot]; have := i.2; have := j.2; omega))
    rw [hEqL, hEqR, hEqM, ← Finset.prod_union hD_LR, ← Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hD_LM, hD_MR.symm⟩), hUnion]
  -- Assemble all three factors!
  have hCwPow : C_w ^ s * C_w ^ rR ≤ C_w ^ m := by
    rw [← pow_add]; exact pow_le_pow_right₀ hCwGe1 (by omega)
  calc (F.card : ℝ)
      ≤ ∑ _gr ∈ F_L ×ˢ F_R, (((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * bridgeBaseScale hn M_dir RB2 k L midPl midCell) :=
        le_trans hPart (Finset.sum_le_sum hFib)
    _ = ((F_L.card : ℝ) * (F_R.card : ℝ)) *
          (((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * bridgeBaseScale hn M_dir RB2 k L midPl midCell) := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
    _ ≤ (((C_w ^ s) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ B_L.card *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s / ((n : ℝ) ^ S_L.card)) *
            ∏ i ∈ walkFreeSlots S_L, slotWtAt hn M_dir RB2 k m_micro D₀ s P_L reg_L i) *
          ((C_w ^ rR) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ B_R.card *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ rR / ((n : ℝ) ^ S_R.card)) *
            ∏ i ∈ walkFreeSlots S_R, slotWtAt hn M_dir RB2 k m_micro D₀ rR P_R reg_R i)) *
          (((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * bridgeBaseScale hn M_dir RB2 k L midPl midCell) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hFLBd hFRBd (Nat.cast_nonneg _) (by
          have : 0 ≤ ∏ i ∈ walkFreeSlots S_L, slotWtAt hn M_dir RB2 k m_micro D₀ s P_L reg_L i :=
            Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
          positivity)) (by have := bridgeBaseScale_pos (by omega) M_dir RB2 k L midPl midCell; positivity)
    _ = (C_w ^ s * C_w ^ rR) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ (B_L.card + B_R.card) *
          ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
          ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (s + L + rR) / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ (S_L.card + S_R.card))) *
          ((∏ i ∈ walkFreeSlots S_L, slotWtAt hn M_dir RB2 k m_micro D₀ s P_L reg_L i) *
           (∏ i ∈ walkFreeSlots S_R, slotWtAt hn M_dir RB2 k m_micro D₀ rR P_R reg_R i) *
           (∏ i : Fin (2 * L - 1), if bridgeIsPl midPl i then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (midCell i))) := by
        unfold bridgeBaseScale
        rw [pow_add _ B_L.card B_R.card, pow_add _ (s + L) rR, pow_add _ s L, pow_add _ S_L.card S_R.card]; ring
    _ ≤ (C_w ^ m) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ (B_L.card + B_R.card) *
          ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
          ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
          ∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i := by
        rw [hmSum, hCardS, hProdAll]
        have hNN : 0 ≤ ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ (B_L.card + B_R.card) *
            ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
            ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
            ∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i :=
          mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
        have hM := mul_le_mul_of_nonneg_right hCwPow hNN
        linarith only [hM]

set_option maxHeartbeats 800000 in
/-- **MANY-PINS (`|S| ≥ K_pin`) SEGMENT PINNING (`card_conSeg_pin_many_le`)**:
    Walks `[0, m - 1)` with parity-selected 2-separated anchors `B_blk ⊆ S ∩ {1, ..., m - 2}`
    (`|B_blk| ≥ 6 / ε₀`, giving `n^{-5.73}`) and closes final triple `m - 1` (`≤ 64 * n²` over `(★)`),
    yielding `≤ C_w^m * n^{-0.95 ε₀} * (((n² ln n)^m / n²) / n^|S|) * ∏ w`! -/
theorem card_conSeg_pin_many_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    {m : ℕ} (hm4 : 4 ≤ m)
    {a b : Fin n × Fin n} (_hab : a ≠ b) (ha : a ∉ st.placed)
    (P_old S : Finset (Fin m)) (hSBig : certScheduleBaseActual.Kpin ≤ S.card)
    (reg : Fin (2 * m + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (hLive : ∀ i ∈ segFreeSlots S, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg i)))
    (ψ : Fin m → Fin n × Fin n) :
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    (((geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ m a b reg).filter fun f =>
        (∀ i ∈ segFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧
        (∀ j ∈ S, f (midSlot j) = ψ j)).card : ℝ) ≤
      (C_w ^ m) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
        ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
        ∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i := by
  intro hn C_w
  let p := certScheduleBaseActual
  have _hpLblk : p.Lblk = certScheduleBaseActual.Lblk := rfl
  have _hpMstk : p.Mstk = certScheduleBaseActual.Mstk := rfl
  have _hpKpin : p.Kpin = certScheduleBaseActual.Kpin := rfl
  have _hpMaux : p.Maux = certScheduleBaseActual.Maux := rfl
  have _hpMaux60 : 60 ≤ p.Maux := p.Maux_ge_60
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hCw64 : (64 : ℝ) ≤ C_w := le_max_left _ _
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) hCw64
  set m1 : ℕ := m - 1
  have hmEq : m = m1 + 1 := by omega
  set F := (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m a b reg).filter fun f =>
    (∀ i ∈ segFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧ (∀ j ∈ S, f (midSlot j) = ψ j)
  let P_pre : Finset (Fin m1) := Finset.univ.filter fun j => (⟨j.1, by omega⟩ : Fin m) ∈ P_old
  let S_pre : Finset (Fin m1) := Finset.univ.filter fun j => (⟨j.1, by omega⟩ : Fin m) ∈ S
  let S_int : Finset (Fin m1) := S_pre.filter fun j => 1 ≤ j.1
  have hSIntCard : p.Kpin - 2 ≤ S_int.card := by
    have hSub : S ⊆ ({⟨0, by omega⟩, ⟨m1, by omega⟩} : Finset (Fin m)) ∪
        S_int.image (fun j : Fin m1 => (⟨j.1, by omega⟩ : Fin m)) := by
      intro j hj; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        S_int, S_pre, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h0 : j.1 = 0
      · exact Or.inl (Or.inl (Fin.ext h0))
      · by_cases hL : j.1 = m1
        · exact Or.inl (Or.inr (Fin.ext hL))
        · exact Or.inr ⟨⟨j.1, by have := j.2; omega⟩, ⟨hj, by dsimp; omega⟩, Fin.ext rfl⟩
    have hC1 := Finset.card_le_card hSub
    have hC2 := Finset.card_union_le ({⟨0, by omega⟩, ⟨m1, by omega⟩} : Finset (Fin m))
      (S_int.image (fun j : Fin m1 => (⟨j.1, by omega⟩ : Fin m)))
    have hC3 : ({⟨0, by omega⟩, ⟨m1, by omega⟩} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
    have hC4 : (S_int.image (fun j : Fin m1 => (⟨j.1, by omega⟩ : Fin m))).card ≤ S_int.card := Finset.card_image_le
    omega
  obtain ⟨B_blk, hBBlk, hHalf⟩ := exists_twoSepBlockAnchors_half (Finset.filter_subset _ S_pre)
    (fun j hj => (Finset.mem_filter.mp hj).2)
  have hPowCrush : ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ B_blk.card * ((n : ℝ) ^ 2) ≤
      (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) := by
    have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
    have hEpsLt1 : certEps0 < 1 := by unfold certEps0; norm_num
    have h12 := p.Kpin_sub_two_ge_twelve_div_eps0
    rw [certScheduleBaseActual_eps0] at h12
    have h6 : 6 / certEps0 ≤ (B_blk.card : ℝ) := by
      have hIntR : ((p.Kpin - 2 : ℕ) : ℝ) ≤ 2 * (B_blk.card : ℝ) := by exact_mod_cast le_trans hSIntCard hHalf
      linarith [show (12 : ℝ) / certEps0 = 2 * (6 / certEps0) by ring]
    have hExpLe : -(955 / 1000 : ℝ) * certEps0 * (B_blk.card : ℝ) + 2 ≤ -(95 / 100 : ℝ) * certEps0 := by
      have hMul : (955 / 1000 : ℝ) * certEps0 * (6 / certEps0) ≤ (955 / 1000 : ℝ) * certEps0 * (B_blk.card : ℝ) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
      have hCancel : (955 / 1000 : ℝ) * certEps0 * (6 / certEps0) = 573 / 100 := by
        field_simp [hEpsPos.ne']; norm_num
      linarith
    rw [← Real.rpow_natCast ((n : ℝ) ^ _) B_blk.card, ← Real.rpow_mul hnPos.le,
        ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnPos]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by simpa [Nat.cast_ofNat] using hExpLe)
  -- Project `F` onto prefix walk `[0, m1)`:
  let reg_pre : Fin (2 * m1 + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg ⟨i.1, by have := i.2; omega⟩
  let ψ_pre : Fin m1 → Fin n × Fin n := fun j => ψ ⟨j.1, by omega⟩
  let preOf : (Fin (2 * m + 1) → Fin n × Fin n) → (Fin (2 * m1 + 1) → Fin n × Fin n) :=
    fun f i => f ⟨i.1, by have := i.2; omega⟩
  let F_pre := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ m1 a reg_pre).filter fun g =>
    (∀ i ∈ walkFreeSlots S_pre, IsSlotActiveAt st P_pre i (g i)) ∧ (∀ j ∈ S_pre, g (midSlot j) = ψ_pre j)
  have hLivePre : ∀ i ∈ walkFreeSlots S_pre, ¬ (∃ j ∈ P_pre, i = midSlot j) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_pre i)) ∧
      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_pre i)) := by
    intro i hi hNotPl
    have hi' : (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m + 1)) ∈ segFreeSlots S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1, by (try dsimp only); have := i.2; omega, fun j hj hEq => ?_⟩
      have hjLt : j.1 < m1 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
      exact (Finset.mem_filter.mp hi).2.2 ⟨j.1, hjLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
    refine hLive ⟨i.1, by have := i.2; omega⟩ hi' ?_
    rintro ⟨j, hjP, hEq⟩
    have hjLt : j.1 < m1 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
    exact hNotPl ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjP⟩,
      Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
  have hPreMem : ∀ f ∈ F, preOf f ∈ F_pre := by
    intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfPin⟩
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hA, _, hReg, hTrip, hDist⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hA, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i₁ i₂ hEq; exact Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp at this; exact this)
    · intro i hi0; exact hReg ⟨i.1, by (try dsimp only); have := i.2; omega⟩ hi0 (by (try dsimp only); have := i.2; omega)
    · intro j; exact hTrip ⟨j.1, by omega⟩
    · intro j₁ j₂ hne; exact hDist ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩
        (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    · intro i hi
      have hi' : (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m + 1)) ∈ segFreeSlots S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1, by (try dsimp only); have := i.2; omega, fun j hj hEq => ?_⟩
        have hjLt : j.1 < m1 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
        exact (Finset.mem_filter.mp hi).2.2 ⟨j.1, hjLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
          (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
      have hA' := hfAct ⟨i.1, by have := i.2; omega⟩ hi'
      have hIff : (∃ j ∈ P_pre, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m + 1)) = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot])⟩
        · rintro ⟨j, hj, hEq⟩
          have hjLt : j.1 < m1 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
          exact ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
      unfold IsSlotActiveAt at hA' ⊢; dsimp only [preOf]; simp only [hIff]; exact hA'
    · intro j hj; exact hfPin ⟨j.1, by omega⟩ (Finset.mem_filter.mp hj).2
  have hPreBd := card_walk_pin_block_le (by omega : 3 ≤ n) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt
    hQSlLo hMomMicro hMomBdy m1 a ha P_pre S_pre B_blk hBBlk reg_pre hLivePre ψ_pre
  have hPart : (F.card : ℝ) ≤ ∑ g ∈ F_pre, ((F.filter fun f => preOf f = g).card : ℝ) := by
    have hSub : F ⊆ F_pre.biUnion (fun g => F.filter fun f => preOf f = g) := fun f hf =>
      Finset.mem_biUnion.mpr ⟨preOf f, hPreMem f hf, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
    exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
  have hProdPreEq : (∏ i ∈ walkFreeSlots S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_pre reg_pre i) =
      ∏ i ∈ (walkFreeSlots S_pre).image (fun i : Fin (2 * m1 + 1) => (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m + 1))),
        slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i := by
    rw [Finset.prod_image (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hIff : (∃ j ∈ P_pre, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m + 1)) = midSlot j) := by
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot])⟩
      · rintro ⟨j, hj, hEq⟩
        have hjLt : j.1 < m1 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
        exact ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
          Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
    unfold slotWtAt; dsimp only [reg_pre]; simp only [hIff]
  let jLast : Fin m := ⟨m1, by omega⟩
  let midL : Fin (2 * m + 1) := midSlot jLast
  by_cases hjS : jLast ∈ S
  · -- `jLast ∈ S`: `f midL = ψ jLast` is FIXED (`≤ 1` choice per `g ∈ F_pre`)!
    have hCardS : S.card = S_pre.card + 1 := by
      have hEq : S = insert jLast (S_pre.image fun j : Fin m1 => (⟨j.1, by omega⟩ : Fin m)) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_image, S_pre, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj; by_cases hE : j = jLast; exact Or.inl hE
          have hLt : j.1 < m1 := by have := j.2; have hNeV : j.1 ≠ m1 := fun h => hE (Fin.ext (by simpa [jLast] using h)); omega
          exact Or.inr ⟨⟨j.1, hLt⟩, hj, Fin.ext rfl⟩
        · rintro (rfl | ⟨j', hj', rfl⟩); exact hjS; exact hj'
      rw [hEq, Finset.card_insert_of_notMem (by
        intro hIn; rcases Finset.mem_image.mp hIn with ⟨j', _, hEq'⟩; have := congrArg Fin.val hEq'; simp only [jLast, Fin.val_last, Fin.val_mk] at this; have := j'.2; omega),
        Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
    have hSegEq : segFreeSlots S = (walkFreeSlots S_pre).image (fun i : Fin (2 * m1 + 1) => (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m + 1))) := by
      ext i; simp only [segFreeSlots, walkFreeSlots, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hi0, hiL, hiS⟩
        have hM : i ≠ midL := hiS jLast hjS
        have hiLt : i.1 < 2 * m1 + 1 := by
          have : i.1 ≠ 2 * m1 + 1 := fun h => hM (Fin.ext (by dsimp [midL, midSlot, jLast]; omega))
          have := i.2; omega
        exact ⟨⟨i.1, hiLt⟩, ⟨hi0, fun j hj hEq => hiS ⟨j.1, by omega⟩ (Finset.mem_filter.mp hj).2
          (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))⟩, Fin.ext rfl⟩
      · rintro ⟨i', ⟨hi0, hiS⟩, rfl⟩
        refine ⟨hi0, by (try dsimp only); have := i'.2; omega, fun j hj hEq => ?_⟩
        have hjLt : j.1 < m1 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i'.2; omega
        exact hiS ⟨j.1, hjLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
          (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
    have hFib1 : ∀ g ∈ F_pre, ((F.filter fun f => preOf f = g).card : ℝ) ≤ 1 := fun g _ => by
      have hLe1 : (F.filter fun f => preOf f = g).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro f₁ hf₁ f₂ hf₂
        have hp1 := (Finset.mem_filter.mp hf₁).2; have hp2 := (Finset.mem_filter.mp hf₂).2
        have hb1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).1).2.2.2.1
        have hb2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).1).2.2.2.1
        have hm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2.2 jLast hjS
        have hm2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2.2 jLast hjS
        funext i
        by_cases hLt : i.1 < 2 * m1 + 1
        · exact (congrFun hp1 ⟨i.1, hLt⟩).trans (congrFun hp2 ⟨i.1, hLt⟩).symm
        · rcases (by have := i.2; omega : i.1 = 2 * m1 + 1 ∨ i.1 = 2 * m) with h1 | h2
          · have : i = midL := Fin.ext (by dsimp [midL, midSlot, jLast]; omega); rw [this, hm1, hm2]
          · have : i = spineSlot (Fin.last m) := Fin.ext (by dsimp [spineSlot]; omega); rw [this, hb1, hb2]
      exact_mod_cast hLe1
    have h1Le : (1 : ℝ) ≤ C_w * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ) / ((n : ℝ) ^ 2 * (n : ℝ))) := by
      have hEq : C_w * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ) / ((n : ℝ) ^ 2 * (n : ℝ))) =
          C_w * (n : ℝ) * Real.log (n : ℝ) := by field_simp [hnPos.ne'] <;> ring
      rw [hEq]
      have hCwN : (1 : ℝ) ≤ C_w * (n : ℝ) := by nlinarith
      nlinarith
    calc (F.card : ℝ)
        ≤ (F_pre.card : ℝ) * 1 := by
          have := le_trans hPart (Finset.sum_le_sum hFib1); rwa [Finset.sum_const, nsmul_eq_mul] at this
      _ ≤ ((C_w ^ m1) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ B_blk.card *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / ((n : ℝ) ^ S_pre.card)) *
            ∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i) *
          (C_w * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ) / ((n : ℝ) ^ 2 * (n : ℝ)))) := by
          rw [hSegEq, ← hProdPreEq]; exact mul_le_mul hPreBd h1Le zero_le_one (by
            have : 0 ≤ ∏ i ∈ walkFreeSlots S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_pre reg_pre i :=
              Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
            positivity)
      _ = (C_w ^ m) * (((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ B_blk.card * (n : ℝ) ^ 2) *
            ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
            ∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i := by
          have hPow1 : C_w ^ m = C_w ^ m1 * C_w := by rw [hmEq, pow_succ]
          have hPow2 : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m =
              ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by rw [hmEq, pow_succ]
          rw [hPow1, hPow2, hCardS, pow_succ (n : ℝ) S_pre.card]; ring
      _ ≤ _ := by
          have hNN : 0 ≤ ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
              ∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i :=
            mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
          have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowCrush (pow_nonneg hCw0 m)) hNN
          linarith only [hM]
  · -- `jLast ∉ S`: `f midL ∈ primLinePts (g (last m1)) b` (`≤ 64 * n² * (ln n / n² * n²) * w(midL)`)!
    have hCardS : S.card = S_pre.card := by
      have hEq : S = S_pre.image fun j : Fin m1 => (⟨j.1, by omega⟩ : Fin m) := by
        ext j; simp only [Finset.mem_image, S_pre, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj; have hNe : j ≠ jLast := fun h => hjS (h ▸ hj)
          have hLt : j.1 < m1 := by have := j.2; have hNeV : j.1 ≠ m1 := fun h => hNe (Fin.ext (by simpa [jLast] using h)); omega
          exact ⟨⟨j.1, hLt⟩, hj, Fin.ext rfl⟩
        · rintro ⟨j', hj', rfl⟩; exact hj'
      rw [hEq, Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
    have hMidLMem : midL ∈ segFreeSlots S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [midL, midSlot]; omega, by dsimp [midL, midSlot, jLast]; omega, fun j hj hEq => ?_⟩
      have : j = jLast := Fin.ext (by have := congrArg Fin.val hEq; simp only [midL, midSlot, jLast, Fin.val_mk] at this ⊢; omega)
      exact hjS (this ▸ hj)
    have hSegEq : segFreeSlots S = insert midL ((walkFreeSlots S_pre).image
        (fun i : Fin (2 * m1 + 1) => (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m + 1)))) := by
      ext i; simp only [segFreeSlots, walkFreeSlots, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hi0, hiL, hiS⟩
        by_cases hM : i = midL; exact Or.inl hM
        have hiLt : i.1 < 2 * m1 + 1 := by
          have : i.1 ≠ 2 * m1 + 1 := fun h => hM (Fin.ext (by dsimp [midL, midSlot, jLast]; omega))
          have := i.2; omega
        exact Or.inr ⟨⟨i.1, hiLt⟩, ⟨hi0, fun j hj hEq => hiS ⟨j.1, by omega⟩ (Finset.mem_filter.mp hj).2
          (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))⟩, Fin.ext rfl⟩
      · rintro (rfl | ⟨i', ⟨hi0, hiS⟩, rfl⟩)
        · exact (Finset.mem_filter.mp hMidLMem).2
        · refine ⟨hi0, by (try dsimp only); have := i'.2; omega, fun j hj hEq => ?_⟩
          have hjLt : j.1 < m1 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i'.2; omega
          exact hiS ⟨j.1, hjLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
            (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
    have hProdSplit : (∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i) =
        slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg midL *
        ∏ i ∈ walkFreeSlots S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_pre reg_pre i := by
      rw [hSegEq, Finset.prod_insert (by
        intro hIn; rcases Finset.mem_image.mp hIn with ⟨i', _, hEq⟩; have := congrArg Fin.val hEq; simp only [midL, midSlot, jLast, Fin.val_last, Fin.val_mk] at this; have := i'.2; omega),
        ← hProdPreEq]
    have hFib : ∀ g ∈ F_pre, ((F.filter fun f => preOf f = g).card : ℝ) ≤
        C_w * ((n : ℝ) ^ 2) * Real.log (n : ℝ) *
          slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg midL := fun g _ => by
      set Fib := F.filter fun f => preOf f = g
      by_cases hEmp : Fib = ∅
      · rw [hEmp, Finset.card_empty, Nat.cast_zero]
        have := (slotWtAt_pos hn M_dir RB2 k m_micro D₀ m P_old reg midL).le; positivity
      · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
        set zPrev := g (spineSlot (Fin.last m1))
        have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).1).2
        have hPre0 : f₀ (spineSlot jLast.castSucc) = zPrev := by
          have h := congrFun (Finset.mem_filter.mp hf₀).2 (spineSlot (Fin.last m1))
          dsimp only [preOf] at h; convert h using 2; exact Fin.ext (by simp [spineSlot, jLast])
        have hb0 : f₀ (spineSlot jLast.succ) = b := by
          have h := hG0.2.2.1; convert h using 2; exact Fin.ext (by simp [spineSlot, jLast]; omega)
        have hNeB : zPrev ≠ b := fun h => by
          have := congrArg Fin.val (hG0.1 (hPre0.trans (h.trans hb0.symm)))
          dsimp [spineSlot, jLast] at this; omega
        have hHS0 : RB2 < rInfVec (primVec ((b.1 : ℤ) - (zPrev.1 : ℤ), (b.2 : ℤ) - (zPrev.2 : ℤ))) := by
          have hT := (hG0.2.2.2.2.1 jLast).2; rwa [hPre0, hb0] at hT
        have hInj : Set.InjOn (fun f : Fin (2 * m + 1) → Fin n × Fin n => f midL) (Fib : Set _) := by
          intro f₁ hf₁ f₂ hf₂ hEq
          have hp1 := (Finset.mem_filter.mp hf₁).2; have hp2 := (Finset.mem_filter.mp hf₂).2
          have hb1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).1).2.2.2.1
          have hb2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).1).2.2.2.1
          funext i
          by_cases hLt : i.1 < 2 * m1 + 1
          · exact (congrFun hp1 ⟨i.1, hLt⟩).trans (congrFun hp2 ⟨i.1, hLt⟩).symm
          · rcases (by have := i.2; omega : i.1 = 2 * m1 + 1 ∨ i.1 = 2 * m) with h1 | h2
            · have : i = midL := Fin.ext (by dsimp [midL, midSlot, jLast]; omega); rw [this]; exact hEq
            · have : i = spineSlot (Fin.last m) := Fin.ext (by dsimp [spineSlot]; omega); rw [this, hb1, hb2]
        rw [slotWtAt_midSlot]
        by_cases hjOld : jLast ∈ P_old
        · rw [if_pos hjOld]
          have hSub : Fib.image (fun f => f midL) ⊆ primLinePts zPrev b := by
            intro z hz; rcases Finset.mem_image.mp hz with ⟨f, hf, rfl⟩
            have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1).2
            have hPreF : f (spineSlot jLast.castSucc) = zPrev := by
              have h := congrFun (Finset.mem_filter.mp hf).2 (spineSlot (Fin.last m1))
              dsimp only [preOf] at h; convert h using 2; exact Fin.ext (by simp [spineSlot, jLast])
            have hbF : f (spineSlot jLast.succ) = b := by convert hGf.2.2.1 using 2; exact Fin.ext (by simp [spineSlot, jLast]; omega)
            have hCol := (hGf.2.2.2.2.1 jLast).1; rw [hPreF, hbF] at hCol
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (collinear_symm_123 hCol).2.1⟩
          have hC : Fib.card ≤ (primLinePts zPrev b).card := by
            rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
          have hLine := card_primLinePts_le_of_rInf_gt hRB2 hNeB hHS0
          have h3n : 2 * (n : ℝ) / (RB2 : ℝ) + 1 ≤ 3 * (n : ℝ) := by
            have : 2 * (n : ℝ) / (RB2 : ℝ) ≤ 2 * (n : ℝ) := div_le_self (by positivity) hRB2Ge1
            linarith
          have hTarget : 3 * (n : ℝ) ≤ C_w * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (1 / (n : ℝ)) := by
            have hEq : C_w * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (1 / (n : ℝ)) = C_w * (n : ℝ) * Real.log (n : ℝ) := by
              field_simp [hnPos.ne'] <;> ring
            rw [hEq]
            have hCwN : 3 * (n : ℝ) ≤ C_w * (n : ℝ) := by nlinarith
            nlinarith
          exact le_trans (le_trans (by exact_mod_cast hC) (le_trans hLine h3n)) hTarget
        · rw [if_neg hjOld]
          have hMidLive := hLive midL hMidLMem (by
            rintro ⟨j, hjP, hEq⟩
            have : j = jLast := Fin.ext (by have := congrArg Fin.val hEq; simp only [midL, midSlot, jLast, Fin.val_mk] at this ⊢; omega)
            exact hjOld (this ▸ hjP))
          have hSub : Fib.image (fun f => f midL) ⊆
              st.openSet ∩ primLinePts zPrev b ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg midL) := by
            intro z hz; rcases Finset.mem_image.mp hz with ⟨f, hf, rfl⟩
            have hfF := (Finset.mem_filter.mp hf).1
            have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2
            have hPreF : f (spineSlot jLast.castSucc) = zPrev := by
              have h := congrFun (Finset.mem_filter.mp hf).2 (spineSlot (Fin.last m1))
              dsimp only [preOf] at h; convert h using 2; exact Fin.ext (by simp [spineSlot, jLast])
            have hbF : f (spineSlot jLast.succ) = b := by convert hGf.2.2.1 using 2; exact Fin.ext (by simp [spineSlot, jLast]; omega)
            have hCol := (hGf.2.2.2.2.1 jLast).1; rw [hPreF, hbF] at hCol
            have hOp : f midL ∈ st.openSet := by
              have := (isSlotActiveAt_midSlot st P_old jLast _).mp ((Finset.mem_filter.mp hfF).2.1 midL hMidLMem)
              rwa [if_neg hjOld] at this
            exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hOp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (collinear_symm_123 hCol).2.1⟩⟩,
              hGf.2.2.2.1 midL (by dsimp [midL, midSlot]; omega) (by dsimp [midL, midSlot, jLast]; omega)⟩
          have hC : Fib.card ≤ (st.openSet ∩ primLinePts zPrev b ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg midL)).card := by
            rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
          have hOpen := (open_primLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
            hMomMicro hMomBdy hNeB hHS0 (reg midL) hMidLive.1 hMidLive.2).1
          have h64 : (Fib.card : ℝ) ≤ 64 * (n : ℝ) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg midL)) := by
            refine le_trans (by exact_mod_cast hC) (le_trans hOpen ?_)
            have hD1 : (n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ)) ≤ (n : ℝ) :=
              div_le_self hnPos.le (by have : (1 : ℝ) ≤ (m_micro : ℝ) := (by exact_mod_cast hm); nlinarith)
            have hD2 : (n : ℝ) / (RB2 : ℝ) ≤ (n : ℝ) := div_le_self hnPos.le hRB2Ge1
            split_ifs <;> exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by assumption) (by norm_num)) (Real.exp_pos _).le
          refine le_trans h64 (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
          have hN2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          have hCwN2 : 64 * (n : ℝ) ≤ C_w * (n : ℝ) ^ 2 := by nlinarith
          nlinarith
    calc (F.card : ℝ)
        ≤ ∑ _g ∈ F_pre, (C_w * ((n : ℝ) ^ 2) * Real.log (n : ℝ) *
            slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg midL) :=
          le_trans hPart (Finset.sum_le_sum hFib)
      _ = (F_pre.card : ℝ) * (C_w * ((n : ℝ) ^ 2) * Real.log (n : ℝ) *
            slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg midL) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((C_w ^ m1) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ B_blk.card *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / ((n : ℝ) ^ S_pre.card)) *
            ∏ i ∈ walkFreeSlots S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_pre reg_pre i) *
            (C_w * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg midL) :=
          mul_le_mul_of_nonneg_right hPreBd (by
            have := (slotWtAt_pos hn M_dir RB2 k m_micro D₀ m P_old reg midL).le; positivity)
      _ = (C_w ^ m) * (((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ B_blk.card * ((n : ℝ) ^ 2)) *
            ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
            ∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i := by
          have hPow1 : C_w ^ m = C_w ^ m1 * C_w := by rw [hmEq, pow_succ]
          have hPow2 : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m =
              ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by rw [hmEq, pow_succ]
          rw [hPow1, hPow2, hCardS, hProdSplit]
          field_simp [hnPos.ne'] <;> ring
      _ ≤ _ := by
          have hNN : 0 ≤ ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
              ∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i :=
            mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
          have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowCrush (pow_nonneg hCw0 m)) hNN
          linarith only [hM]

/-- **GENERAL POINT-TO-POINT SEGMENT PINNING (`card_conSeg_pin_any_le`)**:
    For ANY `m ∈ [M_aux - 4, M_stk]` and ANY `S ⊆ Fin m` (even empty or boundary-only!),
    bounds the realized segment count by `C_w^m * n^{+0.005 ε₀} * (((n² ln n)^m / n²) / n^|S|) * ∏ w`! -/
theorem card_conSeg_pin_any_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    {m : ℕ} (hmLo : certScheduleBaseActual.Maux - 4 ≤ m) (hmHi : m ≤ certScheduleBaseActual.Mstk)
    {a b : Fin n × Fin n} (hab : a ≠ b) (ha : a ∉ st.placed) (hb : b ∉ st.placed)
    (P_old S : Finset (Fin m))
    (reg : Fin (2 * m + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (hLive : ∀ i ∈ segFreeSlots S, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg i)))
    (ψ : Fin m → Fin n × Fin n) :
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    (((geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ m a b reg).filter fun f =>
        (∀ i ∈ segFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧
        (∀ j ∈ S, f (midSlot j) = ψ j)).card : ℝ) ≤
      (C_w ^ m) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
        ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
        ∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i := by
  intro hn C_w
  let p := certScheduleBaseActual
  have _hpLblk : p.Lblk = certScheduleBaseActual.Lblk := rfl
  have _hpMstk : p.Mstk = certScheduleBaseActual.Mstk := rfl
  have _hpKpin : p.Kpin = certScheduleBaseActual.Kpin := rfl
  have _hpMaux : p.Maux = certScheduleBaseActual.Maux := rfl
  have _hpMaux60 : 60 ≤ p.Maux := p.Maux_ge_60
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hm4 : 4 ≤ m := by have := p.Maux_ge_60; omega
  by_cases hBig : p.Kpin ≤ S.card
  · have hM := card_conSeg_pin_many_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt
      hQSlLo hMomMicro hMomBdy hm4 hab ha P_old S hBig reg hLive ψ
    have hExp : (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) ≤ (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
    refine le_trans hM ?_
    have hNN : 0 ≤ ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
        ∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
    have hCw0 : 0 ≤ C_w ^ m := pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) m
    have hMul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hCw0) hNN
    linarith only [hMul]
  · push Not at hBig
    let pinsNat : Finset ℕ := S.image Fin.val
    have hPinsCard : pinsNat.card < p.Kpin := lt_of_le_of_lt Finset.card_image_le hBig
    obtain ⟨s, hsBound, hsFree⟩ := p.unpinned_window_exists_of_lt_Kpin hmLo pinsNat hPinsCard
    have hsDisj : ∀ j ∈ S, j.1 < s ∨ s + p.Lblk ≤ j.1 := fun j hj => by
      by_contra hIn; push Not at hIn
      exact hsFree j.1 hIn.1 hIn.2 (Finset.mem_image_of_mem Fin.val hj)
    have hSplit := card_conSeg_pin_split_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
      hPreExt hQSlLo hMomMicro hMomBdy hmHi hab ha hb P_old S reg hLive ψ hsBound hsDisj
      ∅ ⟨Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
      ∅ ⟨Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
    simpa only [Finset.card_empty, add_zero, pow_zero, mul_one] using hSplit

/-- **INTERIOR-PIN SEGMENT PINNING (`card_conSeg_pin_interior_le`, Lemma 6.1(iv))**:
    Whenever `S ⊆ Fin m` (`m ∈ [M_aux - 4, M_stk]`) contains AT LEAST ONE interior pin
    `j* ∈ {1, ..., m - 2}`, saves **`n^{-0.95 ε₀}`** over `(★)`! -/
theorem card_conSeg_pin_interior_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    {m : ℕ} (hmLo : certScheduleBaseActual.Maux - 4 ≤ m) (hmHi : m ≤ certScheduleBaseActual.Mstk)
    {a b : Fin n × Fin n} (hab : a ≠ b) (ha : a ∉ st.placed) (hb : b ∉ st.placed)
    (P_old S : Finset (Fin m))
    (hInt : ∃ jStar ∈ S, 1 ≤ jStar.1 ∧ jStar.1 + 1 < m)
    (reg : Fin (2 * m + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (hLive : ∀ i ∈ segFreeSlots S, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg i)))
    (ψ : Fin m → Fin n × Fin n) :
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    (((geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ m a b reg).filter fun f =>
        (∀ i ∈ segFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧
        (∀ j ∈ S, f (midSlot j) = ψ j)).card : ℝ) ≤
      (C_w ^ m) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
        ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
        ∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old reg i := by
  intro hn C_w
  let p := certScheduleBaseActual
  have _hpLblk : p.Lblk = certScheduleBaseActual.Lblk := rfl
  have _hpMstk : p.Mstk = certScheduleBaseActual.Mstk := rfl
  have _hpKpin : p.Kpin = certScheduleBaseActual.Kpin := rfl
  have _hpMaux : p.Maux = certScheduleBaseActual.Maux := rfl
  have _hpMaux60 : 60 ≤ p.Maux := p.Maux_ge_60
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm4 : 4 ≤ m := by have := p.Maux_ge_60; omega
  by_cases hBig : p.Kpin ≤ S.card
  · exact card_conSeg_pin_many_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt
      hQSlLo hMomMicro hMomBdy hm4 hab ha P_old S hBig reg hLive ψ
  · push Not at hBig
    let pinsNat : Finset ℕ := S.image Fin.val
    obtain ⟨s, hsBound, hsFree⟩ := p.unpinned_window_exists_of_lt_Kpin hmLo pinsNat (lt_of_le_of_lt Finset.card_image_le hBig)
    have hsDisj : ∀ j ∈ S, j.1 < s ∨ s + p.Lblk ≤ j.1 := fun j hj => by
      by_contra hIn; push Not at hIn
      exact hsFree j.1 hIn.1 hIn.2 (Finset.mem_image_of_mem Fin.val hj)
    rcases hInt with ⟨jStar, hjStarS, hjGe1, hjLtM⟩
    have hPowEq : ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ^ 1 * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) =
        (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) := by
      rw [pow_one, ← Real.rpow_add hnPos]; congr 1; ring
    rcases hsDisj jStar hjStarS with hLeft | hRight
    · -- `1 ≤ jStar < s`: place `B_L = {jStar}`, `B_R = ∅`!
      let B_L : Finset (Fin s) := {⟨jStar.1, hLeft⟩}
      have hBL : IsTwoSepBlockAnchors (Finset.univ.filter fun j : Fin s => (⟨j.1, by omega⟩ : Fin m) ∈ S) B_L := by
        refine ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Finset.mem_singleton.mp hj]; exact hjStarS⟩,
          fun j hj => by rw [Finset.mem_singleton.mp hj]; exact hjGe1,
          fun j₁ hj₁ j₂ hj₂ hne => (hne ((Finset.mem_singleton.mp hj₁).trans (Finset.mem_singleton.mp hj₂).symm)).elim⟩
      have hSp := card_conSeg_pin_split_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
        hPreExt hQSlLo hMomMicro hMomBdy hmHi hab ha hb P_old S reg hLive ψ hsBound hsDisj
        B_L hBL ∅ ⟨Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
      have hC1 : B_L.card + (∅ : Finset (Fin (m - (s + p.Lblk)))).card = 1 := by simp [B_L]
      rw [hC1] at hSp
      calc _ ≤ _ := hSp
        _ = _ := by rw [mul_assoc (C_w ^ m), hPowEq]
    · -- `s + L_blk ≤ jStar ≤ m - 2`: place `B_L = ∅`, `B_R = {m - 1 - jStar}`!
      let jR : Fin (m - (s + p.Lblk)) := ⟨m - 1 - jStar.1, by omega⟩
      let B_R : Finset (Fin (m - (s + p.Lblk))) := {jR}
      have hBR : IsTwoSepBlockAnchors
          (Finset.univ.filter fun j : Fin (m - (s + p.Lblk)) => (⟨m - 1 - j.1, by omega⟩ : Fin m) ∈ S) B_R := by
        refine ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Finset.mem_singleton.mp hj]; convert hjStarS using 1; exact Fin.ext (by dsimp [jR]; omega)⟩,
          fun j hj => by rw [Finset.mem_singleton.mp hj]; dsimp [jR]; omega,
          fun j₁ hj₁ j₂ hj₂ hne => (hne ((Finset.mem_singleton.mp hj₁).trans (Finset.mem_singleton.mp hj₂).symm)).elim⟩
      have hSp := card_conSeg_pin_split_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
        hPreExt hQSlLo hMomMicro hMomBdy hmHi hab ha hb P_old S reg hLive ψ hsBound hsDisj
        ∅ ⟨Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
        B_R hBR
      have hC1 : (∅ : Finset (Fin s)).card + B_R.card = 1 := by simp [B_R]
      rw [hC1] at hSp
      calc _ ≤ _ := hSp
        _ = _ := by rw [mul_assoc (C_w ^ m), hPowEq]

/-- Replace the template of a `ConResIdx` while preserving its tier and endpoints. -/
def ConResIdx.withTemplate {n R0 M_dir m_micro D₀ M : ℕ} :
    (r : ConResIdx n R0 M_dir m_micro D₀ M) →
    Band3PathTemplateRes R0 M_dir m_micro D₀ r.pathLen →
    ConResIdx n R0 M_dir m_micro D₀ M
  | .tier0 v z _, T' => .tier0 v z T'
  | .tier1 L₁ z _, T' => .tier1 L₁ z T'
  | .tier2 L₁ L₂ _, T' => .tier2 L₁ L₂ T'

section

-- Keep the indices of dependent slot types reducible after splitting into tiers.
attribute [local implicit_reducible] ConResIdx.pathLen ConResIdx.withTemplate ConResIdx.template

private lemma mul_prod_union_image {α β : Type*} [DecidableEq α]
    (f : α → ℝ) (scale : ℝ) {s : Finset α} {t : Finset β} {embed : β → α}
    (hDisj : Disjoint s (t.image embed)) (hInj : Function.Injective embed) :
    scale * (∏ i ∈ s ∪ t.image embed, f i) =
      (scale * ∏ i ∈ s, f i) * ∏ j ∈ t, f (embed j) := by
  rw [Finset.prod_union hDisj, Finset.prod_image (fun _ _ _ _ h => hInj h), mul_assoc]

private lemma conResGeo_card_withTemplate {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M : ℕ)
    (r : ConResIdx n R0 M_dir m_micro D₀ M)
    (T' : Band3PathTemplateRes R0 M_dir m_micro D₀ r.pathLen)
    (hReg : T'.region = r.template.region) :
    (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (r.withTemplate T')).card =
    (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ r).card := by
  cases r with
  | tier0 v z T =>
    unfold conResGeo band3GeoRealizationsRes
    refine congrArg Finset.card (filter_eq_of_iff_any fun f _ => ?_)
    unfold IsBand3GeoPathRes
    dsimp only [ConResIdx.withTemplate, ConResIdx.template, ConResIdx.isPinnedSlot, conResBdyPred] at hReg ⊢
    rw [hReg] <;> exact Iff.rfl
  | tier1 L₁ z T =>
    unfold conResGeo band3GeoRealizationsRes
    refine congrArg Finset.card (filter_eq_of_iff_any fun f _ => ?_)
    unfold IsBand3GeoPathRes
    dsimp only [ConResIdx.withTemplate, ConResIdx.template, ConResIdx.isPinnedSlot, conResBdyPred] at hReg ⊢
    rw [hReg] <;> exact Iff.rfl
  | tier2 L₁ L₂ T =>
    unfold conResGeo band3GeoRealizationsRes
    refine congrArg Finset.card (filter_eq_of_iff_any fun f _ => ?_)
    unfold IsBand3GeoPathRes
    dsimp only [ConResIdx.withTemplate, ConResIdx.template, ConResIdx.isPinnedSlot, conResBdyPred] at hReg ⊢
    rw [hReg] <;> exact Iff.rfl

set_option maxHeartbeats 800000 in
/-- **PARENT `r_parent` BOUND AT `k₀ > 0` FOR `ConResIdx` (`con_parent_bound_at_k0`)**:
    Bounds `|{f ∈ conResGeo r | ∀ i, ¬ r.isPinnedSlot i → IsSlotActiveAt st P_old i (f i)}|` directly via
    `ConTierBoundAt` on the parent template (`P_new` flipped from placed to open, summed over
    the `2^{D * |P_new|}` Band-1 signatures on `P_new`)! -/
theorem con_parent_bound_at_k0 {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn : 0 < n) (hm : 0 < m_micro)
    {C_con : ℝ} (hCcon : 0 ≤ C_con)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hCon : ConTierBoundAt hn M_dir RB2 R_bdy m_micro D₀ M hm C_con k st)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin r.pathLen))
    (hSubP : ∀ j ∈ P_old, r.template.midPlaced j = true)
    (hLive : ∀ i : Fin (2 * r.pathLen + 1), ¬ r.isPinnedSlot i → ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) :
    let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
    let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true ∧ j ∉ P_old
    (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i : Fin (2 * r.pathLen + 1), ¬ r.isPinnedSlot i → IsSlotActiveAt st P_old i (f i)) ∧
        (∀ i ∈ r.freeOpenSlots, siteStateSig st (f i) = r.template.sig i)).card : ℝ) ≤
      (((2 : ℝ) ^ (D * P_new.card)) * C_con) *
        ((((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
        ((1 / (n : ℝ)) ^ P_old.card) *
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
        (∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot j))))) := by
  intro D P_new
  set F := (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i : Fin (2 * r.pathLen + 1), ¬ r.isPinnedSlot i → IsSlotActiveAt st P_old i (f i)) ∧
    (∀ i ∈ r.freeOpenSlots, siteStateSig st (f i) = r.template.sig i)
  let SigAssign := {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig certScheduleBaseActual.R0
  let mkTemplate : SigAssign → Band3PathTemplateRes certScheduleBaseActual.R0 M_dir m_micro D₀ r.pathLen := fun τ =>
    { midPlaced := fun j => decide (j ∈ P_old)
      region := r.template.region
      sig := fun i =>
        if h : ∃ j : {j : Fin r.pathLen // j ∈ P_new}, i = midSlot j.1 then τ (Classical.choose h)
        else r.template.sig i }
  let rParent : SigAssign → ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M := fun τ =>
    r.withTemplate (mkTemplate τ)
  have hMidInj : Function.Injective (midSlot (m := r.pathLen)) := fun j₁ j₂ h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hBoundAll : ∀ τ : SigAssign,
      conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (rParent τ) st ≤
      C_con * ((((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
        ((1 / (n : ℝ)) ^ P_old.card) *
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
        (∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot j))))) := fun τ => by
    have hGeoCard := conResGeo_card_withTemplate hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ M r (mkTemplate τ) rfl
    have hCore :
        conResVScale hn M_dir RB2 R_bdy hm D₀ (rParent τ) k =
        (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
        ((1 / (n : ℝ)) ^ P_old.card) *
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
        (∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot j)))) := by
      cases r with
      | tier0 v z T =>
        dsimp only [ConResIdx.pathLen] at *
        unfold conResVScale; dsimp only [rParent, ConResIdx.withTemplate, ConResIdx.template, ConResIdx.pathLen, conResGeoFloor] at hGeoCard ⊢
        have hPl : (mkTemplate τ).placedSlots = P_old.image (midSlot (m := M)) := by
          ext i; simp only [Band3PathTemplateRes.placedSlots, mem_filter_any, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hP; unfold Band3PathTemplateRes.isPlaced at hP; split_ifs at hP with hOdd
            have hi : i.1 < 2 * M + 1 := i.isLt
            exact ⟨⟨i.1 / 2, by omega⟩, by simpa [mkTemplate] using hP, Fin.ext (by dsimp [midSlot]; omega)⟩
          · rintro ⟨j, hj, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot]; simp [mkTemplate, hj]
        have hOp : (ConResIdx.tier0 v z (mkTemplate τ)).freeOpenSlots =
            (ConResIdx.tier0 v z T).freeOpenSlots ∪ P_new.image (midSlot (m := M)) := by
          ext i
          simp only [ConResIdx.freeOpenSlots, mem_filter_any, Finset.mem_union, Finset.mem_image]
          simp only [ConResIdx.template, Band3PathTemplateRes.openSlots, P_new, mem_filter_any,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hF, hNP⟩
            by_cases hPlR : T.isPlaced i = true
            · right; unfold Band3PathTemplateRes.isPlaced at hPlR hF; split_ifs at hPlR with hOdd
              rw [dif_pos hOdd] at hF
              exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, ⟨hPlR, by simpa [mkTemplate] using hF⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
            · left; exact ⟨Bool.eq_false_iff.mpr hPlR, hNP⟩
          · rintro (⟨hFR, hNP⟩ | ⟨j, ⟨hjT, hjNO⟩, rfl⟩)
            · refine ⟨?_, hNP⟩; unfold Band3PathTemplateRes.isPlaced at hFR ⊢; split_ifs at hFR ⊢ with hOdd
              · simp only [mkTemplate, decide_eq_false_iff_not]
                intro hIn
                exact Bool.noConfusion ((hSubP _ hIn).symm.trans hFR)
              · rfl
            · exact ⟨by rw [Band3PathTemplateRes.isPlaced_midSlot]; simp [mkTemplate, hjNO],
                by simp only [ConResIdx.isPinnedSlot, midSlot]; have := j.2; omega⟩
        have hDisjO : Disjoint (ConResIdx.tier0 v z T).freeOpenSlots (P_new.image (midSlot (m := M))) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2; rcases Finset.mem_image.mp hi2 with ⟨j, hj, rfl⟩
          have hF := (mem_filter_any.mp (mem_filter_any.mp hi1).1).2
          dsimp only [ConResIdx.template] at hF
          rw [Band3PathTemplateRes.isPlaced_midSlot] at hF
          dsimp only [P_new] at hj
          have hPlaced : T.midPlaced j = true := (mem_filter_any.mp hj).2.1
          exact Bool.noConfusion (hPlaced.symm.trans hF)
        rw [hGeoCard, hPl, hOp, Finset.prod_const, Finset.card_image_of_injective _ hMidInj]
        dsimp only [mkTemplate]
        exact mul_prod_union_image
          (fun i => concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i))) _ hDisjO hMidInj
      | tier1 L₁ z T =>
        dsimp only [ConResIdx.pathLen] at *
        unfold conResVScale; dsimp only [rParent, ConResIdx.withTemplate, ConResIdx.template, ConResIdx.pathLen, conResGeoFloor] at hGeoCard ⊢
        have hPl : (mkTemplate τ).placedSlots = P_old.image (midSlot (m := M - 1)) := by
          ext i; simp only [Band3PathTemplateRes.placedSlots, mem_filter_any, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hP; unfold Band3PathTemplateRes.isPlaced at hP; split_ifs at hP with hOdd
            have hi : i.1 < 2 * (M - 1) + 1 := i.isLt
            exact ⟨⟨i.1 / 2, by omega⟩, by simpa [mkTemplate] using hP, Fin.ext (by dsimp [midSlot]; omega)⟩
          · rintro ⟨j, hj, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot]; simp [mkTemplate, hj]
        have hOp : (ConResIdx.tier1 L₁ z (mkTemplate τ)).freeOpenSlots =
            (ConResIdx.tier1 L₁ z T).freeOpenSlots ∪ P_new.image (midSlot (m := M - 1)) := by
          ext i
          simp only [ConResIdx.freeOpenSlots, mem_filter_any, Finset.mem_union, Finset.mem_image]
          simp only [ConResIdx.template, Band3PathTemplateRes.openSlots, P_new, mem_filter_any,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hF, hNP⟩
            by_cases hPlR : T.isPlaced i = true
            · right; unfold Band3PathTemplateRes.isPlaced at hPlR hF; split_ifs at hPlR with hOdd
              rw [dif_pos hOdd] at hF
              exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, ⟨hPlR, by simpa [mkTemplate] using hF⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
            · left; exact ⟨Bool.eq_false_iff.mpr hPlR, hNP⟩
          · rintro (⟨hFR, hNP⟩ | ⟨j, ⟨hjT, hjNO⟩, rfl⟩)
            · refine ⟨?_, hNP⟩; unfold Band3PathTemplateRes.isPlaced at hFR ⊢; split_ifs at hFR ⊢ with hOdd
              · simp only [mkTemplate, decide_eq_false_iff_not]
                intro hIn
                exact Bool.noConfusion ((hSubP _ hIn).symm.trans hFR)
              · rfl
            · exact ⟨by rw [Band3PathTemplateRes.isPlaced_midSlot]; simp [mkTemplate, hjNO],
                by simp only [ConResIdx.isPinnedSlot, midSlot]; have := j.2; omega⟩
        have hDisjO : Disjoint (ConResIdx.tier1 L₁ z T).freeOpenSlots (P_new.image (midSlot (m := M - 1))) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2; rcases Finset.mem_image.mp hi2 with ⟨j, hj, rfl⟩
          have hF := (mem_filter_any.mp (mem_filter_any.mp hi1).1).2
          dsimp only [ConResIdx.template] at hF
          rw [Band3PathTemplateRes.isPlaced_midSlot] at hF
          dsimp only [P_new] at hj
          have hPlaced : T.midPlaced j = true := (mem_filter_any.mp hj).2.1
          exact Bool.noConfusion (hPlaced.symm.trans hF)
        rw [hGeoCard, hPl, hOp, Finset.prod_const, Finset.card_image_of_injective _ hMidInj]
        dsimp only [mkTemplate]
        exact mul_prod_union_image
          (fun i => concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i))) _ hDisjO hMidInj
      | tier2 L₁ L₂ T =>
        dsimp only [ConResIdx.pathLen] at *
        unfold conResVScale; dsimp only [rParent, ConResIdx.withTemplate, ConResIdx.template, ConResIdx.pathLen, conResGeoFloor] at hGeoCard ⊢
        have hPl : (mkTemplate τ).placedSlots = P_old.image (midSlot (m := M - 2)) := by
          ext i; simp only [Band3PathTemplateRes.placedSlots, mem_filter_any, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hP; unfold Band3PathTemplateRes.isPlaced at hP; split_ifs at hP with hOdd
            have hi : i.1 < 2 * (M - 2) + 1 := i.isLt
            exact ⟨⟨i.1 / 2, by omega⟩, by simpa [mkTemplate] using hP, Fin.ext (by dsimp [midSlot]; omega)⟩
          · rintro ⟨j, hj, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot]; simp [mkTemplate, hj]
        have hOp : (ConResIdx.tier2 L₁ L₂ (mkTemplate τ)).freeOpenSlots =
            (ConResIdx.tier2 L₁ L₂ T).freeOpenSlots ∪ P_new.image (midSlot (m := M - 2)) := by
          ext i
          simp only [ConResIdx.freeOpenSlots, mem_filter_any, Finset.mem_union, Finset.mem_image]
          simp only [ConResIdx.template, Band3PathTemplateRes.openSlots, P_new, mem_filter_any,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hF, hNP⟩
            by_cases hPlR : T.isPlaced i = true
            · right; unfold Band3PathTemplateRes.isPlaced at hPlR hF; split_ifs at hPlR with hOdd
              rw [dif_pos hOdd] at hF
              exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, ⟨hPlR, by simpa [mkTemplate] using hF⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
            · left; exact ⟨Bool.eq_false_iff.mpr hPlR, hNP⟩
          · rintro (⟨hFR, hNP⟩ | ⟨j, ⟨hjT, hjNO⟩, rfl⟩)
            · refine ⟨?_, hNP⟩; unfold Band3PathTemplateRes.isPlaced at hFR ⊢; split_ifs at hFR ⊢ with hOdd
              · simp only [mkTemplate, decide_eq_false_iff_not]
                intro hIn
                exact Bool.noConfusion ((hSubP _ hIn).symm.trans hFR)
              · rfl
            · exact ⟨by rw [Band3PathTemplateRes.isPlaced_midSlot]; simp [mkTemplate, hjNO], id⟩
        have hDisjO : Disjoint (ConResIdx.tier2 L₁ L₂ T).freeOpenSlots (P_new.image (midSlot (m := M - 2))) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2; rcases Finset.mem_image.mp hi2 with ⟨j, hj, rfl⟩
          have hF := (mem_filter_any.mp (mem_filter_any.mp hi1).1).2
          dsimp only [ConResIdx.template] at hF
          rw [Band3PathTemplateRes.isPlaced_midSlot] at hF
          dsimp only [P_new] at hj
          have hPlaced : T.midPlaced j = true := (mem_filter_any.mp hj).2.1
          exact Bool.noConfusion (hPlaced.symm.trans hF)
        rw [hGeoCard, hPl, hOp, Finset.prod_const, Finset.card_image_of_injective _ hMidInj]
        dsimp only [mkTemplate]
        exact mul_prod_union_image
          (fun i => concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i))) _ hDisjO hMidInj
    have hRes := hCon (rParent τ) (by
      cases r with
      | tier0 v z T =>
        dsimp only [rParent, ConResIdx.withTemplate]; intro i hi
        have hNP := (mem_filter_any.mp hi).2
        have hF := (mem_filter_any.mp (mem_filter_any.mp hi).1).2
        dsimp only [ConResIdx.template] at hF ⊢
        refine hLive i hNP ?_; rintro ⟨j, hj, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot] at hF; simp [mkTemplate, hj] at hF
      | tier1 L₁ z T =>
        dsimp only [rParent, ConResIdx.withTemplate]; intro i hi
        have hNP := (mem_filter_any.mp hi).2
        have hF := (mem_filter_any.mp (mem_filter_any.mp hi).1).2
        dsimp only [ConResIdx.template] at hF ⊢
        refine hLive i hNP ?_; rintro ⟨j, hj, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot] at hF; simp [mkTemplate, hj] at hF
      | tier2 L₁ L₂ T =>
        dsimp only [rParent, ConResIdx.withTemplate]; intro i hi
        have hNP := (mem_filter_any.mp hi).2
        have hF := (mem_filter_any.mp (mem_filter_any.mp hi).1).2
        dsimp only [ConResIdx.template] at hF ⊢
        refine hLive i hNP ?_; rintro ⟨j, hj, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot] at hF; simp [mkTemplate, hj] at hF)
      (by cases r <;> exact hBdyLive)
    rwa [hCore] at hRes
  -- Cover `F` by the union of `IsBand3StateValidRes (rParent τ).template` over `τ : SigAssign`:
  have hCover : (F.card : ℝ) ≤ ∑ τ : SigAssign, conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (rParent τ) st := by
    cases r with
    | tier0 v z T =>
      dsimp only [ConResIdx.pathLen] at *
      have hRawEq : ∀ τ : SigAssign,
          conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (rParent τ) st =
          (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 v z T)).filter
            (IsBand3StateValidRes (mkTemplate τ) (ConResIdx.tier0 v z T).isPinnedSlot st)).card : ℝ) := fun τ => by
        unfold conResRawCount band3PathCountRes; dsimp only [rParent, ConResIdx.withTemplate, ConResIdx.template]
        have hGeoEqF : band3GeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ (mkTemplate τ)
            (ConResIdx.tier0 v z (mkTemplate τ)).isPinnedSlot (conResBdyPred RB2 R_bdy (ConResIdx.tier0 v z (mkTemplate τ))) =
            conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 v z T) := by
          unfold conResGeo band3GeoRealizationsRes
          exact filter_eq_of_iff_any fun f _ => by unfold IsBand3GeoPathRes; rfl
        rw [hGeoEqF, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      simp_rw [hRawEq]
      have hSub : F ⊆ Finset.univ.biUnion fun τ : SigAssign =>
          (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 v z T)).filter
            (IsBand3StateValidRes (mkTemplate τ) (ConResIdx.tier0 v z T).isPinnedSlot st) := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfSig⟩
        let τ₀ : SigAssign := fun j => siteStateSig st (f (midSlot j.1))
        refine Finset.mem_biUnion.mpr ⟨τ₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hfG, ?_, ?_⟩⟩
        · intro i hNP hPl
          have hiOld : ∃ j ∈ P_old, i = midSlot j := by
            unfold Band3PathTemplateRes.isPlaced at hPl; split_ifs at hPl with hOdd
            exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, by simpa [mkTemplate] using hPl, Fin.ext (by dsimp [midSlot]; omega)⟩
          have hA := hfAct i hNP; unfold IsSlotActiveAt at hA; rwa [if_pos hiOld] at hA
        · intro i hNP hOp
          have hNotOld : ¬ (∃ j ∈ P_old, i = midSlot j) := by
            rintro ⟨j, hj, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot] at hOp; simp [mkTemplate, hj] at hOp
          have hA := hfAct i hNP; unfold IsSlotActiveAt at hA; rw [if_neg hNotOld] at hA
          refine ⟨hA, ?_⟩
          dsimp only [mkTemplate]; split_ifs with hNew
          · dsimp only [τ₀]; rw [← Classical.choose_spec hNew]
          · refine hfSig i (mem_filter_any.mpr ⟨mem_filter_any.mpr ⟨Finset.mem_univ _, ?_⟩, hNP⟩)
            by_contra hNF; have hT := Bool.eq_true_of_not_eq_false hNF
            unfold Band3PathTemplateRes.isPlaced at hT; split_ifs at hT with hOdd
            have hi : i.1 < 2 * M + 1 := i.isLt
            let j0 : Fin M := ⟨i.1 / 2, by omega⟩
            exact hNew ⟨⟨j0, by dsimp only [P_new]; exact mem_filter_any.mpr ⟨Finset.mem_univ _, hT, fun hIn => hNotOld ⟨j0, hIn, Fin.ext (by dsimp [midSlot, j0]; omega)⟩⟩⟩,
              Fin.ext (by dsimp [midSlot, j0]; omega)⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    | tier1 L₁ z T =>
      dsimp only [ConResIdx.pathLen] at *
      have hRawEq : ∀ τ : SigAssign,
          conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (rParent τ) st =
          (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T)).filter
            (IsBand3StateValidRes (mkTemplate τ) (ConResIdx.tier1 L₁ z T).isPinnedSlot st)).card : ℝ) := fun τ => by
        unfold conResRawCount band3PathCountRes; dsimp only [rParent, ConResIdx.withTemplate, ConResIdx.template]
        have hGeoEqF : band3GeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ (mkTemplate τ)
            (ConResIdx.tier1 L₁ z (mkTemplate τ)).isPinnedSlot (conResBdyPred RB2 R_bdy (ConResIdx.tier1 L₁ z (mkTemplate τ))) =
            conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T) := by
          unfold conResGeo band3GeoRealizationsRes
          exact filter_eq_of_iff_any fun f _ => by unfold IsBand3GeoPathRes; rfl
        rw [hGeoEqF, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      simp_rw [hRawEq]
      have hSub : F ⊆ Finset.univ.biUnion fun τ : SigAssign =>
          (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T)).filter
            (IsBand3StateValidRes (mkTemplate τ) (ConResIdx.tier1 L₁ z T).isPinnedSlot st) := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfSig⟩
        let τ₀ : SigAssign := fun j => siteStateSig st (f (midSlot j.1))
        refine Finset.mem_biUnion.mpr ⟨τ₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hfG, ?_, ?_⟩⟩
        · intro i hNP hPl
          have hiOld : ∃ j ∈ P_old, i = midSlot j := by
            unfold Band3PathTemplateRes.isPlaced at hPl; split_ifs at hPl with hOdd
            exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, by simpa [mkTemplate] using hPl, Fin.ext (by dsimp [midSlot]; omega)⟩
          have hA := hfAct i hNP; unfold IsSlotActiveAt at hA; rwa [if_pos hiOld] at hA
        · intro i hNP hOp
          have hNotOld : ¬ (∃ j ∈ P_old, i = midSlot j) := by
            rintro ⟨j, hj, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot] at hOp; simp [mkTemplate, hj] at hOp
          have hA := hfAct i hNP; unfold IsSlotActiveAt at hA; rw [if_neg hNotOld] at hA
          refine ⟨hA, ?_⟩
          dsimp only [mkTemplate]; split_ifs with hNew
          · dsimp only [τ₀]; rw [← Classical.choose_spec hNew]
          · refine hfSig i (mem_filter_any.mpr ⟨mem_filter_any.mpr ⟨Finset.mem_univ _, ?_⟩, hNP⟩)
            by_contra hNF; have hT := Bool.eq_true_of_not_eq_false hNF
            unfold Band3PathTemplateRes.isPlaced at hT; split_ifs at hT with hOdd
            have hi : i.1 < 2 * (M - 1) + 1 := i.isLt
            let j0 : Fin (M - 1) := ⟨i.1 / 2, by omega⟩
            exact hNew ⟨⟨j0, by dsimp only [P_new]; exact mem_filter_any.mpr ⟨Finset.mem_univ _, hT, fun hIn => hNotOld ⟨j0, hIn, Fin.ext (by dsimp [midSlot, j0]; omega)⟩⟩⟩,
              Fin.ext (by dsimp [midSlot, j0]; omega)⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    | tier2 L₁ L₂ T =>
      dsimp only [ConResIdx.pathLen] at *
      have hRawEq : ∀ τ : SigAssign,
          conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (rParent τ) st =
          (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T)).filter
            (IsBand3StateValidRes (mkTemplate τ) (ConResIdx.tier2 L₁ L₂ T).isPinnedSlot st)).card : ℝ) := fun τ => by
        unfold conResRawCount band3PathCountRes; dsimp only [rParent, ConResIdx.withTemplate, ConResIdx.template]
        have hGeoEqF : band3GeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ (mkTemplate τ)
            (ConResIdx.tier2 L₁ L₂ (mkTemplate τ)).isPinnedSlot (conResBdyPred RB2 R_bdy (ConResIdx.tier2 L₁ L₂ (mkTemplate τ))) =
            conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T) := by
          unfold conResGeo band3GeoRealizationsRes
          exact filter_eq_of_iff_any fun f _ => by unfold IsBand3GeoPathRes; rfl
        rw [hGeoEqF, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      simp_rw [hRawEq]
      have hSub : F ⊆ Finset.univ.biUnion fun τ : SigAssign =>
          (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T)).filter
            (IsBand3StateValidRes (mkTemplate τ) (ConResIdx.tier2 L₁ L₂ T).isPinnedSlot st) := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfSig⟩
        let τ₀ : SigAssign := fun j => siteStateSig st (f (midSlot j.1))
        refine Finset.mem_biUnion.mpr ⟨τ₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hfG, ?_, ?_⟩⟩
        · intro i hNP hPl
          have hiOld : ∃ j ∈ P_old, i = midSlot j := by
            unfold Band3PathTemplateRes.isPlaced at hPl; split_ifs at hPl with hOdd
            exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, by simpa [mkTemplate] using hPl, Fin.ext (by dsimp [midSlot]; omega)⟩
          have hA := hfAct i hNP; unfold IsSlotActiveAt at hA; rwa [if_pos hiOld] at hA
        · intro i hNP hOp
          have hNotOld : ¬ (∃ j ∈ P_old, i = midSlot j) := by
            rintro ⟨j, hj, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot] at hOp; simp [mkTemplate, hj] at hOp
          have hA := hfAct i hNP; unfold IsSlotActiveAt at hA; rw [if_neg hNotOld] at hA
          refine ⟨hA, ?_⟩
          dsimp only [mkTemplate]; split_ifs with hNew
          · dsimp only [τ₀]; rw [← Classical.choose_spec hNew]
          · refine hfSig i (mem_filter_any.mpr ⟨mem_filter_any.mpr ⟨Finset.mem_univ _, ?_⟩, hNP⟩)
            by_contra hNF; have hT := Bool.eq_true_of_not_eq_false hNF
            unfold Band3PathTemplateRes.isPlaced at hT; split_ifs at hT with hOdd
            have hi : i.1 < 2 * (M - 2) + 1 := i.isLt
            let j0 : Fin (M - 2) := ⟨i.1 / 2, by omega⟩
            exact hNew ⟨⟨j0, by dsimp only [P_new]; exact mem_filter_any.mpr ⟨Finset.mem_univ _, hT, fun hIn => hNotOld ⟨j0, hIn, Fin.ext (by dsimp [midSlot, j0]; omega)⟩⟩⟩,
              Fin.ext (by dsimp [midSlot, j0]; omega)⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
  have hCardSig : (Fintype.card SigAssign : ℝ) = (2 : ℝ) ^ (D * P_new.card) := by
    have hNat : Fintype.card SigAssign = (2 ^ D) ^ P_new.card := by
      dsimp only [SigAssign, Band1StateSig, D]
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe P_new]
    rw [hNat, ← pow_mul]; push_cast; rfl
  calc (F.card : ℝ)
      ≤ ∑ _τ : SigAssign, C_con * ((((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
          ((1 / (n : ℝ)) ^ P_old.card) *
          (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
          (∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot j))))) :=
        le_trans hCover (Finset.sum_le_sum fun τ _ => hBoundAll τ)
    _ = (Fintype.card SigAssign : ℝ) * (C_con * _) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (((2 : ℝ) ^ (D * P_new.card)) * C_con) * _ := by rw [hCardSig]; ring


/-! ### 3B. Master 3-Tier Dynamic Midpoint-Pinning (`card_conBase_pin_le`) & Dynamic Band-1 Line Pinning -/

lemma mem_primLinePts_of_collinear_two {n : ℕ} {u v a b c : Fin n × Fin n}
    (hab : a ≠ b)
    (ha : a ∈ primLinePts u v) (hb : b ∈ primLinePts u v)
    (hCol : Collinear (Process.toZ a) (Process.toZ b) (Process.toZ c)) :
    c ∈ primLinePts u v := by
  have haC : Collinear (Process.toZ u) (Process.toZ v) (Process.toZ a) := (Finset.mem_filter.mp ha).2
  have hbC : Collinear (Process.toZ u) (Process.toZ v) (Process.toZ b) := (Finset.mem_filter.mp hb).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
  unfold Collinear at haC hbC hCol ⊢
  set X : ℤ := (Process.toZ v).1 - (Process.toZ u).1
  set Y : ℤ := (Process.toZ v).2 - (Process.toZ u).2
  set P : ℤ := (Process.toZ b).1 - (Process.toZ a).1
  set Q : ℤ := (Process.toZ b).2 - (Process.toZ a).2
  set R : ℤ := (Process.toZ c).1 - (Process.toZ a).1
  set S : ℤ := (Process.toZ c).2 - (Process.toZ a).2
  have hDetA : X * ((Process.toZ a).2 - (Process.toZ u).2) - Y * ((Process.toZ a).1 - (Process.toZ u).1) = 0 :=
    sub_eq_zero.mpr haC
  have hDetB : X * ((Process.toZ b).2 - (Process.toZ u).2) - Y * ((Process.toZ b).1 - (Process.toZ u).1) = 0 :=
    sub_eq_zero.mpr hbC
  have hPS : P * S - Q * R = 0 := sub_eq_zero.mpr hCol
  have hXQ : X * Q - Y * P = 0 := by
    have hId : X * Q - Y * P =
        (X * ((Process.toZ b).2 - (Process.toZ u).2) - Y * ((Process.toZ b).1 - (Process.toZ u).1)) -
        (X * ((Process.toZ a).2 - (Process.toZ u).2) - Y * ((Process.toZ a).1 - (Process.toZ u).1)) := by
      dsimp only [P, Q]; ring
    rw [hId, hDetB, hDetA]; ring
  have hPQ : P ≠ 0 ∨ Q ≠ 0 := by
    by_contra h0; push Not at h0
    apply hab
    exact Prod.ext (Fin.ext (by dsimp [P] at h0; unfold Process.toZ at h0; omega))
      (Fin.ext (by dsimp [Q] at h0; unfold Process.toZ at h0; omega))
  have hXS : X * S - Y * R = 0 := by
    rcases hPQ with hP | hQ
    · have hMul : P * (X * S - Y * R) = 0 := by
        have hId : P * (X * S - Y * R) = X * (P * S - Q * R) + R * (X * Q - Y * P) := by ring
        rw [hId, hPS, hXQ]; ring
      exact (mul_eq_zero.mp hMul).resolve_left hP
    · have hMul : Q * (X * S - Y * R) = 0 := by
        have hId : Q * (X * S - Y * R) = Y * (P * S - Q * R) + S * (X * Q - Y * P) := by ring
        rw [hId, hPS, hXQ]; ring
      exact (mul_eq_zero.mp hMul).resolve_left hQ
  have hFin : X * ((Process.toZ c).2 - (Process.toZ u).2) - Y * ((Process.toZ c).1 - (Process.toZ u).1) = 0 := by
    have hId : X * ((Process.toZ c).2 - (Process.toZ u).2) - Y * ((Process.toZ c).1 - (Process.toZ u).1) =
        (X * S - Y * R) + (X * ((Process.toZ a).2 - (Process.toZ u).2) - Y * ((Process.toZ a).1 - (Process.toZ u).1)) := by
      dsimp only [R, S]; ring
    rw [hId, hXS, hDetA]; ring
  exact sub_eq_zero.mp hFin

lemma bdyLineHeight_eq_of_collinear_ne {n : ℕ} {a b c : Fin n × Fin n}
    (hab : a ≠ b) (hac : a ≠ c)
    (hCol : Collinear (Process.toZ a) (Process.toZ b) (Process.toZ c)) :
    bdyLineHeight (a, b) = bdyLineHeight (a, c) := by
  have hv1 : ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ)) ≠ (0, 0) := fun h => hab
    (Prod.ext (Fin.ext (by (try dsimp only); have := congrArg Prod.fst h; omega)) (Fin.ext (by (try dsimp only); have := congrArg Prod.snd h; omega)))
  have hv2 : ((c.1 : ℤ) - (a.1 : ℤ), (c.2 : ℤ) - (a.2 : ℤ)) ≠ (0, 0) := fun h => hac
    (Prod.ext (Fin.ext (by (try dsimp only); have := congrArg Prod.fst h; omega)) (Fin.ext (by (try dsimp only); have := congrArg Prod.snd h; omega)))
  have hDet : det2 ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ))
      ((c.1 : ℤ) - (a.1 : ℤ), (c.2 : ℤ) - (a.2 : ℤ)) = 0 :=
    (collinear_iff_det2_eq_zero _ _ _).mp hCol
  unfold bdyLineHeight Process.toZ
  exact primVec_rInf_eq_of_det2_zero hv1 hv2 hDet

lemma collinear_trans_12 {a b c d : ℤ × ℤ} (hab : a ≠ b)
    (h1 : Collinear a b c) (h2 : Collinear a b d) : Collinear a c d := by
  unfold Collinear at h1 h2 ⊢
  by_cases hx : b.1 - a.1 ≠ 0
  · have hMul : (b.1 - a.1) * ((c.1 - a.1) * (d.2 - a.2) - (c.2 - a.2) * (d.1 - a.1)) = 0 := by
      calc (b.1 - a.1) * ((c.1 - a.1) * (d.2 - a.2) - (c.2 - a.2) * (d.1 - a.1))
          = (c.1 - a.1) * ((b.1 - a.1) * (d.2 - a.2) - (b.2 - a.2) * (d.1 - a.1)) -
            (d.1 - a.1) * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) := by ring
        _ = (c.1 - a.1) * 0 - (d.1 - a.1) * 0 := by rw [h2, h1]; ring
        _ = 0 := by ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hx)
  · have hx0 : b.1 = a.1 := sub_eq_zero.mp (not_ne_iff.mp hx)
    have hy : b.2 - a.2 ≠ 0 := fun hy0 => hab (Prod.ext hx0.symm (sub_eq_zero.mp hy0).symm)
    have hc1 : c.1 - a.1 = 0 := by
      have : -(b.2 - a.2) * (c.1 - a.1) = 0 := by rw [hx0] at h1; linarith
      exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hy)
    have hd1 : d.1 - a.1 = 0 := by
      have : -(b.2 - a.2) * (d.1 - a.1) = 0 := by rw [hx0] at h2; linarith
      exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hy)
    rw [hc1, hd1]; ring

lemma bdyLineHeight_eq_of_two_on_primLinePts {n : ℕ} {u v a b : Fin n × Fin n}
    (huv : u ≠ v) (hab : a ≠ b)
    (ha : a ∈ primLinePts u v) (hb : b ∈ primLinePts u v) :
    bdyLineHeight (a, b) = bdyLineHeight (u, v) := by
  have hColA : Collinear (Process.toZ u) (Process.toZ v) (Process.toZ a) := (Finset.mem_filter.mp ha).2
  have hColB : Collinear (Process.toZ u) (Process.toZ v) (Process.toZ b) := (Finset.mem_filter.mp hb).2
  by_cases hau : a = u
  · subst hau; exact (bdyLineHeight_eq_of_collinear_ne huv hab hColB).symm
  · have h1 : bdyLineHeight (u, v) = bdyLineHeight (u, a) :=
      bdyLineHeight_eq_of_collinear_ne huv (Ne.symm hau) hColA
    have hColUAB : Collinear (Process.toZ a) (Process.toZ u) (Process.toZ b) := by
      have hT := collinear_trans_12 (fun h => huv (toZ_injective h)) hColA hColB
      unfold Collinear at hT ⊢; linarith
    have h2 : bdyLineHeight (a, u) = bdyLineHeight (a, b) :=
      bdyLineHeight_eq_of_collinear_ne hau hab hColUAB
    rw [← h2, bdyLineHeight_symm, ← h1]

lemma primVec_rInfVec_eq_of_collinear {n : ℕ} {a b c : Fin n × Fin n}
    (hab : a ≠ b) (hac : a ≠ c)
    (hCol : Collinear (Process.toZ a) (Process.toZ b) (Process.toZ c)) :
    rInfVec (primVec ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ))) =
      rInfVec (primVec ((c.1 : ℤ) - (a.1 : ℤ), (c.2 : ℤ) - (a.2 : ℤ))) :=
  bdyLineHeight_eq_of_collinear_ne hab hac hCol

lemma primVec_ne_zero {v : ℤ × ℤ} (hv : v ≠ (0, 0)) : primVec v ≠ (0, 0) := by
  intro h0
  have h := mul_primVec_eq v
  rw [h0] at h
  simp only [mul_zero] at h
  exact hv h.symm

lemma primVec_det2_self (v : ℤ × ℤ) : det2 (primVec v) v = 0 := by
  unfold det2
  have h := mul_primVec_eq v
  have h1 : (gcdVec v : ℤ) * (primVec v).1 = v.1 := congrArg Prod.fst h
  have h2 : (gcdVec v : ℤ) * (primVec v).2 = v.2 := congrArg Prod.snd h
  rw [← h1, ← h2]; ring

lemma primVec_rInf_le_rInf {v : ℤ × ℤ} (_hv : v ≠ (0, 0)) :
    rInfVec (primVec v) ≤ rInfVec v := by
  unfold rInfVec primVec; dsimp only
  rw [Int.natAbs_ediv_of_dvd (gcdVec_dvd_fst v), Int.natAbs_ediv_of_dvd (gcdVec_dvd_snd v), Int.natAbs_natCast]
  exact max_le_max (Nat.div_le_self _ _) (Nat.div_le_self _ _)

lemma one_le_tauMax_of_pos {m : ℕ} (hm : 1 ≤ m) : (1 : ℝ) ≤ (tauMax m : ℝ) := by
  have h1 : 1 ≤ (1 : ℕ).divisors.card := by simp
  exact_mod_cast le_trans h1 (divisors_card_le_tauMax (by omega) hm)

/-- Helper: `conResVScale` rewritten as `(|conResGeo| + conResGeoFloor) * ∏_{i : ¬ isPinnedSlot i} slotWtAt`. -/
private lemma conResVScale_eq_prod_slotWtAt {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn : 0 < n) (hm : 0 < m_micro)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (P_old : Finset (Fin r.pathLen))
    (hMidPl : ∀ j : Fin r.pathLen, r.template.midPlaced j = decide (j ∈ P_old)) :
    conResVScale hn M_dir RB2 R_bdy hm D₀ r k =
      (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  unfold conResVScale
  rw [mul_assoc]; congr 1
  have hDisj : Disjoint r.template.placedSlots r.freeOpenSlots := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    have hT := (Finset.mem_filter.mp hi1).2
    have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hi2).1).2
    rw [hT] at hF; cases hF
  have hUnion : r.template.placedSlots ∪ r.freeOpenSlots = conFreeSlots r ∅ := by
    ext i
    simp only [Finset.mem_union, Band3PathTemplateRes.placedSlots, ConResIdx.freeOpenSlots,
      Band3PathTemplateRes.openSlots, conFreeSlots, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
    constructor
    · rintro (hPl | ⟨_, hNP⟩)
      · cases r with
        | tier0 _ _ T =>
          rintro (h0 | hL)
          · exact T.placedSlots_val_ne_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩) h0
          · exact T.placedSlots_val_ne_last (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩) hL
        | tier1 _ _ T =>
          intro hL; exact T.placedSlots_val_ne_last (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩) hL
        | tier2 _ _ _ => exact False.elim
      · exact hNP
    · intro hNP
      cases h : r.template.isPlaced i
      · exact Or.inr ⟨rfl, hNP⟩
      · exact Or.inl rfl
  rw [← hUnion, Finset.prod_union hDisj]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hT : r.template.isPlaced i = true := (Finset.mem_filter.mp hi).2
    have hEx : ∃ j ∈ P_old, i = midSlot j := by
      unfold Band3PathTemplateRes.isPlaced at hT; split_ifs at hT with hOdd
      let j0 : Fin r.pathLen := ⟨i.1 / 2, by have := i.2; omega⟩
      have hj0 : j0 ∈ P_old := by have := hMidPl j0; rw [this] at hT; exact of_decide_eq_true hT
      exact ⟨j0, hj0, Fin.ext (by dsimp [midSlot, j0]; omega)⟩
    unfold slotWtAt; rw [if_pos hEx]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hF : r.template.isPlaced i = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have hNotEx : ¬ (∃ j ∈ P_old, i = midSlot j) := by
      rintro ⟨j, hj, rfl⟩
      rw [Band3PathTemplateRes.isPlaced_midSlot, hMidPl j] at hF
      simp [hj] at hF
    unfold slotWtAt; rw [if_neg hNotEx]

set_option maxHeartbeats 800000 in
/-- Helper: bound `|{f ∈ conResGeo r | ∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)}|`
    directly via `ConTierBoundAt` (summing over all Band-1 signatures on `freeOpenSlots`),
    yielding `≤ 2^{D * (2*M + 1)} * C_con * (600 * 24^M + 1) * conResGeoFloor r * ∏ slotWtAt`! -/
theorem card_conRes_unpinned_active_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2Le : RB2 ≤ n) (hm : 0 < m_micro) (hM5 : 5 ≤ M)
    {C_con : ℝ} (hCcon : 0 ≤ C_con)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hCon : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con k st)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin r.pathLen))
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) :
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
    (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        ∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)).card : ℝ) ≤
      ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1)) *
        conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn D
  let p := certScheduleBaseActual
  have _hpLblk : p.Lblk = certScheduleBaseActual.Lblk := rfl
  have _hpMstk : p.Mstk = certScheduleBaseActual.Mstk := rfl
  have _hpKpin : p.Kpin = certScheduleBaseActual.Kpin := rfl
  have _hpMaux : p.Maux = certScheduleBaseActual.Maux := rfl
  have _hpMaux60 : 60 ≤ p.Maux := p.Maux_ge_60
  set F := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    ∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)
  let SigAssign := Fin (2 * r.pathLen + 1) → Band1StateSig p.R0
  let mkT : SigAssign → Band3PathTemplateRes p.R0 M_dir m_micro D₀ r.pathLen := fun τ =>
    { midPlaced := fun j => decide (j ∈ P_old)
      region := r.template.region
      sig := τ }
  let rSig : SigAssign → ConResIdx n p.R0 M_dir m_micro D₀ M := fun τ =>
    r.withTemplate (mkT τ)
  have hCardSig : (Fintype.card SigAssign : ℝ) ≤ (2 : ℝ) ^ (D * (2 * M + 1)) := by
    have hNat : Fintype.card SigAssign = (2 ^ D) ^ (2 * r.pathLen + 1) := by
      dsimp only [SigAssign, Band1StateSig, D]
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hPathLe : r.pathLen ≤ M := by cases r <;> dsimp [ConResIdx.pathLen] <;> omega
    rw [hNat, ← pow_mul]; push_cast
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by omega))
  have hGeoCard := (card_conResGeo_bounds hn8 p.R0 M_dir RB2 R_bdy hRB2 hRB2Le hm D₀ M hM5 r).1
  have hFlNN : 0 ≤ conResGeoFloor r := by
    have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    cases r <;> unfold conResGeoFloor <;> positivity
  have hScaleLe : ∀ τ : SigAssign,
      conResVScale hn M_dir RB2 R_bdy hm D₀ (rSig τ) k ≤
      (600 * (24 : ℝ) ^ M + 1) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := fun τ => by
    have hV : conResVScale hn M_dir RB2 R_bdy hm D₀ (rSig τ) k =
        (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
          ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
      have hCard := conResGeo_card_withTemplate hn p.R0 M_dir RB2 R_bdy hm D₀ M r (mkT τ) rfl
      cases r with
      | tier0 v z T =>
        have h1 := conResVScale_eq_prod_slotWtAt (RB2 := RB2) (R_bdy := R_bdy) (k := k) hn hm (ConResIdx.tier0 v z (mkT τ)) P_old (fun _ => rfl)
        dsimp only [rSig, ConResIdx.withTemplate] at hCard ⊢; rw [h1, hCard]; rfl
      | tier1 L₁ z T =>
        have h1 := conResVScale_eq_prod_slotWtAt (RB2 := RB2) (R_bdy := R_bdy) (k := k) hn hm (ConResIdx.tier1 L₁ z (mkT τ)) P_old (fun _ => rfl)
        dsimp only [rSig, ConResIdx.withTemplate] at hCard ⊢; rw [h1, hCard]; rfl
      | tier2 L₁ L₂ T =>
        have h1 := conResVScale_eq_prod_slotWtAt (RB2 := RB2) (R_bdy := R_bdy) (k := k) hn hm (ConResIdx.tier2 L₁ L₂ (mkT τ)) P_old (fun _ => rfl)
        dsimp only [rSig, ConResIdx.withTemplate] at hCard ⊢; rw [h1, hCard]; rfl
    rw [hV]
    exact mul_le_mul_of_nonneg_right (by linarith only [hGeoCard])
      (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
  have hCover : (F.card : ℝ) ≤ ∑ τ : SigAssign, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (rSig τ) st := by
    have hStep : ∀ (hRaw : ∀ τ, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (rSig τ) st =
          (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter
            (IsBand3StateValidRes (mkT τ) r.isPinnedSlot st)).card : ℝ)),
        (F.card : ℝ) ≤ ∑ τ : SigAssign, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (rSig τ) st := by
      intro hRaw; simp_rw [hRaw]
      have hSub : F ⊆ Finset.univ.biUnion fun τ : SigAssign =>
          (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter
            (IsBand3StateValidRes (mkT τ) r.isPinnedSlot st) := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct⟩
        let τ₀ : SigAssign := fun i => siteStateSig st (f i)
        refine Finset.mem_biUnion.mpr ⟨τ₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hfG, ?_, ?_⟩⟩
        · intro i hNP hPl
          have hiFree : i ∈ conFreeSlots r ∅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNP, fun _ h => (Finset.notMem_empty _ h).elim⟩
          have hiOld : ∃ j ∈ P_old, i = midSlot j := by
            unfold Band3PathTemplateRes.isPlaced at hPl; split_ifs at hPl with hOdd
            exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, by simpa [mkT] using hPl, Fin.ext (by dsimp [midSlot]; omega)⟩
          have hA := hfAct i hiFree; unfold IsSlotActiveAt at hA; rwa [if_pos hiOld] at hA
        · intro i hNP hOp
          have hiFree : i ∈ conFreeSlots r ∅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNP, fun _ h => (Finset.notMem_empty _ h).elim⟩
          have hNotOld : ¬ (∃ j ∈ P_old, i = midSlot j) := by
            rintro ⟨j, hj, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot] at hOp; simp [mkT, hj] at hOp
          have hA := hfAct i hiFree; unfold IsSlotActiveAt at hA; rw [if_neg hNotOld] at hA
          exact ⟨hA, rfl⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    refine hStep fun τ => ?_
    cases r with
    | tier0 v z T =>
      unfold conResRawCount band3PathCountRes; dsimp only [rSig, ConResIdx.withTemplate, ConResIdx.template]
      have hGeoEqF : band3GeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ (mkT τ)
          (ConResIdx.tier0 v z (mkT τ)).isPinnedSlot (conResBdyPred RB2 R_bdy (ConResIdx.tier0 v z (mkT τ))) =
          conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 v z T) := by
        unfold conResGeo band3GeoRealizationsRes
        exact filter_eq_of_iff_any fun f _ => by unfold IsBand3GeoPathRes; rfl
      rw [hGeoEqF, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    | tier1 L₁ z T =>
      unfold conResRawCount band3PathCountRes; dsimp only [rSig, ConResIdx.withTemplate, ConResIdx.template]
      have hGeoEqF : band3GeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ (mkT τ)
          (ConResIdx.tier1 L₁ z (mkT τ)).isPinnedSlot (conResBdyPred RB2 R_bdy (ConResIdx.tier1 L₁ z (mkT τ))) =
          conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T) := by
        unfold conResGeo band3GeoRealizationsRes
        exact filter_eq_of_iff_any fun f _ => by unfold IsBand3GeoPathRes; rfl
      rw [hGeoEqF, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    | tier2 L₁ L₂ T =>
      unfold conResRawCount band3PathCountRes; dsimp only [rSig, ConResIdx.withTemplate, ConResIdx.template]
      have hGeoEqF : band3GeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ (mkT τ)
          (ConResIdx.tier2 L₁ L₂ (mkT τ)).isPinnedSlot (conResBdyPred RB2 R_bdy (ConResIdx.tier2 L₁ L₂ (mkT τ))) =
          conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T) := by
        unfold conResGeo band3GeoRealizationsRes
        exact filter_eq_of_iff_any fun f _ => by unfold IsBand3GeoPathRes; rfl
      rw [hGeoEqF, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  have hTerm : ∀ τ : SigAssign,
      conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (rSig τ) st ≤
        C_con * ((600 * (24 : ℝ) ^ M + 1) * conResGeoFloor r *
          ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i) := fun τ => by
    have hL : ∀ i ∈ (rSig τ).freeOpenSlots,
        paperRefinedCellIsLive p.R0 (band3RegionResCell ((rSig τ).template.region i)) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell ((rSig τ).template.region i)) := by
      cases r with
      | tier0 v z T =>
        dsimp only [rSig, ConResIdx.withTemplate]; intro i hi
        have hNP := (mem_filter_any.mp hi).2
        have hF := (mem_filter_any.mp (mem_filter_any.mp hi).1).2
        dsimp only [ConResIdx.template] at hF ⊢
        refine hLive i (mem_filter_any.mpr ⟨Finset.mem_univ _, hNP, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
        rintro ⟨j, hj, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot] at hF; simp [mkT, hj] at hF
      | tier1 L₁ z T =>
        dsimp only [rSig, ConResIdx.withTemplate]; intro i hi
        have hNP := (mem_filter_any.mp hi).2
        have hF := (mem_filter_any.mp (mem_filter_any.mp hi).1).2
        dsimp only [ConResIdx.template] at hF ⊢
        refine hLive i (mem_filter_any.mpr ⟨Finset.mem_univ _, hNP, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
        rintro ⟨j, hj, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot] at hF; simp [mkT, hj] at hF
      | tier2 L₁ L₂ T =>
        dsimp only [rSig, ConResIdx.withTemplate]; intro i hi
        have hNP := (mem_filter_any.mp hi).2
        have hF := (mem_filter_any.mp (mem_filter_any.mp hi).1).2
        dsimp only [ConResIdx.template] at hF ⊢
        refine hLive i (mem_filter_any.mpr ⟨Finset.mem_univ _, hNP, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
        rintro ⟨j, hj, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot] at hF; simp [mkT, hj] at hF
    have hC := hCon (rSig τ) hL (by cases r <;> exact hBdyLive)
    exact le_trans hC (mul_le_mul_of_nonneg_left (hScaleLe τ) hCcon)
  calc (F.card : ℝ)
      ≤ ∑ _τ : SigAssign, C_con * ((600 * (24 : ℝ) ^ M + 1) * conResGeoFloor r *
          ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i) :=
        le_trans hCover (Finset.sum_le_sum fun τ _ => hTerm τ)
    _ = (Fintype.card SigAssign : ℝ) * (C_con * ((600 * (24 : ℝ) ^ M + 1) * conResGeoFloor r *
          ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (D * (2 * M + 1)) * (C_con * ((600 * (24 : ℝ) ^ M + 1) * conResGeoFloor r *
          ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i)) :=
        mul_le_mul_of_nonneg_right hCardSig (mul_nonneg hCcon (mul_nonneg (mul_nonneg (by positivity) (by cases r <;> unfold conResGeoFloor <;> positivity))
          (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)))
    _ = _ := by ring

end

/-- Helper: `conResGeoFloor` rewrite in uniform `(n² ln n)^m / n²` form for all 3 tiers. -/
private lemma conResGeoFloor_eq_norm {n R0 M_dir m_micro D₀ M : ℕ} (hn : 0 < n) (hM4 : 4 ≤ M)
    (r : ConResIdx n R0 M_dir m_micro D₀ M) :
    conResGeoFloor r =
      (match r with
        | .tier0 _ _ _ => (1 : ℝ)
        | .tier1 L₁ _ _ => 2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)
        | .tier2 L₁ L₂ _ => 2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
      (500 * (tauMax (4 * n ^ 2) : ℝ) * ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.pathLen) / ((n : ℝ) ^ 2))) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hBase : ∀ m : ℕ, 2 ≤ m →
      500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
        (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (m - 2) =
      500 * (tauMax (4 * n ^ 2) : ℝ) * ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m) / ((n : ℝ) ^ 2)) := fun m hm => by
    have hPow : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m =
        ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (m - 2) := by
      rw [← pow_add, show 2 + (m - 2) = m by omega]
    rw [hPow, mul_pow]; field_simp [hnPos.ne'] <;> ring
  cases r with
  | tier0 v z T =>
    unfold conResGeoFloor; dsimp only [ConResIdx.pathLen]; rw [one_mul, hBase M (by omega)]
  | tier1 L₁ z T =>
    unfold conResGeoFloor; dsimp only [ConResIdx.pathLen]
    have h1 := hBase (M - 1) (by omega)
    rw [show M - 1 - 2 = M - 3 by omega] at h1
    calc (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) *
          (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 3)
        = (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
            (500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
              (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 3)) := by ring
      _ = _ := by rw [h1]
  | tier2 L₁ L₂ T =>
    unfold conResGeoFloor; dsimp only [ConResIdx.pathLen]
    have h2 := hBase (M - 2) (by omega)
    rw [show M - 2 - 2 = M - 4 by omega] at h2
    calc (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
          500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
          (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 4)
        = (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
            (500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
              (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 4)) := by ring
      _ = _ := by rw [h2]

set_option maxHeartbeats 2400000 in
private theorem card_conSeg_midpoint_cone_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ))
    (hSave75 : (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ))
    (hBdyHLe : ∀ L : Band3BdyLineIdx n, IsValidBdyLine RB2 R_bdy L →
      (bdyLineHeight L : ℝ) + 1 ≤ 2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0)) :
    let hn : 0 < n := by omega;
    ∀ (L : Band3BdyLineIdx n) (hVal : IsValidBdyLine RB2 R_bdy L)
      (m' : ℕ) (hm'Lo : certScheduleBaseActual.Maux - 3 ≤ m') (hm'Hi : m' ≤ certScheduleBaseActual.Mstk)
      (b : Fin n × Fin n) (hb : b ∉ st.placed)
      (P' S' : Finset (Fin m')) (h0S' : (⟨0, by have := certScheduleBaseActual.Maux_ge_60; omega⟩ : Fin m') ∈ S')
      (reg' : Fin (2 * m' + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
      (hLive' : ∀ i : Fin (2 * m' + 1), i.1 ≠ 2 * m' → (∀ j ∈ S', i ≠ midSlot j) →
        ¬ (∃ j ∈ P', i = midSlot j) →
        paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg' i)) ∧
        k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg' i)))
      (ψ' : Fin m' → Fin n × Fin n),
      let G := (Finset.univ : Finset (Fin (2 * m' + 1) → Fin n × Fin n)).filter fun f =>
        Function.Injective f ∧
        f (spineSlot (0 : Fin (m' + 1))) ∈ bdyLinePts L ∧
        f (spineSlot (Fin.last m')) = b ∧
        ¬ (f (spineSlot (0 : Fin (m' + 1))) ∈ bdyLinePts L ∧ f (spineSlot (⟨1, by have := certScheduleBaseActual.Maux_ge_60; omega⟩ : Fin (m' + 1))) ∈ bdyLinePts L) ∧
        (∀ i : Fin (2 * m' + 1), i.1 ≠ 2 * m' → f i ∈ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ (reg' i)) ∧
        (∀ j : Fin m', Collinear (Process.toZ (f (spineSlot j.castSucc))) (Process.toZ (f (midSlot j)))
            (Process.toZ (f (spineSlot j.succ))) ∧
          RB2 < bdyLineHeight (f (spineSlot j.castSucc), f (spineSlot j.succ))) ∧
        (∀ j₁ j₂ : Fin m', j₁ ≠ j₂ →
          ¬ Collinear (Process.toZ (f (spineSlot j₁.castSucc))) (Process.toZ (f (spineSlot j₁.succ)))
              (Process.toZ (f (spineSlot j₂.castSucc))) ∨
          ¬ Collinear (Process.toZ (f (spineSlot j₁.castSucc))) (Process.toZ (f (spineSlot j₁.succ)))
              (Process.toZ (f (spineSlot j₂.succ)))) ∧
        (∀ i : Fin (2 * m' + 1), i.1 ≠ 2 * m' → (∀ j ∈ S', i ≠ midSlot j) → IsSlotActiveAt st P' i (f i)) ∧
        (∀ j ∈ S', f (midSlot j) = ψ' j)
      (G.card : ℝ) ≤
        6 * ((max 64 C_stk1) ^ (m' - 1)) * (1 / (RB2 : ℝ)) *
          ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) *
          ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S'.card)) *
          ∏ i ∈ (Finset.univ : Finset (Fin (2 * m' + 1))).filter (fun i => i.1 ≠ 2 * m' ∧ ∀ j ∈ S', i ≠ midSlot j),
            slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
  intro hn
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  intro L hVal m' hm'Lo hm'Hi b hb P' S' h0S' reg' hLive' ψ' G
  have hm'4 : 4 ≤ m' := by have := certScheduleBaseActual.Maux_ge_60; omega
  by_cases hGEmp : G = ∅
  · rw [hGEmp, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
  obtain ⟨g₀, hg₀⟩ := Finset.nonempty_iff_ne_empty.mpr hGEmp
  set u₀ : Fin n × Fin n := ψ' ⟨0, by omega⟩
  have hNotColU0 : ¬ Collinear (Process.toZ L.1) (Process.toZ L.2) (Process.toZ u₀) := by
    intro hCol
    have hG0 := (Finset.mem_filter.mp hg₀).2
    have hz0L : g₀ (spineSlot (0 : Fin (m' + 1))) ∈ primLinePts L.1 L.2 := hG0.2.1
    have hu0L : u₀ ∈ primLinePts L.1 L.2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩
    have hPin0 : g₀ (midSlot (⟨0, by omega⟩ : Fin m')) = u₀ := hG0.2.2.2.2.2.2.2.2 ⟨0, by omega⟩ h0S'
    have hz0NeU0 : g₀ (spineSlot (0 : Fin (m' + 1))) ≠ u₀ := fun h => by
      have := congrArg Fin.val (hG0.1 (h.trans hPin0.symm)); dsimp [spineSlot, midSlot] at this; omega
    have hTrip0 := (hG0.2.2.2.2.2.1 ⟨0, by omega⟩).1
    rw [hPin0] at hTrip0
    have hz1L : g₀ (spineSlot (⟨1, by omega⟩ : Fin (m' + 1))) ∈ bdyLinePts L :=
      mem_primLinePts_of_collinear_two hz0NeU0 hz0L hu0L hTrip0
    exact hG0.2.2.2.1 ⟨hG0.2.1, hz1L⟩
  set c₀ := band3RegionResCell (reg' (spineSlot (0 : Fin (m' + 1))))
  set c₂ := band3RegionResCell (reg' (spineSlot (⟨1, by omega⟩ : Fin (m' + 1))))
  have hL0 := hLive' (spineSlot (0 : Fin (m' + 1))) (by dsimp [spineSlot]; omega)
    (fun j _ h => by have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega)
    (by rintro ⟨j, _, h⟩; have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega)
  have hL2 := hLive' (spineSlot (⟨1, by omega⟩ : Fin (m' + 1))) (by dsimp [spineSlot]; omega)
    (fun j _ h => by have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega)
    (by rintro ⟨j, _, h⟩; have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega)
  set Cone := preExtRealized (coneClosingFamily hn certScheduleBaseActual.R0 M_dir RB2 u₀ L.1 L.2 c₀ c₂) (fun _ => false) st
  have hConeBd : (Cone.card : ℝ) ≤
      6 * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) *
        ((n : ℝ) ^ 2 / ((bdyLineHeight L : ℝ) + 1)) *
        concreteQSlCell hn M_dir RB2 k c₀ * concreteQSlCell hn M_dir RB2 k c₂ :=
    le_trans (hPreExt.2.1 u₀ L.1 L.2 hVal.1 hNotColU0 (fun _ => false) c₀ c₂
      (band3RegionResCell_mem _) (band3RegionResCell_mem _) (fun _ => hL0) (fun _ => hL2))
      (coneBaseScale_bdy_div_normal_le (by omega) hRB2 L (hBdyHLe L hVal) c₀ c₂
        (hQSlLo c₀ hL0.1 hL0.2) (hQSlLo c₂ hL2.1 hL2.2))
  let ConeNe := Cone.filter fun pair => pair 1 ≠ b
  have hPart : (G.card : ℝ) ≤ ∑ pair ∈ ConeNe,
      ((G.filter fun f => f (spineSlot (0 : Fin (m' + 1))) = pair 0 ∧
        f (spineSlot (⟨1, by omega⟩ : Fin (m' + 1))) = pair 1).card : ℝ) := by
    have hSub : G ⊆ ConeNe.biUnion fun pair =>
        G.filter fun f => f (spineSlot (0 : Fin (m' + 1))) = pair 0 ∧
          f (spineSlot (⟨1, by omega⟩ : Fin (m' + 1))) = pair 1 := by
      intro f hf
      have hGf := (Finset.mem_filter.mp hf).2
      let pair : Fin 2 → Fin n × Fin n := fun i =>
        if i = 0 then f (spineSlot (0 : Fin (m' + 1))) else f (spineSlot (⟨1, by omega⟩ : Fin (m' + 1)))
      have hPin0 : f (midSlot (⟨0, by omega⟩ : Fin m')) = u₀ := hGf.2.2.2.2.2.2.2.2 ⟨0, by omega⟩ h0S'
      have hz0Ne1 : pair 0 ≠ pair 1 := fun h => by
        have := congrArg Fin.val (hGf.1 h); dsimp [spineSlot] at this; omega
      have hz0NeU : pair 0 ≠ u₀ := fun h => by
        have := congrArg Fin.val (hGf.1 (h.trans hPin0.symm)); dsimp [spineSlot, midSlot] at this; omega
      have hz1NeU : pair 1 ≠ u₀ := fun h => by
        have := congrArg Fin.val (hGf.1 (h.trans hPin0.symm)); dsimp [spineSlot, midSlot] at this; omega
      have hz1NeB : pair 1 ≠ b := fun h => by
        have := congrArg Fin.val (hGf.1 (h.trans hGf.2.2.1.symm)); dsimp [spineSlot] at this; omega
      have hTrip0 := hGf.2.2.2.2.2.1 ⟨0, by omega⟩
      rw [hPin0] at hTrip0
      have hColU : Collinear (Process.toZ u₀) (Process.toZ (pair 0)) (Process.toZ (pair 1)) :=
        collinear_swap12 hTrip0.1
      have hGtU : RB2 < rInfVec (primVec (((pair 0).1 : ℤ) - (u₀.1 : ℤ), ((pair 0).2 : ℤ) - (u₀.2 : ℤ))) := by
        have h1 : bdyLineHeight (pair 0, u₀) = bdyLineHeight (pair 0, pair 1) :=
          bdyLineHeight_eq_of_collinear_ne hz0NeU hz0Ne1 hTrip0.1
        rw [bdyLineHeight_symm] at h1
        change RB2 < bdyLineHeight (u₀, pair 0)
        rw [h1]
        exact hTrip0.2
      have h0Op : pair 0 ∈ st.openSet := by
        have hA := hGf.2.2.2.2.2.2.2.1 (spineSlot (0 : Fin (m' + 1))) (by dsimp [spineSlot]; omega)
          (fun j _ h => by have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega)
        exact (isSlotActiveAt_spineSlot st P' 0 _).mp hA
      have h1Op : pair 1 ∈ st.openSet := by
        have hA := hGf.2.2.2.2.2.2.2.1 (spineSlot (⟨1, by omega⟩ : Fin (m' + 1))) (by dsimp [spineSlot]; omega)
          (fun j _ h => by have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega)
        exact (isSlotActiveAt_spineSlot st P' ⟨1, by omega⟩ _).mp hA
      have hStatus :
          (∀ i : Fin 2, (false : Bool) = true → pair i ∈ st.placed) ∧
            (∀ i : Fin 2, (false : Bool) = false → pair i ∈ st.openSet) := by
        constructor
        · intro _ h
          cases h
        · intro i _
          fin_cases i <;> assumption
      refine Finset.mem_biUnion.mpr ⟨pair, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_, hz0NeU, hz1NeU, hGf.2.1,
         band3RegionResPts_subset_cell hn certScheduleBaseActual.R0 M_dir hm D₀ _ (hGf.2.2.2.2.1 (spineSlot 0) (by dsimp [spineSlot]; omega)),
         band3RegionResPts_subset_cell hn certScheduleBaseActual.R0 M_dir hm D₀ _ (hGf.2.2.2.2.1 (spineSlot ⟨1, by omega⟩) (by dsimp [spineSlot]; omega)),
          hColU, hGtU⟩, hStatus⟩, hz1NeB⟩,
        Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩
      intro i₁ i₂ hEq; fin_cases i₁ <;> fin_cases i₂ <;> simp [pair] at hEq ⊢
      · exact (hz0Ne1 hEq).elim
      · exact (hz0Ne1 hEq.symm).elim
    exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
  -- Tail segment of length `m' - 1`:
  let m1 := m' - 1
  let P_t : Finset (Fin m1) := Finset.univ.filter fun j => (⟨j.1 + 1, by have := j.2; omega⟩ : Fin m') ∈ P'
  let S_t : Finset (Fin m1) := Finset.univ.filter fun j => (⟨j.1 + 1, by have := j.2; omega⟩ : Fin m') ∈ S'
  let reg_t : Fin (2 * m1 + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀ := fun i => reg' ⟨i.1 + 2, by have := i.2; omega⟩
  let ψ_t : Fin m1 → Fin n × Fin n := fun j => ψ' ⟨j.1 + 1, by have := j.2; omega⟩
  have hCardS : S'.card = S_t.card + 1 := by
    have hEq : S' = insert ⟨0, by omega⟩ (S_t.image fun j => ⟨j.1 + 1, by have := j.2; omega⟩) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_image, S_t, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj; by_cases h0 : j.1 = 0
        · left; exact Fin.ext h0
        · right; exact ⟨⟨j.1 - 1, by have := j.2; omega⟩, by convert hj using 1; exact Fin.ext (by dsimp; omega),
            Fin.ext (by dsimp; omega)⟩
      · rintro (rfl | ⟨j', hj', rfl⟩); exact h0S'; exact hj'
    rw [hEq, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
  have hLiveT : ∀ i ∈ segFreeSlots S_t, ¬ (∃ j ∈ P_t, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg_t i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg_t i)) := by
    intro i hi hNP
    rcases Finset.mem_filter.mp hi with ⟨_, hi0, hiL, hiS⟩
    refine hLive' ⟨i.1 + 2, by have := i.2; omega⟩ (by dsimp only; have := i.2; omega) ?_ ?_
    · intro j hj hEq
      by_cases hj0 : j.1 = 0
      · have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
      · exact hiS ⟨j.1 - 1, by (try dsimp only); have := j.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩)
          (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
    · rintro ⟨j, hj, hEq⟩
      by_cases hj0 : j.1 = 0
      · have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
      · exact hNP ⟨⟨j.1 - 1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩,
          Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
  have hFib : ∀ pair ∈ ConeNe,
      ((G.filter fun f => f (spineSlot (0 : Fin (m' + 1))) = pair 0 ∧
        f (spineSlot (⟨1, by omega⟩ : Fin (m' + 1))) = pair 1).card : ℝ) ≤
      ((max 64 C_stk1) ^ m1) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
        ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S_t.card)) *
        ∏ i ∈ segFreeSlots S_t, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_t reg_t i := fun pair hpair => by
    have hpNe : pair 1 ≠ b := (Finset.mem_filter.mp hpair).2
    have hp1Op : pair 1 ∈ st.openSet := by
      have hSt := (Finset.mem_filter.mp (Finset.mem_filter.mp hpair).1).2.2 1 rfl
      simpa using hSt
    have hp1NP : pair 1 ∉ st.placed := Finset.disjoint_left.mp hDisj hp1Op
    let tailOf : (Fin (2 * m' + 1) → Fin n × Fin n) → (Fin (2 * m1 + 1) → Fin n × Fin n) :=
      fun f i => f ⟨i.1 + 2, by have := i.2; omega⟩
    have hInj : Set.InjOn tailOf ((G.filter fun f => f (spineSlot (0 : Fin (m' + 1))) = pair 0 ∧
        f (spineSlot (⟨1, by omega⟩ : Fin (m' + 1))) = pair 1) : Set _) := by
      intro f₁ hf₁ f₂ hf₂ hEq
      have h1 := Finset.mem_filter.mp hf₁; have h2 := Finset.mem_filter.mp hf₂
      have hPin1 : f₁ (midSlot (⟨0, by omega⟩ : Fin m')) = u₀ := (Finset.mem_filter.mp h1.1).2.2.2.2.2.2.2.2.2 ⟨0, by omega⟩ h0S'
      have hPin2 : f₂ (midSlot (⟨0, by omega⟩ : Fin m')) = u₀ := (Finset.mem_filter.mp h2.1).2.2.2.2.2.2.2.2.2 ⟨0, by omega⟩ h0S'
      funext i
      by_cases h0 : i.1 = 0
      · have : i = spineSlot (0 : Fin (m' + 1)) := Fin.ext (by simpa [spineSlot] using h0); rw [this, h1.2.1, h2.2.1]
      · by_cases h1i : i.1 = 1
        · have : i = midSlot (⟨0, by omega⟩ : Fin m') := Fin.ext (by simpa [midSlot] using h1i); rw [this, hPin1, hPin2]
        · have hT := congrFun hEq ⟨i.1 - 2, by have := i.2; omega⟩
          dsimp only [tailOf] at hT
          have hIdx : (⟨i.1 - 2 + 2, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = i := Fin.ext (by (try dsimp only); omega)
          rwa [hIdx] at hT
    have hSub : (G.filter fun f => f (spineSlot (0 : Fin (m' + 1))) = pair 0 ∧
          f (spineSlot (⟨1, by omega⟩ : Fin (m' + 1))) = pair 1).image tailOf ⊆
        (geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ m1 (pair 1) b reg_t).filter fun g =>
          (∀ i ∈ segFreeSlots S_t, IsSlotActiveAt st P_t i (g i)) ∧ (∀ j ∈ S_t, g (midSlot j) = ψ_t j) := by
      intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
      rcases Finset.mem_filter.mp hf with ⟨hfG, _, hfz1⟩
      have hGf := (Finset.mem_filter.mp hfG).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro i₁ i₂ hEq; have := congrArg Fin.val (hGf.1 hEq); dsimp at this; exact Fin.ext (by (try dsimp only); omega)
      · exact hfz1
      · convert hGf.2.2.1 using 2; exact Fin.ext (by dsimp [spineSlot]; omega)
      · intro i hi0 hiL; exact hGf.2.2.2.2.1 ⟨i.1 + 2, by have := i.2; omega⟩ (by dsimp only; have := i.2; omega)
      · intro j; exact hGf.2.2.2.2.2.1 ⟨j.1 + 1, by have := j.2; omega⟩
      · intro j₁ j₂ hne
        exact hGf.2.2.2.2.2.2.1 ⟨j₁.1 + 1, by have := j₁.2; omega⟩ ⟨j₂.1 + 1, by have := j₂.2; omega⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨_, hi0, hiL, hiS⟩
        have hA := hGf.2.2.2.2.2.2.2.1 ⟨i.1 + 2, by have := i.2; omega⟩ (by dsimp only; have := i.2; omega) (fun j hj hEq => by
          by_cases hj0 : j.1 = 0
          · have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
          · exact hiS ⟨j.1 - 1, by (try dsimp only); have := j.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩)
              (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)))
        have hIff : (∃ j ∈ P_t, i = midSlot j) ↔ (∃ j ∈ P', (⟨i.1 + 2, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + 1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
              Fin.ext (by dsimp [midSlot]; omega)⟩
          · rintro ⟨j, hj, hEq⟩
            have hj0 : j.1 ≠ 0 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
            exact ⟨⟨j.1 - 1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
        unfold IsSlotActiveAt at hA ⊢; dsimp only [tailOf]; simp only [hIff]; exact hA
      · intro j hj; exact hGf.2.2.2.2.2.2.2.2 ⟨j.1 + 1, by have := j.2; omega⟩ (Finset.mem_filter.mp hj).2
    have hCardLe : (G.filter fun f => f (spineSlot (0 : Fin (m' + 1))) = pair 0 ∧
          f (spineSlot (⟨1, by omega⟩ : Fin (m' + 1))) = pair 1).card ≤
        ((geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ m1 (pair 1) b reg_t).filter fun g =>
          (∀ i ∈ segFreeSlots S_t, IsSlotActiveAt st P_t i (g i)) ∧ (∀ j ∈ S_t, g (midSlot j) = ψ_t j)).card := by
      rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
    exact le_trans (by exact_mod_cast hCardLe) (card_conSeg_pin_any_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1
      hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy (by dsimp [m1]; omega) (by dsimp [m1]; omega)
      hpNe hp1NP hb P_t S_t reg_t hLiveT ψ_t)
  -- Product splitting: `q(0) * q(2) * ∏_{segFreeSlots S_t} slotWtAt = ∏_{all} slotWtAt`:
  have hProdEq : concreteQSlCell hn M_dir RB2 k c₀ * concreteQSlCell hn M_dir RB2 k c₂ *
      (∏ i ∈ segFreeSlots S_t, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_t reg_t i) =
      ∏ i ∈ (Finset.univ : Finset (Fin (2 * m' + 1))).filter (fun i => i.1 ≠ 2 * m' ∧ ∀ j ∈ S', i ≠ midSlot j),
        slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
    set Dom := (Finset.univ : Finset (Fin (2 * m' + 1))).filter (fun i => i.1 ≠ 2 * m' ∧ ∀ j ∈ S', i ≠ midSlot j)
    let fShift : Fin (2 * m1 + 1) → Fin (2 * m' + 1) := fun i => ⟨i.1 + 2, by have := i.2; omega⟩
    have hDomEq : Dom = insert (spineSlot (0 : Fin (m' + 1)))
        (insert (spineSlot (⟨1, by omega⟩ : Fin (m' + 1))) ((segFreeSlots S_t).image fShift)) := by
      ext i; simp only [Dom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image, segFreeSlots, fShift]
      constructor
      · rintro ⟨hiL, hiS⟩
        by_cases h0 : i.1 = 0
        · left; exact Fin.ext (by simpa [spineSlot] using h0)
        · have h1 : i.1 ≠ 1 := fun h => hiS ⟨0, by omega⟩ h0S' (Fin.ext (by simpa [midSlot] using h))
          by_cases h2 : i.1 = 2
          · right; left; exact Fin.ext (by simpa [spineSlot] using h2)
          · right; right
            refine ⟨⟨i.1 - 2, by (try dsimp only); have := i.2; omega⟩, ⟨by (try dsimp only); omega, by (try dsimp only); omega, fun j hj hEq =>
              hiS ⟨j.1 + 1, by have := j.2; omega⟩ (Finset.mem_filter.mp hj).2
                (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))⟩,
              Fin.ext (by (try dsimp only); omega)⟩
      · rintro (rfl | rfl | ⟨i', ⟨hi0, hiL, hiS⟩, rfl⟩)
        · exact ⟨by dsimp [spineSlot]; omega, fun j _ h => by have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega⟩
        · exact ⟨by dsimp [spineSlot]; omega, fun j _ h => by have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega⟩
        · refine ⟨by (try dsimp only); have := i'.2; omega, fun j hj hEq => ?_⟩
          by_cases hj0 : j.1 = 0
          · have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
          · exact hiS ⟨j.1 - 1, by (try dsimp only); have := j.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩)
              (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
    rw [hDomEq, Finset.prod_insert (by simp [spineSlot, fShift]),
        Finset.prod_insert (by simp [spineSlot, fShift, segFreeSlots]),
        Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fShift] at this; omega)),
        slotWtAt_spineSlot, slotWtAt_spineSlot, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hIff : (∃ j ∈ P_t, i = midSlot j) ↔ (∃ j ∈ P', fShift i = midSlot j) := by
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + 1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
          Fin.ext (by dsimp [fShift, midSlot]; omega)⟩
      · rintro ⟨j, hj, hEq⟩
        have hj0 : j.1 ≠ 0 := by have := congrArg Fin.val hEq; dsimp [fShift, midSlot] at this; omega
        exact ⟨⟨j.1 - 1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩,
          Fin.ext (by have := congrArg Fin.val hEq; dsimp [fShift, midSlot] at this ⊢; omega)⟩
    unfold slotWtAt; simp only [hIff, reg_t, fShift]
  have hCNLe : (ConeNe.card : ℝ) ≤ (Cone.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  have hPowM : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' =
      ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  calc (G.card : ℝ)
      ≤ (ConeNe.card : ℝ) * (((max 64 C_stk1) ^ m1) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
          ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S_t.card)) *
          ∏ i ∈ segFreeSlots S_t, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_t reg_t i) := by
        refine le_trans (le_trans hPart (Finset.sum_le_sum hFib)) ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (6 * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 / ((bdyLineHeight L : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k c₀ * concreteQSlCell hn M_dir RB2 k c₂) *
          (((max 64 C_stk1) ^ m1) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
          ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S_t.card)) *
          ∏ i ∈ segFreeSlots S_t, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_t reg_t i) :=
        mul_le_mul_of_nonneg_right (le_trans hCNLe hConeBd) (mul_nonneg (by positivity)
          (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
    _ = 6 * ((max 64 C_stk1) ^ m1) * (((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0))) *
          ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) *
          (((((n : ℝ) ^ 2 * 1) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1) / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S'.card)) *
          (concreteQSlCell hn M_dir RB2 k c₀ * concreteQSlCell hn M_dir RB2 k c₂ *
            ∏ i ∈ segFreeSlots S_t, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_t reg_t i) := by
        rw [hCardS, pow_succ]; field_simp [hnPos.ne'] <;> ring
    _ ≤ 6 * ((max 64 C_stk1) ^ m1) * (1 / (RB2 : ℝ)) * ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) *
          ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S'.card)) *
          ∏ i ∈ (Finset.univ : Finset (Fin (2 * m' + 1))).filter (fun i => i.1 ≠ 2 * m' ∧ ∀ j ∈ S', i ≠ midSlot j),
            slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
        rw [← hProdEq, hPowM]
        have hLogStep : (n : ℝ) ^ 2 * 1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 ≤
            (n : ℝ) ^ 2 * Real.log (n : ℝ) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogGe1 (by positivity)) (by positivity)
        have hRat : ((((n : ℝ) ^ 2 * 1) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1) / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S'.card) ≤
            (((n : ℝ) ^ 2 * Real.log (n : ℝ) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1) / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S'.card) :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hLogStep (by positivity)) (by positivity)
        have hP0 : 0 ≤ concreteQSlCell hn M_dir RB2 k c₀ * concreteQSlCell hn M_dir RB2 k c₂ *
            ∏ i ∈ segFreeSlots S_t, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_t reg_t i :=
          mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
        refine mul_le_mul_of_nonneg_right ?_ hP0
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSave75 (by positivity)) (by positivity))
          hRat (by positivity) (by positivity)

set_option maxHeartbeats 2400000 in
private theorem card_conSeg_midpoint_high_slope_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ))
    (hSaveRbdy : (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) / (R_bdy : ℝ) ≤ 2 / (RB2 : ℝ)) :
    let hn : 0 < n := by omega;
    ∀ (m' : ℕ) (hm'Lo : certScheduleBaseActual.Maux - 3 ≤ m') (hm'Hi : m' ≤ certScheduleBaseActual.Mstk)
      (a b : Fin n × Fin n) (hab : a ≠ b) (hb : b ∉ st.placed)
      (P' S' : Finset (Fin m')) (h0S' : (⟨0, by have := certScheduleBaseActual.Maux_ge_60; omega⟩ : Fin m') ∈ S')
      (reg' : Fin (2 * m' + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
      (hLive' : ∀ i ∈ segFreeSlots S', ¬ (∃ j ∈ P', i = midSlot j) →
        paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg' i)) ∧
        k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg' i)))
      (ψ' : Fin m' → Fin n × Fin n)
      (hHigh : R_bdy < bdyLineHeight (a, ψ' ⟨0, by have := certScheduleBaseActual.Maux_ge_60; omega⟩)),
      (((geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
          (∀ i ∈ segFreeSlots S', IsSlotActiveAt st P' i (f i)) ∧
          (∀ j ∈ S', f (midSlot j) = ψ' j)).card : ℝ) ≤
        192 * ((max 64 C_stk1) ^ (m' - 1)) * (1 / (RB2 : ℝ)) *
          ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S'.card)) *
          ∏ i ∈ segFreeSlots S', slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
  intro hn
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRPos : (0 : ℝ) < (R_bdy : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hRB2 hRB2LeR)
  intro m' hm'Lo hm'Hi a b _hab hb P' S' h0S' reg' hLive' ψ' hHigh
  have hm'4 : 4 ≤ m' := by have := certScheduleBaseActual.Maux_ge_60; omega
  set G := (geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
    (∀ i ∈ segFreeSlots S', IsSlotActiveAt st P' i (f i)) ∧ (∀ j ∈ S', f (midSlot j) = ψ' j)
  by_cases hGEmp : G = ∅
  · rw [hGEmp, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
  obtain ⟨g₀, hg₀⟩ := Finset.nonempty_iff_ne_empty.mpr hGEmp
  set u₀ := ψ' ⟨0, by omega⟩
  have hau0 : a ≠ u₀ := by
    have hG0 := Finset.mem_filter.mp hg₀
    have h0 := (Finset.mem_filter.mp hG0.1).2.2.1
    have h1 := hG0.2.2 ⟨0, by omega⟩ h0S'
    intro h; have := congrArg Fin.val ((Finset.mem_filter.mp hG0.1).2.1 (h0.trans (h.trans h1.symm)))
    dsimp [spineSlot, midSlot] at this; omega
  have hGtRB2 : RB2 < rInfVec (primVec ((u₀.1 : ℤ) - (a.1 : ℤ), (u₀.2 : ℤ) - (a.2 : ℤ))) :=
    lt_of_le_of_lt hRB2LeR hHigh
  have hMinR : min R_bdy (rInfVec (primVec ((u₀.1 : ℤ) - (a.1 : ℤ), (u₀.2 : ℤ) - (a.2 : ℤ)))) = R_bdy :=
    Nat.min_eq_left (le_of_lt hHigh)
  have h2Mem : (spineSlot (⟨1, by omega⟩ : Fin (m' + 1))) ∈ segFreeSlots S' :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [spineSlot]; omega, by dsimp [spineSlot]; omega,
      fun j _ h => by have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega⟩
  have hL2 := hLive' (spineSlot ⟨1, by omega⟩) h2Mem (by
    rintro ⟨j, _, h⟩; have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega)
  set Z1 := (st.openSet ∩ primLinePts a u₀ ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ (reg' (spineSlot ⟨1, by omega⟩))).filter (· ≠ b)
  have hZ1Bd : (Z1.card : ℝ) ≤ 96 * ((n : ℝ) / (R_bdy : ℝ)) *
      concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' (spineSlot ⟨1, by omega⟩))) := by
    have hB := (open_primLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
      hau0 hGtRB2 (reg' (spineSlot ⟨1, by omega⟩)) hL2.1 hL2.2).2
    rw [hMinR] at hB
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) hB
  have hPart : (G.card : ℝ) ≤ ∑ z₁ ∈ Z1, ((G.filter fun f => f (spineSlot ⟨1, by omega⟩) = z₁).card : ℝ) := by
    have hSub : G ⊆ Z1.biUnion fun z₁ => G.filter fun f => f (spineSlot ⟨1, by omega⟩) = z₁ := by
      intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfPin⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hfa, hfb, hReg, hTrip, _⟩
      have hPin0 : f (midSlot (⟨0, by omega⟩ : Fin m')) = u₀ := hfPin ⟨0, by omega⟩ h0S'
      have hT0 := (hTrip ⟨0, by omega⟩).1; have h0Eq : (⟨0, by omega⟩ : Fin m').castSucc = (0 : Fin (m' + 1)) := Fin.ext rfl; rw [h0Eq, hfa, hPin0] at hT0
      have hz1Op : f (spineSlot ⟨1, by omega⟩) ∈ st.openSet := (isSlotActiveAt_spineSlot st P' ⟨1, by omega⟩ _).mp (hfAct _ h2Mem)
      have hz1NeB : f (spineSlot ⟨1, by omega⟩) ≠ b := fun h => by
        have := congrArg Fin.val (hInj (h.trans hfb.symm)); dsimp [spineSlot] at this; omega
      refine Finset.mem_biUnion.mpr ⟨f (spineSlot ⟨1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hz1Op,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT0⟩⟩,
          hReg (spineSlot ⟨1, by omega⟩) (by dsimp [spineSlot]; omega) (by dsimp [spineSlot]; omega)⟩, hz1NeB⟩,
        Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
    exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
  let m1 := m' - 1
  let P_t : Finset (Fin m1) := Finset.univ.filter fun j => (⟨j.1 + 1, by have := j.2; omega⟩ : Fin m') ∈ P'
  let S_t : Finset (Fin m1) := Finset.univ.filter fun j => (⟨j.1 + 1, by have := j.2; omega⟩ : Fin m') ∈ S'
  let reg_t : Fin (2 * m1 + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀ := fun i => reg' ⟨i.1 + 2, by have := i.2; omega⟩
  let ψ_t : Fin m1 → Fin n × Fin n := fun j => ψ' ⟨j.1 + 1, by have := j.2; omega⟩
  have hCardS : S'.card = S_t.card + 1 := by
    have hEq : S' = insert ⟨0, by omega⟩ (S_t.image fun j => ⟨j.1 + 1, by have := j.2; omega⟩) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_image, S_t, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj; by_cases h0 : j.1 = 0
        · left; exact Fin.ext h0
        · right; exact ⟨⟨j.1 - 1, by have := j.2; omega⟩, by convert hj using 1; exact Fin.ext (by dsimp; omega),
            Fin.ext (by dsimp; omega)⟩
      · rintro (rfl | ⟨j', hj', rfl⟩); exact h0S'; exact hj'
    rw [hEq, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
  have hLiveT : ∀ i ∈ segFreeSlots S_t, ¬ (∃ j ∈ P_t, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg_t i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg_t i)) := by
    intro i hi hNP
    rcases Finset.mem_filter.mp hi with ⟨_, hi0, hiL, hiS⟩
    refine hLive' ⟨i.1 + 2, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by (try dsimp only); omega, by (try dsimp only); have := i.2; omega,
      fun j hj hEq => by
        by_cases hj0 : j.1 = 0
        · have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
        · exact hiS ⟨j.1 - 1, by (try dsimp only); have := j.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩)
            (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))⟩) ?_
    rintro ⟨j, hj, hEq⟩
    by_cases hj0 : j.1 = 0
    · have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
    · exact hNP ⟨⟨j.1 - 1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩,
        Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
  have hFib : ∀ z₁ ∈ Z1, ((G.filter fun f => f (spineSlot ⟨1, by omega⟩) = z₁).card : ℝ) ≤
      ((max 64 C_stk1) ^ m1) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
        ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S_t.card)) *
        ∏ i ∈ segFreeSlots S_t, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_t reg_t i := fun z₁ hz₁ => by
    have hz1Ne : z₁ ≠ b := (Finset.mem_filter.mp hz₁).2
    have hz1NP : z₁ ∉ st.placed :=
      Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hz₁).1).1).1
    let tailOf : (Fin (2 * m' + 1) → Fin n × Fin n) → (Fin (2 * m1 + 1) → Fin n × Fin n) :=
      fun f i => f ⟨i.1 + 2, by have := i.2; omega⟩
    have hInj : Set.InjOn tailOf ((G.filter fun f => f (spineSlot ⟨1, by omega⟩) = z₁) : Set _) := by
      intro f₁ hf₁ f₂ hf₂ hEq
      have h1 := Finset.mem_filter.mp hf₁; have h2 := Finset.mem_filter.mp hf₂
      have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).2.2.1
      have ha2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2.1).1).2.2.1
      have hp1 := (Finset.mem_filter.mp h1.1).2.2 ⟨0, by omega⟩ h0S'
      have hp2 := (Finset.mem_filter.mp h2.1).2.2 ⟨0, by omega⟩ h0S'
      funext i
      by_cases h0 : i.1 = 0
      · have : i = spineSlot (0 : Fin (m' + 1)) := Fin.ext (by simpa [spineSlot] using h0); rw [this, ha1, ha2]
      · by_cases h1i : i.1 = 1
        · have : i = midSlot (⟨0, by omega⟩ : Fin m') := Fin.ext (by simpa [midSlot] using h1i); rw [this, hp1, hp2]
        · have hT := congrFun hEq ⟨i.1 - 2, by have := i.2; omega⟩
          dsimp only [tailOf] at hT
          have hIdx : (⟨i.1 - 2 + 2, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = i := Fin.ext (by (try dsimp only); omega)
          rwa [hIdx] at hT
    have hSub : (G.filter fun f => f (spineSlot ⟨1, by omega⟩) = z₁).image tailOf ⊆
        (geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ m1 z₁ b reg_t).filter fun g =>
          (∀ i ∈ segFreeSlots S_t, IsSlotActiveAt st P_t i (g i)) ∧ (∀ j ∈ S_t, g (midSlot j) = ψ_t j) := by
      intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
      rcases Finset.mem_filter.mp hf with ⟨hfG, hfz1⟩
      rcases Finset.mem_filter.mp hfG with ⟨hfGeo, hfAct, hfPin⟩
      rcases (Finset.mem_filter.mp hfGeo).2 with ⟨hInjF, _, hfb, hReg, hTrip, hDist⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hfz1, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro i₁ i₂ hEq; have := congrArg Fin.val (hInjF hEq); dsimp at this; exact Fin.ext (by (try dsimp only); omega)
      · convert hfb using 2; exact Fin.ext (by dsimp [spineSlot]; omega)
      · intro i hi0 hiL; exact hReg ⟨i.1 + 2, by (try dsimp only); have := i.2; omega⟩ (by (try dsimp only); omega) (by (try dsimp only); have := i.2; omega)
      · intro j; exact hTrip ⟨j.1 + 1, by have := j.2; omega⟩
      · intro j₁ j₂ hne
        exact hDist ⟨j₁.1 + 1, by have := j₁.2; omega⟩ ⟨j₂.1 + 1, by have := j₂.2; omega⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨_, hi0, hiL, hiS⟩
        have hA := hfAct ⟨i.1 + 2, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by (try dsimp only); omega, by (try dsimp only); have := i.2; omega,
          fun j hj hEq => by
            by_cases hj0 : j.1 = 0
            · have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
            · exact hiS ⟨j.1 - 1, by (try dsimp only); have := j.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩)
                (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))⟩)
        have hIff : (∃ j ∈ P_t, i = midSlot j) ↔ (∃ j ∈ P', (⟨i.1 + 2, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + 1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
              Fin.ext (by dsimp [midSlot]; omega)⟩
          · rintro ⟨j, hj, hEq⟩
            have hj0 : j.1 ≠ 0 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
            exact ⟨⟨j.1 - 1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
        unfold IsSlotActiveAt at hA ⊢; dsimp only [tailOf]; simp only [hIff]; exact hA
      · intro j hj; exact hfPin ⟨j.1 + 1, by have := j.2; omega⟩ (Finset.mem_filter.mp hj).2
    have hCardLe : (G.filter fun f => f (spineSlot ⟨1, by omega⟩) = z₁).card ≤
        ((geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ m1 z₁ b reg_t).filter fun g =>
          (∀ i ∈ segFreeSlots S_t, IsSlotActiveAt st P_t i (g i)) ∧ (∀ j ∈ S_t, g (midSlot j) = ψ_t j)).card := by
      rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
    exact le_trans (by exact_mod_cast hCardLe) (card_conSeg_pin_any_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1
      hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy (by dsimp [m1]; omega) (by dsimp [m1]; omega)
      hz1Ne hz1NP hb P_t S_t reg_t hLiveT ψ_t)
  have hProdEq : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' (spineSlot ⟨1, by omega⟩))) *
      (∏ i ∈ segFreeSlots S_t, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_t reg_t i) =
      ∏ i ∈ segFreeSlots S', slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
    let fShift : Fin (2 * m1 + 1) → Fin (2 * m' + 1) := fun i => ⟨i.1 + 2, by have := i.2; omega⟩
    have hSegEq : segFreeSlots S' = insert (spineSlot (⟨1, by omega⟩ : Fin (m' + 1))) ((segFreeSlots S_t).image fShift) := by
      ext i; simp only [segFreeSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image, fShift]
      constructor
      · rintro ⟨hi0, hiL, hiS⟩
        have h1 : i.1 ≠ 1 := fun h => hiS ⟨0, by omega⟩ h0S' (Fin.ext (by simpa [midSlot] using h))
        by_cases h2 : i.1 = 2
        · left; exact Fin.ext (by simpa [spineSlot] using h2)
        · right; refine ⟨⟨i.1 - 2, by (try dsimp only); have := i.2; omega⟩, ⟨by (try dsimp only); omega, by (try dsimp only); omega, fun j hj hEq =>
            hiS ⟨j.1 + 1, by have := j.2; omega⟩ (Finset.mem_filter.mp hj).2
              (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))⟩, Fin.ext (by (try dsimp only); omega)⟩
      · rintro (rfl | ⟨i', ⟨hi0, hiL, hiS⟩, rfl⟩)
        · exact ⟨by dsimp [spineSlot]; omega, by dsimp [spineSlot]; omega,
            fun j _ h => by have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega⟩
        · refine ⟨by (try dsimp only); omega, by (try dsimp only); have := i'.2; omega, fun j hj hEq => ?_⟩
          by_cases hj0 : j.1 = 0
          · have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
          · exact hiS ⟨j.1 - 1, by (try dsimp only); have := j.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩)
              (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega))
    rw [hSegEq, Finset.prod_insert (by simp [spineSlot, fShift, segFreeSlots]),
        Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fShift] at this; omega)),
        slotWtAt_spineSlot]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hIff : (∃ j ∈ P_t, i = midSlot j) ↔ (∃ j ∈ P', fShift i = midSlot j) := by
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + 1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
          Fin.ext (by dsimp [fShift, midSlot]; omega)⟩
      · rintro ⟨j, hj, hEq⟩
        have hj0 : j.1 ≠ 0 := by have := congrArg Fin.val hEq; dsimp [fShift, midSlot] at this; omega
        exact ⟨⟨j.1 - 1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩,
          Fin.ext (by have := congrArg Fin.val hEq; dsimp [fShift, midSlot] at this ⊢; omega)⟩
    unfold slotWtAt; simp only [hIff, reg_t, fShift]
  have hPowM : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' =
      ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  calc (G.card : ℝ)
      ≤ (Z1.card : ℝ) * (((max 64 C_stk1) ^ m1) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
          ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S_t.card)) *
          ∏ i ∈ segFreeSlots S_t, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_t reg_t i) := by
        refine le_trans (le_trans hPart (Finset.sum_le_sum hFib)) ?_; rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (96 * ((n : ℝ) / (R_bdy : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' (spineSlot ⟨1, by omega⟩)))) *
          (((max 64 C_stk1) ^ m1) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
          ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S_t.card)) *
          ∏ i ∈ segFreeSlots S_t, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_t reg_t i) :=
        mul_le_mul_of_nonneg_right hZ1Bd (mul_nonneg (by positivity)
          (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
    _ = 96 * ((max 64 C_stk1) ^ m1) * (((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) / (R_bdy : ℝ)) *
          ((((n : ℝ) ^ 2 * 1) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S'.card)) *
          (concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' (spineSlot ⟨1, by omega⟩))) *
            ∏ i ∈ segFreeSlots S_t, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_t reg_t i) := by
        rw [hCardS, pow_succ]; field_simp [hnPos.ne', hRPos.ne'] <;> ring
    _ ≤ 192 * ((max 64 C_stk1) ^ m1) * (1 / (RB2 : ℝ)) *
          ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S'.card)) *
          ∏ i ∈ segFreeSlots S', slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
        rw [← hProdEq, hPowM]
        have h1 : 96 * ((max 64 C_stk1) ^ m1) * (((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) / (R_bdy : ℝ)) ≤
            192 * ((max 64 C_stk1) ^ m1) * (1 / (RB2 : ℝ)) := by
          convert mul_le_mul_of_nonneg_left hSaveRbdy (show 0 ≤ 96 * (max 64 C_stk1) ^ m1 by positivity) using 1 <;> ring
        have h2 : (((n : ℝ) ^ 2 * 1) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S'.card) ≤
            (((n : ℝ) ^ 2 * Real.log (n : ℝ) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1) / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S'.card) :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogGe1 (by positivity)) (by positivity))
            (by positivity)) (by positivity)
        have hP0 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' (spineSlot ⟨1, by omega⟩))) *
            ∏ i ∈ segFreeSlots S_t, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_t reg_t i :=
          mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
        exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) hP0

set_option maxHeartbeats 2400000 in
private theorem card_conSeg_reverse_midpoint {n M_dir RB2 m_micro D₀ k : ℕ} (hn : 0 < n) (hm : 0 < m_micro)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)} :
    ∀ (m' : ℕ) (a b : Fin n × Fin n) (P' S' : Finset (Fin m'))
      (reg' : Fin (2 * m' + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀) (ψ' : Fin m' → Fin n × Fin n),
      let P_r : Finset (Fin m') := Finset.univ.filter fun j => (⟨m' - 1 - j.1, by have := j.2; omega⟩ : Fin m') ∈ P'
      let S_r : Finset (Fin m') := Finset.univ.filter fun j => (⟨m' - 1 - j.1, by have := j.2; omega⟩ : Fin m') ∈ S'
      let reg_r : Fin (2 * m' + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀ := fun i => reg' ⟨2 * m' - i.1, by have := i.2; omega⟩
      let ψ_r : Fin m' → Fin n × Fin n := fun j => ψ' ⟨m' - 1 - j.1, by have := j.2; omega⟩
      ((geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
          (∀ i ∈ segFreeSlots S', IsSlotActiveAt st P' i (f i)) ∧ (∀ j ∈ S', f (midSlot j) = ψ' j)).card ≤
        ((geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ m' b a reg_r).filter fun g =>
          (∀ i ∈ segFreeSlots S_r, IsSlotActiveAt st P_r i (g i)) ∧ (∀ j ∈ S_r, g (midSlot j) = ψ_r j)).card ∧
      S_r.card = S'.card ∧
      (∏ i ∈ segFreeSlots S_r, slotWtAt hn M_dir RB2 k m_micro D₀ m' P_r reg_r i) =
        ∏ i ∈ segFreeSlots S', slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
  intro m' a b P' S' reg' ψ' P_r S_r reg_r ψ_r
  let revF : (Fin (2 * m' + 1) → Fin n × Fin n) → (Fin (2 * m' + 1) → Fin n × Fin n) :=
    fun f i => f ⟨2 * m' - i.1, by have := i.2; omega⟩
  let revIdx : Fin (2 * m' + 1) → Fin (2 * m' + 1) := fun i => ⟨2 * m' - i.1, by have := i.2; omega⟩
  have hRevInj : Function.Injective revF := fun f₁ f₂ h => by
    funext i; have := congrFun h (revIdx i); dsimp only [revF, revIdx] at this
    have hId : (⟨2 * m' - (2 * m' - i.1), by have := i.2; omega⟩ : Fin (2 * m' + 1)) = i := Fin.ext (by (try dsimp only); have := i.2; omega)
    rwa [hId] at this
  have hRevS : S'.card = S_r.card := by
    refine Finset.card_bij (fun j _ => (⟨m' - 1 - j.1, by have := j.2; omega⟩ : Fin m'))
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hj using 1; exact Fin.ext (by dsimp; have := j.2; omega)⟩)
      (fun j₁ _ j₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := j₁.2; have := j₂.2; omega))
      (fun j hj => ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp; have := j.2; omega)⟩)
  refine ⟨?_, hRevS.symm, ?_⟩
  · rw [← Finset.card_image_of_injective _ hRevInj]
    refine Finset.card_le_card fun g hg => ?_
    rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfPin⟩
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hfa, hfb, hReg, hTrip, hDist⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i₁ i₂ hEq; have := congrArg Fin.val (hInj hEq); dsimp at this; have := i₁.2; have := i₂.2; exact Fin.ext (by (try dsimp only); omega)
    · convert hfb using 2; exact Fin.ext (by dsimp [spineSlot] <;> omega)
    · convert hfa using 2; exact Fin.ext (by dsimp [spineSlot]; omega)
    · intro i hi0 hiL; exact hReg ⟨2 * m' - i.1, by (try dsimp only); have := i.2; omega⟩ (by (try dsimp only); have := i.2; omega) (by (try dsimp only); have := i.2; omega)
    · intro j
      have hT := hTrip ⟨m' - 1 - j.1, by have := j.2; omega⟩
      have h1 : revF f (spineSlot j.castSucc) = f (spineSlot (⟨m' - 1 - j.1, by have := j.2; omega⟩ : Fin m').succ) := by
        dsimp [revF, spineSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j.2; omega)
      have h2 : revF f (midSlot j) = f (midSlot ⟨m' - 1 - j.1, by have := j.2; omega⟩) := by
        dsimp [revF, midSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j.2; omega)
      have h3 : revF f (spineSlot j.succ) = f (spineSlot (⟨m' - 1 - j.1, by have := j.2; omega⟩ : Fin m').castSucc) := by
        dsimp [revF, spineSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j.2; omega)
      rw [h1, h2, h3, bdyLineHeight_symm]
      exact ⟨collinear_rev hT.1, hT.2⟩
    · intro j₁ j₂ hne
      have hD := hDist ⟨m' - 1 - j₁.1, by have := j₁.2; omega⟩ ⟨m' - 1 - j₂.1, by have := j₂.2; omega⟩
        (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := j₁.2; have := j₂.2; omega)))
      have hEq1 : revF f (spineSlot j₁.castSucc) = f (spineSlot (⟨m' - 1 - j₁.1, by have := j₁.2; omega⟩ : Fin m').succ) := by
        dsimp [revF, spineSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j₁.2; omega)
      have hEq2 : revF f (spineSlot j₁.succ) = f (spineSlot (⟨m' - 1 - j₁.1, by have := j₁.2; omega⟩ : Fin m').castSucc) := by
        dsimp [revF, spineSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j₁.2; omega)
      have hEq3 : revF f (spineSlot j₂.castSucc) = f (spineSlot (⟨m' - 1 - j₂.1, by have := j₂.2; omega⟩ : Fin m').succ) := by
        dsimp [revF, spineSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j₂.2; omega)
      have hEq4 : revF f (spineSlot j₂.succ) = f (spineSlot (⟨m' - 1 - j₂.1, by have := j₂.2; omega⟩ : Fin m').castSucc) := by
        dsimp [revF, spineSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j₂.2; omega)
      rw [hEq1, hEq2, hEq3, hEq4]
      rcases hD with hA | hB
      · right; intro hC; apply hA; unfold Collinear at hC ⊢; linarith
      · left; intro hC; apply hB; unfold Collinear at hC ⊢; linarith
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hi0, hiL, hiS⟩
      have hA := hfAct (revIdx i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [revIdx]; have := i.2; omega,
        by dsimp [revIdx]; have := i.2; omega, fun j hj hEq =>
          hiS ⟨m' - 1 - j.1, by (try dsimp only); have := j.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by convert hj using 1; exact Fin.ext (by dsimp; have := j.2; omega)⟩)
            (Fin.ext (by have := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at this ⊢; have := i.2; have := j.2; omega))⟩)
      have hIff : (∃ j ∈ P_r, i = midSlot j) ↔ (∃ j ∈ P', revIdx i = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
            Fin.ext (by dsimp [revIdx, midSlot]; have := j.2; omega)⟩
        · rintro ⟨j, hj, hEq⟩; exact ⟨⟨m' - 1 - j.1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by convert hj using 1; exact Fin.ext (by dsimp; have := j.2; omega)⟩,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at this ⊢; have := i.2; have := j.2; omega)⟩
      unfold IsSlotActiveAt at hA ⊢; dsimp only [revF]; simp only [hIff]; exact hA
    · intro j hj
      have hP := hfPin ⟨m' - 1 - j.1, by have := j.2; omega⟩ (Finset.mem_filter.mp hj).2
      dsimp only [revF, ψ_r]
      convert hP using 2; exact Fin.ext (by dsimp [midSlot]; have := j.2; omega)
  · refine Finset.prod_bij (fun i _ => revIdx i)
      (fun i hi => by
        rcases Finset.mem_filter.mp hi with ⟨_, hi0, hiL, hiS⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [revIdx]; have := i.2; omega,
          by dsimp [revIdx]; have := i.2; omega, fun j hj hEq =>
            hiS ⟨m' - 1 - j.1, by (try dsimp only); have := j.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by convert hj using 1; exact Fin.ext (by dsimp; have := j.2; omega)⟩)
              (Fin.ext (by have := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at this ⊢; have := i.2; have := j.2; omega))⟩)
      (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [revIdx] at this; have := i₁.2; have := i₂.2; omega))
      (fun i hi => by
        rcases Finset.mem_filter.mp hi with ⟨_, hi0, hiL, hiS⟩
        refine ⟨revIdx i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [revIdx]; have := i.2; omega,
          by dsimp [revIdx]; have := i.2; omega, fun j hj hEq =>
            hiS ⟨m' - 1 - j.1, by have := j.2; omega⟩ (Finset.mem_filter.mp hj).2
              (Fin.ext (by have := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at this ⊢; have := i.2; have := j.2; omega))⟩,
          Fin.ext (by dsimp [revIdx]; have := i.2; omega)⟩)
      (fun i _ => by
        have hIff : (∃ j ∈ P_r, i = midSlot j) ↔ (∃ j ∈ P', revIdx i = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
              Fin.ext (by dsimp [revIdx, midSlot]; have := j.2; omega)⟩
          · rintro ⟨j, hj, hEq⟩; exact ⟨⟨m' - 1 - j.1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by convert hj using 1; exact Fin.ext (by dsimp; have := j.2; omega)⟩,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at this ⊢; have := i.2; have := j.2; omega)⟩
        unfold slotWtAt; simp only [hIff, reg_r, revIdx])

section

-- Local reducibility toggle scoped strictly to this section so Lean 4.36 unfolds the
-- `ConResIdx.pathLen` / `ConResIdx.template` projections during `card_conBase_pin_tier0_le`;
-- introduces zero axioms and zero unsafe definitions.
set_option allowUnsafeReducibility true in
attribute [local reducible] ConResIdx.pathLen
attribute [local implicit_reducible] ConResIdx.template

set_option maxHeartbeats 9000000 in
private theorem card_conBase_pin_tier0_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hCon : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (v z : Fin n × Fin n) (T : Band3PathTemplateRes certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : v ∉ st.placed ∧ z ∉ st.placed)
    (P_old S : Finset (Fin M)) (hSNE : S.Nonempty)
    (hLive : ∀ i ∈ conFreeSlots (ConResIdx.tier0 v z T) S, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (T.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (T.region i)))
    (ψ : Fin M → Fin n × Fin n) :
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
    let C_pin : ℝ := max
      ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2)
      (40000 * (max 64 C_stk1) ^ M)
    (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 v z T)).filter fun f =>
        (∀ i ∈ conFreeSlots (ConResIdx.tier0 v z T) S, IsSlotActiveAt st P_old i (f i)) ∧
        (∀ j ∈ S, f (midSlot j) = ψ j)).card : ℝ) ≤
      C_pin * (1 / (RB2 : ℝ)) *
        (conResGeoFloor (ConResIdx.tier0 v z T) / ((n : ℝ) ^ S.card)) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier0 v z T) S, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
  intro hn D C_pin
  let p := certScheduleBaseActual
  have _hpLblk : p.Lblk = certScheduleBaseActual.Lblk := rfl
  have _hpMstk : p.Mstk = certScheduleBaseActual.Mstk := rfl
  have _hpKpin : p.Kpin = certScheduleBaseActual.Kpin := rfl
  have _hpMaux : p.Maux = certScheduleBaseActual.Maux := rfl
  have _hpMaux60 : 60 ≤ p.Maux := p.Maux_ge_60
  set C_w : ℝ := max 64 C_stk1
  have hM60 : 60 ≤ M := le_trans p.Maux_ge_60 hMLo
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hRPos : (0 : ℝ) < (R_bdy : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hRB2 hRB2LeR)
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hTau1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := one_le_tauMax_of_pos (by nlinarith)
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCpinCon : (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2 ≤ C_pin := le_max_left _ _
  have hCpinWalk : 40000 * C_w ^ M ≤ C_pin := le_max_right _ _
  have hCpinNN : 0 ≤ C_pin := le_trans (by positivity) hCpinWalk
  -- Key asymptotic ratios from `hRB2Bound`, `hRbdyLo`, `hRbdyHi`:
  have hSave95 : (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos]
    calc (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) * (RB2 : ℝ)
        ≤ (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) :=
          mul_le_mul_of_nonneg_left hRB2Bound (Real.rpow_pos_of_pos hnPos _).le
      _ = (n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = 1 := Real.rpow_zero _
  have hSave75 : (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
    rw [← Real.rpow_add hnPos]
    have h1 : (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0 + (5 / 1000 : ℝ) * certEps0) * (RB2 : ℝ) ≤ 1 :=
      calc _ ≤ (n : ℝ) ^ (-(75 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) := by
            rw [show -(755 / 1000 : ℝ) * certEps0 + (5 / 1000 : ℝ) * certEps0 = -(75 / 100 : ℝ) * certEps0 by ring]
            exact mul_le_mul_of_nonneg_left hRB2Bound (Real.rpow_pos_of_pos hnPos _).le
        _ = (n : ℝ) ^ (-(56 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
        _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = 1 := Real.rpow_zero _
    exact (le_div_iff₀ hRB2Pos).mpr h1
  have hSaveRbdy : (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) / (R_bdy : ℝ) ≤ 2 / (RB2 : ℝ) := by
    rw [div_le_div_iff₀ hRPos hRB2Pos]
    calc (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * (RB2 : ℝ)
        ≤ (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) :=
          mul_le_mul_of_nonneg_left hRB2Bound (Real.rpow_pos_of_pos hnPos _).le
      _ = (n : ℝ) ^ ((195 / 1000 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ ≤ 2 * (R_bdy : ℝ) := by linarith
  have hBdyHLe : ∀ L : Band3BdyLineIdx n, IsValidBdyLine RB2 R_bdy L →
      (bdyLineHeight L : ℝ) + 1 ≤ 2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := fun L hVal => by
    have h1 : (bdyLineHeight L : ℝ) ≤ (R_bdy : ℝ) := by exact_mod_cast hVal.2.2
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := Real.one_le_rpow hn1 (by positivity)
    linarith
  have hFloorPos : 0 ≤ conResGeoFloor (ConResIdx.tier0 v z T) := by
    simp only [conResGeoFloor] <;> positivity
  set F := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 v z T)).filter fun f =>
    (∀ i ∈ conFreeSlots (ConResIdx.tier0 v z T) S, IsSlotActiveAt st P_old i (f i)) ∧ (∀ j ∈ S, f (midSlot j) = ψ j)
  by_cases hFEmp : F = ∅
  · rw [hFEmp, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCpinNN (by positivity)) (by positivity))
      (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFEmp
  -- Common `geoSegResFamily` projection helper for fixed endpoints `(a, b)`:
  have hSegSub : ∀ (a b : Fin n × Fin n),
      (F.filter fun f => f (spineSlot (0 : Fin (M + 1))) = a ∧ f (spineSlot (Fin.last M)) = b) ⊆
      (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ M a b T.region).filter fun f =>
        (∀ i ∈ segFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧ (∀ j ∈ S, f (midSlot j) = ψ j) := fun a b f hf => by
    rcases Finset.mem_filter.mp hf with ⟨hfF, hfa, hfb⟩
    rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, hfPin⟩
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, _, hTrip, hDist⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, hInj, hfa, hfb, ?_, hTrip, hDist⟩, ?_, hfPin⟩
    · intro i hi0 hiL
      refine hReg i ?_
      simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hi0 hiL ⊢ <;> omega
    · intro i hi; refine hfAct i ?_
      rcases Finset.mem_filter.mp hi with ⟨_, hi0, hiL, hiS⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hiS⟩
      simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hi0 hiL ⊢ <;> omega
  -- Helper: check `tier1` cone-closing (`0 ∈ S`) and `tier2` cone-closing (`0 ∈ S` or `m-1 ∈ S`):
  have hConePeel := card_conSeg_midpoint_cone_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy hLogGe1 hSave75 hBdyHLe
  -- Helper: high-slope endpoint peel on `(a, u_0, z_1)` when `R_bdy < bdyLineHeight (a, u_0)`!
  have hHighPeel := card_conSeg_midpoint_high_slope_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy hLogGe1 hSaveRbdy
  -- Helper: reverse a `geoSegResFamily` segment to flip endpoint `m' - 1` to `0`:
  have hRevSeg := card_conSeg_reverse_midpoint hn hm (k := k) (st := st) (RB2 := RB2) (M_dir := M_dir) (D₀ := D₀)
  try dsimp only [ConResIdx.pathLen] at *
  have hPath0 : (ConResIdx.tier0 v z T).pathLen = M := rfl
  let jStart : Fin M := ⟨0, by omega⟩
  let jFinish : Fin M := ⟨M - 1, by omega⟩
  have hStartVal : jStart.1 = 0 := rfl
  have hFinishVal : jFinish.1 = M - 1 := rfl
  have hBdy0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.1
  have hvz : v ≠ z := hBdy0.1
  have hFreeEq : conFreeSlots (ConResIdx.tier0 v z T) S = segFreeSlots S := by
    ext i
    constructor
    · intro hi
      rcases mem_filter_any.mp hi with ⟨_, hPinned, hMid⟩
      change ¬ (i.1 = 0 ∨ i.1 = 2 * M) at hPinned
      exact mem_filter_any.mpr ⟨Finset.mem_univ _, fun h => hPinned (Or.inl h),
        fun h => hPinned (Or.inr h), hMid⟩
    · intro hi
      rcases mem_filter_any.mp hi with ⟨_, h0, hEnd, hMid⟩
      have hPinned : ¬ (i.1 = 0 ∨ i.1 = 2 * M) := fun h => h.elim h0 hEnd
      exact mem_filter_any.mpr ⟨Finset.mem_univ _, hPinned, hMid⟩
  have hFloorEq := conResGeoFloor_eq_norm (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro)
    (D₀ := D₀) (M := M) hn (by omega) (ConResIdx.tier0 v z T)
  dsimp only [ConResIdx.pathLen] at hFloorEq; rw [one_mul] at hFloorEq
  have hFloorGe : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ M / (n : ℝ) ^ 2 ≤ conResGeoFloor (ConResIdx.tier0 v z T) := by
    rw [hFloorEq]; nlinarith [show (0 : ℝ) ≤ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ M / (n : ℝ) ^ 2 by positivity]
  by_cases hInt : ∃ jStar ∈ S, 1 ≤ jStar.1 ∧ jStar.1 + 1 < M
  · -- Tier-0 Case A: Interior pin → direct from `card_conSeg_pin_interior_le`!
    have hSub0 : F ⊆ (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ M v z T.region).filter fun f =>
        (∀ i ∈ segFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧ (∀ j ∈ S, f (midSlot j) = ψ j) := fun f hf =>
      hSegSub v z (Finset.mem_filter.mpr ⟨hf, (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.1.2⟩)
    have hIntBd := card_conSeg_pin_interior_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt
      hQSlLo hMomMicro hMomBdy (by omega) hMHi hvz hBdyLive.1 hBdyLive.2 P_old S hInt T.region
      (by rw [← hFreeEq]; exact hLive) ψ
    rw [hFreeEq]
    refine le_trans (le_trans (by exact_mod_cast Finset.card_le_card hSub0) hIntBd) ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
    exact mul_le_mul (mul_le_mul (by linarith [hCpinWalk, show (0 : ℝ) ≤ C_w ^ M by positivity]) hSave95 (by positivity) hCpinNN)
      (div_le_div_of_nonneg_right hFloorGe (by positivity)) (by positivity) (by positivity)
  · -- Tier-0 Case B: `S ⊆ {0, M - 1}`!
    push Not at hInt
    have hSOnly : ∀ j : Fin M, j ∈ S → j.1 = 0 ∨ j.1 = M - 1 := fun j hj => by
      have hjLt : j.1 < M := j.isLt
      by_contra hN
      push Not at hN
      exact absurd (hInt j hj (by omega)) (by omega)
    have h0OrLast : jStart ∈ S ∨ jFinish ∈ S := by
      rcases hSNE with ⟨j, hj⟩
      rcases hSOnly j hj with h0 | hL
      · exact Or.inl ((show j = jStart from Fin.ext h0) ▸ hj)
      · exact Or.inr ((show j = jFinish from Fin.ext hL) ▸ hj)
    -- Check if EITHER pinned endpoint has high slope `> R_bdy`!
    by_cases hH0 : jStart ∈ S ∧ R_bdy < bdyLineHeight (v, ψ jStart)
    · have hSub0 : F ⊆ (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ M v z T.region).filter fun f =>
          (∀ i ∈ segFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧ (∀ j ∈ S, f (midSlot j) = ψ j) := fun f hf =>
        hSegSub v z (Finset.mem_filter.mpr ⟨hf, (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.1.2⟩)
      have hHP := hHighPeel M (by omega) hMHi v z hvz hBdyLive.2 P_old S hH0.1 T.region
        (by rw [← hFreeEq]; exact hLive) ψ hH0.2
      rw [hFreeEq]
      refine le_trans (le_trans (by exact_mod_cast Finset.card_le_card hSub0) hHP) ?_
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
      have hC1 : 192 * C_w ^ (M - 1) ≤ C_pin := by
        have : C_w ^ (M - 1) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
        linarith [hCpinWalk, show (0 : ℝ) ≤ C_w ^ M by positivity]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hC1 (by positivity))
        (div_le_div_of_nonneg_right hFloorGe (by positivity)) (by positivity) (by positivity)
    · by_cases hHL : jFinish ∈ S ∧ R_bdy < bdyLineHeight (z, ψ jFinish)
      · -- Reverse the segment and use `hHighPeel`!
        have hSub0 : F ⊆ (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ M v z T.region).filter fun f =>
            (∀ i ∈ segFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧ (∀ j ∈ S, f (midSlot j) = ψ j) := fun f hf =>
          hSegSub v z (Finset.mem_filter.mpr ⟨hf, (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.1.2⟩)
        obtain ⟨hRevCard, hRevS, hRevProd⟩ := hRevSeg M v z P_old S T.region ψ
        let P_r : Finset (Fin M) := Finset.univ.filter fun j => (⟨M - 1 - j.1, by have := j.2; omega⟩ : Fin M) ∈ P_old
        let S_r : Finset (Fin M) := Finset.univ.filter fun j => (⟨M - 1 - j.1, by have := j.2; omega⟩ : Fin M) ∈ S
        let reg_r : Fin (2 * M + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => T.region ⟨2 * M - i.1, by have := i.2; omega⟩
        let ψ_r : Fin M → Fin n × Fin n := fun j => ψ ⟨M - 1 - j.1, by have := j.2; omega⟩
        have h0Sr : jStart ∈ S_r :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hHL.1 using 1 <;> exact Fin.ext (by dsimp [jStart, jFinish]; omega)⟩
        have hLiveR : ∀ i ∈ segFreeSlots S_r, ¬ (∃ j ∈ P_r, i = midSlot j) →
            paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_r i)) ∧
            k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_r i)) := by
          intro i hi hNP
          rcases Finset.mem_filter.mp hi with ⟨_, hi0, hiL, hiS⟩
          refine hLive ⟨2 * M - i.1, by have := i.2; omega⟩ (by
            rw [hFreeEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by (try dsimp only); have := i.2; omega, by (try dsimp only); omega,
              fun j hj hEq => hiS ⟨M - 1 - j.1, by (try dsimp only); have := j.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by convert hj using 1 <;> congr 1 <;> (try dsimp) <;> have := j.2 <;> omega⟩)
                (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this ⊢; have := i.2; have := j.2; omega))⟩) ?_
          rintro ⟨j, hj, hEq⟩
          exact hNP ⟨⟨M - 1 - j.1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by convert hj using 1 <;> congr 1 <;> (try dsimp) <;> have := j.2 <;> omega⟩,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this ⊢; have := i.2; have := j.2; omega)⟩
        have hHP := hHighPeel M (by omega) hMHi z v hvz.symm hBdyLive.1 P_r S_r h0Sr reg_r hLiveR ψ_r
          (by convert hHL.2 using 2 <;> dsimp [ψ_r, jStart, jFinish] <;> congr 1 <;> exact Fin.ext (by (try dsimp only); omega))
        rw [hRevS, hRevProd] at hHP
        rw [hFreeEq]
        refine le_trans (le_trans (by exact_mod_cast le_trans (Finset.card_le_card hSub0) hRevCard) hHP) ?_
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
        have hC1 : 192 * C_w ^ (M - 1) ≤ C_pin := by
          have : C_w ^ (M - 1) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
          linarith [hCpinWalk, show (0 : ℝ) ≤ C_w ^ M by positivity]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hC1 (by positivity))
          (div_le_div_of_nonneg_right hFloorGe (by positivity)) (by positivity) (by positivity)
      · -- ALL pinned endpoints of `S ⊆ {0, M - 1}` have valid boundary height `≤ R_bdy` → `ConTierBoundAt`!
        -- Subcases: (i) both `0 ∈ S` and `M - 1 ∈ S` → `tier2`, (ii) `S = {0}` → `tier1`, (iii) `S = {M - 1}` → reversed `tier1`!
        by_cases hBoth : jStart ∈ S ∧ jFinish ∈ S
        · set L₁ : Band3BdyLineIdx n := (v, ψ jStart)
          set L₂ : Band3BdyLineIdx n := (ψ jFinish, z)
          have hH1Le : bdyLineHeight L₁ ≤ R_bdy := by by_contra hGt; exact hH0 ⟨hBoth.1, Nat.lt_of_not_ge hGt⟩
          have hH2Le : bdyLineHeight L₂ ≤ R_bdy := by
            rw [bdyLineHeight_symm]; by_contra hGt; exact hHL ⟨hBoth.2, Nat.lt_of_not_ge hGt⟩
          have hVal1 : IsValidBdyLine RB2 R_bdy L₁ := by
            have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
            have hP0 := (Finset.mem_filter.mp hf₀).2.2 jStart hBoth.1
            have hT0 := hG0.2.2.2.2.1 jStart; rw [show jStart.castSucc = (0 : Fin (M + 1)) from rfl, hG0.2.1.2.1, hP0] at hT0
            have hvu : v ≠ ψ jStart := fun h => by
              have := congrArg Fin.val (hG0.1 (hG0.2.1.2.1.trans (h.trans hP0.symm))); dsimp [spineSlot, midSlot, jStart, jFinish] at this; omega
            have hvz1 : v ≠ f₀ (spineSlot (⟨1, by omega⟩ : Fin (M + 1))) := fun h => by
              have := congrArg Fin.val (hG0.1 (hG0.2.1.2.1.trans h)); dsimp [spineSlot, jStart, jFinish] at this; omega
            exact ⟨hvu, (bdyLineHeight_eq_of_collinear_ne hvu hvz1 hT0.1) ▸ hT0.2, hH1Le⟩
          have hVal2 : IsValidBdyLine RB2 R_bdy L₂ := by
            have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
            have hPL := (Finset.mem_filter.mp hf₀).2.2 jFinish hBoth.2
            have hTL := hG0.2.2.2.2.1 jFinish
            have hzEq : f₀ (spineSlot jFinish.succ) = z := by
              convert hG0.2.1.2.2 using 2 <;> exact Fin.ext (by (try dsimp [spineSlot, jStart, jFinish]) <;> omega)
            rw [hzEq, hPL] at hTL
            have huz : z ≠ ψ jFinish := fun h => by
              have := congrArg Fin.val (hG0.1 (hzEq.trans (h.trans hPL.symm))); dsimp [spineSlot, midSlot, jStart, jFinish] at this; omega
            have hzm : z ≠ f₀ (spineSlot jFinish.castSucc) := fun h => by
              have := congrArg Fin.val (hG0.1 (hzEq.trans h)); dsimp [spineSlot, jStart, jFinish] at this; omega
            have hColRev : Collinear (Process.toZ z) (Process.toZ (ψ jFinish))
                (Process.toZ (f₀ (spineSlot jFinish.castSucc))) := by
              exact collinear_rev hTL.1
            have hEqH := bdyLineHeight_eq_of_collinear_ne huz hzm hColRev
            rw [bdyLineHeight_symm z (ψ jFinish), bdyLineHeight_symm z _] at hEqH
            exact ⟨huz.symm, hEqH ▸ hTL.2, hH2Le⟩
          have hL1Live : (st.placed ∩ bdyLinePts L₁).card < 2 := by
            by_contra hCl; push Not at hCl
            have hEmp := openSet_inter_bdyLinePts_empty_of_closed hInv hVal1.1 hCl
            have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
            have hP0 := (Finset.mem_filter.mp hf₀).2.2 jStart hBoth.1
            have hT0 := (hG0.2.2.2.2.1 jStart).1; rw [show jStart.castSucc = (0 : Fin (M + 1)) from rfl, hG0.2.1.2.1, hP0] at hT0
            have hz1Op : f₀ (spineSlot (⟨1, by omega⟩ : Fin (M + 1))) ∈ st.openSet :=
              (isSlotActiveAt_spineSlot st P_old (⟨1, by omega⟩ : Fin (M + 1)) _).mp ((Finset.mem_filter.mp hf₀).2.1 _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, spineSlot, jStart, jFinish] <;> omega,
                  fun j _ h => by have := congrArg Fin.val h; dsimp [spineSlot, midSlot, jStart, jFinish] at this; omega⟩))
            have hIn : f₀ (spineSlot (⟨1, by omega⟩ : Fin (M + 1))) ∈ st.openSet ∩ bdyLinePts L₁ :=
              Finset.mem_inter.mpr ⟨hz1Op, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT0⟩⟩
            rw [hEmp] at hIn; exact Finset.notMem_empty _ hIn
          have hL2Live : (st.placed ∩ bdyLinePts L₂).card < 2 := by
            by_contra hCl; push Not at hCl
            have hEmp := openSet_inter_bdyLinePts_empty_of_closed hInv hVal2.1 hCl
            have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
            have hPL := (Finset.mem_filter.mp hf₀).2.2 jFinish hBoth.2
            have hTL := (hG0.2.2.2.2.1 jFinish).1
            have hzEq : f₀ (spineSlot jFinish.succ) = z := by
              convert hG0.2.1.2.2 using 2 <;> exact Fin.ext (by (try dsimp [spineSlot, jStart, jFinish]) <;> omega)
            rw [hzEq, hPL] at hTL
            have hzOp : f₀ (spineSlot jFinish.castSucc) ∈ st.openSet :=
              (isSlotActiveAt_spineSlot st P_old jFinish.castSucc _).mp ((Finset.mem_filter.mp hf₀).2.1 _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, spineSlot, jStart, jFinish] <;> omega,
                  fun j _ h => by have := congrArg Fin.val h; dsimp [spineSlot, midSlot, jStart, jFinish] at this; omega⟩))
            have hCol2 : Collinear (Process.toZ (ψ jFinish)) (Process.toZ z)
                (Process.toZ (f₀ (spineSlot jFinish.castSucc))) := by
              unfold Collinear at hTL ⊢; linarith
            have hIn : f₀ (spineSlot jFinish.castSucc) ∈ st.openSet ∩ bdyLinePts L₂ :=
              Finset.mem_inter.mpr ⟨hzOp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol2⟩⟩
            rw [hEmp] at hIn; exact Finset.notMem_empty _ hIn
          -- Build `r₂ = tier2 L₁ L₂ T₂` and inject `F` into `conResGeo r₂`!
          let P₂ : Finset (Fin (M - 2)) := Finset.univ.filter fun j => (⟨j.1 + 1, by have := j.2; omega⟩ : Fin M) ∈ P_old
          let T₂ : Band3PathTemplateRes p.R0 M_dir m_micro D₀ (M - 2) :=
            { midPlaced := fun j => decide (j ∈ P₂)
              region := fun i => T.region ⟨i.1 + 2, by have := i.2; omega⟩
              sig := fun i => T.sig ⟨i.1 + 2, by have := i.2; omega⟩ }
          let r₂ : ConResIdx n p.R0 M_dir m_micro D₀ M := ConResIdx.tier2 L₁ L₂ T₂
          have hPath2 : r₂.pathLen = M - 2 := rfl
          let midOf : (Fin (2 * M + 1) → Fin n × Fin n) → (Fin (2 * (M - 2) + 1) → Fin n × Fin n) :=
            fun f i => f ⟨i.1 + 2, by have := i.2; omega⟩
          have hInjM : Set.InjOn midOf (F : Set _) := by
            intro f₁ hf₁ f₂ hf₂ hEq
            have h1 := Finset.mem_filter.mp hf₁; have h2 := Finset.mem_filter.mp hf₂
            have hb1 := (Finset.mem_filter.mp h1.1).2.2.1; have hb2 := (Finset.mem_filter.mp h2.1).2.2.1
            funext i
            by_cases h0 : i.1 = 0
            · have : i = spineSlot (0 : Fin (M + 1)) := Fin.ext (by simpa [spineSlot, jStart, jFinish] using h0); rw [this, hb1.2.1, hb2.2.1]
            · by_cases h1i : i.1 = 1
              · have : i = midSlot jStart := Fin.ext (by simpa [midSlot, jStart, jFinish] using h1i)
                rw [this, h1.2.2 jStart hBoth.1, h2.2.2 jStart hBoth.1]
              · by_cases hL : i.1 = 2 * M
                · have : i = spineSlot (Fin.last M) := Fin.ext (by simpa [spineSlot, jStart, jFinish] using hL); rw [this, hb1.2.2, hb2.2.2]
                · by_cases hL1 : i.1 = 2 * M - 1
                  · have : i = midSlot jFinish := Fin.ext (by dsimp [midSlot, jFinish]; omega)
                    rw [this, h1.2.2 jFinish hBoth.2, h2.2.2 jFinish hBoth.2]
                  · have hT := congrFun hEq ⟨i.1 - 2, by have := i.2; omega⟩
                    dsimp only [midOf] at hT
                    have hIdx : (⟨i.1 - 2 + 2, by have := i.2; omega⟩ : Fin (2 * M + 1)) = i := Fin.ext (by (try dsimp only); omega)
                    rwa [hIdx] at hT
          have hSub2 : F.image midOf ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₂).filter fun g =>
              ∀ i ∈ conFreeSlots r₂ ∅, IsSlotActiveAt st P₂ i (g i) := by
            intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
            rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfPin⟩
            rcases (Finset.mem_filter.mp hfG).2 with ⟨hInjF, hBdyF, hRegF, hB1F, hTripF, hDistF⟩
            have hP0 := hfPin jStart hBoth.1
            have hPL := hfPin jFinish hBoth.2
            have hT0 := (hTripF jStart).1; rw [show jStart.castSucc = (0 : Fin (M + 1)) from rfl, hBdyF.2.1, hP0] at hT0
            have hTL := (hTripF jFinish).1
            have hzEq : f (spineSlot jFinish.succ) = z := by
              convert hBdyF.2.2 using 2 <;> exact Fin.ext (by (try dsimp [spineSlot, jStart, jFinish]) <;> omega)
            rw [hzEq, hPL] at hTL
            have hMidRight : midOf f (spineSlot (Fin.last (M - 2))) = f (spineSlot jFinish.castSucc) := by
              dsimp only [midOf]
              apply congrArg f
              apply Fin.ext
              simp [spineSlot, jFinish] <;> omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
            · intro i₁ i₂ hEq; have := congrArg Fin.val (hInjF hEq); dsimp at this; exact Fin.ext (by (try dsimp only); omega)
            · refine ⟨hVal1, hVal2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT0⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  change Collinear (Process.toZ (ψ jFinish)) (Process.toZ z)
                    (Process.toZ (midOf f (spineSlot (Fin.last (M - 2)))))
                  rw [hMidRight]
                  exact collinear_swap12 (collinear_rev hTL)⟩, fun j => ⟨?_, ?_⟩⟩
              · rintro ⟨haL, hbL⟩
                have hD := hDistF jStart ⟨j.1 + 1, by have := j.2; omega⟩
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                have hvL : f (spineSlot jStart.castSucc) ∈ bdyLinePts L₁ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [show jStart.castSucc = (0 : Fin (M + 1)) from rfl, hBdyF.2.1]; unfold Collinear; ring⟩
                have hz1L : f (spineSlot jStart.succ) ∈ bdyLinePts L₁ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT0⟩
                rcases hD with hC1 | hC2
                · exact hC1 (collinear_of_three_mem_bdyLinePts hVal1.1 hvL hz1L haL)
                · exact hC2 (collinear_of_three_mem_bdyLinePts hVal1.1 hvL hz1L hbL)
              · rintro ⟨haL, hbL⟩
                have hD := hDistF jFinish ⟨j.1 + 1, by have := j.2; omega⟩
                  (fun h => by have := congrArg Fin.val h; dsimp at this; have := j.2; omega)
                have hzmL : f (spineSlot jFinish.castSucc) ∈ bdyLinePts L₂ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, collinear_swap12 (collinear_rev hTL)⟩
                have hzL : f (spineSlot jFinish.succ) ∈ bdyLinePts L₂ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hzEq]; unfold Collinear; ring⟩
                rcases hD with hC1 | hC2
                · exact hC1 (collinear_of_three_mem_bdyLinePts hVal2.1 hzmL hzL haL)
                · exact hC2 (collinear_of_three_mem_bdyLinePts hVal2.1 hzmL hzL hbL)
            · intro i _; exact hRegF ⟨i.1 + 2, by have := i.2; omega⟩
                (by simp [ConResIdx.isPinnedSlot]; have := i.2; omega)
            · intro i₁ i₂ hne _
              exact hB1F ⟨i₁.1 + 2, by have := i₁.2; omega⟩ ⟨i₂.1 + 2, by have := i₂.2; omega⟩
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                (by simp [ConResIdx.isPinnedSlot]; have := i₁.2; omega)
            · intro j; exact hTripF ⟨j.1 + 1, by have := j.2; omega⟩
            · intro j₁ j₂ hne
              exact hDistF ⟨j₁.1 + 1, by have := j₁.2; omega⟩ ⟨j₂.1 + 1, by have := j₂.2; omega⟩
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
            · intro i _
              have hA := hfAct ⟨i.1 + 2, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by simp [ConResIdx.isPinnedSlot]; have := i.2; omega, fun j hj hEq => by
                  rcases hSOnly j hj with hj0 | hjL
                  · have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this; omega
                  · have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this; have := i.2; omega⟩)
              have hIff : (∃ j ∈ P₂, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1 + 2, by have := i.2; omega⟩ : Fin (2 * M + 1)) = midSlot j) := by
                constructor
                · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + 1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
                    Fin.ext (by dsimp [midSlot, jStart, jFinish]; omega)⟩
                · rintro ⟨j, hj, hEq⟩
                  have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this
                  exact ⟨⟨j.1 - 1, by (try dsimp only); have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by convert hj using 1 <;> exact Fin.ext (by dsimp [jStart, jFinish]; omega)⟩,
                    Fin.ext (by dsimp [midSlot, jStart, jFinish]; omega)⟩
              unfold IsSlotActiveAt at hA ⊢; dsimp only [midOf]; simp only [hIff]; exact hA
          have hCardLe : F.card ≤ ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₂).filter fun g =>
              ∀ i ∈ conFreeSlots r₂ ∅, IsSlotActiveAt st P₂ i (g i)).card := by
            rw [← Finset.card_image_of_injOn hInjM]; exact Finset.card_le_card hSub2
          have hLive2 : ∀ i ∈ conFreeSlots r₂ ∅, ¬ (∃ j ∈ P₂, i = midSlot j) →
              paperRefinedCellIsLive p.R0 (band3RegionResCell (r₂.template.region i)) ∧
              k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r₂.template.region i)) := by
            intro i _ hNP
            refine hLive ⟨i.1 + 2, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [ConResIdx.isPinnedSlot]; have := i.2; omega, fun j hj hEq => by
                rcases hSOnly j hj with hj0 | hjL
                · have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this; omega
                · have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this; have := i.2; omega⟩) ?_
            rintro ⟨j, hj, hEq⟩
            have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this
            exact hNP ⟨⟨j.1 - 1, by (try dsimp only); have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by convert hj using 1 <;> exact Fin.ext (by dsimp [jStart, jFinish]; omega)⟩, Fin.ext (by dsimp [midSlot, jStart, jFinish]; omega)⟩
          have hCon2 := card_conRes_unpinned_active_le hn8 hRB2 (le_trans hRB2LeR hRLeN) hm (by omega) hCcon hCon
            r₂ ⟨hL1Live, hL2Live⟩ P₂ hLive2
          have hCardS : S.card = 2 := by
            have hEq : S = {jStart, jFinish} := by
              ext j; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro hj; rcases hSOnly j hj with h0 | hL
                · exact Or.inl (Fin.ext h0)
                · exact Or.inr (Fin.ext hL)
              · rintro (rfl | rfl); exact hBoth.1; exact hBoth.2
            rw [hEq, Finset.card_pair (fun h => by have := congrArg Fin.val h; omega)]
          have hProd2 : (∏ i ∈ conFreeSlots r₂ ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r₂.pathLen P₂ r₂.template.region i) =
              ∏ i ∈ conFreeSlots (ConResIdx.tier0 v z T) S, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
            refine Finset.prod_bij (fun i _ => (⟨i.1 + 2, by have := i.2; omega⟩ : Fin (2 * M + 1)))
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by simp [ConResIdx.isPinnedSlot]; have := i.2; omega, fun j hj hEq => by
                  rcases hSOnly j hj with hj0 | hjL
                  · have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this; omega
                  · have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this; have := i.2; omega⟩)
              (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              (fun i hi => by
                rcases Finset.mem_filter.mp hi with ⟨_, hNP, hiS⟩
                simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, not_or] at hNP
                have h1 : i.1 ≠ 1 := fun h => hiS jStart hBoth.1 (Fin.ext (by simpa [midSlot, jStart, jFinish] using h))
                have hL1 : i.1 ≠ 2 * M - 1 := fun h => hiS jFinish hBoth.2 (Fin.ext (by dsimp [midSlot, jFinish]; omega))
                exact ⟨⟨i.1 - 2, by have := i.2; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩,
                  Fin.ext (by dsimp [jStart, jFinish]; omega)⟩)
              (fun i _ => by
                have hIff : (∃ j ∈ P₂, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1 + 2, by have := i.2; omega⟩ : Fin (2 * M + 1)) = midSlot j) := by
                  constructor
                  · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + 1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
                      Fin.ext (by dsimp [midSlot, jStart, jFinish]; omega)⟩
                  · rintro ⟨j, hj, hEq⟩
                    have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this
                    exact ⟨⟨j.1 - 1, by (try dsimp only); have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      by convert hj using 1 <;> exact Fin.ext (by dsimp [jStart, jFinish]; omega)⟩, Fin.ext (by dsimp [midSlot, jStart, jFinish]; omega)⟩
                unfold slotWtAt; simp only [hIff, r₂, ConResIdx.template, T₂])
          have hFlRat : conResGeoFloor r₂ ≤ (2 / (RB2 : ℝ)) * (conResGeoFloor (ConResIdx.tier0 v z T) / (n : ℝ) ^ 2) := by
            unfold r₂ conResGeoFloor
            have hPow : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) =
                ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 4) := by
              rw [← pow_add, show 2 + (M - 4) = M - 2 by omega]
            rw [hPow]
            have hh1 : (RB2 : ℝ) ≤ (bdyLineHeight L₁ : ℝ) + 1 := by exact_mod_cast le_trans hVal1.2.1.le (Nat.le_succ _)
            have hh2 : (1 : ℝ) ≤ (bdyLineHeight L₂ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (bdyLineHeight L₂)]
            have hDen : (RB2 : ℝ) ≤ ((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1) := by nlinarith
            have hDiv : 2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)) ≤
                2 * (n : ℝ) ^ 2 / (RB2 : ℝ) := div_le_div_of_nonneg_left (by positivity) hRB2Pos hDen
            have hLogSq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ hLogGe1
            have hCoreNN : 0 ≤ 500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
                (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 4) := by positivity
            calc _ ≤ (2 * (n : ℝ) ^ 2 / (RB2 : ℝ)) *
                  (500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
                    (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 4)) := by
                  have := mul_le_mul_of_nonneg_right hDiv hCoreNN; linarith
              _ ≤ (2 * (n : ℝ) ^ 2 / (RB2 : ℝ)) * (Real.log (n : ℝ)) ^ 2 *
                  (500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
                    (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 4)) := by
                  have := mul_le_mul_of_nonneg_left hLogSq (show 0 ≤ 2 * (n : ℝ) ^ 2 / (RB2 : ℝ) by positivity)
                  have := mul_le_mul_of_nonneg_right this hCoreNN; linarith
              _ = _ := by field_simp [hnPos.ne', hRB2Pos.ne'] <;> ring
          dsimp only at hCon2
          rw [hProd2] at hCon2
          rw [hCardS]
          refine le_trans (le_trans (by exact_mod_cast hCardLe) hCon2) ?_
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
          have hStep1 := mul_le_mul_of_nonneg_left hFlRat (show 0 ≤ (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) by positivity)
          have hStep2 := mul_le_mul_of_nonneg_right hCpinCon (show 0 ≤ (1 / (RB2 : ℝ)) * (conResGeoFloor (ConResIdx.tier0 v z T) / (n : ℝ) ^ 2) by unfold conResGeoFloor; positivity)
          refine hStep1.trans ?_
          convert hStep2 using 1 <;> ring
        · -- Exactly ONE of `0` or `M - 1` is in `S` → peel into `tier1`!
          have hOneCase : ∀ (a' b' : Fin n × Fin n) (T' : Band3PathTemplateRes p.R0 M_dir m_micro D₀ M)
              (P' : Finset (Fin M)) (u' : Fin n × Fin n)
              (hb' : b' ∉ st.placed)
              (hH' : bdyLineHeight (a', u') ≤ R_bdy)
              (hLive' : ∀ i ∈ conFreeSlots (ConResIdx.tier0 a' b' T') {jStart}, ¬ (∃ j ∈ P', i = midSlot j) →
                paperRefinedCellIsLive p.R0 (band3RegionResCell (T'.region i)) ∧
                k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (T'.region i))),
              (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 a' b' T')).filter fun f =>
                  (∀ i ∈ conFreeSlots (ConResIdx.tier0 a' b' T') {jStart}, IsSlotActiveAt st P' i (f i)) ∧
                  f (midSlot jStart) = u').card : ℝ) ≤
                C_pin * (1 / (RB2 : ℝ)) * (conResGeoFloor (ConResIdx.tier0 a' b' T') / (n : ℝ)) *
                  ∏ i ∈ conFreeSlots (ConResIdx.tier0 a' b' T') {jStart},
                    slotWtAt hn M_dir RB2 k m_micro D₀ M P' T'.region i := by
            intro a' b' T' P' u' hb' hH' hLive'
            have hPathOne : (ConResIdx.tier0 a' b' T').pathLen = M := rfl
            set G1 := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 a' b' T')).filter fun f =>
              (∀ i ∈ conFreeSlots (ConResIdx.tier0 a' b' T') {jStart}, IsSlotActiveAt st P' i (f i)) ∧
              f (midSlot jStart) = u'
            by_cases hG1E : G1 = ∅
            · rw [hG1E, Finset.card_empty, Nat.cast_zero]
              have hF0 : 0 ≤ conResGeoFloor (ConResIdx.tier0 a' b' T') := by unfold conResGeoFloor; positivity
              exact mul_nonneg (mul_nonneg (mul_nonneg hCpinNN (by positivity)) (by positivity))
                (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
            obtain ⟨g₁, hg₁⟩ := Finset.nonempty_iff_ne_empty.mpr hG1E
            set L₁ : Band3BdyLineIdx n := (a', u')
            have hVal1 : IsValidBdyLine RB2 R_bdy L₁ := by
              have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hg₁).1).2
              have hP0 := (Finset.mem_filter.mp hg₁).2.2
              have hT0 := hG0.2.2.2.2.1 jStart; rw [show jStart.castSucc = (0 : Fin (M + 1)) from rfl, hG0.2.1.2.1, hP0] at hT0
              have hau : a' ≠ u' := fun h => by
                have := congrArg Fin.val (hG0.1 (hG0.2.1.2.1.trans (h.trans hP0.symm))); dsimp [spineSlot, midSlot, jStart, jFinish] at this; omega
              have haz : a' ≠ g₁ (spineSlot (⟨1, by omega⟩ : Fin (M + 1))) := fun h => by
                have := congrArg Fin.val (hG0.1 (hG0.2.1.2.1.trans h)); dsimp [spineSlot, jStart, jFinish] at this; omega
              exact ⟨hau, (bdyLineHeight_eq_of_collinear_ne hau haz hT0.1) ▸ hT0.2, hH'⟩
            have hL1Live : (st.placed ∩ bdyLinePts L₁).card < 2 := by
              by_contra hCl; push Not at hCl
              have hEmp := openSet_inter_bdyLinePts_empty_of_closed hInv hVal1.1 hCl
              have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hg₁).1).2
              have hP0 := (Finset.mem_filter.mp hg₁).2.2
              have hT0 := (hG0.2.2.2.2.1 jStart).1; rw [show jStart.castSucc = (0 : Fin (M + 1)) from rfl, hG0.2.1.2.1, hP0] at hT0
              have hz1Op : g₁ (spineSlot (⟨1, by omega⟩ : Fin (M + 1))) ∈ st.openSet :=
                (isSlotActiveAt_spineSlot st P' ⟨1, by omega⟩ _).mp ((Finset.mem_filter.mp hg₁).2.1 _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot, spineSlot]; omega,
                    fun j _ h => by have := congrArg Fin.val h; dsimp [spineSlot, midSlot, jStart, jFinish] at this; omega⟩))
              have hIn : g₁ (spineSlot (⟨1, by omega⟩ : Fin (M + 1))) ∈ st.openSet ∩ bdyLinePts L₁ :=
                Finset.mem_inter.mpr ⟨hz1Op, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT0⟩⟩
              rw [hEmp] at hIn; exact Finset.notMem_empty _ hIn
            let P₁ : Finset (Fin (M - 1)) := Finset.univ.filter fun j => (⟨j.1 + 1, by have := j.2; omega⟩ : Fin M) ∈ P'
            let T₁ : Band3PathTemplateRes p.R0 M_dir m_micro D₀ (M - 1) :=
              { midPlaced := fun j => decide (j ∈ P₁)
                region := fun i => T'.region ⟨i.1 + 2, by have := i.2; omega⟩
                sig := fun i => T'.sig ⟨i.1 + 2, by have := i.2; omega⟩ }
            let r₁ : ConResIdx n p.R0 M_dir m_micro D₀ M := ConResIdx.tier1 L₁ b' T₁
            have hPath1 : r₁.pathLen = M - 1 := rfl
            let tailOf : (Fin (2 * M + 1) → Fin n × Fin n) → (Fin (2 * (M - 1) + 1) → Fin n × Fin n) :=
              fun f i => f ⟨i.1 + 2, by have := i.2; omega⟩
            have hInjT : Set.InjOn tailOf (G1 : Set _) := by
              intro f₁ hf₁ f₂ hf₂ hEq
              have h1 := Finset.mem_filter.mp hf₁; have h2 := Finset.mem_filter.mp hf₂
              have hb1 := (Finset.mem_filter.mp h1.1).2.2.1; have hb2 := (Finset.mem_filter.mp h2.1).2.2.1
              funext i
              by_cases h0 : i.1 = 0
              · have : i = spineSlot (0 : Fin (M + 1)) := Fin.ext (by simpa [spineSlot, jStart, jFinish] using h0); rw [this, hb1.2.1, hb2.2.1]
              · by_cases h1i : i.1 = 1
                · have : i = midSlot jStart := Fin.ext (by simpa [midSlot, jStart, jFinish] using h1i); rw [this, h1.2.2, h2.2.2]
                · have hT := congrFun hEq ⟨i.1 - 2, by have := i.2; omega⟩
                  dsimp only [tailOf] at hT
                  have hIdx : (⟨i.1 - 2 + 2, by have := i.2; omega⟩ : Fin (2 * M + 1)) = i := Fin.ext (by (try dsimp only); omega)
                  rwa [hIdx] at hT
            have hSub1 : G1.image tailOf ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₁).filter fun g =>
                ∀ i ∈ conFreeSlots r₁ ∅, IsSlotActiveAt st P₁ i (g i) := by
              intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
              rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfPin⟩
              rcases (Finset.mem_filter.mp hfG).2 with ⟨hInjF, hBdyF, hRegF, hB1F, hTripF, hDistF⟩
              have hT0 := (hTripF jStart).1; rw [show jStart.castSucc = (0 : Fin (M + 1)) from rfl, hBdyF.2.1, hfPin] at hT0
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
              · intro i₁ i₂ hEq; have := congrArg Fin.val (hInjF hEq); dsimp at this; exact Fin.ext (by (try dsimp only); omega)
              · refine ⟨hVal1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT0⟩,
                  by convert hBdyF.2.2 using 2 <;> exact Fin.ext (by (try dsimp [spineSlot, jStart, jFinish]) <;> omega), fun j ⟨haL, hbL⟩ => ?_⟩
                have hD := hDistF jStart ⟨j.1 + 1, by have := j.2; omega⟩
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                have hvL : f (spineSlot jStart.castSucc) ∈ bdyLinePts L₁ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [show jStart.castSucc = (0 : Fin (M + 1)) from rfl, hBdyF.2.1]; unfold Collinear; ring⟩
                have hz1L : f (spineSlot jStart.succ) ∈ bdyLinePts L₁ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT0⟩
                rcases hD with hC1 | hC2
                · exact hC1 (collinear_of_three_mem_bdyLinePts hVal1.1 hvL hz1L haL)
                · exact hC2 (collinear_of_three_mem_bdyLinePts hVal1.1 hvL hz1L hbL)
              · intro i hNP; simp only [ConResIdx.isPinnedSlot] at hNP
                exact hRegF ⟨i.1 + 2, by have := i.2; omega⟩ (by simp [ConResIdx.isPinnedSlot]; omega)
              · intro i₁ i₂ hne _
                exact hB1F ⟨i₁.1 + 2, by have := i₁.2; omega⟩ ⟨i₂.1 + 2, by have := i₂.2; omega⟩
                  (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                  (by simp [ConResIdx.isPinnedSlot]; omega)
              · intro j; exact hTripF ⟨j.1 + 1, by have := j.2; omega⟩
              · intro j₁ j₂ hne
                exact hDistF ⟨j₁.1 + 1, by have := j₁.2; omega⟩ ⟨j₂.1 + 1, by have := j₂.2; omega⟩
                  (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              · intro i hi
                have hNP := (Finset.mem_filter.mp hi).2.1; simp only [ConResIdx.isPinnedSlot] at hNP
                have hA := hfAct ⟨i.1 + 2, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by simp [ConResIdx.isPinnedSlot]; omega, fun j hj hEq => by
                    rw [Finset.mem_singleton.mp hj] at hEq; have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this; omega⟩)
                have hIff : (∃ j ∈ P₁, i = midSlot j) ↔ (∃ j ∈ P', (⟨i.1 + 2, by have := i.2; omega⟩ : Fin (2 * M + 1)) = midSlot j) := by
                  constructor
                  · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + 1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
                      Fin.ext (by dsimp [midSlot, jStart, jFinish]; omega)⟩
                  · rintro ⟨j, hj, hEq⟩
                    have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this
                    exact ⟨⟨j.1 - 1, by (try dsimp only); have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      by convert hj using 1 <;> exact Fin.ext (by dsimp [jStart, jFinish]; omega)⟩, Fin.ext (by dsimp [midSlot, jStart, jFinish]; omega)⟩
                unfold IsSlotActiveAt at hA ⊢; dsimp only [tailOf]; simp only [hIff]; exact hA
            have hCardLe : G1.card ≤ ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₁).filter fun g =>
                ∀ i ∈ conFreeSlots r₁ ∅, IsSlotActiveAt st P₁ i (g i)).card := by
              rw [← Finset.card_image_of_injOn hInjT]; exact Finset.card_le_card hSub1
            have hLive1 : ∀ i ∈ conFreeSlots r₁ ∅, ¬ (∃ j ∈ P₁, i = midSlot j) →
                paperRefinedCellIsLive p.R0 (band3RegionResCell (r₁.template.region i)) ∧
                k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r₁.template.region i)) := by
              intro i hi hNP
              have hNPi := (Finset.mem_filter.mp hi).2.1; simp only [ConResIdx.isPinnedSlot] at hNPi
              refine hLive' ⟨i.1 + 2, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by simp [ConResIdx.isPinnedSlot]; omega, fun j hj hEq => by
                  rw [Finset.mem_singleton.mp hj] at hEq; have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this; omega⟩) ?_
              rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this
              exact hNP ⟨⟨j.1 - 1, by (try dsimp only); have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by convert hj using 1 <;> exact Fin.ext (by dsimp [jStart, jFinish]; omega)⟩, Fin.ext (by dsimp [midSlot, jStart, jFinish]; omega)⟩
            have hCon1 := card_conRes_unpinned_active_le hn8 hRB2 (le_trans hRB2LeR hRLeN) hm (by omega) hCcon hCon
              r₁ ⟨hL1Live, hb'⟩ P₁ hLive1
            have hProd1 : (∏ i ∈ conFreeSlots r₁ ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r₁.pathLen P₁ r₁.template.region i) =
                ∏ i ∈ conFreeSlots (ConResIdx.tier0 a' b' T') {jStart}, slotWtAt hn M_dir RB2 k m_micro D₀ M P' T'.region i := by
              refine Finset.prod_bij (fun i _ => (⟨i.1 + 2, by have := i.2; omega⟩ : Fin (2 * M + 1)))
                (fun i hi => by
                  have hNP := (Finset.mem_filter.mp hi).2.1; simp only [ConResIdx.isPinnedSlot] at hNP
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot]; omega,
                    fun j hj hEq => by rw [Finset.mem_singleton.mp hj] at hEq; have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this; omega⟩)
                (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                (fun i hi => by
                  rcases Finset.mem_filter.mp hi with ⟨_, hNP, hiS⟩
                  simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, not_or] at hNP
                  have h1 : i.1 ≠ 1 := fun h => hiS jStart (Finset.mem_singleton_self _) (Fin.ext (by simpa [midSlot, jStart, jFinish] using h))
                  exact ⟨⟨i.1 - 2, by have := i.2; omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r₁, ConResIdx.isPinnedSlot, ConResIdx.pathLen]; omega,
                      fun _ h => (Finset.notMem_empty _ h).elim⟩, Fin.ext (by dsimp [jStart, jFinish]; omega)⟩)
                (fun i _ => by
                  have hIff : (∃ j ∈ P₁, i = midSlot j) ↔ (∃ j ∈ P', (⟨i.1 + 2, by have := i.2; omega⟩ : Fin (2 * M + 1)) = midSlot j) := by
                    constructor
                    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + 1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
                        Fin.ext (by dsimp [midSlot, jStart, jFinish]; omega)⟩
                    · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this
                      exact ⟨⟨j.1 - 1, by (try dsimp only); have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        by convert hj using 1 <;> exact Fin.ext (by dsimp [jStart, jFinish]; omega)⟩, Fin.ext (by dsimp [midSlot, jStart, jFinish]; omega)⟩
                  unfold slotWtAt; simp only [hIff, r₁, ConResIdx.template, T₁])
            have hFlRat : conResGeoFloor r₁ ≤ (2 / (RB2 : ℝ)) * (conResGeoFloor (ConResIdx.tier0 a' b' T') / (n : ℝ)) := by
              unfold r₁ conResGeoFloor
              have hPow : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) =
                  ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 3) := by
                rw [← pow_succ', show M - 3 + 1 = M - 2 by omega]
              rw [hPow]
              have hh1 : (RB2 : ℝ) ≤ (bdyLineHeight L₁ : ℝ) + 1 := by exact_mod_cast le_trans hVal1.2.1.le (Nat.le_succ _)
              have hDiv : 2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1) ≤ 2 * (n : ℝ) / (RB2 : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hRB2Pos hh1
              have hCoreNN : 0 ≤ 500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
                  (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 3) := by positivity
              calc _ ≤ (2 * (n : ℝ) / (RB2 : ℝ)) *
                    (500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
                      (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 3)) := by
                    have := mul_le_mul_of_nonneg_right hDiv hCoreNN; linarith
                _ ≤ (2 * (n : ℝ) / (RB2 : ℝ)) * Real.log (n : ℝ) *
                    (500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
                      (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 3)) := by
                    have := mul_le_mul_of_nonneg_left hLogGe1 (show 0 ≤ 2 * (n : ℝ) / (RB2 : ℝ) by positivity)
                    have := mul_le_mul_of_nonneg_right this hCoreNN; linarith
                _ = _ := by field_simp [hnPos.ne', hRB2Pos.ne'] <;> ring
            dsimp only at hCon1
            rw [hProd1] at hCon1
            refine le_trans (le_trans (by exact_mod_cast hCardLe) hCon1) ?_
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
            have hStep1 := mul_le_mul_of_nonneg_left hFlRat (show 0 ≤ (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) by positivity)
            have hStep2 := mul_le_mul_of_nonneg_right hCpinCon (show 0 ≤ (1 / (RB2 : ℝ)) * (conResGeoFloor (ConResIdx.tier0 a' b' T') / (n : ℝ)) by unfold conResGeoFloor; positivity)
            refine hStep1.trans ?_
            convert hStep2 using 1 <;> ring
          by_cases h0In : jStart ∈ S
          · have hSEq : S = {jStart} := by
              ext j; simp only [Finset.mem_singleton]; constructor
              · intro hj; rcases hSOnly j hj with h0 | hL
                · exact Fin.ext h0
                · exact (hBoth ⟨h0In, (show j = jFinish from Fin.ext hL) ▸ hj⟩).elim
              · rintro rfl; exact h0In
            subst hSEq
            have hH' : bdyLineHeight (v, ψ jStart) ≤ R_bdy := by
              by_contra hGt; exact hH0 ⟨Finset.mem_singleton_self _, Nat.lt_of_not_ge hGt⟩
            have h1 := hOneCase v z T P_old (ψ jStart) hBdyLive.2 hH' hLive
            simpa only [F, ConResIdx.template, Finset.card_singleton, pow_one, Finset.mem_singleton, forall_eq] using h1
          · have hLIn : jFinish ∈ S := h0OrLast.resolve_left h0In
            have hSEq : S = {jFinish} := by
              ext j; simp only [Finset.mem_singleton]; constructor
              · intro hj; rcases hSOnly j hj with h0 | hL
                · exact (h0In ((show j = jStart from Fin.ext h0) ▸ hj)).elim
                · exact Fin.ext hL
              · rintro rfl; exact hLIn
            subst hSEq
            have hH' : bdyLineHeight (z, ψ jFinish) ≤ R_bdy := by
              by_contra hGt; exact hHL ⟨Finset.mem_singleton_self _, Nat.lt_of_not_ge hGt⟩
            -- Reverse `tier0 v z T` into `tier0 z v T_r` and apply `hOneCase`!
            let P_r : Finset (Fin M) := Finset.univ.filter fun j => (⟨M - 1 - j.1, by have := j.2; omega⟩ : Fin M) ∈ P_old
            let T_r : Band3PathTemplateRes p.R0 M_dir m_micro D₀ M :=
              { midPlaced := fun j => decide (j ∈ P_r)
                region := fun i => T.region ⟨2 * M - i.1, by have := i.2; omega⟩
                sig := fun i => T.sig ⟨2 * M - i.1, by have := i.2; omega⟩ }
            have hPathRev : (ConResIdx.tier0 z v T_r).pathLen = M := rfl
            let revF : (Fin (2 * M + 1) → Fin n × Fin n) → (Fin (2 * M + 1) → Fin n × Fin n) :=
              fun f i => f ⟨2 * M - i.1, by have := i.2; omega⟩
            have hRevInj : Function.Injective revF := fun f₁ f₂ h => by
              funext i; have := congrFun h ⟨2 * M - i.1, by have := i.2; omega⟩; dsimp only [revF] at this
              have hId : (⟨2 * M - (2 * M - i.1), by have := i.2; omega⟩ : Fin (2 * M + 1)) = i := Fin.ext (by (try dsimp only); have := i.2; omega)
              rwa [hId] at this
            have hSubR : F.image revF ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 z v T_r)).filter fun g =>
                (∀ i ∈ conFreeSlots (ConResIdx.tier0 z v T_r) {jStart}, IsSlotActiveAt st P_r i (g i)) ∧
                g (midSlot jStart) = ψ jFinish := by
              intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
              rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfPin⟩
              rcases (Finset.mem_filter.mp hfG).2 with ⟨hInjF, hBdyF, hRegF, hB1F, hTripF, hDistF⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
              · intro i₁ i₂ hEq; have := congrArg Fin.val (hInjF hEq); dsimp at this; have := i₁.2; have := i₂.2; exact Fin.ext (by (try dsimp only); omega)
              · exact ⟨hBdyF.1.symm, by convert hBdyF.2.2 using 2 <;> exact Fin.ext (by (try dsimp [spineSlot, jStart, jFinish]) <;> omega),
                  by convert hBdyF.2.1 using 2 <;> exact Fin.ext (by (try dsimp [spineSlot, jStart, jFinish]) <;> omega)⟩
              · intro i hNP; simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, not_or] at hNP
                exact hRegF ⟨2 * M - i.1, by have := i.2; omega⟩ (by simp [ConResIdx.isPinnedSlot]; have := i.2; omega)
              · intro i₁ i₂ hne hNP
                rw [bdyLineHeight_symm]
                exact hB1F ⟨2 * M - i₂.1, by have := i₂.2; omega⟩ ⟨2 * M - i₁.1, by have := i₁.2; omega⟩
                  (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := i₁.2; have := i₂.2; omega)))
                  (by intro ⟨h2, h1⟩; apply hNP; simp only [ConResIdx.isPinnedSlot] at h1 h2 ⊢; have := i₁.2; have := i₂.2; omega)
              · intro j
                have hT := hTripF ⟨M - 1 - j.1, by have := j.2; omega⟩
                have h1 : revF f (spineSlot j.castSucc) = f (spineSlot (⟨M - 1 - j.1, by have := j.2; omega⟩ : Fin M).succ) := by
                  dsimp [revF, spineSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j.2; omega)
                have h2 : revF f (midSlot j) = f (midSlot ⟨M - 1 - j.1, by have := j.2; omega⟩) := by
                  dsimp [revF, midSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j.2; omega)
                have h3 : revF f (spineSlot j.succ) = f (spineSlot (⟨M - 1 - j.1, by have := j.2; omega⟩ : Fin M).castSucc) := by
                  dsimp [revF, spineSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j.2; omega)
                rw [h1, h2, h3, bdyLineHeight_symm]; exact ⟨collinear_rev hT.1, hT.2⟩
              · intro j₁ j₂ hne
                have hD := hDistF ⟨M - 1 - j₁.1, by have := j₁.2; omega⟩ ⟨M - 1 - j₂.1, by have := j₂.2; omega⟩
                  (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := j₁.2; have := j₂.2; omega)))
                have h1 : revF f (spineSlot j₁.castSucc) = f (spineSlot (⟨M - 1 - j₁.1, by have := j₁.2; omega⟩ : Fin M).succ) := by
                  dsimp [revF, spineSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j₁.2; omega)
                have h2 : revF f (spineSlot j₁.succ) = f (spineSlot (⟨M - 1 - j₁.1, by have := j₁.2; omega⟩ : Fin M).castSucc) := by
                  dsimp [revF, spineSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j₁.2; omega)
                have h3 : revF f (spineSlot j₂.castSucc) = f (spineSlot (⟨M - 1 - j₂.1, by have := j₂.2; omega⟩ : Fin M).succ) := by
                  dsimp [revF, spineSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j₂.2; omega)
                have h4 : revF f (spineSlot j₂.succ) = f (spineSlot (⟨M - 1 - j₂.1, by have := j₂.2; omega⟩ : Fin M).castSucc) := by
                  dsimp [revF, spineSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j₂.2; omega)
                rw [h1, h2, h3, h4]
                rcases hD with hA | hB
                · right; intro hC; apply hA; unfold Collinear at hC ⊢; linarith
                · left; intro hC; apply hB; unfold Collinear at hC ⊢; linarith
              · intro i hi
                rcases Finset.mem_filter.mp hi with ⟨_, hNP, hiS⟩
                simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, not_or] at hNP
                have hA := hfAct ⟨2 * M - i.1, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by simp [ConResIdx.isPinnedSlot]; have := i.2; omega, fun j hj hEq => by
                    rw [Finset.mem_singleton.mp hj] at hEq
                    exact hiS jStart (Finset.mem_singleton_self _)
                      (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this ⊢; have := i.2; omega))⟩)
                have hIff : (∃ j ∈ P_r, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨2 * M - i.1, by have := i.2; omega⟩ : Fin (2 * M + 1)) = midSlot j) := by
                  constructor
                  · rintro ⟨j, hj, rfl⟩; exact ⟨⟨M - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
                      Fin.ext (by dsimp [midSlot, jStart, jFinish]; have := j.2; omega)⟩
                  · rintro ⟨j, hj, hEq⟩; exact ⟨⟨M - 1 - j.1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      by convert hj using 1 <;> congr 1 <;> (try dsimp) <;> have := j.2 <;> omega⟩,
                      Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this ⊢; have := i.2; have := j.2; omega)⟩
                unfold IsSlotActiveAt at hA ⊢; dsimp only [revF]; simp only [hIff]; exact hA
              · convert hfPin jFinish (Finset.mem_singleton_self _) using 2 <;>
                  exact Fin.ext (by dsimp [midSlot, jStart, jFinish]; omega)
            have hLiveR : ∀ i ∈ conFreeSlots (ConResIdx.tier0 z v T_r) {jStart}, ¬ (∃ j ∈ P_r, i = midSlot j) →
                paperRefinedCellIsLive p.R0 (band3RegionResCell (T_r.region i)) ∧
                k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (T_r.region i)) := by
              intro i hi hNP
              rcases Finset.mem_filter.mp hi with ⟨_, hNPi, hiS⟩
              simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, not_or] at hNPi
              refine hLive ⟨2 * M - i.1, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by simp [ConResIdx.isPinnedSlot]; have := i.2; omega, fun j hj hEq => by
                  rw [Finset.mem_singleton.mp hj] at hEq
                  exact hiS jStart (Finset.mem_singleton_self _)
                    (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this ⊢; have := i.2; omega))⟩) ?_
              rintro ⟨j, hj, hEq⟩
              exact hNP ⟨⟨M - 1 - j.1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by convert hj using 1 <;> congr 1 <;> (try dsimp) <;> have := j.2 <;> omega⟩,
                Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this ⊢; have := i.2; have := j.2; omega)⟩
            have h1 := hOneCase z v T_r P_r (ψ jFinish) hBdyLive.1 hH' hLiveR
            have hCardLe := (Finset.card_image_of_injOn (s := F) hRevInj.injOn).symm.le.trans (Finset.card_le_card hSubR)
            have hProdR : (∏ i ∈ conFreeSlots (ConResIdx.tier0 z v T_r) {jStart},
                  slotWtAt hn M_dir RB2 k m_micro D₀ M P_r T_r.region i) =
                ∏ i ∈ conFreeSlots (ConResIdx.tier0 v z T) {jFinish},
                  slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
              refine Finset.prod_bij (fun i _ => (⟨2 * M - i.1, by have := i.2; omega⟩ : Fin (2 * M + 1)))
                (fun i hi => by
                  rcases Finset.mem_filter.mp hi with ⟨_, hNPi, hiS⟩; simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, not_or] at hNPi
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot]; have := i.2; omega,
                    fun j hj hEq => by rw [Finset.mem_singleton.mp hj] at hEq
                                       exact hiS jStart (Finset.mem_singleton_self _)
                                         (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this ⊢; have := i.2; omega))⟩)
                (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := a.2; have := b.2; omega))
                (fun i hi => by
                  rcases Finset.mem_filter.mp hi with ⟨_, hNPi, hiS⟩; simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, not_or] at hNPi
                  exact ⟨⟨2 * M - i.1, by (try dsimp only); have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by simp [ConResIdx.isPinnedSlot]; have := i.2; omega, fun j hj hEq => by
                      rw [Finset.mem_singleton.mp hj] at hEq
                      exact hiS jFinish (Finset.mem_singleton_self _)
                        (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this ⊢; have := i.2; omega))⟩,
                    Fin.ext (by dsimp; have := i.2; omega)⟩)
                (fun i _ => by
                  have hIff : (∃ j ∈ P_r, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨2 * M - i.1, by have := i.2; omega⟩ : Fin (2 * M + 1)) = midSlot j) := by
                    constructor
                    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨M - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
                        Fin.ext (by dsimp [midSlot, jStart, jFinish]; have := j.2; omega)⟩
                    · rintro ⟨j, hj, hEq⟩; exact ⟨⟨M - 1 - j.1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        by convert hj using 1 <;> congr 1 <;> (try dsimp) <;> have := j.2 <;> omega⟩,
                        Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot, jStart, jFinish] at this ⊢; have := i.2; have := j.2; omega)⟩
                  unfold slotWtAt; simp only [hIff, T_r])
            have hFlEq : conResGeoFloor (ConResIdx.tier0 z v T_r) = conResGeoFloor (ConResIdx.tier0 v z T) := rfl
            rw [hProdR, hFlEq] at h1
            simpa only [ConResIdx.template, Finset.card_singleton, pow_one] using le_trans (by exact_mod_cast hCardLe) h1

set_option maxHeartbeats 9000000 in
private theorem card_conBase_pin_tier1_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hCon : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (L₁ : Band3BdyLineIdx n) (z : Fin n × Fin n)
    (T : Band3PathTemplateRes certScheduleBaseActual.R0 M_dir m_micro D₀ (M - 1))
    (hBdyLive : (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed)
    (P_old S : Finset (Fin (M - 1))) (hSNE : S.Nonempty)
    (hLive : ∀ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) S, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (T.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (T.region i)))
    (ψ : Fin (M - 1) → Fin n × Fin n) :
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
    let C_pin : ℝ := max
      ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2)
      (40000 * (max 64 C_stk1) ^ M)
    (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T)).filter fun f =>
        (∀ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) S, IsSlotActiveAt st P_old i (f i)) ∧
        (∀ j ∈ S, f (midSlot j) = ψ j)).card : ℝ) ≤
      C_pin * (1 / (RB2 : ℝ)) *
        (conResGeoFloor (ConResIdx.tier1 L₁ z T) / ((n : ℝ) ^ S.card)) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) S, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
  intro hn D C_pin
  let p := certScheduleBaseActual
  have _hpLblk : p.Lblk = certScheduleBaseActual.Lblk := rfl
  have _hpMstk : p.Mstk = certScheduleBaseActual.Mstk := rfl
  have _hpKpin : p.Kpin = certScheduleBaseActual.Kpin := rfl
  have _hpMaux : p.Maux = certScheduleBaseActual.Maux := rfl
  have _hpMaux60 : 60 ≤ p.Maux := p.Maux_ge_60
  set C_w : ℝ := max 64 C_stk1
  have hM60 : 60 ≤ M := le_trans p.Maux_ge_60 hMLo
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hRPos : (0 : ℝ) < (R_bdy : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hRB2 hRB2LeR)
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hTau1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := one_le_tauMax_of_pos (by nlinarith)
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCpinCon : (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2 ≤ C_pin := le_max_left _ _
  have hCpinWalk : 40000 * C_w ^ M ≤ C_pin := le_max_right _ _
  have hCpinNN : 0 ≤ C_pin := le_trans (by positivity) hCpinWalk
  -- Key asymptotic ratios from `hRB2Bound`, `hRbdyLo`, `hRbdyHi`:
  have hSave95 : (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos]
    calc (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) * (RB2 : ℝ)
        ≤ (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) :=
          mul_le_mul_of_nonneg_left hRB2Bound (Real.rpow_pos_of_pos hnPos _).le
      _ = (n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = 1 := Real.rpow_zero _
  have hSave75 : (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
    rw [← Real.rpow_add hnPos]
    have h1 : (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0 + (5 / 1000 : ℝ) * certEps0) * (RB2 : ℝ) ≤ 1 :=
      calc _ ≤ (n : ℝ) ^ (-(75 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) := by
            rw [show -(755 / 1000 : ℝ) * certEps0 + (5 / 1000 : ℝ) * certEps0 = -(75 / 100 : ℝ) * certEps0 by ring]
            exact mul_le_mul_of_nonneg_left hRB2Bound (Real.rpow_pos_of_pos hnPos _).le
        _ = (n : ℝ) ^ (-(56 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
        _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = 1 := Real.rpow_zero _
    exact (le_div_iff₀ hRB2Pos).mpr h1
  have hSaveRbdy : (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) / (R_bdy : ℝ) ≤ 2 / (RB2 : ℝ) := by
    rw [div_le_div_iff₀ hRPos hRB2Pos]
    calc (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * (RB2 : ℝ)
        ≤ (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) :=
          mul_le_mul_of_nonneg_left hRB2Bound (Real.rpow_pos_of_pos hnPos _).le
      _ = (n : ℝ) ^ ((195 / 1000 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ ≤ 2 * (R_bdy : ℝ) := by linarith
  have hBdyHLe : ∀ L : Band3BdyLineIdx n, IsValidBdyLine RB2 R_bdy L →
      (bdyLineHeight L : ℝ) + 1 ≤ 2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := fun L hVal => by
    have h1 : (bdyLineHeight L : ℝ) ≤ (R_bdy : ℝ) := by exact_mod_cast hVal.2.2
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := Real.one_le_rpow hn1 (by positivity)
    linarith
  have hFloorPos : 0 ≤ conResGeoFloor (ConResIdx.tier1 L₁ z T) := by
    simp only [conResGeoFloor] <;> positivity
  set F := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T)).filter fun f =>
    (∀ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) S, IsSlotActiveAt st P_old i (f i)) ∧ (∀ j ∈ S, f (midSlot j) = ψ j)
  by_cases hFEmp : F = ∅
  · rw [hFEmp, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCpinNN (by positivity)) (by positivity))
      (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFEmp
  -- Common `geoSegResFamily` projection helper for fixed endpoints `(a, b)`:
  have hSegSub : ∀ (a b : Fin n × Fin n),
      (F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a ∧ f (spineSlot (Fin.last (M - 1))) = b) ⊆
      (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ (M - 1) a b T.region).filter fun f =>
        (∀ i ∈ segFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧ (∀ j ∈ S, f (midSlot j) = ψ j) := fun a b f hf => by
    rcases Finset.mem_filter.mp hf with ⟨hfF, hfa, hfb⟩
    rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, hfPin⟩
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, _, hTrip, hDist⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, hInj, hfa, hfb, ?_, hTrip, hDist⟩, ?_, hfPin⟩
    · intro i hi0 hiL
      refine hReg i ?_
      simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hi0 hiL ⊢ <;> omega
    · intro i hi; refine hfAct i ?_
      rcases Finset.mem_filter.mp hi with ⟨_, hi0, hiL, hiS⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hiS⟩
      simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hi0 hiL ⊢ <;> omega
  -- Helper: check `tier1` cone-closing (`0 ∈ S`) and `tier2` cone-closing (`0 ∈ S` or `m-1 ∈ S`):
  have hConePeel := card_conSeg_midpoint_cone_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy hLogGe1 hSave75 hBdyHLe
  -- Helper: high-slope endpoint peel on `(a, u_0, z_1)` when `R_bdy < bdyLineHeight (a, u_0)`!
  have hHighPeel := card_conSeg_midpoint_high_slope_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy hLogGe1 hSaveRbdy
  -- Helper: reverse a `geoSegResFamily` segment to flip endpoint `m' - 1` to `0`:
  have hRevSeg := card_conSeg_reverse_midpoint hn hm (k := k) (st := st) (RB2 := RB2) (M_dir := M_dir) (D₀ := D₀)
  try dsimp only [ConResIdx.pathLen, ConResIdx.template] at *
  let m1 := M - 1
  have hPath1 : (ConResIdx.tier1 L₁ z T).pathLen = m1 := rfl
  have hVal1 : IsValidBdyLine RB2 R_bdy L₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.1.1
  have hFloorEq := conResGeoFloor_eq_norm (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro)
    (D₀ := D₀) (M := M) hn (by omega) (ConResIdx.tier1 L₁ z T)
  dsimp only [ConResIdx.pathLen] at hFloorEq
  have hFloorGe : ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / (n : ℝ) ^ 2) ≤
      conResGeoFloor (ConResIdx.tier1 L₁ z T) := by
    rw [hFloorEq]
    have hCore : 0 ≤ ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / (n : ℝ) ^ 2) := by positivity
    have hAlg : 2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1) *
        (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / (n : ℝ) ^ 2)) =
        (1000 * (tauMax (4 * n ^ 2) : ℝ)) *
        (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / (n : ℝ) ^ 2)) := by ring
    rw [hAlg]; nlinarith
  have h0Free : (spineSlot (0 : Fin (m1 + 1))) ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot, spineSlot]; omega,
      fun j _ h => by have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega⟩
  have hProdSplit0 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin (m1 + 1))))) *
      (∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old T.region i) =
      ∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) S, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old T.region i := by
    have hEq : conFreeSlots (ConResIdx.tier1 L₁ z T) S = insert (spineSlot (0 : Fin (m1 + 1))) (segFreeSlots S) := by
      ext i
      constructor
      · intro hi
        rcases mem_filter_any.mp hi with ⟨_, hiL, hiS⟩
        change i.1 ≠ 2 * m1 at hiL
        by_cases h0 : i.1 = 0
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by simpa [spineSlot] using h0)))
        · exact Finset.mem_insert.mpr (Or.inr (mem_filter_any.mpr ⟨Finset.mem_univ _, h0, hiL, hiS⟩))
      · intro hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · refine mem_filter_any.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · change (spineSlot (0 : Fin (m1 + 1))).1 ≠ 2 * m1
            simp [spineSlot] <;> omega
          · intro j _ h
            have hVal := congrArg Fin.val h
            dsimp [spineSlot, midSlot] at hVal
            omega
        · rcases mem_filter_any.mp hi with ⟨_, _, hiL, hiS⟩
          exact mem_filter_any.mpr ⟨Finset.mem_univ _, hiL, hiS⟩
    rw [hEq, Finset.prod_insert (by simp [segFreeSlots, spineSlot]), slotWtAt_spineSlot]
  by_cases hInt : ∃ jStar ∈ S, 1 ≤ jStar.1 ∧ jStar.1 + 1 < m1
  · -- Tier-1 Case A: Interior pin → sum `card_conSeg_pin_interior_le` over `a ∈ st.openSet ∩ bdyLinePts L₁ ∩ reg(0)`!
    have hL0 := hLive (spineSlot 0) h0Free (by rintro ⟨j, _, h⟩; have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega)
    set A0 := (st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot 0))).filter (· ≠ z)
    have hA0Bd : (A0.card : ℝ) ≤ 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0))) :=
      le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
        (open_bdyLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy hVal1 _ (by simpa only [ConResIdx.template] using hL0.1) (by simpa only [ConResIdx.template] using hL0.2))
    have hPart : (F.card : ℝ) ≤ ∑ a ∈ A0, ((F.filter fun f => f (spineSlot (0 : Fin (m1 + 1))) = a ∧ f (spineSlot (Fin.last m1)) = z).card : ℝ) := by
      have hSub : F ⊆ A0.biUnion fun a => F.filter fun f => f (spineSlot (0 : Fin (m1 + 1))) = a ∧ f (spineSlot (Fin.last m1)) = z := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
        have hG := (Finset.mem_filter.mp hfG).2
        have haOp : f (spineSlot 0) ∈ st.openSet := (isSlotActiveAt_spineSlot st P_old 0 _).mp (hfAct _ h0Free)
        have haz : f (spineSlot 0) ≠ z := fun h => by
          have := congrArg Fin.val (hG.1 (h.trans hG.2.1.2.2.1.symm)); dsimp [spineSlot] at this; omega
        refine Finset.mem_biUnion.mpr ⟨f (spineSlot 0), Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
          ⟨haOp, hG.2.1.2.1⟩, by simpa only [ConResIdx.template] using hG.2.2.1 (spineSlot 0) (by simp [ConResIdx.isPinnedSlot, spineSlot]; omega)⟩, haz⟩,
          Finset.mem_filter.mpr ⟨hf, rfl, hG.2.1.2.2.1⟩⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hFib : ∀ a ∈ A0, ((F.filter fun f => f (spineSlot (0 : Fin (m1 + 1))) = a ∧ f (spineSlot (Fin.last m1)) = z).card : ℝ) ≤
        (C_w ^ m1) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
          ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
          ∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old T.region i := fun a ha => by
      have haz : a ≠ z := (Finset.mem_filter.mp ha).2
      have haNP : a ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp ha).1).1).1
      refine le_trans (by exact_mod_cast (by simpa only [ConResIdx.template, ConResIdx.pathLen] using Finset.card_le_card (hSegSub a z)))
        (card_conSeg_pin_interior_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt
          hQSlLo hMomMicro hMomBdy (m := m1) (by omega) (by omega) haz haNP hBdyLive.2 P_old S hInt T.region
          (fun i hi => by simpa only [ConResIdx.template] using hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp [ConResIdx.isPinnedSlot]; exact (Finset.mem_filter.mp hi).2.2.1, (Finset.mem_filter.mp hi).2.2.2⟩)) ψ)
    calc (F.card : ℝ)
        ≤ (A0.card : ℝ) * ((C_w ^ m1) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
            ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
            ∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old T.region i) := by
          refine le_trans (le_trans hPart (Finset.sum_le_sum hFib)) ?_; rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0)))) *
            ((C_w ^ m1) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
            ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
            ∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old T.region i) :=
          mul_le_mul_of_nonneg_right hA0Bd (mul_nonneg (by positivity)
            (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
      _ = (192 * C_w ^ m1) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
            ((((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / (n : ℝ) ^ 2)) / (n : ℝ) ^ S.card) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) S, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old T.region i := by
          rw [← hProdSplit0]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
          have hC1 : 192 * C_w ^ m1 ≤ C_pin := by
            have : C_w ^ m1 ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
            linarith [hCpinWalk, show (0 : ℝ) ≤ C_w ^ M by positivity]
          exact mul_le_mul (mul_le_mul hC1 hSave95 (by positivity) hCpinNN)
            (div_le_div_of_nonneg_right hFloorGe (by positivity)) (by positivity) (by positivity)
  · push Not at hInt
    have hSOnly : ∀ j ∈ S, j.1 = 0 ∨ j.1 = m1 - 1 := fun j hj => by
      have := j.2; by_contra hN; push Not at hN; exact absurd (hInt j hj (by omega)) (by omega)
    by_cases h0In : (⟨0, by omega⟩ : Fin m1) ∈ S
    · -- Tier-1 Case B1: `0 ∈ S` → `hConePeel`!
      have hCone := hConePeel L₁ hVal1 m1 (by omega) (by omega) z hBdyLive.2 P_old S h0In T.region
        (fun i hiL hiS => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot]; exact hiL, hiS⟩)) ψ
      try dsimp only at hCone
      refine le_trans (le_trans ?_ hCone) ?_
      · apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfPin⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hBdy, hReg, _, hTrip, hDist⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInj, hBdy.2.1, hBdy.2.2.1, hBdy.2.2.2 ⟨0, by (try dsimp only); omega⟩,
          fun i hiL => hReg i (by simp [ConResIdx.isPinnedSlot]; exact hiL), hTrip, hDist,
          fun i hiL hiS => hfAct i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot]; exact hiL, hiS⟩),
          hfPin⟩
      · have hDomEq : (Finset.univ : Finset (Fin (2 * m1 + 1))).filter (fun i => i.1 ≠ 2 * m1 ∧ ∀ j ∈ S, i ≠ midSlot j) =
            conFreeSlots (ConResIdx.tier1 L₁ z T) S := by
          apply filter_eq_of_iff_any
          intro i _
          rfl
        rw [hDomEq]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
        have hC1 : 6 * C_w ^ (m1 - 1) ≤ C_pin := by
          have : C_w ^ (m1 - 1) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
          linarith [hCpinWalk, show (0 : ℝ) ≤ C_w ^ M by positivity]
        calc 6 * C_w ^ (m1 - 1) * (1 / (RB2 : ℝ)) * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
              ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / (n : ℝ) ^ 2) / (n : ℝ) ^ S.card)
            = (6 * C_w ^ (m1 - 1)) * (1 / (RB2 : ℝ)) *
                ((((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / (n : ℝ) ^ 2)) / (n : ℝ) ^ S.card) := by ring
          _ ≤ C_pin * (1 / (RB2 : ℝ)) * (conResGeoFloor (ConResIdx.tier1 L₁ z T) / (n : ℝ) ^ S.card) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hC1 (by positivity))
                (div_le_div_of_nonneg_right hFloorGe (by positivity)) (by positivity) (by positivity)
    · -- Tier-1 Case B2: `S = {m1 - 1}`! Split on `bdyLineHeight (ψ (m1 - 1), z) ≤ R_bdy`:
      have hSEq : S = {⟨m1 - 1, by omega⟩} := by
        rcases hSNE with ⟨j₀, hj₀⟩
        ext j; simp only [Finset.mem_singleton]; constructor
        · intro hj; rcases hSOnly j hj with h0 | hL
          · exact (h0In ((show j = (⟨0, by omega⟩ : Fin m1) from Fin.ext h0) ▸ hj)).elim
          · exact Fin.ext hL
        · rintro rfl; rcases hSOnly j₀ hj₀ with h0 | hL
          · exact (h0In ((show j₀ = (⟨0, by omega⟩ : Fin m1) from Fin.ext h0) ▸ hj₀)).elim
          · exact (show j₀ = (⟨m1 - 1, by omega⟩ : Fin m1) from Fin.ext hL) ▸ hj₀
      subst hSEq
      set L₂ : Band3BdyLineIdx n := (ψ ⟨m1 - 1, by omega⟩, z)
      by_cases hH2High : R_bdy < bdyLineHeight L₂
      · -- High-slope right peel: sum over `a ∈ A0` and reverse each segment to apply `hHighPeel`!
        have hL0 := hLive (spineSlot 0) h0Free (by rintro ⟨j, _, h⟩; have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega)
        set A0 := (st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot 0))).filter (· ≠ z)
        have hA0Bd : (A0.card : ℝ) ≤ 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0))) :=
          le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
            (open_bdyLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy hVal1 _ (by simpa only [ConResIdx.template] using hL0.1) (by simpa only [ConResIdx.template] using hL0.2))
        have hPart : (F.card : ℝ) ≤ ∑ a ∈ A0, ((F.filter fun f => f (spineSlot (0 : Fin (m1 + 1))) = a ∧ f (spineSlot (Fin.last m1)) = z).card : ℝ) := by
          have hSub : F ⊆ A0.biUnion fun a => F.filter fun f => f (spineSlot (0 : Fin (m1 + 1))) = a ∧ f (spineSlot (Fin.last m1)) = z := by
            intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
            have hG := (Finset.mem_filter.mp hfG).2
            have haOp : f (spineSlot 0) ∈ st.openSet := (isSlotActiveAt_spineSlot st P_old 0 _).mp (hfAct _ h0Free)
            have haz : f (spineSlot 0) ≠ z := fun h => by
              have := congrArg Fin.val (hG.1 (h.trans hG.2.1.2.2.1.symm)); dsimp [spineSlot] at this; omega
            refine Finset.mem_biUnion.mpr ⟨f (spineSlot 0), Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
              ⟨haOp, hG.2.1.2.1⟩, by simpa only [ConResIdx.template] using hG.2.2.1 (spineSlot 0) (by simp [ConResIdx.isPinnedSlot, spineSlot]; omega)⟩, haz⟩,
              Finset.mem_filter.mpr ⟨hf, rfl, hG.2.1.2.2.1⟩⟩
          exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
        have hFib : ∀ a ∈ A0, ((F.filter fun f => f (spineSlot (0 : Fin (m1 + 1))) = a ∧ f (spineSlot (Fin.last m1)) = z).card : ℝ) ≤
            192 * (C_w ^ (m1 - 1)) * (1 / (RB2 : ℝ)) *
              ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / ((n : ℝ) ^ 2)) / (n : ℝ)) *
              ∏ i ∈ segFreeSlots {⟨m1 - 1, by omega⟩}, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old T.region i := fun a ha => by
          have haz : a ≠ z := (Finset.mem_filter.mp ha).2
          have haNP : a ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp ha).1).1).1
          obtain ⟨hRevCard, hRevS, hRevProd⟩ := hRevSeg m1 a z P_old {⟨m1 - 1, by omega⟩} T.region ψ
          let P_r : Finset (Fin m1) := Finset.univ.filter fun j => (⟨m1 - 1 - j.1, by have := j.2; omega⟩ : Fin m1) ∈ P_old
          let S_r : Finset (Fin m1) := Finset.univ.filter fun j => (⟨m1 - 1 - j.1, by have := j.2; omega⟩ : Fin m1) ∈ ({⟨m1 - 1, by omega⟩} : Finset (Fin m1))
          let reg_r : Fin (2 * m1 + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => T.region ⟨2 * m1 - i.1, by have := i.2; omega⟩
          let ψ_r : Fin m1 → Fin n × Fin n := fun j => ψ ⟨m1 - 1 - j.1, by have := j.2; omega⟩
          have h0Sr : (⟨0, by omega⟩ : Fin m1) ∈ S_r :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mpr (Fin.ext (by (try dsimp) <;> omega))⟩
          have hLiveR : ∀ i ∈ segFreeSlots S_r, ¬ (∃ j ∈ P_r, i = midSlot j) →
              paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_r i)) ∧
              k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_r i)) := by
            intro i hi hNP
            rcases Finset.mem_filter.mp hi with ⟨_, hi0, hiL, hiS⟩
            refine hLive ⟨2 * m1 - i.1, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [ConResIdx.isPinnedSlot]; omega, fun j hj hEq => by
                rw [Finset.mem_singleton.mp hj] at hEq
                exact hiS ⟨0, by omega⟩ h0Sr (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; have := i.2; omega))⟩) ?_
            rintro ⟨j, hj, hEq⟩
            exact hNP ⟨⟨m1 - 1 - j.1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by convert hj using 1; exact Fin.ext (by (try dsimp) <;> have := j.2 <;> omega)⟩,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; have := i.2; have := j.2; omega)⟩
          have hHP := hHighPeel m1 (by omega) (by omega) z a haz.symm haNP P_r S_r h0Sr reg_r hLiveR ψ_r
            (by rw [bdyLineHeight_symm]; convert hH2High using 2 <;> (try dsimp [ψ_r]) <;> congr 1 <;> exact Fin.ext (by (try dsimp only); omega))
          rw [hRevS, Finset.card_singleton, pow_one, hRevProd] at hHP
          exact le_trans (by exact_mod_cast le_trans (Finset.card_le_card (hSegSub a z)) hRevCard) hHP
        rw [Finset.card_singleton, pow_one]
        calc (F.card : ℝ)
            ≤ (A0.card : ℝ) * (192 * (C_w ^ (m1 - 1)) * (1 / (RB2 : ℝ)) *
                ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / ((n : ℝ) ^ 2)) / (n : ℝ)) *
                ∏ i ∈ segFreeSlots {⟨m1 - 1, by omega⟩}, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old T.region i) := by
              refine le_trans (le_trans hPart (Finset.sum_le_sum hFib)) ?_; rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0)))) *
                (192 * (C_w ^ (m1 - 1)) * (1 / (RB2 : ℝ)) *
                ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / ((n : ℝ) ^ 2)) / (n : ℝ)) *
                ∏ i ∈ segFreeSlots {⟨m1 - 1, by omega⟩}, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old T.region i) :=
              mul_le_mul_of_nonneg_right hA0Bd (mul_nonneg (by positivity)
                (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
          _ = (36864 * C_w ^ (m1 - 1)) * (1 / (RB2 : ℝ)) *
                ((((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m1 / (n : ℝ) ^ 2)) / (n : ℝ)) *
                ∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) {⟨m1 - 1, by omega⟩}, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old T.region i := by
              rw [← hProdSplit0]; ring
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
              have hC1 : 36864 * C_w ^ (m1 - 1) ≤ C_pin := by
                have : C_w ^ (m1 - 1) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
                linarith [hCpinWalk, show (0 : ℝ) ≤ C_w ^ M by positivity]
              exact mul_le_mul (mul_le_mul_of_nonneg_right hC1 (by positivity))
                (div_le_div_of_nonneg_right hFloorGe (by positivity)) (by positivity) (by positivity)
      · -- `bdyLineHeight L₂ ≤ R_bdy` → peel into `tier2 L₁ L₂ T₂` and apply `ConTierBoundAt`!
        have hH2Le : bdyLineHeight L₂ ≤ R_bdy := Nat.le_of_not_lt hH2High
        have hVal2 : IsValidBdyLine RB2 R_bdy L₂ := by
          have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
          have hPL := (Finset.mem_filter.mp hf₀).2.2 ⟨m1 - 1, by omega⟩ (Finset.mem_singleton_self _)
          have hTL := hG0.2.2.2.2.1 ⟨m1 - 1, by omega⟩
          have hzEq : f₀ (spineSlot (⟨m1 - 1, by omega⟩ : Fin m1).succ) = z := by
            convert hG0.2.1.2.2.1 using 2 <;> exact Fin.ext (by (try dsimp [spineSlot]) <;> omega)
          rw [hzEq, hPL] at hTL
          have huz : z ≠ ψ ⟨m1 - 1, by omega⟩ := fun h => by
            have := congrArg Fin.val (hG0.1 (hzEq.trans (h.trans hPL.symm))); dsimp [spineSlot, midSlot] at this; omega
          have hzm : z ≠ f₀ (spineSlot (⟨m1 - 1, by omega⟩ : Fin m1).castSucc) := fun h => by
            have := congrArg Fin.val (hG0.1 (hzEq.trans h)); dsimp [spineSlot] at this; omega
          have hColRev : Collinear (Process.toZ z) (Process.toZ (ψ ⟨m1 - 1, by omega⟩))
              (Process.toZ (f₀ (spineSlot (⟨m1 - 1, by omega⟩ : Fin m1).castSucc))) := by
            exact collinear_rev hTL.1
          have hEqH := bdyLineHeight_eq_of_collinear_ne huz hzm hColRev
          rw [bdyLineHeight_symm z (ψ ⟨m1 - 1, by omega⟩), bdyLineHeight_symm z _] at hEqH
          exact ⟨huz.symm, hEqH ▸ hTL.2, hH2Le⟩
        have hL2Live : (st.placed ∩ bdyLinePts L₂).card < 2 := by
          by_contra hCl; push Not at hCl
          have hEmp := openSet_inter_bdyLinePts_empty_of_closed hInv hVal2.1 hCl
          have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
          have hPL := (Finset.mem_filter.mp hf₀).2.2 ⟨m1 - 1, by omega⟩ (Finset.mem_singleton_self _)
          have hTL := (hG0.2.2.2.2.1 ⟨m1 - 1, by omega⟩).1
          have hzEq : f₀ (spineSlot (⟨m1 - 1, by omega⟩ : Fin m1).succ) = z := by
            convert hG0.2.1.2.2.1 using 2 <;> exact Fin.ext (by (try dsimp [spineSlot]) <;> omega)
          rw [hzEq, hPL] at hTL
          have hzOp : f₀ (spineSlot (⟨m1 - 1, by omega⟩ : Fin m1).castSucc) ∈ st.openSet :=
            (isSlotActiveAt_spineSlot st P_old ⟨m1 - 1, by omega⟩ _).mp ((Finset.mem_filter.mp hf₀).2.1 _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot, spineSlot]; omega,
                fun j _ h => by have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega⟩))
          have hIn : f₀ (spineSlot (⟨m1 - 1, by omega⟩ : Fin m1).castSucc) ∈ st.openSet ∩ bdyLinePts L₂ :=
            Finset.mem_inter.mpr ⟨hzOp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, collinear_swap12 (collinear_rev hTL)⟩⟩
          rw [hEmp] at hIn; exact Finset.notMem_empty _ hIn
        let P₂ : Finset (Fin (M - 2)) := Finset.univ.filter fun j => (⟨j.1, by have := j.2; omega⟩ : Fin m1) ∈ P_old
        let T₂ : Band3PathTemplateRes p.R0 M_dir m_micro D₀ (M - 2) :=
          { midPlaced := fun j => decide (j ∈ P₂)
            region := fun i => T.region ⟨i.1, by have := i.2; omega⟩
            sig := fun i => T.sig ⟨i.1, by have := i.2; omega⟩ }
        let r₂ : ConResIdx n p.R0 M_dir m_micro D₀ M := ConResIdx.tier2 L₁ L₂ T₂
        have hPath2 : r₂.pathLen = M - 2 := rfl
        let prefOf : (Fin (2 * m1 + 1) → Fin n × Fin n) → (Fin (2 * (M - 2) + 1) → Fin n × Fin n) :=
          fun f i => f ⟨i.1, by have := i.2; omega⟩
        have hInjP : Set.InjOn prefOf (F : Set _) := by
          intro f₁ hf₁ f₂ hf₂ hEq
          have h1 := Finset.mem_filter.mp hf₁; have h2 := Finset.mem_filter.mp hf₂
          have hb1 := (Finset.mem_filter.mp h1.1).2.2.1; have hb2 := (Finset.mem_filter.mp h2.1).2.2.1
          funext i
          by_cases hL : i.1 = 2 * m1
          · have : i = spineSlot (Fin.last m1) := Fin.ext (by simpa [spineSlot] using hL); rw [this, hb1.2.2.1, hb2.2.2.1]
          · by_cases hL1 : i.1 = 2 * m1 - 1
            · have : i = midSlot (⟨m1 - 1, by omega⟩ : Fin m1) := Fin.ext (by dsimp [midSlot]; omega)
              rw [this, h1.2.2 ⟨m1 - 1, by omega⟩ (Finset.mem_singleton_self _),
                  h2.2.2 ⟨m1 - 1, by omega⟩ (Finset.mem_singleton_self _)]
            · exact congrFun hEq ⟨i.1, by have := i.2; omega⟩
        have hSub2 : F.image prefOf ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₂).filter fun g =>
            ∀ i ∈ conFreeSlots r₂ ∅, IsSlotActiveAt st P₂ i (g i) := by
          intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
          rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfPin⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInjF, hBdyF, hRegF, hB1F, hTripF, hDistF⟩
          have hPL := hfPin ⟨m1 - 1, by omega⟩ (Finset.mem_singleton_self _)
          have hTL := (hTripF ⟨m1 - 1, by omega⟩).1
          have hzEq : f (spineSlot (⟨m1 - 1, by omega⟩ : Fin m1).succ) = z := by
            convert hBdyF.2.2.1 using 2 <;> exact Fin.ext (by (try dsimp [spineSlot]) <;> omega)
          rw [hzEq, hPL] at hTL
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
          · intro i₁ i₂ hEq; have := congrArg Fin.val (hInjF hEq); dsimp at this; exact Fin.ext (by (try dsimp only); omega)
          · refine ⟨hVal1, hVal2, hBdyF.2.1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, collinear_swap12 (collinear_rev hTL)⟩, fun j => ⟨hBdyF.2.2.2 ⟨j.1, by (try dsimp only); have := j.2; omega⟩, ?_⟩⟩
            rintro ⟨haL, hbL⟩
            have hD := hDistF ⟨m1 - 1, by omega⟩ ⟨j.1, by have := j.2; omega⟩
              (fun h => by have := congrArg Fin.val h; dsimp at this; have := j.2; omega)
            have hzmL : f (spineSlot (⟨m1 - 1, by omega⟩ : Fin m1).castSucc) ∈ bdyLinePts L₂ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, collinear_swap12 (collinear_rev hTL)⟩
            have hzL : f (spineSlot (⟨m1 - 1, by omega⟩ : Fin m1).succ) ∈ bdyLinePts L₂ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hzEq]; unfold Collinear; ring⟩
            rcases hD with hC1 | hC2
            · exact hC1 (collinear_of_three_mem_bdyLinePts hVal2.1 hzmL hzL haL)
            · exact hC2 (collinear_of_three_mem_bdyLinePts hVal2.1 hzmL hzL hbL)
          · intro i _; exact hRegF ⟨i.1, by have := i.2; omega⟩ (by simp [ConResIdx.isPinnedSlot]; have := i.2; omega)
          · intro i₁ i₂ hne _
            exact hB1F ⟨i₁.1, by have := i₁.2; omega⟩ ⟨i₂.1, by have := i₂.2; omega⟩
              (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              (by simp [ConResIdx.isPinnedSlot]; have := i₁.2; omega)
          · intro j; exact hTripF ⟨j.1, by have := j.2; omega⟩
          · intro j₁ j₂ hne
            exact hDistF ⟨j₁.1, by have := j₁.2; omega⟩ ⟨j₂.1, by have := j₂.2; omega⟩
              (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
          · intro i _
            have hA := hfAct ⟨i.1, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [ConResIdx.isPinnedSlot]; have := i.2; omega, fun j hj hEq => by
                rw [Finset.mem_singleton.mp hj] at hEq; have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega⟩)
            have hIff : (∃ j ∈ P₂, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m1 + 1)) = midSlot j) := by
              constructor
              · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
              · rintro ⟨j, hj, hEq⟩
                have := congrArg Fin.val hEq; dsimp [midSlot] at this
                exact ⟨⟨j.1, by (try dsimp only); have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
            unfold IsSlotActiveAt at hA ⊢; dsimp only [prefOf]; simp only [hIff]; exact hA
        have hLive2 : ∀ i ∈ conFreeSlots r₂ ∅, ¬ (∃ j ∈ P₂, i = midSlot j) →
            paperRefinedCellIsLive p.R0 (band3RegionResCell (r₂.template.region i)) ∧
            k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r₂.template.region i)) := by
          intro i _ hNP
          refine hLive ⟨i.1, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp [ConResIdx.isPinnedSlot]; have := i.2; omega, fun j hj hEq => by
              rw [Finset.mem_singleton.mp hj] at hEq; have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega⟩) ?_
          rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
          exact hNP ⟨⟨j.1, by (try dsimp only); have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
        have hCon2 := card_conRes_unpinned_active_le hn8 hRB2 (le_trans hRB2LeR hRLeN) hm (by omega) hCcon hCon
          r₂ ⟨hBdyLive.1, hL2Live⟩ P₂ hLive2
        have hProd2 : (∏ i ∈ conFreeSlots r₂ ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r₂.pathLen P₂ r₂.template.region i) =
            ∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) {⟨m1 - 1, by omega⟩}, slotWtAt hn M_dir RB2 k m_micro D₀ m1 P_old T.region i := by
          refine Finset.prod_bij (fun i _ => (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m1 + 1)))
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot]; have := i.2; omega,
              fun j hj hEq => by rw [Finset.mem_singleton.mp hj] at hEq; have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega⟩)
            (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun i hi => by
              rcases Finset.mem_filter.mp hi with ⟨_, hNP, hiS⟩; simp only [ConResIdx.isPinnedSlot] at hNP
              have hL1 : i.1 ≠ 2 * m1 - 1 := fun h => hiS ⟨m1 - 1, by omega⟩ (Finset.mem_singleton_self _) (Fin.ext (by dsimp [midSlot]; omega))
              exact ⟨⟨i.1, by (try dsimp only); have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩, Fin.ext rfl⟩)
            (fun i _ => by
              have hIff : (∃ j ∈ P₂, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m1 + 1)) = midSlot j) := by
                constructor
                · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
                · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
                  exact ⟨⟨j.1, by (try dsimp only); have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
              unfold slotWtAt; simp only [hIff, r₂, ConResIdx.template, T₂] <;> rfl)
        have hFlRat : conResGeoFloor r₂ ≤ (2 / (RB2 : ℝ)) * (conResGeoFloor (ConResIdx.tier1 L₁ z T) / (n : ℝ)) := by
          unfold r₂ conResGeoFloor
          have hPow : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 3) =
              ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 4) := by
            rw [← pow_succ', show M - 4 + 1 = M - 3 by omega]
          rw [hPow]
          have hh2 : (RB2 : ℝ) ≤ (bdyLineHeight L₂ : ℝ) + 1 := by exact_mod_cast le_trans hVal2.2.1.le (Nat.le_succ _)
          have hDiv : 1 / ((bdyLineHeight L₂ : ℝ) + 1) ≤ 1 / (RB2 : ℝ) := div_le_div_of_nonneg_left zero_le_one hRB2Pos hh2
          have hCoreNN : 0 ≤ (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (n : ℝ) *
              (500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
                (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 4)) := by positivity
          calc _ = (1 / ((bdyLineHeight L₂ : ℝ) + 1)) *
                ((2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (n : ℝ) *
                  (500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
                    (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 4))) := by field_simp <;> ring
            _ ≤ (1 / (RB2 : ℝ)) *
                ((2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (n : ℝ) *
                  (500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
                    (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 4))) := mul_le_mul_of_nonneg_right hDiv hCoreNN
            _ ≤ (2 / (RB2 : ℝ)) * Real.log (n : ℝ) *
                ((2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (n : ℝ) *
                  (500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
                    (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 4))) := by
                have : 1 / (RB2 : ℝ) ≤ (2 / (RB2 : ℝ)) * Real.log (n : ℝ) := by
                  have h2 : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
                  calc 1 / (RB2 : ℝ) = (1 / (RB2 : ℝ)) * 1 := by ring
                    _ ≤ (1 / (RB2 : ℝ)) * (2 * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
                    _ = (2 / (RB2 : ℝ)) * Real.log (n : ℝ) := by ring
                exact mul_le_mul_of_nonneg_right this hCoreNN
            _ = _ := by field_simp [hnPos.ne', hRB2Pos.ne'] <;> ring
        have hCardLe := (Finset.card_image_of_injOn hInjP).symm.le.trans (Finset.card_le_card hSub2)
        dsimp only at hCon2
        rw [hProd2] at hCon2
        rw [Finset.card_singleton, pow_one]
        refine le_trans (le_trans (by exact_mod_cast hCardLe) hCon2) ?_
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
        have hStep1 := mul_le_mul_of_nonneg_left hFlRat (show 0 ≤ (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) by positivity)
        have hStep2 := mul_le_mul_of_nonneg_right hCpinCon (show 0 ≤ (1 / (RB2 : ℝ)) * (conResGeoFloor (ConResIdx.tier1 L₁ z T) / (n : ℝ)) by unfold conResGeoFloor; positivity)
        refine hStep1.trans ?_
        convert hStep2 using 1 <;> ring

set_option maxHeartbeats 9000000 in
private theorem card_conBase_pin_tier2_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hCon : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (L₁ L₂ : Band3BdyLineIdx n) (T : Band3PathTemplateRes certScheduleBaseActual.R0 M_dir m_micro D₀ (M - 2))
    (hBdyLive : (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old S : Finset (Fin (M - 2))) (hSNE : S.Nonempty)
    (hLive : ∀ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) S, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (T.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (T.region i)))
    (ψ : Fin (M - 2) → Fin n × Fin n) :
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
    let C_pin : ℝ := max
      ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2)
      (40000 * (max 64 C_stk1) ^ M)
    (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T)).filter fun f =>
        (∀ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) S, IsSlotActiveAt st P_old i (f i)) ∧
        (∀ j ∈ S, f (midSlot j) = ψ j)).card : ℝ) ≤
      C_pin * (1 / (RB2 : ℝ)) *
        (conResGeoFloor (ConResIdx.tier2 L₁ L₂ T) / ((n : ℝ) ^ S.card)) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) S, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
  intro hn D C_pin
  let p := certScheduleBaseActual
  have _hpLblk : p.Lblk = certScheduleBaseActual.Lblk := rfl
  have _hpMstk : p.Mstk = certScheduleBaseActual.Mstk := rfl
  have _hpKpin : p.Kpin = certScheduleBaseActual.Kpin := rfl
  have _hpMaux : p.Maux = certScheduleBaseActual.Maux := rfl
  have _hpMaux60 : 60 ≤ p.Maux := p.Maux_ge_60
  set C_w : ℝ := max 64 C_stk1
  have hM60 : 60 ≤ M := le_trans p.Maux_ge_60 hMLo
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hRPos : (0 : ℝ) < (R_bdy : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hRB2 hRB2LeR)
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hTau1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := one_le_tauMax_of_pos (by nlinarith)
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCpinCon : (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2 ≤ C_pin := le_max_left _ _
  have hCpinWalk : 40000 * C_w ^ M ≤ C_pin := le_max_right _ _
  have hCpinNN : 0 ≤ C_pin := le_trans (by positivity) hCpinWalk
  -- Key asymptotic ratios from `hRB2Bound`, `hRbdyLo`, `hRbdyHi`:
  have hSave95 : (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos]
    calc (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) * (RB2 : ℝ)
        ≤ (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) :=
          mul_le_mul_of_nonneg_left hRB2Bound (Real.rpow_pos_of_pos hnPos _).le
      _ = (n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = 1 := Real.rpow_zero _
  have hSave75 : (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
    rw [← Real.rpow_add hnPos]
    have h1 : (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0 + (5 / 1000 : ℝ) * certEps0) * (RB2 : ℝ) ≤ 1 :=
      calc _ ≤ (n : ℝ) ^ (-(75 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) := by
            rw [show -(755 / 1000 : ℝ) * certEps0 + (5 / 1000 : ℝ) * certEps0 = -(75 / 100 : ℝ) * certEps0 by ring]
            exact mul_le_mul_of_nonneg_left hRB2Bound (Real.rpow_pos_of_pos hnPos _).le
        _ = (n : ℝ) ^ (-(56 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
        _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = 1 := Real.rpow_zero _
    exact (le_div_iff₀ hRB2Pos).mpr h1
  have hSaveRbdy : (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) / (R_bdy : ℝ) ≤ 2 / (RB2 : ℝ) := by
    rw [div_le_div_iff₀ hRPos hRB2Pos]
    calc (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * (RB2 : ℝ)
        ≤ (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) :=
          mul_le_mul_of_nonneg_left hRB2Bound (Real.rpow_pos_of_pos hnPos _).le
      _ = (n : ℝ) ^ ((195 / 1000 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ ≤ 2 * (R_bdy : ℝ) := by linarith
  have hBdyHLe : ∀ L : Band3BdyLineIdx n, IsValidBdyLine RB2 R_bdy L →
      (bdyLineHeight L : ℝ) + 1 ≤ 2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := fun L hVal => by
    have h1 : (bdyLineHeight L : ℝ) ≤ (R_bdy : ℝ) := by exact_mod_cast hVal.2.2
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := Real.one_le_rpow hn1 (by positivity)
    linarith
  have hFloorPos : 0 ≤ conResGeoFloor (ConResIdx.tier2 L₁ L₂ T) := by
    simp only [conResGeoFloor] <;> positivity
  set F := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T)).filter fun f =>
    (∀ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) S, IsSlotActiveAt st P_old i (f i)) ∧ (∀ j ∈ S, f (midSlot j) = ψ j)
  by_cases hFEmp : F = ∅
  · rw [hFEmp, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCpinNN (by positivity)) (by positivity))
      (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFEmp
  -- Common `geoSegResFamily` projection helper for fixed endpoints `(a, b)`:
  have hSegSub : ∀ (a b : Fin n × Fin n),
      (F.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b) ⊆
      (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ (M - 2) a b T.region).filter fun f =>
        (∀ i ∈ segFreeSlots S, IsSlotActiveAt st P_old i (f i)) ∧ (∀ j ∈ S, f (midSlot j) = ψ j) := fun a b f hf => by
    rcases Finset.mem_filter.mp hf with ⟨hfF, hfa, hfb⟩
    rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, hfPin⟩
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, _, hTrip, hDist⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, hInj, hfa, hfb, ?_, hTrip, hDist⟩, ?_, hfPin⟩
    · intro i hi0 hiL
      refine hReg i ?_
      simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hi0 hiL ⊢ <;> omega
    · intro i hi; refine hfAct i ?_
      rcases Finset.mem_filter.mp hi with ⟨_, hi0, hiL, hiS⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hiS⟩
      simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hi0 hiL ⊢ <;> omega
  -- Helper: check `tier1` cone-closing (`0 ∈ S`) and `tier2` cone-closing (`0 ∈ S` or `m-1 ∈ S`):
  have hConePeel := card_conSeg_midpoint_cone_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy hLogGe1 hSave75 hBdyHLe
  -- Helper: high-slope endpoint peel on `(a, u_0, z_1)` when `R_bdy < bdyLineHeight (a, u_0)`!
  have hHighPeel := card_conSeg_midpoint_high_slope_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy hLogGe1 hSaveRbdy
  -- Helper: reverse a `geoSegResFamily` segment to flip endpoint `m' - 1` to `0`:
  have hRevSeg := card_conSeg_reverse_midpoint hn hm (k := k) (st := st) (RB2 := RB2) (M_dir := M_dir) (D₀ := D₀)
  try dsimp only [ConResIdx.pathLen, ConResIdx.template] at *
  let m2 := M - 2
  have hPath2 : (ConResIdx.tier2 L₁ L₂ T).pathLen = m2 := rfl
  have hBdy0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.1
  have hVal1 : IsValidBdyLine RB2 R_bdy L₁ := hBdy0.1
  have hVal2 : IsValidBdyLine RB2 R_bdy L₂ := hBdy0.2.1
  have hFloorEq := conResGeoFloor_eq_norm (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro)
    (D₀ := D₀) (M := M) hn (by omega) (ConResIdx.tier2 L₁ L₂ T)
  dsimp only [ConResIdx.pathLen] at hFloorEq
  have hFloorGe : ((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
      (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 / (n : ℝ) ^ 2) ≤ conResGeoFloor (ConResIdx.tier2 L₁ L₂ T) := by
    rw [hFloorEq]
    have hCore : 0 ≤ ((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 / (n : ℝ) ^ 2) := by positivity
    have hAlg : 2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)) *
        (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 / (n : ℝ) ^ 2)) =
        (1000 * (tauMax (4 * n ^ 2) : ℝ)) *
        (((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 / (n : ℝ) ^ 2)) := by ring
    rw [hAlg]; nlinarith
  have h0Free : (spineSlot (0 : Fin (m2 + 1))) ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, id,
      fun j _ h => by have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega⟩
  have hLFree : (spineSlot (Fin.last m2)) ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, id,
      fun j _ h => by have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega⟩
  have hL0 := hLive (spineSlot 0) h0Free (by rintro ⟨j, _, h⟩; have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega)
  have hLL := hLive (spineSlot (Fin.last m2)) hLFree (by rintro ⟨j, _, h⟩; have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega)
  set A0 := st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot 0))
  set B0 := st.openSet ∩ bdyLinePts L₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot (Fin.last m2)))
  have hA0Bd : (A0.card : ℝ) ≤ 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
      concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0))) :=
    open_bdyLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy hVal1 _ (by simpa only [ConResIdx.template] using hL0.1) (by simpa only [ConResIdx.template] using hL0.2)
  have hB0Bd : (B0.card : ℝ) ≤ 192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
      concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last m2)))) :=
    open_bdyLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy hVal2 _ (by simpa only [ConResIdx.template] using hLL.1) (by simpa only [ConResIdx.template] using hLL.2)
  have hProdSplit2 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin (m2 + 1))))) *
      concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last m2)))) *
      (∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_old T.region i) =
      ∏ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) S, slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_old T.region i := by
    have hEq : conFreeSlots (ConResIdx.tier2 L₁ L₂ T) S =
        insert (spineSlot (0 : Fin (m2 + 1))) (insert (spineSlot (Fin.last m2)) (segFreeSlots S)) := by
      ext i; simp only [conFreeSlots, segFreeSlots, ConResIdx.isPinnedSlot, ConResIdx.pathLen,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_false_eq_true]
      constructor
      · intro hiS; by_cases h0 : i.1 = 0
        · left; exact Fin.ext (by simpa [spineSlot] using h0)
        · by_cases hL : i.1 = 2 * m2
          · right; left; exact Fin.ext (by simpa [spineSlot] using hL)
          · right; right; exact ⟨h0, hL, hiS⟩
      · rintro (rfl | rfl | ⟨_, _, hiS⟩)
        · intro j _ h; have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega
        · intro j _ h; have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega
        · exact hiS
    rw [hEq, Finset.prod_insert (by simp [segFreeSlots, spineSlot]; omega),
        Finset.prod_insert (by
          intro h
          exact (mem_filter_any.mp h).2.2.1 (by simp [spineSlot, m2])),
        slotWtAt_spineSlot, slotWtAt_spineSlot, mul_assoc]
  have hRatio : (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)) =
      ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) := by
    rw [pow_two, mul_div_mul_comm]
  by_cases hInt : ∃ jStar ∈ S, 1 ≤ jStar.1 ∧ jStar.1 + 1 < m2
  · -- Tier-2 Case A: Interior pin → sum `card_conSeg_pin_interior_le` over `(a, b) ∈ A0 ×ˢ B0` (`a ≠ b`)!
    set Dom := (A0 ×ˢ B0).filter fun ab => ab.1 ≠ ab.2
    have hDomBd : (Dom.card : ℝ) ≤ (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0)))) *
          (192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last m2))))) := by
      calc (Dom.card : ℝ) ≤ ((A0 ×ˢ B0).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
        _ = (A0.card : ℝ) * (B0.card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
        _ ≤ _ := mul_le_mul hA0Bd hB0Bd (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hA0Bd)
    have hPart : (F.card : ℝ) ≤ ∑ ab ∈ Dom,
        ((F.filter fun f => f (spineSlot (0 : Fin (m2 + 1))) = ab.1 ∧ f (spineSlot (Fin.last m2)) = ab.2).card : ℝ) := by
      have hSub : F ⊆ Dom.biUnion fun ab =>
          F.filter fun f => f (spineSlot (0 : Fin (m2 + 1))) = ab.1 ∧ f (spineSlot (Fin.last m2)) = ab.2 := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
        have hG := (Finset.mem_filter.mp hfG).2
        have haOp : f (spineSlot 0) ∈ st.openSet := (isSlotActiveAt_spineSlot st P_old 0 _).mp (hfAct _ h0Free)
        have hbOp : f (spineSlot (Fin.last m2)) ∈ st.openSet := (isSlotActiveAt_spineSlot st P_old (Fin.last m2) _).mp (hfAct _ hLFree)
        have hab : f (spineSlot 0) ≠ f (spineSlot (Fin.last m2)) := fun h => by
          have := congrArg Fin.val (hG.1 h); dsimp [spineSlot] at this; omega
        refine Finset.mem_biUnion.mpr ⟨(f (spineSlot 0), f (spineSlot (Fin.last m2))),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨haOp, hG.2.1.2.2.1⟩, hG.2.2.1 (spineSlot 0) id⟩,
             Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hbOp, hG.2.1.2.2.2.1⟩, hG.2.2.1 (spineSlot (Fin.last m2)) id⟩⟩, hab⟩,
          Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hFib : ∀ ab ∈ Dom,
        ((F.filter fun f => f (spineSlot (0 : Fin (m2 + 1))) = ab.1 ∧ f (spineSlot (Fin.last m2)) = ab.2).card : ℝ) ≤
        (C_w ^ m2) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
          ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
          ∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_old T.region i := fun ab hab => by
      have hP := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
      have haNP : ab.1 ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp hP.1).1).1
      have hbNP : ab.2 ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp hP.2).1).1
      refine le_trans (by exact_mod_cast Finset.card_le_card (hSegSub ab.1 ab.2))
        (card_conSeg_pin_interior_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt
          hQSlLo hMomMicro hMomBdy (by omega) (by omega) (Finset.mem_filter.mp hab).2 haNP hbNP P_old S hInt T.region
          (fun i hi => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, id, (Finset.mem_filter.mp hi).2.2.2⟩)) ψ)
    calc (F.card : ℝ)
        ≤ (Dom.card : ℝ) * ((C_w ^ m2) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
            ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
            ∏ i ∈ segFreeSlots S, slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_old T.region i) := by
          refine le_trans (le_trans hPart (Finset.sum_le_sum hFib)) ?_; rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hDomBd (mul_nonneg (by positivity)
            (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
      _ = (36864 * C_w ^ m2) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
            ((((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 / (n : ℝ) ^ 2)) / (n : ℝ) ^ S.card) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) S, slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_old T.region i := by
          rw [← hProdSplit2, hRatio]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
          have hC1 : 36864 * C_w ^ m2 ≤ C_pin := by
            have : C_w ^ m2 ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
            linarith [hCpinWalk, show (0 : ℝ) ≤ C_w ^ M by positivity]
          exact mul_le_mul (mul_le_mul hC1 hSave95 (by positivity) hCpinNN)
            (div_le_div_of_nonneg_right hFloorGe (by positivity)) (by positivity) (by positivity)
  · push Not at hInt
    have hSOnly : ∀ j ∈ S, j.1 = 0 ∨ j.1 = m2 - 1 := fun j hj => by
      have := j.2; by_contra hN; push Not at hN; exact absurd (hInt j hj (by omega)) (by omega)
    by_cases h0In : (⟨0, by omega⟩ : Fin m2) ∈ S
    · -- Tier-2 Case B: `0 ∈ S` → fix `b ∈ B0` and apply `hConePeel`!
      have hPart : (F.card : ℝ) ≤ ∑ b ∈ B0, ((F.filter fun f => f (spineSlot (Fin.last m2)) = b).card : ℝ) := by
        have hSub : F ⊆ B0.biUnion fun b => F.filter fun f => f (spineSlot (Fin.last m2)) = b := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
          have hG := (Finset.mem_filter.mp hfG).2
          have hbOp : f (spineSlot (Fin.last m2)) ∈ st.openSet := (isSlotActiveAt_spineSlot st P_old (Fin.last m2) _).mp (hfAct _ hLFree)
          exact Finset.mem_biUnion.mpr ⟨f (spineSlot (Fin.last m2)),
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hbOp, hG.2.1.2.2.2.1⟩, hG.2.2.1 (spineSlot (Fin.last m2)) id⟩,
            Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hProdSplitL : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last m2)))) *
          (∏ i ∈ (Finset.univ : Finset (Fin (2 * m2 + 1))).filter (fun i => i.1 ≠ 2 * m2 ∧ ∀ j ∈ S, i ≠ midSlot j),
            slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_old T.region i) =
          ∏ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) S, slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_old T.region i := by
        have hEq : conFreeSlots (ConResIdx.tier2 L₁ L₂ T) S =
            insert (spineSlot (Fin.last m2))
              ((Finset.univ : Finset (Fin (2 * m2 + 1))).filter (fun i => i.1 ≠ 2 * m2 ∧ ∀ j ∈ S, i ≠ midSlot j)) := by
          ext i; simp only [conFreeSlots, ConResIdx.isPinnedSlot, ConResIdx.pathLen, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_insert, not_false_eq_true]
          constructor
          · intro hiS; by_cases hL : i.1 = 2 * m2
            · left; exact Fin.ext (by simpa [spineSlot] using hL)
            · right; exact ⟨hL, hiS⟩
          · rintro (rfl | ⟨_, hiS⟩)
            · intro j _ h; have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega
            · exact hiS
        rw [hEq, Finset.prod_insert (by simp [spineSlot]), slotWtAt_spineSlot]
      have hFib : ∀ b ∈ B0, ((F.filter fun f => f (spineSlot (Fin.last m2)) = b).card : ℝ) ≤
          6 * (C_w ^ (m2 - 1)) * (1 / (RB2 : ℝ)) *
            ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
            ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
            ∏ i ∈ (Finset.univ : Finset (Fin (2 * m2 + 1))).filter (fun i => i.1 ≠ 2 * m2 ∧ ∀ j ∈ S, i ≠ midSlot j),
              slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_old T.region i := fun b hb => by
        have hbNP : b ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).1
        have hCone := hConePeel L₁ hVal1 m2 (by omega) (by omega) b hbNP P_old S h0In T.region
          (fun i _ hiS => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, id, hiS⟩)) ψ
        try dsimp only at hCone
        refine le_trans ?_ hCone
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfF, hfb⟩
        rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, hfPin⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hBdy, hReg, _, hTrip, hDist⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInj, hBdy.2.2.1, hfb, (hBdy.2.2.2.2 ⟨0, by (try dsimp only); omega⟩).1,
          fun i _ => hReg i id, hTrip, hDist,
          fun i _ hiS => hfAct i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, id, hiS⟩), hfPin⟩
      calc (F.card : ℝ)
          ≤ (B0.card : ℝ) * (6 * (C_w ^ (m2 - 1)) * (1 / (RB2 : ℝ)) *
              ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
              ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
              ∏ i ∈ (Finset.univ : Finset (Fin (2 * m2 + 1))).filter (fun i => i.1 ≠ 2 * m2 ∧ ∀ j ∈ S, i ≠ midSlot j),
                slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_old T.region i) := by
            refine le_trans (le_trans hPart (Finset.sum_le_sum hFib)) ?_; rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last m2))))) * _ :=
            mul_le_mul_of_nonneg_right hB0Bd (mul_nonneg (by positivity)
              (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
        _ = (1152 * C_w ^ (m2 - 1)) * (1 / (RB2 : ℝ)) *
              ((((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
                (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 / (n : ℝ) ^ 2)) / (n : ℝ) ^ S.card) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) S, slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_old T.region i := by
            rw [← hProdSplitL, hRatio]; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
            have hC1 : 1152 * C_w ^ (m2 - 1) ≤ C_pin := by
              have : C_w ^ (m2 - 1) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
              linarith [hCpinWalk, show (0 : ℝ) ≤ C_w ^ M by positivity]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hC1 (by positivity))
              (div_le_div_of_nonneg_right hFloorGe (by positivity)) (by positivity) (by positivity)
    · -- Tier-2 Case C: `S = {m2 - 1}` → fix `a ∈ A0`, reverse, and apply `hConePeel` on `L₂`!
      have hLIn : (⟨m2 - 1, by omega⟩ : Fin m2) ∈ S := by
        rcases hSNE with ⟨j, hj⟩
        rcases hSOnly j hj with h0 | hL
        · exact (h0In ((show j = (⟨0, by omega⟩ : Fin m2) from Fin.ext h0) ▸ hj)).elim
        · exact (show j = (⟨m2 - 1, by omega⟩ : Fin m2) from Fin.ext hL) ▸ hj
      have hPart : (F.card : ℝ) ≤ ∑ a ∈ A0, ((F.filter fun f => f (spineSlot (0 : Fin (m2 + 1))) = a).card : ℝ) := by
        have hSub : F ⊆ A0.biUnion fun a => F.filter fun f => f (spineSlot (0 : Fin (m2 + 1))) = a := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
          have hG := (Finset.mem_filter.mp hfG).2
          have haOp : f (spineSlot 0) ∈ st.openSet := (isSlotActiveAt_spineSlot st P_old 0 _).mp (hfAct _ h0Free)
          exact Finset.mem_biUnion.mpr ⟨f (spineSlot 0),
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨haOp, hG.2.1.2.2.1⟩, hG.2.2.1 (spineSlot 0) id⟩,
            Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      let P_r : Finset (Fin m2) := Finset.univ.filter fun j => (⟨m2 - 1 - j.1, by have := j.2; omega⟩ : Fin m2) ∈ P_old
      let S_r : Finset (Fin m2) := Finset.univ.filter fun j => (⟨m2 - 1 - j.1, by have := j.2; omega⟩ : Fin m2) ∈ S
      let reg_r : Fin (2 * m2 + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => T.region ⟨2 * m2 - i.1, by have := i.2; omega⟩
      let ψ_r : Fin m2 → Fin n × Fin n := fun j => ψ ⟨m2 - 1 - j.1, by have := j.2; omega⟩
      have h0Sr : (⟨0, by omega⟩ : Fin m2) ∈ S_r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hLIn using 1 <;> exact Fin.ext (by (try dsimp) <;> omega)⟩
      have hCardSr : S_r.card = S.card := (hRevSeg m2 (⟨0, hn⟩, ⟨0, hn⟩) (⟨0, hn⟩, ⟨0, hn⟩) P_old S T.region ψ).2.1
      have hProdSplitR : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin (m2 + 1))))) *
          (∏ i ∈ (Finset.univ : Finset (Fin (2 * m2 + 1))).filter (fun i => i.1 ≠ 2 * m2 ∧ ∀ j ∈ S_r, i ≠ midSlot j),
            slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_r reg_r i) =
          ∏ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) S, slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_old T.region i := by
        have hBij : (∏ i ∈ (Finset.univ : Finset (Fin (2 * m2 + 1))).filter (fun i => i.1 ≠ 2 * m2 ∧ ∀ j ∈ S_r, i ≠ midSlot j),
              slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_r reg_r i) =
            ∏ i ∈ (Finset.univ : Finset (Fin (2 * m2 + 1))).filter (fun i => i.1 ≠ 0 ∧ ∀ j ∈ S, i ≠ midSlot j),
              slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_old T.region i := by
          refine Finset.prod_bij (fun i _ => (⟨2 * m2 - i.1, by have := i.2; omega⟩ : Fin (2 * m2 + 1)))
            (fun i hi => by
              rcases Finset.mem_filter.mp hi with ⟨_, hiL, hiS⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by (try dsimp only); have := i.2; omega, fun j hj hEq =>
                hiS ⟨m2 - 1 - j.1, by (try dsimp only); have := j.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by convert hj using 1; exact Fin.ext (by (try dsimp) <;> have := j.2 <;> omega)⟩)
                  (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; have := i.2; have := j.2; omega))⟩)
            (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := a.2; have := b.2; omega))
            (fun i hi => by
              rcases Finset.mem_filter.mp hi with ⟨_, hi0, hiS⟩
              exact ⟨⟨2 * m2 - i.1, by (try dsimp only); have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by (try dsimp only); omega,
                fun j hj hEq => hiS ⟨m2 - 1 - j.1, by have := j.2; omega⟩ (Finset.mem_filter.mp hj).2
                  (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; have := i.2; have := j.2; omega))⟩,
                Fin.ext (by dsimp; have := i.2; omega)⟩)
            (fun i _ => by
              have hIff : (∃ j ∈ P_r, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨2 * m2 - i.1, by have := i.2; omega⟩ : Fin (2 * m2 + 1)) = midSlot j) := by
                constructor
                · rintro ⟨j, hj, rfl⟩; exact ⟨⟨m2 - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
                    Fin.ext (by dsimp [midSlot]; have := j.2; omega)⟩
                · rintro ⟨j, hj, hEq⟩; exact ⟨⟨m2 - 1 - j.1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by convert hj using 1; exact Fin.ext (by (try dsimp) <;> have := j.2 <;> omega)⟩,
                    Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; have := i.2; have := j.2; omega)⟩
              unfold slotWtAt; simp only [hIff, reg_r] <;> rfl)
        rw [hBij]
        have hEq : conFreeSlots (ConResIdx.tier2 L₁ L₂ T) S =
            insert (spineSlot (0 : Fin (m2 + 1)))
              ((Finset.univ : Finset (Fin (2 * m2 + 1))).filter (fun i => i.1 ≠ 0 ∧ ∀ j ∈ S, i ≠ midSlot j)) := by
          ext i; simp only [conFreeSlots, ConResIdx.isPinnedSlot, ConResIdx.pathLen, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_insert, not_false_eq_true]
          constructor
          · intro hiS; by_cases h0 : i.1 = 0
            · left; exact Fin.ext (by simpa [spineSlot] using h0)
            · right; exact ⟨h0, hiS⟩
          · rintro (rfl | ⟨_, hiS⟩)
            · intro j _ h; have := congrArg Fin.val h; dsimp [spineSlot, midSlot] at this; omega
            · exact hiS
        rw [hEq, Finset.prod_insert (by simp [spineSlot]), slotWtAt_spineSlot]
      have hFib : ∀ a ∈ A0, ((F.filter fun f => f (spineSlot (0 : Fin (m2 + 1))) = a).card : ℝ) ≤
          6 * (C_w ^ (m2 - 1)) * (1 / (RB2 : ℝ)) *
            ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
            ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
            ∏ i ∈ (Finset.univ : Finset (Fin (2 * m2 + 1))).filter (fun i => i.1 ≠ 2 * m2 ∧ ∀ j ∈ S_r, i ≠ midSlot j),
              slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_r reg_r i := fun a ha => by
        have haNP : a ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1
        let revF : (Fin (2 * m2 + 1) → Fin n × Fin n) → (Fin (2 * m2 + 1) → Fin n × Fin n) :=
          fun f i => f ⟨2 * m2 - i.1, by have := i.2; omega⟩
        have hRevInj : Function.Injective revF := fun f₁ f₂ h => by
          funext i; have := congrFun h ⟨2 * m2 - i.1, by have := i.2; omega⟩; dsimp only [revF] at this
          have hId : (⟨2 * m2 - (2 * m2 - i.1), by have := i.2; omega⟩ : Fin (2 * m2 + 1)) = i := Fin.ext (by (try dsimp only); have := i.2; omega)
          rwa [hId] at this
        have hLiveR : ∀ i : Fin (2 * m2 + 1), i.1 ≠ 2 * m2 → (∀ j ∈ S_r, i ≠ midSlot j) →
            ¬ (∃ j ∈ P_r, i = midSlot j) →
            paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_r i)) ∧
            k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_r i)) := by
          intro i _ hiS hNP
          refine hLive ⟨2 * m2 - i.1, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, id,
            fun j hj hEq => hiS ⟨m2 - 1 - j.1, by (try dsimp only); have := j.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by convert hj using 1; exact Fin.ext (by (try dsimp) <;> have := j.2 <;> omega)⟩)
              (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; have := i.2; have := j.2; omega))⟩) ?_
          rintro ⟨j, hj, hEq⟩
          exact hNP ⟨⟨m2 - 1 - j.1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by convert hj using 1; exact Fin.ext (by (try dsimp) <;> have := j.2 <;> omega)⟩,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; have := i.2; have := j.2; omega)⟩
        have hCone := hConePeel L₂ hVal2 m2 (by omega) (by omega) a haNP P_r S_r h0Sr reg_r hLiveR ψ_r
        try dsimp only at hCone
        rw [hCardSr] at hCone
        refine le_trans ?_ hCone
        apply Nat.cast_le.mpr
        rw [← Finset.card_image_of_injOn (f := revF) hRevInj.injOn]
        apply Finset.card_le_card
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfF, hfa⟩
        rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, hfPin⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hBdy, hReg, _, hTrip, hDist⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i₁ i₂ hEq; have := congrArg Fin.val (hInj hEq); dsimp at this; have := i₁.2; have := i₂.2; exact Fin.ext (by (try dsimp only); omega)
        · convert hBdy.2.2.2.1 using 2 <;> exact Fin.ext (by (try dsimp [spineSlot]) <;> omega)
        · convert hfa using 2 <;> exact Fin.ext (by (try dsimp [spineSlot]) <;> omega)
        · rintro ⟨h1, h2⟩
          have hN := (hBdy.2.2.2.2 ⟨m2 - 1, by omega⟩).2
          apply hN
          refine ⟨?_, ?_⟩
          · convert h2 using 2 <;> exact Fin.ext (by (try dsimp [spineSlot]) <;> omega)
          · convert h1 using 2 <;> exact Fin.ext (by (try dsimp [spineSlot]) <;> omega)
        · intro i _; exact hReg ⟨2 * m2 - i.1, by (try dsimp only); have := i.2; omega⟩ id
        · intro j
          have hT := hTrip ⟨m2 - 1 - j.1, by have := j.2; omega⟩
          have h1 : revF f (spineSlot j.castSucc) = f (spineSlot (⟨m2 - 1 - j.1, by have := j.2; omega⟩ : Fin m2).succ) := by
            dsimp [revF, spineSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j.2; omega)
          have h2 : revF f (midSlot j) = f (midSlot ⟨m2 - 1 - j.1, by have := j.2; omega⟩) := by
            dsimp [revF, midSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j.2; omega)
          have h3 : revF f (spineSlot j.succ) = f (spineSlot (⟨m2 - 1 - j.1, by have := j.2; omega⟩ : Fin m2).castSucc) := by
            dsimp [revF, spineSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j.2; omega)
          rw [h1, h2, h3, bdyLineHeight_symm]; exact ⟨collinear_rev hT.1, hT.2⟩
        · intro j₁ j₂ hne
          have hD := hDist ⟨m2 - 1 - j₁.1, by have := j₁.2; omega⟩ ⟨m2 - 1 - j₂.1, by have := j₂.2; omega⟩
            (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := j₁.2; have := j₂.2; omega)))
          have h1 : revF f (spineSlot j₁.castSucc) = f (spineSlot (⟨m2 - 1 - j₁.1, by have := j₁.2; omega⟩ : Fin m2).succ) := by
            dsimp [revF, spineSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j₁.2; omega)
          have h2 : revF f (spineSlot j₁.succ) = f (spineSlot (⟨m2 - 1 - j₁.1, by have := j₁.2; omega⟩ : Fin m2).castSucc) := by
            dsimp [revF, spineSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j₁.2; omega)
          have h3 : revF f (spineSlot j₂.castSucc) = f (spineSlot (⟨m2 - 1 - j₂.1, by have := j₂.2; omega⟩ : Fin m2).succ) := by
            dsimp [revF, spineSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j₂.2; omega)
          have h4 : revF f (spineSlot j₂.succ) = f (spineSlot (⟨m2 - 1 - j₂.1, by have := j₂.2; omega⟩ : Fin m2).castSucc) := by
            dsimp [revF, spineSlot]; congr 1; exact Fin.ext (by (try dsimp only); have := j₂.2; omega)
          rw [h1, h2, h3, h4]
          rcases hD with hA | hB
          · right; intro hC; apply hA; unfold Collinear at hC ⊢; linarith
          · left; intro hC; apply hB; unfold Collinear at hC ⊢; linarith
        · intro i _ hiS
          have hA := hfAct ⟨2 * m2 - i.1, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, id,
            fun j hj hEq => hiS ⟨m2 - 1 - j.1, by (try dsimp only); have := j.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by convert hj using 1; exact Fin.ext (by (try dsimp) <;> have := j.2 <;> omega)⟩)
              (Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; have := i.2; have := j.2; omega))⟩)
          have hIff : (∃ j ∈ P_r, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨2 * m2 - i.1, by have := i.2; omega⟩ : Fin (2 * m2 + 1)) = midSlot j) := by
            constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨⟨m2 - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
                Fin.ext (by dsimp [midSlot]; have := j.2; omega)⟩
            · rintro ⟨j, hj, hEq⟩; exact ⟨⟨m2 - 1 - j.1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by convert hj using 1; exact Fin.ext (by (try dsimp) <;> have := j.2 <;> omega)⟩,
                Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; have := i.2; have := j.2; omega)⟩
          unfold IsSlotActiveAt at hA ⊢; dsimp only [revF]; simp only [hIff]; exact hA
        · intro j hj
          have hP := hfPin ⟨m2 - 1 - j.1, by have := j.2; omega⟩ (Finset.mem_filter.mp hj).2
          dsimp only [revF, ψ_r]; convert hP using 2; exact Fin.ext (by dsimp [midSlot]; have := j.2; omega)
      calc (F.card : ℝ)
          ≤ (A0.card : ℝ) * (6 * (C_w ^ (m2 - 1)) * (1 / (RB2 : ℝ)) *
              ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
              ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 / ((n : ℝ) ^ 2)) / ((n : ℝ) ^ S.card)) *
              ∏ i ∈ (Finset.univ : Finset (Fin (2 * m2 + 1))).filter (fun i => i.1 ≠ 2 * m2 ∧ ∀ j ∈ S_r, i ≠ midSlot j),
                slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_r reg_r i) := by
            refine le_trans (le_trans hPart (Finset.sum_le_sum hFib)) ?_; rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0)))) * _ :=
            mul_le_mul_of_nonneg_right hA0Bd (mul_nonneg (by positivity)
              (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
        _ = (1152 * C_w ^ (m2 - 1)) * (1 / (RB2 : ℝ)) *
              ((((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
                (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 / (n : ℝ) ^ 2)) / (n : ℝ) ^ S.card) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) S, slotWtAt hn M_dir RB2 k m_micro D₀ m2 P_old T.region i := by
            rw [← hProdSplitR, hRatio]; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
            have hC1 : 1152 * C_w ^ (m2 - 1) ≤ C_pin := by
              have : C_w ^ (m2 - 1) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
              linarith [hCpinWalk, show (0 : ℝ) ≤ C_w ^ M by positivity]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hC1 (by positivity))
              (div_le_div_of_nonneg_right hFloorGe (by positivity)) (by positivity) (by positivity)

set_option maxHeartbeats 800000 in
/-- **MASTER 3-TIER DYNAMIC `ConResIdx` MIDPOINT-PINNING THEOREM (`card_conBase_pin_le`, Lemma 6.1(iv))**:
    Across ALL 3 tiers (`tier0`, `tier1`, `tier2`) at `M_aux ≤ M ≤ M_stk`, for ANY frozen placed
    midpoints `P_old` and ANY NONEMPTY pinned midpoint set `S ⊆ Fin r.pathLen`, yields the sharp
    `1 / RB2` saving relative to `(conResGeoFloor r / n^{|S|}) * ∏_{conFreeSlots r S} slotWtAt`! -/
theorem card_conBase_pin_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hCon : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old S : Finset (Fin r.pathLen)) (hSNE : S.Nonempty)
    (hLive : ∀ i ∈ conFreeSlots r S, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (ψ : Fin r.pathLen → Fin n × Fin n) :
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
    let C_pin : ℝ := max
      ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2)
      (40000 * (max 64 C_stk1) ^ M)
    (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r S, IsSlotActiveAt st P_old i (f i)) ∧
        (∀ j ∈ S, f (midSlot j) = ψ j)).card : ℝ) ≤
      C_pin * (1 / (RB2 : ℝ)) *
        (conResGeoFloor r / ((n : ℝ) ^ S.card)) *
        ∏ i ∈ conFreeSlots r S, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  cases r with
  | tier0 v z T =>
    exact card_conBase_pin_tier0_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi
      hCstk1 hCcon hInv hDisj hHS hStk1 hPreExt hCon hQSlLo hMomMicro hMomBdy hMLo hMHi
      v z T hBdyLive P_old S hSNE hLive ψ
  | tier1 L₁ z T =>
    exact card_conBase_pin_tier1_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi
      hCstk1 hCcon hInv hDisj hHS hStk1 hPreExt hCon hQSlLo hMomMicro hMomBdy hMLo hMHi
      L₁ z T hBdyLive P_old S hSNE hLive ψ
  | tier2 L₁ L₂ T =>
    exact card_conBase_pin_tier2_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi
      hCstk1 hCcon hInv hDisj hHS hStk1 hPreExt hCon hQSlLo hMomMicro hMomBdy hMLo hMHi
      L₁ L₂ T hBdyLive P_old S hSNE hLive ψ

end

/-- Helper: any point on `latticeLinePts l.dir l.toLatticeIntercept` is collinear with any two distinct points
    `p₁ ≠ p₂` on `latticeLinePts l.dir l.toLatticeIntercept`, and `bdyLineHeight (p₁, p₂) = rInfVec l.dir.1 ≤ R0`! -/
private lemma mem_primLinePts_and_height_of_band1Line {n R0 : ℕ} (l : PaperBand1LineIdx n R0)
    {p₁ p₂ x : Fin n × Fin n} (hne : p₁ ≠ p₂)
    (h1 : p₁ ∈ latticeLinePts l.dir l.toLatticeIntercept)
    (h2 : p₂ ∈ latticeLinePts l.dir l.toLatticeIntercept)
    (hx : x ∈ latticeLinePts l.dir l.toLatticeIntercept) :
    x ∈ primLinePts p₁ p₂ ∧ bdyLineHeight (p₁, p₂) ≤ R0 := by
  have hd1 := (Finset.mem_filter.mp h1).2
  have hd2 := (Finset.mem_filter.mp h2).2
  have hdx := (Finset.mem_filter.mp hx).2
  have hV12 : ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) ≠ (0, 0) := fun h => hne
    (Prod.ext (Fin.ext (by (try dsimp only); have := congrArg Prod.fst h; omega)) (Fin.ext (by (try dsimp only); have := congrArg Prod.snd h; omega)))
  have hDet12 : det2 l.dir ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) = 0 := by
    unfold det2; linarith
  have hDet1x : det2 l.dir ((x.1 : ℤ) - (p₁.1 : ℤ), (x.2 : ℤ) - (p₁.2 : ℤ)) = 0 := by
    unfold det2; linarith
  constructor
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    rw [collinear_iff_det2_eq_zero]
    unfold Process.toZ det2 at hDet12 hDet1x ⊢; dsimp only at hDet12 hDet1x ⊢
    have hDirNe : l.dir.1 ≠ 0 ∨ l.dir.2 ≠ 0 := by
      by_contra h0; push Not at h0
      exact l.dir_ne_zero (Prod.ext h0.1 h0.2)
    rcases hDirNe with hdx0 | hdy0
    · have hMul : l.dir.1 * (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((x.2 : ℤ) - (p₁.2 : ℤ)) -
          ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * ((x.1 : ℤ) - (p₁.1 : ℤ))) = 0 := by
        have hId : l.dir.1 * (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((x.2 : ℤ) - (p₁.2 : ℤ)) -
            ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * ((x.1 : ℤ) - (p₁.1 : ℤ))) =
            ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * (l.dir.1 * ((x.2 : ℤ) - (p₁.2 : ℤ)) - l.dir.2 * ((x.1 : ℤ) - (p₁.1 : ℤ))) -
            ((x.1 : ℤ) - (p₁.1 : ℤ)) * (l.dir.1 * ((p₂.2 : ℤ) - (p₁.2 : ℤ)) - l.dir.2 * ((p₂.1 : ℤ) - (p₁.1 : ℤ))) := by ring
        rw [hId, hDet1x, hDet12]; ring
      exact (mul_eq_zero.mp hMul).resolve_left hdx0
    · have hMul : l.dir.2 * (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((x.2 : ℤ) - (p₁.2 : ℤ)) -
          ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * ((x.1 : ℤ) - (p₁.1 : ℤ))) = 0 := by
        have hId : l.dir.2 * (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((x.2 : ℤ) - (p₁.2 : ℤ)) -
            ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * ((x.1 : ℤ) - (p₁.1 : ℤ))) =
            ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * (l.dir.1 * ((x.2 : ℤ) - (p₁.2 : ℤ)) - l.dir.2 * ((x.1 : ℤ) - (p₁.1 : ℤ))) -
            ((x.2 : ℤ) - (p₁.2 : ℤ)) * (l.dir.1 * ((p₂.2 : ℤ) - (p₁.2 : ℤ)) - l.dir.2 * ((p₂.1 : ℤ) - (p₁.1 : ℤ))) := by ring
        rw [hId, hDet1x, hDet12]; ring
      exact (mul_eq_zero.mp hMul).resolve_left hdy0
  · have hPrim : primVec l.dir = l.dir := by
      have hG : gcdVec l.dir = 1 := paperBand1Dir_isPrimitiveVec l.dirIdx
      have hM := mul_primVec_eq l.dir; rw [hG] at hM; simpa using hM
    have hEqH : bdyLineHeight (p₁, p₂) = rInfVec l.dir := by
      unfold bdyLineHeight Process.toZ
      rw [← primVec_rInf_eq_of_det2_zero l.dir_ne_zero hV12 hDet12, hPrim]
    rw [hEqH]; exact paperBand1Dir_rInfVec_le l.dirIdx

/-- **DYNAMIC 1-TRIPLE BAND-1 LINE PINNING (`card_triple_band1_pin_le`)**:
    Counts pairs `(u, z)` collinear with root `a` (`RB2 < bdyLineHeight (a, z)`) where one open slot
    (`u` if `isMid = true`, else `z`) hits Band-1 line `l` (`R0 < bdyLineHeight (a, x_pin)`),
    saving **`n^{-0.955 ε₀}`** over the normal `n² * ln n * q_pin * w_other` scale! -/
theorem card_triple_band1_pin_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn3 : 3 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (a : Fin n × Fin n) (l : PaperBand1LineIdx n certScheduleBaseActual.R0)
    (isMid plOther : Bool)
    (regPin regOther : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (hLivePin : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regPin) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regPin))
    (hLiveOther : plOther = false →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regOther) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regOther)) :
    let hn : 0 < n := by omega
    let wPin : ℝ := concreteQSlCell hn M_dir RB2 k (band3RegionResCell regPin)
    let wOther : ℝ := if plOther then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther)
    ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
        pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
        Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
        RB2 < bdyLineHeight (a, pr.1) ∧
        pr.1 ∈ st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ regPin ∧
        (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
        pr.2 ∈ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ regOther).card : ℝ)) ≤
      64 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by
  intro hn wPin wOther
  let p := certScheduleBaseActual
  have _hpLblk : p.Lblk = certScheduleBaseActual.Lblk := rfl
  have _hpMstk : p.Mstk = certScheduleBaseActual.Mstk := rfl
  have _hpKpin : p.Kpin = certScheduleBaseActual.Kpin := rfl
  have _hpMaux : p.Maux = certScheduleBaseActual.Maux := rfl
  have _hpMaux60 : 60 ≤ p.Maux := p.Maux_ge_60
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hQPin : (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ wPin := hQSlLo _ hLivePin.1 hLivePin.2
  have hNQPin : (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) * wPin := by
    have hEq : (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) = (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
      conv_lhs => rw [show (96 / 100 : ℝ) * certEps0 = 1 + -(1 - (96 / 100 : ℝ) * certEps0) by ring]
      rw [Real.rpow_add hnPos, Real.rpow_one]
    rw [hEq]; exact mul_le_mul_of_nonneg_left hQPin hnPos.le
  have hWOtherPos : 0 < wOther := by dsimp only [wOther]; split_ifs; positivity; exact Real.exp_pos _
  set F := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
    pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
    Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
    RB2 < bdyLineHeight (a, pr.1) ∧
    pr.1 ∈ st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
    (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
    pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther
  by_cases hFEmp : F = ∅
  · rw [hFEmp, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ wPin := (Real.exp_pos _).le; positivity
  obtain ⟨pr₀, hpr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFEmp
  by_cases hTwo : 2 ≤ (latticeLinePts (n := n) l.dir l.toLatticeIntercept).card
  · -- At least 2 points on `l`: use `coneClosingFamily` + `coneBaseScale_band1_div_normal_le`!
    obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (latticeLinePts (n := n) l.dir l.toLatticeIntercept).card)
    have hNotColA : ¬ Collinear (Process.toZ p₁) (Process.toZ p₂) (Process.toZ a) := by
      intro hCol
      have h0 := (Finset.mem_filter.mp hpr₀).2
      have h1L : pr₀.1 ∈ latticeLinePts l.dir l.toLatticeIntercept := (Finset.mem_inter.mp (Finset.mem_inter.mp h0.2.2.2.2.2.1).1).2
      have hP1 := mem_primLinePts_and_height_of_band1Line l hp12 hp₁ hp₂ h1L
      have haL : a ∈ primLinePts p₁ p₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩
      have hDet : det2 ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))
          ((pr₀.1.1 : ℤ) - (a.1 : ℤ), (pr₀.1.2 : ℤ) - (a.2 : ℤ)) = 0 := by
        have c1 := (collinear_iff_det2_eq_zero _ _ _).mp (Finset.mem_filter.mp hP1.1).2
        have c2 := (collinear_iff_det2_eq_zero _ _ _).mp hCol
        simp only [det2, Process.toZ] at c1 c2 ⊢
        linarith only [c1, c2]
      have hv1 : ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) ≠ (0, 0) := fun h => hp12
        (Prod.ext (Fin.ext (by (try dsimp only); have := congrArg Prod.fst h; omega)) (Fin.ext (by (try dsimp only); have := congrArg Prod.snd h; omega)))
      have hv2 : ((pr₀.1.1 : ℤ) - (a.1 : ℤ), (pr₀.1.2 : ℤ) - (a.2 : ℤ)) ≠ (0, 0) := fun h => h0.1
        (Prod.ext (Fin.ext (by (try dsimp only); have := congrArg Prod.fst h; omega)) (Fin.ext (by (try dsimp only); have := congrArg Prod.snd h; omega)))
      have hEqH : bdyLineHeight (a, pr₀.1) = bdyLineHeight (p₁, p₂) := by
        unfold bdyLineHeight Process.toZ; exact (primVec_rInf_eq_of_det2_zero hv1 hv2 hDet).symm
      have := h0.2.2.2.2.1; have := hP1.2; omega
    let isPl : Fin 2 → Bool := fun i => if i = 0 then false else plOther
    let toF2 : (Fin n × Fin n) × (Fin n × Fin n) → (Fin 2 → Fin n × Fin n) := fun pr i => if i = 0 then pr.1 else pr.2
    have hInj : Function.Injective toF2 := fun x y h =>
      Prod.ext (by simpa [toF2] using congrFun h 0) (by simpa [toF2] using congrFun h 1)
    have hSub : F.image toF2 ⊆ preExtRealized (coneClosingFamily hn p.R0 M_dir RB2 a p₁ p₂
        (band3RegionResCell regPin) (band3RegionResCell regOther)) isPl st := by
      intro g hg; rcases Finset.mem_image.mp hg with ⟨pr, hpr, rfl⟩
      rcases (Finset.mem_filter.mp hpr).2 with ⟨h1a, h2a, h12, hCol, hGt, hInPin, hSt2, hInOther⟩
      have hPinL := (Finset.mem_inter.mp (Finset.mem_inter.mp hInPin).1).2
      have hPinOp := (Finset.mem_inter.mp (Finset.mem_inter.mp hInPin).1).1
      have hPinReg := (Finset.mem_inter.mp hInPin).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h1a, h2a,
        (mem_primLinePts_and_height_of_band1Line l hp12 hp₁ hp₂ hPinL).1,
        band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ hPinReg,
        band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ hInOther,
        hCol, hGt⟩, ?_⟩
      · intro i₁ i₂ hEq; fin_cases i₁ <;> fin_cases i₂ <;> simp [toF2] at hEq ⊢
        · exact (h12 hEq).elim
        · exact (h12 hEq.symm).elim
      · constructor
        · intro i hi
          fin_cases i
          · simp [isPl] at hi
          · have hPlaced : plOther = true := by simpa [isPl] using hi
            simpa [toF2, hPlaced] using hSt2
        · intro i hi
          fin_cases i
          · simpa [toF2] using hPinOp
          · have hOpen : plOther = false := by simpa [isPl] using hi
            simpa [toF2, hOpen] using hSt2
    have hCardLe : F.card ≤ (preExtRealized (coneClosingFamily hn p.R0 M_dir RB2 a p₁ p₂
        (band3RegionResCell regPin) (band3RegionResCell regOther)) isPl st).card := by
      rw [← Finset.card_image_of_injective _ hInj]; exact Finset.card_le_card hSub
    have hCone := le_trans (hPreExt.2.1 a p₁ p₂ hp12 hNotColA isPl (band3RegionResCell regPin) (band3RegionResCell regOther)
      (band3RegionResCell_mem _) (band3RegionResCell_mem _) (fun _ => hLivePin)
      (fun h => hLiveOther (by simpa [isPl] using h)))
      (coneBaseScale_band1_div_normal_le (by omega) hRB2 p₁ p₂ isPl _ _ rfl hQPin
        (fun h => hQSlLo _ (hLiveOther (by simpa [isPl] using h)).1 (hLiveOther (by simpa [isPl] using h)).2))
    refine le_trans (le_trans (by exact_mod_cast hCardLe) hCone) ?_
    have hTail : 0 ≤ ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * (n : ℝ) ^ 2 * wPin * wOther := by
      have : 0 ≤ wPin := (Real.exp_pos _).le; positivity
    have hMul : 3 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * (n : ℝ) ^ 2 * wPin * wOther ≤
        64 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by
      have h1 : 3 * 1 ≤ 64 * Real.log (n : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_right h1 hTail
      linarith
    exact hMul
  · -- At most 1 point on `l`: fix `x₁ ∈ l`, bound `x₂` on `primLinePts a x₁`!
    have hCard1 : (latticeLinePts (n := n) l.dir l.toLatticeIntercept).card ≤ 1 := by omega
    have hPart : (F.card : ℝ) ≤ ∑ x₁ ∈ (latticeLinePts l.dir l.toLatticeIntercept).filter (fun x => x ≠ a ∧ x ∈ st.openSet ∧ RB2 < bdyLineHeight (a, x)),
        ((F.filter fun pr => pr.1 = x₁).card : ℝ) := by
      have hSub : F ⊆ ((latticeLinePts l.dir l.toLatticeIntercept).filter (fun x => x ≠ a ∧ x ∈ st.openSet ∧ RB2 < bdyLineHeight (a, x))).biUnion
          fun x₁ => F.filter fun pr => pr.1 = x₁ := by
        intro pr hpr; have h := (Finset.mem_filter.mp hpr).2
        exact Finset.mem_biUnion.mpr ⟨pr.1, Finset.mem_filter.mpr
          ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp h.2.2.2.2.2.1).1).2, h.1,
           (Finset.mem_inter.mp (Finset.mem_inter.mp h.2.2.2.2.2.1).1).1, h.2.2.2.2.1⟩,
          Finset.mem_filter.mpr ⟨hpr, rfl⟩⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hDom1 : (((latticeLinePts l.dir l.toLatticeIntercept).filter (fun x => x ≠ a ∧ x ∈ st.openSet ∧ RB2 < bdyLineHeight (a, x))).card : ℝ) ≤ 1 := by
      exact_mod_cast le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hCard1
    have hFib : ∀ x₁ ∈ (latticeLinePts l.dir l.toLatticeIntercept).filter (fun x => x ≠ a ∧ x ∈ st.openSet ∧ RB2 < bdyLineHeight (a, x)),
        ((F.filter fun pr => pr.1 = x₁).card : ℝ) ≤
        64 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := fun x₁ hx₁ => by
      rcases (Finset.mem_filter.mp hx₁).2 with ⟨hx1a, hx1Op, hx1Gt⟩
      have hPow1 : (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) * wPin ≥ 1 := by
        have hM := mul_le_mul_of_nonneg_left hNQPin (Real.rpow_pos_of_pos hnPos (-(955 / 1000 : ℝ) * certEps0)).le
        have hAdd : (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) =
            (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
        have hGe1 : (1 : ℝ) ≤ (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) := Real.one_le_rpow hn1 (by unfold certEps0; positivity)
        linarith [show (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * ((n : ℝ) * wPin) = (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) * wPin by ring]
      cases hPl : plOther
      · -- `plOther = false`: `x₂ ∈ st.openSet ∩ primLinePts a x₁ ∩ regOther`!
        have hLO := hLiveOther hPl
        have hInj2 : Set.InjOn Prod.snd
            (↑(F.filter fun pr => pr.1 = x₁) : Set ((Fin n × Fin n) × (Fin n × Fin n))) := by
          intro p₁ hp₁ p₂ hp₂ h
          change p₁ ∈ F.filter (fun pr => pr.1 = x₁) at hp₁
          change p₂ ∈ F.filter (fun pr => pr.1 = x₁) at hp₂
          exact Prod.ext ((mem_filter_any.mp hp₁).2.trans (mem_filter_any.mp hp₂).2.symm) h
        have hSub2 : (F.filter fun pr => pr.1 = x₁).image Prod.snd ⊆
            st.openSet ∩ primLinePts a x₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regOther := by
          intro x₂ hx₂; rcases Finset.mem_image.mp hx₂ with ⟨pr, hpr, rfl⟩
          rcases Finset.mem_filter.mp hpr with ⟨hprF, rfl⟩
          have h := (Finset.mem_filter.mp hprF).2
          rw [hPl] at h
          exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨by simpa using h.2.2.2.2.2.2.1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.2.2.1⟩⟩, h.2.2.2.2.2.2.2⟩
        have hOpenB := (open_primLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
          hx1a.symm hx1Gt regOther hLO.1 hLO.2).1
        have h64N : (if regOther.1.isRight then 64 * ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther)
            else 64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther)) ≤
            64 * (n : ℝ) * wOther := by
          have hW : wOther = concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther) := by simp [wOther, hPl]
          rw [hW]; split_ifs
          · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_self hnPos.le (by exact_mod_cast (show 1 ≤ m_micro * RB2 by nlinarith))) (by norm_num)) (Real.exp_pos _).le
          · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_self hnPos.le (by exact_mod_cast hRB2)) (by norm_num)) (Real.exp_pos _).le
        have hCardLe : ((F.filter fun pr => pr.1 = x₁).card : ℝ) ≤ 64 * (n : ℝ) * wOther := by
          have h1 : (F.filter fun pr => pr.1 = x₁).card ≤ (st.openSet ∩ primLinePts a x₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regOther).card := by
            rw [← Finset.card_image_of_injOn hInj2]; exact Finset.card_le_card hSub2
          exact le_trans (by exact_mod_cast h1) (le_trans hOpenB h64N)
        refine le_trans hCardLe ?_
        have hM := mul_le_mul_of_nonneg_left (mul_le_mul hPow1 hLogGe1 zero_le_one (by positivity))
          (show 0 ≤ 64 * (n : ℝ) * wOther by positivity)
        linarith
      · -- `plOther = true`: since `x₁ ∈ st.openSet`, `|st.placed ∩ primLinePts a x₁| ≤ 1` by `StateInvariant`!
        have hCardPl : ((F.filter fun pr => pr.1 = x₁).card : ℝ) ≤ 1 := by
          have h1 : (F.filter fun pr => pr.1 = x₁).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro p₁ hp₁ p₂ hp₂
            rcases Finset.mem_filter.mp hp₁ with ⟨hp1F, h1Eq⟩
            rcases Finset.mem_filter.mp hp₂ with ⟨hp2F, h2Eq⟩
            have h1 := (Finset.mem_filter.mp hp1F).2; have h2 := (Finset.mem_filter.mp hp2F).2
            rw [hPl] at h1 h2
            refine Prod.ext (h1Eq.trans h2Eq.symm) ?_
            by_contra hne
            have hp1Mem : p₁.2 ∈ st.placed := by simpa using h1.2.2.2.2.2.2.1
            have hp2Mem : p₂.2 ∈ st.placed := by simpa using h2.2.2.2.2.2.2.1
            have hCol1 : p₁.2 ∈ bdyLinePts (a, x₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1Eq ▸ h1.2.2.2.1⟩
            have hCol2 : p₂.2 ∈ bdyLinePts (a, x₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2Eq ▸ h2.2.2.2.1⟩
            have hx1L : x₁ ∈ bdyLinePts (a, x₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold Collinear; ring⟩
            exact hInv.2.2.1 x₁ hx1Op p₁.2 hp1Mem p₂.2 hp2Mem hne (collinear_of_three_mem_bdyLinePts hx1a.symm hCol1 hCol2 hx1L)
          exact_mod_cast h1
        have hW : wOther = 1 / (n : ℝ) := by simp [wOther, hPl]
        rw [hW]
        refine le_trans hCardPl ?_
        have hM : 1 ≤ ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) * wPin) * (64 * Real.log (n : ℝ)) := by
          have h1 : (1 : ℝ) ≤ 64 * Real.log (n : ℝ) := by linarith
          nlinarith
        have hEq : ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) * wPin) * (64 * Real.log (n : ℝ)) =
            64 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * (1 / (n : ℝ)) := by
          field_simp [hnPos.ne'] <;> ring
        linarith
    calc (F.card : ℝ)
        ≤ _ := le_trans hPart (Finset.sum_le_sum hFib)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hDom1 (by have : 0 ≤ wPin := (Real.exp_pos _).le; positivity)
      _ = _ := one_mul _

section

attribute [local implicit_reducible] StkResIdx.pathLen

set_option maxHeartbeats 800000 in
/-- **DYNAMIC `StkResIdx` BAND-1 LINE PINNING (`card_stkBase_band1_pin_le`)**:
    For ANY `r : StkResIdx` (`r.root ∉ st.placed`), frozen placed midpoints `P_old`, ANY open non-root
    slot `iStar` (`iStar.1 ≠ 0`, `¬ ∃ j ∈ P_old, iStar = midSlot j`), and Band-1 line `l`,
    saves **`n^{-0.955 ε₀}`** (times `m_micro^2` at depth 1)! -/
theorem card_stkBase_band1_pin_le {n M_dir RB2 R_bdy m_micro D₀ M_stk k : ℕ}
    (hn3 : 3 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hRoot : r.root ∉ st.placed)
    (P_old : Finset (Fin r.pathLen))
    (iStar : Fin (2 * r.pathLen + 1)) (hi0 : iStar.1 ≠ 0)
    (hiOpen : ¬ (∃ j ∈ P_old, iStar = midSlot j))
    (hLive : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (l : PaperBand1LineIdx n certScheduleBaseActual.R0) :
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    (((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_old i (f i)) ∧
        f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
      (C_w ^ r.pathLen) * ((m_micro : ℝ) ^ 2 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0))) *
        stkResGeoFloor certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk r *
        ∏ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)),
          slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn C_w
  let p := certScheduleBaseActual
  have _hpLblk : p.Lblk = certScheduleBaseActual.Lblk := rfl
  have _hpMstk : p.Mstk = certScheduleBaseActual.Mstk := rfl
  have _hpKpin : p.Kpin = certScheduleBaseActual.Kpin := rfl
  have _hpMaux : p.Maux = certScheduleBaseActual.Maux := rfl
  have _hpMaux60 : 60 ≤ p.Maux := p.Maux_ge_60
  let m := r.pathLen
  have hmPath : r.pathLen = m := rfl
  have hmTemplate : r.len.1 + 1 = m := rfl
  have hm1 : 1 ≤ m := by omega
  have hiStarBound : iStar.1 < 2 * m + 1 := iStar.isLt
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmPos : (0 : ℝ) < (m_micro : ℝ) := Nat.cast_pos.mpr hm
  have hmGe1 : (1 : ℝ) ≤ (m_micro : ℝ) := by exact_mod_cast hm
  have hCw64 : (64 : ℝ) ≤ C_w := le_max_left _ _
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  -- Split the rooted walk at `jStar = (iStar.1 - 1) / 2`: prefix `[0, jStar)` + triple `jStar` (`card_triple_band1_pin_le`) + suffix `[jStar + 1, m)`!
  set jStar : ℕ := (iStar.1 - 1) / 2
  have hjLt : jStar < m := by have := iStar.2; omega
  set isMid : Bool := decide (iStar.1 % 2 = 1)
  have hiVal : iStar.1 = if isMid then 2 * jStar + 1 else 2 * jStar + 2 := by
    by_cases h : iStar.1 % 2 = 1 <;> simp [isMid, jStar, h] <;> omega
  set F := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
    (∀ i ∈ walkFreeSlots (∅ : Finset (Fin m)), IsSlotActiveAt st P_old i (f i)) ∧
    f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept
  let P_pre : Finset (Fin jStar) := Finset.univ.filter fun j => (⟨j.1, by have := j.2; omega⟩ : Fin m) ∈ P_old
  let reg_pre : Fin (2 * jStar + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => r.template.region ⟨i.1, by have := i.2; omega⟩
  let F_pre := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ jStar r.root reg_pre).filter fun g =>
    ∀ i ∈ walkFreeSlots (∅ : Finset (Fin jStar)), IsSlotActiveAt st P_pre i (g i)
  let mSuf := m - 1 - jStar
  let P_suf : Finset (Fin mSuf) := Finset.univ.filter fun j => (⟨j.1 + jStar + 1, by have := j.2; omega⟩ : Fin m) ∈ P_old
  let reg_suf : Fin (2 * mSuf + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => r.template.region ⟨i.1 + 2 * jStar + 2, by have := i.2; omega⟩
  have hPreBd : (F_pre.card : ℝ) ≤ (C_w ^ jStar) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ jStar *
      ∏ i ∈ walkFreeSlots (∅ : Finset (Fin jStar)), slotWtAt hn M_dir RB2 k m_micro D₀ jStar P_pre reg_pre i := by
    have hL : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin jStar)), ¬ (∃ j ∈ P_pre, i = midSlot j) →
        paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_pre i)) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_pre i)) := fun i hi hNP => by
      refine hLive ⟨i.1, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1,
        fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
      rintro ⟨j, hj, hEq⟩
      have hjL : j.1 < jStar := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
      exact hNP ⟨⟨j.1, hjL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
        Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
    have hS := card_walk_pin_simple_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
      hQSlLo hMomMicro hMomBdy jStar r.root hRoot P_pre ∅ reg_pre hL (fun _ => r.root)
    simpa only [Finset.card_empty, pow_zero, mul_one, div_one, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, and_true] using hS
  let plOther : Bool := if isMid then false else decide ((⟨jStar, hjLt⟩ : Fin m) ∈ P_old)
  let iPin : Fin (2 * m + 1) := iStar
  let iOther : Fin (2 * m + 1) := if isMid then spineSlot ⟨jStar + 1, by omega⟩ else midSlot ⟨jStar, hjLt⟩
  have hPinVal : iPin.1 = if isMid then 2 * jStar + 1 else 2 * jStar + 2 := hiVal
  have hOthVal : iOther.1 = if isMid then 2 * jStar + 2 else 2 * jStar + 1 := by
    by_cases h : isMid = true <;> simp [iOther, h, spineSlot, midSlot] <;> omega
  have hPinMem : iPin ∈ walkFreeSlots (∅ : Finset (Fin m)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0, fun _ h => (Finset.notMem_empty _ h).elim⟩
  have hOtherMem : iOther ∈ walkFreeSlots (∅ : Finset (Fin m)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot],
      fun _ h => (Finset.notMem_empty _ h).elim⟩
  have hLivePin := hLive iPin hPinMem hiOpen
  have hLiveOther : plOther = false →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region iOther)) ∧
      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region iOther)) := fun hF => by
    refine hLive iOther hOtherMem ?_
    rintro ⟨j, hj, hEq⟩
    dsimp only [plOther, iOther] at hF hEq
    split_ifs at hF hEq with hM
    · have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega
    · have hjEq : j = ⟨jStar, hjLt⟩ := Fin.ext (by have := congrArg Fin.val hEq; simp only [midSlot, Fin.val_mk] at this ⊢; omega)
      subst hjEq; simp [hj] at hF
  -- Partition `F` by prefix `g ∈ F_pre`, then triple `jStar`, then suffix `h ∈ F_suf`:
  let prefOf : (Fin (2 * m + 1) → Fin n × Fin n) → (Fin (2 * jStar + 1) → Fin n × Fin n) :=
    fun f i => f ⟨i.1, by have := i.2; omega⟩
  let sufOf : (Fin (2 * m + 1) → Fin n × Fin n) → (Fin (2 * mSuf + 1) → Fin n × Fin n) :=
    fun f i => f ⟨i.1 + 2 * jStar + 2, by have := i.2; omega⟩
  have hPartPre : (F.card : ℝ) ≤ ∑ g ∈ F_pre, ((F.filter fun f => prefOf f = g).card : ℝ) := by
    have hSub : F ⊆ F_pre.biUnion fun g => F.filter fun f => prefOf f = g := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hRt, hReg, _, hTrip, hDist⟩
      refine Finset.mem_biUnion.mpr ⟨prefOf f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp at this; omega), hRt,
        fun i hi0' => hReg ⟨i.1, by (try dsimp only); have := i.2; omega⟩ hi0',
        fun j => hTrip ⟨j.1, by have := j.2; omega⟩,
        fun j₁ j₂ hne => hDist ⟨j₁.1, by have := j₁.2; omega⟩ ⟨j₂.1, by have := j₂.2; omega⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩, fun i hi => ?_⟩,
        Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
      have hA := hfAct ⟨i.1, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1,
        fun _ h => (Finset.notMem_empty _ h).elim⟩)
      have hIff : (∃ j ∈ P_pre, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m + 1)) = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
        · rintro ⟨j, hj, hEq⟩; have hjL : j.1 < jStar := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
          exact ⟨⟨j.1, hjL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
      unfold IsSlotActiveAt at hA ⊢; dsimp only [prefOf]; simp only [hIff]; exact hA
    exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
  have hFibPre : ∀ g ∈ F_pre, ((F.filter fun f => prefOf f = g).card : ℝ) ≤
      (C_w * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
        slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iPin *
        slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iOther) *
      ((C_w ^ mSuf) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf *
        ∏ i ∈ walkFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i) := fun g hg => by
    set a := g (spineSlot (Fin.last jStar))
    set G1 := F.filter fun f => prefOf f = g
    set Trip := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
      pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
      Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
      RB2 < bdyLineHeight (a, pr.1) ∧
      pr.1 ∈ st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region iPin) ∧
      (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
      pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region iOther)
    have hTripBd := card_triple_band1_pin_le hn3 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hInv hHS hPreExt
      hQSlLo hMomMicro hMomBdy a l isMid plOther (r.template.region iPin) (r.template.region iOther) hLivePin hLiveOther
    have hPartT : (G1.card : ℝ) ≤ ∑ pr ∈ Trip, ((G1.filter fun f => f iPin = pr.1 ∧ f iOther = pr.2).card : ℝ) := by
      have hSub : G1 ⊆ Trip.biUnion fun pr => G1.filter fun f => f iPin = pr.1 ∧ f iOther = pr.2 := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfF, hfPre⟩
        rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, hfOnL⟩
        rcases (mem_filter_any.mp hfG).2 with ⟨hInj, _, hReg, _, hTrip, _⟩
        have hfa : f (spineSlot ⟨jStar, by omega⟩) = a := by
          have := congrFun hfPre (spineSlot (Fin.last jStar)); dsimp only [prefOf, a] at this; convert this using 2; exact Fin.ext (by simp [spineSlot])
        have h1a : f iPin ≠ a := fun h => by
          have hEq := congrArg Fin.val (hInj (h.trans hfa.symm))
          change iPin.1 = 2 * jStar at hEq
          split_ifs at hPinVal <;> omega
        have h2a : f iOther ≠ a := fun h => by
          have hEq := congrArg Fin.val (hInj (h.trans hfa.symm))
          change iOther.1 = 2 * jStar at hEq
          split_ifs at hOthVal <;> omega
        have h12 : f iPin ≠ f iOther := fun h => by
          have hEq : iPin.1 = iOther.1 := congrArg Fin.val (hInj h)
          split_ifs at hPinVal hOthVal <;> omega
        have hTj := hTrip ⟨jStar, hjLt⟩
        have hCol : Collinear (Process.toZ a) (Process.toZ (f iPin)) (Process.toZ (f iOther)) := by
          have hc := hTj.1; rw [show f (spineSlot (⟨jStar, hjLt⟩ : Fin m).castSucc) = a from hfa] at hc
          by_cases hM : isMid = true
          · have hPin : f iPin = f (midSlot ⟨jStar, hjLt⟩) :=
              congrArg f (Fin.ext (by simpa [midSlot, hM] using hPinVal))
            have hOth : f iOther = f (spineSlot (⟨jStar, hjLt⟩ : Fin m).succ) :=
              congrArg f (Fin.ext (by simp [iOther, hM, spineSlot]))
            rw [hPin, hOth]
            exact hc
          · have hPin : f iPin = f (spineSlot (⟨jStar, hjLt⟩ : Fin m).succ) :=
              congrArg f (Fin.ext (by simp [hPinVal, hM, spineSlot] <;> omega))
            have hOth : f iOther = f (midSlot ⟨jStar, hjLt⟩) := by simp [iOther, hM]
            rw [hPin, hOth]
            exact collinear_swap23 hc
        have hGt : RB2 < bdyLineHeight (a, f iPin) := by
          have hH := hTj.2; rw [show f (spineSlot (⟨jStar, hjLt⟩ : Fin m).castSucc) = a from hfa] at hH
          have hc := hTj.1; rw [show f (spineSlot (⟨jStar, hjLt⟩ : Fin m).castSucc) = a from hfa] at hc
          by_cases hM : isMid = true
          · have hPin : f iPin = f (midSlot ⟨jStar, hjLt⟩) :=
              congrArg f (Fin.ext (by simpa [midSlot, hM] using hPinVal))
            have haZ : a ≠ f (spineSlot (⟨jStar, hjLt⟩ : Fin m).succ) := fun h => by
              have := congrArg Fin.val (hInj (hfa.trans h)); dsimp [spineSlot] at this; omega
            rw [hPin, bdyLineHeight_eq_of_collinear_ne (hPin ▸ h1a.symm) haZ hc]
            exact hH
          · have hPin : f iPin = f (spineSlot (⟨jStar, hjLt⟩ : Fin m).succ) :=
              congrArg f (Fin.ext (by simp [hPinVal, hM, spineSlot] <;> omega))
            rw [hPin]
            exact hH
        have hPinOp : f iPin ∈ st.openSet := by
          have hA := hfAct iPin hPinMem; unfold IsSlotActiveAt at hA; rwa [if_neg hiOpen] at hA
        have hOthSt : if plOther then f iOther ∈ st.placed else f iOther ∈ st.openSet := by
          have hA := hfAct iOther hOtherMem
          by_cases hM : isMid = true
          · have hSpine := (isSlotActiveAt_spineSlot st P_old ⟨jStar + 1, by omega⟩ _).mp
              (by simpa [iOther, hM] using hA)
            simpa [plOther, iOther, hM] using hSpine
          · have hMid := (isSlotActiveAt_midSlot st P_old ⟨jStar, hjLt⟩ _).mp
              (by simpa [iOther, hM] using hA)
            simpa [plOther, iOther, hM] using hMid
        refine Finset.mem_biUnion.mpr ⟨(f iPin, f iOther), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          h1a, h2a, h12, hCol, hGt,
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hPinOp, hfOnL⟩, hReg iPin hi0⟩,
          hOthSt, hReg iOther (by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot])⟩,
          Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hFibT : ∀ pr ∈ Trip, ((G1.filter fun f => f iPin = pr.1 ∧ f iOther = pr.2).card : ℝ) ≤
        (C_w ^ mSuf) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i := fun pr hpr => by
      let zNext : Fin n × Fin n := if isMid then pr.2 else pr.1
      have hzNextNP : zNext ∉ st.placed := by
        have h := (Finset.mem_filter.mp hpr).2
        dsimp only [zNext]; split_ifs with hM
        · have hPlF : plOther = false := by simp [plOther, hM]
          rw [hPlF] at h; exact Finset.disjoint_left.mp hDisj (by simpa using h.2.2.2.2.2.2.1)
        · exact Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp h.2.2.2.2.2.1).1).1
      have hInjS : Set.InjOn sufOf ((G1.filter fun f => f iPin = pr.1 ∧ f iOther = pr.2) : Set _) := by
        intro f₁ hf₁ f₂ hf₂ hEq
        have h1 := Finset.mem_filter.mp hf₁; have h2 := Finset.mem_filter.mp hf₂
        have hp1 := (Finset.mem_filter.mp h1.1).2; have hp2 := (Finset.mem_filter.mp h2.1).2
        funext i
        by_cases hLt : i.1 < 2 * jStar + 1
        · have := congrFun (hp1.trans hp2.symm) ⟨i.1, hLt⟩; simpa [prefOf] using this
        · by_cases hEq1 : i.1 = 2 * jStar + 1
          · by_cases hM : isMid = true
            · have hiE : i = iPin := Fin.ext (by dsimp [iPin]; rw [hiVal, if_pos hM]; omega)
              rw [hiE, h1.2.1, h2.2.1]
            · have hiE : i = iOther := Fin.ext (by dsimp [iOther]; rw [if_neg hM]; dsimp [midSlot]; omega)
              rw [hiE, h1.2.2, h2.2.2]
          · have hT := congrFun hEq ⟨i.1 - (2 * jStar + 2), by have := i.2; omega⟩
            dsimp only [sufOf] at hT
            have hIdx : (⟨i.1 - (2 * jStar + 2) + 2 * jStar + 2, by have := i.2; omega⟩ : Fin (2 * m + 1)) = i := Fin.ext (by (try dsimp only); omega)
            rwa [hIdx] at hT
      have hSubS : (G1.filter fun f => f iPin = pr.1 ∧ f iOther = pr.2).image sufOf ⊆
          (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ mSuf zNext reg_suf).filter fun h =>
            ∀ i ∈ walkFreeSlots (∅ : Finset (Fin mSuf)), IsSlotActiveAt st P_suf i (h i) := by
        intro h hh; rcases Finset.mem_image.mp hh with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfG1, hf1, hf2⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hfG1).1 with ⟨hfG, hfAct, _⟩
        rcases (mem_filter_any.mp hfG).2 with ⟨hInjF, _, hRegF, _, hTripF, hDistF⟩
        let shift : Fin mSuf → Fin m := fun j => ⟨j.1 + jStar + 1, by have := j.2; omega⟩
        have hShiftInj : Function.Injective shift := fun a b h => Fin.ext (by
          have hval := congrArg Fin.val h
          dsimp [shift] at hval
          omega)
        have hShift0 (j : Fin mSuf) : sufOf f (spineSlot j.castSucc) = f (spineSlot (shift j).castSucc) :=
          congrArg f (Fin.ext (by dsimp [sufOf, spineSlot, shift]; omega))
        have hShift1 (j : Fin mSuf) : sufOf f (midSlot j) = f (midSlot (shift j)) :=
          congrArg f (Fin.ext (by dsimp [sufOf, midSlot, shift]; omega))
        have hShift2 (j : Fin mSuf) : sufOf f (spineSlot j.succ) = f (spineSlot (shift j).succ) :=
          congrArg f (Fin.ext (by dsimp [sufOf, spineSlot, shift]; omega))
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i₁ i₂ hEq => Fin.ext (by have := congrArg Fin.val (hInjF hEq); dsimp at this; omega), ?_,
          fun i _ => hRegF ⟨i.1 + 2 * jStar + 2, by have := i.2; omega⟩ (by dsimp only; omega),
          ?_, ?_⟩, fun i hi => ?_⟩
        · dsimp only [sufOf, zNext]; split_ifs with hM
          · convert hf2 using 2; dsimp [iOther]; rw [if_pos hM]; exact Fin.ext (by dsimp [spineSlot]; omega)
          · convert hf1 using 2; exact Fin.ext (by dsimp [iPin, spineSlot]; rw [hiVal, if_neg hM]; omega)
        · intro j
          simpa only [hShift0, hShift1, hShift2] using hTripF (shift j)
        · intro j₁ j₂ hne
          simpa only [hShift0, hShift2] using hDistF (shift j₁) (shift j₂) (fun h => hne (hShiftInj h))
        · have hA := hfAct ⟨i.1 + 2 * jStar + 2, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp only; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
          have hIff : (∃ j ∈ P_suf, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1 + 2 * jStar + 2, by have := i.2; omega⟩ : Fin (2 * m + 1)) = midSlot j) := by
            constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + jStar + 1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
                Fin.ext (by dsimp [midSlot]; omega)⟩
            · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
              exact ⟨⟨j.1 - jStar - 1, by (try dsimp only); have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
          unfold IsSlotActiveAt at hA ⊢; dsimp only [sufOf]; simp only [hIff]; exact hA
      have hLiveS : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin mSuf)), ¬ (∃ j ∈ P_suf, i = midSlot j) →
          paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_suf i)) ∧
          k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_suf i)) := fun i _ hNP => by
        refine hLive ⟨i.1 + 2 * jStar + 2, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp only; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
        rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
        exact hNP ⟨⟨j.1 - jStar - 1, by (try dsimp only); have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
      have hSufBd := card_walk_pin_simple_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
        hQSlLo hMomMicro hMomBdy mSuf zNext hzNextNP P_suf ∅ reg_suf hLiveS (fun _ => zNext)
      simp only [Finset.card_empty, pow_zero, mul_one, div_one, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, and_true] at hSufBd
      have hCardLe := (Finset.card_image_of_injOn hInjS).symm.le.trans (Finset.card_le_card hSubS)
      exact le_trans (by exact_mod_cast hCardLe) hSufBd
    have hWtPin : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region iPin)) =
        slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iPin := by
      unfold slotWtAt; rw [if_neg hiOpen]
    have hWtOther : (if plOther then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region iOther))) =
        slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iOther := by
      by_cases hM : isMid = true
      · simpa [plOther, iOther, hM] using
          (slotWtAt_spineSlot hn M_dir RB2 k m_micro D₀ m P_old r.template.region ⟨jStar + 1, by omega⟩).symm
      · simpa [plOther, iOther, hM] using
          (slotWtAt_midSlot hn M_dir RB2 k m_micro D₀ m P_old r.template.region ⟨jStar, hjLt⟩).symm
    have hTripLe : (Trip.card : ℝ) ≤ C_w * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) *
        ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iPin *
        slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iOther := by
      rw [← hWtPin, ← hWtOther]
      refine le_trans hTripBd ?_
      have hP0 : 0 ≤ ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region iPin)) *
          (if plOther then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region iOther))) := by
        rw [hWtPin, hWtOther]
        exact mul_nonneg (mul_nonneg (by positivity) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
          (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
      convert mul_le_mul_of_nonneg_right hCw64 hP0 using 1 <;> ring
    calc (G1.card : ℝ)
        ≤ (Trip.card : ℝ) * ((C_w ^ mSuf) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf *
            ∏ i ∈ walkFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i) := by
          refine le_trans (le_trans hPartT (Finset.sum_le_sum hFibT)) ?_; rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hTripLe (mul_nonneg (by positivity)
            (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
  -- Product identity across prefix + triple `jStar` + suffix:
  have hProdAll : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin jStar)), slotWtAt hn M_dir RB2 k m_micro D₀ jStar P_pre reg_pre i) *
      (slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iPin *
       slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iOther) *
      (∏ i ∈ walkFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i) =
      ∏ i ∈ walkFreeSlots (∅ : Finset (Fin m)), slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region i := by
    let fPre : Fin (2 * jStar + 1) → Fin (2 * m + 1) := fun i => ⟨i.1, by have := i.2; omega⟩
    let fSuf : Fin (2 * mSuf + 1) → Fin (2 * m + 1) := fun i => ⟨i.1 + 2 * jStar + 2, by have := i.2; omega⟩
    have hPreEq : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin jStar)), slotWtAt hn M_dir RB2 k m_micro D₀ jStar P_pre reg_pre i) =
        ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin jStar))).image fPre, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region i := by
      rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fPre] at this; omega))]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hIff : (∃ j ∈ P_pre, i = midSlot j) ↔ (∃ j ∈ P_old, fPre i = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
        · rintro ⟨j, hj, hEq⟩; have hjL : j.1 < jStar := by have := congrArg Fin.val hEq; dsimp [fPre, midSlot] at this; have := i.2; omega
          exact ⟨⟨j.1, hjL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [fPre, midSlot] at this ⊢; omega)⟩
      unfold slotWtAt
      split_ifs with hPart hFull hFull'
      · rfl
      · exact (hFull (hIff.mp hPart)).elim
      · exact (hPart (hIff.mpr hFull')).elim
      · rfl
    have hSufEq : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i) =
        ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin mSuf))).image fSuf, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region i := by
      rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fSuf] at this; omega))]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hIff : (∃ j ∈ P_suf, i = midSlot j) ↔ (∃ j ∈ P_old, fSuf i = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + jStar + 1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
            Fin.ext (by dsimp [fSuf, midSlot]; omega)⟩
        · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [fSuf, midSlot] at this
          exact ⟨⟨j.1 - jStar - 1, by (try dsimp only); have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
      unfold slotWtAt
      split_ifs with hPart hFull hFull'
      · rfl
      · exact (hFull (hIff.mp hPart)).elim
      · exact (hPart (hIff.mpr hFull')).elim
      · rfl
    have hSetEq : walkFreeSlots (∅ : Finset (Fin m)) =
        insert iPin (insert iOther (((walkFreeSlots (∅ : Finset (Fin jStar))).image fPre) ∪
          ((walkFreeSlots (∅ : Finset (Fin mSuf))).image fSuf))) := by
      ext i; simp only [walkFreeSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        IsEmpty.forall_iff, implies_true, and_true, Finset.mem_insert, Finset.mem_union, Finset.mem_image, fPre, fSuf]
      constructor
      · intro hi0'
        by_cases hLt : i.1 < 2 * jStar + 1
        · right; right; left; exact ⟨⟨i.1, hLt⟩, hi0', Fin.ext rfl⟩
        · by_cases hEq1 : i.1 = 2 * jStar + 1
          · by_cases hM : isMid = true
            · left; exact Fin.ext (by dsimp [iPin]; rw [hiVal, if_pos hM]; omega)
            · right; left; exact Fin.ext (by dsimp [iOther]; rw [if_neg hM]; dsimp [midSlot]; omega)
          · by_cases hEq2 : i.1 = 2 * jStar + 2
            · by_cases hM : isMid = true
              · right; left; exact Fin.ext (by dsimp [iOther]; rw [if_pos hM]; dsimp [spineSlot]; omega)
              · left; exact Fin.ext (by dsimp [iPin]; rw [hiVal, if_neg hM]; omega)
            · right; right; right
              exact ⟨⟨i.1 - (2 * jStar + 2), by have := i.2; omega⟩,
                by dsimp only; omega, Fin.ext (by dsimp only; omega)⟩
      · rintro (rfl | rfl | (⟨i', hi', rfl⟩ | ⟨i', _, rfl⟩))
        · exact hi0
        · dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot]
        · exact hi'
        · dsimp only
          omega
    have hPinNeOth : iPin ≠ iOther := fun h => by
      have hEq := congrArg Fin.val h
      split_ifs at hPinVal hOthVal <;> omega
    have hBetweenNotU (i : Fin (2 * m + 1)) (hLo : 2 * jStar < i.1) (hHi : i.1 ≤ 2 * jStar + 2) :
        i ∉ ((walkFreeSlots (∅ : Finset (Fin jStar))).image fPre) ∪
          ((walkFreeSlots (∅ : Finset (Fin mSuf))).image fSuf) := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
        have heq : j.1 = i.1 := congrArg Fin.val hj
        have hjLt := j.isLt
        omega
      · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
        have hval : j.1 + 2 * jStar + 2 = i.1 := congrArg Fin.val heq
        have hj0 := (Finset.mem_filter.mp hj).2.1
        omega
    have hPinNotU : iPin ∉ ((walkFreeSlots (∅ : Finset (Fin jStar))).image fPre) ∪ ((walkFreeSlots (∅ : Finset (Fin mSuf))).image fSuf) := by
      apply hBetweenNotU iPin <;> split_ifs at hPinVal <;> omega
    have hOthNotU : iOther ∉ ((walkFreeSlots (∅ : Finset (Fin jStar))).image fPre) ∪ ((walkFreeSlots (∅ : Finset (Fin mSuf))).image fSuf) := by
      apply hBetweenNotU iOther <;> split_ifs at hOthVal <;> omega
    have hDisjPS : Disjoint ((walkFreeSlots (∅ : Finset (Fin jStar))).image fPre)
        ((walkFreeSlots (∅ : Finset (Fin mSuf))).image fSuf) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨i2, _, hEq⟩
      have := congrArg Fin.val hEq; dsimp [fPre, fSuf] at this; have := i1.2; omega
    rw [hSetEq, Finset.prod_insert (by simp [hPinNeOth, hPinNotU]),
        Finset.prod_insert hOthNotU, Finset.prod_union hDisjPS, ← hPreEq, ← hSufEq]
    ring
  -- Compare `((n² ln n)^m)` with `m_micro² * stkResGeoFloor r`:
  have hFlCmp : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m ≤
      (m_micro : ℝ) ^ 2 * stkResGeoFloor p.R0 M_dir m_micro D₀ M_stk r := by
    unfold stkResGeoFloor; split_ifs with hD1
    · have hmEq : m = r.len.1 + 1 := rfl
      rw [hmEq, pow_succ']
      have hScaleBGe : ((n : ℝ) / (m_micro : ℝ)) ^ 2 ≤ egloScaleB n m_micro := by
        unfold egloScaleB
        have h1 : (n : ℝ) / (m_micro : ℝ) ≤ ((n / m_micro + 1 : ℕ) : ℝ) := by
          rw [div_le_iff₀ hmPos]; push_cast
          have := Nat.div_add_mod n m_micro; have := Nat.mod_lt n hm
          exact_mod_cast (by nlinarith : n ≤ (n / m_micro + 1) * m_micro)
        simpa using pow_le_pow_left₀ (by positivity) h1 2
      calc ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.len.1
          = (m_micro : ℝ) ^ 2 * ((((n : ℝ) / (m_micro : ℝ)) ^ 2 * Real.log (n : ℝ)) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.len.1) := by
              field_simp [hmPos.ne']
        _ ≤ (m_micro : ℝ) ^ 2 * (egloScaleB n m_micro * Real.log (n : ℝ) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.len.1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScaleBGe (by linarith)) (by positivity)) (by positivity)
    · have hm2 : (1 : ℝ) ≤ (m_micro : ℝ) ^ 2 := one_le_pow₀ hmGe1
      calc ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m
          = 1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m := (one_mul _).symm
        _ ≤ (m_micro : ℝ) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m :=
            mul_le_mul_of_nonneg_right hm2 (by positivity)
  have hmSum : jStar + 1 + mSuf = m := by omega
  have hPowSplit (x : ℝ) : x ^ m = (x ^ jStar) * x * (x ^ mSuf) := by
    calc x ^ m = x ^ (jStar + 1 + mSuf) := congrArg (x ^ ·) hmSum.symm
      _ = _ := by rw [pow_add, pow_add, pow_one]
  calc (F.card : ℝ)
      ≤ (F_pre.card : ℝ) * ((C_w * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iPin *
          slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iOther) *
        ((C_w ^ mSuf) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i)) := by
        refine le_trans (le_trans hPartPre (Finset.sum_le_sum hFibPre)) ?_; rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((C_w ^ jStar) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ jStar *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin jStar)), slotWtAt hn M_dir RB2 k m_micro D₀ jStar P_pre reg_pre i) * _ :=
        mul_le_mul_of_nonneg_right hPreBd (mul_nonneg
          (mul_nonneg (mul_nonneg (by positivity) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)))
    _ = (C_w ^ m) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin m)), slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region i := by
        rw [← hProdAll, hPowSplit C_w, hPowSplit ((n : ℝ) ^ 2 * Real.log (n : ℝ))]
        ring
    _ ≤ _ := by
        have hM := mul_le_mul_of_nonneg_left hFlCmp (show 0 ≤ (C_w ^ m) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) by positivity)
        have hProdNN : 0 ≤ ∏ i ∈ walkFreeSlots (∅ : Finset (Fin m)),
            slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region i :=
          Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
        have hM2 := mul_le_mul_of_nonneg_right hM hProdNN
        convert hM2 using 1 <;> dsimp only [m, p] <;> ring

end

section

-- Keep dependent `ConResIdx` slot indices reducible across tier dispatch and helpers.
attribute [local implicit_reducible] ConResIdx.pathLen ConResIdx.template

set_option maxHeartbeats 1200000 in
/-- Left-prefix segment Band-1 line pinning helper (`(iS.1 - 1) / 2 + L_blk < m'`). -/
private theorem card_conSeg_band1_pin_left_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (l : PaperBand1LineIdx n certScheduleBaseActual.R0)
    (m' : ℕ) (hm'Lo : certScheduleBaseActual.Maux - 2 ≤ m') (hm'Hi : m' ≤ certScheduleBaseActual.Mstk)
    (a b : Fin n × Fin n) (_hab : a ≠ b) (ha : a ∉ st.placed) (_hb : b ∉ st.placed)
    (P' : Finset (Fin m'))
    (reg' : Fin (2 * m' + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (iS : Fin (2 * m' + 1)) (hiS0 : iS.1 ≠ 0) (hiSL : iS.1 ≠ 2 * m')
    (hiSLeft : (iS.1 - 1) / 2 + certScheduleBaseActual.Lblk < m')
    (hiSOpen : ¬ (∃ j ∈ P', iS = midSlot j))
    (hLive' : ∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), ¬ (∃ j ∈ P', i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg' i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg' i))) :
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    (((geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
        (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
        (∀ i j : Fin (2 * m' + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m') → ¬ (i.1 = 2 * m' ∧ j.1 = 0) →
          certScheduleBaseActual.R0 < bdyLineHeight (f i, f j)) ∧
        f iS ∈ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
      (C_w ^ m') * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
  intro hn C_w
  let p := certScheduleBaseActual
  have _hpLblk : p.Lblk = certScheduleBaseActual.Lblk := rfl
  have _hpMstk : p.Mstk = certScheduleBaseActual.Mstk := rfl
  have _hpKpin : p.Kpin = certScheduleBaseActual.Kpin := rfl
  have _hpMaux : p.Maux = certScheduleBaseActual.Maux := rfl
  have _hpMaux60 : 60 ≤ p.Maux := p.Maux_ge_60
  have hm'Lo' : p.Maux - 2 ≤ m' := hm'Lo
  have hm'Hi' : m' ≤ p.Mstk := hm'Hi
  have hiSLeft' : (iS.1 - 1) / 2 + p.Lblk < m' := hiSLeft
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le
      (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogNN : (0 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  set L := p.Lblk
  set s := m' - L
  have hL4 : 4 ≤ L := by
    have h4 := p.Lblk_ge_four_div_eps0; rw [certScheduleBaseActual_eps0] at h4
    exact_mod_cast (le_trans (by unfold certEps0; norm_num : (4 : ℝ) ≤ 4 / certEps0) h4)
  have hsPos : 1 ≤ s := by omega
  have hsSum : s + L = m' := by omega
  set G := (geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
    (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
    (∀ i j : Fin (2 * m' + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m') → ¬ (i.1 = 2 * m' ∧ j.1 = 0) →
      certScheduleBaseActual.R0 < bdyLineHeight (f i, f j)) ∧
    f iS ∈ latticeLinePts l.dir l.toLatticeIntercept
  have hsGe2 : 2 ≤ s := by
    have hM := p.Maux_ge_Kpin_blocks
    have hK : 2 ≤ p.Kpin := by unfold ScheduleBase.Kpin; omega
    have : 2 * (L + 1) + 6 ≤ p.Maux := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right (L + 1) hK) 6) hM
    omega
  let P_L : Finset (Fin s) := Finset.univ.filter fun j => (⟨j.1, by have := j.2; omega⟩ : Fin m') ∈ P'
  let jS : ℕ := (iS.1 - 1) / 2
  have hjSLt : jS < s := by omega
  set isMid : Bool := decide (iS.1 % 2 = 1)
  have hiVal : iS.1 = if isMid then 2 * jS + 1 else 2 * jS + 2 := by
    by_cases h : iS.1 % 2 = 1 <;> simp [isMid, jS, h] <;> omega
  let iPin : Fin (2 * m' + 1) := iS
  let iOther : Fin (2 * m' + 1) := if isMid then spineSlot ⟨jS + 1, by omega⟩ else midSlot ⟨jS, by omega⟩
  let plOther : Bool := if isMid then false else decide ((⟨jS, by omega⟩ : Fin m') ∈ P')
  let P1 : Finset (Fin jS) := Finset.univ.filter fun j => (⟨j.1, by have := j.2; omega⟩ : Fin m') ∈ P'
  let reg1 : Fin (2 * jS + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg' ⟨i.1, by have := i.2; omega⟩
  let m2 := s - 1 - jS
  let P2 : Finset (Fin m2) := Finset.univ.filter fun j => (⟨j.1 + jS + 1, by have := j.2; omega⟩ : Fin m') ∈ P'
  let reg2 : Fin (2 * m2 + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg' ⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩
  -- Walk `[0, s)` with Band-1 pin at `iS` → bound by `C_w^s * n^{-0.955 ε₀} * (n² ln n)^s * ∏_{0..2s} slotWtAt`!
  let F_walk := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ s a (fun i => reg' ⟨i.1, by have := i.2; omega⟩)).filter fun g =>
    (∀ i ∈ walkFreeSlots (∅ : Finset (Fin s)), IsSlotActiveAt st P_L i (g i)) ∧
    g ⟨iS.1, by omega⟩ ∈ latticeLinePts l.dir l.toLatticeIntercept ∧
    g (spineSlot (Fin.last s)) ≠ b
  let F1 := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ jS a reg1).filter fun g =>
    ∀ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), IsSlotActiveAt st P1 i (g i)
  have hF1Bd : (F1.card : ℝ) ≤ (C_w ^ jS) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ jS *
      ∏ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), slotWtAt hn M_dir RB2 k m_micro D₀ jS P1 reg1 i := by
    have hS := card_walk_pin_simple_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
      hQSlLo hMomMicro hMomBdy jS a ha P1 ∅ reg1 (fun i hi hNP => by
        refine hLive' ⟨i.1, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1,
          by dsimp only; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
        rintro ⟨j, hj, hEq⟩; have hjL : j.1 < jS := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
        exact hNP ⟨⟨j.1, hjL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
          Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩) (fun _ => a)
    simpa only [Finset.card_empty, pow_zero, mul_one, div_one, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, and_true] using hS
  have hLivePin : paperRefinedCellIsLive p.R0 (band3RegionResCell (reg' iPin)) ∧
      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg' iPin)) :=
    hLive' iPin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS0, hiSL, fun _ h => (Finset.notMem_empty _ h).elim⟩) hiSOpen
  have hLiveOth : plOther = false →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (reg' iOther)) ∧
      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg' iOther)) := fun hF => by
    refine hLive' iOther (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot],
      by dsimp [iOther]; split_ifs <;> (dsimp [spineSlot, midSlot]; omega),
      fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
    rintro ⟨j, hj, hEq⟩; dsimp only [plOther, iOther] at hF hEq
    split_ifs at hF hEq with hM
    · have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega
    · have hjEq : j = ⟨jS, by omega⟩ := Fin.ext (by have := congrArg Fin.val hEq; simp only [midSlot, Fin.val_mk] at this ⊢; omega)
      rw [hjEq] at hj
      simp [hj] at hF
  have hFwalkBd : (F_walk.card : ℝ) ≤ (C_w ^ s) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) *
      ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s *
      ∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_L (fun i => reg' ⟨i.1, by have := i.2; omega⟩) i := by
    let pref1 : (Fin (2 * s + 1) → Fin n × Fin n) → (Fin (2 * jS + 1) → Fin n × Fin n) :=
      fun g i => g ⟨i.1, by have := i.2; omega⟩
    let suf2 : (Fin (2 * s + 1) → Fin n × Fin n) → (Fin (2 * m2 + 1) → Fin n × Fin n) :=
      fun g i => g ⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩
    have hP1 : (F_walk.card : ℝ) ≤ ∑ g₁ ∈ F1, ((F_walk.filter fun g => pref1 g = g₁).card : ℝ) := by
      have hSub : F_walk ⊆ F1.biUnion fun g₁ => F_walk.filter fun g => pref1 g = g₁ := by
        intro g hg; rcases Finset.mem_filter.mp hg with ⟨hgG, hgAct, _, _⟩
        rcases (Finset.mem_filter.mp hgG).2 with ⟨hInj, hRt, hReg, hTrip, hDist⟩
        refine Finset.mem_biUnion.mpr ⟨pref1 g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp at this; omega), hRt,
          fun i hi0' => hReg ⟨i.1, by (try dsimp only); have := i.2; omega⟩ hi0',
          fun j => hTrip ⟨j.1, by have := j.2; omega⟩,
          fun j₁ j₂ hne => hDist ⟨j₁.1, by have := j₁.2; omega⟩ ⟨j₂.1, by have := j₂.2; omega⟩
            (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩, fun i hi => ?_⟩,
          Finset.mem_filter.mpr ⟨hg, rfl⟩⟩
        have hA := hgAct ⟨i.1, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1,
          fun _ h => (Finset.notMem_empty _ h).elim⟩)
        have hIff : (∃ j ∈ P1, i = midSlot j) ↔ (∃ j ∈ P_L, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * s + 1)) = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
          · rintro ⟨j, hj, hEq⟩; have hjL : j.1 < jS := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
            exact ⟨⟨j.1, hjL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
        unfold IsSlotActiveAt at hA ⊢; dsimp only [pref1]; simp only [hIff]; exact hA
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    let iPinS : Fin (2 * s + 1) := ⟨iPin.1, by dsimp [iPin]; omega⟩
    let iOthS : Fin (2 * s + 1) := ⟨iOther.1, by dsimp [iOther]; split_ifs <;> (dsimp [spineSlot, midSlot]; omega)⟩
    have hPinSVal : iPinS.1 = if isMid then 2 * jS + 1 else 2 * jS + 2 := hiVal
    have hOthSVal : iOthS.1 = if isMid then 2 * jS + 2 else 2 * jS + 1 := by
      by_cases h : isMid = true <;> simp [iOthS, iOther, h, spineSlot, midSlot] <;> omega
    have hFib1 : ∀ (g₁ : Fin (2 * jS + 1) → Fin n × Fin n), g₁ ∈ F1 →
        ((F_walk.filter fun g => pref1 g = g₁).card : ℝ) ≤
        (C_w * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iPin *
          slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iOther) *
        ((C_w ^ m2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i) := fun g₁ hg₁ => by
      set a₁ := g₁ (spineSlot (Fin.last jS))
      set Gw := F_walk.filter fun g => pref1 g = g₁
      set Trip := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
        pr.1 ≠ a₁ ∧ pr.2 ≠ a₁ ∧ pr.1 ≠ pr.2 ∧
        Collinear (Process.toZ a₁) (Process.toZ pr.1) (Process.toZ pr.2) ∧
        RB2 < bdyLineHeight (a₁, pr.1) ∧
        pr.1 ∈ st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg' iPin) ∧
        (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
        pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (reg' iOther)
      have hTripBd := card_triple_band1_pin_le (by omega) hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hInv hHS hPreExt
        hQSlLo hMomMicro hMomBdy a₁ l isMid plOther (reg' iPin) (reg' iOther) hLivePin hLiveOth
      have hPartT : (Gw.card : ℝ) ≤ ∑ pr ∈ Trip, ((Gw.filter fun g => g iPinS = pr.1 ∧ g iOthS = pr.2).card : ℝ) := by
        have hSub : Gw ⊆ Trip.biUnion fun pr => Gw.filter fun g => g iPinS = pr.1 ∧ g iOthS = pr.2 := by
          intro g hg; rcases Finset.mem_filter.mp hg with ⟨hgW, hgPre⟩
          rcases Finset.mem_filter.mp hgW with ⟨hgG, hgAct, hgOnL, _⟩
          rcases (Finset.mem_filter.mp hgG).2 with ⟨hInj, _, hReg, hTrip, _⟩
          have hga : g (spineSlot ⟨jS, by omega⟩) = a₁ := by
            have := congrFun hgPre (spineSlot (Fin.last jS)); dsimp only [pref1, a₁] at this; convert this using 2; exact Fin.ext (by simp [spineSlot])
          have h1a : g iPinS ≠ a₁ := fun h => by
            have := congrArg Fin.val (hInj (h.trans hga.symm)); dsimp [iPinS, iPin, spineSlot] at this; split_ifs at hiVal <;> omega
          have h2a : g iOthS ≠ a₁ := fun h => by
            have heq : iOthS.1 = 2 * jS := congrArg Fin.val (hInj (h.trans hga.symm))
            split_ifs at hOthSVal <;> omega
          have h12 : g iPinS ≠ g iOthS := fun h => by
            have heq : iPinS.1 = iOthS.1 := congrArg Fin.val (hInj h)
            split_ifs at hPinSVal hOthSVal <;> omega
          have hTj := hTrip ⟨jS, hjSLt⟩
          have hCol : Collinear (Process.toZ a₁) (Process.toZ (g iPinS)) (Process.toZ (g iOthS)) := by
            have hc := hTj.1; rw [show g (spineSlot (⟨jS, hjSLt⟩ : Fin s).castSucc) = a₁ from hga] at hc
            by_cases hM : isMid = true
            · have hE1 : iPinS = midSlot ⟨jS, hjSLt⟩ := Fin.ext (by dsimp [iPinS, iPin, midSlot]; rw [hiVal, if_pos hM])
              have hE2 : iOthS = spineSlot (⟨jS, hjSLt⟩ : Fin s).succ := Fin.ext (by dsimp [iOthS, iOther]; rw [if_pos hM]; rfl)
              rw [hE1, hE2]; exact hc
            · have hE1 : iPinS = spineSlot (⟨jS, hjSLt⟩ : Fin s).succ := Fin.ext (by dsimp [iPinS, iPin, spineSlot]; rw [hiVal, if_neg hM]; omega)
              have hE2 : iOthS = midSlot ⟨jS, hjSLt⟩ := Fin.ext (by dsimp [iOthS, iOther]; rw [if_neg hM]; rfl)
              rw [hE1, hE2]; exact collinear_swap23 hc
          have hGt : RB2 < bdyLineHeight (a₁, g iPinS) := by
            have hH := hTj.2; rw [show g (spineSlot (⟨jS, hjSLt⟩ : Fin s).castSucc) = a₁ from hga] at hH
            have hc := hTj.1; rw [show g (spineSlot (⟨jS, hjSLt⟩ : Fin s).castSucc) = a₁ from hga] at hc
            by_cases hM : isMid = true
            · have hE1 : iPinS = midSlot ⟨jS, hjSLt⟩ := Fin.ext (by dsimp [iPinS, iPin, midSlot]; rw [hiVal, if_pos hM])
              have haZ : a₁ ≠ g (spineSlot (⟨jS, hjSLt⟩ : Fin s).succ) := fun h => by
                have := congrArg Fin.val (hInj (hga.trans h)); dsimp [spineSlot] at this; omega
              rw [hE1, bdyLineHeight_eq_of_collinear_ne (hE1 ▸ h1a.symm) haZ hc]; exact hH
            · have hE1 : iPinS = spineSlot (⟨jS, hjSLt⟩ : Fin s).succ := Fin.ext (by dsimp [iPinS, iPin, spineSlot]; rw [hiVal, if_neg hM]; omega)
              rw [hE1]; exact hH
          have hPinOp : g iPinS ∈ st.openSet := by
            have hA := hgAct iPinS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS0, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            unfold IsSlotActiveAt at hA; rw [if_neg] at hA; exact hA
            rintro ⟨j, hj, hEq⟩; exact hiSOpen ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [iPinS, iPin, midSlot] at this ⊢; exact this)⟩
          have hOthSt : if plOther then g iOthS ∈ st.placed else g iOthS ∈ st.openSet := by
            have hA := hgAct iOthS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp [iOthS, iOther]; split_ifs <;> simp [spineSlot, midSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
            by_cases hM : isMid = true
            · have hE : iOthS = spineSlot ⟨jS + 1, by omega⟩ := Fin.ext (by
                simp [hOthSVal, hM, spineSlot] <;> omega)
              rw [hE] at hA
              simpa [plOther, hM, hE] using (isSlotActiveAt_spineSlot st P_L ⟨jS + 1, by omega⟩ _).mp hA
            · have hE : iOthS = midSlot ⟨jS, hjSLt⟩ := Fin.ext (by simp [hOthSVal, hM, midSlot])
              rw [hE] at hA
              have hIffP : (⟨jS, hjSLt⟩ : Fin s) ∈ P_L ↔ (⟨jS, by omega⟩ : Fin m') ∈ P' := by simp [P_L]
              simpa [plOther, hM, hE, hIffP] using (isSlotActiveAt_midSlot st P_L ⟨jS, hjSLt⟩ _).mp hA
          refine Finset.mem_biUnion.mpr ⟨(g iPinS, g iOthS), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            h1a, h2a, h12, hCol, hGt,
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hPinOp, hgOnL⟩, hReg iPinS hiS0⟩,
            hOthSt, hReg iOthS (by dsimp [iOthS, iOther]; split_ifs <;> simp [spineSlot, midSlot])⟩,
            Finset.mem_filter.mpr ⟨hg, rfl, rfl⟩⟩
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hFibT : ∀ pr ∈ Trip, ((Gw.filter fun g => g iPinS = pr.1 ∧ g iOthS = pr.2).card : ℝ) ≤
          (C_w ^ m2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 *
            ∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i := fun pr hpr => by
        let zNext : Fin n × Fin n := if isMid then pr.2 else pr.1
        have hzNextNP : zNext ∉ st.placed := by
          have h := (Finset.mem_filter.mp hpr).2
          dsimp only [zNext]; split_ifs with hM
          · have hPlF : plOther = false := by simp [plOther, hM]
            rw [hPlF] at h; exact Finset.disjoint_left.mp hDisj (by simpa using h.2.2.2.2.2.2.1)
          · exact Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp h.2.2.2.2.2.1).1).1
        have hInjS : Set.InjOn suf2 ((Gw.filter fun g => g iPinS = pr.1 ∧ g iOthS = pr.2) : Set _) := by
          intro gA hgA gB hgB hEq
          have hA := Finset.mem_filter.mp hgA; have hB := Finset.mem_filter.mp hgB
          have hpA := (Finset.mem_filter.mp hA.1).2; have hpB := (Finset.mem_filter.mp hB.1).2
          funext i
          by_cases hLt : i.1 < 2 * jS + 1
          · have := congrFun (hpA.trans hpB.symm) ⟨i.1, hLt⟩; simpa [pref1] using this
          · by_cases hEq1 : i.1 = 2 * jS + 1
            · by_cases hM : isMid = true
              · have hiE : i = iPinS := Fin.ext (by dsimp [iPinS, iPin]; rw [hiVal, if_pos hM]; omega)
                rw [hiE, hA.2.1, hB.2.1]
              · have hiE : i = iOthS := Fin.ext (by dsimp [iOthS, iOther]; rw [if_neg hM]; dsimp [midSlot]; omega)
                rw [hiE, hA.2.2, hB.2.2]
            · have hT := congrFun hEq ⟨i.1 - (2 * jS + 2), by have := i.2; omega⟩
              dsimp only [suf2] at hT
              have hIdx : (⟨i.1 - (2 * jS + 2) + 2 * jS + 2, by have := i.2; omega⟩ : Fin (2 * s + 1)) = i := Fin.ext (by (try dsimp only); omega)
              rwa [hIdx] at hT
        have hSubS : (Gw.filter fun g => g iPinS = pr.1 ∧ g iOthS = pr.2).image suf2 ⊆
            (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ m2 zNext reg2).filter fun h =>
              ∀ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), IsSlotActiveAt st P2 i (h i) := by
          intro h hh; rcases Finset.mem_image.mp hh with ⟨g, hg, rfl⟩
          rcases Finset.mem_filter.mp hg with ⟨hgW, hg1, hg2⟩
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hgW).1 with ⟨hgG, hgAct, _, _⟩
          rcases (Finset.mem_filter.mp hgG).2 with ⟨hInjF, _, hRegF, hTripF, hDistF⟩
          let shift : Fin m2 → Fin s := fun j => ⟨j.1 + jS + 1, by have := j.2; omega⟩
          have hShiftInj : Function.Injective shift := fun a b h => Fin.ext (by
            have hval := congrArg Fin.val h
            dsimp [shift] at hval
            omega)
          have hShift0 (j : Fin m2) : suf2 g (spineSlot j.castSucc) = g (spineSlot (shift j).castSucc) :=
            congrArg g (Fin.ext (by dsimp [suf2, spineSlot, shift]; omega))
          have hShift1 (j : Fin m2) : suf2 g (midSlot j) = g (midSlot (shift j)) :=
            congrArg g (Fin.ext (by dsimp [suf2, midSlot, shift]; omega))
          have hShift2 (j : Fin m2) : suf2 g (spineSlot j.succ) = g (spineSlot (shift j).succ) :=
            congrArg g (Fin.ext (by dsimp [suf2, spineSlot, shift]; omega))
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i₁ i₂ hEq => Fin.ext (by have := congrArg Fin.val (hInjF hEq); dsimp at this; omega), ?_,
            fun i _ => hRegF ⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩ (by dsimp only; omega),
            ?_, ?_⟩, fun i hi => ?_⟩
          · dsimp only [suf2, zNext]; split_ifs with hM
            · have hIdx : (⟨0 + 2 * jS + 2, by omega⟩ : Fin (2 * s + 1)) = iOthS :=
                Fin.ext (by simp [hOthSVal, hM])
              exact (congrArg g hIdx).trans hg2
            · have hIdx : (⟨0 + 2 * jS + 2, by omega⟩ : Fin (2 * s + 1)) = iPinS :=
                Fin.ext (by simp [hPinSVal, hM])
              exact (congrArg g hIdx).trans hg1
          · intro j
            simpa only [hShift0, hShift1, hShift2] using hTripF (shift j)
          · intro j₁ j₂ hne
            simpa only [hShift0, hShift2] using hDistF (shift j₁) (shift j₂) (fun h => hne (hShiftInj h))
          · have hA := hgAct ⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            have hIff : (∃ j ∈ P2, i = midSlot j) ↔ (∃ j ∈ P_L, (⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩ : Fin (2 * s + 1)) = midSlot j) := by
              constructor
              · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + jS + 1, by have := j.2; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
              · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
                exact ⟨⟨j.1 - jS - 1, by (try dsimp only); have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by convert (Finset.mem_filter.mp hj).2 using 1; exact Fin.ext (by dsimp; omega)⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
            unfold IsSlotActiveAt at hA ⊢; dsimp only [suf2]; simp only [hIff]; exact hA
        have hSufBd := card_walk_pin_simple_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
          hQSlLo hMomMicro hMomBdy m2 zNext hzNextNP P2 ∅ reg2 (fun i _ hNP => by
            refine hLive' ⟨i.1 + 2 * jS + 2, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp only; omega, by dsimp only; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
            rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
            exact hNP ⟨⟨j.1 - jS - 1, by (try dsimp only); have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩, Fin.ext (by dsimp [midSlot]; omega)⟩) (fun _ => zNext)
        simp only [Finset.card_empty, pow_zero, mul_one, div_one, Finset.notMem_empty, IsEmpty.forall_iff,
          implies_true, and_true] at hSufBd
        have hCardLe := (Finset.card_image_of_injOn hInjS).symm.le.trans (Finset.card_le_card hSubS)
        exact le_trans (by exact_mod_cast hCardLe) hSufBd
      have hWtPin : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' iPin)) =
          slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iPin := by unfold slotWtAt; rw [if_neg hiSOpen]
      have hWtOther : (if plOther then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' iOther))) =
          slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iOther := by
         by_cases hM : isMid = true
         · simpa [plOther, iOther, hM] using
             (slotWtAt_spineSlot hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨jS + 1, by omega⟩).symm
         · simpa [plOther, iOther, hM] using
             (slotWtAt_midSlot hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨jS, by omega⟩).symm
      have hTripLe : (Trip.card : ℝ) ≤ C_w * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) *
          ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iPin *
          slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iOther := by
        rw [← hWtPin, ← hWtOther]
        refine le_trans hTripBd ?_
        have hP0 : 0 ≤ ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' iPin)) *
            (if plOther then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' iOther))) := by
           rw [hWtPin, hWtOther]
           exact mul_nonneg (mul_nonneg (by positivity) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
             (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
        convert mul_le_mul_of_nonneg_right (le_max_left (64 : ℝ) C_stk1) hP0 using 1 <;> ring
      calc (Gw.card : ℝ)
          ≤ (Trip.card : ℝ) * _ := by refine le_trans (le_trans hPartT (Finset.sum_le_sum hFibT)) ?_; rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hTripLe (mul_nonneg (by positivity)
              (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
    -- Combine `F1 * Trip * F2` product:
    have hProdWalk : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), slotWtAt hn M_dir RB2 k m_micro D₀ jS P1 reg1 i) *
        (slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iPin *
         slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iOther) *
        (∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i) =
        ∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_L (fun i => reg' ⟨i.1, by have := i.2; omega⟩) i := by
      let f1 : Fin (2 * jS + 1) → Fin (2 * s + 1) := fun i => ⟨i.1, by have := i.2; omega⟩
      let f2 : Fin (2 * m2 + 1) → Fin (2 * s + 1) := fun i => ⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩
      have hE1 : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), slotWtAt hn M_dir RB2 k m_micro D₀ jS P1 reg1 i) =
          ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin jS))).image f1, slotWtAt hn M_dir RB2 k m_micro D₀ s P_L (fun i => reg' ⟨i.1, by have := i.2; omega⟩) i := by
        rw [Finset.prod_image (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [f1] at this; omega))]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hIff : (∃ j ∈ P1, i = midSlot j) ↔ (∃ j ∈ P_L, f1 i = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
          · rintro ⟨j, hj, hEq⟩; have hjL : j.1 < jS := by have := congrArg Fin.val hEq; dsimp [f1, midSlot] at this; have := i.2; omega
            exact ⟨⟨j.1, hjL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [f1, midSlot] at this ⊢; omega)⟩
        unfold slotWtAt; simp only [hIff, reg1, f1]
      have hE2 : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i) =
          ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin m2))).image f2, slotWtAt hn M_dir RB2 k m_micro D₀ s P_L (fun i => reg' ⟨i.1, by have := i.2; omega⟩) i := by
        rw [Finset.prod_image (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [f2] at this; omega))]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hIff : (∃ j ∈ P2, i = midSlot j) ↔ (∃ j ∈ P_L, f2 i = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + jS + 1, by (try dsimp only); have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
              Fin.ext (by dsimp [f2, midSlot]; omega)⟩
          · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [f2, midSlot] at this
            exact ⟨⟨j.1 - jS - 1, by (try dsimp only); have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by convert (Finset.mem_filter.mp hj).2 using 1; exact Fin.ext (by dsimp; omega)⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
        unfold slotWtAt; simp only [hIff, reg2, f2]
      have hPinW : slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iPin =
          slotWtAt hn M_dir RB2 k m_micro D₀ s P_L (fun i => reg' ⟨i.1, by have := i.2; omega⟩) iPinS := by
        have hIff : (∃ j ∈ P', iPin = midSlot j) ↔ (∃ j ∈ P_L, iPinS = midSlot j) := by
          constructor
          · rintro ⟨j, hj, hEq⟩; exact ⟨⟨j.1, by have := congrArg Fin.val hEq; dsimp [iPin, midSlot] at this; split_ifs at hiVal <;> omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by have := congrArg Fin.val hEq; dsimp [iPinS, iPin, midSlot] at this ⊢; exact this)⟩
          · rintro ⟨j, hj, hEq⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [iPinS, iPin, midSlot] at this ⊢; exact this)⟩
        unfold slotWtAt; simp only [hIff, iPinS]
      have hOthW : slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iOther =
          slotWtAt hn M_dir RB2 k m_micro D₀ s P_L (fun i => reg' ⟨i.1, by have := i.2; omega⟩) iOthS := by
        have hIff : (∃ j ∈ P', iOther = midSlot j) ↔ (∃ j ∈ P_L, iOthS = midSlot j) := by
          constructor
          · rintro ⟨j, hj, hEq⟩; exact ⟨⟨j.1, by have hVal : iOthS.1 = 2 * j.1 + 1 := congrArg Fin.val hEq; have := iOthS.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by have := congrArg Fin.val hEq; dsimp [iOthS, iOther, midSlot] at this ⊢; exact this)⟩
          · rintro ⟨j, hj, hEq⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [iOthS, iOther, midSlot] at this ⊢; exact this)⟩
        unfold slotWtAt; simp only [hIff, iOthS]
      have hSetEq : walkFreeSlots (∅ : Finset (Fin s)) =
          insert iPinS (insert iOthS (((walkFreeSlots (∅ : Finset (Fin jS))).image f1) ∪
            ((walkFreeSlots (∅ : Finset (Fin m2))).image f2))) := by
        ext i; simp only [walkFreeSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          IsEmpty.forall_iff, implies_true, and_true, Finset.mem_insert, Finset.mem_union, Finset.mem_image, f1, f2]
        constructor
        · intro hiS0'
          by_cases hLt : i.1 < 2 * jS + 1
          · right; right; left; exact ⟨⟨i.1, hLt⟩, hiS0', Fin.ext rfl⟩
          · by_cases hEq1 : i.1 = 2 * jS + 1
            · by_cases hM : isMid = true
              · left; exact Fin.ext (by rw [hPinSVal, if_pos hM]; omega)
              · right; left; exact Fin.ext (by rw [hOthSVal, if_neg hM]; omega)
            · by_cases hEq2 : i.1 = 2 * jS + 2
              · by_cases hM : isMid = true
                · right; left; exact Fin.ext (by rw [hOthSVal, if_pos hM]; omega)
                · left; exact Fin.ext (by rw [hPinSVal, if_neg hM]; omega)
              · right; right; right
                exact ⟨⟨i.1 - (2 * jS + 2), by have := i.2; omega⟩,
                  by dsimp only; omega, Fin.ext (by dsimp only; omega)⟩
        · rintro (rfl | rfl | (⟨i', hi', rfl⟩ | ⟨i', _, rfl⟩))
          · exact hiS0
          · split_ifs at hOthSVal <;> omega
          · exact hi'
          · dsimp only
            omega
      have hNePO : iPinS ≠ iOthS := fun h => by
        have hEq := congrArg Fin.val h
        split_ifs at hPinSVal hOthSVal <;> omega
      have hBetweenNotU (i : Fin (2 * s + 1)) (hLo : 2 * jS < i.1) (hHi : i.1 ≤ 2 * jS + 2) :
          i ∉ ((walkFreeSlots (∅ : Finset (Fin jS))).image f1) ∪
            ((walkFreeSlots (∅ : Finset (Fin m2))).image f2) := by
        intro h
        rcases Finset.mem_union.mp h with h | h
        · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
          have heq : j.1 = i.1 := congrArg Fin.val hj
          have hjLt := j.isLt
          omega
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
          have hval : j.1 + 2 * jS + 2 = i.1 := congrArg Fin.val heq
          have hj0 := (Finset.mem_filter.mp hj).2.1
          omega
      have hPNot : iPinS ∉ ((walkFreeSlots (∅ : Finset (Fin jS))).image f1) ∪ ((walkFreeSlots (∅ : Finset (Fin m2))).image f2) := by
        apply hBetweenNotU iPinS <;> split_ifs at hPinSVal <;> omega
      have hONot : iOthS ∉ ((walkFreeSlots (∅ : Finset (Fin jS))).image f1) ∪ ((walkFreeSlots (∅ : Finset (Fin m2))).image f2) := by
        apply hBetweenNotU iOthS <;> split_ifs at hOthSVal <;> omega
      have hDisj12 : Disjoint ((walkFreeSlots (∅ : Finset (Fin jS))).image f1) ((walkFreeSlots (∅ : Finset (Fin m2))).image f2) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨i1, _, rfl⟩; rcases Finset.mem_image.mp hx2 with ⟨i2, _, hEq⟩
        have := congrArg Fin.val hEq; dsimp [f1, f2] at this; have := i1.2; omega
      rw [hSetEq, Finset.prod_insert (by simp [hNePO, hPNot]), Finset.prod_insert hONot,
          Finset.prod_union hDisj12, ← hE1, ← hE2, ← hPinW, ← hOthW]; ring
    have hsEq : jS + 1 + m2 = s := by omega
    have hSplitPow (x : ℝ) : x ^ s = x ^ jS * x * x ^ m2 := by
      calc x ^ s = x ^ (jS + 1 + m2) := congrArg (x ^ ·) hsEq.symm
        _ = _ := by rw [pow_add, pow_add, pow_one]
    calc (F_walk.card : ℝ)
        ≤ (F1.card : ℝ) * _ := by refine le_trans (le_trans hP1 (Finset.sum_le_sum hFib1)) ?_; rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((C_w ^ jS) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ jS *
            ∏ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), slotWtAt hn M_dir RB2 k m_micro D₀ jS P1 reg1 i) * _ :=
          mul_le_mul_of_nonneg_right hF1Bd (mul_nonneg
            (mul_nonneg (mul_nonneg (by positivity) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
            (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)))
      _ = _ := by
          rw [← hProdWalk, hSplitPow C_w, hSplitPow ((n : ℝ) ^ 2 * Real.log (n : ℝ))]
          ring
  -- Now close the last `L` triples from `g (spineSlot (Fin.last s))` to `b` via `hPreExt.1` (`bridgeFamily`)!
  let midPlB : Fin L → Bool := fun j => decide ((⟨s + j.1, by have := j.2; omega⟩ : Fin m') ∈ P')
  let cellB : Fin (2 * L - 1) → PaperRefinedCell p.R0 := fun i => band3RegionResCell (reg' ⟨2 * s + i.1 + 1, by have := i.2; omega⟩)
  let leftOf : (Fin (2 * m' + 1) → Fin n × Fin n) → (Fin (2 * s + 1) → Fin n × Fin n) := fun f i => f ⟨i.1, by have := i.2; omega⟩
  let bridgeOf : (Fin (2 * m' + 1) → Fin n × Fin n) → (Fin (2 * L - 1) → Fin n × Fin n) := fun f i => f ⟨2 * s + i.1 + 1, by have := i.2; omega⟩
  have hBridgePlaced (i : Fin (2 * L - 1)) : bridgeIsPl midPlB i = true ↔ (∃ j ∈ P', (⟨2 * s + i.1 + 1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = midSlot j) := by
    unfold bridgeIsPl midPlB; split_ifs with hEv
    · simp only [decide_eq_true_eq]; constructor
      · intro hIn; exact ⟨⟨s + i.1 / 2, by have := i.2; omega⟩, hIn, Fin.ext (by dsimp [midSlot]; omega)⟩
      · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
        convert hj using 1; exact Fin.ext (by (try dsimp only); omega)
    · simp only [Bool.false_eq_true, false_iff]; rintro ⟨j, _, hEq⟩
      have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
  have hPartG : (G.card : ℝ) ≤ ∑ g ∈ F_walk, ((G.filter fun f => leftOf f = g).card : ℝ) := by
    have hSub : G ⊆ F_walk.biUnion fun g => G.filter fun f => leftOf f = g := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _, hfOnL⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hfa, hfb, hReg, hTrip, hDist⟩
      refine Finset.mem_biUnion.mpr ⟨leftOf f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp at this; omega), hfa,
        fun i hi0' => hReg ⟨i.1, by (try dsimp only); have := i.2; omega⟩ hi0' (by (try dsimp only); have := i.2; omega),
        fun j => hTrip ⟨j.1, by have := j.2; omega⟩,
        fun j₁ j₂ hne => hDist ⟨j₁.1, by have := j₁.2; omega⟩ ⟨j₂.1, by have := j₂.2; omega⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩,
        fun i hi => ?_, hfOnL, fun hEq => by
          have := congrArg Fin.val (hInj (hEq.trans hfb.symm)); dsimp [leftOf, spineSlot] at this; omega⟩,
        Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
      have hA := hfAct ⟨i.1, by (try dsimp only); have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1,
        by dsimp only; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
      have hIff : (∃ j ∈ P_L, i = midSlot j) ↔ (∃ j ∈ P', (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
        · rintro ⟨j, hj, hEq⟩; have hjL : j.1 < s := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
          exact ⟨⟨j.1, hjL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
      unfold IsSlotActiveAt at hA ⊢; dsimp only [leftOf]; simp only [hIff]; exact hA
    exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
  have hFibG : ∀ g ∈ F_walk, ((G.filter fun f => leftOf f = g).card : ℝ) ≤
      ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * bridgeBaseScale hn M_dir RB2 k L midPlB cellB := fun g hg => by
    set x₀ := g (spineSlot (Fin.last s))
    have hx0b : x₀ ≠ b := (Finset.mem_filter.mp hg).2.2.2
    have hInjB : Set.InjOn bridgeOf ((G.filter fun f => leftOf f = g) : Set _) := by
      intro f₁ hf₁ f₂ hf₂ hEq
      have h1 := Finset.mem_filter.mp hf₁; have h2 := Finset.mem_filter.mp hf₂
      have hb1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).2.2.2.1
      have hb2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2.1).1).2.2.2.1
      funext i
      by_cases hLt : i.1 < 2 * s + 1
      · have := congrFun (h1.2.trans h2.2.symm) ⟨i.1, hLt⟩; simpa [leftOf] using this
      · by_cases hLast : i.1 = 2 * m'
        · have : i = spineSlot (Fin.last m') := Fin.ext (by simpa [spineSlot] using hLast); rw [this, hb1, hb2]
        · have hT := congrFun hEq ⟨i.1 - (2 * s + 1), by have := i.2; omega⟩
          dsimp only [bridgeOf] at hT
          have hIdx : (⟨2 * s + (i.1 - (2 * s + 1)) + 1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = i := Fin.ext (by (try dsimp only); omega)
          rwa [hIdx] at hT
    have hSubB : (G.filter fun f => leftOf f = g).image bridgeOf ⊆
        preExtRealized (bridgeFamily hn p.R0 M_dir RB2 L x₀ b cellB) (bridgeIsPl midPlB) st := by
      intro h hh; rcases Finset.mem_image.mp hh with ⟨f, hf, rfl⟩
      rcases Finset.mem_filter.mp hf with ⟨hfG, hfL⟩
      rcases Finset.mem_filter.mp hfG with ⟨hfGeo, hfAct, _, _⟩
      rcases (Finset.mem_filter.mp hfGeo).2 with ⟨hInjF, _, hfb, hRegF, hTripF, hDistF⟩
      have hExt : ∀ u : Fin (2 * L + 1), bridgeExt x₀ b (bridgeOf f) u = f ⟨2 * s + u.1, by have := u.2; omega⟩ := fun u => by
        unfold bridgeExt bridgeOf
        by_cases h0 : u.1 = 0
        · rw [dif_pos h0]; have := congrFun hfL (spineSlot (Fin.last s)); dsimp [leftOf, spineSlot, x₀] at this ⊢
          rw [← this]; congr 1; exact Fin.ext (by (try dsimp only); omega)
        · by_cases hLast : u.1 = 2 * L
          · rw [dif_neg h0, dif_pos hLast]; rw [← hfb]; congr 1; exact Fin.ext (by dsimp [spineSlot]; omega)
          · rw [dif_neg h0, dif_neg hLast]; congr 1; exact Fin.ext (by (try dsimp only); omega)
      have hfx0 : f ⟨2 * s, by omega⟩ = x₀ := by
        simpa [leftOf, spineSlot, x₀] using congrFun hfL (spineSlot (Fin.last s))
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro i₁ i₂ hEq; exact Fin.ext (by have := congrArg Fin.val (hInjF hEq); dsimp at this; omega)
      · intro i; refine ⟨fun hEq => ?_, fun hEq => ?_,
          band3RegionResPts_subset_cell hn _ M_dir hm D₀ _ (hRegF ⟨2 * s + i.1 + 1, by (try dsimp only); have := i.2; omega⟩ (by (try dsimp only); omega) (by (try dsimp only); have := i.2; omega))⟩
        · have := congrArg Fin.val (hInjF (hEq.trans hfx0.symm)); dsimp at this; omega
        · have hVal := congrArg Fin.val (hInjF (hEq.trans hfb.symm)); dsimp only [spineSlot] at hVal; simp only [Fin.val_last] at hVal; have := i.2; omega
      · intro j; simp_rw [hExt]
        have hT := hTripF ⟨s + j.1, by have := j.2; omega⟩
        have h0 : (⟨2 * s + (⟨2 * j.1, by omega⟩ : Fin (2 * L + 1)).1, by have := j.2; omega⟩ : Fin (2 * m' + 1)) =
            spineSlot (⟨s + j.1, by have := j.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [spineSlot]; omega)
        have h1 : (⟨2 * s + (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * L + 1)).1, by have := j.2; omega⟩ : Fin (2 * m' + 1)) =
            midSlot (⟨s + j.1, by have := j.2; omega⟩ : Fin m') := Fin.ext (by dsimp [midSlot]; omega)
        have h2 : (⟨2 * s + (⟨2 * j.1 + 2, by omega⟩ : Fin (2 * L + 1)).1, by have := j.2; omega⟩ : Fin (2 * m' + 1)) =
            spineSlot (⟨s + j.1, by have := j.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [spineSlot]; omega)
        rw [h0, h1, h2]; exact hT
      · intro j₁ j₂ hne
        simp_rw [hExt]
        have hD := hDistF ⟨s + j₁.1, by have := j₁.2; omega⟩ ⟨s + j₂.1, by have := j₂.2; omega⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
        have h10 : (⟨2 * s + (⟨2 * j₁.1, by omega⟩ : Fin (2 * L + 1)).1, by have := j₁.2; omega⟩ : Fin (2 * m' + 1)) =
            spineSlot (⟨s + j₁.1, by have := j₁.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [spineSlot]; omega)
        have h12 : (⟨2 * s + (⟨2 * j₁.1 + 2, by omega⟩ : Fin (2 * L + 1)).1, by have := j₁.2; omega⟩ : Fin (2 * m' + 1)) =
            spineSlot (⟨s + j₁.1, by have := j₁.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [spineSlot]; omega)
        have h20 : (⟨2 * s + (⟨2 * j₂.1, by omega⟩ : Fin (2 * L + 1)).1, by have := j₂.2; omega⟩ : Fin (2 * m' + 1)) =
            spineSlot (⟨s + j₂.1, by have := j₂.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [spineSlot]; omega)
        have h22 : (⟨2 * s + (⟨2 * j₂.1 + 2, by omega⟩ : Fin (2 * L + 1)).1, by have := j₂.2; omega⟩ : Fin (2 * m' + 1)) =
            spineSlot (⟨s + j₂.1, by have := j₂.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [spineSlot]; omega)
        rw [h10, h12, h20, h22]; exact hD
      · intro i hPl
        have hA := hfAct ⟨2 * s + i.1 + 1, by have := i.2; omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
            by dsimp only; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        unfold IsSlotActiveAt at hA
        rw [if_pos ((hBridgePlaced i).mp hPl)] at hA
        simpa only [bridgeOf, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hA
      · intro i hOp
        have hA := hfAct ⟨2 * s + i.1 + 1, by have := i.2; omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
            by dsimp only; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        have hNotPl : ¬ ∃ j ∈ P', (⟨2 * s + i.1 + 1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = midSlot j := by
          intro h
          have hTrue := (hBridgePlaced i).mpr h
          rw [hOp] at hTrue
          contradiction
        unfold IsSlotActiveAt at hA
        rw [if_neg hNotPl] at hA
        exact hA
    have hCardLe : (G.filter fun f => leftOf f = g).card ≤
        (preExtRealized (bridgeFamily hn p.R0 M_dir RB2 L x₀ b cellB) (bridgeIsPl midPlB) st).card := by
      rw [← Finset.card_image_of_injOn hInjB]; exact Finset.card_le_card hSubB
    have hLiveB : ∀ i : Fin (2 * L - 1), bridgeIsPl midPlB i = false →
        paperRefinedCellIsLive p.R0 (cellB i) ∧ k ≤ paperRefinedCellExitTick n p.R0 (cellB i) := fun i hF => by
      refine hLive' ⟨2 * s + i.1 + 1, by have := i.2; omega⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
          by dsimp only; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
      intro h
      have hTrue := (hBridgePlaced i).mpr h
      rw [hF] at hTrue
      contradiction
    exact le_trans (by exact_mod_cast hCardLe)
      (hPreExt.1 L le_rfl (by omega) x₀ b hx0b midPlB cellB (fun i => band3RegionResCell_mem _) hLiveB)
  -- Combine `F_walk * bridgeBaseScale`:
  have hBridgeEq : bridgeBaseScale hn M_dir RB2 k L midPlB cellB =
      (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) *
      ∏ i : Fin (2 * L - 1), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨2 * s + i.1 + 1, by have := i.2; omega⟩ := by
    unfold bridgeBaseScale
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold slotWtAt
    by_cases hPl : bridgeIsPl midPlB i = true
    · rw [if_pos hPl, if_pos ((hBridgePlaced i).mp hPl)]
    · rw [if_neg hPl, if_neg (fun h => hPl ((hBridgePlaced i).mpr h))] <;> rfl
  have hProdComb : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_L (fun i => reg' ⟨i.1, by have := i.2; omega⟩) i) *
      (∏ i : Fin (2 * L - 1), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨2 * s + i.1 + 1, by have := i.2; omega⟩) =
      ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
    let fL : Fin (2 * s + 1) → Fin (2 * m' + 1) := fun i => ⟨i.1, by have := i.2; omega⟩
    let fB : Fin (2 * L - 1) → Fin (2 * m' + 1) := fun i => ⟨2 * s + i.1 + 1, by have := i.2; omega⟩
    have hEL : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_L (fun i => reg' ⟨i.1, by have := i.2; omega⟩) i) =
        ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin s))).image fL, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
      rw [Finset.prod_image (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fL] at this; omega))]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hIff : (∃ j ∈ P_L, i = midSlot j) ↔ (∃ j ∈ P', fL i = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
        · rintro ⟨j, hj, hEq⟩; have hjL : j.1 < s := by have := congrArg Fin.val hEq; dsimp [fL, midSlot] at this; have := i.2; omega
          exact ⟨⟨j.1, hjL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [fL, midSlot] at this ⊢; omega)⟩
      unfold slotWtAt; simp only [hIff, fL]
    have hEB : (∏ i : Fin (2 * L - 1), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨2 * s + i.1 + 1, by have := i.2; omega⟩) =
        ∏ i ∈ (Finset.univ : Finset (Fin (2 * L - 1))).image fB, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
      rw [Finset.prod_image (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fB] at this; omega))]
    have hDisjLB : Disjoint ((walkFreeSlots (∅ : Finset (Fin s))).image fL) ((Finset.univ : Finset (Fin (2 * L - 1))).image fB) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i1, _, rfl⟩; rcases Finset.mem_image.mp hx2 with ⟨i2, _, hEq⟩
      have := congrArg Fin.val hEq; dsimp [fL, fB] at this; have := i1.2; omega
    have hSetEq : segFreeSlots (∅ : Finset (Fin m')) =
        ((walkFreeSlots (∅ : Finset (Fin s))).image fL) ∪ ((Finset.univ : Finset (Fin (2 * L - 1))).image fB) := by
      ext i; simp only [segFreeSlots, walkFreeSlots, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, Finset.mem_union, Finset.mem_image, fL, fB]
      constructor
      · rintro ⟨hi0', hiL'⟩
        by_cases hLt : i.1 < 2 * s + 1
        · left; exact ⟨⟨i.1, hLt⟩, hi0', Fin.ext rfl⟩
        · right; exact ⟨⟨i.1 - (2 * s + 1), by have := i.2; omega⟩, Fin.ext (by (try dsimp only); omega)⟩
      · rintro (⟨i', hi', rfl⟩ | ⟨i', rfl⟩)
        · exact ⟨hi', by dsimp only; have := i'.2; omega⟩
        · exact ⟨by dsimp only; omega, by dsimp only; have := i'.2; omega⟩
    rw [hSetEq, Finset.prod_union hDisjLB, ← hEL, ← hEB]
  have hPowAdd : ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) =
      (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
  have hCwLe : C_w ^ s ≤ C_w ^ m' := pow_le_pow_right₀ hCwGe1 (by omega)
  have hLenPow (x : ℝ) : x ^ m' = x ^ s * x ^ L := by rw [← hsSum, pow_add]
  calc (G.card : ℝ)
      ≤ (F_walk.card : ℝ) * (((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * bridgeBaseScale hn M_dir RB2 k L midPlB cellB) := by
        refine le_trans (le_trans hPartG (Finset.sum_le_sum hFibG)) ?_; rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((C_w ^ s) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_L (fun i => reg' ⟨i.1, by have := i.2; omega⟩) i) *
          (((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * bridgeBaseScale hn M_dir RB2 k L midPlB cellB) :=
        mul_le_mul_of_nonneg_right hFwalkBd (mul_nonneg (by positivity) (by
          rw [hBridgeEq]
          exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ =>
            (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)))
    _ = (C_w ^ s) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / (n : ℝ) ^ 2) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
        rw [hBridgeEq, ← hProdComb, hLenPow ((n : ℝ) ^ 2 * Real.log (n : ℝ))]
        calc _ = (C_w ^ s) * (((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0))) *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / (n : ℝ) ^ 2) *
              ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_L (fun i => reg' ⟨i.1, by have := i.2; omega⟩) i) *
               (∏ i : Fin (2 * L - 1), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨2 * s + i.1 + 1, by have := i.2; omega⟩)) := by ring
          _ = _ := by rw [hPowAdd]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCwLe (by positivity)) (by positivity))
          (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)

set_option maxHeartbeats 800000 in
/-- Two-endpoint segment Band-1 line pinning helper for any internal open slot `iS`
    (dispatches `card_conSeg_band1_pin_left_le` directly or after reversing the segment). -/
private theorem card_conSeg_band1_pin_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (l : PaperBand1LineIdx n certScheduleBaseActual.R0)
    (m' : ℕ) (hm'Lo : certScheduleBaseActual.Maux - 2 ≤ m') (hm'Hi : m' ≤ certScheduleBaseActual.Mstk)
    (a b : Fin n × Fin n) (hab : a ≠ b) (ha : a ∉ st.placed) (hb : b ∉ st.placed)
    (P' : Finset (Fin m'))
    (reg' : Fin (2 * m' + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (iS : Fin (2 * m' + 1)) (hiS0 : iS.1 ≠ 0) (hiSL : iS.1 ≠ 2 * m')
    (hiSOpen : ¬ (∃ j ∈ P', iS = midSlot j))
    (hLive' : ∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), ¬ (∃ j ∈ P', i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg' i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg' i))) :
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    (((geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
        (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
        (∀ i j : Fin (2 * m' + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m') → ¬ (i.1 = 2 * m' ∧ j.1 = 0) →
          certScheduleBaseActual.R0 < bdyLineHeight (f i, f j)) ∧
        f iS ∈ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
      (C_w ^ m') * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
  intro hn C_w
  let p := certScheduleBaseActual
  have _hpLblk : p.Lblk = certScheduleBaseActual.Lblk := rfl
  have _hpMstk : p.Mstk = certScheduleBaseActual.Mstk := rfl
  have _hpKpin : p.Kpin = certScheduleBaseActual.Kpin := rfl
  have _hpMaux : p.Maux = certScheduleBaseActual.Maux := rfl
  have _hpMaux60 : 60 ≤ p.Maux := p.Maux_ge_60
  have hm'Lo' : p.Maux - 2 ≤ m' := hm'Lo
  by_cases hL : (iS.1 - 1) / 2 + certScheduleBaseActual.Lblk < m'
  · exact card_conSeg_band1_pin_left_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1
      hInv hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy l m' hm'Lo hm'Hi a b hab ha hb
      P' reg' iS hiS0 hiSL hL hiSOpen hLive'
  · -- Reverse the segment! Since `m' ≥ 3 * L_blk + 2`, the reversed slot lies in `[0, m' - L_blk)`!
    have hTwoL : 2 * p.Lblk + 2 ≤ m' := by
      have hM := p.Maux_ge_Kpin_blocks
      have hK : 3 ≤ p.Kpin := by
        have h12 := p.Kpin_sub_two_ge_twelve_div_eps0
        rw [certScheduleBaseActual_eps0] at h12
        have h1 : (1 : ℝ) ≤ ((p.Kpin - 2 : ℕ) : ℝ) :=
          le_trans (by unfold certEps0; norm_num : (1 : ℝ) ≤ 12 / certEps0) h12
        have h1N : 1 ≤ p.Kpin - 2 := by exact_mod_cast h1
        omega
      have : 3 * (p.Lblk + 1) + 6 ≤ p.Maux :=
        le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right (p.Lblk + 1) hK) 6) hM
      omega
    let iSRev : Fin (2 * m' + 1) := ⟨2 * m' - iS.1, by have := iS.2; omega⟩
    have hRevL : (iSRev.1 - 1) / 2 + certScheduleBaseActual.Lblk < m' := by dsimp only [iSRev]; have := iS.2; omega
    let P_r : Finset (Fin m') := Finset.univ.filter fun j => (⟨m' - 1 - j.1, by have := j.2; omega⟩ : Fin m') ∈ P'
    let reg_r : Fin (2 * m' + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀ :=
      fun i => reg' ⟨2 * m' - i.1, by have := i.2; omega⟩
    let revF : (Fin (2 * m' + 1) → Fin n × Fin n) → (Fin (2 * m' + 1) → Fin n × Fin n) :=
      fun f i => f ⟨2 * m' - i.1, by have := i.2; omega⟩
    have hRevMem : ∀ i : Fin (2 * m' + 1), i ∈ segFreeSlots (∅ : Finset (Fin m')) →
        (⟨2 * m' - i.1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) ∈ segFreeSlots (∅ : Finset (Fin m')) := by
      intro i hi
      have hhi := (mem_filter_any.mp hi).2
      have hiLt := i.isLt
      exact mem_filter_any.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega,
        fun _ h => (Finset.notMem_empty _ h).elim⟩
    have hRevInj : Function.Injective revF := fun f₁ f₂ h => by
      funext i
      have hEq := congrFun h ⟨2 * m' - i.1, by have := i.2; omega⟩
      dsimp only [revF] at hEq
      have hId : (⟨2 * m' - (2 * m' - i.1), by have := i.2; omega⟩ : Fin (2 * m' + 1)) = i :=
        Fin.ext (by dsimp only; have := i.2; omega)
      rwa [hId] at hEq
    have hSubR : ((geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
          (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
          (∀ i j : Fin (2 * m' + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m') → ¬ (i.1 = 2 * m' ∧ j.1 = 0) →
            certScheduleBaseActual.R0 < bdyLineHeight (f i, f j)) ∧
          f iS ∈ latticeLinePts l.dir l.toLatticeIntercept).image revF ⊆
        (geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ m' b a reg_r).filter fun g =>
          (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P_r i (g i)) ∧
          (∀ i j : Fin (2 * m' + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m') → ¬ (i.1 = 2 * m' ∧ j.1 = 0) →
            certScheduleBaseActual.R0 < bdyLineHeight (g i, g j)) ∧
          g iSRev ∈ latticeLinePts l.dir l.toLatticeIntercept := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
      rcases mem_filter_any.mp hf with ⟨hfG, hfAct, hfB1, hfOnL⟩
      rcases (mem_filter_any.mp hfG).2 with ⟨hInjF, hfa, hfb, hRegF, hTripF, hDistF⟩
      refine mem_filter_any.mpr ⟨mem_filter_any.mpr ⟨Finset.mem_univ _,
        fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val (hInjF h); dsimp at this; have := i₁.2; have := i₂.2; omega),
        by
          dsimp only [revF]
          exact (congrArg f (Fin.ext (by dsimp only [spineSlot]; simp only [Fin.val_zero, Fin.val_last]; omega))).trans hfb,
        by
          dsimp only [revF]
          exact (congrArg f (Fin.ext (by dsimp only [spineSlot]; simp only [Fin.val_zero, Fin.val_last]; omega))).trans hfa,
        fun i hi0' hiL' => hRegF ⟨2 * m' - i.1, by have := i.2; omega⟩
          (by dsimp only; have := i.2; omega) (by dsimp only; have := i.2; omega),
        fun j => by
          have hT := hTripF ⟨m' - 1 - j.1, by have := j.2; omega⟩
          have h1 : revF f (spineSlot j.castSucc) = f (spineSlot (⟨m' - 1 - j.1, by have := j.2; omega⟩ : Fin m').succ) := by
            dsimp only [revF, spineSlot]; congr 1; exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; have := j.2; omega)
          have h2 : revF f (midSlot j) = f (midSlot ⟨m' - 1 - j.1, by have := j.2; omega⟩) := by
            dsimp only [revF, midSlot]; congr 1; exact Fin.ext (by dsimp only; have := j.2; omega)
          have h3 : revF f (spineSlot j.succ) = f (spineSlot (⟨m' - 1 - j.1, by have := j.2; omega⟩ : Fin m').castSucc) := by
            dsimp only [revF, spineSlot]; congr 1; exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; have := j.2; omega)
          rw [h1, h2, h3, bdyLineHeight_symm]
          exact ⟨collinear_rev hT.1, hT.2⟩,
        fun j₁ j₂ hne => by
          have hD := hDistF ⟨m' - 1 - j₁.1, by have := j₁.2; omega⟩ ⟨m' - 1 - j₂.1, by have := j₂.2; omega⟩
            (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := j₁.2; have := j₂.2; omega)))
          have h1 : revF f (spineSlot j₁.castSucc) = f (spineSlot (⟨m' - 1 - j₁.1, by have := j₁.2; omega⟩ : Fin m').succ) := by
            dsimp only [revF, spineSlot]; congr 1; exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; have := j₁.2; omega)
          have h2 : revF f (spineSlot j₁.succ) = f (spineSlot (⟨m' - 1 - j₁.1, by have := j₁.2; omega⟩ : Fin m').castSucc) := by
            dsimp only [revF, spineSlot]; congr 1; exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; have := j₁.2; omega)
          have h3 : revF f (spineSlot j₂.castSucc) = f (spineSlot (⟨m' - 1 - j₂.1, by have := j₂.2; omega⟩ : Fin m').succ) := by
            dsimp only [revF, spineSlot]; congr 1; exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; have := j₂.2; omega)
          have h4 : revF f (spineSlot j₂.succ) = f (spineSlot (⟨m' - 1 - j₂.1, by have := j₂.2; omega⟩ : Fin m').castSucc) := by
            dsimp only [revF, spineSlot]; congr 1; exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; have := j₂.2; omega)
          rw [h1, h2, h3, h4]
          rcases hD with hA | hB
          · right; intro hC; exact hA (collinear_swap12 hC)
          · left; intro hC; exact hB (collinear_swap12 hC)⟩,
        fun i hi => by
          have hA := hfAct ⟨2 * m' - i.1, by have := i.2; omega⟩ (hRevMem i hi)
          have hIff : (∃ j ∈ P_r, i = midSlot j) ↔
              (∃ j ∈ P', (⟨2 * m' - i.1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = midSlot j) := by
            constructor
            · rintro ⟨j, hj, rfl⟩
              exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, (mem_filter_any.mp hj).2,
                Fin.ext (by dsimp only [midSlot]; have := j.2; omega)⟩
            · rintro ⟨j, hj, hEq⟩
              exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩,
                mem_filter_any.mpr ⟨Finset.mem_univ _, by convert hj using 1; exact Fin.ext (by dsimp only; have := j.2; omega)⟩,
                Fin.ext (by have := congrArg Fin.val hEq; dsimp only [midSlot] at this ⊢; have := i.2; have := j.2; omega)⟩
          unfold IsSlotActiveAt at hA ⊢
          dsimp only [revF]
          simp only [hIff]
          exact hA,
        fun i₁ i₂ hne hE1 hE2 => by
          rw [bdyLineHeight_symm]
          exact hfB1 ⟨2 * m' - i₂.1, by have := i₂.2; omega⟩ ⟨2 * m' - i₁.1, by have := i₁.2; omega⟩
            (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := i₁.2; have := i₂.2; omega)))
            (by dsimp only; have := i₁.2; have := i₂.2; omega)
            (by dsimp only; have := i₁.2; have := i₂.2; omega),
        by
          have hIdx : (⟨2 * m' - iSRev.1, by have := iSRev.2; omega⟩ : Fin (2 * m' + 1)) = iS :=
            Fin.ext (by dsimp only [iSRev]; have := iS.2; omega)
          dsimp only [revF]
          rwa [hIdx]⟩
    have hOpenR : ¬ (∃ j ∈ P_r, iSRev = midSlot j) := by
      rintro ⟨j, hj, hEq⟩
      exact hiSOpen ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, (mem_filter_any.mp hj).2,
        Fin.ext (by have := congrArg Fin.val hEq; dsimp only [iSRev, midSlot] at this ⊢; have := iS.2; have := j.2; omega)⟩
    have hLiveR : ∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), ¬ (∃ j ∈ P_r, i = midSlot j) →
        paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg_r i)) ∧
        k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg_r i)) := fun i hi hNP => by
      refine hLive' ⟨2 * m' - i.1, by have := i.2; omega⟩ (hRevMem i hi) ?_
      rintro ⟨j, hj, hEq⟩
      exact hNP ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩,
        mem_filter_any.mpr ⟨Finset.mem_univ _, by convert hj using 1; exact Fin.ext (by dsimp only; have := j.2; omega)⟩,
        Fin.ext (by have := congrArg Fin.val hEq; dsimp only [midSlot] at this ⊢; have := i.2; have := j.2; omega)⟩
    have hProdR : (∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P_r reg_r i) =
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
      refine Finset.prod_bij (fun i _ => (⟨2 * m' - i.1, by have := i.2; omega⟩ : Fin (2 * m' + 1)))
        (fun i hi => hRevMem i hi)
        (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := x.2; have := y.2; omega))
        (fun i hi => ⟨⟨2 * m' - i.1, by have := i.2; omega⟩, hRevMem i hi, Fin.ext (by dsimp only; have := i.2; omega)⟩)
        (fun i _ => by
          have hIff : (∃ j ∈ P_r, i = midSlot j) ↔
              (∃ j ∈ P', (⟨2 * m' - i.1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = midSlot j) := by
            constructor
            · rintro ⟨j, hj, rfl⟩
              exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, (mem_filter_any.mp hj).2,
                Fin.ext (by dsimp only [midSlot]; have := j.2; omega)⟩
            · rintro ⟨j, hj, hEq⟩
              exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩,
                mem_filter_any.mpr ⟨Finset.mem_univ _, by convert hj using 1; exact Fin.ext (by dsimp only; have := j.2; omega)⟩,
                Fin.ext (by have := congrArg Fin.val hEq; dsimp only [midSlot] at this ⊢; have := i.2; have := j.2; omega)⟩
          unfold slotWtAt
          simp only [hIff, reg_r])
    have hCardLe := (Finset.card_image_of_injective _ hRevInj).symm.le.trans (Finset.card_le_card hSubR)
    have hB := card_conSeg_band1_pin_left_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1
      hInv hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy l m' hm'Lo hm'Hi b a hab.symm hb ha
      P_r reg_r iSRev (by dsimp only [iSRev]; have := iS.2; omega)
      (by dsimp only [iSRev]; have := iS.2; omega) hRevL hOpenR hLiveR
    dsimp only at hB
    rw [hProdR] at hB
    exact le_trans (by exact_mod_cast hCardLe) hB

set_option maxHeartbeats 800000 in
/-- Tier-0 branch of `card_conBase_band1_pin_le`. -/
private theorem card_conBase_band1_pin_tier0_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (v z : Fin n × Fin n)
    (T : Band3PathTemplateRes certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : v ∉ st.placed ∧ z ∉ st.placed)
    (P_old : Finset (Fin M))
    (iStar : Fin (2 * M + 1))
    (hiFree : iStar ∈ conFreeSlots (ConResIdx.tier0 (n := n) (R0 := certScheduleBaseActual.R0)
      (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) v z T) ∅)
    (hiOpen : ¬ (∃ j ∈ P_old, iStar = midSlot j))
    (hLive : ∀ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) (R0 := certScheduleBaseActual.R0)
      (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) v z T) ∅,
      ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (T.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (T.region i)))
    (l : PaperBand1LineIdx n certScheduleBaseActual.R0) :
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    let r := ConResIdx.tier0 (n := n) (R0 := certScheduleBaseActual.R0)
      (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) v z T
    (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
      (40000 * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
  intro hn C_w r
  have hM60 : 60 ≤ M := le_trans certScheduleBaseActual.Maux_ge_60 hMLo
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le
      (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogNN : (0 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hTau1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := one_le_tauMax_of_pos (by nlinarith)
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hSave95 : (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos]
    calc (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) * (RB2 : ℝ)
        ≤ (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) :=
          mul_le_mul_of_nonneg_left hRB2Bound (Real.rpow_pos_of_pos hnPos _).le
      _ = (n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = 1 := Real.rpow_zero _
  set F := (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
    f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept
  by_cases hFEmp : F = ∅
  · rw [hFEmp, Finset.card_empty, Nat.cast_zero]
    have hFl0 : 0 ≤ conResGeoFloor r := by unfold conResGeoFloor; positivity
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFEmp
  have hBdy0 := (mem_filter_any.mp (mem_filter_any.mp hf₀).1).2.2.1
  have hFreeEq : conFreeSlots r ∅ = segFreeSlots (∅ : Finset (Fin M)) := by
    ext i
    simp only [conFreeSlots, segFreeSlots, r, ConResIdx.isPinnedSlot, ConResIdx.pathLen,
      mem_filter_any, Finset.mem_univ, true_and, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, and_true, not_or]
  have hi0 : iStar.1 ≠ 0 ∧ iStar.1 ≠ 2 * M := by
    have h := (mem_filter_any.mp hiFree).2.1
    simp only [r, ConResIdx.isPinnedSlot, not_or] at h
    exact h
  have hSub : F ⊆ (geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M v z T.region).filter fun f =>
      (∀ i ∈ segFreeSlots (∅ : Finset (Fin M)), IsSlotActiveAt st P_old i (f i)) ∧
      (∀ i j : Fin (2 * M + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * M) → ¬ (i.1 = 2 * M ∧ j.1 = 0) →
        certScheduleBaseActual.R0 < bdyLineHeight (f i, f j)) ∧
      f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept := fun f hf => by
    rcases mem_filter_any.mp hf with ⟨hfG, hfAct, hfOnL⟩
    rcases (mem_filter_any.mp hfG).2 with ⟨hInj, hBdy, hReg, hB1, hTrip, hDist⟩
    refine mem_filter_any.mpr ⟨mem_filter_any.mpr ⟨Finset.mem_univ _, hInj, hBdy.2.1, hBdy.2.2,
      fun i hi0' hiL' => hReg i (by simp only [r, ConResIdx.isPinnedSlot, not_or]; exact ⟨hi0', hiL'⟩),
      hTrip, hDist⟩,
      fun i hi => hfAct i (hFreeEq.symm ▸ hi),
      fun i j hne hE1 hE2 => hB1 i j hne (by
        simp only [r, ConResIdx.isPinnedSlot]
        rintro ⟨h1 | h1, h2 | h2⟩
        · exact hne (Fin.ext (h1.trans h2.symm))
        · exact hE1 ⟨h1, h2⟩
        · exact hE2 ⟨h1, h2⟩
        · exact hne (Fin.ext (h1.trans h2.symm))),
      hfOnL⟩
  have hB := card_conSeg_band1_pin_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1
    hInv hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy l M (by omega) hMHi v z hBdy0.1
    hBdyLive.1 hBdyLive.2 P_old T.region iStar hi0.1 hi0.2 hiOpen
    (fun i hi => hLive i (hFreeEq.symm ▸ hi))
  have hFlEq := conResGeoFloor_eq_norm (n := n) (R0 := certScheduleBaseActual.R0)
    (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) hn (by omega) r
  dsimp only [r, ConResIdx.pathLen] at hFlEq
  rw [one_mul] at hFlEq
  have hFlGe : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ M / (n : ℝ) ^ 2 ≤ conResGeoFloor r := by
    rw [hFlEq]
    nlinarith [show (0 : ℝ) ≤ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ M / (n : ℝ) ^ 2 by positivity]
  rw [hFreeEq]
  refine le_trans (le_trans (by exact_mod_cast Finset.card_le_card hSub) hB) ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
  exact mul_le_mul (mul_le_mul (by linarith [show (0 : ℝ) ≤ C_w ^ M by positivity]) hSave95 (by positivity) (by positivity))
    hFlGe (by positivity) (by positivity)

set_option maxHeartbeats 800000 in
/-- Tier-1 branch of `card_conBase_band1_pin_le`. -/
private theorem card_conBase_band1_pin_tier1_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (L₁ : Band3BdyLineIdx n) (z : Fin n × Fin n)
    (T : Band3PathTemplateRes certScheduleBaseActual.R0 M_dir m_micro D₀ (M - 1))
    (hBdyLive : (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed)
    (P_old : Finset (Fin (M - 1)))
    (iStar : Fin (2 * (M - 1) + 1))
    (hiFree : iStar ∈ conFreeSlots (ConResIdx.tier1 (n := n) (R0 := certScheduleBaseActual.R0)
      (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ z T) ∅)
    (hiOpen : ¬ (∃ j ∈ P_old, iStar = midSlot j))
    (hLive : ∀ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (R0 := certScheduleBaseActual.R0)
      (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ z T) ∅,
      ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (T.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (T.region i)))
    (l : PaperBand1LineIdx n certScheduleBaseActual.R0) :
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    let r := ConResIdx.tier1 (n := n) (R0 := certScheduleBaseActual.R0)
      (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ z T
    (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
      (40000 * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
  intro hn C_w r
  have hM60 : 60 ≤ M := le_trans certScheduleBaseActual.Maux_ge_60 hMLo
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le
      (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogNN : (0 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hTau1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := one_le_tauMax_of_pos (by nlinarith)
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hSave95 : (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos]
    calc (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) * (RB2 : ℝ)
        ≤ (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) :=
          mul_le_mul_of_nonneg_left hRB2Bound (Real.rpow_pos_of_pos hnPos _).le
      _ = (n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = 1 := Real.rpow_zero _
  have hSave75 : (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos]
    calc (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * (RB2 : ℝ)
        ≤ (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) :=
          mul_le_mul_of_nonneg_left hRB2Bound (Real.rpow_pos_of_pos hnPos _).le
      _ = (n : ℝ) ^ (-(565 / 1000 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = 1 := Real.rpow_zero _
  set F := (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
    f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept
  by_cases hFEmp : F = ∅
  · rw [hFEmp, Finset.card_empty, Nat.cast_zero]
    have hFl0 : 0 ≤ conResGeoFloor r := by unfold conResGeoFloor; positivity
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFEmp
  have hVal1 : IsValidBdyLine RB2 R_bdy L₁ := (mem_filter_any.mp (mem_filter_any.mp hf₀).1).2.2.1.1
  have hFlEq := conResGeoFloor_eq_norm (n := n) (R0 := certScheduleBaseActual.R0)
    (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) hn (by omega) r
  dsimp only [r, ConResIdx.pathLen] at hFlEq
  have hFlGe : ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) ≤
      conResGeoFloor r := by
    rw [hFlEq]
    have hCore : 0 ≤ ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) := by
      positivity
    have hAlg : 2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1) *
        (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2)) =
        (1000 * (tauMax (4 * n ^ 2) : ℝ)) *
        (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2)) := by
      ring
    rw [hAlg]
    nlinarith
  have h0Free : (spineSlot (0 : Fin ((M - 1) + 1))) ∈ conFreeSlots r ∅ :=
    mem_filter_any.mpr ⟨Finset.mem_univ _,
      by simp only [r, ConResIdx.isPinnedSlot, spineSlot, Fin.val_zero]; omega,
      fun _ h => (Finset.notMem_empty _ h).elim⟩
  have hL0 := hLive (spineSlot (0 : Fin ((M - 1) + 1))) h0Free
    (by rintro ⟨j, _, h⟩; have := congrArg Fin.val h; simp only [spineSlot, midSlot, Fin.val_zero] at this; omega)
  have hProdSplit : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) *
      (∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) =
      ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
    have hEq : conFreeSlots r ∅ =
        insert (spineSlot (0 : Fin ((M - 1) + 1))) (segFreeSlots (∅ : Finset (Fin (M - 1)))) := by
      ext i
      simp only [conFreeSlots, segFreeSlots, r, ConResIdx.isPinnedSlot, ConResIdx.pathLen,
        mem_filter_any, Finset.mem_univ, true_and, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, and_true, Finset.mem_insert]
      constructor
      · intro hiL
        by_cases h0 : i.1 = 0
        · left; exact Fin.ext (by simp only [spineSlot, Fin.val_zero]; exact h0)
        · right; exact ⟨h0, hiL⟩
      · rintro (rfl | ⟨_, hiL⟩)
        · simp only [spineSlot, Fin.val_zero]; omega
        · exact hiL
    have hNotMem : spineSlot (0 : Fin ((M - 1) + 1)) ∉ segFreeSlots (∅ : Finset (Fin (M - 1))) := by
      simp only [segFreeSlots, mem_filter_any, Finset.mem_univ, true_and, spineSlot, Fin.val_zero]
      omega
    calc concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) *
          (∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i)
        = slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region (spineSlot (0 : Fin ((M - 1) + 1))) *
          (∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) := by
            rw [slotWtAt_spineSlot]
      _ = ∏ i ∈ insert (spineSlot (0 : Fin ((M - 1) + 1))) (segFreeSlots (∅ : Finset (Fin (M - 1)))),
            slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := (Finset.prod_insert hNotMem).symm
      _ = ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i :=
            Finset.prod_congr hEq.symm (fun _ _ => rfl)
  by_cases hi0 : iStar.1 = 0
  · -- `iStar = 0`: `f 0 ∈ bdyLinePts L₁ ∩ l` has `≤ 1` choice!
    set A0 := (st.openSet ∩ (bdyLinePts L₁ ∩ latticeLinePts l.dir l.toLatticeIntercept)).filter (· ≠ z)
    have hA01 : (A0.card : ℝ) ≤ 1 := by
      exact_mod_cast le_trans (Finset.card_le_card (Finset.Subset.trans (Finset.filter_subset _ _) Finset.inter_subset_right))
        (card_bdyLinePts_inter_band1Line_le_one hR0 hVal1 l)
    have hPart : (F.card : ℝ) ≤ ∑ a ∈ A0, ((F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a).card : ℝ) := by
      have hSub : F ⊆ A0.biUnion fun a => F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a := by
        intro f hf
        rcases mem_filter_any.mp hf with ⟨hfG, hfAct, hfOnL⟩
        have hG := (mem_filter_any.mp hfG).2
        have haOp : f (spineSlot (0 : Fin ((M - 1) + 1))) ∈ st.openSet :=
          (isSlotActiveAt_spineSlot st P_old 0 _).mp (hfAct _ h0Free)
        have haz : f (spineSlot (0 : Fin ((M - 1) + 1))) ≠ z := fun h => by
          have hVal := congrArg Fin.val (hG.1 (h.trans hG.2.1.2.2.1.symm))
          simp only [spineSlot, Fin.val_zero, Fin.val_last] at hVal
          omega
        have hEq0 : f (spineSlot (0 : Fin ((M - 1) + 1))) = f iStar :=
          congrArg f (Fin.ext (by simp only [spineSlot, Fin.val_zero]; omega))
        exact Finset.mem_biUnion.mpr ⟨f (spineSlot (0 : Fin ((M - 1) + 1))),
          mem_filter_any.mpr ⟨Finset.mem_inter.mpr ⟨haOp, Finset.mem_inter.mpr ⟨hG.2.1.2.1, hEq0 ▸ hfOnL⟩⟩, haz⟩,
          mem_filter_any.mpr ⟨hf, rfl⟩⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hFib : ∀ a ∈ A0, ((F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a).card : ℝ) ≤
        (C_w ^ (M - 1)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) *
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := fun a ha => by
      have haNP : a ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (mem_filter_any.mp ha).1).1
      have hSub : (F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a) ⊆
          (geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ (M - 1) a z T.region).filter fun f =>
            (∀ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), IsSlotActiveAt st P_old i (f i)) ∧
            (∀ j ∈ (∅ : Finset (Fin (M - 1))), f (midSlot j) = a) := fun f hf => by
        rcases mem_filter_any.mp hf with ⟨hfF, hfa⟩
        rcases mem_filter_any.mp hfF with ⟨hfG, hfAct, _⟩
        rcases (mem_filter_any.mp hfG).2 with ⟨hInj, hBdy, hReg, _, hTrip, hDist⟩
        exact mem_filter_any.mpr ⟨mem_filter_any.mpr ⟨Finset.mem_univ _, hInj, hfa, hBdy.2.2.1,
          fun i _ hiL => hReg i (by simp only [r, ConResIdx.isPinnedSlot]; exact hiL), hTrip, hDist⟩,
          fun i hi => hfAct i (mem_filter_any.mpr ⟨Finset.mem_univ _,
            by simp only [r, ConResIdx.isPinnedSlot]; exact (mem_filter_any.mp hi).2.2.1,
            fun _ h => (Finset.notMem_empty _ h).elim⟩),
          fun _ h => (Finset.notMem_empty _ h).elim⟩
      have hAny := card_conSeg_pin_any_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt
        hQSlLo hMomMicro hMomBdy (by omega) (by omega) (mem_filter_any.mp ha).2 haNP hBdyLive.2 P_old ∅ T.region
        (fun i hi => hLive i (mem_filter_any.mpr ⟨Finset.mem_univ _,
          by simp only [r, ConResIdx.isPinnedSlot]; exact (mem_filter_any.mp hi).2.2.1,
          fun _ h => (Finset.notMem_empty _ h).elim⟩)) (fun _ => a)
      simp only [Finset.card_empty, pow_zero, div_one] at hAny
      exact le_trans (by exact_mod_cast Finset.card_le_card hSub) hAny
    -- `1 * n^{0.005 ε₀} ≤ 2 * (1 / RB2) * (n / (h₁ + 1)) * q(0)` since `h₁ + 1 ≤ 2 n^{0.20 ε₀}` and `n * q(0) ≥ n^{0.96 ε₀}`!
    have hRat1 : (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) ≤
        2 * (1 / (RB2 : ℝ)) * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) := by
      have hQ0 := hQSlLo _ hL0.1 hL0.2
      have hNQ0 : (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) ≤
          (n : ℝ) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) := by
        have hEq : (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) = (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
          conv_lhs => rw [show (96 / 100 : ℝ) * certEps0 = 1 + -(1 - (96 / 100 : ℝ) * certEps0) by ring]
          rw [Real.rpow_add hnPos, Real.rpow_one]
        rw [hEq]
        exact mul_le_mul_of_nonneg_left hQ0 hnPos.le
      have hh1 : (bdyLineHeight L₁ : ℝ) + 1 ≤ 2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := by
        have : (bdyLineHeight L₁ : ℝ) ≤ (R_bdy : ℝ) := by exact_mod_cast hVal1.2.2
        have : (1 : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := Real.one_le_rpow hn1 (by positivity)
        linarith
      have hDiv : (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) =
          (n : ℝ) ^ ((205 / 1000 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
      have hPow : (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * ((bdyLineHeight L₁ : ℝ) + 1) ≤
          2 * (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) *
            ((n : ℝ) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1)))))) := by
        calc (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * ((bdyLineHeight L₁ : ℝ) + 1)
            ≤ (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * (2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0)) :=
              mul_le_mul_of_nonneg_left hh1 (Real.rpow_pos_of_pos hnPos _).le
          _ = 2 * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0)) := by ring
          _ = 2 * (n : ℝ) ^ ((205 / 1000 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 2; ring
          _ = 2 * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0)) := by rw [hDiv]
          _ ≤ 2 * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) *
                ((n : ℝ) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNQ0 (Real.rpow_pos_of_pos hnPos _).le) (by norm_num)
          _ = _ := by ring
      have hStep1 : (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) ≤
          2 * (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) := by
        rw [show 2 * (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) =
            (2 * (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) *
              ((n : ℝ) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))))) /
              ((bdyLineHeight L₁ : ℝ) + 1) by ring]
        exact (le_div_iff₀ (by positivity)).mpr hPow
      refine le_trans hStep1 ?_
      have hP0 : 0 ≤ ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) :=
        mul_nonneg (by positivity) (Real.exp_pos _).le
      have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSave75 (by norm_num : (0 : ℝ) ≤ 2)) hP0
      simpa only [mul_assoc] using hM
    calc (F.card : ℝ)
        ≤ (A0.card : ℝ) * ((C_w ^ (M - 1)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) := by
          refine le_trans (le_trans hPart (Finset.sum_le_sum hFib)) ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * ((C_w ^ (M - 1)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) :=
          mul_le_mul_of_nonneg_right hA01 (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
      _ = (C_w ^ (M - 1)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := one_mul _
      _ ≤ (C_w ^ (M - 1)) * (2 * (1 / (RB2 : ℝ)) * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1)))))) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRat1 (by positivity)) (by positivity))
            (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
      _ = (2 * C_w ^ (M - 1)) * (1 / (RB2 : ℝ)) *
            (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2)) *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
          rw [← hProdSplit]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
          have hC : 2 * C_w ^ (M - 1) ≤ 40000 * C_w ^ M := by
            have : C_w ^ (M - 1) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
            linarith [show (0 : ℝ) ≤ C_w ^ M by positivity]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity)) hFlGe (by positivity) (by positivity)
  · -- Interior `1 ≤ iStar.1 ≤ 2*(M - 1) - 1`: sum `card_conSeg_band1_pin_le` over `a ∈ A0`!
    have hiL : iStar.1 ≠ 2 * (M - 1) := by
      have h := (mem_filter_any.mp hiFree).2.1
      dsimp only [r, ConResIdx.isPinnedSlot] at h
      exact h
    set A0 := (st.openSet ∩ bdyLinePts L₁ ∩
      band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ (T.region (spineSlot (0 : Fin ((M - 1) + 1))))).filter (· ≠ z)
    have hA0Bd : (A0.card : ℝ) ≤ 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) :=
      le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
        (open_bdyLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy hVal1 _ hL0.1 hL0.2)
    have hPart : (F.card : ℝ) ≤ ∑ a ∈ A0, ((F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a).card : ℝ) := by
      have hSub : F ⊆ A0.biUnion fun a => F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a := by
        intro f hf
        rcases mem_filter_any.mp hf with ⟨hfG, hfAct, _⟩
        have hG := (mem_filter_any.mp hfG).2
        have haOp : f (spineSlot (0 : Fin ((M - 1) + 1))) ∈ st.openSet :=
          (isSlotActiveAt_spineSlot st P_old 0 _).mp (hfAct _ h0Free)
        have haz : f (spineSlot (0 : Fin ((M - 1) + 1))) ≠ z := fun h => by
          have hVal := congrArg Fin.val (hG.1 (h.trans hG.2.1.2.2.1.symm))
          simp only [spineSlot, Fin.val_zero, Fin.val_last] at hVal
          omega
        exact Finset.mem_biUnion.mpr ⟨f (spineSlot (0 : Fin ((M - 1) + 1))),
          mem_filter_any.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨haOp, hG.2.1.2.1⟩,
            hG.2.2.1 (spineSlot (0 : Fin ((M - 1) + 1)))
              (by simp only [r, ConResIdx.isPinnedSlot, spineSlot, Fin.val_zero]; omega)⟩, haz⟩,
          mem_filter_any.mpr ⟨hf, rfl⟩⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hFib : ∀ a ∈ A0, ((F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a).card : ℝ) ≤
        (C_w ^ (M - 1)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) *
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := fun a ha => by
      have haNP : a ∉ st.placed :=
        Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp (mem_filter_any.mp ha).1).1).1
      have hSub : (F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a) ⊆
          (geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ (M - 1) a z T.region).filter fun f =>
            (∀ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), IsSlotActiveAt st P_old i (f i)) ∧
            (∀ i j : Fin (2 * (M - 1) + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * (M - 1)) → ¬ (i.1 = 2 * (M - 1) ∧ j.1 = 0) →
              certScheduleBaseActual.R0 < bdyLineHeight (f i, f j)) ∧
            f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept := fun f hf => by
        rcases mem_filter_any.mp hf with ⟨hfF, hfa⟩
        rcases mem_filter_any.mp hfF with ⟨hfG, hfAct, hfOnL⟩
        rcases (mem_filter_any.mp hfG).2 with ⟨hInj, hBdy, hReg, hB1, hTrip, hDist⟩
        exact mem_filter_any.mpr ⟨mem_filter_any.mpr ⟨Finset.mem_univ _, hInj, hfa, hBdy.2.2.1,
          fun i _ hiL' => hReg i (by simp only [r, ConResIdx.isPinnedSlot]; exact hiL'), hTrip, hDist⟩,
          fun i hi => hfAct i (mem_filter_any.mpr ⟨Finset.mem_univ _,
            by simp only [r, ConResIdx.isPinnedSlot]; exact (mem_filter_any.mp hi).2.2.1,
            fun _ h => (Finset.notMem_empty _ h).elim⟩),
          fun i j hne _ _ => hB1 i j hne (fun ⟨h1, h2⟩ =>
            hne (Fin.ext (by dsimp only [r, ConResIdx.isPinnedSlot] at h1 h2; exact h1.trans h2.symm))),
          hfOnL⟩
      exact le_trans (by exact_mod_cast Finset.card_le_card hSub)
        (card_conSeg_band1_pin_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1
          hInv hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy l (M - 1) (by omega) (by omega) a z
          (mem_filter_any.mp ha).2 haNP hBdyLive.2 P_old T.region iStar hi0 hiL hiOpen
          (fun i hi => hLive i (mem_filter_any.mpr ⟨Finset.mem_univ _,
            by simp only [r, ConResIdx.isPinnedSlot]; exact (mem_filter_any.mp hi).2.2.1,
            fun _ h => (Finset.notMem_empty _ h).elim⟩)))
    calc (F.card : ℝ)
        ≤ (A0.card : ℝ) * ((C_w ^ (M - 1)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) := by
          refine le_trans (le_trans hPart (Finset.sum_le_sum hFib)) ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1)))))) *
            ((C_w ^ (M - 1)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) *
              ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) :=
          mul_le_mul_of_nonneg_right hA0Bd (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
      _ = (192 * C_w ^ (M - 1)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
            (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2)) *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
          rw [← hProdSplit]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
          have hC : 192 * C_w ^ (M - 1) ≤ 40000 * C_w ^ M := by
            have : C_w ^ (M - 1) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
            linarith [show (0 : ℝ) ≤ C_w ^ M by positivity]
          exact mul_le_mul (mul_le_mul hC hSave95 (by positivity) (by positivity)) hFlGe (by positivity) (by positivity)

set_option maxHeartbeats 800000 in
/-- Tier-2 branch of `card_conBase_band1_pin_le`. -/
private theorem card_conBase_band1_pin_tier2_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (L₁ L₂ : Band3BdyLineIdx n)
    (T : Band3PathTemplateRes certScheduleBaseActual.R0 M_dir m_micro D₀ (M - 2))
    (_hBdyLive : (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin (M - 2)))
    (iStar : Fin (2 * (M - 2) + 1))
    (_hiFree : iStar ∈ conFreeSlots (ConResIdx.tier2 (n := n) (R0 := certScheduleBaseActual.R0)
      (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ L₂ T) ∅)
    (hiOpen : ¬ (∃ j ∈ P_old, iStar = midSlot j))
    (hLive : ∀ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (R0 := certScheduleBaseActual.R0)
      (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ L₂ T) ∅,
      ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (T.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (T.region i)))
    (l : PaperBand1LineIdx n certScheduleBaseActual.R0) :
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    let r := ConResIdx.tier2 (n := n) (R0 := certScheduleBaseActual.R0)
      (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ L₂ T
    (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
      (40000 * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
  intro hn C_w r
  have hM60 : 60 ≤ M := le_trans certScheduleBaseActual.Maux_ge_60 hMLo
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le
      (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogNN : (0 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hTau1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := one_le_tauMax_of_pos (by nlinarith)
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hSave95 : (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos]
    calc (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) * (RB2 : ℝ)
        ≤ (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) :=
          mul_le_mul_of_nonneg_left hRB2Bound (Real.rpow_pos_of_pos hnPos _).le
      _ = (n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = 1 := Real.rpow_zero _
  have hSave75 : (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos]
    calc (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * (RB2 : ℝ)
        ≤ (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) :=
          mul_le_mul_of_nonneg_left hRB2Bound (Real.rpow_pos_of_pos hnPos _).le
      _ = (n : ℝ) ^ (-(565 / 1000 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = 1 := Real.rpow_zero _
  set F := (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
    f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept
  by_cases hFEmp : F = ∅
  · rw [hFEmp, Finset.card_empty, Nat.cast_zero]
    have hFl0 : 0 ≤ conResGeoFloor r := by unfold conResGeoFloor; positivity
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFEmp
  have hBdy0 := (mem_filter_any.mp (mem_filter_any.mp hf₀).1).2.2.1
  have hVal1 : IsValidBdyLine RB2 R_bdy L₁ := hBdy0.1
  have hVal2 : IsValidBdyLine RB2 R_bdy L₂ := hBdy0.2.1
  have hFlEq := conResGeoFloor_eq_norm (n := n) (R0 := certScheduleBaseActual.R0)
    (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) hn (by omega) r
  dsimp only [r, ConResIdx.pathLen] at hFlEq
  have hFlGe : ((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
      (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) ≤ conResGeoFloor r := by
    rw [hFlEq]
    have hCore : 0 ≤ ((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) := by positivity
    have hAlg : 2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)) *
        (500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2)) =
        (1000 * (tauMax (4 * n ^ 2) : ℝ)) *
        (((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2)) := by ring
    rw [hAlg]
    nlinarith
  have h0Free : (spineSlot (0 : Fin ((M - 2) + 1))) ∈ conFreeSlots r ∅ :=
    mem_filter_any.mpr ⟨Finset.mem_univ _, by simp only [r, ConResIdx.isPinnedSlot]; exact id,
      fun _ h => (Finset.notMem_empty _ h).elim⟩
  have hLFree : (spineSlot (Fin.last (M - 2))) ∈ conFreeSlots r ∅ :=
    mem_filter_any.mpr ⟨Finset.mem_univ _, by simp only [r, ConResIdx.isPinnedSlot]; exact id,
      fun _ h => (Finset.notMem_empty _ h).elim⟩
  have hL0 := hLive (spineSlot (0 : Fin ((M - 2) + 1))) h0Free
    (by rintro ⟨j, _, h⟩; have := congrArg Fin.val h; simp only [spineSlot, midSlot, Fin.val_zero] at this; omega)
  have hLL := hLive (spineSlot (Fin.last (M - 2))) hLFree
    (by rintro ⟨j, _, h⟩; have := congrArg Fin.val h; simp only [spineSlot, midSlot, Fin.val_last] at this; omega)
  have hProdSplit : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1))))) *
      concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))) *
      (∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) =
      ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
    have hEq : conFreeSlots r ∅ =
        insert (spineSlot (0 : Fin ((M - 2) + 1)))
          (insert (spineSlot (Fin.last (M - 2))) (segFreeSlots (∅ : Finset (Fin (M - 2))))) := by
      ext i
      simp only [conFreeSlots, segFreeSlots, r, ConResIdx.isPinnedSlot, ConResIdx.pathLen,
        mem_filter_any, Finset.mem_univ, true_and, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, and_true, Finset.mem_insert, not_false_eq_true, true_iff]
      by_cases h0 : i.1 = 0
      · left; exact Fin.ext (by simp only [spineSlot, Fin.val_zero]; exact h0)
      · by_cases hL : i.1 = 2 * (M - 2)
        · right; left; exact Fin.ext (by simp only [spineSlot, Fin.val_last]; exact hL)
        · right; right; exact ⟨h0, hL⟩
    have hNotMemL : spineSlot (Fin.last (M - 2)) ∉ segFreeSlots (∅ : Finset (Fin (M - 2))) := by
      simp only [segFreeSlots, mem_filter_any, Finset.mem_univ, true_and, spineSlot, Fin.val_last]
      omega
    have hNotMem0 : spineSlot (0 : Fin ((M - 2) + 1)) ∉
        insert (spineSlot (Fin.last (M - 2))) (segFreeSlots (∅ : Finset (Fin (M - 2)))) := by
      simp only [Finset.mem_insert, segFreeSlots, mem_filter_any, Finset.mem_univ, true_and,
        Fin.ext_iff, spineSlot, Fin.val_zero, Fin.val_last]
      omega
    calc concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1))))) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))) *
          (∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i)
        = slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region (spineSlot (0 : Fin ((M - 2) + 1))) *
          (slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region (spineSlot (Fin.last (M - 2))) *
           ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) := by
            rw [slotWtAt_spineSlot, slotWtAt_spineSlot, mul_assoc]
      _ = slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region (spineSlot (0 : Fin ((M - 2) + 1))) *
          (∏ i ∈ insert (spineSlot (Fin.last (M - 2))) (segFreeSlots (∅ : Finset (Fin (M - 2)))),
            slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) := by
            rw [Finset.prod_insert hNotMemL]
      _ = ∏ i ∈ insert (spineSlot (0 : Fin ((M - 2) + 1)))
            (insert (spineSlot (Fin.last (M - 2))) (segFreeSlots (∅ : Finset (Fin (M - 2))))),
            slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := (Finset.prod_insert hNotMem0).symm
      _ = ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i :=
            Finset.prod_congr hEq.symm (fun _ _ => rfl)
  have hRatEnd : ∀ (L : Band3BdyLineIdx n) (hVal : IsValidBdyLine RB2 R_bdy L)
      (c : PaperRefinedCell certScheduleBaseActual.R0),
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) ≤
        2 * (1 / (RB2 : ℝ)) * ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k c := fun L hVal c hc1 hc2 => by
    have hNQ : (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) * concreteQSlCell hn M_dir RB2 k c := by
      have hEq : (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) = (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
        conv_lhs => rw [show (96 / 100 : ℝ) * certEps0 = 1 + -(1 - (96 / 100 : ℝ) * certEps0) by ring]
        rw [Real.rpow_add hnPos, Real.rpow_one]
      rw [hEq]
      exact mul_le_mul_of_nonneg_left (hQSlLo c hc1 hc2) hnPos.le
    have hh : (bdyLineHeight L : ℝ) + 1 ≤ 2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := by
      have : (bdyLineHeight L : ℝ) ≤ (R_bdy : ℝ) := by exact_mod_cast hVal.2.2
      have : (1 : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := Real.one_le_rpow hn1 (by positivity)
      linarith
    have hDiv : (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) =
        (n : ℝ) ^ ((205 / 1000 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
    have hPow : (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * ((bdyLineHeight L : ℝ) + 1) ≤
        2 * (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * ((n : ℝ) * concreteQSlCell hn M_dir RB2 k c) :=
      calc _ ≤ (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * (2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0)) :=
            mul_le_mul_of_nonneg_left hh (Real.rpow_pos_of_pos hnPos _).le
        _ = 2 * (n : ℝ) ^ ((205 / 1000 : ℝ) * certEps0) := by
            rw [show (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * (2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0)) =
              2 * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0)) by ring,
              ← Real.rpow_add hnPos]; congr 2; ring
        _ = 2 * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0)) := by rw [hDiv]
        _ ≤ _ := by
            have hM := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hNQ (Real.rpow_pos_of_pos hnPos (-(755 / 1000 : ℝ) * certEps0)).le)
              (by norm_num : (0 : ℝ) ≤ 2)
            simpa only [mul_assoc] using hM
    have hStep1 : (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) ≤
        2 * (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k c := by
      rw [show 2 * (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k c =
          (2 * (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) * ((n : ℝ) * concreteQSlCell hn M_dir RB2 k c)) / ((bdyLineHeight L : ℝ) + 1) by ring]
      exact (le_div_iff₀ (by positivity)).mpr hPow
    refine le_trans hStep1 ?_
    have hP0 : 0 ≤ ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k c :=
      mul_nonneg (by positivity) (Real.exp_pos _).le
    have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSave75 (by norm_num : (0 : ℝ) ≤ 2)) hP0
    simpa only [mul_assoc] using hM
  have hFrac : (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)) =
      ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) := by
    rw [div_mul_div_comm, sq]
  set A0 := st.openSet ∩ bdyLinePts L₁ ∩
    band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ (T.region (spineSlot (0 : Fin ((M - 2) + 1))))
  set B0 := st.openSet ∩ bdyLinePts L₂ ∩
    band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ (T.region (spineSlot (Fin.last (M - 2))))
  have hA0Bd : (A0.card : ℝ) ≤ 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
      concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1))))) :=
    open_bdyLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy hVal1 _ hL0.1 hL0.2
  have hB0Bd : (B0.card : ℝ) ≤ 192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
      concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))) :=
    open_bdyLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy hVal2 _ hLL.1 hLL.2
  have hFibAny : ∀ (a b : Fin n × Fin n), a ≠ b → a ∈ st.openSet → b ∈ st.openSet →
      ((F.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b).card : ℝ) ≤
      (C_w ^ (M - 2)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
      ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := fun a b hab haOp hbOp => by
    have hSub : (F.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b) ⊆
        (geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ (M - 2) a b T.region).filter fun f =>
          (∀ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), IsSlotActiveAt st P_old i (f i)) ∧
          (∀ j ∈ (∅ : Finset (Fin (M - 2))), f (midSlot j) = a) := fun f hf => by
      rcases mem_filter_any.mp hf with ⟨hfF, hfa, hfb⟩
      rcases mem_filter_any.mp hfF with ⟨hfG, hfAct, _⟩
      rcases (mem_filter_any.mp hfG).2 with ⟨hInj, _, hReg, _, hTrip, hDist⟩
      exact mem_filter_any.mpr ⟨mem_filter_any.mpr ⟨Finset.mem_univ _, hInj, hfa, hfb,
        fun i _ _ => hReg i (by simp only [r, ConResIdx.isPinnedSlot]; exact id), hTrip, hDist⟩,
        fun i _ => hfAct i (mem_filter_any.mpr ⟨Finset.mem_univ _,
          by simp only [r, ConResIdx.isPinnedSlot]; exact id,
          fun _ h => (Finset.notMem_empty _ h).elim⟩),
        fun _ h => (Finset.notMem_empty _ h).elim⟩
    have hAny := card_conSeg_pin_any_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt
      hQSlLo hMomMicro hMomBdy (by omega) (by omega) hab
      (Finset.disjoint_left.mp hDisj haOp) (Finset.disjoint_left.mp hDisj hbOp)
      P_old ∅ T.region
      (fun i _ => hLive i (mem_filter_any.mpr ⟨Finset.mem_univ _,
        by simp only [r, ConResIdx.isPinnedSlot]; exact id,
        fun _ h => (Finset.notMem_empty _ h).elim⟩)) (fun _ => a)
    simp only [Finset.card_empty, pow_zero, div_one] at hAny
    exact le_trans (by exact_mod_cast Finset.card_le_card hSub) hAny
  by_cases hi0 : iStar.1 = 0
  · set A1 := st.openSet ∩ (bdyLinePts L₁ ∩ latticeLinePts l.dir l.toLatticeIntercept)
    have hA1 : (A1.card : ℝ) ≤ 1 := by
      exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_right) (card_bdyLinePts_inter_band1Line_le_one hR0 hVal1 l)
    set Dom := (A1 ×ˢ B0).filter fun ab => ab.1 ≠ ab.2
    have hDomBd : (Dom.card : ℝ) ≤ 192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))) := by
      calc (Dom.card : ℝ) ≤ (A1.card : ℝ) * (B0.card : ℝ) := by
            rw [← Nat.cast_mul, ← Finset.card_product]
            exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
        _ ≤ 1 * (192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2)))))) :=
            mul_le_mul hA1 hB0Bd (Nat.cast_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hPart : (F.card : ℝ) ≤ ∑ ab ∈ Dom,
        ((F.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = ab.1 ∧ f (spineSlot (Fin.last (M - 2))) = ab.2).card : ℝ) := by
      have hSub : F ⊆ Dom.biUnion fun ab =>
          F.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = ab.1 ∧ f (spineSlot (Fin.last (M - 2))) = ab.2 := by
        intro f hf
        rcases mem_filter_any.mp hf with ⟨hfG, hfAct, hfOnL⟩
        have hG := (mem_filter_any.mp hfG).2
        have hEq0 : f (spineSlot (0 : Fin ((M - 2) + 1))) = f iStar :=
          congrArg f (Fin.ext (by simp only [spineSlot, Fin.val_zero]; omega))
        exact Finset.mem_biUnion.mpr ⟨(f (spineSlot (0 : Fin ((M - 2) + 1))), f (spineSlot (Fin.last (M - 2)))),
          mem_filter_any.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_inter.mpr ⟨(isSlotActiveAt_spineSlot st P_old 0 _).mp (hfAct _ h0Free),
              Finset.mem_inter.mpr ⟨hG.2.1.2.2.1, hEq0 ▸ hfOnL⟩⟩,
             Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(isSlotActiveAt_spineSlot st P_old (Fin.last (M - 2)) _).mp (hfAct _ hLFree),
              hG.2.1.2.2.2.1⟩, hG.2.2.1 (spineSlot (Fin.last (M - 2))) (by simp only [r, ConResIdx.isPinnedSlot]; exact id)⟩⟩,
            fun h => by
              have hVal := congrArg Fin.val (hG.1 h)
              simp only [spineSlot, Fin.val_zero, Fin.val_last] at hVal
              omega⟩,
          mem_filter_any.mpr ⟨hf, rfl, rfl⟩⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hR1 := hRatEnd L₁ hVal1 _ hL0.1 hL0.2
    calc (F.card : ℝ)
        ≤ (Dom.card : ℝ) * ((C_w ^ (M - 2)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) := by
          refine le_trans (le_trans hPart (Finset.sum_le_sum fun ab hab => hFibAny ab.1 ab.2 (mem_filter_any.mp hab).2
            (Finset.mem_inter.mp (Finset.mem_product.mp (mem_filter_any.mp hab).1).1).1
            (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_product.mp (mem_filter_any.mp hab).1).2).1).1)) ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2)))))) *
            ((C_w ^ (M - 2)) * (2 * (1 / (RB2 : ℝ)) * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1)))))) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) :=
          mul_le_mul hDomBd (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by positivity)) (by positivity))
            (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
            (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
            (mul_nonneg (by positivity) (Real.exp_pos _).le)
      _ = (384 * C_w ^ (M - 2)) * (1 / (RB2 : ℝ)) *
            (((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2)) *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
          rw [← hProdSplit, hFrac]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
          have hC : 384 * C_w ^ (M - 2) ≤ 40000 * C_w ^ M := by
            have : C_w ^ (M - 2) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
            linarith [show (0 : ℝ) ≤ C_w ^ M by positivity]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity)) hFlGe (by positivity) (by positivity)
  · by_cases hiL : iStar.1 = 2 * (M - 2)
    · set B1 := st.openSet ∩ (bdyLinePts L₂ ∩ latticeLinePts l.dir l.toLatticeIntercept)
      have hB1 : (B1.card : ℝ) ≤ 1 := by
        exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_right) (card_bdyLinePts_inter_band1Line_le_one hR0 hVal2 l)
      set Dom := (A0 ×ˢ B1).filter fun ab => ab.1 ≠ ab.2
      have hDomBd : (Dom.card : ℝ) ≤ 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1))))) := by
        calc (Dom.card : ℝ) ≤ (A0.card : ℝ) * (B1.card : ℝ) := by
              rw [← Nat.cast_mul, ← Finset.card_product]
              exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
          _ ≤ (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1)))))) * 1 :=
              mul_le_mul hA0Bd hB1 (Nat.cast_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le)
          _ = _ := mul_one _
      have hPart : (F.card : ℝ) ≤ ∑ ab ∈ Dom,
          ((F.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = ab.1 ∧ f (spineSlot (Fin.last (M - 2))) = ab.2).card : ℝ) := by
        have hSub : F ⊆ Dom.biUnion fun ab =>
            F.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = ab.1 ∧ f (spineSlot (Fin.last (M - 2))) = ab.2 := by
          intro f hf
          rcases mem_filter_any.mp hf with ⟨hfG, hfAct, hfOnL⟩
          have hG := (mem_filter_any.mp hfG).2
          have hEqL : f (spineSlot (Fin.last (M - 2))) = f iStar :=
            congrArg f (Fin.ext (by simp only [spineSlot, Fin.val_last]; omega))
          exact Finset.mem_biUnion.mpr ⟨(f (spineSlot (0 : Fin ((M - 2) + 1))), f (spineSlot (Fin.last (M - 2)))),
            mem_filter_any.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(isSlotActiveAt_spineSlot st P_old 0 _).mp (hfAct _ h0Free),
                hG.2.1.2.2.1⟩, hG.2.2.1 (spineSlot (0 : Fin ((M - 2) + 1))) (by simp only [r, ConResIdx.isPinnedSlot]; exact id)⟩,
               Finset.mem_inter.mpr ⟨(isSlotActiveAt_spineSlot st P_old (Fin.last (M - 2)) _).mp (hfAct _ hLFree),
                Finset.mem_inter.mpr ⟨hG.2.1.2.2.2.1, hEqL ▸ hfOnL⟩⟩⟩,
              fun h => by
                have hVal := congrArg Fin.val (hG.1 h)
                simp only [spineSlot, Fin.val_zero, Fin.val_last] at hVal
                omega⟩,
            mem_filter_any.mpr ⟨hf, rfl, rfl⟩⟩
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hR2 := hRatEnd L₂ hVal2 _ hLL.1 hLL.2
      calc (F.card : ℝ)
          ≤ (Dom.card : ℝ) * ((C_w ^ (M - 2)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
              ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) := by
            refine le_trans (le_trans hPart (Finset.sum_le_sum fun ab hab => hFibAny ab.1 ab.2 (mem_filter_any.mp hab).2
              (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_product.mp (mem_filter_any.mp hab).1).1).1).1
              (Finset.mem_inter.mp (Finset.mem_product.mp (mem_filter_any.mp hab).1).2).1)) ?_
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1)))))) *
              ((C_w ^ (M - 2)) * (2 * (1 / (RB2 : ℝ)) * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2)))))) *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
              ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) :=
            mul_le_mul hDomBd (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR2 (by positivity)) (by positivity))
              (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
              (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
              (mul_nonneg (by positivity) (Real.exp_pos _).le)
        _ = (384 * C_w ^ (M - 2)) * (1 / (RB2 : ℝ)) *
              (((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
                (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2)) *
              ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
            rw [← hProdSplit, hFrac]; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
            have hC : 384 * C_w ^ (M - 2) ≤ 40000 * C_w ^ M := by
              have : C_w ^ (M - 2) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
              linarith [show (0 : ℝ) ≤ C_w ^ M by positivity]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity)) hFlGe (by positivity) (by positivity)
    · -- Interior `1 ≤ iStar.1 ≤ 2*(M - 2) - 1`: sum `card_conSeg_band1_pin_le` over `(a, b) ∈ A0 ×ˢ B0` (`a ≠ b`)!
      set Dom := (A0 ×ˢ B0).filter fun ab => ab.1 ≠ ab.2
      have hDomBd : (Dom.card : ℝ) ≤ (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1)))))) *
            (192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2)))))) := by
        calc (Dom.card : ℝ) ≤ (A0.card : ℝ) * (B0.card : ℝ) := by
              rw [← Nat.cast_mul, ← Finset.card_product]
              exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
          _ ≤ _ := mul_le_mul hA0Bd hB0Bd (Nat.cast_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le)
      have hPart : (F.card : ℝ) ≤ ∑ ab ∈ Dom,
          ((F.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = ab.1 ∧ f (spineSlot (Fin.last (M - 2))) = ab.2).card : ℝ) := by
        have hSub : F ⊆ Dom.biUnion fun ab =>
            F.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = ab.1 ∧ f (spineSlot (Fin.last (M - 2))) = ab.2 := by
          intro f hf
          rcases mem_filter_any.mp hf with ⟨hfG, hfAct, _⟩
          have hG := (mem_filter_any.mp hfG).2
          exact Finset.mem_biUnion.mpr ⟨(f (spineSlot (0 : Fin ((M - 2) + 1))), f (spineSlot (Fin.last (M - 2)))),
            mem_filter_any.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(isSlotActiveAt_spineSlot st P_old 0 _).mp (hfAct _ h0Free),
                hG.2.1.2.2.1⟩, hG.2.2.1 (spineSlot (0 : Fin ((M - 2) + 1))) (by simp only [r, ConResIdx.isPinnedSlot]; exact id)⟩,
               Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(isSlotActiveAt_spineSlot st P_old (Fin.last (M - 2)) _).mp (hfAct _ hLFree),
                hG.2.1.2.2.2.1⟩, hG.2.2.1 (spineSlot (Fin.last (M - 2))) (by simp only [r, ConResIdx.isPinnedSlot]; exact id)⟩⟩,
              fun h => by
                have hVal := congrArg Fin.val (hG.1 h)
                simp only [spineSlot, Fin.val_zero, Fin.val_last] at hVal
                omega⟩,
            mem_filter_any.mpr ⟨hf, rfl, rfl⟩⟩
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hFib : ∀ ab ∈ Dom,
          ((F.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = ab.1 ∧ f (spineSlot (Fin.last (M - 2))) = ab.2).card : ℝ) ≤
          (C_w ^ (M - 2)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := fun ab hab => by
        have hP := Finset.mem_product.mp (mem_filter_any.mp hab).1
        have haNP : ab.1 ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp hP.1).1).1
        have hbNP : ab.2 ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp hP.2).1).1
        have hSub : (F.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = ab.1 ∧ f (spineSlot (Fin.last (M - 2))) = ab.2) ⊆
            (geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ (M - 2) ab.1 ab.2 T.region).filter fun f =>
              (∀ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), IsSlotActiveAt st P_old i (f i)) ∧
              (∀ i j : Fin (2 * (M - 2) + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * (M - 2)) → ¬ (i.1 = 2 * (M - 2) ∧ j.1 = 0) →
                certScheduleBaseActual.R0 < bdyLineHeight (f i, f j)) ∧
              f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept := fun f hf => by
          rcases mem_filter_any.mp hf with ⟨hfF, hfa, hfb⟩
          rcases mem_filter_any.mp hfF with ⟨hfG, hfAct, hfOnL⟩
          rcases (mem_filter_any.mp hfG).2 with ⟨hInj, _, hReg, hB1, hTrip, hDist⟩
          exact mem_filter_any.mpr ⟨mem_filter_any.mpr ⟨Finset.mem_univ _, hInj, hfa, hfb,
            fun i _ _ => hReg i (by simp only [r, ConResIdx.isPinnedSlot]; exact id), hTrip, hDist⟩,
            fun i _ => hfAct i (mem_filter_any.mpr ⟨Finset.mem_univ _,
              by simp only [r, ConResIdx.isPinnedSlot]; exact id,
              fun _ h => (Finset.notMem_empty _ h).elim⟩),
            fun i j hne _ _ => hB1 i j hne (fun h => h.1),
            hfOnL⟩
        exact le_trans (by exact_mod_cast Finset.card_le_card hSub)
          (card_conSeg_band1_pin_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1
            hInv hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy l (M - 2) (by omega) (by omega) ab.1 ab.2
            (mem_filter_any.mp hab).2 haNP hbNP P_old T.region iStar hi0 hiL hiOpen
            (fun i _ => hLive i (mem_filter_any.mpr ⟨Finset.mem_univ _,
              by simp only [r, ConResIdx.isPinnedSlot]; exact id,
              fun _ h => (Finset.notMem_empty _ h).elim⟩)))
      calc (F.card : ℝ)
          ≤ (Dom.card : ℝ) * ((C_w ^ (M - 2)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
              ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) := by
            refine le_trans (le_trans hPart (Finset.sum_le_sum hFib)) ?_
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1)))))) *
              (192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))))) *
              ((C_w ^ (M - 2)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
              ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) :=
            mul_le_mul_of_nonneg_right hDomBd (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
        _ = (36864 * C_w ^ (M - 2)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
              (((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
                (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2)) *
              ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
            rw [← hProdSplit, hFrac]; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
            have hC : 36864 * C_w ^ (M - 2) ≤ 40000 * C_w ^ M := by
              have : C_w ^ (M - 2) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
              linarith [show (0 : ℝ) ≤ C_w ^ M by positivity]
            exact mul_le_mul (mul_le_mul hC hSave95 (by positivity) (by positivity)) hFlGe (by positivity) (by positivity)

set_option maxHeartbeats 400000 in
/-- **DYNAMIC `ConResIdx` BAND-1 LINE PINNING (`card_conBase_band1_pin_le`)**:
    For ALL 3 tiers (`tier0`, `tier1`, `tier2`) at `M_aux ≤ M ≤ M_stk`, frozen placed midpoints `P_old`,
    ANY open non-pinned slot `iStar ∈ conFreeSlots r ∅` (`¬ ∃ j ∈ P_old, iStar = midSlot j`), and Band-1
    line `l`, saves **`1 / RB2`** (via `n^{-0.755 ε₀}` on boundary endpoints and `n^{-0.95 ε₀}` on interior
    slots via `card_triple_band1_pin_le` + `hPreExt.1` bridge)! -/
theorem card_conBase_band1_pin_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin r.pathLen))
    (iStar : Fin (2 * r.pathLen + 1)) (hiFree : iStar ∈ conFreeSlots r ∅)
    (hiOpen : ¬ (∃ j ∈ P_old, iStar = midSlot j))
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (l : PaperBand1LineIdx n certScheduleBaseActual.R0) :
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
      (40000 * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn C_w
  cases r with
  | tier0 v z T =>
    dsimp only [ConResIdx.pathLen, ConResIdx.template] at *
    exact card_conBase_band1_pin_tier0_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hCstk1
      hInv hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy hMLo hMHi v z T hBdyLive P_old iStar
      hiFree hiOpen hLive l
  | tier1 L₁ z T =>
    dsimp only [ConResIdx.pathLen, ConResIdx.template] at *
    exact card_conBase_band1_pin_tier1_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyHi
      hCstk1 hInv hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy hMLo hMHi L₁ z T hBdyLive P_old
      iStar hiFree hiOpen hLive l
  | tier2 L₁ L₂ T =>
    dsimp only [ConResIdx.pathLen, ConResIdx.template] at *
    exact card_conBase_band1_pin_tier2_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyHi
      hCstk1 hInv hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy hMLo hMHi L₁ L₂ T hBdyLive P_old
      iStar hiFree hiOpen hLive l

end


/-! ### 4. Full-Scale Envelopes (`vScaleFull`), Non-Singular Cancelled `g_V * vScaleFull`, Stage-Boundary Activation & `StkDepth1BoundAt` Extraction -/

/-- Exact Section 5.1 full-scale envelope `v_scale^{full}(r; k)` for `StkResIdx`:
    `stkResVScale r k * (∏_{i ∈ nonRootPlacedSlots} ρ_i(k)) * (∏_{i ∈ nonRootOpenSlots, σ_{i,d}=1} β_{i,d}(k))`.
    Matches `DEM.Ensembles`, `DEM.Trend`, and manuscript Eqs. (54)–(55) verbatim! -/
noncomputable def stkResVScaleFull {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) : ℝ :=
  stkResVScale hn M_dir RB2 hm D₀ M_stk r k *
    (∏ i ∈ r.template.nonRootPlacedSlots,
      concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
    (∏ i ∈ r.template.nonRootOpenSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
        concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d)

/-- Exact Section 5.1 full-scale envelope `v_scale^{full}(r; k)` for `ConResIdx`:
    `conResVScale r k * (∏_{i ∈ placedSlots} ρ_i(k)) * (∏_{i ∈ freeOpenSlots, σ_{i,d}=1} β_{i,d}(k))`.
    Matches `DEM.Ensembles`, `DEM.Trend`, and manuscript Eqs. (66), (70), (76) verbatim! -/
noncomputable def conResVScaleFull {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ) : ℝ :=
  conResVScale hn M_dir RB2 R_bdy hm D₀ r k *
    (∏ i ∈ r.template.placedSlots,
      concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
    (∏ i ∈ r.freeOpenSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
        concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d)

/-- Non-singular cancelled product `g_V(r; k) * v_scale^{full}(r; k)` for `StkResIdx`
    (`ρ * ϑ(ρ)(1 + 1/ρ) = ϑ(ρ)(ρ + 1)` and `β * ϑ(β)(1 + 1/β) = ϑ(β)(β + 1)`):
    well-defined and finite at ALL `0 ≤ k ≤ N` (including `k = 0`, `k = 1`, `k = k_0 + 1`)! -/
noncomputable def stkResGVVScaleFull (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  have _hpLblk : p.Lblk = certScheduleBaseActual.Lblk := rfl
  have _hpMstk : p.Mstk = certScheduleBaseActual.Mstk := rfl
  have _hpKpin : p.Kpin = certScheduleBaseActual.Kpin := rfl
  have _hpMaux : p.Maux = certScheduleBaseActual.Maux := rfl
  have _hpMaux60 : 60 ≤ p.Maux := p.Maux_ge_60
  let L_n := egloL n
  let ln_n := Real.log (n : ℝ)
  let t_k := (k : ℝ) / (n : ℝ)
  let T := r.template
  stkCV q n r.pathLen * egloEClock p n k * L_n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * t_k) *
    (∏ i ∈ T.nonRootPlacedSlots,
      localAmp q.K1 ln_n (concreteRhoCell n k (band3RegionResCell (T.region i))) *
        (concreteRhoCell n k (band3RegionResCell (T.region i)) + 1)) *
    (∏ i ∈ T.nonRootOpenSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => T.sig i d = true),
        localAmp q.K1 ln_n (concreteBeta1Cell M_dir n k (band3RegionResCell (T.region i)) d) *
          (concreteBeta1Cell M_dir n k (band3RegionResCell (T.region i)) d + 1)) *
    stkResVScale hn M_dir RB2 hm D₀ M_stk r k

/-- Non-singular cancelled product `g_V(r; k) * v_scale^{full}(r; k)` for `ConResIdx`! -/
noncomputable def conResGVVScaleFull (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  have _hpLblk : p.Lblk = certScheduleBaseActual.Lblk := rfl
  have _hpMstk : p.Mstk = certScheduleBaseActual.Mstk := rfl
  have _hpKpin : p.Kpin = certScheduleBaseActual.Kpin := rfl
  have _hpMaux : p.Maux = certScheduleBaseActual.Maux := rfl
  have _hpMaux60 : 60 ≤ p.Maux := p.Maux_ge_60
  let L_n := egloL n
  let ln_n := Real.log (n : ℝ)
  let t_k := (k : ℝ) / (n : ℝ)
  let T := r.template
  egloEClock p n k * L_n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * t_k) *
    (∏ i ∈ T.placedSlots,
      localAmp q.K1 ln_n (concreteRhoCell n k (band3RegionResCell (T.region i))) *
        (concreteRhoCell n k (band3RegionResCell (T.region i)) + 1)) *
    (∏ i ∈ r.freeOpenSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => T.sig i d = true),
        localAmp q.K1 ln_n (concreteBeta1Cell M_dir n k (band3RegionResCell (T.region i)) d) *
          (concreteBeta1Cell M_dir n k (band3RegionResCell (T.region i)) d + 1)) *
    conResVScale hn M_dir RB2 R_bdy hm D₀ r k

/-- Exact algebraic cancellation for `StkResIdx`: `stkResGVVScaleFull = stkResGV * stkResVScaleFull`
    whenever every active `ρ_i(k) > 0` and `β_{i,d}(k) > 0`! -/
theorem stkResGVVScaleFull_eq_mul (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ)
    (hRhoPos : ∀ i ∈ r.template.nonRootPlacedSlots, 0 < concreteRhoCell n k (band3RegionResCell (r.template.region i)))
    (hBetaPos : ∀ i ∈ r.template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0,
      r.template.sig i d = true → 0 < concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) :
    stkResGVVScaleFull q hn M_dir RB2 hm D₀ M_stk r k =
      stkResGV q r k * stkResVScaleFull hn M_dir RB2 hm D₀ M_stk r k := by
  unfold stkResGVVScaleFull stkResGV stkResVScaleFull
  have hP : (∏ i ∈ r.template.nonRootPlacedSlots,
        localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (1 + 1 / concreteRhoCell n k (band3RegionResCell (r.template.region i)))) *
      (∏ i ∈ r.template.nonRootPlacedSlots,
        concreteRhoCell n k (band3RegionResCell (r.template.region i))) =
      ∏ i ∈ r.template.nonRootPlacedSlots,
        localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hPos := hRhoPos i hi
    field_simp [hPos.ne'] <;> ring
  have hB : (∏ i ∈ r.template.nonRootOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (1 + 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d)) *
      (∏ i ∈ r.template.nonRootOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) =
      ∏ i ∈ r.template.nonRootOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d hd => ?_
    have hPos := hBetaPos i hi d (Finset.mem_filter.mp hd).2
    field_simp [hPos.ne'] <;> ring
  dsimp only
  rw [← hP, ← hB]
  ring

/-- Exact algebraic cancellation for `ConResIdx`: `conResGVVScaleFull = conResGV * conResVScaleFull`
    whenever every active `ρ_i(k) > 0` and `β_{i,d}(k) > 0`! -/
theorem conResGVVScaleFull_eq_mul (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ) {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M : ℕ)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ)
    (hRhoPos : ∀ i ∈ r.template.placedSlots, 0 < concreteRhoCell n k (band3RegionResCell (r.template.region i)))
    (hBetaPos : ∀ i ∈ r.freeOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0,
      r.template.sig i d = true → 0 < concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) :
    conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k =
      conResGV q r k * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := by
  unfold conResGVVScaleFull conResGV conResVScaleFull
  have hP : (∏ i ∈ r.template.placedSlots,
        localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (1 + 1 / concreteRhoCell n k (band3RegionResCell (r.template.region i)))) *
      (∏ i ∈ r.template.placedSlots,
        concreteRhoCell n k (band3RegionResCell (r.template.region i))) =
      ∏ i ∈ r.template.placedSlots,
        localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hPos := hRhoPos i hi
    field_simp [hPos.ne'] <;> ring
  have hB : (∏ i ∈ r.freeOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (1 + 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d)) *
      (∏ i ∈ r.freeOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) =
      ∏ i ∈ r.freeOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d hd => ?_
    have hPos := hBetaPos i hi d (Finset.mem_filter.mp hd).2
    field_simp [hPos.ne'] <;> ring
  dsimp only
  rw [← hP, ← hB]
  ring

/-- Non-singularity global bound for `StkResIdx` (holds at EVERY tick `0 ≤ k ≤ N`, including `k = 0, 1`!):
    `stkResGVVScaleFull ≤ stkResFV * stkResVScale` once `L_n^{3 M_fac} ≥ e^{2 K_2} * (330001 e^{K_1})^{M_fac}`! -/
theorem stkResGVVScaleFull_le_fV_baseScale (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 : ℕ) {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hFacLe : r.template.nonRootPlacedSlots.card + r.template.nonRootState1Count ≤ q.Mfac)
    (hLBig : Real.exp (2 * q.K2) * ((330001 : ℝ) * Real.exp q.K1) ^ q.Mfac ≤ (egloL n) ^ (3 * q.Mfac)) :
    stkResGVVScaleFull q (by omega) M_dir RB2 hm D₀ M_stk r k ≤
      stkResFV q n r.pathLen k * stkResVScale (by omega) M_dir RB2 hm D₀ M_stk r k := by
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLPos : 0 < egloL n := by unfold egloL; exact Real.sqrt_pos.mpr hLogPos
  have hLGe1 : (1 : ℝ) ≤ egloL n := by
    unfold egloL; apply Real.one_le_sqrt.mpr
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hBeta0 := @concreteBeta1Cell_nonneg certScheduleBaseActual.R0 M_dir n k
  have hP : (∏ i ∈ r.template.nonRootPlacedSlots,
        localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) ≤
      ((330001 : ℝ) * Real.exp q.K1) ^ r.template.nonRootPlacedSlots.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))]))
      fun i _ => ?_
    have hA := (localAmp_bounds q.K1_pos.le hLogPos (concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i)))).2
    have hR := concreteRhoCell_le_330000 hn hkN (band3RegionResCell (r.template.region i))
    have hR0 := concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))
    calc _ ≤ Real.exp q.K1 * (330001 : ℝ) := mul_le_mul hA (by linarith) (by linarith) (Real.exp_pos _).le
      _ = _ := by ring
  have hB : (∏ i ∈ r.template.nonRootOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) ≤
      ((330001 : ℝ) * Real.exp q.K1) ^ r.template.nonRootState1Count := by
    unfold Band3PathTemplateRes.nonRootState1Count
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [hBeta0 (band3RegionResCell (r.template.region i)) d]))
      fun i _ => ?_
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun d _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [hBeta0 (band3RegionResCell (r.template.region i)) d]))
      fun d _ => ?_
    have hA := (localAmp_bounds q.K1_pos.le hLogPos (hBeta0 (band3RegionResCell (r.template.region i)) d)).2
    have hB1 := (concreteBeta1Cell_bounds hn hM hDiv80k hMSize hnSize hkN (band3RegionResCell (r.template.region i)) d).2.2
    calc _ ≤ Real.exp q.K1 * (330001 : ℝ) := mul_le_mul hA (by linarith) (by linarith [hBeta0 (band3RegionResCell (r.template.region i)) d]) (Real.exp_pos _).le
      _ = _ := by ring
  have hExpK2 : Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) ≤ Real.exp (2 * q.K2) := by
    apply Real.exp_le_exp.mpr
    have hk2 : (k : ℝ) / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hnPos]
      have h1 : (k : ℝ) ≤ (Nat.floor (certMass * (n : ℝ)) : ℝ) := by exact_mod_cast hkN
      have h2 : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
      have h3 : certMass ≤ 2 := by unfold certMass; norm_num
      nlinarith
    have hK20 : 0 ≤ q.K2 := by unfold ScheduleBase.DEMParams.K2; have := q.Cstate_pos; have := certScheduleBaseActual.Cdir_pos; have := certScheduleBaseActual.huMax_ge1; positivity
    nlinarith
  have hCBase1 : (1 : ℝ) ≤ (330001 : ℝ) * Real.exp q.K1 := by
    have := Real.one_le_exp q.K1_pos.le; linarith
  have hProdLe : Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
      (∏ i ∈ r.template.nonRootPlacedSlots,
        localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
      (∏ i ∈ r.template.nonRootOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) ≤
      (egloL n) ^ (3 * q.Mfac) := by
    have h1 : (∏ i ∈ r.template.nonRootPlacedSlots, _) * (∏ i ∈ r.template.nonRootOpenSlots, _) ≤
        ((330001 : ℝ) * Real.exp q.K1) ^ q.Mfac :=
      calc _ ≤ ((330001 : ℝ) * Real.exp q.K1) ^ r.template.nonRootPlacedSlots.card *
            ((330001 : ℝ) * Real.exp q.K1) ^ r.template.nonRootState1Count :=
            mul_le_mul hP hB (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d _ =>
              mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (hBeta0 (band3RegionResCell (r.template.region i)) d) zero_le_one)) (by positivity)
        _ = ((330001 : ℝ) * Real.exp q.K1) ^ (r.template.nonRootPlacedSlots.card + r.template.nonRootState1Count) := (pow_add _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ hCBase1 hFacLe
    have h2 : Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) * ((∏ i ∈ r.template.nonRootPlacedSlots, _) * (∏ i ∈ r.template.nonRootOpenSlots, _)) ≤
        Real.exp (2 * q.K2) * ((330001 : ℝ) * Real.exp q.K1) ^ q.Mfac :=
      mul_le_mul hExpK2 h1 (mul_nonneg
        (Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))]))
        (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (hBeta0 (band3RegionResCell (r.template.region i)) d) zero_le_one)))
        (Real.exp_pos _).le
    linarith
  have hRat1 : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
      (Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
        (∏ i ∈ r.template.nonRootPlacedSlots,
          localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
        (∏ i ∈ r.template.nonRootOpenSlots,
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
            localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1))) ≤ 1 := by
    have hLPow : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (egloL n) ^ (3 * q.Mfac) = 1 := by
      rw [← Real.rpow_natCast (egloL n) (3 * q.Mfac), ← Real.rpow_add hLPos]
      push_cast; simp
    calc _ ≤ (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (egloL n) ^ (3 * q.Mfac) :=
          mul_le_mul_of_nonneg_left hProdLe (Real.rpow_pos_of_pos hLPos _).le
      _ = 1 := hLPow
  have hVScaleNN : 0 ≤ stkResVScale hn M_dir RB2 hm D₀ M_stk r k :=
    stkResVScale_nonneg hn M_dir RB2 hm D₀ M_stk r k
  have hFVNN : 0 ≤ stkResFV q n r.pathLen k := by
    unfold stkResFV stkCV; have := q.Bstk_pos; exact mul_nonneg (by positivity) (egloEClock_pos _ _ _).le
  unfold stkResGVVScaleFull stkResFV
  calc _ = (stkCV q n r.pathLen * egloEClock certScheduleBaseActual n k) *
        ((egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
          (∏ i ∈ r.template.nonRootPlacedSlots, _) * (∏ i ∈ r.template.nonRootOpenSlots, _))) *
        stkResVScale hn M_dir RB2 hm D₀ M_stk r k := by ring
    _ ≤ (stkCV q n r.pathLen * egloEClock certScheduleBaseActual n k) * 1 *
        stkResVScale hn M_dir RB2 hm D₀ M_stk r k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRat1 hFVNN) hVScaleNN
    _ = _ := by ring

/-- Non-singularity global bound for `ConResIdx`:
    `conResGVVScaleFull ≤ egloEClock * conResVScale`! -/
theorem conResGVVScaleFull_le_eClock_baseScale (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 R_bdy : ℕ) {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M : ℕ)
    (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hFacLe : r.template.placedSlots.card + r.freeState1Count ≤ q.Mfac)
    (hLBig : Real.exp (2 * q.K2) * ((330001 : ℝ) * Real.exp q.K1) ^ q.Mfac ≤ (egloL n) ^ (3 * q.Mfac)) :
    conResGVVScaleFull q (by omega) M_dir RB2 R_bdy hm D₀ r k ≤
      egloEClock certScheduleBaseActual n k * conResVScale (by omega) M_dir RB2 R_bdy hm D₀ r k := by
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLPos : 0 < egloL n := by unfold egloL; exact Real.sqrt_pos.mpr hLogPos
  have hBeta0 := @concreteBeta1Cell_nonneg certScheduleBaseActual.R0 M_dir n k
  have hP : (∏ i ∈ r.template.placedSlots,
        localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) ≤
      ((330001 : ℝ) * Real.exp q.K1) ^ r.template.placedSlots.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))]))
      fun i _ => ?_
    have hA := (localAmp_bounds q.K1_pos.le hLogPos (concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i)))).2
    have hR := concreteRhoCell_le_330000 hn hkN (band3RegionResCell (r.template.region i))
    calc _ ≤ Real.exp q.K1 * (330001 : ℝ) := mul_le_mul hA (by linarith) (by linarith [concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))]) (Real.exp_pos _).le
      _ = _ := by ring
  have hB : (∏ i ∈ r.freeOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) ≤
      ((330001 : ℝ) * Real.exp q.K1) ^ r.freeState1Count := by
    unfold ConResIdx.freeState1Count
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (hBeta0 (band3RegionResCell (r.template.region i)) d) zero_le_one)) fun i _ => ?_
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun d _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (hBeta0 (band3RegionResCell (r.template.region i)) d) zero_le_one)) fun d _ => ?_
    have hA := (localAmp_bounds q.K1_pos.le hLogPos (hBeta0 (band3RegionResCell (r.template.region i)) d)).2
    have hB1 := (concreteBeta1Cell_bounds hn hM hDiv80k hMSize hnSize hkN (band3RegionResCell (r.template.region i)) d).2.2
    calc _ ≤ Real.exp q.K1 * (330001 : ℝ) := mul_le_mul hA (by linarith) (add_nonneg (hBeta0 (band3RegionResCell (r.template.region i)) d) zero_le_one) (Real.exp_pos _).le
      _ = _ := by ring
  have hExpK2 : Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) ≤ Real.exp (2 * q.K2) := by
    apply Real.exp_le_exp.mpr
    have hk2 : (k : ℝ) / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hnPos]
      have h1 : (k : ℝ) ≤ (Nat.floor (certMass * (n : ℝ)) : ℝ) := by exact_mod_cast hkN
      have h2 : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
      have h3 : certMass ≤ 2 := by unfold certMass; norm_num
      nlinarith
    have hK20 : 0 ≤ q.K2 := by unfold ScheduleBase.DEMParams.K2; have := q.Cstate_pos; have := certScheduleBaseActual.Cdir_pos; have := certScheduleBaseActual.huMax_ge1; positivity
    nlinarith
  have hCBase1 : (1 : ℝ) ≤ (330001 : ℝ) * Real.exp q.K1 := by have := Real.one_le_exp q.K1_pos.le; linarith
  let placedFactor : ℝ := ∏ i ∈ r.template.placedSlots,
    localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
      (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)
  let openFactor : ℝ := ∏ i ∈ r.freeOpenSlots,
    ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
      localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
        (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)
  have hPlacedNN : 0 ≤ placedFactor :=
    Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le
      (add_nonneg (concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))) zero_le_one)
  have hOpenNN : 0 ≤ openFactor :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le
      (add_nonneg (hBeta0 (band3RegionResCell (r.template.region i)) d) zero_le_one)
  have hFactors : placedFactor * openFactor ≤ ((330001 : ℝ) * Real.exp q.K1) ^ q.Mfac := by
    calc _ ≤ ((330001 : ℝ) * Real.exp q.K1) ^ r.template.placedSlots.card *
          ((330001 : ℝ) * Real.exp q.K1) ^ r.freeState1Count :=
          mul_le_mul hP hB hOpenNN (by positivity)
      _ = ((330001 : ℝ) * Real.exp q.K1) ^ (r.template.placedSlots.card + r.freeState1Count) :=
          (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hCBase1 hFacLe
  have hProdLe : Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) * placedFactor * openFactor ≤
      (egloL n) ^ (3 * q.Mfac) := by
    rw [mul_assoc]
    exact (mul_le_mul hExpK2 hFactors (mul_nonneg hPlacedNN hOpenNN) (Real.exp_pos _).le).trans hLBig
  have hRat1 : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
      (Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) * placedFactor * openFactor) ≤ 1 := by
    have hLPow : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (egloL n) ^ (3 * q.Mfac) = 1 := by
      rw [← Real.rpow_natCast (egloL n) (3 * q.Mfac), ← Real.rpow_add hLPos]
      push_cast
      simp
    calc _ ≤ (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (egloL n) ^ (3 * q.Mfac) :=
          mul_le_mul_of_nonneg_left hProdLe (Real.rpow_pos_of_pos hLPos _).le
      _ = 1 := hLPow
  have hVScaleNN : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k := by
    unfold conResVScale
    have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
    exact mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hFl0)
      (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  unfold conResGVVScaleFull
  calc _ = egloEClock certScheduleBaseActual n k *
        ((egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
          (Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) * placedFactor * openFactor)) *
        conResVScale hn M_dir RB2 R_bdy hm D₀ r k := by
          dsimp only [placedFactor, openFactor]
          ring
    _ ≤ egloEClock certScheduleBaseActual n k * 1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRat1 (egloEClock_pos _ _ _).le) hVScaleNN
    _ = _ := by ring

/-- Exact comparison `0 ≤ stkResVRef r k ≤ stkResVScaleFull r k` for ALL `k`! -/
theorem stkResVRef_le_vScaleFull {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) :
    0 ≤ stkResVRef (by omega) M_dir RB2 hm D₀ M_stk r k ∧
    stkResVRef (by omega) M_dir RB2 hm D₀ M_stk r k ≤
      stkResVScaleFull (by omega) M_dir RB2 hm D₀ M_stk r k := by
  have hn : 0 < n := by omega
  have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hSigNN (c : PaperRefinedCell certScheduleBaseActual.R0) (σ : Band1StateSig certScheduleBaseActual.R0) :
      0 ≤ band1SigProbStep M_dir n k c σ := by
    unfold band1SigProbStep band1SigProbStepGen
    refine Finset.prod_nonneg fun d _ => ?_
    split_ifs
    · exact concreteBeta1Cell_nonneg M_dir n k c d
    · exact (Real.exp_pos _).le
  have hFloor0 : 0 ≤ stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r :=
    stkResGeoEnv_nonneg hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r
  constructor
  · unfold stkResVRef
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg (n := n) k _) (Nat.cast_nonneg n)))
      (Finset.prod_nonneg fun _ _ => mul_nonneg (hSigNN _ _) (Real.exp_pos _).le)
  · unfold stkResVRef stkResVScaleFull stkResVScale
    have hPl : (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
        (∏ i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
    have hOp : (∏ i ∈ r.template.nonRootOpenSlots,
          band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) ≤
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
        (∏ i ∈ r.template.nonRootOpenSlots,
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
            concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hSigNN _ _) (Real.exp_pos _).le) fun i _ => ?_
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_right
          (band1SigProbStep_le_prod_beta1 M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i))
          (show 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) from (Real.exp_pos _).le)
    rw [hPl]
    calc _ ≤ (((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) +
            stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r) *
          ((∏ i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
           (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)))) *
          ((∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
           (∏ i ∈ r.template.nonRootOpenSlots,
             ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
               concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg (n := n) k _)))
            hOp (Finset.prod_nonneg fun _ _ => mul_nonneg (hSigNN _ _) (Real.exp_pos _).le)
            (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card])
              (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg (n := n) k _)))
      _ = _ := by ring

/-- Exact comparison `0 ≤ conResVRef r k ≤ conResVScaleFull r k` for ALL `k`! -/
theorem conResVRef_le_vScaleFull {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M : ℕ)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ) :
    0 ≤ conResVRef (by omega) M_dir RB2 R_bdy hm D₀ r k ∧
    conResVRef (by omega) M_dir RB2 R_bdy hm D₀ r k ≤
      conResVScaleFull (by omega) M_dir RB2 R_bdy hm D₀ r k := by
  have hn : 0 < n := by omega
  have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hSigNN (c : PaperRefinedCell certScheduleBaseActual.R0) (σ : Band1StateSig certScheduleBaseActual.R0) :
      0 ≤ band1SigProbStep M_dir n k c σ := by
    unfold band1SigProbStep band1SigProbStepGen
    refine Finset.prod_nonneg fun d _ => ?_
    split_ifs
    · exact concreteBeta1Cell_nonneg M_dir n k c d
    · exact (Real.exp_pos _).le
  have hFloor0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
  constructor
  · unfold conResVRef
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg (n := n) k _) (Nat.cast_nonneg n)))
      (Finset.prod_nonneg fun _ _ => mul_nonneg (hSigNN _ _) (Real.exp_pos _).le)
  · unfold conResVRef conResVScaleFull conResVScale
    have hPl : (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
        (∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
    have hOp : (∏ i ∈ r.freeOpenSlots,
          band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) ≤
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
        (∏ i ∈ r.freeOpenSlots,
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
            concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hSigNN _ _) (Real.exp_pos _).le) fun i _ => ?_
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_right
          (band1SigProbStep_le_prod_beta1 M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i))
          (show 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) from (Real.exp_pos _).le)
    rw [hPl]
    calc _ ≤ (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
          ((∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
           (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)))) *
          ((∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
           (∏ i ∈ r.freeOpenSlots,
             ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
               concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg (n := n) k _)))
            hOp (Finset.prod_nonneg fun _ _ => mul_nonneg (hSigNN _ _) (Real.exp_pos _).le)
            (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card])
              (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg (n := n) k _)))
      _ = _ := by ring

/-- Upper comparison `stkResVScaleFull ≤ 330000^{M_fac} * stkResVScale` and `conResVScaleFull ≤ 330000^{M_fac} * conResVScale`! -/
theorem vScaleFull_le_const_mul_baseScale {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk M : ℕ)
    (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ))) :
    (∀ r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk,
      stkResVScaleFull (by omega) M_dir RB2 hm D₀ M_stk r k ≤
        (330000 : ℝ) ^ r.template.nonRootPlacedSlots.card *
          stkResVScale (by omega) M_dir RB2 hm D₀ M_stk r k) ∧
    (∀ r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M,
      conResVScaleFull (by omega) M_dir RB2 R_bdy hm D₀ r k ≤
        (330000 : ℝ) ^ r.template.placedSlots.card *
          conResVScale (by omega) M_dir RB2 R_bdy hm D₀ r k) := by
  have hn : 0 < n := by omega
  have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hBeta0 := @concreteBeta1Cell_nonneg certScheduleBaseActual.R0 M_dir n k
  constructor
  · intro r; unfold stkResVScaleFull
    have hV0 : 0 ≤ stkResVScale hn M_dir RB2 hm D₀ M_stk r k :=
      stkResVScale_nonneg hn M_dir RB2 hm D₀ M_stk r k
    have hRho : (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) ≤
        (330000 : ℝ) ^ r.template.nonRootPlacedSlots.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => concreteRhoCell_nonneg (n := n) k _) (fun i _ => concreteRhoCell_le_330000 hn hkN _)
    have hBeta1 : (∏ i ∈ r.template.nonRootOpenSlots,
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
            concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => Finset.prod_nonneg fun d _ => hBeta0 _ d)
        (fun i _ => Finset.prod_le_one₀ (fun d _ => hBeta0 _ d)
          (fun d _ => (concreteBeta1Cell_bounds hn hM hDiv80k hMSize hnSize hkN _ d).2.2))
    have hRhoNN : 0 ≤ ∏ i ∈ r.template.nonRootPlacedSlots,
        concreteRhoCell n k (band3RegionResCell (r.template.region i)) :=
      Finset.prod_nonneg fun i _ => concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))
    exact (mul_le_of_le_one_right (mul_nonneg hV0 hRhoNN) hBeta1).trans
      (mul_le_mul_of_nonneg_left hRho hV0 |> fun h => by simpa only [mul_comm] using h)
  · intro r; unfold conResVScaleFull
    have hV0 : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k := by
      unfold conResVScale
      have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
      exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card])
        (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    have hRho : (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) ≤
        (330000 : ℝ) ^ r.template.placedSlots.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => concreteRhoCell_nonneg (n := n) k _) (fun i _ => concreteRhoCell_le_330000 hn hkN _)
    have hBeta1 : (∏ i ∈ r.freeOpenSlots,
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
            concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => Finset.prod_nonneg fun d _ => hBeta0 _ d)
        (fun i _ => Finset.prod_le_one₀ (fun d _ => hBeta0 _ d)
          (fun d _ => (concreteBeta1Cell_bounds hn hM hDiv80k hMSize hnSize hkN _ d).2.2))
    have hRhoNN : 0 ≤ ∏ i ∈ r.template.placedSlots,
        concreteRhoCell n k (band3RegionResCell (r.template.region i)) :=
      Finset.prod_nonneg fun i _ => concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))
    exact (mul_le_of_le_one_right (mul_nonneg hV0 hRhoNN) hBeta1).trans
      (mul_le_mul_of_nonneg_left hRho hV0 |> fun h => by simpa only [mul_comm] using h)

private noncomputable def band3CollinearPairSet {n : ℕ} (RB2 : ℕ) (v : Fin n × Fin n)
    (S₁ S₂ : Finset (Fin n × Fin n)) : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  (S₁ ×ˢ S₂).filter fun wz =>
    v ≠ wz.1 ∧ v ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧
    Collinear (Process.toZ v) (Process.toZ wz.1) (Process.toZ wz.2) ∧
    RB2 < rInfVec (primVec ((wz.1.1 : ℤ) - (v.1 : ℤ), (wz.1.2 : ℤ) - (v.2 : ℤ)))

/-- **EXTRACTION OF `StkDepth1BoundAt` FROM `StkResBoundAt` (`stkDepth1BoundAt_of_stkResBoundAt`)**:
    Summing `StkResBoundAt` over the `2^D` Band-1 state signatures on open vertices yields
    `StkDepth1BoundAt` with `C_stk1 := 28 * (2 : ℝ) ^ (2 * D) * C_stk` at ANY tick `k`! -/
theorem stkDepth1BoundAt_of_stkResBoundAt {n M_dir RB2 m_micro D₀ M_stk k : ℕ}
    (hn3 : 3 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2) (hRB2 : 1 ≤ RB2) (hRB2Le : RB2 ≤ n)
    (hm : 0 < m_micro) (hM : 1 ≤ M_stk)
    {C_stk : ℝ} (hCstk : 0 ≤ C_stk)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hStk : StkResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ M_stk hm C_stk k st) :
    let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
    StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm
      (28 * (2 : ℝ) ^ (2 * D) * C_stk) k st := by
  intro D
  let p := certScheduleBaseActual
  have _hpLblk : p.Lblk = certScheduleBaseActual.Lblk := rfl
  have _hpMstk : p.Mstk = certScheduleBaseActual.Mstk := rfl
  have _hpKpin : p.Kpin = certScheduleBaseActual.Kpin := rfl
  have _hpMaux : p.Maux = certScheduleBaseActual.Maux := rfl
  have _hpMaux60 : 60 ≤ p.Maux := p.Maux_ge_60
  have hn : 0 < n := by omega
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hFloorLe : ∀ (r : StkResIdx n p.R0 M_dir m_micro D₀ M_stk), r.len.1 = 0 →
      stkResGeoFloor p.R0 M_dir m_micro D₀ M_stk r ≤ 4 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := fun r h0 => by
    unfold stkResGeoFloor; split_ifs
    · rw [h0, pow_zero, mul_one]; unfold egloScaleB
      have hDiv : (n / m_micro + 1 : ℕ) ≤ 2 * n := by
        have : n / m_micro ≤ n := Nat.div_le_self n m_micro; omega
      have hSq : (((n / m_micro + 1 : ℕ) : ℝ) ^ 2) ≤ 4 * (n : ℝ) ^ 2 := by
        have h1 : ((n / m_micro + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hDiv
        nlinarith [Nat.cast_nonneg (α := ℝ) (n / m_micro + 1)]
      rw [Nat.cast_pow]
      exact (mul_le_mul_of_nonneg_right hSq hLogPos.le).trans_eq (by ring)
    · have hp1 : r.pathLen = 1 := by unfold StkResIdx.pathLen; omega
      rw [hp1, pow_one]; nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) by positivity]
  have hCardSig : (Fintype.card (Band1StateSig p.R0) : ℝ) = (2 : ℝ) ^ D := by
    dsimp only [Band1StateSig, D]; rw [Fintype.card_fun, Fintype.card_bool]; push_cast; rfl
  constructor
  · -- Open-open `band3CollinearPairs`:
    intro v hv reg₁ reg₂ hL1 hE1 hL2 hE2
    have hSub : band3CollinearPairSet RB2 v
        (st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₁)
        (st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) ⊆
        (Finset.univ ×ˢ Finset.univ : Finset (Band1StateSig p.R0 × Band1StateSig p.R0)).biUnion fun σ =>
          band3CollinearPairSet RB2 v
            (stateLabeledOpenSet st (band3RegionResPts hn p.R0 M_dir hm D₀ reg₁) σ.1)
            (stateLabeledOpenSet st (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) σ.2) := by
      intro wz hwz
      rcases mem_filter_any.mp hwz with ⟨hProd, hRest⟩
      rcases Finset.mem_product.mp hProd with ⟨h1, h2⟩
      exact Finset.mem_biUnion.mpr ⟨(siteStateSig st wz.1, siteStateSig st wz.2), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨h1, rfl⟩,
           Finset.mem_filter.mpr ⟨h2, rfl⟩⟩, hRest⟩⟩
    have hSum : (band3CollinearPairs RB2 v
          (st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₁)
          (st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) ≤
        ∑ σ : Band1StateSig p.R0 × Band1StateSig p.R0,
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ M_stk (stkResDepth1OpenIdx hM v reg₁ reg₂ σ.1 σ.2) st := by
      simp_rw [stkResRawCount_depth1Open_eq_band3CollinearPairs hn p.R0 M_dir RB2 hR0 hm hM v reg₁ reg₂]
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hTerm : ∀ σ : Band1StateSig p.R0 × Band1StateSig p.R0,
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ M_stk (stkResDepth1OpenIdx hM v reg₁ reg₂ σ.1 σ.2) st ≤
        C_stk * (28 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₁) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂)) := fun σ => by
      let r := stkResDepth1OpenIdx (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) hM v reg₁ reg₂ σ.1 σ.2
      have hB := hStk r (fun h => by simp [r, stkResDepth1OpenIdx] at h) hv fun i hi => by
        have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2
        have hiLt : i.1 < 3 := by have := i.2; dsimp [r, stkResDepth1OpenIdx] at *; omega
        dsimp [r, stkResDepth1OpenIdx]; split_ifs with h2
        · exact ⟨hL2, hE2⟩
        · exact ⟨hL1, hE1⟩
      refine le_trans hB (mul_le_mul_of_nonneg_left ?_ hCstk)
      unfold stkResVScale
      rw [stkResGeoEnv_of_len_zero hn p.R0 M_dir RB2 hm D₀ M_stk r rfl]
      have hGeo : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) ≤ 24 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
        have h := card_stkGeoRealizationsRes_le hn3 p.R0 M_dir RB2 hRB2 hRB2Le hm D₀ M_stk r
        have hp1 : r.pathLen = 1 := rfl
        rw [hp1, pow_one] at h; linarith
      have hFl := hFloorLe r rfl
      have hPl : r.template.nonRootPlacedSlots = ∅ := by
        ext i; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hT, _⟩; unfold Band3PathTemplateRes.isPlaced at hT; simp [r, stkResDepth1OpenIdx] at hT
      have hOp : r.template.nonRootOpenSlots = ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (2 * (r.len.1 + 1) + 1))) := by
        ext i; simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        have hi : i.1 < 3 := by have := i.2; dsimp [r, stkResDepth1OpenIdx] at *; omega
        have hPlF : r.template.isPlaced i = false := by unfold Band3PathTemplateRes.isPlaced; simp [r, stkResDepth1OpenIdx]
        rw [hPlF]; constructor
        · intro ⟨_, hi0⟩; rcases (by omega : i.1 = 1 ∨ i.1 = 2) with h1 | h2
          · exact Or.inl (Fin.ext h1)
          · exact Or.inr (Fin.ext h2)
        · rintro (rfl | rfl); exact ⟨rfl, by simp⟩; exact ⟨rfl, by simp⟩
      rw [hPl, Finset.prod_empty, mul_one, hOp, Finset.prod_pair (fun h => by have := Fin.mk.inj h; omega)]
      simp only [r, stkResDepth1OpenIdx, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
      have hQ0 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₁) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂) := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have := mul_le_mul_of_nonneg_right (by linarith only [hGeo, hFl] :
        ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) + stkResGeoFloor p.R0 M_dir m_micro D₀ M_stk r ≤
        28 * ((n : ℝ) ^ 2 * Real.log (n : ℝ))) hQ0
      simpa only [← mul_assoc, r, stkResDepth1OpenIdx, stkResDepth1PlacedIdx] using this
    calc _ ≤ ∑ _σ : Band1StateSig p.R0 × Band1StateSig p.R0,
          C_stk * (28 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₁) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂)) :=
          le_trans hSum (Finset.sum_le_sum fun σ _ => hTerm σ)
      _ = (Fintype.card (Band1StateSig p.R0 × Band1StateSig p.R0) : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := by
          rw [Fintype.card_prod, Nat.cast_mul, hCardSig, ← pow_add, show D + D = 2 * D by omega]; ring
  · -- Placed-open `band3CollinearPairs`:
    intro v hv c₁ hc₁ reg₂ hL2 hE2
    have hSub : band3CollinearPairSet RB2 v
        (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁)
        (st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) ⊆
        (Finset.univ : Finset (Band1StateSig p.R0)).biUnion fun σ₂ =>
          band3CollinearPairSet RB2 v
            (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁)
            (stateLabeledOpenSet st (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) σ₂) := by
      intro wz hwz
      rcases mem_filter_any.mp hwz with ⟨hProd, hRest⟩
      rcases Finset.mem_product.mp hProd with ⟨h1, h2⟩
      exact Finset.mem_biUnion.mpr ⟨siteStateSig st wz.2, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨h1, Finset.mem_filter.mpr ⟨h2, rfl⟩⟩, hRest⟩⟩
    have hSum : (band3CollinearPairs RB2 v
          (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁)
          (st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) ≤
        ∑ σ₂ : Band1StateSig p.R0,
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ M_stk (stkResDepth1PlacedIdx hM v ⟨c₁, hc₁⟩ reg₂ σ₂) st := by
      simp_rw [stkResRawCount_depth1Placed_eq_band3CollinearPairs hn p.R0 M_dir RB2 hR0 hm hM v ⟨c₁, hc₁⟩ reg₂]
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hTerm : ∀ σ₂ : Band1StateSig p.R0,
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ M_stk (stkResDepth1PlacedIdx hM v ⟨c₁, hc₁⟩ reg₂ σ₂) st ≤
        C_stk * (28 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂)) := fun σ₂ => by
      let r := stkResDepth1PlacedIdx (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) hM v ⟨c₁, hc₁⟩ reg₂ σ₂
      have hB := hStk r (fun _ => rfl) hv fun i hi => by
        have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2
        have hOp := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have hiLt : i.1 < 3 := by have := i.2; dsimp [r, stkResDepth1PlacedIdx] at *; omega
        have hiNe1 : i.1 ≠ 1 := by
          intro h1; have hiE : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hiE] at hOp
          simp [r, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced] at hOp
        have hi2 : i.1 = 2 := by omega
        dsimp [r, stkResDepth1PlacedIdx]; rw [if_pos hi2]; exact ⟨hL2, hE2⟩
      refine le_trans hB (mul_le_mul_of_nonneg_left ?_ hCstk)
      unfold stkResVScale
      rw [stkResGeoEnv_of_len_zero hn p.R0 M_dir RB2 hm D₀ M_stk r rfl]
      have hGeo : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) ≤ 24 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
        have h := card_stkGeoRealizationsRes_le hn3 p.R0 M_dir RB2 hRB2 hRB2Le hm D₀ M_stk r
        have hp1 : r.pathLen = 1 := rfl
        rw [hp1, pow_one] at h; linarith
      have hFl := hFloorLe r rfl
      have hPl : r.template.nonRootPlacedSlots = ({⟨1, by omega⟩} : Finset (Fin (2 * (r.len.1 + 1) + 1))) := by
        ext i; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        have hi : i.1 < 3 := by have := i.2; dsimp [r, stkResDepth1PlacedIdx] at *; omega
        constructor
        · rintro ⟨hT, _⟩; by_contra h1
          have hMod : i.1 % 2 ≠ 1 := by intro hm1; exact h1 (Fin.ext (by (try dsimp only); omega))
          unfold Band3PathTemplateRes.isPlaced at hT; simp [hMod] at hT
        · rintro rfl; exact ⟨by simp [r, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced], by simp⟩
      have hOp : r.template.nonRootOpenSlots = ({⟨2, by omega⟩} : Finset (Fin (2 * (r.len.1 + 1) + 1))) := by
        ext i; simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        have hi : i.1 < 3 := by have := i.2; dsimp [r, stkResDepth1PlacedIdx] at *; omega
        constructor
        · rintro ⟨hF, hi0⟩; have hNe1 : i.1 ≠ 1 := by
            intro h1; have hiE : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hiE] at hF
            simp [r, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced] at hF
          exact Fin.ext (by (try dsimp only); omega)
        · rintro rfl; exact ⟨by simp [r, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced], by simp⟩
      rw [hPl, Finset.prod_singleton, hOp, Finset.prod_singleton]
      simp only [r, stkResDepth1PlacedIdx, ↓reduceIte]
      have hQ0 : 0 ≤ ((1 : ℝ) / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂) :=
        mul_nonneg (by positivity) (Real.exp_pos _).le
      have := mul_le_mul_of_nonneg_right (by linarith only [hGeo, hFl] :
        ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) + stkResGeoFloor p.R0 M_dir m_micro D₀ M_stk r ≤
        28 * ((n : ℝ) ^ 2 * Real.log (n : ℝ))) hQ0
      simpa only [← mul_assoc, r, stkResDepth1OpenIdx, stkResDepth1PlacedIdx] using this
    have h2Le : (2 : ℝ) ^ D ≤ (2 : ℝ) ^ (2 * D) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ ∑ _σ₂ : Band1StateSig p.R0,
          C_stk * (28 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂)) :=
          le_trans hSum (Finset.sum_le_sum fun σ₂ _ => hTerm σ₂)
      _ = (2 : ℝ) ^ D * (C_stk * (28 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCardSig]
      _ ≤ (2 : ℝ) ^ (2 * D) * (C_stk * (28 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂))) :=
          mul_le_mul_of_nonneg_right h2Le (mul_nonneg hCstk (mul_nonneg (by positivity) (Real.exp_pos _).le))
      _ = _ := by ring

end NoThreeInLine.Closure
