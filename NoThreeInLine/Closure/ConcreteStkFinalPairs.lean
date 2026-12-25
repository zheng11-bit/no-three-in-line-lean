import Mathlib.Tactic.FinCases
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

private lemma stkFinal_slots {R0 M m D : ℕ} (T : Band3PathTemplateRes R0 M m D 1) :
    T.nonRootPlacedSlots = (if T.midPlaced 0 then {1} else ∅ : Finset (Fin 3)) ∧
    T.nonRootOpenSlots = (if T.midPlaced 0 then {2} else {1,2} : Finset (Fin 3)) := by
  have hm : T.isPlaced (1 : Fin 3) = T.midPlaced 0 := T.isPlaced_midSlot (0 : Fin 1)
  have he : T.isPlaced (2 : Fin 3) = false := T.isPlaced_spineSlot (Fin.last 1)
  cases h : T.midPlaced 0 <;> constructor <;> ext i <;> fin_cases i <;>
    simp [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.nonRootOpenSlots,
      Band3PathTemplateRes.placedSlots, Band3PathTemplateRes.openSlots, hm, he, h]

lemma stkFinal_open_pair {n M_dir RB2 m D₀ N : ℕ}
    (q : certScheduleBaseActual.DEMParams) (hn : 0 < n) (hm : 0 < m)
    (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hMstk1 : 0 < certScheduleBaseActual.Mstk)
    (hCap : ∀ j ≤ N, ∀ r : StkResIdx n certScheduleBaseActual.R0 M_dir m D₀ certScheduleBaseActual.Mstk,
      r.len.1 = 0 → stkResBarrierExact q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j ≤
        320001 * stkResFV q n 1 j * stkResVScale hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j) :
    let p := certScheduleBaseActual
    ∀ (j : ℕ) (hj : j < N) (st : FullProcessState n (PaperBand1LineIdx n p.R0)),
      Disjoint st.openSet st.placed → StkTrackAt q hn M_dir RB2 m D₀ hm j st →
      ∀ (v : Fin n × Fin n), v ∈ st.openSet →
      ∀ (reg₁ reg₂ : Band3RegionRes p.R0 M_dir m D₀),
        paperRefinedCellIsLive p.R0 (band3RegionResCell reg₁) → j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg₁) →
        paperRefinedCellIsLive p.R0 (band3RegionResCell reg₂) → j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg₂) →
      ∀ σ₁ σ₂ : Band1StateSig p.R0,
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
            concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₂) := by
    intro p j hj st hDisj hTrack v hv reg₁ reg₂ hL1 hE1 hL2 hE2 σ₁ σ₂ r1

    have hGood1 : IsGoodStkIdx r1 := ⟨isMacroTailStkIdx_of_len_zero (r := r1) rfl, fun h => by simp [r1, stkResDepth1OpenIdx] at h⟩
    have hNR1 : ¬ stkResRetired r1 j st := by
      rintro (hR | ⟨i, hiOp, hBad⟩)
      · exact Finset.disjoint_left.mp hDisj hv hR
      · have hi12 : i.1 = 1 ∨ i.1 = 2 := by have hlt : i.val < 3 := i.isLt; have h0 := (Finset.mem_filter.mp hiOp).2; omega
        rcases hi12 with h1 | h2
        · have hE : r1.template.region i = reg₁ := by dsimp [r1, stkResDepth1OpenIdx]; simp [h1]
          rw [hE] at hBad; rcases hBad with hNL | hLt
          · exact hNL hL1
          · exact (not_lt_of_ge hE1) hLt
        · have hE : r1.template.region i = reg₂ := by dsimp [r1, stkResDepth1OpenIdx]; simp [h2]
          rw [hE] at hBad; rcases hBad with hNL | hLt
          · exact hNL hL2
          · exact (not_lt_of_ge hE2) hLt
    have hTr1 := hTrack r1 hGood1 hNR1
    have hBar1 := hCap j hj.le r1 rfl
    have hPlE : r1.template.nonRootPlacedSlots = ∅ := (stkFinal_slots r1.template).1
    have hOpPair : r1.template.nonRootOpenSlots = ({1, 2} : Finset (Fin 3)) := (stkFinal_slots r1.template).2
    have hNe12 : (1 : Fin 3) ≠ 2 := by decide

    have hRawEq := stkResRawCount_depth1Open_eq_band3CollinearPairs hn p.R0 M_dir RB2 hR0RB2 hm hMstk1 v reg₁ reg₂ σ₁ σ₂ st
    have hGeoEq := stkGeoRealizationsRes_depth1_card_eq hn p.R0 M_dir RB2 hR0RB2 hm r1 rfl
    have hVRefEq : stkResVRef hn M_dir RB2 hm D₀ p.Mstk r1 j =
        (band3CollinearPairs RB2 v (band3RegionResPts hn p.R0 M_dir hm D₀ reg₁) (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) *
          (band1SigProbStep M_dir n j (band3RegionResCell reg₁) σ₁ * concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₁)) *
          (band1SigProbStep M_dir n j (band3RegionResCell reg₂) σ₂ * concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₂)) := by
      unfold stkResVRef; erw [hGeoEq, hPlE, Finset.prod_empty, mul_one, hOpPair, Finset.prod_pair hNe12]
      simp [r1, stkResDepth1OpenIdx, mul_assoc] <;> ring
    have hVScEq : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r1 j =
        ((band3CollinearPairs RB2 v (band3RegionResPts hn p.R0 M_dir hm D₀ reg₁) (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) +
          stkResGeoFloor p.R0 M_dir m D₀ p.Mstk r1) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₁) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₂) := by
      unfold stkResVScale; erw [stkResGeoEnv_of_len_zero hn p.R0 M_dir RB2 hm D₀ p.Mstk r1 rfl, hGeoEq,
        hPlE, Finset.prod_empty, mul_one, hOpPair, Finset.prod_pair hNe12]
      simp [r1, stkResDepth1OpenIdx, mul_assoc] <;> ring
    erw [stkResDev_of_len_zero hn M_dir RB2 hm D₀ p.Mstk r1 rfl, hRawEq, hVRefEq] at hTr1
    rw [hVScEq] at hBar1
    exact hTr1.trans (hBar1.trans_eq (by ring))

lemma stkFinal_placed_pair {n M_dir RB2 m D₀ N : ℕ}
    (q : certScheduleBaseActual.DEMParams) (hn : 0 < n) (hm : 0 < m)
    (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hMstk1 : 0 < certScheduleBaseActual.Mstk)
    (hCap : ∀ j ≤ N, ∀ r : StkResIdx n certScheduleBaseActual.R0 M_dir m D₀ certScheduleBaseActual.Mstk,
      r.len.1 = 0 → stkResBarrierExact q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j ≤
        320001 * stkResFV q n 1 j * stkResVScale hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j) :
    let p := certScheduleBaseActual
    ∀ (j : ℕ) (hj : j < N) (st : FullProcessState n (PaperBand1LineIdx n p.R0)),
      Disjoint st.openSet st.placed → StkTrackAt q hn M_dir RB2 m D₀ hm j st →
      ∀ (v : Fin n × Fin n), v ∈ st.openSet →
      ∀ (c₁ : PaperRefinedCell p.R0) (hc₁ : c₁ ∈ paperRefinedCellFinset p.R0 M_dir)
        (reg₂ : Band3RegionRes p.R0 M_dir m D₀),
        paperRefinedCellIsLive p.R0 (band3RegionResCell reg₂) → j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg₂) →
      ∀ σ₂ : Band1StateSig p.R0,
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
            concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₂) := by
    intro p j hj st hDisj hTrack v hv c₁ hc₁ reg₂ hL2 hE2 σ₂ r1

    have hGood1 : IsGoodStkIdx r1 := ⟨isMacroTailStkIdx_of_len_zero (r := r1) rfl, fun _ => rfl⟩
    have hNR1 : ¬ stkResRetired r1 j st := by
      rintro (hR | ⟨i, hiOp, hBad⟩)
      · exact Finset.disjoint_left.mp hDisj hv hR
      · have hi2 : i.1 = 2 := by
          have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2
          have h0 := (Finset.mem_filter.mp hiOp).2
          have hLt : i.val < 3 := i.isLt
          by_contra hNe2; have hi1 : i.1 = 1 := by omega
          rw [show i = ⟨1, by omega⟩ from Fin.ext hi1] at hF
          simp [r1, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced] at hF
        have hE : r1.template.region i = reg₂ := by dsimp [r1, stkResDepth1PlacedIdx]; simp [hi2]
        rw [hE] at hBad; rcases hBad with hNL | hLt
        · exact hNL hL2
        · exact (not_lt_of_ge hE2) hLt
    have hTr1 := hTrack r1 hGood1 hNR1
    have hBar1 := hCap j hj.le r1 rfl
    have hPlS : r1.template.nonRootPlacedSlots = ({1} : Finset (Fin 3)) := (stkFinal_slots r1.template).1
    have hOpS : r1.template.nonRootOpenSlots = ({2} : Finset (Fin 3)) := (stkFinal_slots r1.template).2

    have hRawEq := stkResRawCount_depth1Placed_eq_band3CollinearPairs hn p.R0 M_dir RB2 hR0RB2 hm hMstk1 v ⟨c₁, hc₁⟩ reg₂ σ₂ st
    have hGeoEq := stkGeoRealizationsRes_depth1_card_eq hn p.R0 M_dir RB2 hR0RB2 hm r1 rfl
    have hVRefEq : stkResVRef hn M_dir RB2 hm D₀ p.Mstk r1 j =
        (concreteRhoCell n j c₁ / (n : ℝ)) *
          (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) *
          (band1SigProbStep M_dir n j (band3RegionResCell reg₂) σ₂ * concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₂)) := by
      unfold stkResVRef; erw [hGeoEq, hPlS, Finset.prod_singleton, hOpS, Finset.prod_singleton]
      simp only [r1, stkResDepth1PlacedIdx, band3RegionResPts, band3RegionPts, band3RegionResCell, band3RegionCell,
        show (1 : Fin 3).val = 1 by decide, show (2 : Fin 3).val = 2 by decide,
        if_pos (rfl : (2 : ℕ) = 2), if_neg (by decide : ¬ (1 : ℕ) = 2), if_true] <;> ring
    have hVScEq : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r1 j =
        (((band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) +
          stkResGeoFloor p.R0 M_dir m D₀ p.Mstk r1) / (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg₂) := by
      unfold stkResVScale; erw [stkResGeoEnv_of_len_zero hn p.R0 M_dir RB2 hm D₀ p.Mstk r1 rfl, hGeoEq,
        hPlS, Finset.prod_singleton, hOpS, Finset.prod_singleton]
      simp only [r1, stkResDepth1PlacedIdx, band3RegionResPts, band3RegionPts, band3RegionResCell, band3RegionCell,
        show (1 : Fin 3).val = 1 by decide, show (2 : Fin 3).val = 2 by decide,
        if_pos (rfl : (2 : ℕ) = 2), if_neg (by decide : ¬ (1 : ℕ) = 2), if_true] <;> ring
    erw [stkResDev_of_len_zero hn M_dir RB2 hm D₀ p.Mstk r1 rfl, hRawEq, hVRefEq] at hTr1
    rw [hVScEq] at hBar1
    exact hTr1.trans (hBar1.trans_eq (by ring))

lemma stkFinal_macro_scale {x u c d : ℝ} (h : x ≤ 24*u) (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hcd : 25*c ≤ d) : c * (x + u) ≤ d * u := by
  have hx : x + u ≤ 25 * u := by linarith only [h]
  exact (mul_le_mul_of_nonneg_left hx hc).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hcd hu))

end NoThreeInLine.Closure
