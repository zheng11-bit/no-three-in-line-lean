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

private lemma stkCre_first_slots {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (u : StkResIdx n R0 M_dir m_micro D₀ M_stk) (hu0 : u.len.1 = 0)
    (hMid : u.template.midPlaced ⟨0, by omega⟩ = true) :
    u.template.nonRootPlacedSlots = ({⟨1, by omega⟩} : Finset (Fin (2 * (u.len.1 + 1) + 1))) ∧
    u.template.nonRootOpenSlots = ({⟨2, by omega⟩} : Finset (Fin (2 * (u.len.1 + 1) + 1))) := by
  have hP1 : u.template.isPlaced ⟨1, by omega⟩ = true := by
    unfold Band3PathTemplateRes.isPlaced; rw [dif_pos (show 1 % 2 = 1 by decide)]
    rw [show (⟨(⟨1, by omega⟩ : Fin (2 * (u.len.1 + 1) + 1)).1 / 2, by change 1 / 2 < u.len.1 + 1; omega⟩ : Fin (u.len.1 + 1)) = ⟨0, by omega⟩ from Fin.ext (by change 1 / 2 = 0; rfl)]
    exact hMid
  have hP2 : u.template.isPlaced ⟨2, by omega⟩ = false := by
    unfold Band3PathTemplateRes.isPlaced; rw [dif_neg (show ¬ 2 % 2 = 1 by decide)]
  constructor
  · ext x; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases (by have := x.2; omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with h0 | h1 | h2
    · rw [show x = ⟨0, by omega⟩ from Fin.ext h0]; simp [hu0, Fin.ext_iff]
    · rw [show x = ⟨1, by omega⟩ from Fin.ext h1, hP1]; simp [hu0]
    · rw [show x = ⟨2, by omega⟩ from Fin.ext h2, hP2]; simp [hu0, Fin.ext_iff]
  · ext x; simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases (by have := x.2; omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with h0 | h1 | h2
    · rw [show x = ⟨0, by omega⟩ from Fin.ext h0]; simp [hu0, Fin.ext_iff]
    · rw [show x = ⟨1, by omega⟩ from Fin.ext h1, hP1]; simp [hu0, Fin.ext_iff]
    · rw [show x = ⟨2, by omega⟩ from Fin.ext h2, hP2]; simp [hu0]


/-- When the creation is in the first triple, its first slot is macro.
The endpoint can still be micro, which costs one factor of the grid size. -/
theorem stkCreate_first_le {n M_dir RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hGood : IsGoodStkIdx r) (hNotRet : ¬ stkResRetired r j st)
    (hPl0 : r.template.midPlaced ⟨0, Nat.zero_lt_succ _⟩ = true)
    (w : Fin n × Fin n) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let r₀ := stkResDepth1Prefix r
    (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀).filter fun g =>
      g ⟨2, by omega⟩ ∈ st.openSet ∧ g (midSlot (⟨0,by omega⟩ : Fin (r₀.len.val+1))) = w).card : ℝ) ≤
      64 * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ j := by
  intro p hn r₀
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hmPos : (0 : ℝ) < (m_micro : ℝ) := Nat.cast_pos.mpr hm
  have hmGe1 : (1 : ℝ) ≤ (m_micro : ℝ) := by exact_mod_cast hm
  have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLiveOp : ∀ i ∈ r.template.nonRootOpenSlots,
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∧
      j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i)) := fun i hi => by
    by_contra hBad; push Not at hBad
    exact hNotRet (Or.inr ⟨i, hi, Or.elim (Classical.em (paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)))) (fun hL => Or.inr (hBad hL)) (fun hL => Or.inl hL)⟩)
  have hScaleBGe : ((n : ℝ) / (m_micro : ℝ)) ^ 2 ≤ egloScaleB n m_micro := by
    unfold egloScaleB
    have h1 : (n : ℝ) / (m_micro : ℝ) ≤ ((n / m_micro + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hmPos]; push_cast
      have := Nat.div_add_mod n m_micro; have := Nat.mod_lt n hm
      exact_mod_cast (by nlinarith : n ≤ (n / m_micro + 1) * m_micro)
    simpa using pow_le_pow_left₀ (by positivity) h1 2
  have hOp2 : (⟨2, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∈ r.template.nonRootOpenSlots :=
    by simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, show (2 : ℕ) ≠ 0 by omega⟩; unfold Band3PathTemplateRes.isPlaced; dsimp only; rw [dif_neg (show ¬ 2 % 2 = 1 by decide)]
  have hLive2 := hLiveOp ⟨2, by omega⟩ hOp2
  have hMacro1 : (r.template.region ⟨1, by omega⟩).1.isRight = false := by
    have h := hGood.2 hPl0
    rcases hR : (r.template.region ⟨1, by omega⟩).1 with c | mc
    · rfl
    · rw [hR] at h; cases h
  -- Compare `64 * (n / (m * RB2))` (if reg2 micro) or `64 * (n / RB2)` (if reg2 macro) against `64 * (m / RB2) * G_floor(r₀) * (1 / n)`!
  have hCoeff : (if (r.template.region ⟨2, by omega⟩).1.isRight then 64 * ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) else 64 * ((n : ℝ) / (RB2 : ℝ))) ≤
      64 * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ * ((1 : ℝ) / (n : ℝ)) := by
    unfold stkResGeoFloor StkResIdx.pathLen; have hLen0 : r₀.len.1 = 0 := rfl
    by_cases hR2 : (r.template.region ⟨2, by omega⟩).1.isRight = true
    · rw [if_pos hR2, if_pos (show (r₀.template.region ⟨1, by omega⟩).1.isRight = true ∨ (r₀.template.region ⟨2, by omega⟩).1.isRight = true from Or.inr hR2), hLen0, pow_zero, mul_one]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hScaleBGe (by linarith : (0 : ℝ) ≤ Real.log (n : ℝ)))
        (show 0 ≤ 64 * ((m_micro : ℝ) / (RB2 : ℝ)) * ((1 : ℝ) / (n : ℝ)) by positivity)
      have h2 : 64 * ((m_micro : ℝ) / (RB2 : ℝ)) * ((1 : ℝ) / (n : ℝ)) * (((n : ℝ) / (m_micro : ℝ)) ^ 2 * Real.log (n : ℝ)) =
          (64 * ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ)))) * Real.log (n : ℝ) := by
        field_simp [hnPos.ne', hmPos.ne', hRB2Pos.ne'] <;> ring
      nlinarith [show 0 ≤ 64 * ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) by positivity]
    · have hNeg : ¬ ((r₀.template.region ⟨1, by omega⟩).1.isRight = true ∨ (r₀.template.region ⟨2, by omega⟩).1.isRight = true) := by
        rintro (h1 | h2)
        · exact absurd h1 (by change (r.template.region ⟨1, by omega⟩).1.isRight ≠ true; rw [hMacro1]; decide)
        · exact hR2 h2
      rw [if_neg hR2, if_neg hNeg, hLen0, zero_add, pow_one]
      have h2 : 64 * ((m_micro : ℝ) / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) =
          (64 * ((n : ℝ) / (RB2 : ℝ))) * ((m_micro : ℝ) * Real.log (n : ℝ)) := by
        field_simp [hnPos.ne', hRB2Pos.ne'] <;> ring
      rw [h2]; exact le_mul_of_one_le_right (by positivity) (by nlinarith)

  have hcount := card_stkBase_depth1_pin_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
    r₀ rfl hLive2.1 hLive2.2 w
  refine hcount.trans ?_
  rw [← ite_mul]
  have hM := mul_le_mul_of_nonneg_right hCoeff
    (show 0 ≤ concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2, by omega⟩)) from (Real.exp_pos _).le)
  have hEnv : stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ ≤
      ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀).card : ℝ) +
      stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ := by
    rw [stkResGeoEnv_of_len_zero hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ rfl]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  obtain ⟨hPlS,hOpS⟩ := stkCre_first_slots r₀ rfl hPl0
  unfold stkResVScale
  rw [hPlS,hOpS,Finset.prod_singleton,Finset.prod_singleton]
  refine hM.trans ?_
  have hs := mul_le_mul_of_nonneg_left hEnv
    (show 0 ≤ 64 * ((m_micro : ℝ) / (RB2 : ℝ)) by positivity)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (one_div_nonneg.mpr hnPos.le))
    (show 0 ≤ concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2,by omega⟩)) from (Real.exp_pos _).le)).trans_eq ?_
  rw [mul_assoc (64 * _) _ _, mul_assoc (64 * _) _ _]
  <;> rfl

end NoThreeInLine.Closure
