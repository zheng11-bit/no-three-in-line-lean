import NoThreeInLine.Closure.ConcreteStkDriftPart1
import NoThreeInLine.Closure.ConcreteStkDriftPart2
import NoThreeInLine.Closure.ConcreteStkDriftPart3
import NoThreeInLine.Closure.ConcreteStkDriftPost
import NoThreeInLine.Closure.ConcreteStkDriftJump
import NoThreeInLine.Closure.ConcreteStkDriftVariance

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen


set_option maxHeartbeats 2800000

private lemma collinear_swap_last_line_drift {n : ℕ} {a b c p : Fin n × Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hCol : Collinear (toZ a) (toZ b) (toZ c)) :
    Collinear (toZ a) (toZ b) (toZ p) ↔ Collinear (toZ a) (toZ c) (toZ p) := by
  have hCol1 : Collinear (toZ a) (toZ c) (toZ b) := (collinear_symm_123 hCol).2.1
  constructor
  · intro h1
    by_cases hpa : p = a
    · subst hpa; rw [collinear_iff_det2_eq_zero]; unfold det2; ring
    · exact collinear_trans_12 (by intro h; exact hab (toZ_injective h)) hCol h1
  · intro h2
    by_cases hpa : p = a
    · subst hpa; rw [collinear_iff_det2_eq_zero]; unfold det2; ring
    · exact collinear_trans_12 (by intro h; exact hac (toZ_injective h)) hCol1 h2

private lemma stkResValidSet_swapLastTwo_iff {n M_dir RB2 m_micro D₀ M_stk : ℕ}
    (hn : 0 < n) (hm : 0 < m_micro)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hOpen : r.template.midPlaced ⟨r.len.1, by omega⟩ = false)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) :
    f ∈ stkResValidSet hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r st ↔
      (f ∘ swapLastTwoFin r.len.1) ∈
        stkResValidSet hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk (stkResSwapLastTwo r) st := by
  let p := certScheduleBaseActual
  let r_sw := stkResSwapLastTwo r
  let sw := swapLastTwoFin r.len.1
  have hSwInv : ∀ i, sw (sw i) = i := fun i => Equiv.swap_apply_self _ _ i
  have hSw0 : sw ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    swapLastTwoFin_apply_of_lt (i := ⟨0, by omega⟩) (by dsimp; omega)
  have hSw0Iff : ∀ i, (sw i).1 = 0 ↔ i.1 = 0 := fun i => by
    constructor
    · intro h; have h1 := congrArg sw (Fin.ext h : sw i = ⟨0, by omega⟩); rw [hSwInv, hSw0] at h1; exact congrArg Fin.val h1
    · intro h; rw [show i = ⟨0, by omega⟩ from Fin.ext h, hSw0]
  have hIsPlEq : ∀ i, r_sw.template.isPlaced i = r.template.isPlaced i := fun _ => rfl
  have hIsPlSw : ∀ i, r.template.isPlaced (sw i) = r.template.isPlaced i := fun i => by
    by_cases hLt : i.1 < 2 * r.len.1 + 1
    · rw [swapLastTwoFin_apply_of_lt hLt]
    · rcases (by have := i.2; omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2
      · have hE : i = ⟨2 * r.len.1 + 1, by omega⟩ := Fin.ext h1; rw [hE, swapLastTwoFin_apply_mid]
        unfold Band3PathTemplateRes.isPlaced
        simp [show (2 * r.len.1 + 2) % 2 = 0 by omega, show (2 * r.len.1 + 1) % 2 = 1 by omega,
          show (2 * r.len.1 + 1) / 2 = r.len.1 by omega, hOpen]
      · have hE : i = ⟨2 * r.len.1 + 2, by omega⟩ := Fin.ext h2; rw [hE, swapLastTwoFin_apply_end]
        unfold Band3PathTemplateRes.isPlaced
        simp [show (2 * r.len.1 + 2) % 2 = 0 by omega, show (2 * r.len.1 + 1) % 2 = 1 by omega,
          show (2 * r.len.1 + 1) / 2 = r.len.1 by omega, hOpen]
  have hSwFixPl : ∀ i ∈ r.template.nonRootPlacedSlots, sw i = i := fun i hi => by
    have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    by_cases hLt : i.1 < 2 * r.len.1 + 1
    · exact swapLastTwoFin_apply_of_lt hLt
    · exfalso; rcases (by have := i.2; omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2
      · rw [show i = ⟨2 * r.len.1 + 1, by omega⟩ from Fin.ext h1] at hP
        unfold Band3PathTemplateRes.isPlaced at hP
        simp [show (2 * r.len.1 + 1) % 2 = 1 by omega, show (2 * r.len.1 + 1) / 2 = r.len.1 by omega, hOpen] at hP
      · rw [show i = ⟨2 * r.len.1 + 2, by omega⟩ from Fin.ext h2] at hP
        unfold Band3PathTemplateRes.isPlaced at hP
        simp [show (2 * r.len.1 + 2) % 2 = 0 by omega] at hP
  have hFwd : ∀ (r₁ : StkResIdx n p.R0 M_dir m_micro D₀ M_stk)
      (g : Fin (2 * (r₁.len.1 + 1) + 1) → Fin n × Fin n),
      g ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk (stkResSwapLastTwo r₁) →
      (g ∘ swapLastTwoFin r₁.len.1) ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r₁ := fun r₁ g hg => by
    rcases (Finset.mem_filter.mp hg).2 with ⟨hInj, hRoot, hReg, hB1, hTrip, hDist⟩
    let sw₁ := swapLastTwoFin r₁.len.1
    have hSw₁Inv : ∀ i, sw₁ (sw₁ i) = i := fun i => Equiv.swap_apply_self _ _ i
    have hSw₁0 : sw₁ (spineSlot (0 : Fin (r₁.len.1 + 2))) = spineSlot (0 : Fin (r₁.len.1 + 2)) :=
      swapLastTwoFin_apply_of_lt (by simp [spineSlot])
    have hSw₁Sp : ∀ t : Fin (r₁.len.1 + 2), t.1 ≤ r₁.len.1 → sw₁ (spineSlot t) = spineSlot t := fun t ht =>
      swapLastTwoFin_apply_of_lt (by simp [spineSlot]; omega)
    have hLastTri := hTrip ⟨r₁.len.1, Nat.lt_succ_self _⟩
    have hLastS0 : spineSlot (⟨r₁.len.1, by omega⟩ : Fin (r₁.len.1 + 1)).castSucc = ⟨2 * r₁.len.1, by omega⟩ := Fin.ext (by simp [spineSlot])
    have hLastM : midSlot (⟨r₁.len.1, by omega⟩ : Fin (r₁.len.1 + 1)) = ⟨2 * r₁.len.1 + 1, by omega⟩ := Fin.ext (by simp [midSlot])
    have hLastS1 : spineSlot (⟨r₁.len.1, by omega⟩ : Fin (r₁.len.1 + 1)).succ = ⟨2 * r₁.len.1 + 2, by omega⟩ := Fin.ext (by simp [spineSlot]; omega)
    rw [hLastS0, hLastM, hLastS1] at hLastTri
    have hNeLast1 : g ⟨2 * r₁.len.1, by omega⟩ ≠ g ⟨2 * r₁.len.1 + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val (hInj h); dsimp at this; omega
    have hNeLast2 : g ⟨2 * r₁.len.1, by omega⟩ ≠ g ⟨2 * r₁.len.1 + 2, by omega⟩ := fun h => by
      have := congrArg Fin.val (hInj h); dsimp at this; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInj.comp sw₁.injective, ?_, ?_, ?_, ?_, ?_⟩
    · change g (sw₁ (spineSlot (0 : Fin (r₁.len.1 + 2)))) = r₁.root; rw [hSw₁0]; exact hRoot
    · intro i hi0
      have hSwNe0 : (sw₁ i).1 ≠ 0 := fun h => hi0 (by
        have h1 := congrArg sw₁ (Fin.ext h : sw₁ i = ⟨0, by omega⟩)
        rw [hSw₁Inv, swapLastTwoFin_apply_of_lt (i := ⟨0, by omega⟩) (by dsimp; omega)] at h1; exact congrArg Fin.val h1)
      have hM := hReg (sw₁ i) hSwNe0
      change g (sw₁ i) ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (r₁.template.region (sw₁ (sw₁ i))) at hM
      rwa [hSw₁Inv] at hM
    · intro i j hij; exact hB1 (sw₁ i) (sw₁ j) (fun h => hij (sw₁.injective h))
    · intro j
      by_cases hjLast : j.1 = r₁.len.1
      · have hjE : j = ⟨r₁.len.1, Nat.lt_succ_self _⟩ := Fin.ext hjLast; subst hjE
        change Collinear (toZ (g (sw₁ (spineSlot _)))) (toZ (g (sw₁ (midSlot _)))) (toZ (g (sw₁ (spineSlot _)))) ∧
          RB2 < bdyLineHeight (g (sw₁ (spineSlot _)), g (sw₁ (spineSlot _)))
        rw [hLastS0, hLastM, hLastS1, swapLastTwoFin_apply_of_lt (i := ⟨2 * r₁.len.1, by omega⟩) (by dsimp; omega), swapLastTwoFin_apply_mid, swapLastTwoFin_apply_end]
        refine ⟨(collinear_symm_123 hLastTri.1).2.1, ?_⟩
        have hHt : bdyLineHeight (g ⟨2 * r₁.len.1, by omega⟩, g ⟨2 * r₁.len.1 + 1, by omega⟩) =
            bdyLineHeight (g ⟨2 * r₁.len.1, by omega⟩, g ⟨2 * r₁.len.1 + 2, by omega⟩) := by
          unfold bdyLineHeight; exact primVec_rInfVec_eq_of_collinear hNeLast1 hNeLast2 hLastTri.1
        rw [hHt]; exact hLastTri.2
      · have hjLt : j.1 < r₁.len.1 := by have := j.2; omega
        change Collinear (toZ (g (sw₁ (spineSlot j.castSucc)))) (toZ (g (sw₁ (midSlot j)))) (toZ (g (sw₁ (spineSlot j.succ)))) ∧
          RB2 < bdyLineHeight (g (sw₁ (spineSlot j.castSucc)), g (sw₁ (spineSlot j.succ)))
        rw [hSw₁Sp j.castSucc (by simp; omega), swapLastTwoFin_apply_of_lt (by simp [midSlot]; omega),
            hSw₁Sp j.succ (by simp; omega)]
        exact hTrip j
    · intro j₁ j₂ hne
      have hLineEq : ∀ (j : Fin (r₁.len.1 + 1)) (pt : Fin n × Fin n),
          Collinear (toZ (g (sw₁ (spineSlot j.castSucc)))) (toZ (g (sw₁ (spineSlot j.succ)))) (toZ pt) ↔
          Collinear (toZ (g (spineSlot j.castSucc))) (toZ (g (spineSlot j.succ))) (toZ pt) := fun j pt => by
        by_cases hj : j.1 = r₁.len.1
        · have hjE : j = ⟨r₁.len.1, Nat.lt_succ_self _⟩ := Fin.ext hj; subst hjE
          rw [hLastS0, hLastS1, swapLastTwoFin_apply_of_lt (i := ⟨2 * r₁.len.1, by omega⟩) (by dsimp; omega), swapLastTwoFin_apply_end]
          exact collinear_swap_last_line_drift hNeLast1 hNeLast2 hLastTri.1
        · rw [hSw₁Sp j.castSucc (by have := j.2; simp; omega), hSw₁Sp j.succ (by have := j.2; simp; omega)]
      change ¬ Collinear (toZ (g (sw₁ (spineSlot j₁.castSucc)))) (toZ (g (sw₁ (spineSlot j₁.succ)))) (toZ (g (sw₁ (spineSlot j₂.castSucc)))) ∨
        ¬ Collinear (toZ (g (sw₁ (spineSlot j₁.castSucc)))) (toZ (g (sw₁ (spineSlot j₁.succ)))) (toZ (g (sw₁ (spineSlot j₂.succ))))
      rw [hLineEq j₁, hLineEq j₁]
      by_cases hj2 : j₂.1 = r₁.len.1
      · have hj2E : j₂ = ⟨r₁.len.1, Nat.lt_succ_self _⟩ := Fin.ext hj2; subst hj2E
        rw [hLastS0, hLastS1, swapLastTwoFin_apply_of_lt (i := ⟨2 * r₁.len.1, by omega⟩) (by dsimp; omega), swapLastTwoFin_apply_end]
        have hD := hDist j₁ ⟨r₁.len.1, Nat.lt_succ_self _⟩ hne
        rw [hLastS0, hLastS1] at hD
        rcases hD with hC0 | hC2
        · exact Or.inl hC0
        · by_cases hC0' : Collinear (toZ (g (spineSlot j₁.castSucc))) (toZ (g (spineSlot j₁.succ))) (toZ (g ⟨2 * r₁.len.1, by omega⟩))
          · right; intro hC1; apply hC2
            have hNeJ1 : g (spineSlot j₁.castSucc) ≠ g (spineSlot j₁.succ) := fun h => by
              have := congrArg Fin.val (hInj h); simp [spineSlot] at this
            have hUV : toZ (g ⟨2 * r₁.len.1, by omega⟩) ≠ toZ (g ⟨2 * r₁.len.1 + 1, by omega⟩) :=
              fun h => hNeLast1 (toZ_injective h)
            have hUVa : Collinear (toZ (g ⟨2 * r₁.len.1, by omega⟩)) (toZ (g ⟨2 * r₁.len.1 + 1, by omega⟩)) (toZ (g (spineSlot j₁.castSucc))) :=
              (collinear_symm_123 (collinear_trans_12 (fun h => hNeJ1 (toZ_injective h)) hC0' hC1)).2.2.2.1
            have hUVb : Collinear (toZ (g ⟨2 * r₁.len.1, by omega⟩)) (toZ (g ⟨2 * r₁.len.1 + 1, by omega⟩)) (toZ (g (spineSlot j₁.succ))) :=
              (collinear_symm_123 (collinear_trans_12 (fun h => hNeJ1 (toZ_injective h.symm))
                (collinear_symm_123 hC0').1 (collinear_symm_123 hC1).1)).2.2.2.1
            by_cases hUA : toZ (g ⟨2 * r₁.len.1, by omega⟩) = toZ (g (spineSlot j₁.castSucc))
            · rw [← hUA]; exact collinear_trans_12 hUV hUVb hLastTri.1
            · exact collinear_trans_12 (Ne.symm hUA)
                (collinear_symm_123 (collinear_trans_12 hUV hUVa hUVb)).1
                (collinear_symm_123 (collinear_trans_12 hUV hUVa hLastTri.1)).1
          · exact Or.inl hC0'
      · rw [hSw₁Sp j₂.castSucc (by have := j₂.2; simp; omega), hSw₁Sp j₂.succ (by have := j₂.2; simp; omega)]
        exact hDist j₁ j₂ hne
  have hGeoInv : stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk (stkResSwapLastTwo r_sw) =
      stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r := by
    unfold stkGeoRealizationsRes; congr 1; funext g; unfold IsStkGeoPathRes
    have hRegInv : (stkResSwapLastTwo r_sw).template.region = r.template.region := by
      funext i; exact congrArg r.template.region (hSwInv i)
    rw [hRegInv]
  have hCompInv : (f ∘ sw) ∘ sw = f := by funext i; exact congrArg f (hSwInv i)
  unfold stkResValidSet; simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hGeo, hPl, hOp⟩
    refine ⟨hFwd r_sw f (hGeoInv.symm ▸ hGeo), fun i hi0 hP => ?_, fun i hi0 hO => ?_⟩
    · have hFix : sw i = i := hSwFixPl i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, hi0⟩)
      change f (sw i) ∈ st.placed; rw [hFix]; exact hPl i hi0 hP
    · have hSw0' : (sw i).1 ≠ 0 := fun h => hi0 ((hSw0Iff i).mp h)
      have hO' : r.template.isPlaced (sw i) = false := by rw [hIsPlSw]; exact hO
      exact hOp (sw i) hSw0' hO'
  · rintro ⟨hGeo, hPl, hOp⟩
    refine ⟨hCompInv ▸ hFwd r (f ∘ sw) hGeo, fun i hi0 hP => ?_, fun i hi0 hO => ?_⟩
    · have hFix : sw i = i := hSwFixPl i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, hi0⟩)
      have h1 := hPl i hi0 hP; change f (sw i) ∈ st.placed at h1; rwa [hFix] at h1
    · have hSw0' : (sw i).1 ≠ 0 := fun h => hi0 ((hSw0Iff i).mp h)
      have hO' : r_sw.template.isPlaced (sw i) = false := by rw [hIsPlEq, hIsPlSw]; exact hO
      rcases hOp (sw i) hSw0' hO' with ⟨h1, h2⟩
      change f (sw (sw i)) ∈ st.openSet at h1; rw [hSwInv] at h1
      change siteStateSig st (f (sw (sw i))) = r.template.sig (sw (sw i)) at h2; rw [hSwInv] at h2
      exact ⟨h1, h2⟩

/-- **MASTER OUTER-LEAF (`r.pathLen = p.Mstk`) LEMMA 6.6 BAND-3 RESIDUAL BOUND (`stkResDev_outer_leaf_b3Res_le`)**:
    Applies `stkRes_lastSlot_b3Res_outer_le` to `Fin.last _` AND (when `midPlaced last = false`) to
    `stkResSwapLastTwo r` via `stkResSwapLastTwo_props`, yielding
    `|∑ f ∈ Valid(r, st), ∑ i ∈ stkTailOpenSlots r, Δ_B3(f i)| ≤ (1 / 16) * p.c0 * (ln n / n) * stkResBarrierExact q r j`! -/
theorem stkResDev_outer_leaf_b3Res_le
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    {D₀ N_arith : ℕ} (hD₀ : 0 < D₀)
    {ε_arith C_stk1 C_stk_all : ℝ}
    (hε0 : 0 ≤ ε_arith) (hεLe : ε_arith ≤ stkOuterEpsArithMax q M_dir)
    (hCstk1 : 0 ≤ C_stk1) (hCstkAll : 0 ≤ C_stk_all)
    (hP18All : ∀ n ≥ N_arith,
      ∀ (c_v : Fin 17 → PaperRefinedCell certScheduleBaseActual.R0)
        (c_m : Fin 18 → PaperRefinedCell certScheduleBaseActual.R0),
        (∀ j, c_v j ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir) →
        (∀ j, c_m j ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir) →
      ∀ (x z z' : Fin n × Fin n), x ≠ z → x ≠ z' →
        (D₀ : ℤ) ∣ (z.1.1 : ℤ) - (z'.1.1 : ℤ) → (D₀ : ℤ) ∣ (z.2.1 : ℤ) - (z'.2.1 : ℤ) →
        |(((z.1.1 : ℤ) - (z'.1.1 : ℤ) : ℤ) : ℝ)| ≤ 4 * (n : ℝ) ^ (1 - certScheduleBaseActual.eta1 / 3) →
        |(((z.2.1 : ℤ) - (z'.2.1 : ℤ) : ℤ) : ℝ)| ≤ 4 * (n : ℝ) ^ (1 - certScheduleBaseActual.eta1 / 3) →
      |stripPolyPathCount certScheduleBaseActual.R0 ((n : ℝ) ^ certScheduleBaseActual.eta1)
          (fun j => paperRefinedStripPoly certScheduleBaseActual.R0 M_dir hM (c_v j))
          (fun j => paperRefinedStripPoly certScheduleBaseActual.R0 M_dir hM (c_m j)) x z -
        stripPolyPathCount certScheduleBaseActual.R0 ((n : ℝ) ^ certScheduleBaseActual.eta1)
          (fun j => paperRefinedStripPoly certScheduleBaseActual.R0 M_dir hM (c_v j))
          (fun j => paperRefinedStripPoly certScheduleBaseActual.R0 M_dir hM (c_m j)) x z'| ≤
        ε_arith * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 18 / ((n : ℝ) ^ 2)) :
    let p := certScheduleBaseActual
    ∃ N_outer : ℕ, 100 ≤ N_outer ∧ ∀ n ≥ N_outer, ∀ (hn : 0 < n) (RB2 R_bdy m_micro j : ℕ)
      (hRB2Eq : RB2 = Nat.floor ((n : ℝ) ^ p.eta1))
      (hR0RB2 : p.R0 ≤ RB2) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
      (hm : 0 < m_micro) (hmEq : m_micro = egloMicroGridM p n)
      (hmLeN : m_micro ≤ n) (hmRB2LeN : m_micro * RB2 ≤ n)
      (hRB2Ratio : (n : ℝ) / (RB2 : ℝ) ≤ ((n / m_micro + 1 : ℕ) : ℝ))
      (hScaleRatio : egloScaleB n m_micro ≤ 2 * (((n / m_micro) ^ 2 : ℕ) : ℝ))
      (hMicroRB2Eps : ((m_micro : ℝ) ^ 2) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))
      (hRB2Eps : (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0))
      (hj : j < Nat.floor (certMass * (n : ℝ)))
      (hCover : ∀ u : Fin n × Fin n, paperRefinedCellOfPt hn p.R0 M_dir u ∈ paperRefinedCellFinset p.R0 M_dir)
      (hAreaAcc : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
        (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
        0 < polyArea p.R0 M_dir c ∧
        |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) - 1| ≤
          certAreaErrConst M_dir / (n : ℝ))
      (hScaleSum : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, 0 < polyArea p.R0 M_dir c →
        let nonEmptySq := (Finset.univ : Finset (Fin m_micro × Fin m_micro)).filter fun ij =>
          (microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
        (nonEmptySq.card : ℝ) * egloScaleB n m_micro ≤ 3 * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ))
      (hQSlLo : ∀ t ≤ Nat.floor (certMass * (n : ℝ)), ∀ c : PaperRefinedCell p.R0,
        paperRefinedCellIsLive p.R0 c → t ≤ paperRefinedCellExitTick n p.R0 c →
        (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 t c)
      (hMomMicro : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
      (hMomBdy : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
      (pref : Fin (j + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let st := pref (Fin.last j)
      FullBand1Invariant spec st →
      StateInvariant j st.toProcessState →
      Disjoint st.openSet st.placed →
      (∀ t : Fin (j + 1), ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩ (restrictPref pref (Nat.le_of_lt_succ t.2))) →
      (∀ t : Fin (j + 1), ¬ ruleGloEgloQHat p hn M_dir RB2 D₀ (egloCQ p q n) ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩ (restrictPref pref (Nat.le_of_lt_succ t.2))) →
      ¬ ruleGloEgloS p hn M_dir RB2 (egloCS p q n) ⟨j, Nat.lt_succ_of_le hj.le⟩ pref →
      ¬ ruleGloEgloSHat p hn M_dir RB2 D₀ (egloCS p q n) ⟨j, Nat.lt_succ_of_le hj.le⟩ pref →
      HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm j st →
      StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 j st →
      PreExtBoundAt hn M_dir RB2 j st →
      StkTrackAt q hn M_dir RB2 m_micro D₀ hm j st →
      ConTrackAt q hn M_dir RB2 R_bdy m_micro D₀ (p.Mstk - 1) hm true j st →
      ∀ (r : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk) (hMax : r.len.1 + 1 = p.Mstk),
        IsGoodStkIdx r → ¬ stkResRetired r j st →
        (∀ r' : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk, IsGoodStkIdx r' → ¬ stkResRetired r' j st →
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r' st ≤
            C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j) →
        |∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
          ∑ i ∈ stkTailOpenSlots r,
            (band3DelProb spec j st (f i) -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f i) * (Real.log (n : ℝ) / (n : ℝ)))| ≤
          (1 / 16 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) *
            stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j := by
  intro p
  obtain ⟨N_outer, hN100, hLast⟩ := stkRes_lastSlot_b3Res_outer_le q hQD hM hDiv80k hMSize hD₀ hε0 hεLe hCstk1 hCstkAll hP18All
  refine ⟨N_outer, hN100, fun n hnGe hn => ?_⟩
  intro RB2 R_bdy m_micro j hRB2Eq hR0RB2 hRB2 hRB2LeR hRLeN hm hmEq hmLeN hmRB2LeN hRB2Ratio hScaleRatio hMicroRB2Eps hRB2Eps hj
    hCover hAreaAcc hScaleSum hQSlLo hMomMicro hMomBdy pref spec st hInv1 hInvSt hDisj hNotQAll hNotQHatAll hNotS hNotSHat hHS hStk1 hPreExt hStkTrack hConTrack
    r hMax hGood hNotRet hStkAll
  let Δ_B3 : Fin n × Fin n → ℝ := fun z =>
    band3DelProb spec j st z -
      concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j z * (Real.log (n : ℝ) / (n : ℝ))
  have hR0Good : IsGoodStkIdx (stkResDepth1Prefix r) :=
    ⟨isMacroTailStkIdx_of_len_zero rfl, fun hM0 => hGood.2 hM0⟩
  have hR0NR : ¬ stkResRetired (stkResDepth1Prefix r) j st := fun hRet => hNotRet (by
    rcases hRet with h1 | ⟨i, hi, hBad⟩
    · exact Or.inl h1
    · refine Or.inr ⟨⟨i.1, by have hi3 : i.val < 3 := i.isLt; omega⟩, ?_, hBad⟩
      rcases Finset.mem_filter.mp hi with ⟨hiO, hi0⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi0⟩
      have hO := (Finset.mem_filter.mp hiO).2
      exact (stkCre_isPlaced r i).symm.trans hO)
  have hBEnd := hLast n hnGe hn RB2 R_bdy m_micro j hRB2Eq hR0RB2 hRB2 hRB2LeR hRLeN hm hmEq hmLeN hmRB2LeN hRB2Ratio hScaleRatio hMicroRB2Eps hRB2Eps hj
    hCover hAreaAcc hScaleSum hQSlLo hMomMicro hMomBdy pref hInv1 hInvSt hDisj hNotQAll hNotQHatAll hNotS hNotSHat hHS hStk1 hPreExt hStkTrack hConTrack
    r hMax hGood hNotRet (hStkAll _ hR0Good hR0NR)
  have hBarNN : 0 ≤ (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j :=
    le_trans (abs_nonneg _) hBEnd
  let endSlot : Fin (2 * (r.len.val+1) + 1) := Fin.last (2 * (r.len.val+1))
  let midS : Fin (2 * (r.len.val+1) + 1) := midSlot (m := r.len.val + 1) ⟨r.len.1, by omega⟩
  cases hPlLast : r.template.midPlaced ⟨r.len.1, by omega⟩ with
  | true =>
    have hTailEq : stkTailOpenSlots r = {endSlot} := by
      ext i; simp only [stkTailOpenSlots, Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hOp, _⟩, hGe⟩
        rcases (by have := i.2; omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2
        · exfalso; unfold Band3PathTemplateRes.isPlaced at hOp
          rw [dif_pos (by omega : i.1 % 2 = 1)] at hOp
          rw [show (⟨i.1 / 2, by have := i.2; omega⟩ : Fin (r.len.val + 1)) =
            ⟨r.len.1, by omega⟩ from Fin.ext (by dsimp; omega), hPlLast] at hOp; cases hOp
        · exact Fin.ext (by dsimp [endSlot]; omega)
      · rintro rfl; exact ⟨⟨by unfold Band3PathTemplateRes.isPlaced; simp [endSlot],
          by simp [endSlot]⟩, by simp [endSlot]⟩
    simp_rw [hTailEq, Finset.sum_singleton]; exact le_trans hBEnd (by linarith only [hBarNN])
  | false =>
    have hTailEq : stkTailOpenSlots r = {midS, endSlot} := by
      ext i; simp only [stkTailOpenSlots, Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hGe⟩
        rcases (by have := i.2; omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2
        · exact Or.inl (Fin.ext (by dsimp [midS, midSlot]; exact h1))
        · exact Or.inr (Fin.ext (by dsimp [endSlot]; omega))
      · rintro (rfl | rfl)
        · refine ⟨⟨by unfold Band3PathTemplateRes.isPlaced; simp [midS, midSlot, show (2 * r.len.1 + 1) % 2 = 1 by omega, show (2 * r.len.1 + 1) / 2 = r.len.1 by omega, hPlLast], by simp [midS, midSlot]⟩, by simp [midS, midSlot]⟩
        · refine ⟨⟨by unfold Band3PathTemplateRes.isPlaced; simp [endSlot], by simp [endSlot]⟩, by simp [endSlot]⟩
    have hNeME : midS ≠ endSlot := fun h => by have := congrArg Fin.val h; dsimp [midS, midSlot, endSlot] at this; omega
    simp_rw [hTailEq, Finset.sum_pair hNeME, Finset.sum_add_distrib]
    let rSw := stkResSwapLastTwo r
    have hSwProps := stkResSwapLastTwo_props q hn M_dir RB2 hm D₀ p.Mstk r hPlLast j st
    have hSwGood : IsGoodStkIdx rSw := stkResSwapLastTwo_isGood hPlLast hGood
    have hSwNR : ¬ stkResRetired rSw j st := by rwa [hSwProps.1]
    have hR0SwGood : IsGoodStkIdx (stkResDepth1Prefix rSw) :=
      ⟨isMacroTailStkIdx_of_len_zero rfl, fun hM0 => hSwGood.2 hM0⟩
    have hR0SwNR : ¬ stkResRetired (stkResDepth1Prefix rSw) j st := fun hRet => hSwNR (by
      rcases hRet with h1 | ⟨i, hi, hBad⟩
      · exact Or.inl h1
      · refine Or.inr ⟨⟨i.1, by have hi3 : i.val < 3 := i.isLt; omega⟩, ?_, hBad⟩
        rcases Finset.mem_filter.mp hi with ⟨hiO, hi0⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi0⟩
        have hO := (Finset.mem_filter.mp hiO).2
        exact (stkCre_isPlaced rSw i).symm.trans hO)
    have hBMidSw := hLast n hnGe hn RB2 R_bdy m_micro j hRB2Eq hR0RB2 hRB2 hRB2LeR hRLeN hm hmEq hmLeN hmRB2LeN hRB2Ratio hScaleRatio hMicroRB2Eps hRB2Eps hj
      hCover hAreaAcc hScaleSum hQSlLo hMomMicro hMomBdy pref hInv1 hInvSt hDisj hNotQAll hNotQHatAll hNotS hNotSHat hHS hStk1 hPreExt hStkTrack hConTrack
      rSw hMax hSwGood hSwNR (hStkAll _ hR0SwGood hR0SwNR)
    have hSumSw : (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, Δ_B3 (f midS)) =
        ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk rSw st, Δ_B3 (f (Fin.last (2 * rSw.pathLen))) := by
      have hSwInv : ∀ i, swapLastTwoFin r.len.1 (swapLastTwoFin r.len.1 i) = i := fun i => Equiv.swap_apply_self _ _ i
      refine Finset.sum_bij (fun f _ => f ∘ swapLastTwoFin r.len.1) ?_ ?_ ?_ ?_
      · intro f hf; exact (stkResValidSet_swapLastTwo_iff hn hm r hPlLast st f).mp hf
      · intro f₁ _ f₂ _ hEq; funext i
        have := congrFun hEq (swapLastTwoFin r.len.1 i)
        simpa [Function.comp, hSwInv] using this
      · intro g hg; refine ⟨g ∘ swapLastTwoFin r.len.1, ?_, ?_⟩
        · exact (stkResValidSet_swapLastTwo_iff hn hm r hPlLast st (g ∘ swapLastTwoFin r.len.1)).mpr (by
            have hId : (g ∘ swapLastTwoFin r.len.1) ∘ swapLastTwoFin r.len.1 = g := by funext i; exact congrArg g (hSwInv i)
            rwa [hId])
        · funext i; exact congrArg g (hSwInv i)
      · intro f _; dsimp only [Function.comp, rSw, stkResSwapLastTwo, StkResIdx.pathLen, midS, midSlot]
        rw [show Fin.last (2 * (r.len.1 + 1)) = ⟨2 * r.len.1 + 2, by omega⟩ from Fin.ext (by simp; omega)]
        rw [swapLastTwoFin_apply_end]
    rw [hSwProps.2.2.2.2.2.2.1] at hBMidSw
    rw [← hSumSw] at hBMidSw
    change |∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, Δ_B3 (f endSlot)| ≤ _ at hBEnd
    exact le_trans (abs_add_le _ _) (by linarith only [hBEnd, hBMidSw])


end NoThreeInLine.Closure
