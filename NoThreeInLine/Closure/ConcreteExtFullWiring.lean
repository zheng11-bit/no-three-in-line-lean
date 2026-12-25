import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Geometry.ConeAndFourCycle
import NoThreeInLine.Closure.ConcreteGloFullWiring

/-!
# Concrete `I_ext` Full Pairwise-Overlap, Retained Mixed Packing & Geometric Weight-Sum Wiring (`ConcreteExtFullWiring`)

Discharges the concrete pairwise Band-3 overlap, all-open single-coin-faithful retained mixed
placed+open packing tail, and `Geometry.ConeAndFourCycle` weight-sum obligations for **Theorem 3.9
(`I_ext`)** directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`
(ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Exact Band-3 Height Cutoff & Pairwise `band3KillerSet` Intersection Cap**:
   - `exists_paperBand1Dir_parallel_of_rInf_le`: every primitive `e` with `rInfVec e ≤ R0` is
     parallel to a canonical `d : PaperBand1DirIdx R0`;
   - `band3KillerSet_rInf_gt_RB2`: under `FullBand1Invariant` + `StateInvariant`, every `w ≠ v`
     in `band3KillerSet (concretePaperSpecFull ...) st v` satisfies `RB2 < rInfVec (primVec (w - v))`
     and has a collinear placed witness `p ∈ st.placed`;
   - `fourCycleMidpoints`: exact Band-3 off-line 4-cycle midpoint set between `u` and `v`;
   - `card_band3KillerSet_inter_le` & `realHitProb_band3KillerSet_inter_le`: proves
     ```
       |band3KillerSet u ∩ band3KillerSet v| ≤ 2 + 2 n / RB2 + |fourCycleMidpoints RB2 S V u v|
     ```
     and divides by `Q_min` to bound `realHitProb (band3KillerSet u ∩ band3KillerSet v)`!
2. **All-Open Single-Coin-Faithful Retained Mixed Placed+Open Packing Tail**:
   - `pSubLive` & `fullThreeBandKernel_oneStep_survive_le_exp_retained_allOpen`: drops `hLive`
     completely (works for EVERY `A ⊆ st.openSet` by setting `pSubLive = 0` outside `spec.livePts j`,
     still strictly `≤ pThinOfState` without ever splitting the single `pThin` coin!);
   - `fullThreeBandKernel_placed_and_open_retained_prob_le`: integrates ALL pre-placement survival
     factors `exp(-∑_{i < j} h_lo i z)` directly inside each placed vertex's time sum while using
     ONLY `band3DelProb + pSubLive` and ONLY Band-3 pairwise overlaps!
   - `concretePaperSpecFull_mixed_packing_tail_of_fourCycle`: completely discharges `hPairHi`
     on `concretePaperSpecFull` from ONLY `Q_min` and `M_4cyc`!
3. **Concrete `I_ext` Family Weight-Sum Bounds from `Geometry.ConeAndFourCycle`**:
   - `concrete_fourCycle_weightSum_le` (from `Geometry.lem_four_cycle`);
   - `concrete_threeStar_weightSum_le` (from `Geometry.lem_three_star`);
   - `concrete_cone_low_weightSum_le` & `concrete_cone_high_weightSum_le` (from `Geometry.lem_cone_low_intersect`
     & `Geometry.lem_cone_sum`)!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Process NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace
open NoThreeInLine.Continuum NoThreeInLine.Geometry

/-! ### 1. Exact Band-3 Height Cutoff & Pairwise `band3KillerSet` Intersection Bound -/

/-- Every primitive lattice vector `e` with `rInfVec e ≤ R0` is parallel (`det2 d e = 0`) to a
    canonical Band-1 direction `d : PaperBand1DirIdx R0`! -/
lemma exists_paperBand1Dir_parallel_of_rInf_le {R0 : ℕ} {e : ℤ × ℤ}
    (he : IsPrimitiveVec e) (hR : rInfVec e ≤ R0) :
    ∃ d : PaperBand1DirIdx R0, det2 d.1 e = 0 := by
  have hrPos : 1 ≤ rInfVec e := by
    unfold IsPrimitiveVec at he; unfold rInfVec
    by_contra h0
    have h1 : e.1.natAbs = 0 := by omega
    have h2 : e.2.natAbs = 0 := by omega
    rw [h1, h2] at he; simp at he
  have hR0_1 : 1 ≤ R0 := le_trans hrPos hR
  have hMemBox : ∀ d : ℤ × ℤ, rInfVec d ≤ R0 →
      d ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ) ×ˢ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ) := by
    intro d hd
    unfold rInfVec at hd
    have h1 : d.1.natAbs ≤ R0 := le_trans (le_max_left _ _) hd
    have h2 : d.2.natAbs ≤ R0 := le_trans (le_max_right _ _) hd
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  by_cases he2 : e.2 = 0
  · have hdMem : (1, 0) ∈ paperBand1DirFinset R0 := by
      unfold paperBand1DirFinset
      refine Finset.mem_filter.mpr ⟨hMemBox (1, 0) (by unfold rInfVec; simpa using hR0_1), ?_⟩
      exact Or.inl ⟨hR0_1, Or.inl rfl⟩
    exact ⟨⟨(1, 0), hdMem⟩, by unfold det2; simp [he2]⟩
  · by_cases he1 : e.1 = 0
    · have hdMem : (0, 1) ∈ paperBand1DirFinset R0 := by
        unfold paperBand1DirFinset
        refine Finset.mem_filter.mpr ⟨hMemBox (0, 1) (by unfold rInfVec; simpa using hR0_1), ?_⟩
        exact Or.inl ⟨hR0_1, Or.inr rfl⟩
      exact ⟨⟨(0, 1), hdMem⟩, by unfold det2; simp [he1]⟩
    · by_cases hPos : 0 < e.2
      · have hdMem : e ∈ paperBand1DirFinset R0 := by
          unfold paperBand1DirFinset
          exact Finset.mem_filter.mpr ⟨hMemBox e hR, Or.inr ⟨he, hrPos, hR, hPos, he1⟩⟩
        exact ⟨⟨e, hdMem⟩, by unfold det2; ring⟩
      · let d : ℤ × ℤ := (-e.1, -e.2)
        have hdPrim : IsPrimitiveVec d := by
          unfold IsPrimitiveVec; dsimp only [d]; simpa [IsPrimitiveVec] using he
        have hdInf : rInfVec d = rInfVec e := by unfold rInfVec d; simp
        have hdMem : d ∈ paperBand1DirFinset R0 := by
          unfold paperBand1DirFinset
          refine Finset.mem_filter.mpr ⟨hMemBox d (hdInf ▸ hR), ?_⟩
          exact Or.inr ⟨hdPrim, hdInf ▸ hrPos, hdInf ▸ hR, by dsimp only [d]; omega, by dsimp only [d]; omega⟩
        exact ⟨⟨d, hdMem⟩, by unfold det2 d; dsimp only; ring⟩

/-- **POLYMORPHIC BAND-3 HEIGHT CUTOFF**:
    For ANY `ThreeBandSpec` whose `linePts` is `latticeLinePts` and `isBand2Triple` is
    `isLatticeBand2Triple R0 RB2` (avoiding kernel unfolding of `certStageGrid`!), under
    `FullBand1Invariant` and `StateInvariant`, every `w ≠ v` in `band3KillerSet spec st v`
    has a collinear placed witness `p ∈ st.placed` AND strictly satisfies
    `RB2 < rInfVec (primVec (w - v))`! -/
private lemma mem_band3KillerSet_iff {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx) (v w : Fin n × Fin n) :
    w ∈ band3KillerSet spec st v ↔
      w ∈ st.openSet ∧
      v ∈ geometricBlocked st.placed w ∧
      w ∉ band2KillerSet spec st v ∧
      ∀ l ∈ band1CloseSet spec st v, w ∉ spec.linePts l :=
  Finset.mem_filter

theorem band3KillerSet_rInf_gt_RB2_gen
    {n k R0 RB2 : ℕ} {C : Type*}
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLine : ∀ l : PaperBand1LineIdx n R0, spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept)
    (hB2 : spec.isBand2Triple = isLatticeBand2Triple R0 RB2)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant spec st)
    (hInvSt : StateInvariant k st.toProcessState)
    {v w : Fin n × Fin n} (hv : v ∈ st.openSet)
    (hw : w ∈ band3KillerSet spec st v)
    (hwv : w ≠ v) :
    ∃ p ∈ st.placed,
      p ≠ w ∧ p ≠ v ∧ Collinear (Process.toZ p) (Process.toZ w) (Process.toZ v) ∧
      RB2 < rInfVec (primVec ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ))) := by
  rcases (mem_band3KillerSet_iff spec st v w).mp hw with ⟨hwOpen, hGeo, hNotB2, hNotB1⟩
  rcases (Finset.mem_filter.mp hGeo).2 with hEqVW | ⟨p, hpPl, hCol⟩
  · exact absurd hEqVW.symm hwv
  · have hpw : p ≠ w := fun h => Finset.disjoint_left.mp hInvSt.2.1 hwOpen (h ▸ hpPl)
    have hpv : p ≠ v := fun h => Finset.disjoint_left.mp hInvSt.2.1 hv (h ▸ hpPl)
    have hu1 : ((w.1 : ℤ) - (p.1 : ℤ), (w.2 : ℤ) - (p.2 : ℤ)) ≠ (0, 0) := by
      intro h0; apply hpw
      have h1 : (w.1 : ℤ) = (p.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
      have h2 : (w.2 : ℤ) = (p.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
      exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
    have hu2 : ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := by
      intro h0; apply hwv
      have h1 : (w.1 : ℤ) = (v.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
      have h2 : (w.2 : ℤ) = (v.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
      exact Prod.ext (Fin.ext (by exact_mod_cast h1)) (Fin.ext (by exact_mod_cast h2))
    have hDet12 : det2 ((w.1 : ℤ) - (p.1 : ℤ), (w.2 : ℤ) - (p.2 : ℤ))
        ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) = 0 := by
      have hc := (collinear_iff_det2_eq_zero _ _ _).mp hCol
      unfold det2 at hc ⊢; unfold Process.toZ at hc; dsimp only at hc ⊢; linarith
    have hEqR : rInfVec (primVec ((w.1 : ℤ) - (p.1 : ℤ), (w.2 : ℤ) - (p.2 : ℤ))) =
        rInfVec (primVec ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ))) :=
      primVec_rInf_eq_of_det2_zero hu1 hu2 hDet12
    have hGtR0 : R0 < rInfVec (primVec ((w.1 : ℤ) - (p.1 : ℤ), (w.2 : ℤ) - (p.2 : ℤ))) := by
      by_contra hLeR0; push Not at hLeR0
      let e := primVec ((w.1 : ℤ) - (p.1 : ℤ), (w.2 : ℤ) - (p.2 : ℤ))
      rcases exists_paperBand1Dir_parallel_of_rInf_le (isPrimitiveVec_primVec hu1) hLeR0 with ⟨d, hdDet⟩
      let l : PaperBand1LineIdx n R0 := band1LineOfPtDir d v
      have hvL : v ∈ spec.linePts l := by
        rw [hLine l]; exact mem_latticeLinePts_band1LineOfPtDir d v
      have hDetWV : det2 d.1 ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) = 0 := by
        have hDetDE2 : det2 d.1 (primVec ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ))) = 0 := by
          have hePrim := isPrimitiveVec_primVec hu1
          have hDetWP : det2 e ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) = 0 := by
            have hM := mul_primVec_eq ((w.1 : ℤ) - (p.1 : ℤ), (w.2 : ℤ) - (p.2 : ℤ))
            have h1 := hDet12
            rw [← hM, det2_smul_left] at h1
            have hg : ((gcdVec ((w.1 : ℤ) - (p.1 : ℤ), (w.2 : ℤ) - (p.2 : ℤ)) : ℕ) : ℤ) ≠ 0 := by
              exact_mod_cast (gcdVec_pos_of_ne_zero hu1).ne'
            exact (mul_eq_zero.mp h1).resolve_left hg
          have hParam1 := primitive_det_zero_int_line_param hePrim
            (by unfold det2 at hdDet ⊢; linarith : det2 e d.1 = 0)
          have hParam2 := primitive_det_zero_int_line_param hePrim hDetWP
          have hMul2 := mul_primVec_eq ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ))
          have hDetScaled : det2 d.1 ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) = 0 := by
            rw [← hParam1, ← hParam2]; unfold det2; dsimp only; ring
          rw [← hMul2, det2_smul_right] at hDetScaled
          have hg2 : ((gcdVec ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) : ℕ) : ℤ) ≠ 0 := by
            exact_mod_cast (gcdVec_pos_of_ne_zero hu2).ne'
          exact (mul_eq_zero.mp hDetScaled).resolve_left hg2
        rw [← mul_primVec_eq ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)), det2_smul_right,
            hDetDE2, mul_zero]
      have hDetPV : det2 d.1 ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ)) = 0 := by
        have hDetWP : det2 d.1 ((w.1 : ℤ) - (p.1 : ℤ), (w.2 : ℤ) - (p.2 : ℤ)) = 0 := by
          rw [← mul_primVec_eq ((w.1 : ℤ) - (p.1 : ℤ), (w.2 : ℤ) - (p.2 : ℤ)), det2_smul_right,
              hdDet, mul_zero]
        unfold det2 at hDetWV hDetWP ⊢; dsimp only at hDetWV hDetWP ⊢; linarith
      have hwL : w ∈ spec.linePts l := by
        rw [hLine l] at hvL ⊢
        have hvEq := (Finset.mem_filter.mp hvL).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
        have hdEq : l.dir = d.1 := rfl
        rw [hdEq] at hvEq ⊢
        unfold det2 at hDetWV; dsimp only at hDetWV; linarith
      have hpL : p ∈ spec.linePts l := by
        rw [hLine l] at hvL ⊢
        have hvEq := (Finset.mem_filter.mp hvL).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
        have hdEq : l.dir = d.1 := rfl
        rw [hdEq] at hvEq ⊢
        unfold det2 at hDetPV; dsimp only at hDetPV; linarith
      have hGe1 : 1 ≤ (st.lineState l).1 := hInv1.2 l p hpPl hpL
      have hNe2 : st.lineState l ≠ 2 := fun h2 =>
        Finset.disjoint_left.mp (hInv1.1 l h2) hv hvL
      have hEq1 : st.lineState l = 1 := by
        have hLt3 := (st.lineState l).2
        have hV2 : (st.lineState l).1 ≠ 2 := fun h => hNe2 (Fin.ext h)
        exact Fin.ext (by omega)
      have hlClose : l ∈ band1CloseSet spec st v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ l, hEq1, hvL⟩
      exact hNotB1 l hlClose hwL
    have hGtRB2 : RB2 < rInfVec (primVec ((w.1 : ℤ) - (p.1 : ℤ), (w.2 : ℤ) - (p.2 : ℤ))) := by
      by_contra hLeRB2; push Not at hLeRB2
      apply hNotB2
      refine Finset.mem_filter.mpr ⟨hwOpen, p, hpPl, ?_⟩
      rw [hB2]
      exact ⟨hpw, hwv, hpv, hCol, hGtR0, hLeRB2⟩
    exact ⟨p, hpPl, hpw, hpv, hCol, hEqR ▸ hGtRB2⟩

/-- **EXACT BAND-3 HEIGHT CUTOFF ON `concretePaperSpecFull`**. -/
theorem band3KillerSet_rInf_gt_RB2
    {n k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st)
    (hInvSt : StateInvariant k st.toProcessState)
    {v w : Fin n × Fin n} (hv : v ∈ st.openSet)
    (hw : w ∈ band3KillerSet (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st v)
    (hwv : w ≠ v) :
    ∃ p ∈ st.placed,
      p ≠ w ∧ p ≠ v ∧ Collinear (Process.toZ p) (Process.toZ w) (Process.toZ v) ∧
      RB2 < rInfVec (primVec ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ))) :=
  band3KillerSet_rInf_gt_RB2_gen (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
    (fun _ => rfl) rfl st hInv1 hInvSt hv hw hwv

/-- **EXACT BAND-3 OFF-LINE 4-CYCLE MIDPOINT SET** between two sites `u, v`. -/
noncomputable def fourCycleMidpoints {n : ℕ} (RB2 : ℕ)
    (S V : Finset (Fin n × Fin n)) (u v : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  V.filter fun w =>
    ¬ Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w) ∧
    (∃ p₁ ∈ S, Collinear (Process.toZ p₁) (Process.toZ w) (Process.toZ u)) ∧
    (∃ p₂ ∈ S, Collinear (Process.toZ p₂) (Process.toZ w) (Process.toZ v)) ∧
    RB2 < rInfVec (primVec ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ))) ∧
    RB2 < rInfVec (primVec ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)))

/-- **POLYMORPHIC PAIRWISE `band3KillerSet` INTERSECTION CARDINALITY BOUND**. -/
theorem card_band3KillerSet_inter_le_gen
    {n k R0 RB2 : ℕ} {C : Type*} (hRB2 : 0 < RB2)
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLine : ∀ l : PaperBand1LineIdx n R0, spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept)
    (hB2 : spec.isBand2Triple = isLatticeBand2Triple R0 RB2)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant spec st)
    (hInvSt : StateInvariant k st.toProcessState)
    {u v : Fin n × Fin n} (huv : u ≠ v) (hu : u ∈ st.openSet) (hv : v ∈ st.openSet) :
    ((band3KillerSet spec st u ∩ band3KillerSet spec st v).card : ℝ) ≤
      2 + 2 * (n : ℝ) / (RB2 : ℝ) + ((fourCycleMidpoints RB2 st.placed st.openSet u v).card : ℝ) := by
  let I := band3KillerSet spec st u ∩ band3KillerSet spec st v
  let I_end : Finset (Fin n × Fin n) := {u, v}
  let I_col : Finset (Fin n × Fin n) :=
    I.filter fun w => w ≠ u ∧ w ≠ v ∧ Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w)
  let I_off : Finset (Fin n × Fin n) := fourCycleMidpoints RB2 st.placed st.openSet u v
  have hCov : I ⊆ I_end ∪ I_col ∪ I_off := by
    intro w hw
    by_cases hwu : w = u
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [I_end, hwu]))
    · by_cases hwv : w = v
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [I_end, hwv]))
      · by_cases hCol : Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hw, hwu, hwv, hCol⟩))
        · apply Finset.mem_union_right
          have hwuK : w ∈ band3KillerSet spec st u := (Finset.mem_inter.mp hw).1
          have hwvK : w ∈ band3KillerSet spec st v := (Finset.mem_inter.mp hw).2
          have hwOpen : w ∈ st.openSet := ((mem_band3KillerSet_iff spec st u w).mp hwuK).1
          rcases band3KillerSet_rInf_gt_RB2_gen spec hLine hB2 st hInv1 hInvSt hu hwuK hwu with
            ⟨p₁, hp₁, _, _, hC1, hR1⟩
          rcases band3KillerSet_rInf_gt_RB2_gen spec hLine hB2 st hInv1 hInvSt hv hwvK hwv with
            ⟨p₂, hp₂, _, _, hC2, hR2⟩
          exact Finset.mem_filter.mpr ⟨hwOpen, hCol, ⟨p₁, hp₁, hC1⟩, ⟨p₂, hp₂, hC2⟩, hR1, hR2⟩
  have hEndCard : (I_end.card : ℝ) ≤ 2 := by
    exact_mod_cast (Finset.card_le_two (a := u) (b := v))
  have hColCard : (I_col.card : ℝ) ≤ 2 * (n : ℝ) / (RB2 : ℝ) := by
    by_cases hNe : I_col.Nonempty
    · rcases hNe with ⟨w₀, hw₀⟩
      rcases Finset.mem_filter.mp hw₀ with ⟨hw₀I, hw₀u, hw₀v, hCol₀⟩
      rcases band3KillerSet_rInf_gt_RB2_gen spec hLine hB2 st hInv1 hInvSt hu
        (Finset.mem_inter.mp hw₀I).1 hw₀u with ⟨_, _, _, _, _, hR₀⟩
      have huvVec : ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)) ≠ (0, 0) := by
        intro h0; apply huv
        have h1 : (v.1 : ℤ) = (u.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
        have h2 : (v.2 : ℤ) = (u.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
        exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
      have hw0Vec : ((w₀.1 : ℤ) - (u.1 : ℤ), (w₀.2 : ℤ) - (u.2 : ℤ)) ≠ (0, 0) := by
        intro h0; apply hw₀u
        have h1 : (w₀.1 : ℤ) = (u.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
        have h2 : (w₀.2 : ℤ) = (u.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
        exact Prod.ext (Fin.ext (by exact_mod_cast h1)) (Fin.ext (by exact_mod_cast h2))
      have hDet0 : det2 ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))
          ((w₀.1 : ℤ) - (u.1 : ℤ), (w₀.2 : ℤ) - (u.2 : ℤ)) = 0 :=
        (collinear_iff_det2_eq_zero _ _ _).mp hCol₀
      let e := primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))
      have hEqR : rInfVec e = rInfVec (primVec ((w₀.1 : ℤ) - (u.1 : ℤ), (w₀.2 : ℤ) - (u.2 : ℤ))) :=
        primVec_rInf_eq_of_det2_zero huvVec hw0Vec hDet0
      have hRB2Lt : RB2 < rInfVec e := hEqR ▸ hR₀
      have hePrim : IsPrimitiveVec e := isPrimitiveVec_primVec huvVec
      have hSubLine : I_col ⊆ (Finset.univ : Finset (Fin n × Fin n)).filter fun w =>
          w ≠ u ∧ det2 e ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ)) = 0 := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨_, hwu, _, hColW⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu, ?_⟩
        have hDetW : det2 ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))
            ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ)) = 0 :=
          (collinear_iff_det2_eq_zero _ _ _).mp hColW
        rw [← mul_primVec_eq ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)), det2_smul_left] at hDetW
        have hg : ((gcdVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)) : ℕ) : ℤ) ≠ 0 := by
          exact_mod_cast (gcdVec_pos_of_ne_zero huvVec).ne'
        exact (mul_eq_zero.mp hDetW).resolve_left hg
      have hLineLe := card_offcenter_primitive_line_le u e hePrim (lt_trans hRB2 hRB2Lt)
      have hCardSub : (I_col.card : ℝ) ≤ (2 * (n : ℝ)) / (rInfVec e : ℝ) :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubLine)) hLineLe
      have hDivMono : (2 * (n : ℝ)) / (rInfVec e : ℝ) ≤ 2 * (n : ℝ) / (RB2 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hRB2) (Nat.cast_le.mpr hRB2Lt.le)
      exact le_trans hCardSub hDivMono
    · rw [Finset.not_nonempty_iff_eq_empty.mp hNe, Finset.card_empty, Nat.cast_zero]
      positivity
  have hNatCard : I.card ≤ I_end.card + I_col.card + I_off.card :=
    le_trans (Finset.card_le_card hCov)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hCastCard : (I.card : ℝ) ≤ (I_end.card : ℝ) + (I_col.card : ℝ) + (I_off.card : ℝ) := by
    exact_mod_cast hNatCard
  exact le_trans hCastCard (add_le_add (add_le_add hEndCard hColCard) le_rfl)

/-- **EXACT PAIRWISE `band3KillerSet` INTERSECTION CARDINALITY BOUND ON `concretePaperSpecFull`**. -/
theorem card_band3KillerSet_inter_le
    {n k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (hRB2 : 0 < RB2) (C0 uMax eta1 : ℝ)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st)
    (hInvSt : StateInvariant k st.toProcessState)
    {u v : Fin n × Fin n} (huv : u ≠ v) (hu : u ∈ st.openSet) (hv : v ∈ st.openSet) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    ((band3KillerSet spec st u ∩ band3KillerSet spec st v).card : ℝ) ≤
      2 + 2 * (n : ℝ) / (RB2 : ℝ) + ((fourCycleMidpoints RB2 st.placed st.openSet u v).card : ℝ) :=
  card_band3KillerSet_inter_le_gen hRB2 (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
    (fun _ => rfl) rfl st hInv1 hInvSt huv hu hv

/-- General `realHitProb` upper bound by `|S| / Q_min` whenever every active cell has `≥ Q_min` open sites. -/
theorem realHitProb_le_card_div {C Pt : Type*} [DecidableEq Pt]
    (A_cur : Finset C) (pCell : C → ℝ) (VCell : C → Finset Pt) (S : Finset Pt)
    {Q_min : ℝ} (hQPos : 0 < Q_min)
    (hp0 : ∀ c ∈ A_cur, 0 ≤ pCell c) (hpSum : ∑ c ∈ A_cur, pCell c = 1)
    (hQGe : ∀ c ∈ A_cur, Q_min ≤ ((VCell c).card : ℝ)) :
    realHitProb A_cur pCell VCell S ≤ (S.card : ℝ) / Q_min := by
  unfold realHitProb
  calc ∑ c ∈ A_cur, (if (VCell c).card = 0 then 0
          else pCell c * (((S ∩ VCell c).card : ℝ) / ((VCell c).card : ℝ)))
      ≤ ∑ c ∈ A_cur, pCell c * ((S.card : ℝ) / Q_min) := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hGe := hQGe c hc
        have hNe0 : (VCell c).card ≠ 0 := by
          intro h0; rw [h0, Nat.cast_zero] at hGe; exact not_lt_of_ge hGe hQPos
        rw [ite_eq_right_iff.mpr fun h => absurd h hNe0]
        refine mul_le_mul_of_nonneg_left ?_ (hp0 c hc)
        have hSub : ((S ∩ VCell c).card : ℝ) ≤ (S.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
        exact le_trans (div_le_div_of_nonneg_right hSub (le_trans hQPos.le hGe))
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hQPos hGe)
    _ = (∑ c ∈ A_cur, pCell c) * ((S.card : ℝ) / Q_min) := (Finset.sum_mul _ _ _).symm
    _ = (S.card : ℝ) / Q_min := by rw [hpSum, one_mul]

/-- **EXACT ONE-STEP BAND-3 PAIRWISE OVERLAP PROBABILITY BOUND**:
    For ANY two distinct open sites `u ≠ v`,
    ```
      realHitProb (band3KillerSet u ∩ band3KillerSet v)
        ≤ (2 + 2 n / RB2 + |fourCycleMidpoints RB2 st.placed st.openSet u v|) / Q_min!
    ``` -/
theorem realHitProb_band3KillerSet_inter_le
    {n k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (hRB2 : 0 < RB2) (C0 uMax eta1 : ℝ)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st)
    (hInvSt : StateInvariant k st.toProcessState)
    {Q_min : ℝ} (hQPos : 0 < Q_min)
    (hQGe : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      Q_min ≤ ((st.openSet ∩ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c).card : ℝ))
    {u v : Fin n × Fin n} (huv : u ≠ v) (hu : u ∈ st.openSet) (hv : v ∈ st.openSet) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
        (band3KillerSet spec st u ∩ band3KillerSet spec st v) ≤
      (2 + 2 * (n : ℝ) / (RB2 : ℝ) + ((fourCycleMidpoints RB2 st.placed st.openSet u v).card : ℝ)) / Q_min := by
  intro spec
  exact le_trans
    (realHitProb_le_card_div (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
      (band3KillerSet spec st u ∩ band3KillerSet spec st v) hQPos (spec.hp0 k) (spec.hpSum k) hQGe)
    (div_le_div_of_nonneg_right
      (card_band3KillerSet_inter_le hn R0 M_dir RB2 hRB2 C0 uMax eta1 st hInv1 hInvSt huv hu hv)
      hQPos.le)

/-! ### 2. All-Open Single-Coin-Faithful Retained Survival & Mixed Placed+Open Packing Tail -/

/-- Live-gated site-regularization probability: equals `spec.pSub k v` on `spec.livePts k` and `0`
    after retirement, so `pSubLive spec k v ≤ pThinOfState spec k st v` for EVERY open site `v ∈ st.openSet`! -/
noncomputable def pSubLive {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (v : Fin n × Fin n) : ℝ :=
  if v ∈ spec.livePts k then spec.pSub k v else 0

lemma pSubLive_le_pThin_of_open {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx) (v : Fin n × Fin n)
    (hv : v ∈ st.openSet) (hSub : spec.pSub k v ≤ 1) :
    pSubLive spec k v ≤ pThinOfState spec k st v := by
  unfold pSubLive
  by_cases hL : v ∈ spec.livePts k
  · rw [ite_eq_left_iff.mpr fun h => absurd hL h]
    exact pSub_le_pThin_of_live spec k st v (Finset.mem_inter.mpr ⟨hv, hL⟩) hSub
  · rw [ite_eq_right_iff.mpr fun h => absurd h hL]
    exact (pThinOfState_bounds spec k st v).1

lemma pSubLive_le_one {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (v : Fin n × Fin n) (hSub : spec.pSub k v ≤ 1) :
    pSubLive spec k v ≤ 1 := by
  unfold pSubLive; split_ifs <;> [exact hSub; norm_num]

private lemma sum_bernWeight_all_false_ext {P : Type*} [Fintype P] [DecidableEq P]
    (p : P → ℝ) (A : Finset P) :
    (∑ bits : P → Bool, bernWeight p bits * (if ∀ v ∈ A, bits v = false then (1 : ℝ) else 0)) =
      ∏ v ∈ A, (1 - p v) := by
  have hProd (bits : P → Bool) : (if ∀ v ∈ A, bits v = false then (1 : ℝ) else 0) =
      ∏ v ∈ A, (if bits v = false then (1 : ℝ) else 0) := by
    have hp := (Finset.prod_boole (M₀ := ℝ) (p := fun v => bits v = false) (s := A)).symm
    by_cases h : ∀ v ∈ A, bits v = false
    · simpa only [if_pos h] using hp
    · simpa only [if_neg h] using hp
  simp_rw [hProd]
  simpa using sum_bernWeight_prod_subset p A (fun _ b => if b = false then (1 : ℝ) else 0)

private lemma one_sub_any_le_bonferroni_ext {P : Type*} [DecidableEq P]
    (A : Finset P) (E : P → Prop) :
    (if ∀ v ∈ A, ¬ E v then (1 : ℝ) else 0) ≤
      1 - (∑ v ∈ A, if E v then (1 : ℝ) else 0) +
      ∑ u ∈ A, ∑ v ∈ A.erase u, if E u ∧ E v then (1 : ℝ) else 0 := by
  let m : ℕ := (A.filter E).card
  have hSum1 : (∑ v ∈ A, if E v then (1 : ℝ) else 0) = (m : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hSum2 : (∑ u ∈ A, ∑ v ∈ A.erase u, if E u ∧ E v then (1 : ℝ) else 0) =
      (m : ℝ) * ((m : ℝ) - 1) := by
    have hIn : ∀ u ∈ A,
        (∑ v ∈ A.erase u, if E u ∧ E v then (1 : ℝ) else 0) =
        if E u then ((m : ℝ) - 1) else 0 := by
      intro u hu
      by_cases hEu : E u
      · rw [ite_eq_left_iff.mpr fun h => absurd hEu h]
        have hSimp : (∑ v ∈ A.erase u, if E u ∧ E v then (1 : ℝ) else 0) =
            (((A.erase u).filter E).card : ℝ) := by
          trans (∑ v ∈ A.erase u, if E v then (1 : ℝ) else 0)
          · refine Finset.sum_congr rfl fun v _ => by simp [hEu]
          · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hSimp]
        have hF : (A.erase u).filter E = (A.filter E).erase u := by
          ext v; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        have huF : u ∈ A.filter E := Finset.mem_filter.mpr ⟨hu, hEu⟩
        have hmPos : 1 ≤ m := Finset.card_pos.mpr ⟨u, huF⟩
        rw [hF, Finset.card_erase_of_mem huF, Nat.cast_sub hmPos, Nat.cast_one]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hEu]
        exact Finset.sum_eq_zero fun v _ => by simp [hEu]
    rw [Finset.sum_congr rfl hIn, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hSum1, hSum2]
  by_cases hAll : ∀ v ∈ A, ¬ E v
  · have hm0 : m = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hAll)
    rw [ite_eq_left_iff.mpr fun h => absurd hAll h, hm0]; norm_num
  · rw [ite_eq_right_iff.mpr fun h => absurd h hAll]
    have hm1 : 1 ≤ m := by
      push Not at hAll
      rcases hAll with ⟨v, hv, hEv⟩
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hEv⟩⟩
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    nlinarith

/-- **ALL-OPEN SINGLE-COIN-FAITHFUL RETAINED BAND-3 + `pSubLive` EXPONENTIAL SURVIVAL BOUND**:
    Holds for EVERY open subset `A ⊆ st.openSet` with ZERO `hLive` hypothesis and ZERO false coin
    splitting:
    ```
      ℙ(A ⊆ openSet_{k+1} | ℱ_k)
        ≤ exp( - ∑_{v ∈ A} (band3DelProb spec k st v + pSubLive spec k v)
               + ∑_{u ∈ A} ∑_{v ∈ A.erase u} realHitProb (band3KillerSet u ∩ band3KillerSet v) )!
    ``` -/
theorem fullThreeBandKernel_oneStep_survive_le_exp_retained_allOpen
    {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N) (A : Finset (Fin n × Fin n))
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (hOpen : A ⊆ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet)
    (hSub : ∀ v ∈ A, spec.pSub k v ≤ 1) :
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
      (pathFiltration (FullProcessState n L_idx) N) k
      (evInd (fun ω' => ∀ v ∈ A, v ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet)) ω ≤
      Real.exp (-(∑ v ∈ A, (band3DelProb spec k st v + pSubLive spec k v)) +
        ∑ u ∈ A, ∑ v ∈ A.erase u,
          realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
            (band3KillerSet spec st u ∩ band3KillerSet spec st v)) := by
  intro st
  let f : FullProcessState n L_idx → ℝ := evInd (fun next => ∀ v ∈ A, v ∈ next.openSet)
  let cl : (Fin n × Fin n) → ℝ := fun w => if ∀ v ∈ A, w ∉ band3KillerSet spec st v then 1 else 0
  let sep : ℝ := ∏ v ∈ A, (1 - pSubLive spec k v)
  let avg : ((Fin n × Fin n) → ℝ) → ℝ := fun F =>
    ∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
      ∑ w ∈ st.openSet ∩ spec.cellPts c, F w)
  -- Step 1: Retained factorization `condExp ≤ avg cl * sep` (all-open, single-coin faithful!)
  have hRet : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
      (pathFiltration (FullProcessState n L_idx) N) k
      (evInd (fun ω' => ∀ v ∈ A, v ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet)) ω ≤
      avg cl * sep := by
    change (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
      (pathFiltration (FullProcessState n L_idx) N) k
      (fun ω' => f (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) ω ≤ avg cl * sep
    rw [fullThreeBandKernel_oneStep_expect spec hk f ω hFiber hNotAb hNonempty]
    have hLocal : ∀ (w : Fin n × Fin n) (virt : L_idx → Bool),
        (∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
            f (stepFromCoins spec.linePts st w virt thin)) ≤ cl w * sep := by
      intro w virt
      have hPt : ∀ thin : (Fin n × Fin n) → Bool,
          f (stepFromCoins spec.linePts st w virt thin) ≤
          cl w * (if ∀ v ∈ A, thin v = false then (1 : ℝ) else 0) := by
        intro thin
        by_cases hh : ∀ v ∈ A, v ∈ (stepFromCoins spec.linePts st w virt thin).openSet
        · have hp : ∀ v ∈ A, w ∉ band3KillerSet spec st v := fun v hv hwB3 => by
            have hFilter := Finset.mem_filter.mp (hh v hv)
            have hGeo : v ∈ geometricBlocked st.placed w := (Finset.mem_filter.mp hwB3).2.1
            exact (Finset.mem_sdiff.mp hFilter.1).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hGeo))
          have hT : ∀ v ∈ A, thin v = false := fun v hv => (Finset.mem_filter.mp (hh v hv)).2
          dsimp only [f, evInd, cl]
          split_ifs <;> first | norm_num | contradiction
        · dsimp only [f, evInd, cl]
          split_ifs <;> first | norm_num | contradiction
      calc _ ≤ ∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
                (cl w * (if ∀ v ∈ A, thin v = false then (1 : ℝ) else 0)) :=
              Finset.sum_le_sum fun thin _ => mul_le_mul_of_nonneg_left (hPt thin)
                (bernWeight_nonneg (fun v => (pThinOfState_bounds spec k st v).1)
                  (fun v => (pThinOfState_bounds spec k st v).2) thin)
        _ = cl w * (∏ v ∈ A, (1 - pThinOfState spec k st v)) := by
              simp_rw [mul_left_comm (bernWeight _ _) (cl w)]
              rw [← Finset.mul_sum, sum_bernWeight_all_false_ext]
        _ ≤ cl w * sep := by
              refine mul_le_mul_of_nonneg_left ?_ (by unfold cl; split_ifs <;> norm_num)
              exact prod_le_prod_real
                (fun v _ => sub_nonneg.mpr (pThinOfState_bounds spec k st v).2)
                (fun v hv => sub_le_sub_left (pSubLive_le_pThin_of_open spec k st v (hOpen hv) (hSub v hv)) 1)
    calc _ ≤ ∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ w ∈ st.openSet ∩ spec.cellPts c, cl w * sep) := by
            refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ?_ (spec.hp0 k c hc)
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
            calc _ ≤ ∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt * (cl w * sep) :=
                  Finset.sum_le_sum fun virt _ => mul_le_mul_of_nonneg_left (hLocal w virt)
                    (bernWeight_nonneg (fun l => (pVirtOfState_bounds spec k st l).1)
                      (fun l => (pVirtOfState_bounds spec k st l).2) virt)
              _ = cl w * sep := by rw [← Finset.sum_mul, sum_bernWeight, one_mul]
      _ = avg cl * sep := by dsimp only [avg]; simp only [← Finset.sum_mul, ← mul_assoc]
  -- Step 2: 2nd-order Bonferroni on `avg cl` + `1 - x ≤ exp(-x)` on `sep`!
  have hAvgConst : avg (fun _ => 1) = 1 := by
    dsimp only [avg]
    have hEach : ∀ c ∈ spec.A_cur k,
        spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ _w ∈ st.openSet ∩ spec.cellPts c, (1 : ℝ)) = spec.pCell k c := fun c hc => by
      have hPos : ((st.openSet ∩ spec.cellPts c).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hNonempty c hc)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp [hPos]
    rw [Finset.sum_congr rfl hEach, spec.hpSum k]
  have hAvgInd : ∀ S : Finset (Fin n × Fin n),
      avg (fun w => if w ∈ S then (1 : ℝ) else 0) =
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) S := fun S => by
    dsimp only [avg]; unfold realHitProb
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [ite_eq_right_iff.mpr fun h => absurd h (hNonempty c hc)]
    have hCard : (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ S then (1 : ℝ) else 0) =
        ((S ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext w; simp [Finset.mem_inter, and_comm]
    rw [hCard]; ring
  have hAvgAdd : ∀ F G, avg (fun w => F w + G w) = avg F + avg G := fun F G => by
    dsimp only [avg]; simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  have hAvgSub : ∀ F G, avg (fun w => F w - G w) = avg F - avg G := fun F G => by
    dsimp only [avg]; simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  have hAvgSum : ∀ {β : Type} (I : Finset β) (F : β → (Fin n × Fin n) → ℝ),
      avg (fun w => ∑ b ∈ I, F b w) = ∑ b ∈ I, avg (F b) := by
    intro β I F
    induction I using Finset.induction_on with
    | empty => dsimp only [avg]; simp
    | @insert x s hx ih =>
      have hEq : (fun w => ∑ b ∈ insert x s, F b w) = fun w => F x w + ∑ b ∈ s, F b w := by
        funext w; exact Finset.sum_insert hx
      rw [hEq, hAvgAdd, ih, Finset.sum_insert hx]
  have hAvgLe : avg cl ≤
      1 - (∑ v ∈ A, band3DelProb spec k st v) +
      ∑ u ∈ A, ∑ v ∈ A.erase u,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
          (band3KillerSet spec st u ∩ band3KillerSet spec st v) := by
    have hMono : avg cl ≤
        avg (fun w => 1 - (∑ v ∈ A, if w ∈ band3KillerSet spec st v then (1 : ℝ) else 0) +
          ∑ u ∈ A, ∑ v ∈ A.erase u,
            if w ∈ band3KillerSet spec st u ∧ w ∈ band3KillerSet spec st v then (1 : ℝ) else 0) := by
      dsimp only [avg, cl]
      refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => by
          convert one_sub_any_le_bonferroni_ext A (fun v => w ∈ band3KillerSet spec st v)) (by positivity))
        (spec.hp0 k c hc)
    rw [hAvgAdd, hAvgSub, hAvgConst, hAvgSum A, hAvgSum A] at hMono
    have h1 : (∑ v ∈ A, avg (fun w => if w ∈ band3KillerSet spec st v then (1 : ℝ) else 0)) =
        ∑ v ∈ A, band3DelProb spec k st v :=
      Finset.sum_congr rfl fun v _ => hAvgInd (band3KillerSet spec st v)
    have h2 : (∑ u ∈ A, avg (fun w => ∑ v ∈ A.erase u,
          if w ∈ band3KillerSet spec st u ∧ w ∈ band3KillerSet spec st v then (1 : ℝ) else 0)) =
        ∑ u ∈ A, ∑ v ∈ A.erase u,
          realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
            (band3KillerSet spec st u ∩ band3KillerSet spec st v) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hAvgSum (A.erase u)]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hAnd : (fun w => if w ∈ band3KillerSet spec st u ∧ w ∈ band3KillerSet spec st v then (1 : ℝ) else 0) =
          fun w => if w ∈ band3KillerSet spec st u ∩ band3KillerSet spec st v then (1 : ℝ) else 0 := by
        funext w; simp [Finset.mem_inter]
      rw [hAnd, hAvgInd]
    rw [h1, h2] at hMono
    exact hMono
  have hExp1 : avg cl ≤
      Real.exp (-(∑ v ∈ A, band3DelProb spec k st v) +
        ∑ u ∈ A, ∑ v ∈ A.erase u,
          realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
            (band3KillerSet spec st u ∩ band3KillerSet spec st v)) := by
    have hExp := Real.add_one_le_exp (-(∑ v ∈ A, band3DelProb spec k st v) +
      ∑ u ∈ A, ∑ v ∈ A.erase u,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
          (band3KillerSet spec st u ∩ band3KillerSet spec st v))
    linarith
  have hProdSub : sep ≤ Real.exp (-(∑ v ∈ A, pSubLive spec k v)) := by
    dsimp only [sep]
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact prod_le_prod_real
      (fun v hv => sub_nonneg.mpr (pSubLive_le_one spec k v (hSub v hv)))
      (fun v _ => by linarith [Real.add_one_le_exp (-pSubLive spec k v)])
  have hProdNN : 0 ≤ sep := Finset.prod_nonneg fun v hv => sub_nonneg.mpr (pSubLive_le_one spec k v (hSub v hv))
  calc _ ≤ avg cl * sep := hRet
    _ ≤ Real.exp (-(∑ v ∈ A, band3DelProb spec k st v) +
          ∑ u ∈ A, ∑ v ∈ A.erase u,
            realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
              (band3KillerSet spec st u ∩ band3KillerSet spec st v)) *
        Real.exp (-(∑ v ∈ A, pSubLive spec k v)) :=
        mul_le_mul hExp1 hProdSub hProdNN (Real.exp_pos _).le
    _ = Real.exp (-(∑ v ∈ A, (band3DelProb spec k st v + pSubLive spec k v)) +
          ∑ u ∈ A, ∑ v ∈ A.erase u,
            realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
              (band3KillerSet spec st u ∩ band3KillerSet spec st v)) := by
        rw [← Real.exp_add, Finset.sum_add_distrib]; congr 1; ring

/-- **RETAINED PRE-PLACEMENT-SURVIVAL-INTEGRATED MIXED PLACED+OPEN JOINT PROBABILITY BOUND**:
    Same exact zero-`1/q`-loss factorization as `fullThreeBandKernel_placed_and_open_exp_prob_le`,
    EXCEPT using ONLY retained Band-3 + `pSubLive` hazards (`hSingleLo`) and ONLY Band-3 pairwise
    overlaps (`hPairB3`) — ZERO Band-1, Band-2, or thinning pair-overlap hypotheses! -/
theorem fullThreeBandKernel_placed_and_open_retained_prob_le
    {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (rStop : FailureRule (FullProcessState n L_idx) N)
    (T_pl U_op : Finset (Fin n × Fin n))
    {k : ℕ} (hk : k ≤ N)
    (p_step h_lo : ℕ → (Fin n × Fin n) → ℝ)
    (pair_err : ℕ → ℝ) {h_max : ℝ}
    (hp0 : ∀ j < k, ∀ z ∈ T_pl, 0 ≤ p_step j z)
    (hMaxGe : ∀ j < k, ∀ A ⊆ U_op ∪ T_pl, (∑ u ∈ A, h_lo j u) - pair_err j ≤ h_max)
    (hGoodStep : ∀ (j : ℕ) (hj : j < k), ∀ ω, j < prefixStop rStop ω →
      let st := ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0) ∧
      (∀ u ∈ U_op ∪ T_pl, spec.pSub j u ≤ 1) ∧
      (∀ z ∈ T_pl,
        (∑ c ∈ spec.A_cur j,
          if z ∈ st.openSet ∩ spec.cellPts c then
            spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
          else 0) ≤ p_step j z))
    (hSingleLo : ∀ (j : ℕ) (hj : j < k), ∀ ω, j < prefixStop rStop ω →
      0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω →
      let st := ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩
      ∀ u ∈ U_op ∪ T_pl, u ∈ st.openSet →
        h_lo j u ≤ band3DelProb spec j st u + pSubLive spec j u)
    (hPairB3 : ∀ (j : ℕ) (hj : j < k), ∀ ω, j < prefixStop rStop ω →
      0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω →
      let st := ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩
      ∀ A ⊆ U_op ∪ T_pl, A ⊆ st.openSet →
        (∑ u ∈ A, ∑ v ∈ A.erase u,
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
            (band3KillerSet spec st u ∩ band3KillerSet spec st v)) ≤ pair_err j) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
    let I := prefixStop rStop
    μ.probOf (fun ω => k ≤ I ω ∧
        T_pl ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∧
        U_op ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet) ≤
      Real.exp ((T_pl.card : ℝ) * h_max + ∑ j ∈ Finset.range k, pair_err j) *
        (∏ u ∈ U_op, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
        (∏ z ∈ T_pl, ∑ j ∈ Finset.range k,
          p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z))) := by
  intro μ I
  let ℱ := pathFiltration (FullProcessState n L_idx) N
  by_cases hDisjTU : Disjoint T_pl U_op
  swap
  · have hZero : μ.probOf (fun ω => k ≤ I ω ∧
        T_pl ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∧
        U_op ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet) = 0 := by
      unfold FinProbSpace.probOf
      refine Finset.sum_eq_zero fun ω _ => ?_
      by_cases hProb : 0 < μ.prob ω
      · have hInvK := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 k hk
        have hNotEv : ¬ (k ≤ I ω ∧ T_pl ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∧
            U_op ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet) := by
          rintro ⟨_, hPl, hOp⟩
          apply hDisjTU; rw [Finset.disjoint_left]
          intro x hxPl hxOp
          exact Finset.disjoint_left.mp hInvK.2.1 (hOp hxOp) (hPl hxPl)
        simp only [hNotEv, ↓reduceIte]
      · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hProb) (μ.prob_nonneg ω)
        split_ifs <;> simp [h0]
    rw [hZero]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
      (Finset.prod_nonneg fun z hz => Finset.sum_nonneg fun j hj =>
        mul_nonneg (hp0 j (Finset.mem_range.mp hj) z hz) (Real.exp_pos _).le)
  let StepReq : ({z // z ∈ T_pl} ↪ Fin k) → (j : ℕ) → (Fin (N + 1) → FullProcessState n L_idx) → Prop :=
    fun τ j ω =>
      if hj : j < k then
        let hjN : j < N := lt_of_lt_of_le hj hk
        if hEx : ∃ z : {z // z ∈ T_pl}, τ z = ⟨j, hj⟩ then
          let z := Classical.choose hEx
          z.1 ∈ (ω ⟨j + 1, Nat.succ_lt_succ hjN⟩).placed ∧
          z.1 ∉ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).placed ∧
          aliveAtSchedule T_pl U_op τ (j + 1) ⊆ (ω ⟨j + 1, Nat.succ_lt_succ hjN⟩).openSet
        else
          aliveAtSchedule T_pl U_op τ j ⊆ (ω ⟨j + 1, Nat.succ_lt_succ hjN⟩).openSet
      else True
  let PrefEv : ({z // z ∈ T_pl} ↪ Fin k) → ℕ → (Fin (N + 1) → FullProcessState n L_idx) → Prop :=
    fun τ m ω =>
      if hm : m ≤ k then
        m ≤ I ω ∧
        (∀ (i : ℕ) (hi : i ≤ m),
          aliveAtSchedule T_pl U_op τ i ⊆ (ω ⟨i, Nat.lt_succ_of_le (le_trans (le_trans hi hm) hk)⟩).openSet) ∧
        ∀ j < m, StepReq τ j ω
      else False
  have hEachTau : ∀ τ : {z // z ∈ T_pl} ↪ Fin k,
      μ.probOf (PrefEv τ k) ≤
        Real.exp ((T_pl.card : ℝ) * h_max + ∑ j ∈ Finset.range k, pair_err j) *
          (∏ u ∈ U_op, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
          (∏ z : {z // z ∈ T_pl}, p_step (τ z).1 z.1 * Real.exp (-(∑ i ∈ Finset.range (τ z).1, h_lo i z.1))) := by
    intro τ
    let survCap : ℕ → ℝ := fun j =>
      Real.exp (-(∑ u ∈ aliveAtSchedule T_pl U_op τ j, h_lo j u) + pair_err j)
    let cap : ℕ → ℝ := fun j =>
      if hj : j < k then
        if hEx : ∃ z : {z // z ∈ T_pl}, τ z = ⟨j, hj⟩ then
          p_step j (Classical.choose hEx).1
        else survCap j
      else 1
    have hCapNN : ∀ j < k, 0 ≤ cap j := fun j hj => by
      dsimp only [cap]; rw [dif_pos hj]
      split_ifs with hEx
      · exact hp0 j hj _ (Classical.choose hEx).2
      · exact (Real.exp_pos _).le
    have hTower : ∀ m ≤ k, μ.probOf (PrefEv τ m) ≤ ∏ j ∈ Finset.range m, cap j := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [Finset.prod_range_zero]
        exact le_trans (μ.probOf_mono (E₂ := fun _ => True) (fun _ _ => trivial))
          (by unfold FinProbSpace.probOf; simp [μ.sum_prob])
      | succ j ih =>
        intro hjSucc
        have hjLt : j < k := Nat.lt_of_succ_le hjSucc
        have hjLe : j ≤ k := hjLt.le
        have hjN : j < N := lt_of_lt_of_le hjLt hk
        let GoodJ : (Fin (N + 1) → FullProcessState n L_idx) → Prop := fun ω => PrefEv τ j ω ∧ j < I ω
        have hGoodMeas : IsMeasurable ℱ j (evInd GoodJ) := fun ω₁ ω₂ hEq => by
          have hAgree := agree_of_pathFiltration_eq hjN.le hEq
          have hLeIff : I ω₁ ≤ j ↔ I ω₂ ≤ j :=
            decide_eq_decide.mp (prefixStop_le_isMeasurable hjN.le rStop ω₁ ω₂ hEq)
          have hLtIff : j < I ω₁ ↔ j < I ω₂ := by omega
          have hPrefIff : PrefEv τ j ω₁ ↔ PrefEv τ j ω₂ := by
            dsimp only [PrefEv]
            rw [dif_pos hjLe, dif_pos hjLe]
            have hLeJ : j ≤ I ω₁ ↔ j ≤ I ω₂ := by
              cases j with
              | zero => simp
              | succ m =>
                have hmN : m ≤ N := Nat.le_of_succ_le hjN.le
                have hmAgree : (pathFiltration (FullProcessState n L_idx) N).hist m ω₁ =
                    (pathFiltration (FullProcessState n L_idx) N).hist m ω₂ := by
                  funext i
                  have hi : i.1 ≤ m + 1 := by omega
                  have hAt := hAgree ⟨i.1, lt_of_le_of_lt hi (Nat.lt_succ_of_le hjN.le)⟩ hi
                  simpa [pathFiltration, pathPrefix] using hAt
                have hmLe := decide_eq_decide.mp (prefixStop_le_isMeasurable hmN rStop ω₁ ω₂ hmAgree)
                dsimp only [I]; omega
            have hOpenAllIff :
                (∀ (i : ℕ) (hi : i ≤ j),
                  aliveAtSchedule T_pl U_op τ i ⊆ (ω₁ ⟨i, Nat.lt_succ_of_le (le_trans (le_trans hi hjLe) hk)⟩).openSet) ↔
                (∀ (i : ℕ) (hi : i ≤ j),
                  aliveAtSchedule T_pl U_op τ i ⊆ (ω₂ ⟨i, Nat.lt_succ_of_le (le_trans (le_trans hi hjLe) hk)⟩).openSet) := by
              refine forall_congr' fun i => forall_congr' fun hi => ?_
              rw [hAgree ⟨i, Nat.lt_succ_of_le (le_trans (le_trans hi hjLe) hk)⟩ hi]
            have hSteps : (∀ i < j, StepReq τ i ω₁) ↔ (∀ i < j, StepReq τ i ω₂) := by
              refine forall_congr' fun i => imp_congr_right fun hij => ?_
              dsimp only [StepReq]
              have hiK : i < k := lt_trans hij hjLt
              rw [dif_pos hiK, dif_pos hiK]
              have hAtI := hAgree ⟨i, lt_of_lt_of_le (lt_trans hiK (Nat.lt_succ_self k)) (Nat.succ_le_succ hk)⟩ hij.le
              have hAtISucc := hAgree ⟨i + 1, Nat.succ_lt_succ (lt_of_lt_of_le hiK hk)⟩ hij
              split_ifs with hEx
              · rw [hAtI, hAtISucc]
              · rw [hAtISucc]
            exact and_congr hLeJ (and_congr hOpenAllIff hSteps)
          dsimp only [evInd, GoodJ]
          by_cases h1 : PrefEv τ j ω₁ ∧ j < I ω₁
          · have h2 : PrefEv τ j ω₂ ∧ j < I ω₂ := ⟨hPrefIff.mp h1.1, hLtIff.mp h1.2⟩
            simp only [h1, h2, ↓reduceIte]
          · have h2 : ¬ (PrefEv τ j ω₂ ∧ j < I ω₂) := fun h => h1 ⟨hPrefIff.mpr h.1, hLtIff.mpr h.2⟩
            simp only [h1, h2, ↓reduceIte]
        have hStepBound : ∀ ω, GoodJ ω → μ.condExp ℱ j (evInd (StepReq τ j)) ω ≤ cap j := by
          intro ω hG
          by_cases hFib : μ.fiberProb ℱ j ω = 0
          · have h0 : μ.condExp ℱ j (evInd (StepReq τ j)) ω = 0 := by
              unfold FinProbSpace.condExp; rw [ite_eq_left_iff.mpr fun h => absurd hFib h]
            rw [h0]; exact hCapNN j hjLt
          · -- Extract a positive-probability trajectory `ω₀` in the same `ℱ_j`-fiber as `ω`!
            have hPosFib : 0 < μ.fiberProb ℱ j ω :=
              lt_of_le_of_ne (Finset.sum_nonneg fun ω' _ => by
                split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Ne.symm hFib)
            obtain ⟨ω₀, hH0, hProb0⟩ : ∃ ω₀, ℱ.hist j ω₀ = ℱ.hist j ω ∧ 0 < μ.prob ω₀ := by
              by_contra hNo; push Not at hNo
              have hZ : μ.fiberProb ℱ j ω ≤ 0 := by
                unfold FinProbSpace.fiberProb
                refine (Finset.sum_le_sum fun ω' _ => ?_).trans_eq Finset.sum_const_zero
                by_cases hH : ℱ.hist j ω' = ℱ.hist j ω
                · rw [ite_eq_left_iff.mpr fun h => absurd hH h]; exact hNo ω' hH
                · rw [ite_eq_right_iff.mpr fun h => absurd h hH]
              exact not_lt_of_ge hZ hPosFib
            have hAtJ0 : ω₀ ⟨j, Nat.lt_succ_of_le hjN.le⟩ = ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ :=
              agree_of_pathFiltration_eq hjN.le hH0 ⟨j, Nat.lt_succ_of_le hjN.le⟩ le_rfl
            have hI0 : j < I ω₀ := by
              have hLeIff : I ω₀ ≤ j ↔ I ω ≤ j :=
                decide_eq_decide.mp (prefixStop_le_isMeasurable hjN.le rStop ω₀ ω hH0)
              have := hG.2; omega
            have hPrefJ : j ≤ I ω ∧
                (∀ (i : ℕ) (hi : i ≤ j),
                  aliveAtSchedule T_pl U_op τ i ⊆ (ω ⟨i, Nat.lt_succ_of_le (le_trans (le_trans hi hjLe) hk)⟩).openSet) ∧
                ∀ i < j, StepReq τ i ω := by
              have := hG.1; dsimp only [PrefEv] at this; rwa [dif_pos hjLe] at this
            dsimp only [cap]
            rw [dif_pos hjLt]
            split_ifs with hEx
            · set z := Classical.choose hEx
              rcases hGoodStep j hjLt ω hG.2 with ⟨hNA, hNE, _, hPSt⟩
              have hMono : μ.condExp ℱ j (evInd (StepReq τ j)) ω ≤
                  μ.condExp ℱ j (fun ω' => if z.1 ∈ (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩).placed ∧
                    z.1 ∉ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).placed then (1 : ℝ) else 0) ω := by
                unfold FinProbSpace.condExp
                rw [ite_eq_right_iff.mpr fun h => absurd h hFib,
                    ite_eq_right_iff.mpr fun h => absurd h hFib]
                refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω' _ => ?_) hPosFib.le
                by_cases hH : ℱ.hist j ω' = ℱ.hist j ω
                · rw [ite_eq_left_iff.mpr fun h => absurd hH h,
                      ite_eq_left_iff.mpr fun h => absurd hH h]
                  have hAtJ := agree_of_pathFiltration_eq hjN.le hH ⟨j, Nat.lt_succ_of_le hjN.le⟩ le_rfl
                  refine mul_le_mul_of_nonneg_left ?_ (μ.prob_nonneg ω')
                  simp only [evInd, StepReq, hjLt, hEx, ↓reduceDIte, hAtJ]
                  change (if z.1 ∈ (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩).placed ∧
                      z.1 ∉ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).placed ∧
                      aliveAtSchedule T_pl U_op τ (j + 1) ⊆ (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩).openSet
                    then (1 : ℝ) else 0) ≤
                    if z.1 ∈ (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩).placed ∧
                      z.1 ∉ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).placed then (1 : ℝ) else 0
                  by_cases hFull : z.1 ∈ (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩).placed ∧
                      z.1 ∉ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).placed ∧
                      aliveAtSchedule T_pl U_op τ (j + 1) ⊆ (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩).openSet
                  · rw [if_pos hFull, if_pos ⟨hFull.1, hFull.2.1⟩]
                  · rw [if_neg hFull]; split_ifs <;> norm_num
                · rw [ite_eq_right_iff.mpr fun h => absurd h hH,
                      ite_eq_right_iff.mpr fun h => absurd h hH]
              exact le_trans hMono
                (le_trans (fullThreeBandKernel_oneStep_place_pt_prob_le spec hjN ω hFib hNA hNE z.1)
                  (hPSt z.1 z.2))
            · let Aj := aliveAtSchedule T_pl U_op τ j
              have hAjSubUT : Aj ⊆ U_op ∪ T_pl := aliveAtSchedule_subset_union T_pl U_op τ j
              have hAjOpen : Aj ⊆ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet := hPrefJ.2.1 j le_rfl
              rcases hGoodStep j hjLt ω hG.2 with ⟨hNA, hNE, hSubAll, _⟩
              have hEqFn : evInd (StepReq τ j) =
                  evInd (fun ω' => ∀ u ∈ Aj, u ∈ (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩).openSet) := by
                funext ω'
                simp only [evInd, StepReq, hjLt, hEx, ↓reduceDIte, Aj]
                have hIff : aliveAtSchedule T_pl U_op τ j ⊆ (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩).openSet ↔
                    ∀ u ∈ aliveAtSchedule T_pl U_op τ j, u ∈ (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩).openSet :=
                  Iff.rfl
                by_cases h : aliveAtSchedule T_pl U_op τ j ⊆ (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩).openSet
                · rw [if_pos h, if_pos (hIff.mp h)]
                · rw [if_neg h, if_neg (fun hc => h (hIff.mpr hc))]
              rw [hEqFn]
              refine le_trans (fullThreeBandKernel_oneStep_survive_le_exp_retained_allOpen
                spec hjN Aj ω hFib hNA hNE hAjOpen (fun u hu => hSubAll u (hAjSubUT hu))) ?_
              dsimp only [survCap]
              apply Real.exp_le_exp.mpr
              have hS := Finset.sum_le_sum fun u hu => by
                have h1 := hSingleLo j hjLt ω₀ hI0 hProb0 u (hAjSubUT hu) (hAtJ0 ▸ hAjOpen hu)
                rwa [hAtJ0] at h1
              have hP := hPairB3 j hjLt ω₀ hI0 hProb0 Aj hAjSubUT (hAtJ0 ▸ hAjOpen)
              rw [hAtJ0] at hP
              linarith
        have hSub : μ.probOf (PrefEv τ (j + 1)) ≤ μ.probOf (fun ω => GoodJ ω ∧ StepReq τ j ω) := by
          refine μ.probOf_mono ?_
          intro ω hNext
          dsimp only [PrefEv] at hNext
          rw [dif_pos hjSucc] at hNext
          rcases hNext with ⟨hLe, hOpenAll, hAll⟩
          exact ⟨⟨by
            dsimp only [PrefEv]; rw [dif_pos hjLe]
            exact ⟨Nat.le_of_succ_le hLe, fun i hi => hOpenAll i (Nat.le_succ_of_le hi),
              fun i hi => hAll i (Nat.lt_succ_of_lt hi)⟩,
            Nat.lt_of_succ_le hLe⟩, hAll j (Nat.lt_succ_self j)⟩
        calc μ.probOf (PrefEv τ (j + 1))
            ≤ μ.probOf (fun ω => GoodJ ω ∧ StepReq τ j ω) := hSub
          _ ≤ μ.probOf GoodJ * cap j :=
              intersection_prob_le_of_prefix_hazard μ ℱ j GoodJ (StepReq τ j) hGoodMeas hStepBound
          _ ≤ μ.probOf (PrefEv τ j) * cap j :=
              mul_le_mul_of_nonneg_right (μ.probOf_mono fun _ h => h.1) (hCapNN j hjLt)
          _ ≤ (∏ i ∈ Finset.range j, cap i) * cap j :=
              mul_le_mul_of_nonneg_right (ih hjLe) (hCapNN j hjLt)
          _ = ∏ i ∈ Finset.range (j + 1), cap i := (Finset.prod_range_succ _ j).symm
    -- Identical factorization of `∏ j ∈ range k, cap j`!
    have hProdComp :
        (∏ j ∈ Finset.range k, cap j) ≤
        Real.exp ((T_pl.card : ℝ) * h_max + ∑ j ∈ Finset.range k, pair_err j) *
          (∏ u ∈ U_op, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
          (∏ z : {z // z ∈ T_pl}, p_step (τ z).1 z.1 * Real.exp (-(∑ i ∈ Finset.range (τ z).1, h_lo i z.1))) := by
      rw [← Fin.prod_univ_eq_prod_range cap k]
      let ImT : Finset (Fin k) := Finset.univ.image τ
      have hDisj : Disjoint ImT ImTᶜ := disjoint_compl_right
      have hCov : ImT ∪ ImTᶜ = Finset.univ := Finset.union_compl ImT
      rw [← hCov, Finset.prod_union hDisj]
      have hOffEq : (∏ j ∈ ImTᶜ, cap j.1) = ∏ j ∈ ImTᶜ, survCap j.1 := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hNotEx : ¬ ∃ z : {z // z ∈ T_pl}, τ z = j := by
          rintro ⟨z, rfl⟩
          exact (Finset.mem_compl.mp hj) (Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩)
        dsimp only [cap]; rw [dif_pos j.2, dif_neg hNotEx]
      have hOnEq : (∏ j ∈ ImT, cap j.1) = ∏ z : {z // z ∈ T_pl}, p_step (τ z).1 z.1 := by
        dsimp only [ImT]
        rw [Finset.prod_image (fun a _ b _ h => τ.injective h)]
        refine Finset.prod_congr rfl fun z _ => ?_
        have hEx : ∃ z' : {z // z ∈ T_pl}, τ z' = τ z := ⟨z, rfl⟩
        have hCh : Classical.choose hEx = z := τ.injective (Classical.choose_spec hEx)
        dsimp only [cap]; rw [dif_pos (τ z).2, dif_pos hEx, hCh]
      have hSurvOnGe : Real.exp (-((T_pl.card : ℝ) * h_max)) ≤ ∏ j ∈ ImT, survCap j.1 := by
        have hCardIm : ImT.card = T_pl.card := by
          dsimp only [ImT]
          rw [Finset.card_image_of_injective _ τ.injective, Finset.card_univ, Fintype.card_coe]
        dsimp only [survCap]; rw [← Real.exp_sum]; apply Real.exp_le_exp.mpr
        have hSumLe : ∑ j ∈ ImT, (-h_max) ≤
            ∑ j ∈ ImT, (-(∑ u ∈ aliveAtSchedule T_pl U_op τ j.1, h_lo j.1 u) + pair_err j.1) :=
          Finset.sum_le_sum fun j _ => by
            linarith [hMaxGe j.1 j.2 (aliveAtSchedule T_pl U_op τ j.1) (aliveAtSchedule_subset_union T_pl U_op τ j.1)]
        rw [Finset.sum_const, nsmul_eq_mul, hCardIm] at hSumLe; linarith
      have hOneLe : 1 ≤ Real.exp ((T_pl.card : ℝ) * h_max) * (∏ j ∈ ImT, survCap j.1) := by
        have h1 := mul_le_mul_of_nonneg_left hSurvOnGe (Real.exp_pos ((T_pl.card : ℝ) * h_max)).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
      have hFullSurvEq :
          (∏ j : Fin k, survCap j.1) =
          Real.exp (∑ j ∈ Finset.range k, pair_err j) *
            (∏ u ∈ U_op, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
            (∏ z : {z // z ∈ T_pl}, Real.exp (-(∑ i ∈ Finset.range (τ z).1, h_lo i z.1))) := by
        dsimp only [survCap]
        rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
        apply congrArg Real.exp
        have hSplitAlive : ∀ j : Fin k,
            (∑ u ∈ aliveAtSchedule T_pl U_op τ j.1, h_lo j.1 u) =
            (∑ u ∈ U_op, h_lo j.1 u) +
            ∑ z : {z // z ∈ T_pl}, if j.1 < (τ z).1 then h_lo j.1 z.1 else 0 := by
          intro j; unfold aliveAtSchedule
          have hDisjJ : Disjoint U_op (T_pl.filter fun z => ∃ hz : z ∈ T_pl, j.1 < (τ ⟨z, hz⟩).1) :=
            Disjoint.mono_right (Finset.filter_subset _ _) hDisjTU.symm
          rw [Finset.sum_union hDisjJ]; congr 1
          rw [Finset.sum_filter, ← Finset.sum_coe_sort T_pl]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hIff : (∃ hz : z.1 ∈ T_pl, j.1 < (τ ⟨z.1, hz⟩).1) ↔ j.1 < (τ z).1 :=
            ⟨fun ⟨_, h⟩ => h, fun h => ⟨z.2, h⟩⟩
          by_cases hLt : j.1 < (τ z).1
          · rw [ite_eq_left_iff.mpr fun h => absurd (hIff.mpr hLt) h,
                ite_eq_left_iff.mpr fun h => absurd hLt h]
          · rw [ite_eq_right_iff.mpr fun h => absurd (hIff.mp h) hLt,
                ite_eq_right_iff.mpr fun h => absurd h hLt]
        simp_rw [hSplitAlive]; rw [Finset.sum_add_distrib]
        have hPairEq : (∑ j : Fin k, pair_err j.1) = ∑ j ∈ Finset.range k, pair_err j :=
          Fin.sum_univ_eq_sum_range pair_err k
        have hNegSplit :
            (∑ j : Fin k, -((∑ u ∈ U_op, h_lo j.1 u) +
              ∑ z : {z // z ∈ T_pl}, if j.1 < (τ z).1 then h_lo j.1 z.1 else 0)) =
            -(∑ u ∈ U_op, ∑ j ∈ Finset.range k, h_lo j u) -
            (∑ z : {z // z ∈ T_pl}, ∑ i ∈ Finset.range (τ z).1, h_lo i z.1) := by
          simp_rw [neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
          have hU : (∑ j : Fin k, ∑ u ∈ U_op, h_lo j.1 u) = ∑ u ∈ U_op, ∑ j ∈ Finset.range k, h_lo j u := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ => Fin.sum_univ_eq_sum_range (fun j => h_lo j u) k
          have hT : (∑ j : Fin k, ∑ z : {z // z ∈ T_pl}, if j.1 < (τ z).1 then h_lo j.1 z.1 else 0) =
              ∑ z : {z // z ∈ T_pl}, ∑ i ∈ Finset.range (τ z).1, h_lo i z.1 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Fin.sum_univ_eq_sum_range (fun j => if j < (τ z).1 then h_lo j z.1 else 0) k,
                ← Finset.sum_filter]
            have hFilt : (Finset.range k).filter (fun j => j < (τ z).1) = Finset.range (τ z).1 := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨fun h => h.2, fun h => ⟨lt_trans h (τ z).2, h⟩⟩
            rw [hFilt]
          rw [hU, hT]; ring
        rw [hPairEq, hNegSplit, Finset.sum_neg_distrib, Finset.sum_neg_distrib]; ring
      have hPNN : 0 ≤ ∏ z : {z // z ∈ T_pl}, p_step (τ z).1 z.1 :=
        Finset.prod_nonneg fun z _ => hp0 (τ z).1 (τ z).2 z.1 z.2
      have hOffNN : 0 ≤ ∏ j ∈ ImTᶜ, survCap j.1 :=
        Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
      rw [hOnEq, hOffEq]
      calc (∏ z : {z // z ∈ T_pl}, p_step (τ z).1 z.1) * (∏ j ∈ ImTᶜ, survCap j.1)
          ≤ (Real.exp ((T_pl.card : ℝ) * h_max) * (∏ j ∈ ImT, survCap j.1)) *
              ((∏ z : {z // z ∈ T_pl}, p_step (τ z).1 z.1) * (∏ j ∈ ImTᶜ, survCap j.1)) := by
            have hMul := mul_le_mul_of_nonneg_right hOneLe (mul_nonneg hPNN hOffNN); linarith
        _ = Real.exp ((T_pl.card : ℝ) * h_max) *
              ((∏ j ∈ ImT, survCap j.1) * (∏ j ∈ ImTᶜ, survCap j.1)) *
              (∏ z : {z // z ∈ T_pl}, p_step (τ z).1 z.1) := by ring
        _ = Real.exp ((T_pl.card : ℝ) * h_max) * (∏ j : Fin k, survCap j.1) *
              (∏ z : {z // z ∈ T_pl}, p_step (τ z).1 z.1) := by rw [← Finset.prod_union hDisj, hCov]
        _ = _ := by rw [hFullSurvEq, Real.exp_add, Finset.prod_mul_distrib]; ring
    exact le_trans (hTower k le_rfl) hProdComp
  -- Cover `{k ≤ I ∧ T_pl ⊆ placed ∧ U_op ⊆ openSet}` by `⋃_τ PrefEv τ k` and factor!
  have hCover :
      μ.probOf (fun ω => k ≤ I ω ∧
        T_pl ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∧
        U_op ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet) ≤
      μ.probOf (fun ω => ∃ τ : {z // z ∈ T_pl} ↪ Fin k, PrefEv τ k ω) := by
    unfold FinProbSpace.probOf
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hProb : 0 < μ.prob ω
    · by_cases hEv : k ≤ I ω ∧ T_pl ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∧
          U_op ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet
      · have hOpenMono : ∀ (m₂ m₁ : ℕ) (hLe : m₁ ≤ m₂) (hm₂ : m₂ ≤ N),
            (ω ⟨m₂, Nat.lt_succ_of_le hm₂⟩).openSet ⊆
              (ω ⟨m₁, Nat.lt_succ_of_le (le_trans hLe hm₂)⟩).openSet := by
          intro m₂
          induction m₂ with
          | zero => intro m₁ hLe _; have hm0 := Nat.eq_zero_of_le_zero hLe; subst hm0; exact Finset.Subset.refl _
          | succ m ih =>
            intro m₁ hLe hm₂
            rcases Nat.eq_or_lt_of_le hLe with rfl | hLt
            · exact Finset.Subset.refl _
            · have hStepPos : 0 < fullThreeBandTrans spec m (ω ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm₂)⟩)
                  (ω ⟨m + 1, Nat.lt_succ_of_le hm₂⟩) := by
                by_contra hNP; push Not at hNP
                have h0 := le_antisymm hNP ((fullThreeBandKernel spec).nonneg m _ _)
                have hP0 : μ.prob ω = 0 := by
                  change (if ω 0 = initFullState n L_idx then (1 : ℝ) else 0) * _ = 0
                  rw [Finset.prod_eq_zero (Finset.mem_univ (⟨m, Nat.lt_of_succ_le hm₂⟩ : Fin N)) h0, mul_zero]
                rw [hP0] at hProb; exact lt_irrefl 0 hProb
              exact Finset.Subset.trans (fullThreeBandTrans_openSet_subset spec m _ _ hStepPos)
                (ih m₁ (Nat.lt_succ_iff.mp hLt) (Nat.le_of_succ_le hm₂))
        have hExTau : ∃ τ : {z // z ∈ T_pl} ↪ Fin k, PrefEv τ k ω := by
          have hStepValid : ∀ (m : ℕ) (hm : m < N),
              (ω ⟨m + 1, Nat.succ_lt_succ hm⟩).placed = (ω ⟨m, Nat.lt_succ_of_le hm.le⟩).placed ∨
              ∃ w ∈ (ω ⟨m, Nat.lt_succ_of_le hm.le⟩).openSet,
                (ω ⟨m + 1, Nat.succ_lt_succ hm⟩).placed = insert w (ω ⟨m, Nat.lt_succ_of_le hm.le⟩).placed := by
            intro m hm
            have hStepPos : 0 < fullThreeBandTrans spec m (ω ⟨m, Nat.lt_succ_of_le hm.le⟩)
                (ω ⟨m + 1, Nat.succ_lt_succ hm⟩) := by
              by_contra hNP; push Not at hNP
              have h0 := le_antisymm hNP ((fullThreeBandKernel spec).nonneg m _ _)
              have hP0 : μ.prob ω = 0 := by
                change (if ω 0 = initFullState n L_idx then (1 : ℝ) else 0) * _ = 0
                rw [Finset.prod_eq_zero (Finset.mem_univ (⟨m, hm⟩ : Fin N)) h0, mul_zero]
              rw [hP0] at hProb; exact lt_irrefl 0 hProb
            have hVS := fullThreeBandTrans_validStep spec m _ _ hStepPos
            unfold ValidStep FullProcessState.toProcessState at hVS
            dsimp only at hVS
            split_ifs at hVS with hAb
            · exact Or.inl (congrArg ProcessState.placed hVS)
            · rcases hVS with ⟨_, hPl, _⟩ | ⟨w, hwO, _, hPl, _⟩
              · exact Or.inl hPl
              · exact Or.inr ⟨w, hwO, hPl⟩
          have hBirth : ∀ z : {z // z ∈ T_pl}, ∃ j : Fin k,
              z.1 ∈ (ω ⟨j.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le j.2 hk)⟩).placed ∧
              z.1 ∉ (ω ⟨j.1, lt_of_lt_of_le (lt_trans j.2 (Nat.lt_succ_self k)) (Nat.succ_le_succ hk)⟩).placed ∧
              z.1 ∈ (ω ⟨j.1, lt_of_lt_of_le (lt_trans j.2 (Nat.lt_succ_self k)) (Nat.succ_le_succ hk)⟩).openSet := by
            intro z
            have hzPl : z.1 ∈ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed := hEv.2.1 z.2
            have hAux : ∀ (m : ℕ) (hm : m ≤ N), z.1 ∈ (ω ⟨m, Nat.lt_succ_of_le hm⟩).placed →
                ∃ j : Fin m,
                  z.1 ∈ (ω ⟨j.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le j.2 hm)⟩).placed ∧
                  z.1 ∉ (ω ⟨j.1, lt_of_lt_of_le (lt_trans j.2 (Nat.lt_succ_self m)) (Nat.succ_le_succ hm)⟩).placed ∧
                  z.1 ∈ (ω ⟨j.1, lt_of_lt_of_le (lt_trans j.2 (Nat.lt_succ_self m)) (Nat.succ_le_succ hm)⟩).openSet := by
              intro m
              induction m with
              | zero =>
                intro hm hz0
                have hInit : ω 0 = initFullState n L_idx := by
                  by_contra hne
                  have h0 : μ.prob ω = 0 := by
                    change (if ω 0 = initFullState n L_idx then (1 : ℝ) else 0) * _ = 0
                    rw [ite_eq_right_iff.mpr fun h => absurd h hne, zero_mul]
                  rw [h0] at hProb; exact lt_irrefl 0 hProb
                have hIdx0 : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (N + 1)) = 0 := rfl
                rw [hIdx0, hInit] at hz0
                exact absurd hz0 (Finset.notMem_empty z.1)
              | succ m ih =>
                intro hm hzS
                have hmN : m ≤ N := Nat.le_of_succ_le hm
                by_cases hOld : z.1 ∈ (ω ⟨m, Nat.lt_succ_of_le hmN⟩).placed
                · obtain ⟨j, hj1, hj2, hj3⟩ := ih hmN hOld
                  exact ⟨j.castSucc, hj1, hj2, hj3⟩
                · rcases hStepValid m (Nat.lt_of_succ_le hm) with hEq | ⟨w, hwO, hIns⟩
                  · rw [hEq] at hzS; exact absurd hzS hOld
                  · have hzIns : z.1 ∈ insert w (ω ⟨m, Nat.lt_succ_of_le hmN⟩).placed := hIns ▸ hzS
                    have hzw : z.1 = w := (Finset.mem_insert.mp hzIns).resolve_right hOld
                    exact ⟨Fin.last m, hzS, hOld, hzw ▸ hwO⟩
            exact hAux k hk hzPl
          let f : {z // z ∈ T_pl} → Fin k := fun z => Classical.choose (hBirth z)
          have hfSpec : ∀ z : {z // z ∈ T_pl},
              z.1 ∈ (ω ⟨(f z).1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le (f z).2 hk)⟩).placed ∧
              z.1 ∉ (ω ⟨(f z).1, lt_of_lt_of_le (lt_trans (f z).2 (Nat.lt_succ_self k)) (Nat.succ_le_succ hk)⟩).placed ∧
              z.1 ∈ (ω ⟨(f z).1, lt_of_lt_of_le (lt_trans (f z).2 (Nat.lt_succ_self k)) (Nat.succ_le_succ hk)⟩).openSet :=
            fun z => Classical.choose_spec (hBirth z)
          have hfInj : Function.Injective f := fun z₁ z₂ hEq => by
            have h1 := hfSpec z₁; have h2 := hfSpec z₂
            have hVal : (f z₁).1 = (f z₂).1 := congrArg Fin.val hEq
            have h1a : z₁.1 ∈ (ω ⟨(f z₂).1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le (f z₂).2 hk)⟩).placed := by
              simpa only [hVal] using h1.1
            have h1b : z₁.1 ∉ (ω ⟨(f z₂).1, lt_of_lt_of_le (lt_trans (f z₂).2 (Nat.lt_succ_self k)) (Nat.succ_le_succ hk)⟩).placed := by
              simpa only [hVal] using h1.2.1
            rcases hStepValid (f z₂).1 (lt_of_lt_of_le (f z₂).2 hk) with hEqP | ⟨w, _, hIns⟩
            · rw [hEqP] at h1a; exact absurd h1a h1b
            · rw [hIns] at h1a
              have h2a := h2.1; rw [hIns] at h2a
              have h1w : z₁.1 = w := (Finset.mem_insert.mp h1a).resolve_right h1b
              have h2w : z₂.1 = w := (Finset.mem_insert.mp h2a).resolve_right h2.2.1
              exact Subtype.ext (h1w.trans h2w.symm)
          let τ : {z // z ∈ T_pl} ↪ Fin k := ⟨f, hfInj⟩
          have hAliveOpen : ∀ (m : ℕ) (hm : m ≤ k),
              aliveAtSchedule T_pl U_op τ m ⊆ (ω ⟨m, Nat.lt_succ_of_le (le_trans hm hk)⟩).openSet := by
            intro m hm x hx
            rcases Finset.mem_union.mp hx with hU | hT
            · exact hOpenMono k m hm hk (hEv.2.2 hU)
            · rcases Finset.mem_filter.mp hT with ⟨_, hxT', hLt⟩
              exact hOpenMono (f ⟨x, hxT'⟩).1 m (le_of_lt hLt) (le_trans (f ⟨x, hxT'⟩).2.le hk) (hfSpec ⟨x, hxT'⟩).2.2
          refine ⟨τ, ?_⟩
          dsimp only [PrefEv]; rw [dif_pos le_rfl]
          refine ⟨hEv.1, hAliveOpen, fun j hj => ?_⟩
          dsimp only [StepReq]; rw [dif_pos hj]
          split_ifs with hEx
          · set z := Classical.choose hEx
            have hVal : (f z).1 = j := congrArg Fin.val (Classical.choose_spec hEx)
            exact ⟨by simpa only [hVal] using (hfSpec z).1,
                   by simpa only [hVal] using (hfSpec z).2.1,
                   hAliveOpen (j + 1) hj⟩
          · intro x hx
            rcases Finset.mem_union.mp hx with hU | hT
            · exact hOpenMono k (j + 1) hj hk (hEv.2.2 hU)
            · rcases Finset.mem_filter.mp hT with ⟨_, hxT', hLt⟩
              exact hOpenMono (f ⟨x, hxT'⟩).1 (j + 1) hLt (le_trans (f ⟨x, hxT'⟩).2.le hk) (hfSpec ⟨x, hxT'⟩).2.2
        rw [if_pos hEv, if_pos hExTau]
      · rw [if_neg hEv]; split_ifs <;> [exact hProb.le; exact le_rfl]
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hProb) (μ.prob_nonneg ω)
      simp [h0]
  have hFactorNN : 0 ≤ Real.exp ((T_pl.card : ℝ) * h_max + ∑ j ∈ Finset.range k, pair_err j) *
      (∏ u ∈ U_op, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hSumInjLe :
      (∑ τ : {z // z ∈ T_pl} ↪ Fin k,
        ∏ z : {z // z ∈ T_pl}, p_step (τ z).1 z.1 * Real.exp (-(∑ i ∈ Finset.range (τ z).1, h_lo i z.1))) ≤
      ∏ z ∈ T_pl, ∑ j ∈ Finset.range k, p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)) := by
    let g : {z // z ∈ T_pl} → Fin k → ℝ := fun z j =>
      p_step j.1 z.1 * Real.exp (-(∑ i ∈ Finset.range j.1, h_lo i z.1))
    let InjSet : Finset ({z // z ∈ T_pl} → Fin k) := Finset.univ.filter Function.Injective
    have hInjEq :
        (∑ τ : {z // z ∈ T_pl} ↪ Fin k, ∏ z : {z // z ∈ T_pl}, g z (τ z)) =
        ∑ f ∈ InjSet, ∏ z : {z // z ∈ T_pl}, g z (f z) := by
      refine Finset.sum_bij (fun τ _ => (τ : {z // z ∈ T_pl} → Fin k)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro τ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.injective⟩
      · intro τ₁ _ τ₂ _ hEq; exact DFunLike.coe_injective hEq
      · intro f hf; exact ⟨⟨f, (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _, rfl⟩
    change (∑ τ : {z // z ∈ T_pl} ↪ Fin k, ∏ z : {z // z ∈ T_pl}, g z (τ z)) ≤ _
    rw [hInjEq]
    calc (∑ f ∈ InjSet, ∏ z : {z // z ∈ T_pl}, g z (f z))
        ≤ ∑ f : {z // z ∈ T_pl} → Fin k, ∏ z : {z // z ∈ T_pl}, g z (f z) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun f _ _ => Finset.prod_nonneg fun z _ =>
              mul_nonneg (hp0 (f z).1 (f z).2 z.1 z.2) (Real.exp_pos _).le)
      _ = ∏ z : {z // z ∈ T_pl}, ∑ j : Fin k, g z j := (Fintype.prod_sum g).symm
      _ = ∏ z : {z // z ∈ T_pl}, ∑ j ∈ Finset.range k,
            p_step j z.1 * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z.1)) :=
          Finset.prod_congr rfl fun z _ =>
            Fin.sum_univ_eq_sum_range (fun j => p_step j z.1 * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z.1))) k
      _ = ∏ z ∈ T_pl, ∑ j ∈ Finset.range k,
            p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)) :=
          Finset.prod_coe_sort T_pl (fun z => ∑ j ∈ Finset.range k, p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)))
  calc _ ≤ μ.probOf (fun ω => ∃ τ : {z // z ∈ T_pl} ↪ Fin k, PrefEv τ k ω) := hCover
    _ ≤ ∑ τ : {z // z ∈ T_pl} ↪ Fin k, μ.probOf (PrefEv τ k) := μ.probOf_exists_univ_le _
    _ ≤ ∑ τ : {z // z ∈ T_pl} ↪ Fin k,
          (Real.exp ((T_pl.card : ℝ) * h_max + ∑ j ∈ Finset.range k, pair_err j) *
            (∏ u ∈ U_op, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
            (∏ z : {z // z ∈ T_pl}, p_step (τ z).1 z.1 * Real.exp (-(∑ i ∈ Finset.range (τ z).1, h_lo i z.1)))) :=
        Finset.sum_le_sum fun τ _ => hEachTau τ
    _ = Real.exp ((T_pl.card : ℝ) * h_max + ∑ j ∈ Finset.range k, pair_err j) *
          (∏ u ∈ U_op, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
          (∑ τ : {z // z ∈ T_pl} ↪ Fin k,
            ∏ z : {z // z ∈ T_pl}, p_step (τ z).1 z.1 * Real.exp (-(∑ i ∈ Finset.range (τ z).1, h_lo i z.1))) := by
        rw [← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hSumInjLe hFactorNN

/-- **COMPLETE CONCRETE MIXED PLACED+OPEN PACKING TAIL WITH DISCHARGED `hPairHi` FROM `Q_min` & `M_4cyc`**:
    Directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`, completely
    discharges ALL pairwise overlap hypotheses using ONLY:
    - active-cell open-count lower bound `Q_min`, and
    - 4-cycle midpoint cap `|fourCycleMidpoints RB2 S V u v| ≤ M_4cyc`!
    With `RB2 = ⌈n^{η₁}⌉` (`η₁ > c₀`), `Q_min = n^{2 - c₀}`, and `M_4cyc = n^{o(1)}`, the
    accumulated overlap factor `exp(s * m_pl * h_max + k * (s * m_tot)² * (2 + 2n/RB2 + M_4cyc) / Q_min)`
    is strictly `O(1)`! -/
theorem concretePaperSpecFull_mixed_packing_tail_of_fourCycle
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (hRB2 : 0 < RB2) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {F : Type*} [Fintype F] [DecidableEq F]
    (plOf opOf : F → Finset (Fin n × Fin n))
    (hDisjPlOp : ∀ f : F, Disjoint (plOf f) (opOf f))
    (m_pl m_tot : ℕ)
    (hCardPl : ∀ f : F, (plOf f).card ≤ m_pl)
    (hCardTot : ∀ f : F, (plOf f ∪ opOf f).card ≤ m_tot)
    (K : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Finset F)
    {k : ℕ} (hk : k ≤ N)
    (hKReal : ∀ ω, ∀ f ∈ K ω,
      plOf f ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∧
      opOf f ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet)
    (hKDisj : ∀ ω, (K ω : Set F).PairwiseDisjoint (fun f => plOf f ∪ opOf f))
    {s : ℕ} (p_step h_lo : ℕ → (Fin n × Fin n) → ℝ)
    {h_site_max Q_min M_4cyc W_tot M : ℝ}
    (hMgt : (s : ℝ) < M) (hQPos : 0 < Q_min) (hM40 : 0 ≤ M_4cyc) (hSiteMaxNN : 0 ≤ h_site_max)
    (hp0 : ∀ j < k, ∀ z, 0 ≤ p_step j z)
    (hh0 : ∀ j < k, ∀ u, 0 ≤ h_lo j u)
    (hhMax : ∀ j < k, ∀ u, h_lo j u ≤ h_site_max)
    (hGoodStep : ∀ (j : ℕ) (hj : j < k), ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
      (∀ u, spec.pSub j u ≤ 1) ∧
      (∀ z, (∑ c ∈ spec.A_cur j,
          if z ∈ st.openSet ∩ spec.cellPts c then
            spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
          else 0) ≤ p_step j z) ∧
      (∀ u ∈ st.openSet, h_lo j u ≤ band3DelProb spec j st u + pSubLive spec j u) ∧
      (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
        ((fourCycleMidpoints RB2 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc))
    (hWeightSum :
      (∑ f : F,
        (∏ u ∈ opOf f, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
        (∏ z ∈ plOf f, ∑ j ∈ Finset.range k,
          p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)))) ≤ W_tot)
    (hW0 : 0 ≤ W_tot) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let pairPerStep : ℝ :=
      (((s * m_tot : ℕ) : ℝ) ^ 2) * ((2 + 2 * (n : ℝ) / (RB2 : ℝ) + M_4cyc) / Q_min)
    let C_pair : ℝ :=
      Real.exp (((s * m_pl : ℕ) : ℝ) * (((s * m_tot : ℕ) : ℝ) * h_site_max) + (k : ℝ) * pairPerStep)
    μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧ M ≤ ((K ω).card : ℝ)) ≤
      C_pair * (W_tot / (M - (s : ℝ))) ^ s := by
  intro spec μ pairPerStep C_pair
  have hPairStepNN : 0 ≤ pairPerStep := by dsimp only [pairPerStep]; positivity
  have hC0 : 0 ≤ C_pair := (Real.exp_pos _).le
  let R : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Finset F := fun ω =>
    Finset.univ.filter fun f =>
      plOf f ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∧
      opOf f ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet
  have hKSubR : ∀ ω, K ω ⊆ R ω := fun ω f hf =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ f, hKReal ω f hf⟩
  let Good : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop := fun ω => k ≤ prefixStop rStop ω
  have hMom := realized_packing_moment_le_sum_tuple_prob μ Good
    R K (fun f => plOf f ∪ opOf f) s hKSubR hKDisj
  have hMsPos : 0 < M - (s : ℝ) := sub_pos.mpr hMgt
  have hMarkov : (M - (s : ℝ)) ^ s * μ.probOf (fun ω => Good ω ∧ M ≤ ((K ω).card : ℝ)) ≤
      μ.expect (fun ω => if Good ω ∧ (s : ℝ) ≤ ((K ω).card : ℝ) then
        (((K ω).card : ℝ) - (s : ℝ)) ^ s else 0) := by
    rw [probOf_eq_expect_evInd]
    have hMulE : (M - (s : ℝ)) ^ s * μ.expect (evInd (fun ω => Good ω ∧ M ≤ ((K ω).card : ℝ))) =
        μ.expect (fun ω => (M - (s : ℝ)) ^ s * evInd (fun ω' => Good ω' ∧ M ≤ ((K ω').card : ℝ)) ω) := by
      unfold FinProbSpace.expect; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [hMulE]
    refine μ.expect_mono fun ω => ?_
    unfold evInd; dsimp only
    split_ifs with h1 h2 h2
    · rw [mul_one]; exact pow_le_pow_left₀ hMsPos.le (by linarith [h1.2]) s
    · exact (h2 ⟨h1.1, le_trans hMgt.le h1.2⟩).elim
    · rw [mul_zero]; exact pow_nonneg (sub_nonneg.mpr h2.2) s
    · rw [mul_zero]
  let w : F → ℝ := fun f =>
    (∏ u ∈ opOf f, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
    (∏ z ∈ plOf f, ∑ j ∈ Finset.range k,
      p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)))
  have hw0 : ∀ f : F, 0 ≤ w f := fun f =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      (Finset.prod_nonneg fun z _ => Finset.sum_nonneg fun j hj =>
        mul_nonneg (hp0 j (Finset.mem_range.mp hj) z) (Real.exp_pos _).le)
  have hTupleBound : ∀ f : Fin s ↪ F,
      μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
        Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j)))) ≤
      C_pair * ∏ i : Fin s, w (f i) := by
    intro f
    by_cases hDis : Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j)))
    · let T_pl := (Finset.univ : Finset (Fin s)).biUnion fun i => plOf (f i)
      let U_op := (Finset.univ : Finset (Fin s)).biUnion fun i => opOf (f i)
      have hTCard : T_pl.card ≤ s * m_pl := by
        calc T_pl.card ≤ ∑ i : Fin s, (plOf (f i)).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin s, m_pl := Finset.sum_le_sum fun i _ => hCardPl (f i)
          _ = s * m_pl := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hUTCard : (U_op ∪ T_pl).card ≤ s * m_tot := by
        have hSubU : U_op ∪ T_pl ⊆ (Finset.univ : Finset (Fin s)).biUnion fun i => plOf (f i) ∪ opOf (f i) := by
          intro x hx
          rcases Finset.mem_union.mp hx with hU | hT
          · rcases Finset.mem_biUnion.mp hU with ⟨i, _, hi⟩
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ hi⟩
          · rcases Finset.mem_biUnion.mp hT with ⟨i, _, hi⟩
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ hi⟩
        calc (U_op ∪ T_pl).card
            ≤ ((Finset.univ : Finset (Fin s)).biUnion fun i => plOf (f i) ∪ opOf (f i)).card :=
              Finset.card_le_card hSubU
          _ ≤ ∑ i : Fin s, (plOf (f i) ∪ opOf (f i)).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin s, m_tot := Finset.sum_le_sum fun i _ => hCardTot (f i)
          _ = s * m_tot := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hDisPl : (Set.univ : Set (Fin s)).PairwiseDisjoint (fun i => plOf (f i)) := fun i _ j _ hij =>
        (hDis hij).mono Finset.subset_union_left Finset.subset_union_left
      have hDisOp : (Set.univ : Set (Fin s)).PairwiseDisjoint (fun i => opOf (f i)) := fun i _ j _ hij =>
        (hDis hij).mono Finset.subset_union_right Finset.subset_union_right
      have hSubEv : μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
            Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j)))) ≤
          μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
            T_pl ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∧
            U_op ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet) := by
        refine μ.probOf_mono ?_
        rintro ω ⟨hkI, hInR, _⟩
        exact ⟨hkI, Finset.biUnion_subset.mpr fun i _ => (Finset.mem_filter.mp (hInR i)).2.1,
          Finset.biUnion_subset.mpr fun i _ => (Finset.mem_filter.mp (hInR i)).2.2⟩
      have hExpProb := fullThreeBandKernel_placed_and_open_retained_prob_le spec rStop T_pl U_op hk
        p_step h_lo (fun _ => pairPerStep) (h_max := ((s * m_tot : ℕ) : ℝ) * h_site_max)
        (fun j hj z _ => hp0 j hj z)
        (fun j hj A hA => by
          have hAC : (A.card : ℝ) ≤ ((s * m_tot : ℕ) : ℝ) :=
            Nat.cast_le.mpr (le_trans (Finset.card_le_card hA) hUTCard)
          have hH0 : 0 ≤ h_site_max :=
            le_trans (hh0 j hj (⟨0, hn⟩, ⟨0, hn⟩)) (hhMax j hj (⟨0, hn⟩, ⟨0, hn⟩))
          have hSumLe : (∑ u ∈ A, h_lo j u) ≤ ((s * m_tot : ℕ) : ℝ) * h_site_max := by
            calc (∑ u ∈ A, h_lo j u) ≤ ∑ _u ∈ A, h_site_max := Finset.sum_le_sum fun u _ => hhMax j hj u
              _ = (A.card : ℝ) * h_site_max := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((s * m_tot : ℕ) : ℝ) * h_site_max := mul_le_mul_of_nonneg_right hAC hH0
          linarith)
        (fun j hj ω hI => by
          rcases hGoodStep j hj ω hI with ⟨hNA, hQGe, hSubAll, hPSt, _, _⟩
          exact ⟨hNA, fun c hc => by
            intro h0; have := hQGe c hc; rw [h0, Nat.cast_zero] at this; exact not_lt_of_ge this hQPos,
            fun u _ => hSubAll u, fun z _ => hPSt z⟩)
        (fun j hj ω hI _ u _ huOpen => (hGoodStep j hj ω hI).2.2.2.2.1 u huOpen)
        (fun j hj ω hI hProb A hA hAOpen => by
          rcases hGoodStep j hj ω hI with ⟨_, hQGe, _, _, _, hM4⟩
          have hjN : j ≤ N := (lt_of_lt_of_le hj hk).le
          have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb j hjN
          have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j hjN
          let st := ω ⟨j, Nat.lt_succ_of_le hjN⟩
          have hEachPair : ∀ u ∈ A, ∀ v ∈ A.erase u,
              realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
                (band3KillerSet spec st u ∩ band3KillerSet spec st v) ≤
              (2 + 2 * (n : ℝ) / (RB2 : ℝ) + M_4cyc) / Q_min := by
            intro u hu v hv
            have hvA : v ∈ A := Finset.mem_of_mem_erase hv
            have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
            have h1 := realHitProb_band3KillerSet_inter_le hn R0 M_dir RB2 hRB2 C0 uMax eta1 st
              hInv1 hInvSt hQPos hQGe huv (hAOpen hu) (hAOpen hvA)
            have h2 := hM4 u (hAOpen hu) v (hAOpen hvA) huv
            exact le_trans h1 (div_le_div_of_nonneg_right (by linarith) hQPos.le)
          have hAC : (A.card : ℝ) ≤ ((s * m_tot : ℕ) : ℝ) :=
            Nat.cast_le.mpr (le_trans (Finset.card_le_card hA) hUTCard)
          have hUnitNN : 0 ≤ (2 + 2 * (n : ℝ) / (RB2 : ℝ) + M_4cyc) / Q_min := by positivity
          calc (∑ u ∈ A, ∑ v ∈ A.erase u,
                realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
                  (band3KillerSet spec st u ∩ band3KillerSet spec st v))
              ≤ ∑ u ∈ A, ∑ _v ∈ A.erase u, ((2 + 2 * (n : ℝ) / (RB2 : ℝ) + M_4cyc) / Q_min) :=
                Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hEachPair u hu v hv
            _ ≤ ∑ _u ∈ A, ((A.card : ℝ) * ((2 + 2 * (n : ℝ) / (RB2 : ℝ) + M_4cyc) / Q_min)) := by
                refine Finset.sum_le_sum fun u _ => ?_
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset u A))) hUnitNN
            _ = (A.card : ℝ) ^ 2 * ((2 + 2 * (n : ℝ) / (RB2 : ℝ) + M_4cyc) / Q_min) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ pairPerStep := by
                dsimp only [pairPerStep]
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (Nat.cast_nonneg _) hAC 2) hUnitNN)
      have hProdOp : (∏ u ∈ U_op, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) =
          ∏ i : Fin s, ∏ u ∈ opOf (f i), Real.exp (-(∑ j ∈ Finset.range k, h_lo j u)) :=
        Finset.prod_biUnion (fun i _ j _ hij => hDisOp (Set.mem_univ i) (Set.mem_univ j) hij)
      have hProdPl : (∏ z ∈ T_pl, ∑ j ∈ Finset.range k,
            p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z))) =
          ∏ i : Fin s, ∏ z ∈ plOf (f i), ∑ j ∈ Finset.range k,
            p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)) :=
        Finset.prod_biUnion (fun i _ j _ hij => hDisPl (Set.mem_univ i) (Set.mem_univ j) hij)
      have hProdEq :
          (∏ u ∈ U_op, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
          (∏ z ∈ T_pl, ∑ j ∈ Finset.range k, p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z))) =
          ∏ i : Fin s, w (f i) := by
        rw [hProdOp, hProdPl, ← Finset.prod_mul_distrib]
      have hCapLe : Real.exp ((T_pl.card : ℝ) * (((s * m_tot : ℕ) : ℝ) * h_site_max) +
            ∑ _j ∈ Finset.range k, pairPerStep) ≤ C_pair := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp only [C_pair]
        apply Real.exp_le_exp.mpr
        have hTCardR : (T_pl.card : ℝ) ≤ ((s * m_pl : ℕ) : ℝ) := Nat.cast_le.mpr hTCard
        have hHSM : 0 ≤ ((s * m_tot : ℕ) : ℝ) * h_site_max :=
          mul_nonneg (Nat.cast_nonneg _) hSiteMaxNN
        exact add_le_add (mul_le_mul_of_nonneg_right hTCardR hHSM) le_rfl
      calc _ ≤ _ := le_trans hSubEv hExpProb
        _ = Real.exp ((T_pl.card : ℝ) * (((s * m_tot : ℕ) : ℝ) * h_site_max) +
              ∑ _j ∈ Finset.range k, pairPerStep) * ∏ i : Fin s, w (f i) := by
            rw [mul_assoc, hProdEq]
        _ ≤ C_pair * ∏ i : Fin s, w (f i) :=
            mul_le_mul_of_nonneg_right hCapLe (Finset.prod_nonneg fun i _ => hw0 (f i))
    · have h0 : μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
            Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j)))) = 0 := by
        unfold FinProbSpace.probOf
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h
        · exact absurd h.2.2 hDis
        · rfl
      rw [h0]; exact mul_nonneg hC0 (Finset.prod_nonneg fun i _ => hw0 (f i))
  have hSumEmbLe : (∑ f : Fin s ↪ F, ∏ i : Fin s, w (f i)) ≤ (∑ f : F, w f) ^ s := by
    let emb : (Fin s ↪ F) ↪ (Fin s → F) := ⟨fun f => (f : Fin s → F), fun _ _ h => DFunLike.ext' h⟩
    calc (∑ f : Fin s ↪ F, ∏ i : Fin s, w (f i))
        = ∑ g ∈ (Finset.univ : Finset (Fin s ↪ F)).map emb, ∏ i : Fin s, w (g i) := by
            rw [Finset.sum_map]; rfl
      _ ≤ ∑ g : Fin s → F, ∏ i : Fin s, w (g i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun g _ _ => Finset.prod_nonneg fun i _ => hw0 (g i))
      _ = (∑ f : F, w f) ^ s := by
            rw [← Fintype.prod_sum (fun _ : Fin s => w), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hMomConv : μ.expect (fun ω => if Good ω ∧ (s : ℝ) ≤ ((K ω).card : ℝ) then
        (((K ω).card : ℝ) - (s : ℝ)) ^ s else 0) ≤
      ∑ f : Fin s ↪ F, μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
        Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j)))) := by
    have hEqE : μ.expect (fun ω => if Good ω ∧ (s : ℝ) ≤ ((K ω).card : ℝ) then
          (((K ω).card : ℝ) - (s : ℝ)) ^ s else 0) =
        μ.expect (fun ω => @ite ℝ (Good ω ∧ (s : ℝ) ≤ ((K ω).card : ℝ))
          (@instDecidableAnd _ _ (Classical.propDecidable _) _)
          ((((K ω).card : ℝ) - (s : ℝ)) ^ s) 0) := by
      unfold FinProbSpace.expect
      refine Finset.sum_congr rfl fun ω _ => ?_
      apply congrArg (μ.prob ω * ·); dsimp only
      split_ifs <;> first | rfl | contradiction
    rw [hEqE]; exact hMom
  have hAll : (M - (s : ℝ)) ^ s * μ.probOf (fun ω => Good ω ∧ M ≤ ((K ω).card : ℝ)) ≤
      C_pair * W_tot ^ s := by
    calc _ ≤ ∑ f : Fin s ↪ F, μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
              Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j)))) :=
            le_trans hMarkov hMomConv
      _ ≤ ∑ f : Fin s ↪ F, C_pair * ∏ i : Fin s, w (f i) := Finset.sum_le_sum fun f _ => hTupleBound f
      _ = C_pair * ∑ f : Fin s ↪ F, ∏ i : Fin s, w (f i) := (Finset.mul_sum _ _ _).symm
      _ ≤ C_pair * (∑ f : F, w f) ^ s := mul_le_mul_of_nonneg_left hSumEmbLe hC0
      _ ≤ C_pair * W_tot ^ s :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg fun f _ => hw0 f) hWeightSum s) hC0
  have hPowPos : 0 < (M - (s : ℝ)) ^ s := pow_pos hMsPos s
  rw [div_pow, ← mul_div_assoc]
  exact (le_div_iff₀ hPowPos).mpr (by linarith)

/-! ### 3. Concrete `I_ext` Family Weight-Sum Bounds from `Geometry.ConeAndFourCycle` -/

lemma toZ_mem_gridBox {n : ℕ} (p : Fin n × Fin n) : Process.toZ p ∈ gridBox n := by
  unfold gridBox Process.toZ
  exact Finset.mem_product.mpr
    ⟨Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.1.2⟩,
     Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.2.2⟩⟩

/-- Exact cardinality of off-center collinear points on `L(u, w)` bounded via `rPair`:
    `|{p ∈ [0, n)² : p ≠ u ∧ Collinear u w p}| ≤ 2 √2 n / rPair u w`! -/
theorem card_collinear_offcenter_le_sqrt2_div_rPair {n : ℕ} {u w : Fin n × Fin n} (huw : u ≠ w) :
    ((((Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
      p ≠ u ∧ Collinear (Process.toZ u) (Process.toZ w) (Process.toZ p)).card : ℕ) : ℝ) ≤
    2 * Real.sqrt 2 * (n : ℝ) / rPair (Process.toZ u) (Process.toZ w) := by
  have hVec : ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ)) ≠ (0, 0) := by
    intro h0; apply huw
    have h1 : (w.1 : ℤ) = (u.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
    have h2 : (w.2 : ℤ) = (u.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
    exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
  let e := primVec ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ))
  have hePrim : IsPrimitiveVec e := isPrimitiveVec_primVec hVec
  have hrPos : 0 < rInfVec e := by
    unfold IsPrimitiveVec at hePrim; unfold rInfVec
    by_contra h0
    have h1 : e.1.natAbs = 0 := by omega
    have h2 : e.2.natAbs = 0 := by omega
    rw [h1, h2] at hePrim; simp at hePrim
  have hSub : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
        p ≠ u ∧ Collinear (Process.toZ u) (Process.toZ w) (Process.toZ p)) ⊆
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
        p ≠ u ∧ det2 e ((p.1 : ℤ) - (u.1 : ℤ), (p.2 : ℤ) - (u.2 : ℤ)) = 0) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hpu, hCol⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpu, ?_⟩
    have hDet := (collinear_iff_det2_eq_zero _ _ _).mp hCol
    unfold Process.toZ at hDet; dsimp only at hDet
    rw [← mul_primVec_eq ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ)), det2_smul_left] at hDet
    have hg : ((gcdVec ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ)) : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (gcdVec_pos_of_ne_zero hVec).ne'
    exact (mul_eq_zero.mp hDet).resolve_left hg
  have h1 := le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub))
    (card_offcenter_primitive_line_le u e hePrim hrPos)
  have hEucLe : rPair (Process.toZ u) (Process.toZ w) ≤ Real.sqrt 2 * (rInfVec e : ℝ) :=
    rEuclid_le_sqrt_two_mul_rInfVec e
  have hrPairPos : 0 < rPair (Process.toZ u) (Process.toZ w) :=
    lt_of_lt_of_le (Nat.cast_pos.mpr hrPos) (rInfVec_le_rEuclid e)
  have hrInfPos : (0 : ℝ) < (rInfVec e : ℝ) := Nat.cast_pos.mpr hrPos
  have hStep2 : 2 * (n : ℝ) / (rInfVec e : ℝ) ≤ 2 * Real.sqrt 2 * (n : ℝ) / rPair (Process.toZ u) (Process.toZ w) := by
    rw [div_le_div_iff₀ hrInfPos hrPairPos]
    have hEq : 2 * (n : ℝ) * rPair (Process.toZ u) (Process.toZ w) ≤ 2 * (n : ℝ) * (Real.sqrt 2 * (rInfVec e : ℝ)) :=
      mul_le_mul_of_nonneg_left hEucLe (by positivity)
    linarith
  exact le_trans h1 hStep2

/-- **CONCRETE 4-CYCLE WEIGHT-SUM BOUND (`I_ext`, directly from `Geometry.lem_four_cycle`)**. -/
theorem concrete_fourCycle_weightSum_le {n K : ℕ} (hn : 1 ≤ n) (hK : 2 * n ≤ 2 ^ K)
    (u v : Fin n × Fin n) {C_pl : ℝ} (hC0 : 0 ≤ C_pl) :
    let W_off : Finset (Fin n × Fin n) := Finset.univ.filter fun w => ¬ Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w)
    (∑ w ∈ W_off,
      ∑ _p₁ ∈ Finset.univ.filter (fun p : Fin n × Fin n => p ≠ u ∧ Collinear (Process.toZ u) (Process.toZ w) (Process.toZ p)),
      ∑ _p₂ ∈ Finset.univ.filter (fun p : Fin n × Fin n => p ≠ v ∧ Collinear (Process.toZ v) (Process.toZ w) (Process.toZ p)),
        (C_pl / (n : ℝ)) * (C_pl / (n : ℝ))) ≤
      1000 * C_pl ^ 2 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ) := by
  intro W_off
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEachW : ∀ w ∈ W_off,
      (∑ _p₁ ∈ Finset.univ.filter (fun p : Fin n × Fin n => p ≠ u ∧ Collinear (Process.toZ u) (Process.toZ w) (Process.toZ p)),
       ∑ _p₂ ∈ Finset.univ.filter (fun p : Fin n × Fin n => p ≠ v ∧ Collinear (Process.toZ v) (Process.toZ w) (Process.toZ p)),
        (C_pl / (n : ℝ)) * (C_pl / (n : ℝ))) ≤
      8 * C_pl ^ 2 * ((1 : ℝ) / (rPair (Process.toZ u) (Process.toZ w) * rPair (Process.toZ v) (Process.toZ w))) := by
    intro w hw
    have hNotCol : ¬ Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w) := (Finset.mem_filter.mp hw).2
    have huw : u ≠ w := fun h => hNotCol (by subst h; unfold Collinear; ring)
    have hvw : v ≠ w := fun h => hNotCol (by subst h; unfold Collinear; ring)
    have hC1 := card_collinear_offcenter_le_sqrt2_div_rPair huw
    have hC2 := card_collinear_offcenter_le_sqrt2_div_rPair hvw
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
    have hEqL :
        (((Finset.univ.filter (fun p : Fin n × Fin n => p ≠ u ∧ Collinear (Process.toZ u) (Process.toZ w) (Process.toZ p))).card : ℝ) *
          (((Finset.univ.filter (fun p : Fin n × Fin n => p ≠ v ∧ Collinear (Process.toZ v) (Process.toZ w) (Process.toZ p))).card : ℝ) *
            ((C_pl / (n : ℝ)) * (C_pl / (n : ℝ))))) =
        (((Finset.univ.filter (fun p : Fin n × Fin n => p ≠ u ∧ Collinear (Process.toZ u) (Process.toZ w) (Process.toZ p))).card : ℝ) *
          ((Finset.univ.filter (fun p : Fin n × Fin n => p ≠ v ∧ Collinear (Process.toZ v) (Process.toZ w) (Process.toZ p))).card : ℝ)) *
          ((C_pl / (n : ℝ)) * (C_pl / (n : ℝ))) := by ring
    rw [hEqL]
    have hR1NN : 0 ≤ 2 * Real.sqrt 2 * (n : ℝ) / rPair (Process.toZ u) (Process.toZ w) :=
      div_nonneg (by positivity) (rPair_nonneg _ _)
    have hProdCard := mul_le_mul hC1 hC2 (Nat.cast_nonneg _) hR1NN
    have hMul := mul_le_mul_of_nonneg_right hProdCard (by positivity : 0 ≤ (C_pl / (n : ℝ)) * (C_pl / (n : ℝ)))
    have hSq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hSimpl :
        (2 * Real.sqrt 2 * (n : ℝ) / rPair (Process.toZ u) (Process.toZ w)) *
          (2 * Real.sqrt 2 * (n : ℝ) / rPair (Process.toZ v) (Process.toZ w)) *
          ((C_pl / (n : ℝ)) * (C_pl / (n : ℝ))) =
        8 * C_pl ^ 2 * ((1 : ℝ) / (rPair (Process.toZ u) (Process.toZ w) * rPair (Process.toZ v) (Process.toZ w))) := by
      field_simp [hnPos.ne']
      rw [hSq2]; ring
    exact hMul.trans_eq hSimpl
  have hSubBox : W_off.image Process.toZ ⊆ (gridBox n).filter (fun z => ¬ Collinear (Process.toZ u) (Process.toZ v) z) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    exact Finset.mem_filter.mpr ⟨toZ_mem_gridBox w, (Finset.mem_filter.mp hw).2⟩
  have hSumR :
      (∑ w ∈ W_off, (1 : ℝ) / (rPair (Process.toZ u) (Process.toZ w) * rPair (Process.toZ v) (Process.toZ w))) ≤
      125 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ) := by
    have hInj : Set.InjOn Process.toZ (W_off : Set (Fin n × Fin n)) := fun a _ b _ h => toZ_injective h
    calc (∑ w ∈ W_off, (1 : ℝ) / (rPair (Process.toZ u) (Process.toZ w) * rPair (Process.toZ v) (Process.toZ w)))
        = ∑ z ∈ W_off.image Process.toZ, (1 : ℝ) / (rPair (Process.toZ u) z * rPair (Process.toZ v) z) :=
          (Finset.sum_image (f := fun z => (1 : ℝ) / (rPair (Process.toZ u) z * rPair (Process.toZ v) z)) hInj).symm
      _ ≤ ∑ z ∈ (gridBox n).filter (fun z => ¬ Collinear (Process.toZ u) (Process.toZ v) z),
            (1 : ℝ) / (rPair (Process.toZ u) z * rPair (Process.toZ v) z) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSubBox (fun z _ _ =>
            div_nonneg zero_le_one (mul_nonneg (rPair_nonneg _ _) (rPair_nonneg _ _)))
      _ ≤ 125 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ) :=
          lem_four_cycle n K hn hK (Process.toZ u) (Process.toZ v) (toZ_mem_gridBox u) (toZ_mem_gridBox v)
  calc _ ≤ ∑ w ∈ W_off, (8 * C_pl ^ 2 * ((1 : ℝ) / (rPair (Process.toZ u) (Process.toZ w) * rPair (Process.toZ v) (Process.toZ w)))) :=
          Finset.sum_le_sum hEachW
    _ = (8 * C_pl ^ 2) * ∑ w ∈ W_off, (1 : ℝ) / (rPair (Process.toZ u) (Process.toZ w) * rPair (Process.toZ v) (Process.toZ w)) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (8 * C_pl ^ 2) * (125 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left hSumR (by positivity)
    _ = 1000 * C_pl ^ 2 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ) := by ring

/-- **CONCRETE 3-STAR WEIGHT-SUM BOUND (`I_ext`, directly from `Geometry.lem_three_star`)**. -/
theorem concrete_threeStar_weightSum_le {n K : ℕ} (hn : 1 ≤ n) (hK : 2 * n ≤ 2 ^ K)
    (u v x : Fin n × Fin n) {R C_pl : ℝ} (hR : 0 < R) (hC0 : 0 ≤ C_pl) :
    let W_star : Finset (Fin n × Fin n) := Finset.univ.filter fun w =>
      ¬ Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w) ∧ w ≠ x ∧ R < rPair (Process.toZ x) (Process.toZ w)
    (∑ w ∈ W_star,
      ∑ _p₁ ∈ Finset.univ.filter (fun p : Fin n × Fin n => p ≠ u ∧ Collinear (Process.toZ u) (Process.toZ w) (Process.toZ p)),
      ∑ _p₂ ∈ Finset.univ.filter (fun p : Fin n × Fin n => p ≠ v ∧ Collinear (Process.toZ v) (Process.toZ w) (Process.toZ p)),
      ∑ _p₃ ∈ Finset.univ.filter (fun p : Fin n × Fin n => p ≠ x ∧ Collinear (Process.toZ x) (Process.toZ w) (Process.toZ p)),
        (C_pl / (n : ℝ)) ^ 3) ≤
      2000 * Real.sqrt 2 * C_pl ^ 3 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ) / R := by
  intro W_star
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEachW : ∀ w ∈ W_star,
      (∑ _p₁ ∈ Finset.univ.filter (fun p : Fin n × Fin n => p ≠ u ∧ Collinear (Process.toZ u) (Process.toZ w) (Process.toZ p)),
       ∑ _p₂ ∈ Finset.univ.filter (fun p : Fin n × Fin n => p ≠ v ∧ Collinear (Process.toZ v) (Process.toZ w) (Process.toZ p)),
       ∑ _p₃ ∈ Finset.univ.filter (fun p : Fin n × Fin n => p ≠ x ∧ Collinear (Process.toZ x) (Process.toZ w) (Process.toZ p)),
        (C_pl / (n : ℝ)) ^ 3) ≤
      (16 * Real.sqrt 2 * C_pl ^ 3) *
        ((1 : ℝ) / (rPair (Process.toZ u) (Process.toZ w) * rPair (Process.toZ v) (Process.toZ w) * rPair (Process.toZ x) (Process.toZ w))) := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨hNotCol, hwx, _⟩
    have huw : u ≠ w := fun h => hNotCol (by subst h; unfold Collinear; ring)
    have hvw : v ≠ w := fun h => hNotCol (by subst h; unfold Collinear; ring)
    have hxw : x ≠ w := hwx.symm
    have hC1 := card_collinear_offcenter_le_sqrt2_div_rPair huw
    have hC2 := card_collinear_offcenter_le_sqrt2_div_rPair hvw
    have hC3 := card_collinear_offcenter_le_sqrt2_div_rPair hxw
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
    have hR1NN : 0 ≤ 2 * Real.sqrt 2 * (n : ℝ) / rPair (Process.toZ u) (Process.toZ w) :=
      div_nonneg (by positivity) (rPair_nonneg _ _)
    have hR2NN : 0 ≤ 2 * Real.sqrt 2 * (n : ℝ) / rPair (Process.toZ v) (Process.toZ w) :=
      div_nonneg (by positivity) (rPair_nonneg _ _)
    have hProd12 := mul_le_mul hC1 hC2 (Nat.cast_nonneg _) hR1NN
    have hProd123 := mul_le_mul hProd12 hC3 (Nat.cast_nonneg _) (mul_nonneg hR1NN hR2NN)
    have hMul := mul_le_mul_of_nonneg_right hProd123 (by positivity : 0 ≤ (C_pl / (n : ℝ)) ^ 3)
    have hSq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hRHS :
        (2 * Real.sqrt 2 * (n : ℝ) / rPair (Process.toZ u) (Process.toZ w)) *
          (2 * Real.sqrt 2 * (n : ℝ) / rPair (Process.toZ v) (Process.toZ w)) *
          (2 * Real.sqrt 2 * (n : ℝ) / rPair (Process.toZ x) (Process.toZ w)) * (C_pl / (n : ℝ)) ^ 3 =
        (16 * Real.sqrt 2 * C_pl ^ 3) *
          ((1 : ℝ) / (rPair (Process.toZ u) (Process.toZ w) * rPair (Process.toZ v) (Process.toZ w) * rPair (Process.toZ x) (Process.toZ w))) := by
      field_simp [hnPos.ne']
      rw [hSq2]; ring
    have hLHS :
        ((Finset.univ.filter (fun p : Fin n × Fin n => p ≠ u ∧ Collinear (Process.toZ u) (Process.toZ w) (Process.toZ p))).card : ℝ) *
        (((Finset.univ.filter (fun p : Fin n × Fin n => p ≠ v ∧ Collinear (Process.toZ v) (Process.toZ w) (Process.toZ p))).card : ℝ) *
        (((Finset.univ.filter (fun p : Fin n × Fin n => p ≠ x ∧ Collinear (Process.toZ x) (Process.toZ w) (Process.toZ p))).card : ℝ) *
          (C_pl / (n : ℝ)) ^ 3)) =
        (((Finset.univ.filter (fun p : Fin n × Fin n => p ≠ u ∧ Collinear (Process.toZ u) (Process.toZ w) (Process.toZ p))).card : ℝ) *
          ((Finset.univ.filter (fun p : Fin n × Fin n => p ≠ v ∧ Collinear (Process.toZ v) (Process.toZ w) (Process.toZ p))).card : ℝ)) *
          ((Finset.univ.filter (fun p : Fin n × Fin n => p ≠ x ∧ Collinear (Process.toZ x) (Process.toZ w) (Process.toZ p))).card : ℝ) *
          (C_pl / (n : ℝ)) ^ 3 := by ring
    rw [hLHS]; exact hMul.trans_eq hRHS
  have hSubBox : W_star.image Process.toZ ⊆
      (gridBox n).filter (fun z => ¬ Collinear (Process.toZ u) (Process.toZ v) z ∧ z ≠ Process.toZ x ∧ R < rPair (Process.toZ x) z) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    rcases (Finset.mem_filter.mp hw).2 with ⟨hNC, hwx, hGt⟩
    exact Finset.mem_filter.mpr ⟨toZ_mem_gridBox w, hNC, fun h => hwx (toZ_injective h), hGt⟩
  have hSum3 :
      (∑ w ∈ W_star, (1 : ℝ) / (rPair (Process.toZ u) (Process.toZ w) * rPair (Process.toZ v) (Process.toZ w) * rPair (Process.toZ x) (Process.toZ w))) ≤
      125 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ) / R := by
    have hInj : Set.InjOn Process.toZ (W_star : Set (Fin n × Fin n)) := fun a _ b _ h => toZ_injective h
    calc _ = ∑ z ∈ W_star.image Process.toZ, (1 : ℝ) / (rPair (Process.toZ u) z * rPair (Process.toZ v) z * rPair (Process.toZ x) z) :=
          (Finset.sum_image (f := fun z => (1 : ℝ) / (rPair (Process.toZ u) z * rPair (Process.toZ v) z * rPair (Process.toZ x) z)) hInj).symm
      _ ≤ ∑ z ∈ (gridBox n).filter (fun z => ¬ Collinear (Process.toZ u) (Process.toZ v) z ∧ z ≠ Process.toZ x ∧ R < rPair (Process.toZ x) z),
            (1 : ℝ) / (rPair (Process.toZ u) z * rPair (Process.toZ v) z * rPair (Process.toZ x) z) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSubBox (fun z _ _ =>
            div_nonneg zero_le_one (mul_nonneg (mul_nonneg (rPair_nonneg _ _) (rPair_nonneg _ _)) (rPair_nonneg _ _)))
      _ ≤ 125 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ) / R :=
          lem_three_star n K hn hK (Process.toZ u) (Process.toZ v) (Process.toZ x) (toZ_mem_gridBox u) (toZ_mem_gridBox v) R hR
  calc _ ≤ ∑ w ∈ W_star, ((16 * Real.sqrt 2 * C_pl ^ 3) *
            ((1 : ℝ) / (rPair (Process.toZ u) (Process.toZ w) * rPair (Process.toZ v) (Process.toZ w) * rPair (Process.toZ x) (Process.toZ w)))) :=
          Finset.sum_le_sum hEachW
    _ = (16 * Real.sqrt 2 * C_pl ^ 3) *
          ∑ w ∈ W_star, (1 : ℝ) / (rPair (Process.toZ u) (Process.toZ w) * rPair (Process.toZ v) (Process.toZ w) * rPair (Process.toZ x) (Process.toZ w)) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (16 * Real.sqrt 2 * C_pl ^ 3) * (125 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ) / R) :=
          mul_le_mul_of_nonneg_left hSum3 (by positivity)
    _ = 2000 * Real.sqrt 2 * C_pl ^ 3 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ) / R := by ring

end NoThreeInLine.Closure
