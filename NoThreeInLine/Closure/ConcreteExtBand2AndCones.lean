import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteExtFourCycleAndForest

/-!
# Concrete `I_ext` Band-2 Line Tracking, Unified Cone-Jump Cap, and Full `I_ext` Composite Tail (`ConcreteExtBand2AndCones`)

Completes the actual `I_ext` discharge on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`
(ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Unified Off-Line Cone Jump Cap (`ruleExtConeJump`)**:
   - Proves `card_lineOffGeomDel_le_conePacking`: for ANY lattice line `primLinePts a z` (`z ≠ a`)
     and ANY off-line open point `b ∈ st.openSet` (`¬ Collinear a b z`),
     `|((st.openSet ∩ primLinePts a z) ∩ geometricBlocked st.placed b)| ≤ 1 + 4 * |K2|`;
   - Discharges `concretePaperSpecFull_coneJump_firstFailure_tail` (`≤ (N+1) * n⁶ * exp(2) * (1/4)^s`)
     via Level-2 cone packing (`conePairFinset` + `concrete_cone_weightSum_le`);
   - Proves deterministic pre-closure jump bound `B_geom = 1 + n^{0.014 * certEps0}` for BOTH
     Band-2 lines AND Band-1 lines (`card_line_geomBlocked_le_of_not_coneJump`)!
2. **Band-2 Corner-Grazing Cell Tail (`ruleExtBand2CornerGrazing`) & `hGraz` Discharge**:
   - Proves `card_band3KillerSet_inter_band2Line_le_gen`: on any Band-2 line `L = lineThroughPt d v`
     (`R0 < r ≤ RB2`), `band3KillerSet u ∩ band3KillerSet w` has **ZERO collinear overlap**
     (`p_col_max = 0`), yielding a super-polynomial `(1/4)^s` tail for `ruleExtBand2CornerGrazing`
     via `concretePaperSpecFull_mixed_packing_tail_sharp` (`T_pl = ∅`);
   - Discharges `hGraz` of `ConcreteExtTail.concretePaperSpecFull_band2_realHitProb_le_of_openBound`
     with `eps = n^{-0.0999 * certEps0}`!
3. **General Lattice-Line-Cell Chord Bound & Band-2 `hSubstGeom` + `hLamSum`**:
   - Generalizes `card_refinedCell_inter_band1Line_le` to ANY primitive direction `d` and point `v`:
     `|(cellPts c ∩ lineThroughPt d v)| ≤ lambdaLine (1_{poly(c)}) d (v.1/n) (v.2/n) * n + 1`;
   - Uses `MetzlerRiccati.substantial_additive_absorption` and `certScheduleBaseActual.uMax = 165000`
     (`1.03125 × 160000`) to discharge `hSubstGeom`, `hLamNN`, and `hLamSum` (`≤ uMax / r`)!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical MeasureTheory intervalIntegral
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Unified Off-Line Cone Jump Cap (`ruleExtConeJump`) -/

private lemma sub_toZ_ne_zero_b2 {n : ℕ} {a b : Fin n × Fin n} (h : a ≠ b) :
    ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ)) ≠ (0, 0) := by
  intro h0
  apply h
  have h1 : (b.1 : ℤ) = (a.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
  have h2 : (b.2 : ℤ) = (a.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
  exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))

private lemma collinear_symm_13_b2 {a b c : ℤ × ℤ} (h : Collinear a b c) : Collinear a c b := by
  unfold Collinear at h ⊢; linarith

private lemma collinear_symm_12_b2 {a b c : ℤ × ℤ} (h : Collinear a b c) : Collinear b a c := by
  unfold Collinear at h ⊢; linarith

private lemma collinear_trans_pair_b2 {x y u v : ℤ × ℤ} (hxy : x ≠ y)
    (hu : Collinear x y u) (hv : Collinear x y v) :
    Collinear u v x ∧ Collinear u v y := by
  unfold Collinear at hu hv ⊢
  have hNe : y.1 - x.1 ≠ 0 ∨ y.2 - x.2 ≠ 0 := by
    by_contra h; push Not at h
    exact hxy (Prod.ext (by omega) (by omega))
  have hIdX1 : (y.1 - x.1) * ((v.1 - u.1) * (x.2 - u.2) - (v.2 - u.2) * (x.1 - u.1)) =
      (u.1 - x.1) * ((y.1 - x.1) * (v.2 - x.2) - (y.2 - x.2) * (v.1 - x.1)) -
      (v.1 - x.1) * ((y.1 - x.1) * (u.2 - x.2) - (y.2 - x.2) * (u.1 - x.1)) := by ring
  have hIdX2 : (y.2 - x.2) * ((v.1 - u.1) * (x.2 - u.2) - (v.2 - u.2) * (x.1 - u.1)) =
      (u.2 - x.2) * ((y.1 - x.1) * (v.2 - x.2) - (y.2 - x.2) * (v.1 - x.1)) -
      (v.2 - x.2) * ((y.1 - x.1) * (u.2 - x.2) - (y.2 - x.2) * (u.1 - x.1)) := by ring
  have hIdY1 : (y.1 - x.1) * ((v.1 - u.1) * (y.2 - u.2) - (v.2 - u.2) * (y.1 - u.1)) =
      (u.1 - y.1) * ((y.1 - x.1) * (v.2 - x.2) - (y.2 - x.2) * (v.1 - x.1)) -
      (v.1 - y.1) * ((y.1 - x.1) * (u.2 - x.2) - (y.2 - x.2) * (u.1 - x.1)) := by ring
  have hIdY2 : (y.2 - x.2) * ((v.1 - u.1) * (y.2 - u.2) - (v.2 - u.2) * (y.1 - u.1)) =
      (u.2 - y.2) * ((y.1 - x.1) * (v.2 - x.2) - (y.2 - x.2) * (v.1 - x.1)) -
      (v.2 - y.2) * ((y.1 - x.1) * (u.2 - x.2) - (y.2 - x.2) * (u.1 - x.1)) := by ring
  have hhu : (y.1 - x.1) * (u.2 - x.2) - (y.2 - x.2) * (u.1 - x.1) = 0 := by linarith
  have hhv : (y.1 - x.1) * (v.2 - x.2) - (y.2 - x.2) * (v.1 - x.1) = 0 := by linarith
  rw [hhu, hhv] at hIdX1 hIdX2 hIdY1 hIdY2
  rcases hNe with h1 | h2
  · have hx0 : (v.1 - u.1) * (x.2 - u.2) - (v.2 - u.2) * (x.1 - u.1) = 0 :=
      (mul_eq_zero.mp (by linarith [hIdX1])).resolve_left h1
    have hy0 : (v.1 - u.1) * (y.2 - u.2) - (v.2 - u.2) * (y.1 - u.1) = 0 :=
      (mul_eq_zero.mp (by linarith [hIdY1])).resolve_left h1
    exact ⟨by linarith, by linarith⟩
  · have hx0 : (v.1 - u.1) * (x.2 - u.2) - (v.2 - u.2) * (x.1 - u.1) = 0 :=
      (mul_eq_zero.mp (by linarith [hIdX2])).resolve_left h2
    have hy0 : (v.1 - u.1) * (y.2 - u.2) - (v.2 - u.2) * (y.1 - u.1) = 0 :=
      (mul_eq_zero.mp (by linarith [hIdY2])).resolve_left h2
    exact ⟨by linarith, by linarith⟩

/-- Uniqueness of intersection of `L(p, b)` with `L(a, z)` when `p ≠ b`, `z ≠ a`, and `b ∉ L(a, z)`. -/
lemma unique_inter_line_offPt {a z b p u₁ u₂ : ℤ × ℤ}
    (hza : z ≠ a) (hpb : p ≠ b) (hNC : ¬ Collinear a b z)
    (hL1 : Collinear a z u₁) (hL2 : Collinear a z u₂)
    (hP1 : Collinear p b u₁) (hP2 : Collinear p b u₂) :
    u₁ = u₂ := by
  by_contra hne
  have ⟨hA, hZ⟩ := collinear_trans_pair_b2 hza.symm hL1 hL2
  have ⟨_, hB⟩ := collinear_trans_pair_b2 hpb hP1 hP2
  have ⟨h1, _⟩ := collinear_trans_pair_b2 hne hB hA
  have ⟨h2, _⟩ := collinear_trans_pair_b2 hne hB hZ
  have hba : b ≠ a := fun h => hNC (by subst h; unfold Collinear; ring)
  -- `Collinear b u₁ a`? Actually `h1 : Collinear b a u₁`, `h2 : Collinear b z u₁`?
  -- Wait: `collinear_trans_pair_b2 hne hA hB` gives `Collinear a b u₁ ∧ Collinear a b u₂` directly!
  have hAB := collinear_trans_pair_b2 hne hA hB
  have hAZ := collinear_trans_pair_b2 hne hA hZ
  have hU1 : Collinear a b u₁ := hAB.1
  have hU2 : Collinear a b u₂ := hAB.2
  have hZ1 : Collinear a z u₁ := hL1
  -- Direct 3-point collinearity from `u₁ ≠ u₂` on line `(u₁, u₂)` containing `a, b, z`!
  apply hNC
  unfold Collinear at hA hB hZ ⊢
  have hU : u₂.1 - u₁.1 ≠ 0 ∨ u₂.2 - u₁.2 ≠ 0 := by
    by_contra h; push Not at h; exact hne (Prod.ext (by omega) (by omega))
  have hId1 : (u₂.1 - u₁.1) * ((b.1 - a.1) * (z.2 - a.2) - (b.2 - a.2) * (z.1 - a.1)) =
      (b.1 - a.1) * ((u₂.1 - u₁.1) * (z.2 - u₁.2) - (u₂.2 - u₁.2) * (z.1 - u₁.1)) -
      (z.1 - a.1) * ((u₂.1 - u₁.1) * (b.2 - u₁.2) - (u₂.2 - u₁.2) * (b.1 - u₁.1)) +
      (z.1 - b.1) * ((u₂.1 - u₁.1) * (a.2 - u₁.2) - (u₂.2 - u₁.2) * (a.1 - u₁.1)) := by ring
  have hId2 : (u₂.2 - u₁.2) * ((b.1 - a.1) * (z.2 - a.2) - (b.2 - a.2) * (z.1 - a.1)) =
      (b.2 - a.2) * ((u₂.1 - u₁.1) * (z.2 - u₁.2) - (u₂.2 - u₁.2) * (z.1 - u₁.1)) -
      (z.2 - a.2) * ((u₂.1 - u₁.1) * (b.2 - u₁.2) - (u₂.2 - u₁.2) * (b.1 - u₁.1)) +
      (z.2 - b.2) * ((u₂.1 - u₁.1) * (a.2 - u₁.2) - (u₂.2 - u₁.2) * (a.1 - u₁.1)) := by ring
  have hA0 : (u₂.1 - u₁.1) * (a.2 - u₁.2) - (u₂.2 - u₁.2) * (a.1 - u₁.1) = 0 := by linarith
  have hB0 : (u₂.1 - u₁.1) * (b.2 - u₁.2) - (u₂.2 - u₁.2) * (b.1 - u₁.1) = 0 := by linarith
  have hZ0 : (u₂.1 - u₁.1) * (z.2 - u₁.2) - (u₂.2 - u₁.2) * (z.1 - u₁.1) = 0 := by linarith
  rw [hA0, hB0, hZ0] at hId1 hId2
  rcases hU with hU1 | hU2
  · have hP0 : (u₂.1 - u₁.1) * ((b.1 - a.1) * (z.2 - a.2) - (b.2 - a.2) * (z.1 - a.1)) = 0 := by
      linarith [hId1]
    have hZ' := (mul_eq_zero.mp hP0).resolve_left hU1; linarith
  · have hP0 : (u₂.2 - u₁.2) * ((b.1 - a.1) * (z.2 - a.2) - (b.2 - a.2) * (z.1 - a.1)) = 0 := by
      linarith [hId2]
    have hZ' := (mul_eq_zero.mp hP0).resolve_left hU2; linarith

/-- Geometric deletions caused on `primLinePts a z` by placing `b`. -/
noncomputable def lineOffGeomDel {n : ℕ} (S V : Finset (Fin n × Fin n))
    (a b z : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  (V ∩ primLinePts a z) ∩ geometricBlocked S b

/-- **UNIFIED OFF-LINE CONE JUMP RULE (`ruleExtConeJump`)**:
    Fires iff some line `primLinePts a z` (`z ≠ a`) and off-line open vertex `b ∈ st.openSet`
    (`¬ Collinear a b z`) have more than `n^{0.014 * certEps0}` geometric deletions on `L(a, z)`. -/
noncomputable def ruleExtConeJump {n : ℕ} (R0 : ℕ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))) :=
  fun k pref =>
    let st := pref (Fin.last k.1)
    ∃ a b z : Fin n × Fin n,
      z ≠ a ∧ b ∈ st.openSet ∧
      ¬ Collinear (Process.toZ a) (Process.toZ b) (Process.toZ z) ∧
      ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) <
        ((lineOffGeomDel st.placed st.openSet a b z).card : ℝ)

/-- **EXACT DETERMINISTIC CONE-JUMP PACKING REDUCTION (`card_lineOffGeomDel_le_conePacking`)**:
    For any `Disjoint S V`, `z ≠ a`, `b ∈ V`, `¬ Collinear a b z`, and ANY maximal disjoint packing
    `K2 ⊆ conePairFinset n a b z` of realized pairs `(u, p)` (`p ∈ S, u ∈ V`):
    `|(V ∩ primLinePts a z) ∩ geometricBlocked S b| ≤ 1 + 4 * |K2|`! -/
theorem card_lineOffGeomDel_le_conePacking {n : ℕ} {S V : Finset (Fin n × Fin n)}
    (hDisj : Disjoint S V) {a b z : Fin n × Fin n}
    (hza : z ≠ a) (hbV : b ∈ V)
    (hNC : ¬ Collinear (Process.toZ a) (Process.toZ b) (Process.toZ z))
    (K2 : Finset {t // t ∈ conePairFinset n a b z})
    (hHits : ∀ t : {t // t ∈ conePairFinset n a b z},
      t.1.2 ∈ S → t.1.1 ∈ V → ∃ k ∈ K2, ¬ Disjoint (pairSupp t.1) (pairSupp k.1)) :
    (lineOffGeomDel S V a b z).card ≤ 1 + 4 * K2.card := by
  set W := lineOffGeomDel S V a b z
  set B : Finset (Fin n × Fin n) := K2.biUnion (fun t => pairSupp t.1)
  have hBCard : B.card ≤ 2 * K2.card :=
    card_biUnion_supp_le K2 (fun t => pairSupp t.1) 2 (fun t _ => Finset.card_le_two)
  have hbNotS : b ∉ S := Finset.disjoint_right.mp hDisj hbV
  -- Split `W` into `{a}`, `W ∩ B`, and `W_p` (where `u ≠ a, u ∉ B`, so its witness `p ∈ S` must lie in `B`!).
  set W_p := (W.erase a).filter fun u => u ∉ B
  have hCover : W ⊆ {a} ∪ (W ∩ B) ∪ W_p := by
    intro u hu
    by_cases hua : u = a
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr hua))
    · by_cases huB : u ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, huB⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hua, hu⟩, huB⟩)
  -- For every `u ∈ W_p`, extract a witness `p ∈ S ∩ B` with `Collinear p b u`!
  have hWit : ∀ u ∈ W_p, ∃ p ∈ B, p ≠ b ∧ Collinear (Process.toZ p) (Process.toZ b) (Process.toZ u) := by
    intro u hu
    have huErase := (Finset.mem_filter.mp hu).1
    have hua : u ≠ a := (Finset.mem_erase.mp huErase).1
    have huW : u ∈ W := (Finset.mem_erase.mp huErase).2
    have huNotB : u ∉ B := (Finset.mem_filter.mp hu).2
    have huV : u ∈ V := (Finset.mem_inter.mp (Finset.mem_inter.mp huW).1).1
    have huLine : u ∈ primLinePts a z := (Finset.mem_inter.mp (Finset.mem_inter.mp huW).1).2
    have hColAZU : Collinear (Process.toZ a) (Process.toZ z) (Process.toZ u) :=
      (Finset.mem_filter.mp huLine).2
    have hGeo := (Finset.mem_filter.mp (Finset.mem_inter.mp huW).2).2
    rcases hGeo with hEqUB | ⟨p, hpS, hColPBU⟩
    · exfalso; subst hEqUB; exact hNC (collinear_symm_13_b2 hColAZU)
    · have hpb : p ≠ b := fun h => hbNotS (h ▸ hpS)
      have hpu : p ≠ u := fun h => Finset.disjoint_left.mp hDisj hpS (h ▸ huV)
      have hNCu : ¬ Collinear (Process.toZ a) (Process.toZ b) (Process.toZ u) := by
        intro hC
        have hEq := unique_inter_line_offPt
          (fun h => hza (toZ_injective h))
          (fun h => hNC (by
            have : a = b := toZ_injective h; subst this; unfold Collinear; ring))
          hNC (by unfold Collinear; ring : Collinear (Process.toZ a) (Process.toZ z) (Process.toZ a))
          hColAZU
          (by unfold Collinear; ring : Collinear (Process.toZ a) (Process.toZ b) (Process.toZ a))
          hC
        exact hua (toZ_injective hEq.symm)
      have hPairMem : (u, p) ∈ conePairFinset n a b z :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNCu,
          collinear_symm_13_b2 (collinear_symm_12_b2 hColAZU), hpb,
          collinear_symm_13_b2 hColPBU, hpu⟩
      rcases hHits ⟨(u, p), hPairMem⟩ hpS huV with ⟨k, hkK2, hNotDisj⟩
      rw [Finset.not_disjoint_iff] at hNotDisj
      rcases hNotDisj with ⟨x, hx1, hx2⟩
      have hxB : x ∈ B := Finset.mem_biUnion.mpr ⟨k, hkK2, hx2⟩
      unfold pairSupp at hx1
      rcases Finset.mem_union.mp hx1 with hxP | hxU
      · have hxp : x = p := Finset.mem_singleton.mp hxP
        exact ⟨p, hxp ▸ hxB, hpb, hColPBU⟩
      · have hxu : x = u := Finset.mem_singleton.mp hxU
        exact absurd (hxu ▸ hxB) huNotB
  -- Inject `W_p` into `B` via `pOf u`: uniqueness of `L(p, b) ∩ L(a, z)`!
  let pOf : Fin n × Fin n → Fin n × Fin n := fun u =>
    if h : u ∈ W_p then Classical.choose (hWit u h) else a
  have hWpCard : W_p.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn pOf ?_ ?_
    · intro u hu
      have hu' : u ∈ W_p := Finset.mem_coe.mp hu
      dsimp only [pOf]; rw [dif_pos hu']
      exact (Classical.choose_spec (hWit u hu')).1
    · intro u₁ hu₁ u₂ hu₂ hEq
      have hu₁' : u₁ ∈ W_p := Finset.mem_coe.mp hu₁
      have hu₂' : u₂ ∈ W_p := Finset.mem_coe.mp hu₂
      have h1 := Classical.choose_spec (hWit u₁ hu₁')
      have h2 := Classical.choose_spec (hWit u₂ hu₂')
      dsimp only [pOf] at hEq
      rw [dif_pos hu₁', dif_pos hu₂'] at hEq
      rw [hEq] at h1
      have hL1 : Collinear (Process.toZ a) (Process.toZ z) (Process.toZ u₁) :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp
          (Finset.mem_erase.mp (Finset.mem_filter.mp hu₁').1).2).1).2).2
      have hL2 : Collinear (Process.toZ a) (Process.toZ z) (Process.toZ u₂) :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp
          (Finset.mem_erase.mp (Finset.mem_filter.mp hu₂').1).2).1).2).2
      exact toZ_injective (unique_inter_line_offPt
        (fun h => hza (toZ_injective h))
        (fun h => h2.2.1 (toZ_injective h))
        hNC hL1 hL2 h1.2.2 h2.2.2)
  have hWInterCard : (W ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  calc W.card
      ≤ ({a} ∪ (W ∩ B) ∪ W_p).card := Finset.card_le_card hCover
    _ ≤ ({a} ∪ (W ∩ B)).card + W_p.card := Finset.card_union_le _ _
    _ ≤ ({a} : Finset (Fin n × Fin n)).card + (W ∩ B).card + W_p.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 1 + B.card + B.card := by
        rw [Finset.card_singleton]; omega
    _ ≤ 1 + 4 * K2.card := by omega

/-- **SUPER-POLYNOMIAL FIRST-FAILURE TAIL FOR `ruleExtConeJump`**
    (`≤ (N + 1) * n⁶ * exp(2) * (1/4)^s`, reusing the exact Level-2 cone packing calibration!): -/
theorem concretePaperSpecFull_coneJump_firstFailure_tail
    {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) (hR0RB2 : R0 ≤ RB2)
    (C0 uMax eta1 : ℝ)
    (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (hEta : 0 ≤ eta1)
    (hBand2Sharp : 20 * C0 * uMax * eta1 * certMass ≤ (1 / 100000 : ℝ) * certEps0)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {c_cell Q_min p_col_max M_4cyc E_b3 : ℝ}
    (hcCell : 0 < c_cell) (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max)
    (hM40 : 0 ≤ M_4cyc) (hExpEB3 : Real.exp E_b3 ≤ 3)
    (hCal :
      let s := extMomentOrder n
      let M_lv : ℝ := (n : ℝ) ^ ((7 / 1000 : ℝ) * certEps0)
      let C_pl : ℝ := (8 / c_cell) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0))
      let W₂ : ℝ := 2 * Real.sqrt 2 * C_pl * (tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 8)
      let h_site_max : ℝ := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))
      (s : ℝ) < M_lv ∧
      W₂ / (M_lv - (s : ℝ)) ≤ 1 / 4 ∧
      1 + 4 * M_lv ≤ (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) ∧
      (((s * 2 : ℕ) : ℝ) * (((s * 3 : ℕ) : ℝ) * h_site_max)) ≤ 1 ∧
      ((Nat.floor (certMass * (n : ℝ)) : ℝ) *
        ((((s * 3 : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ 1)
    (hGoodAll : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      ∀ ω, j < prefixStop rStop ω →
        let hn : 0 < n := by omega
        let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
        let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
        st.aborted = false ∧
        (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
        (∀ u, spec.pSub j u ≤ 1) ∧
        (∀ z, (∑ c ∈ spec.A_cur j,
            if z ∈ st.openSet ∩ spec.cellPts c then
              spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
            else 0) ≤ extPStep hn R0 M_dir RB2 C0 uMax eta1 c_cell j z) ∧
        (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
          RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
            (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
        (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
          ((allFourCycleMidpoints R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc))
    (h_lo : ℕ → (Fin n × Fin n) → ℝ)
    (hh0 : ∀ j < Nat.floor (certMass * (n : ℝ)), ∀ u, 0 ≤ h_lo j u)
    (hhMax : ∀ j < Nat.floor (certMass * (n : ℝ)), ∀ u,
      h_lo j u ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))
    (hHazB3 : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
      (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      j < prefixStop rStop ω →
      let hn : 0 < n := by omega
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      ∀ u ∈ st.openSet, h_lo j u ≤ band3DelProb spec j st u + pSubLive spec j u)
    (hCancel : ∀ (j : ℕ) (_hj : j < Nat.floor (certMass * (n : ℝ)))
      (c : PaperRefinedCell R0),
      c ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j →
      ∀ z ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c,
        Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)) ≤
          Real.exp E_b3 *
            Real.exp (20 * C0 * uMax * eta1 * ((j : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 j c) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let s := extMomentOrder n
    μ.probOf (fun ω => prefixStop (ruleExtConeJump R0) ω ≤ N ∧
        prefixStop (ruleExtConeJump R0) ω ≤ prefixStop rStop ω) ≤
      (((N + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 6) * Real.exp 2) * ((1 / 4 : ℝ) ^ s) := by
  intro hn N spec μ s
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases hCal with ⟨hSltM, hRat2, hComb2, hSelfCap, hPairCap⟩
  set M_lv : ℝ := (n : ℝ) ^ ((7 / 1000 : ℝ) * certEps0)
  set C_pl : ℝ := (8 / c_cell) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0))
  set W₂ : ℝ := 2 * Real.sqrt 2 * C_pl * (tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 8)
  set h_site_max : ℝ := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))
  have hSiteMaxNN : 0 ≤ h_site_max := by
    dsimp only [h_site_max]; unfold certAlphaDiscDerivMax
    have := Real.log_nonneg hn1; positivity
  have hCplNN : 0 ≤ C_pl := by dsimp only [C_pl]; positivity
  -- Auxiliary invariant rule `rDisj` (identical to `prefixStop rStop` on every positive-probability path).
  let rDisj : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
    fun k pref => ¬ Disjoint (pref (Fin.last k.1)).placed (pref (Fin.last k.1)).openSet
  let rStop' : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N := orFailureRule rStop rDisj
  have hStopEqPos : ∀ ω, 0 < μ.prob ω → prefixStop rStop' ω = prefixStop rStop ω := by
    intro ω hPos
    dsimp only [rStop']
    rw [prefixStop_orFailureRule]
    have hInf : prefixStop rDisj ω = N + 1 := by
      have hLe : prefixStop rDisj ω ≤ N + 1 := by
        unfold prefixStop firstFailure; dsimp only
        split_ifs with h
        · exact le_of_lt (Finset.min' _ h).2
        · exact le_rfl
      by_contra hNe
      have hLeN : prefixStop rDisj ω ≤ N := by omega
      rcases (firstFailure_le_iff (fun m => rDisj m (pathPrefix ω m))
        ⟨prefixStop rDisj ω, Nat.lt_succ_of_le hLeN⟩).mp le_rfl with ⟨j, _, hFail⟩
      have hPt : pathPrefix ω j (Fin.last j.1) = ω j := by unfold pathPrefix; congr 1
      have hInv := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hPos).2.2 j.1 (Nat.le_of_lt_succ j.2)
      have hFin : (⟨j.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ j.2)⟩ : Fin (N + 1)) = j := Fin.ext rfl
      have hD : Disjoint (ω j).placed (ω j).openSet := (hFin ▸ hInv.2.1).symm
      exact hFail (by rwa [hPt])
    rw [hInf]
    have hLe : prefixStop rStop ω ≤ N + 1 := by
      unfold prefixStop firstFailure; dsimp only
      split_ifs with h
      · exact le_of_lt (Finset.min' _ h).2
      · exact le_rfl
    exact min_eq_left hLe
  have hPlSum : ∀ k ≤ N, ∀ z : Fin n × Fin n,
      (∑ j ∈ Finset.range k,
        extPStep hn R0 M_dir RB2 C0 uMax eta1 c_cell j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z))) ≤
      C_pl / (n : ℝ) := by
    intro k hkN z
    have hBase := sum_extPStep_mul_exp_neg_hlo_le hn R0 M_dir RB2 hC0 huMax hEta
      hcCell hExpEB3 h_lo hCancel hkN z
    have hPowLe : ((n : ℝ) ^ (20 * C0 * uMax * eta1 * certMass)) ≤
        ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hBand2Sharp
    calc _ ≤ ((8 / c_cell) * ((n : ℝ) ^ (20 * C0 * uMax * eta1 * certMass))) / (n : ℝ) := hBase
      _ ≤ C_pl / (n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPowLe (by positivity)) hnPos.le
  have hGoodStep' : ∀ (k : ℕ) (hkN : k ≤ N) (j : ℕ) (hj : j < k) (ω), j < prefixStop rStop' ω →
      let st := ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hkN).le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
      (∀ u, spec.pSub j u ≤ 1) ∧
      (∀ z, (∑ c ∈ spec.A_cur j,
          if z ∈ st.openSet ∩ spec.cellPts c then
            spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
          else 0) ≤ extPStep hn R0 M_dir RB2 C0 uMax eta1 c_cell j z) ∧
      (∀ u ∈ st.openSet, h_lo j u ≤ band3DelProb spec j st u + pSubLive spec j u) ∧
      (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
        RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
          (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
      (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
        ((fourCycleMidpoints RB2 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc) := by
    intro k hkN j hj ω hjI'
    have hjN : j < N := lt_of_lt_of_le hj hkN
    have hjI : j < prefixStop rStop ω := by
      dsimp only [rStop'] at hjI'; rw [prefixStop_orFailureRule] at hjI'
      exact lt_of_lt_of_le hjI' (min_le_left _ _)
    have hjDisj : Disjoint (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).placed
        (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet := by
      by_contra hND
      have hLe : prefixStop rStop' ω ≤ j := by
        dsimp only [rStop']; rw [prefixStop_orFailureRule]
        refine le_trans (min_le_right _ _) ?_
        have hF : rDisj ⟨j, Nat.lt_succ_of_le hjN.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) := by
          dsimp only [rDisj]
          have hPt : pathPrefix ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ (Fin.last j) =
              ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ := by unfold pathPrefix; congr 1
          rwa [hPt]
        exact (firstFailure_le_iff (fun m => rDisj m (pathPrefix ω m)) ⟨j, Nat.lt_succ_of_le hjN.le⟩).mpr
          ⟨⟨j, Nat.lt_succ_of_le hjN.le⟩, le_rfl, hF⟩
      omega
    rcases hGoodAll j hjN ω hjI with ⟨hNA, hQGe, hSub1, hPStep, hColAll, hM4All⟩
    refine ⟨hNA, hQGe, hSub1, hPStep, hHazB3 j hjN ω hjI, hColAll, ?_⟩
    intro u hu v hv huv
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card
      (fourCycleMidpoints_subset_all hR0RB2 hjDisj hu hv))) (hM4All u hu v hv huv)
  -- Maximal disjoint packing `K2Of` of realized pairs in `conePairFinset n a b z`:
  let K2Of (k : Fin (N + 1)) (a b z : Fin n × Fin n)
      (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :
      Finset {t // t ∈ conePairFinset n a b z} :=
    maximalDisjointPacking
      (Finset.univ.filter fun t : {t // t ∈ conePairFinset n a b z} =>
        t.1.2 ∈ (ω k).placed ∧ t.1.1 ∈ (ω k).openSet)
      (fun t => pairSupp t.1)
      (fun t _ => ⟨t.1.1, by unfold pairSupp; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩)
  -- Level-2 probability bound for each `(k, a, b, z)` with `z ≠ a ∧ ¬ Collinear a b z`:
  have hProbL2 : ∀ (k : Fin (N + 1)) (a b z : Fin n × Fin n),
      z ≠ a → ¬ Collinear (Process.toZ a) (Process.toZ b) (Process.toZ z) →
      μ.probOf (fun ω => k.1 ≤ prefixStop rStop' ω ∧ M_lv ≤ ((K2Of k a b z ω).card : ℝ)) ≤
        Real.exp 2 * ((1 / 4 : ℝ) ^ s) := by
    intro k a b z hza hNCz
    have hkN : k.1 ≤ N := Nat.le_of_lt_succ k.2
    let F2 := {t // t ∈ conePairFinset n a b z}
    let plOf2 : F2 → Finset (Fin n × Fin n) := fun f => {f.1.2}
    let opOf2 : F2 → Finset (Fin n × Fin n) := fun f => {f.1.1}
    have hDisj2 : ∀ f : F2, Disjoint (plOf2 f) (opOf2 f) := fun f =>
      Finset.disjoint_singleton.mpr (Finset.mem_filter.mp f.2).2.2.2.2.2
    have hWeight2 :
        (∑ f : F2,
          (∏ x ∈ opOf2 f, Real.exp (-(∑ j ∈ Finset.range k.1, h_lo j x))) *
          (∏ y ∈ plOf2 f, ∑ j ∈ Finset.range k.1,
            extPStep hn R0 M_dir RB2 C0 uMax eta1 c_cell j y *
              Real.exp (-(∑ i ∈ Finset.range j, h_lo i y)))) ≤ W₂ := by
      have hTerm2 : ∀ f : F2,
          (∏ x ∈ opOf2 f, Real.exp (-(∑ j ∈ Finset.range k.1, h_lo j x))) *
          (∏ y ∈ plOf2 f, ∑ j ∈ Finset.range k.1,
            extPStep hn R0 M_dir RB2 C0 uMax eta1 c_cell j y *
              Real.exp (-(∑ i ∈ Finset.range j, h_lo i y))) ≤
          C_pl / (n : ℝ) := by
        intro f
        have hOpLe : (∏ x ∈ opOf2 f, Real.exp (-(∑ j ∈ Finset.range k.1, h_lo j x))) ≤ 1 := by
          dsimp only [opOf2]; rw [Finset.prod_singleton]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun j hj =>
            hh0 j (lt_of_lt_of_le (Finset.mem_range.mp hj) hkN) f.1.1))
        have hPlLe : (∏ y ∈ plOf2 f, ∑ j ∈ Finset.range k.1,
              extPStep hn R0 M_dir RB2 C0 uMax eta1 c_cell j y *
                Real.exp (-(∑ i ∈ Finset.range j, h_lo i y))) ≤ C_pl / (n : ℝ) := by
          dsimp only [plOf2]; rw [Finset.prod_singleton]; exact hPlSum k.1 hkN f.1.2
        calc _ ≤ 1 * (C_pl / (n : ℝ)) :=
              mul_le_mul hOpLe hPlLe (Finset.prod_nonneg fun y _ => Finset.sum_nonneg fun j _ =>
                mul_nonneg (extPStep_nonneg hn R0 M_dir RB2 hcCell j _) (Real.exp_pos _).le) zero_le_one
          _ = _ := one_mul _
      let Δ : ℤ × ℤ := ((z.1 : ℤ) - (a.1 : ℤ), (z.2 : ℤ) - (a.2 : ℤ))
      have hΔNe : Δ ≠ (0, 0) := sub_toZ_ne_zero_b2 hza.symm
      let e := primVec Δ
      have hePrim : IsPrimitiveVec e := isPrimitiveVec_primVec hΔNe
      have hP0 : det2 ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ)) e ≠ 0 := by
        intro h0; apply hNCz
        have hDet : det2 ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ)) Δ = 0 := by
          rw [← mul_primVec_eq Δ, det2_smul_right, h0, mul_zero]
        exact (collinear_iff_det2_eq_zero _ _ _).mpr hDet
      let S_cone : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun w =>
          det2 e ((w.1 : ℤ) - (a.1 : ℤ), (w.2 : ℤ) - (a.2 : ℤ)) = 0 ∧
          (1 / 2 : ℝ) < rPair (Process.toZ b) (Process.toZ w)
      let P2 (w : Fin n × Fin n) : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun p => p ≠ b ∧ Collinear (Process.toZ b) (Process.toZ w) (Process.toZ p)
      have hSubCone : conePairFinset n a b z ⊆
          S_cone.biUnion (fun w => (P2 w).image (fun p₂ => (w, p₂))) := by
        intro ⟨w, p₂⟩ ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨hNCw, hCol1, hp2b, hCol2, _⟩
        have hwb : w ≠ b := fun h => hNCw (by subst h; unfold Collinear; ring)
        have hDetW : det2 e ((w.1 : ℤ) - (a.1 : ℤ), (w.2 : ℤ) - (a.2 : ℤ)) = 0 := by
          have hc := (collinear_iff_det2_eq_zero _ _ _).mp hCol1
          have hDetΔ : det2 Δ ((w.1 : ℤ) - (a.1 : ℤ), (w.2 : ℤ) - (a.2 : ℤ)) = 0 := by
            unfold Process.toZ at hc; unfold det2 at hc ⊢; dsimp only [Δ] at hc ⊢; linarith
          rw [← mul_primVec_eq Δ, det2_smul_left] at hDetΔ
          have hg : ((gcdVec Δ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (gcdVec_pos_of_ne_zero hΔNe).ne'
          exact (mul_eq_zero.mp hDetΔ).resolve_left hg
        have hrGtHalf : (1 / 2 : ℝ) < rPair (Process.toZ b) (Process.toZ w) := by
          have hDiffNe := sub_toZ_ne_zero_b2 hwb.symm
          have hPrimBW : IsPrimitiveVec (primVec ((w.1 : ℤ) - (b.1 : ℤ), (w.2 : ℤ) - (b.2 : ℤ))) :=
            isPrimitiveVec_primVec hDiffNe
          have hr1 : (1 : ℝ) ≤ (rInfVec (primVec ((w.1 : ℤ) - (b.1 : ℤ), (w.2 : ℤ) - (b.2 : ℤ))) : ℝ) := by
            have : 1 ≤ rInfVec (primVec ((w.1 : ℤ) - (b.1 : ℤ), (w.2 : ℤ) - (b.2 : ℤ))) := by
              unfold IsPrimitiveVec at hPrimBW; unfold rInfVec
              by_contra h0
              have h1 : (primVec ((w.1 : ℤ) - (b.1 : ℤ), (w.2 : ℤ) - (b.2 : ℤ))).1.natAbs = 0 := by omega
              have h2 : (primVec ((w.1 : ℤ) - (b.1 : ℤ), (w.2 : ℤ) - (b.2 : ℤ))).2.natAbs = 0 := by omega
              rw [h1, h2] at hPrimBW; simp at hPrimBW
            exact_mod_cast this
          have hGe := rInfVec_le_rEuclid (primVec ((w.1 : ℤ) - (b.1 : ℤ), (w.2 : ℤ) - (b.2 : ℤ)))
          unfold rPair Process.toZ; dsimp only; linarith
        refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hDetW, hrGtHalf⟩,
          Finset.mem_image.mpr ⟨p₂, Finset.mem_filter.mpr ⟨Finset.mem_univ p₂, hp2b,
            collinear_symm_13_b2 (collinear_symm_12_b2 (collinear_symm_13_b2 hCol2))⟩, rfl⟩⟩
      have hCardSub2 : ((conePairFinset n a b z).card : ℝ) * (C_pl / (n : ℝ)) ≤
          ∑ w ∈ S_cone, ∑ _p₂ ∈ P2 w, (C_pl / (n : ℝ)) := by
        have hNat : (conePairFinset n a b z).card ≤ ∑ w ∈ S_cone, (P2 w).card := by
          calc (conePairFinset n a b z).card
              ≤ (S_cone.biUnion (fun w => (P2 w).image (fun p₂ => (w, p₂)))).card :=
                Finset.card_le_card hSubCone
            _ ≤ ∑ w ∈ S_cone, ((P2 w).image (fun p₂ => (w, p₂))).card := Finset.card_biUnion_le
            _ ≤ ∑ w ∈ S_cone, (P2 w).card := Finset.sum_le_sum fun w _ => Finset.card_image_le
        have hEqSum : (∑ w ∈ S_cone, ∑ _p₂ ∈ P2 w, (C_pl / (n : ℝ))) =
            ((∑ w ∈ S_cone, (P2 w).card : ℕ) : ℝ) * (C_pl / (n : ℝ)) := by
          push_cast; simp_rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
        rw [hEqSum]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNat) (div_nonneg hCplNN hnPos.le)
      have hCone := concrete_cone_weightSum_le (by omega : 1 ≤ n) b (Process.toZ a) e
        (R := 1 / 2) (C_pl := C_pl) hePrim hP0 (by norm_num) hCplNN
      have hDetBound : (det2 ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ)) e).natAbs ≤ 4 * n ^ 2 := by
        have hMul := mul_primVec_eq Δ
        have hgPos : 1 ≤ gcdVec Δ := gcdVec_pos_of_ne_zero hΔNe
        have he1 : e.1.natAbs ≤ n := by
          have h1 : (gcdVec Δ : ℤ) * e.1 = Δ.1 := congrArg Prod.fst hMul
          have hAbs : gcdVec Δ * e.1.natAbs = Δ.1.natAbs := by
            have := congrArg Int.natAbs h1; simpa [Int.natAbs_mul] using this
          have hΔ1 : Δ.1.natAbs ≤ n := by dsimp only [Δ]; omega
          nlinarith
        have he2 : e.2.natAbs ≤ n := by
          have h2 : (gcdVec Δ : ℤ) * e.2 = Δ.2 := congrArg Prod.snd hMul
          have hAbs : gcdVec Δ * e.2.natAbs = Δ.2.natAbs := by
            have := congrArg Int.natAbs h2; simpa [Int.natAbs_mul] using this
          have hΔ2 : Δ.2.natAbs ≤ n := by dsimp only [Δ]; omega
          nlinarith
        have hb1 : ((b.1 : ℤ) - (a.1 : ℤ)).natAbs ≤ n := by omega
        have hb2 : ((b.2 : ℤ) - (a.2 : ℤ)).natAbs ≤ n := by omega
        unfold det2; dsimp only
        have hTri := Int.natAbs_sub_le (((b.1 : ℤ) - (a.1 : ℤ)) * e.2) (((b.2 : ℤ) - (a.2 : ℤ)) * e.1)
        rw [Int.natAbs_mul, Int.natAbs_mul] at hTri
        have hm1 : ((b.1 : ℤ) - (a.1 : ℤ)).natAbs * e.2.natAbs ≤ n * n := Nat.mul_le_mul hb1 he2
        have hm2 : ((b.2 : ℤ) - (a.2 : ℤ)).natAbs * e.1.natAbs ≤ n * n := Nat.mul_le_mul hb2 he1
        have hSq : n * n = n ^ 2 := (sq n).symm
        omega
      have hDetPos : 0 < (det2 ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ)) e).natAbs :=
        Int.natAbs_pos.mpr hP0
      have hDivTau : ((det2 ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ)) e).natAbs.divisors.card : ℝ) ≤
          (tauMax (4 * n ^ 2) : ℝ) := by
        exact_mod_cast (show (det2 ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ)) e).natAbs.divisors.card ≤
            tauMax (4 * n ^ 2) from by
          unfold tauMax
          exact Finset.le_sup (f := fun m : ℕ => m.divisors.card)
            (Finset.mem_Icc.mpr ⟨hDetPos, hDetBound⟩))
      have hrEucGe1 : (1 : ℝ) ≤ rEuclid e := by
        have hInf1 : 1 ≤ rInfVec e := by
          unfold IsPrimitiveVec at hePrim; unfold rInfVec
          by_contra h0
          have h1 : e.1.natAbs = 0 := by omega
          have h2 : e.2.natAbs = 0 := by omega
          rw [h1, h2] at hePrim; simp at hePrim
        exact le_trans (by exact_mod_cast hInf1) (rInfVec_le_rEuclid e)
      have hLogFactor : 1 / (1 / 2 : ℝ) + (4 * Real.log (n : ℝ) + 6) / rEuclid e ≤ 4 * Real.log (n : ℝ) + 8 := by
        have hNN : 0 ≤ 4 * Real.log (n : ℝ) + 6 := by have := Real.log_nonneg hn1; linarith
        linarith [div_le_self hNN hrEucGe1]
      calc (∑ f : F2, _)
          ≤ ∑ _f : F2, (C_pl / (n : ℝ)) := Finset.sum_le_sum fun f _ => hTerm2 f
        _ = ((conePairFinset n a b z).card : ℝ) * (C_pl / (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ ∑ w ∈ S_cone, ∑ _p₂ ∈ P2 w, (C_pl / (n : ℝ)) := hCardSub2
        _ ≤ 2 * Real.sqrt 2 * C_pl *
              ((det2 ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ)) e).natAbs.divisors.card : ℝ) *
              (1 / (1 / 2 : ℝ) + (4 * Real.log (n : ℝ) + 6) / rEuclid e) := hCone
        _ ≤ W₂ := by
            dsimp only [W₂]
            have hA := mul_le_mul_of_nonneg_left hDivTau (by positivity : 0 ≤ 2 * Real.sqrt 2 * C_pl)
            have hLFNN : 0 ≤ 1 / (1 / 2 : ℝ) + (4 * Real.log (n : ℝ) + 6) / rEuclid e := by
              have := Real.log_nonneg hn1; positivity
            exact mul_le_mul hA hLogFactor hLFNN (by positivity)
    have hPack := concretePaperSpecFull_mixed_packing_tail_sharp hn R0 M_dir RB2 C0 uMax eta1 rStop'
      plOf2 opOf2 hDisj2 1 2
      (fun f => by dsimp only [plOf2]; simp)
      (fun f => by dsimp only [plOf2, opOf2]; exact le_trans (Finset.card_union_le _ _) (by simp))
      (K2Of k a b z) hkN
      (fun ω f hf => by
        have hfR := maximalDisjointPacking_subset _ _ _ hf
        have hF := (Finset.mem_filter.mp hfR).2
        have hFin : (⟨k.1, Nat.lt_succ_of_le hkN⟩ : Fin (N + 1)) = k := Fin.ext rfl
        rw [hFin]
        exact ⟨Finset.singleton_subset_iff.mpr hF.1, Finset.singleton_subset_iff.mpr hF.2⟩)
      (fun ω => by
        have hP := maximalDisjointPacking_pairwiseDisjoint
          (Finset.univ.filter fun t : {t // t ∈ conePairFinset n a b z} =>
            t.1.2 ∈ (ω k).placed ∧ t.1.1 ∈ (ω k).openSet)
          (fun t => pairSupp t.1)
          (fun t _ => ⟨t.1.1, by unfold pairSupp; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩)
        intro x hx y hy hxy
        have hD := hP hx hy hxy
        have hEqS : ∀ f : F2, plOf2 f ∪ opOf2 f = pairSupp f.1 := fun f => by
          dsimp only [plOf2, opOf2]; unfold pairSupp; ext q; simp [or_comm]
        change Disjoint (plOf2 x ∪ opOf2 x) (plOf2 y ∪ opOf2 y)
        rw [hEqS x, hEqS y]; exact hD)
      (s := s) (extPStep hn R0 M_dir RB2 C0 uMax eta1 c_cell) h_lo
      (h_site_max := h_site_max) (Q_min := Q_min) (p_col_max := p_col_max)
      (M_4cyc := M_4cyc) (W_tot := W₂) (M := M_lv)
      hSltM hQPos hColNN hM40 hSiteMaxNN
      (fun j _ y => extPStep_nonneg hn R0 M_dir RB2 hcCell j y)
      (fun j hj y => hh0 j (lt_of_lt_of_le hj hkN) y)
      (fun j hj y => hhMax j (lt_of_lt_of_le hj hkN) y)
      (hGoodStep' k.1 hkN) hWeight2
    have hCpairLe : Real.exp (((s * 1 : ℕ) : ℝ) * (((s * 2 : ℕ) : ℝ) * h_site_max) +
        (k.1 : ℝ) * ((((s * 2 : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ Real.exp 2 := by
      apply Real.exp_le_exp.mpr
      have h1 : (((s * 1 : ℕ) : ℝ) * (((s * 2 : ℕ) : ℝ) * h_site_max)) ≤
          (((s * 2 : ℕ) : ℝ) * (((s * 3 : ℕ) : ℝ) * h_site_max)) := by
        have hs12 : ((s * 1 : ℕ) : ℝ) ≤ ((s * 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : s * 1 ≤ s * 2)
        have hs23 : ((s * 2 : ℕ) : ℝ) ≤ ((s * 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : s * 2 ≤ s * 3)
        exact mul_le_mul hs12 (mul_le_mul_of_nonneg_right hs23 hSiteMaxNN) (by positivity) (by positivity)
      have h2 : (k.1 : ℝ) * ((((s * 2 : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min)) ≤ 1 := by
        have hs23 : ((s * 2 : ℕ) : ℝ) ≤ ((s * 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : s * 2 ≤ s * 3)
        have hSq := pow_le_pow_left₀ (Nat.cast_nonneg _) hs23 2
        exact le_trans (mul_le_mul (Nat.cast_le.mpr hkN)
          (mul_le_mul_of_nonneg_right hSq (by positivity)) (by positivity) (Nat.cast_nonneg _)) hPairCap
      linarith only [h1, h2, hSelfCap]
    have hW2NN : 0 ≤ W₂ := by dsimp only [W₂]; have := Real.log_nonneg hn1; positivity
    have hPow2 : (W₂ / (M_lv - (s : ℝ))) ^ s ≤ (1 / 4 : ℝ) ^ s :=
      pow_le_pow_left₀ (div_nonneg hW2NN (sub_pos.mpr hSltM).le) hRat2 s
    exact le_trans hPack (mul_le_mul hCpairLe hPow2 (pow_nonneg (div_nonneg hW2NN (sub_pos.mpr hSltM).le) s)
      (Real.exp_pos _).le)
  -- Union bound over `(k, a, b, z)`:
  let Ev2 (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : Prop :=
    ∃ p : Fin (N + 1) × (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n),
      p.2.2.2 ≠ p.2.1 ∧ ¬ Collinear (Process.toZ p.2.1) (Process.toZ p.2.2.1) (Process.toZ p.2.2.2) ∧
      p.1.1 ≤ prefixStop rStop' ω ∧ M_lv ≤ ((K2Of p.1 p.2.1 p.2.2.1 p.2.2.2 ω).card : ℝ)
  have hMonoPos : μ.probOf (fun ω => prefixStop (ruleExtConeJump R0) ω ≤ N ∧
        prefixStop (ruleExtConeJump R0) ω ≤ prefixStop rStop ω) ≤ μ.probOf Ev2 := by
    unfold FinProbSpace.probOf
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hP : 0 < μ.prob ω
    · by_cases hL : prefixStop (ruleExtConeJump R0) ω ≤ N ∧
          prefixStop (ruleExtConeJump R0) ω ≤ prefixStop rStop ω
      · rw [if_pos hL]
        have hR : Ev2 ω := by
          rcases (firstFailure_le_iff (fun j => ruleExtConeJump R0 j (pathPrefix ω j))
            ⟨prefixStop (ruleExtConeJump R0) ω, Nat.lt_succ_of_le hL.1⟩).mp le_rfl with
            ⟨k, hkLeFin, a, b, z, hza, hbO, hNC, hGt⟩
          have hkI' : k.1 ≤ prefixStop rStop' ω := by
            rw [hStopEqPos ω hP]
            exact le_trans (Fin.le_iff_val_le_val.mp hkLeFin) hL.2
          have hPt : pathPrefix ω k (Fin.last k.1) = ω k := by unfold pathPrefix; congr 1
          rw [hPt] at hbO hGt
          have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hP).2.2 k.1 (Nat.le_of_lt_succ k.2)
          have hFin : (⟨k.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ k.2)⟩ : Fin (N + 1)) = k := Fin.ext rfl
          have hDisjK : Disjoint (ω k).placed (ω k).openSet := (hFin ▸ hInvSt.2.1).symm
          refine ⟨(k, a, b, z), hza, hNC, hkI', ?_⟩
          by_contra hLt; push Not at hLt
          have hCardNat := card_lineOffGeomDel_le_conePacking hDisjK hza hbO hNC (K2Of k a b z ω)
            (fun t hPl hOp => by
              rcases maximalDisjointPacking_hits
                (Finset.univ.filter fun u : {u // u ∈ conePairFinset n a b z} =>
                  u.1.2 ∈ (ω k).placed ∧ u.1.1 ∈ (ω k).openSet)
                (fun u => pairSupp u.1)
                (fun u _ => ⟨u.1.1, by unfold pairSupp; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hPl, hOp⟩) with ⟨x, hxU, hxT⟩
              rcases Finset.mem_biUnion.mp hxU with ⟨k₁, hk₁, hxK₁⟩
              exact ⟨k₁, hk₁, Finset.not_disjoint_iff.mpr ⟨x, hxT, hxK₁⟩⟩)
          have hCardR : ((lineOffGeomDel (ω k).placed (ω k).openSet a b z).card : ℝ) ≤
              1 + 4 * ((K2Of k a b z ω).card : ℝ) := by exact_mod_cast hCardNat
          have hLe : ((lineOffGeomDel (ω k).placed (ω k).openSet a b z).card : ℝ) ≤ 1 + 4 * M_lv := by
            linarith only [hCardR, hLt]
          exact not_lt_of_ge (le_trans hLe hComb2) hGt
        rw [if_pos hR]
      · rw [if_neg hL]; split_ifs; exact hP.le; exact le_rfl
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω)
      simp [h0]
  refine le_trans hMonoPos ?_
  calc μ.probOf Ev2
      ≤ ∑ p : Fin (N + 1) × (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n),
          μ.probOf (fun ω => p.2.2.2 ≠ p.2.1 ∧
            ¬ Collinear (Process.toZ p.2.1) (Process.toZ p.2.2.1) (Process.toZ p.2.2.2) ∧
            p.1.1 ≤ prefixStop rStop' ω ∧ M_lv ≤ ((K2Of p.1 p.2.1 p.2.2.1 p.2.2.2 ω).card : ℝ)) :=
        μ.probOf_exists_univ_le _
    _ ≤ ∑ _p : Fin (N + 1) × (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n),
          (Real.exp 2 * ((1 / 4 : ℝ) ^ s)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases hG : p.2.2.2 ≠ p.2.1 ∧ ¬ Collinear (Process.toZ p.2.1) (Process.toZ p.2.2.1) (Process.toZ p.2.2.2)
        · exact le_trans (μ.probOf_mono fun _ h => ⟨h.2.2.1, h.2.2.2⟩) (hProbL2 p.1 p.2.1 p.2.2.1 p.2.2.2 hG.1 hG.2)
        · have h0 : μ.probOf (fun ω => p.2.2.2 ≠ p.2.1 ∧
              ¬ Collinear (Process.toZ p.2.1) (Process.toZ p.2.2.1) (Process.toZ p.2.2.2) ∧
              p.1.1 ≤ prefixStop rStop' ω ∧ M_lv ≤ ((K2Of p.1 p.2.1 p.2.2.1 p.2.2.2 ω).card : ℝ)) = 0 := by
            unfold FinProbSpace.probOf
            refine Finset.sum_eq_zero fun ω _ => ?_
            split_ifs with h
            · exact absurd ⟨h.1, h.2.1⟩ hG
            · rfl
          rw [h0]; positivity
    _ = (((N + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 6) * Real.exp 2) * ((1 / 4 : ℝ) ^ s) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring

/-- **DETERMINISTIC PRE-CLOSURE LINE GEOMETRIC JUMP CAP FROM `¬ ruleExtConeJump`**:
    For ANY lattice line `L = latticeLinePts d ξ` (`d ≠ (0, 0)`), ANY subset `A ⊆ L`, ANY state `st`
    with `Disjoint st.placed st.openSet` and `¬ ruleExtConeJump`, and ANY open placement `w ∈ st.openSet`:
    - If `w ∉ L`, OR `st.placed ∩ L = ∅` (so `w` does NOT close `L`), then
      `|(st.openSet ∩ A) ∩ geometricBlocked st.placed w| ≤ 1 + n^{0.014 * certEps0}`!
    Covers BOTH Band-2 lines AND Band-1 lines! -/
theorem card_line_geomBlocked_le_of_not_coneJump {n R0 : ℕ}
    {d : ℤ × ℤ} (hd : d ≠ (0, 0)) (ξ : ℤ)
    {A : Finset (Fin n × Fin n)} (hAL : A ⊆ latticeLinePts d ξ)
    {k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)}
    {pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)}
    (hNotJump : ¬ ruleExtConeJump R0 k pref)
    {w : Fin n × Fin n} (hwO : w ∈ (pref (Fin.last k.1)).openSet)
    (hNoClose : w ∉ latticeLinePts d ξ ∨ (pref (Fin.last k.1)).placed ∩ latticeLinePts d ξ = ∅) :
    let st := pref (Fin.last k.1)
    (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤
      1 + ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) := by
  intro st
  have hPowNN : 0 ≤ (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  set L := latticeLinePts d ξ
  have hColL : ∀ a b c : Fin n × Fin n, a ∈ L → b ∈ L → c ∈ L →
      Collinear (Process.toZ a) (Process.toZ b) (Process.toZ c) := by
    intro a b c ha hb hc
    have h1 : d.1 * (a.2 : ℤ) - d.2 * (a.1 : ℤ) = ξ := (Finset.mem_filter.mp ha).2
    have h2 : d.1 * (b.2 : ℤ) - d.2 * (b.1 : ℤ) = ξ := (Finset.mem_filter.mp hb).2
    have h3 : d.1 * (c.2 : ℤ) - d.2 * (c.1 : ℤ) = ξ := (Finset.mem_filter.mp hc).2
    have hNe : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
      by_contra h; push Not at h; exact hd (Prod.ext h.1 h.2)
    unfold Collinear Process.toZ; dsimp only
    have hId1 : d.1 * (((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) -
        ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))) =
        ((b.1 : ℤ) - (a.1 : ℤ)) * (d.1 * (c.2 : ℤ) - d.2 * (c.1 : ℤ) - (d.1 * (a.2 : ℤ) - d.2 * (a.1 : ℤ))) -
        ((c.1 : ℤ) - (a.1 : ℤ)) * (d.1 * (b.2 : ℤ) - d.2 * (b.1 : ℤ) - (d.1 * (a.2 : ℤ) - d.2 * (a.1 : ℤ))) := by ring
    have hId2 : d.2 * (((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) -
        ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))) =
        ((b.2 : ℤ) - (a.2 : ℤ)) * (d.1 * (c.2 : ℤ) - d.2 * (c.1 : ℤ) - (d.1 * (a.2 : ℤ) - d.2 * (a.1 : ℤ))) -
        ((c.2 : ℤ) - (a.2 : ℤ)) * (d.1 * (b.2 : ℤ) - d.2 * (b.1 : ℤ) - (d.1 * (a.2 : ℤ) - d.2 * (a.1 : ℤ))) := by ring
    rw [h1, h2, h3] at hId1 hId2
    rcases hNe with hd1 | hd2
    · have hP0 : d.1 * (((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) -
          ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))) = 0 := by linarith [hId1]
      have := (mul_eq_zero.mp hP0).resolve_left hd1; linarith
    · have hP0 : d.2 * (((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) -
          ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))) = 0 := by linarith [hId2]
      have := (mul_eq_zero.mp hP0).resolve_left hd2; linarith
  have hMemLOfCol : ∀ a z p : Fin n × Fin n, a ∈ L → z ∈ L → z ≠ a →
      Collinear (Process.toZ a) (Process.toZ z) (Process.toZ p) → p ∈ L := by
    intro a z p ha hz hza hCol
    have h1 : d.1 * (a.2 : ℤ) - d.2 * (a.1 : ℤ) = ξ := (Finset.mem_filter.mp ha).2
    have h2 : d.1 * (z.2 : ℤ) - d.2 * (z.1 : ℤ) = ξ := (Finset.mem_filter.mp hz).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
    unfold Collinear Process.toZ at hCol; dsimp only at hCol
    have hDiffNe : (z.1 : ℤ) - (a.1 : ℤ) ≠ 0 ∨ (z.2 : ℤ) - (a.2 : ℤ) ≠ 0 := by
      by_contra h; push Not at h
      exact hza (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    have hId1 : ((z.1 : ℤ) - (a.1 : ℤ)) * (d.1 * (p.2 : ℤ) - d.2 * (p.1 : ℤ) - ξ) =
        d.1 * (((z.1 : ℤ) - (a.1 : ℤ)) * ((p.2 : ℤ) - (a.2 : ℤ)) - ((z.2 : ℤ) - (a.2 : ℤ)) * ((p.1 : ℤ) - (a.1 : ℤ))) +
        ((p.1 : ℤ) - (a.1 : ℤ)) * (d.1 * (z.2 : ℤ) - d.2 * (z.1 : ℤ) - (d.1 * (a.2 : ℤ) - d.2 * (a.1 : ℤ))) +
        ((z.1 : ℤ) - (a.1 : ℤ)) * (d.1 * (a.2 : ℤ) - d.2 * (a.1 : ℤ) - ξ) := by ring
    have hId2 : ((z.2 : ℤ) - (a.2 : ℤ)) * (d.1 * (p.2 : ℤ) - d.2 * (p.1 : ℤ) - ξ) =
        d.2 * (((z.1 : ℤ) - (a.1 : ℤ)) * ((p.2 : ℤ) - (a.2 : ℤ)) - ((z.2 : ℤ) - (a.2 : ℤ)) * ((p.1 : ℤ) - (a.1 : ℤ))) +
        ((p.2 : ℤ) - (a.2 : ℤ)) * (d.1 * (z.2 : ℤ) - d.2 * (z.1 : ℤ) - (d.1 * (a.2 : ℤ) - d.2 * (a.1 : ℤ))) +
        ((z.2 : ℤ) - (a.2 : ℤ)) * (d.1 * (a.2 : ℤ) - d.2 * (a.1 : ℤ) - ξ) := by ring
    have hCol0 : ((z.1 : ℤ) - (a.1 : ℤ)) * ((p.2 : ℤ) - (a.2 : ℤ)) -
        ((z.2 : ℤ) - (a.2 : ℤ)) * ((p.1 : ℤ) - (a.1 : ℤ)) = 0 := by linarith
    rw [hCol0, h1, h2] at hId1 hId2
    rcases hDiffNe with hx | hy
    · have hP0 : ((z.1 : ℤ) - (a.1 : ℤ)) * (d.1 * (p.2 : ℤ) - d.2 * (p.1 : ℤ) - ξ) = 0 := by
        linarith [hId1]
      have := (mul_eq_zero.mp hP0).resolve_left hx; linarith
    · have hP0 : ((z.2 : ℤ) - (a.2 : ℤ)) * (d.1 * (p.2 : ℤ) - d.2 * (p.1 : ℤ) - ξ) = 0 := by
        linarith [hId2]
      have := (mul_eq_zero.mp hP0).resolve_left hy; linarith
  rcases hNoClose with hwNotL | hEmptyPl
  · -- Case 1: `w ∉ L`!
    by_cases hSmall : ((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card ≤ 1
    · have h1 : (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤ 1 := by exact_mod_cast hSmall
      linarith
    · have h2 : 1 < ((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card := by omega
      rcases Finset.one_lt_card.mp h2 with ⟨a, ha, z, hz, haz⟩
      have haL : a ∈ L := hAL (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).2
      have hzL : z ∈ L := hAL (Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).2
      have hNC : ¬ Collinear (Process.toZ a) (Process.toZ w) (Process.toZ z) := fun hC =>
        hwNotL (hMemLOfCol a z w haL hzL haz.symm (collinear_symm_13_b2 hC))
      have hSub : (st.openSet ∩ A) ∩ geometricBlocked st.placed w ⊆
          lineOffGeomDel st.placed st.openSet a w z := by
        intro u hu
        rcases Finset.mem_inter.mp hu with ⟨huOA, huG⟩
        rcases Finset.mem_inter.mp huOA with ⟨huO, huA⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨huO,
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hColL a z u haL hzL (hAL huA)⟩⟩, huG⟩
      have hCardSub : (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤
          ((lineOffGeomDel st.placed st.openSet a w z).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hSub)
      have hBound : ((lineOffGeomDel st.placed st.openSet a w z).card : ℝ) ≤
          ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) := by
        by_contra hGt; push Not at hGt
        exact hNotJump ⟨a, w, z, haz.symm, hwO, hNC, hGt⟩
      linarith
  · -- Case 2: `w ∈ L` and `st.placed ∩ L = ∅` → only `w` itself can be killed on `L`!
    by_cases hwL : w ∈ L
    · have hSubSing : (st.openSet ∩ A) ∩ geometricBlocked st.placed w ⊆ {w} := by
        intro u hu
        rw [Finset.mem_singleton]
        by_contra huw
        have huL : u ∈ L := hAL (Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).2
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2 with rfl | ⟨p, hpPl, hCol⟩
        · exact huw rfl
        · have hpL : p ∈ L := hMemLOfCol w u p hwL huL huw
            (collinear_symm_13_b2 (collinear_symm_12_b2 hCol))
          have hpInter : p ∈ st.placed ∩ L := Finset.mem_inter.mpr ⟨hpPl, hpL⟩
          rw [hEmptyPl] at hpInter; exact Finset.notMem_empty p hpInter
      have hLe1 : (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤ 1 := by
        have := Finset.card_le_card hSubSing; rw [Finset.card_singleton] at this; exact_mod_cast this
      linarith
    · -- Already handled by Case 1 if `w ∉ L`; repeat cleanly:
      by_cases hSmall : ((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card ≤ 1
      · have h1 : (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤ 1 := by exact_mod_cast hSmall
        linarith
      · have h2 : 1 < ((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card := by omega
        rcases Finset.one_lt_card.mp h2 with ⟨a, ha, z, hz, haz⟩
        have haL : a ∈ L := hAL (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).2
        have hzL : z ∈ L := hAL (Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).2
        have hNC : ¬ Collinear (Process.toZ a) (Process.toZ w) (Process.toZ z) := fun hC =>
          hwL (hMemLOfCol a z w haL hzL haz.symm (collinear_symm_13_b2 hC))
        have hSub : (st.openSet ∩ A) ∩ geometricBlocked st.placed w ⊆
            lineOffGeomDel st.placed st.openSet a w z := by
          intro u hu
          rcases Finset.mem_inter.mp hu with ⟨huOA, huG⟩
          rcases Finset.mem_inter.mp huOA with ⟨huO, huA⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨huO,
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, hColL a z u haL hzL (hAL huA)⟩⟩, huG⟩
        have hCardSub : (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤
            ((lineOffGeomDel st.placed st.openSet a w z).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hSub)
        have hBound : ((lineOffGeomDel st.placed st.openSet a w z).card : ℝ) ≤
            ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) := by
          by_contra hGt; push Not at hGt
          exact hNotJump ⟨a, w, z, haz.symm, hwO, hNC, hGt⟩
        linarith

/-! ### 2. Band-2 Corner-Grazing Cell Tail (`ruleExtBand2CornerGrazing`) & `hGraz` Discharge -/

/-- Substantial Band-2 cell predicate: `|L ∩ paperRefinedCellPts c| ≥ n^{1 - 0.10 * certEps0}`. -/
noncomputable def isBand2SubstCell {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    (L : Finset (Fin n × Fin n)) (c : PaperRefinedCell R0) : Prop :=
  ((n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0)) ≤
    ((L ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ)

/-- **Band-2 Corner-Grazing Open-Count Failure Rule (`ruleExtBand2CornerGrazing`)**:
    Fires iff some Band-2 line `lineThroughPt d v` (`R0 < r ≤ RB2`) and active corner-grazing cell `c`
    exceed `16 * (3 * n^{1 - 0.09999 * certEps0} * qSl(k, c) + extMomentOrder n)`. -/
noncomputable def ruleExtBand2CornerGrazing {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))) :=
  fun k pref =>
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := pref (Fin.last k.1)
    k.1 < Nat.floor (certMass * (n : ℝ)) ∧
    ∃ v : Fin n × Fin n, ∃ r ∈ Finset.Ioc R0 RB2, ∃ d ∈ canonPrimDirsOfHeight r,
      ∃ c ∈ spec.A_cur k.1, ¬ isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c ∧
      16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c +
        (extMomentOrder n : ℝ)) <
      ((lineThroughPt d v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ)

/-- **SUPER-POLYNOMIAL FIRST-FAILURE TAIL FOR `ruleExtBand2CornerGrazing`**:
    On any Band-2 line `L = lineThroughPt d v` (`R0 < r ≤ RB2`), every pair `u ≠ w ∈ L ∩ st.openSet`
    has `rInfVec (primVec (w - u)) = r ≤ RB2`, so `band3KillerSet u ∩ band3KillerSet w` has ZERO
    collinear overlap (`p_col_max = 0`), discharging `ruleExtBand2CornerGrazing` cleanly via
    `concretePaperSpecFull_mixed_packing_tail_sharp` (`T_pl = ∅`, `(1/4)^s` tail)! -/
theorem concretePaperSpecFull_band2CornerGrazing_firstFailure_tail
    {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) (hR0 : 0 < R0) (hR0RB2 : R0 ≤ RB2)
    (C0 uMax eta1 : ℝ)
    (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (hEta : 0 ≤ eta1)
    (hBand2Sharp : 20 * C0 * uMax * eta1 * certMass ≤ (1 / 100000 : ℝ) * certEps0)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {Q_min p_col_max M_4cyc E_b3 : ℝ}
    (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max)
    (hM40 : 0 ≤ M_4cyc) (hExpEB3 : Real.exp E_b3 ≤ 3)
    (hPairCap :
      let s := extMomentOrder n
      ((Nat.floor (certMass * (n : ℝ)) : ℝ) *
        (((s : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ 1)
    (hGoodAll : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      ∀ ω, j < prefixStop rStop ω →
        let hn : 0 < n := by omega
        let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
        let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
        st.aborted = false ∧
        (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
        (∀ u, spec.pSub j u ≤ 1) ∧
        (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
          RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
            (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
        (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
          ((allFourCycleMidpoints R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc))
    (h_lo : ℕ → (Fin n × Fin n) → ℝ)
    (hh0 : ∀ j < Nat.floor (certMass * (n : ℝ)), ∀ u, 0 ≤ h_lo j u)
    (hhMax : ∀ j < Nat.floor (certMass * (n : ℝ)), ∀ u,
      h_lo j u ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))
    (hHazB3 : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
      (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      j < prefixStop rStop ω →
      let hn : 0 < n := by omega
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      ∀ u ∈ st.openSet, h_lo j u ≤ band3DelProb spec j st u + pSubLive spec j u)
    (hCancel : ∀ (j : ℕ) (_hj : j < Nat.floor (certMass * (n : ℝ)))
      (c : PaperRefinedCell R0),
      c ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j →
      ∀ z ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c,
        Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)) ≤
          Real.exp E_b3 *
            Real.exp (20 * C0 * uMax * eta1 * ((j : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 j c) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let s := extMomentOrder n
    let rGrz := ruleExtBand2CornerGrazing hn R0 M_dir RB2 C0 uMax eta1
    μ.probOf (fun ω => prefixStop rGrz ω ≤ N ∧ prefixStop rGrz ω ≤ prefixStop rStop ω) ≤
      ((N : ℝ) * ((n : ℝ) ^ 2) * (4 * ((RB2 : ℝ) ^ 2)) *
        ((paperRefinedCellFinset R0 M_dir).card : ℝ) * Real.exp 1) * ((1 / 4 : ℝ) ^ s) := by
  intro hn N spec μ s rGrz
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  -- Auxiliary disjointness invariant rule `rStop'` equal to `prefixStop rStop` a.s.:
  let rDisj : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
    fun k pref => ¬ Disjoint (pref (Fin.last k.1)).placed (pref (Fin.last k.1)).openSet
  let rStop' : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N := orFailureRule rStop rDisj
  have hStopEqPos : ∀ ω, 0 < μ.prob ω → prefixStop rStop' ω = prefixStop rStop ω := by
    intro ω hPos
    dsimp only [rStop']; rw [prefixStop_orFailureRule]
    have hInf : prefixStop rDisj ω = N + 1 := by
      have hLe : prefixStop rDisj ω ≤ N + 1 := by
        unfold prefixStop firstFailure; dsimp only
        split_ifs with h
        · exact le_of_lt (Finset.min' _ h).2
        · exact le_rfl
      by_contra hNe
      have hLeN : prefixStop rDisj ω ≤ N := by omega
      rcases (firstFailure_le_iff (fun m => rDisj m (pathPrefix ω m))
        ⟨prefixStop rDisj ω, Nat.lt_succ_of_le hLeN⟩).mp le_rfl with ⟨j, _, hFail⟩
      have hPt : pathPrefix ω j (Fin.last j.1) = ω j := by unfold pathPrefix; congr 1
      have hInv := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hPos).2.2 j.1 (Nat.le_of_lt_succ j.2)
      have hFin : (⟨j.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ j.2)⟩ : Fin (N + 1)) = j := Fin.ext rfl
      exact hFail (by rw [hPt]; exact (hFin ▸ hInv.2.1).symm)
    rw [hInf]
    have hLe : prefixStop rStop ω ≤ N + 1 := by
      unfold prefixStop firstFailure; dsimp only
      split_ifs with h
      · exact le_of_lt (Finset.min' _ h).2
      · exact le_rfl
    exact min_eq_left hLe
  -- Single-tuple packing bound for fixed `(k < N, v, r ∈ (R0, RB2], d ∈ canonPrimDirsOfHeight r, c ∈ A_cur k)`
  -- when `¬ isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c`:
  have hSingle : ∀ (k : Fin N) (v : Fin n × Fin n) (r : ℕ) (_hr : r ∈ Finset.Ioc R0 RB2)
      (d : ℤ × ℤ) (_hd : d ∈ canonPrimDirsOfHeight r)
      (c : PaperRefinedCell R0) (hc : c ∈ spec.A_cur k.1)
      (_hGraz : ¬ isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c),
      let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c
      μ.probOf (fun ω => k.1 ≤ prefixStop rStop' ω ∧
          16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl + (s : ℝ)) ≤
            ((lineThroughPt d v ∩ ((ω k.castSucc).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ)) ≤
        Real.exp 1 * ((1 / 4 : ℝ) ^ s) := by
    intro k v r _hr d _hd c hc hGraz qSl
    set A : Finset (Fin n × Fin n) := lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c
    let F := {x // x ∈ A}
    let plOf : F → Finset (Fin n × Fin n) := fun _ => ∅
    let opOf : F → Finset (Fin n × Fin n) := fun x => {x.1}
    let K_of (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : Finset F :=
      Finset.univ.filter fun x : F => x.1 ∈ (ω k.castSucc).openSet
    have hKCard : ∀ ω, (K_of ω).card =
        (lineThroughPt d v ∩ ((ω k.castSucc).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card := by
      intro ω
      have hInj : Function.Injective (fun x : F => x.1) := Subtype.val_injective
      rw [← Finset.card_image_of_injective (K_of ω) hInj]
      congr 1; ext u
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, K_of, F, A,
        Finset.mem_inter, Subtype.exists]
      constructor
      · rintro ⟨w, ⟨hwL, hwC⟩, hwO, rfl⟩; exact ⟨hwL, hwO, hwC⟩
      · rintro ⟨huL, huO, huC⟩; exact ⟨u, ⟨huL, huC⟩, huO, rfl⟩
    have hACardLt : (A.card : ℝ) < (n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0) := by
      unfold isBand2SubstCell at hGraz; push Not at hGraz; exact hGraz
    have hkLeN : (k.1 : ℝ) ≤ certMass * (n : ℝ) :=
      le_trans (Nat.cast_le.mpr k.2.le) (Nat.floor_le (by unfold certMass; positivity))
    have hB2Exp : Real.exp (20 * C0 * uMax * eta1 * ((k.1 : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) ≤
        (n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0) := by
      rw [Real.rpow_def_of_pos hnPos]
      apply Real.exp_le_exp.mpr
      have hKdiv : (k.1 : ℝ) / (n : ℝ) ≤ certMass := (div_le_iff₀ hnPos).mpr hkLeN
      have hProd : 20 * C0 * uMax * eta1 * ((k.1 : ℝ) / (n : ℝ)) ≤ (1 / 100000 : ℝ) * certEps0 :=
        le_trans (mul_le_mul_of_nonneg_left hKdiv (by positivity)) hBand2Sharp
      calc 20 * C0 * uMax * eta1 * ((k.1 : ℝ) / (n : ℝ)) * Real.log (n : ℝ)
          ≤ ((1 / 100000 : ℝ) * certEps0) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hProd hLogNN
        _ = Real.log (n : ℝ) * ((1 / 100000 : ℝ) * certEps0) := mul_comm _ _
    set W_tot : ℝ := 3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl
    set M_thr : ℝ := 16 * (W_tot + (s : ℝ))
    have hQSlNN : 0 ≤ qSl := (Real.exp_pos _).le
    have hWNN : 0 ≤ W_tot := by
      dsimp only [W_tot]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hnPos.le _)) hQSlNN
    have hsPos : (0 : ℝ) < (s : ℝ) := by
      dsimp only [s]; unfold extMomentOrder
      exact_mod_cast Nat.succ_pos _
    have hSltM : (s : ℝ) < M_thr := by dsimp only [M_thr]; linarith
    have hWeight : (∑ f : F,
          (∏ x ∈ opOf f, Real.exp (-(∑ j ∈ Finset.range k.1, h_lo j x))) *
          (∏ y ∈ plOf f, ∑ j ∈ Finset.range k.1,
            (1 : ℝ) * Real.exp (-(∑ i ∈ Finset.range j, h_lo i y)))) ≤ W_tot := by
      have hEach : ∀ f : F,
          (∏ x ∈ opOf f, Real.exp (-(∑ j ∈ Finset.range k.1, h_lo j x))) *
          (∏ y ∈ plOf f, ∑ j ∈ Finset.range k.1,
            (1 : ℝ) * Real.exp (-(∑ i ∈ Finset.range j, h_lo i y))) ≤
          3 * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) * qSl := by
        intro f
        dsimp only [opOf, plOf]
        rw [Finset.prod_singleton, Finset.prod_empty, mul_one]
        have hfC : f.1 ∈ paperRefinedCellPts hn R0 M_dir c := (Finset.mem_inter.mp f.2).2
        have hCanc := hCancel k.1 k.2 c hc f.1 hfC
        have hQNN : 0 ≤ qSl := (Real.exp_pos _).le
        have hMul := mul_le_mul hExpEB3 hB2Exp (Real.exp_pos _).le (by norm_num)
        calc Real.exp (-(∑ i ∈ Finset.range k.1, h_lo i f.1))
            ≤ Real.exp E_b3 * Real.exp (20 * C0 * uMax * eta1 * ((k.1 : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) * qSl := hCanc
          _ ≤ (3 * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0))) * qSl :=
              mul_le_mul_of_nonneg_right hMul hQNN
          _ = 3 * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) * qSl := by ring
      have hPowMul : ((n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0)) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) =
          ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) := by
        rw [← Real.rpow_add hnPos]; congr 1; ring
      calc _ ≤ ∑ _f : F, (3 * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) * qSl) :=
            Finset.sum_le_sum fun f _ => hEach f
        _ = (A.card : ℝ) * (3 * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) * qSl) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ ((n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0)) * (3 * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) * qSl) :=
            mul_le_mul_of_nonneg_right hACardLt.le
              (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hnPos.le _)) hQSlNN)
        _ = 3 * (((n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0)) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0))) * qSl := by ring
        _ = W_tot := by rw [hPowMul]
    have hPack := concretePaperSpecFull_mixed_packing_tail_sharp hn R0 M_dir RB2 C0 uMax eta1 rStop'
      plOf opOf (fun _ => Finset.disjoint_empty_left _) 0 1
      (fun _ => by simp [plOf])
      (fun _ => by simp [plOf, opOf])
      K_of k.2.le
      (fun ω f hf => by
        have hO : f.1 ∈ (ω k.castSucc).openSet := (Finset.mem_filter.mp hf).2
        have hFin : (⟨k.1, Nat.lt_succ_of_le k.2.le⟩ : Fin (N + 1)) = k.castSucc := Fin.ext rfl
        rw [hFin]
        exact ⟨Finset.empty_subset _, Finset.singleton_subset_iff.mpr hO⟩)
      (fun ω x _ y _ hxy => by
        change Disjoint (plOf x ∪ opOf x) (plOf y ∪ opOf y)
        dsimp only [plOf, opOf]; rw [Finset.empty_union, Finset.empty_union]
        exact Finset.disjoint_singleton.mpr (fun h => hxy (Subtype.ext h)))
      (s := s) (fun _ _ => (1 : ℝ)) h_lo
      (h_site_max := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))
      (Q_min := Q_min) (p_col_max := p_col_max) (M_4cyc := M_4cyc) (W_tot := W_tot) (M := M_thr)
      hSltM hQPos hColNN hM40 (by unfold certAlphaDiscDerivMax; positivity)
      (fun _ _ _ => zero_le_one)
      (fun j hj u => hh0 j (lt_trans hj k.2) u)
      (fun j hj u => hhMax j (lt_trans hj k.2) u)
      (fun j hj ω hjI' => by
        have hjN : j < N := lt_trans hj k.2
        have hjI : j < prefixStop rStop ω := by
          dsimp only [rStop'] at hjI'; rw [prefixStop_orFailureRule] at hjI'
          exact lt_of_lt_of_le hjI' (min_le_left _ _)
        have hjDisj : Disjoint (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).placed
            (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet := by
          by_contra hND
          have hLe : prefixStop rStop' ω ≤ j := by
            dsimp only [rStop']; rw [prefixStop_orFailureRule]
            refine le_trans (min_le_right _ _) ?_
            have hF : rDisj ⟨j, Nat.lt_succ_of_le hjN.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) := by
              dsimp only [rDisj]
              have hPt : pathPrefix ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ (Fin.last j) =
                  ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ := by unfold pathPrefix; congr 1
              rwa [hPt]
            exact (firstFailure_le_iff (fun m => rDisj m (pathPrefix ω m)) ⟨j, Nat.lt_succ_of_le hjN.le⟩).mpr
              ⟨⟨j, Nat.lt_succ_of_le hjN.le⟩, le_rfl, hF⟩
          omega
        rcases hGoodAll j hjN ω hjI with ⟨hNA, hQGe, hSub1, hColAll, hM4All⟩
        refine ⟨hNA, hQGe, hSub1, fun z => ?_, hHazB3 j hjN ω hjI, hColAll, fun u hu v' hv' huv =>
          le_trans (Nat.cast_le.mpr (Finset.card_le_card
            (fourCycleMidpoints_subset_all hR0RB2 hjDisj hu hv'))) (hM4All u hu v' hv' huv)⟩
        calc (∑ c' ∈ spec.A_cur j,
                if z ∈ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ spec.cellPts c' then
                  spec.pCell j c' / (((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ spec.cellPts c').card : ℝ)
                else 0)
            ≤ ∑ c' ∈ spec.A_cur j, spec.pCell j c' := by
              refine Finset.sum_le_sum fun c' hc' => ?_
              split_ifs with hz
              · have hCardGe1 : (1 : ℝ) ≤ (((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ spec.cellPts c').card : ℝ) := by
                  exact_mod_cast Finset.card_pos.mpr ⟨z, hz⟩
                exact div_le_self (spec.hp0 j c' hc') hCardGe1
              · exact spec.hp0 j c' hc'
          _ = 1 := spec.hpSum j)
      hWeight
    have hExpLe : Real.exp (((s * 0 : ℕ) : ℝ) * (((s * 1 : ℕ) : ℝ) *
          (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))) +
        (k.1 : ℝ) * ((((s * 1 : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      simp only [mul_zero, Nat.cast_zero, zero_mul, zero_add, mul_one]
      exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.2.le) (by positivity)) hPairCap
    have hRat : W_tot / (M_thr - (s : ℝ)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (sub_pos.mpr hSltM)]
      dsimp only [M_thr]; linarith
    have hPow : (W_tot / (M_thr - (s : ℝ))) ^ s ≤ (1 / 4 : ℝ) ^ s :=
      pow_le_pow_left₀ (div_nonneg hWNN (sub_pos.mpr hSltM).le) hRat s
    have hEqProb : μ.probOf (fun ω => k.1 ≤ prefixStop rStop' ω ∧
          M_thr ≤ ((lineThroughPt d v ∩ ((ω k.castSucc).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ)) =
        μ.probOf (fun ω => k.1 ≤ prefixStop rStop' ω ∧ M_thr ≤ ((K_of ω).card : ℝ)) := by
      congr 1; funext ω; rw [hKCard ω]
    rw [hEqProb]
    exact le_trans hPack (mul_le_mul hExpLe hPow (pow_nonneg (div_nonneg hWNN (sub_pos.mpr hSltM).le) s)
      (Real.exp_pos _).le)
  -- Union bound over `Fin N × (Fin n × Fin n) × B2Dir × paperRefinedCellFinset`:
  let b2Dirs : Finset (ℕ × (ℤ × ℤ)) :=
    (Finset.Ioc R0 RB2).biUnion fun r => (canonPrimDirsOfHeight r).image (fun d => (r, d))
  have hb2DirsCard : (b2Dirs.card : ℝ) ≤ 4 * ((RB2 : ℝ) ^ 2) := by
    have hNat : b2Dirs.card ≤ 4 * RB2 ^ 2 := by
      calc b2Dirs.card
          ≤ ∑ r ∈ Finset.Ioc R0 RB2, ((canonPrimDirsOfHeight r).image (fun d => (r, d))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ r ∈ Finset.Ioc R0 RB2, (canonPrimDirsOfHeight r).card :=
            Finset.sum_le_sum fun r _ => Finset.card_image_le
        _ ≤ ∑ r ∈ Finset.Ioc R0 RB2, (4 * r) :=
            Finset.sum_le_sum fun r hr => card_canonPrimDirsOfHeight_le (lt_trans hR0 (Finset.mem_Ioc.mp hr).1)
        _ ≤ ∑ _r ∈ Finset.Ioc R0 RB2, (4 * RB2) :=
            Finset.sum_le_sum fun r hr => Nat.mul_le_mul_left 4 (Finset.mem_Ioc.mp hr).2
        _ = (Finset.Ioc R0 RB2).card * (4 * RB2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ RB2 * (4 * RB2) := by
            apply Nat.mul_le_mul_right
            rw [Nat.card_Ioc]; omega
        _ = 4 * RB2 ^ 2 := by ring
    exact_mod_cast hNat
  let Idx := Fin N × (Fin n × Fin n) × {rd // rd ∈ b2Dirs} × {c // c ∈ paperRefinedCellFinset R0 M_dir}
  let EvIdx (p : Idx) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : Prop :=
    let k := p.1
    let v := p.2.1
    let d := p.2.2.1.1.2
    let c := p.2.2.2.1
    let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c
    c ∈ spec.A_cur k.1 ∧ ¬ isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c ∧
    k.1 ≤ prefixStop rStop' ω ∧
    16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl + (s : ℝ)) ≤
      ((lineThroughPt d v ∩ ((ω k.castSucc).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ)
  have hMonoPos : μ.probOf (fun ω => prefixStop rGrz ω ≤ N ∧ prefixStop rGrz ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => ∃ p : Idx, EvIdx p ω) := by
    unfold FinProbSpace.probOf
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hP : 0 < μ.prob ω
    · by_cases hL : prefixStop rGrz ω ≤ N ∧ prefixStop rGrz ω ≤ prefixStop rStop ω
      · rw [if_pos hL]
        have hR : ∃ p : Idx, EvIdx p ω := by
          rcases (firstFailure_le_iff (fun j => rGrz j (pathPrefix ω j))
            ⟨prefixStop rGrz ω, Nat.lt_succ_of_le hL.1⟩).mp le_rfl with
            ⟨j, hjLeFin, hjN, v, r, hr, d, hd, c, hcAct, hNotSub, hGt⟩
          have hjI' : j.1 ≤ prefixStop rStop' ω := by
            rw [hStopEqPos ω hP]
            exact le_trans (Fin.le_iff_val_le_val.mp hjLeFin) hL.2
          have hPt : pathPrefix ω j (Fin.last j.1) = ω j := by unfold pathPrefix; congr 1
          rw [hPt] at hGt
          have hFin : (⟨j.1, hjN⟩ : Fin N).castSucc = j := Fin.ext rfl
          have hrdMem : (r, d) ∈ b2Dirs :=
            Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
          have hcMem : c ∈ paperRefinedCellFinset R0 M_dir :=
            (paperRefinedCell_active_properties hjN hcAct).1
          refine ⟨(⟨j.1, hjN⟩, v, ⟨(r, d), hrdMem⟩, ⟨c, hcMem⟩), hcAct, hNotSub, hjI', ?_⟩
          rw [hFin]; exact hGt.le
        rw [if_pos hR]
      · rw [if_neg hL]; split_ifs; exact hP.le; exact le_rfl
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω)
      simp [h0]
  have hPerP : ∀ p : Idx, μ.probOf (EvIdx p) ≤ Real.exp 1 * ((1 / 4 : ℝ) ^ s) := by
    intro ⟨k, v, ⟨⟨r, d⟩, hrdMem⟩, ⟨c, hcMem⟩⟩
    by_cases hCond : c ∈ spec.A_cur k.1 ∧ ¬ isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c
    · rcases Finset.mem_biUnion.mp hrdMem with ⟨r', hr', hdImg⟩
      rcases Finset.mem_image.mp hdImg with ⟨d', hd', hEq⟩
      have hrEq : r' = r := congrArg Prod.fst hEq
      have hdEq : d' = d := congrArg Prod.snd hEq
      subst hrEq; subst hdEq
      exact le_trans (μ.probOf_mono fun _ h => ⟨h.2.2.1, h.2.2.2⟩)
        (hSingle k v r' hr' d' hd' c hCond.1 hCond.2)
    · have h0 : μ.probOf (EvIdx (k, v, ⟨(r, d), hrdMem⟩, ⟨c, hcMem⟩)) = 0 := by
        unfold FinProbSpace.probOf
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h
        · exact absurd ⟨h.1, h.2.1⟩ hCond
        · rfl
      rw [h0]; positivity
  calc μ.probOf (fun ω => prefixStop rGrz ω ≤ N ∧ prefixStop rGrz ω ≤ prefixStop rStop ω)
      ≤ μ.probOf (fun ω => ∃ p : Idx, EvIdx p ω) := hMonoPos
    _ ≤ ∑ p : Idx, μ.probOf (EvIdx p) := μ.probOf_exists_univ_le _
    _ ≤ ∑ _p : Idx, (Real.exp 1 * ((1 / 4 : ℝ) ^ s)) := Finset.sum_le_sum fun p _ => hPerP p
    _ = (Fintype.card Idx : ℝ) * (Real.exp 1 * ((1 / 4 : ℝ) ^ s)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ((N : ℝ) * ((n : ℝ) ^ 2) * (b2Dirs.card : ℝ) * ((paperRefinedCellFinset R0 M_dir).card : ℝ)) *
          (Real.exp 1 * ((1 / 4 : ℝ) ^ s)) := by
        dsimp only [Idx]
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]; ring
    _ ≤ ((N : ℝ) * ((n : ℝ) ^ 2) * (4 * ((RB2 : ℝ) ^ 2)) *
          ((paperRefinedCellFinset R0 M_dir).card : ℝ) * Real.exp 1) * ((1 / 4 : ℝ) ^ s) := by
        have hCardLe : (N : ℝ) * ((n : ℝ) ^ 2) * (b2Dirs.card : ℝ) * ((paperRefinedCellFinset R0 M_dir).card : ℝ) ≤
            (N : ℝ) * ((n : ℝ) ^ 2) * (4 * ((RB2 : ℝ) ^ 2)) * ((paperRefinedCellFinset R0 M_dir).card : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hb2DirsCard (by positivity : 0 ≤ (N : ℝ) * ((n : ℝ) ^ 2))
          exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        have hM := mul_le_mul_of_nonneg_right hCardLe (by positivity : 0 ≤ Real.exp 1 * ((1 / 4 : ℝ) ^ s))
        linarith only [hM]

/-- **DETERMINISTIC `hGraz` DISCHARGE FROM `¬ ruleExtBand2CornerGrazing`**:
    Under active-cell open lower tracking `(1 - ε_glo) * concreteQRef ≤ |V_k(c)|`,
    `c_qCell * n² * qSl ≤ concreteQRef`, `c_qRef * n^{1 + 0.96 * certEps0} ≤ concreteQRef`, and
    `¬ ruleExtBand2CornerGrazing`, EVERY corner-grazing active cell satisfies `hGraz` with
    `eps = n^{-0.0999 * certEps0}`! -/
theorem not_ruleExtBand2CornerGrazing_implies_hGraz
    {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) {C0 uMax eta1 c_qCell c_qRef ε_glo : ℝ}
    (huMax : 1 ≤ uMax) (hcCell : 0 < c_qCell) (hcRef : 0 < c_qRef)
    (hεg1 : ε_glo < 1)
    (hCalGraz :
      48 / ((1 - ε_glo) * c_qCell) ≤ (n : ℝ) ^ ((9 / 100000 : ℝ) * certEps0) ∧
      16 * (extMomentOrder n : ℝ) / ((1 - ε_glo) * c_qRef) ≤
        (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0))
    {k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)} (hkN : k.1 < Nat.floor (certMass * (n : ℝ)))
    {pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)}
    (hNotGrz : ¬ ruleExtBand2CornerGrazing (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k pref)
    (v : Fin n × Fin n) {r : ℕ} (hr : r ∈ Finset.Ioc R0 RB2)
    {d : ℤ × ℤ} (hd : d ∈ canonPrimDirsOfHeight r)
    {c : PaperRefinedCell R0}
    (hc : c ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k.1)
    (hNotSub : ¬ isBand2SubstCell (by omega : 0 < n) R0 M_dir (lineThroughPt d v) c)
    (hGloC : (1 - ε_glo) * concreteQRef (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k.1 c ≤
      (((pref (Fin.last k.1)).openSet ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c).card : ℝ))
    (hQCell : c_qCell * ((n : ℝ) ^ 2) *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k.1 c ≤
      concreteQRef (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k.1 c)
    (hQRef : c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
      concreteQRef (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k.1 c) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := pref (Fin.last k.1)
    let eps : ℝ := (n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)
    spec.pCell k.1 c *
      (((lineThroughPt d v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) /
        ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ)) ≤
      2 * uMax * eps / (n : ℝ) := by
  intro hn spec st eps
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1mPos : 0 < 1 - ε_glo := sub_pos.mpr hεg1
  set qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c
  have hQSlPos : 0 < qSl := Real.exp_pos _
  have hQRefPos : 0 < concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c :=
    lt_of_lt_of_le (by positivity) hQRef
  have hVPos : (0 : ℝ) < ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) :=
    lt_of_lt_of_le (mul_pos h1mPos hQRefPos) hGloC
  have hNumLe : ((lineThroughPt d v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) ≤
      48 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl + 16 * (extMomentOrder n : ℝ) := by
    have hBound : ((lineThroughPt d v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) ≤
        16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl + (extMomentOrder n : ℝ)) := by
      by_contra hGt; push Not at hGt
      exact hNotGrz ⟨hkN, v, r, hr, d, hd, c, hc, hNotSub, hGt⟩
    linarith only [hBound]
  have hPCellLe1 : spec.pCell k.1 c ≤ 1 := by
    calc spec.pCell k.1 c ≤ ∑ c' ∈ spec.A_cur k.1, spec.pCell k.1 c' :=
          Finset.single_le_sum (fun c' hc' => spec.hp0 k.1 c' hc') hc
      _ = 1 := spec.hpSum k.1
  have hDen1 : (1 - ε_glo) * c_qCell * ((n : ℝ) ^ 2) * qSl ≤
      ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
    have := mul_le_mul_of_nonneg_left hQCell h1mPos.le; linarith only [this, hGloC]
  have hDen2 : (1 - ε_glo) * c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
      ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
    have := mul_le_mul_of_nonneg_left hQRef h1mPos.le; linarith only [this, hGloC]
  have hTerm1 : 48 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl /
      ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤ eps / (n : ℝ) := by
    calc _ ≤ 48 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl /
              ((1 - ε_glo) * c_qCell * ((n : ℝ) ^ 2) * qSl) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hDen1
      _ = (48 / ((1 - ε_glo) * c_qCell)) *
            (((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) / ((n : ℝ) ^ 2)) := by
            field_simp [hQSlPos.ne', h1mPos.ne', hcCell.ne', hnPos.ne']
      _ ≤ ((n : ℝ) ^ ((9 / 100000 : ℝ) * certEps0)) *
            (((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) / ((n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hCalGraz.1 (by positivity)
      _ = eps / (n : ℝ) := by
            have hAdd : ((n : ℝ) ^ ((9 / 100000 : ℝ) * certEps0)) *
                ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) =
                (n : ℝ) * eps := by
              rw [← Real.rpow_add hnPos]
              have hRhs : (n : ℝ) * eps = (n : ℝ) ^ (1 + (-(999 / 10000 : ℝ) * certEps0)) := by
                dsimp only [eps]
                rw [Real.rpow_add hnPos, Real.rpow_one]
              rw [hRhs]; congr 1; ring
            rw [mul_div_assoc', hAdd, sq, mul_div_mul_left _ _ hnPos.ne']
  have hTerm2 : 16 * (extMomentOrder n : ℝ) /
      ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤ eps / (n : ℝ) := by
    calc _ ≤ 16 * (extMomentOrder n : ℝ) /
              ((1 - ε_glo) * c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hDen2
      _ = (16 * (extMomentOrder n : ℝ) / ((1 - ε_glo) * c_qRef)) /
            ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := by
            field_simp [h1mPos.ne', hcRef.ne', (Real.rpow_pos_of_pos hnPos _).ne']
      _ ≤ ((n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0)) /
            ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) :=
            div_le_div_of_nonneg_right hCalGraz.2 (by positivity)
      _ = eps / (n : ℝ) := by
            rw [← Real.rpow_sub hnPos]
            have hRhs : eps / (n : ℝ) = (n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0 - 1) := by
              dsimp only [eps]
              rw [Real.rpow_sub hnPos, Real.rpow_one]
            rw [hRhs]; congr 1; ring
  have hFrac : ((lineThroughPt d v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) /
      ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤ 2 * eps / (n : ℝ) := by
    calc _ ≤ (48 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl + 16 * (extMomentOrder n : ℝ)) /
              ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) :=
            div_le_div_of_nonneg_right hNumLe hVPos.le
      _ = 48 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl /
              ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) +
          16 * (extMomentOrder n : ℝ) /
              ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) := add_div _ _ _
      _ ≤ eps / (n : ℝ) + eps / (n : ℝ) := add_le_add hTerm1 hTerm2
      _ = 2 * eps / (n : ℝ) := by ring
  calc spec.pCell k.1 c *
        (((lineThroughPt d v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) /
          ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ))
      ≤ 1 * (2 * eps / (n : ℝ)) :=
        mul_le_mul hPCellLe1 hFrac (by positivity) zero_le_one
    _ ≤ uMax * (2 * eps / (n : ℝ)) := mul_le_mul_of_nonneg_right huMax (by positivity)
    _ = 2 * uMax * eps / (n : ℝ) := by ring

/-! ### 3. General Lattice-Line-Cell Chord Bound & Band-2 `hSubstGeom` + `hLamSum` -/

private lemma lineThroughPt_real_param_eq {n : ℕ} (hn : 0 < n) {d : ℤ × ℤ} (hd : d ≠ (0, 0))
    (v : Fin n × Fin n) {q : Fin n × Fin n} (hq : q ∈ lineThroughPt d v) :
    let x0 : ℝ := (v.1.1 : ℝ) / (n : ℝ)
    let y0 : ℝ := (v.2.1 : ℝ) / (n : ℝ)
    (d.2.natAbs ≤ d.1.natAbs →
      (q.2.1 : ℝ) / (n : ℝ) = y0 + ((d.2 : ℝ) / (d.1 : ℝ)) * ((q.1.1 : ℝ) / (n : ℝ) - x0)) ∧
    (d.1.natAbs < d.2.natAbs →
      (q.1.1 : ℝ) / (n : ℝ) = x0 + ((d.1 : ℝ) / (d.2 : ℝ)) * ((q.2.1 : ℝ) / (n : ℝ) - y0)) := by
  intro x0 y0
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEqZ : d.1 * (q.2.1 : ℤ) - d.2 * (q.1.1 : ℤ) = d.1 * (v.2.1 : ℤ) - d.2 * (v.1.1 : ℤ) :=
    (Finset.mem_filter.mp hq).2
  have hEqR : (d.1 : ℝ) * ((q.2.1 : ℝ) / (n : ℝ) - y0) = (d.2 : ℝ) * ((q.1.1 : ℝ) / (n : ℝ) - x0) := by
    have hCast : (d.1 : ℝ) * (q.2.1 : ℝ) - (d.2 : ℝ) * (q.1.1 : ℝ) =
        (d.1 : ℝ) * (v.2.1 : ℝ) - (d.2 : ℝ) * (v.1.1 : ℝ) := by exact_mod_cast hEqZ
    dsimp only [x0, y0]; field_simp [hnPos.ne']; linarith
  constructor
  · intro hH
    have hd1Ne : (d.1 : ℝ) ≠ 0 := by
      intro h0
      have hd1Z : d.1 = 0 := Int.cast_eq_zero.mp h0
      have hd2Z : d.2 = 0 := by
        have h0 : d.2.natAbs = 0 := by rw [hd1Z, Int.natAbs_zero] at hH; omega
        exact Int.natAbs_eq_zero.mp h0
      exact hd (Prod.ext hd1Z hd2Z)
    have hDiv : (q.2.1 : ℝ) / (n : ℝ) - y0 = ((d.2 : ℝ) / (d.1 : ℝ)) * ((q.1.1 : ℝ) / (n : ℝ) - x0) := by
      rw [div_mul_eq_mul_div, eq_div_iff hd1Ne]; linarith [hEqR]
    linarith
  · intro hV
    have hd2Ne : (d.2 : ℝ) ≠ 0 := by
      intro h0
      have hd2Z : d.2 = 0 := Int.cast_eq_zero.mp h0
      rw [hd2Z] at hV; simp at hV
    have hDiv : (q.1.1 : ℝ) / (n : ℝ) - x0 = ((d.1 : ℝ) / (d.2 : ℝ)) * ((q.2.1 : ℝ) / (n : ℝ) - y0) := by
      rw [div_mul_eq_mul_div, eq_div_iff hd2Ne]; linarith [hEqR]
    linarith

private lemma intervalIntegral_ge_sub_of_ge_one_on_b2 {f : ℝ → ℝ} {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hInt : IntervalIntegrable f volume 0 1)
    (hfNN : ∀ t, 0 ≤ f t) (hfOne : ∀ t, a ≤ t → t ≤ b → 1 ≤ f t) :
    b - a ≤ ∫ t in (0 : ℝ)..1, f t := by
  have hInt1 : IntervalIntegrable f volume 0 a := hInt.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ha0, le_trans hab hb1⟩)))
  have hInt2 : IntervalIntegrable f volume a b := hInt.mono_set (by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc ha0 hb1)
  have hInt3 : IntervalIntegrable f volume b 1 := hInt.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨le_trans ha0 hab, hb1⟩)))
  have hIntAB1 : IntervalIntegrable f volume a 1 := hInt2.trans hInt3
  have hSplit1 : (∫ t in (0 : ℝ)..1, f t) = (∫ t in (0 : ℝ)..a, f t) + (∫ t in a..1, f t) :=
    (intervalIntegral.integral_add_adjacent_intervals hInt1 hIntAB1).symm
  have hSplit2 : (∫ t in a..1, f t) = (∫ t in a..b, f t) + (∫ t in b..1, f t) :=
    (intervalIntegral.integral_add_adjacent_intervals hInt2 hInt3).symm
  have h1NN : 0 ≤ ∫ t in (0 : ℝ)..a, f t := intervalIntegral.integral_nonneg ha0 fun t _ => hfNN t
  have h3NN : 0 ≤ ∫ t in b..1, f t := intervalIntegral.integral_nonneg hb1 fun t _ => hfNN t
  have h2Ge : b - a ≤ ∫ t in a..b, f t := by
    calc b - a = ∫ _t in a..b, (1 : ℝ) := by simp
      _ ≤ ∫ t in a..b, f t := intervalIntegral.integral_mono_on hab intervalIntegrable_const hInt2
          fun t ht => hfOne t ht.1 ht.2
  linarith

private lemma intervalIntegrable_finset_sum_b2 {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction_on with
  | empty => simpa using intervalIntegrable_const
  | insert i s hi ih =>
    have hEq : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      funext t; exact Finset.sum_insert hi
    rw [hEq]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_b2 {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum_b2 s f a b fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma intervalIntegrable_of_measurable_bounded_b2 {f : ℝ → ℝ} {B : ℝ}
    (hfM : Measurable f) (h0 : ∀ t, 0 ≤ f t) (hB : ∀ t, f t ≤ B) :
    IntervalIntegrable f volume 0 1 := by
  have hc : IntervalIntegrable (fun _ : ℝ => B) volume 0 1 := intervalIntegrable_const
  refine ⟨hc.1.mono' hfM.aestronglyMeasurable ?_, hc.2.mono' hfM.aestronglyMeasurable ?_⟩
  · filter_upwards with t; rw [Real.norm_eq_abs, abs_of_nonneg (h0 t)]; exact hB t
  · filter_upwards with t; rw [Real.norm_eq_abs, abs_of_nonneg (h0 t)]; exact hB t

private lemma intervalIntegrable_extendZero_ind_poly_b2 {R0 M_dir : ℕ} (c : PaperRefinedCell R0)
    (g : ℝ → ℝ × ℝ) (hg : Measurable g) :
    IntervalIntegrable (fun t =>
      extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ))) (g t)) volume 0 1 := by
  have hMeasInd : Measurable (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ))) :=
    measurable_const.indicator (paperRefinedPoly_measurableSet R0 M_dir c)
  have hClosedSq : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} := by
    have : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} =
        (Prod.fst ⁻¹' Set.Ici (0 : ℝ)) ∩ (Prod.fst ⁻¹' Set.Iic (1 : ℝ)) ∩
        (Prod.snd ⁻¹' Set.Ici (0 : ℝ)) ∩ (Prod.snd ⁻¹' Set.Iic (1 : ℝ)) := by ext p; simp [and_assoc]
    rw [this]
    exact (((measurableSet_Ici.preimage measurable_fst).inter (measurableSet_Iic.preimage measurable_fst)).inter
      (measurableSet_Ici.preimage measurable_snd)).inter (measurableSet_Iic.preimage measurable_snd)
  have hMeasExt : Measurable (extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))) :=
    Measurable.ite hClosedSq hMeasInd measurable_const
  exact intervalIntegrable_of_measurable_bounded_b2 (B := 1) (hMeasExt.comp hg)
    (fun t => by unfold extendZero; split_ifs; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _; exact le_rfl)
    (fun t => by
      unfold extendZero; split_ifs
      · by_cases hp : g t ∈ paperRefinedPoly R0 M_dir c
        · rw [Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hp]; exact zero_le_one
      · exact zero_le_one)

/-- **GENERAL LATTICE-LINE-CELL CHORD UPPER BOUND (`card_refinedCell_inter_lineThroughPt_le`)**:
    For EVERY `n > 0`, EVERY primitive direction `d` (`d ≠ (0, 0)`), EVERY lattice point `v`, and
    EVERY refined cell `c : PaperRefinedCell R0`:
    `|(lineThroughPt d v ∩ paperRefinedCellPts c)| ≤ lambdaLine (1_{poly(c)}) d (v.1/n) (v.2/n) * n + 1`! -/
theorem card_refinedCell_inter_lineThroughPt_le {n R0 M_dir : ℕ} (hn : 0 < n)
    {d : ℤ × ℤ} (hdPrim : IsPrimitiveVec d) (hdNe : d ≠ (0, 0))
    (v : Fin n × Fin n) (c : PaperRefinedCell R0) :
    ((lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤
      lambdaLine (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
        d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) * (n : ℝ) + 1 := by
  set S := lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c
  set ρc : ℝ × ℝ → ℝ := Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ))
  set x0 : ℝ := (v.1.1 : ℝ) / (n : ℝ)
  set y0 : ℝ := (v.2.1 : ℝ) / (n : ℝ)
  have hρNN : ∀ p, 0 ≤ ρc p := fun p => Set.indicator_nonneg (fun _ _ => zero_le_one) p
  have hLamNN : 0 ≤ lambdaLine ρc d x0 y0 := lambdaLine_nonneg_of_nonneg hρNN d x0 y0
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hNE : S.Nonempty
  · rcases hNE with ⟨p₀, hp₀⟩
    have hrPos : (0 : ℝ) < (rInfVec d : ℝ) := by
      have : 0 < rInfVec d := by
        unfold rInfVec; by_contra h0
        exact hdNe (Prod.ext (Int.natAbs_eq_zero.mp (by omega)) (Int.natAbs_eq_zero.mp (by omega)))
      exact_mod_cast this
    have hParam : ∀ q ∈ S, ∃ t : ℤ,
        (q.1.1 : ℤ) - (p₀.1.1 : ℤ) = t * d.1 ∧ (q.2.1 : ℤ) - (p₀.2.1 : ℤ) = t * d.2 := by
      intro q hq
      have hqL : d.1 * (q.2.1 : ℤ) - d.2 * (q.1.1 : ℤ) = d.1 * (v.2.1 : ℤ) - d.2 * (v.1.1 : ℤ) :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp hq).1).2
      have hpL : d.1 * (p₀.2.1 : ℤ) - d.2 * (p₀.1.1 : ℤ) = d.1 * (v.2.1 : ℤ) - d.2 * (v.1.1 : ℤ) :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp hp₀).1).2
      have hDet : det2 d ((q.1.1 : ℤ) - (p₀.1.1 : ℤ), (q.2.1 : ℤ) - (p₀.2.1 : ℤ)) = 0 := by
        unfold det2; dsimp only; linarith
      have hEq := primitive_det_zero_int_line_param hdPrim hDet
      exact ⟨_, (congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
    let tOf : Fin n × Fin n → ℤ := fun q => if h : q ∈ S then Classical.choose (hParam q h) else 0
    have htSpec : ∀ q (hq : q ∈ S),
        (q.1.1 : ℤ) - (p₀.1.1 : ℤ) = tOf q * d.1 ∧ (q.2.1 : ℤ) - (p₀.2.1 : ℤ) = tOf q * d.2 := fun q hq => by
      dsimp only [tOf]; rw [dif_pos hq]; exact Classical.choose_spec (hParam q hq)
    have htInj : Set.InjOn tOf (S : Set (Fin n × Fin n)) := by
      intro q₁ hq₁ q₂ hq₂ hEq
      have h1 := htSpec q₁ hq₁; have h2 := htSpec q₂ hq₂; rw [hEq] at h1
      have hx : (q₁.1.1 : ℤ) = (q₂.1.1 : ℤ) := by linarith [h1.1, h2.1]
      have hy : (q₁.2.1 : ℤ) = (q₂.2.1 : ℤ) := by linarith [h1.2, h2.2]
      exact Prod.ext (Fin.ext (Int.ofNat.inj hx)) (Fin.ext (Int.ofNat.inj hy))
    set T : Finset ℤ := S.image tOf
    have hTCard : T.card = S.card := Finset.card_image_of_injOn htInj
    have hTNE : T.Nonempty := ⟨tOf p₀, Finset.mem_image_of_mem tOf hp₀⟩
    set tMin := T.min' hTNE
    set tMax := T.max' hTNE
    have hMinLeMax : tMin ≤ tMax := Finset.min'_le T tMax (Finset.max'_mem T hTNE)
    have hSubIcc : T ⊆ Finset.Icc tMin tMax := fun t ht =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le T t ht, Finset.le_max' T t ht⟩
    have hCardLeSpan : (S.card : ℝ) ≤ ((tMax - tMin : ℤ) : ℝ) + 1 := by
      have hNat : S.card ≤ (tMax - tMin).toNat + 1 := by
        rw [← hTCard]
        have h1 := Finset.card_le_card hSubIcc
        rw [Int.card_Icc] at h1; omega
      have hCast : (S.card : ℝ) ≤ (((tMax - tMin).toNat : ℕ) : ℝ) + 1 := by exact_mod_cast hNat
      have hToNat : (((tMax - tMin).toNat : ℕ) : ℝ) = ((tMax - tMin : ℤ) : ℝ) := by
        have hEqZ : ((tMax - tMin).toNat : ℤ) = tMax - tMin := Int.toNat_of_nonneg (by omega)
        exact_mod_cast hEqZ
      linarith
    rcases Finset.mem_image.mp (Finset.min'_mem T hTNE) with ⟨qMin, hqMinS, hqMinT⟩
    rcases Finset.mem_image.mp (Finset.max'_mem T hTNE) with ⟨qMax, hqMaxS, hqMaxT⟩
    have hMinSpec := htSpec qMin hqMinS; rw [hqMinT] at hMinSpec
    have hMaxSpec := htSpec qMax hqMaxS; rw [hqMaxT] at hMaxSpec
    have hDiffX : (qMax.1.1 : ℤ) - (qMin.1.1 : ℤ) = (tMax - tMin) * d.1 := by linarith [hMaxSpec.1, hMinSpec.1]
    have hDiffY : (qMax.2.1 : ℤ) - (qMin.2.1 : ℤ) = (tMax - tMin) * d.2 := by linarith [hMaxSpec.2, hMinSpec.2]
    set PMin : ℝ × ℝ := ((qMin.1.1 : ℝ) / (n : ℝ), (qMin.2.1 : ℝ) / (n : ℝ))
    set PMax : ℝ × ℝ := ((qMax.1.1 : ℝ) / (n : ℝ), (qMax.2.1 : ℝ) / (n : ℝ))
    have hPMinMem : PMin ∈ paperRefinedPoly R0 M_dir c := by
      refine ⟨by positivity, (div_lt_one hnPos).mpr (Nat.cast_lt.mpr qMin.1.2),
              by positivity, (div_lt_one hnPos).mpr (Nat.cast_lt.mpr qMin.2.2), ?_⟩
      rw [paperRefinedCellOfReal_eq_ofPt hn R0 M_dir qMin]
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hqMinS).2).2
    have hPMaxMem : PMax ∈ paperRefinedPoly R0 M_dir c := by
      refine ⟨by positivity, (div_lt_one hnPos).mpr (Nat.cast_lt.mpr qMax.1.2),
              by positivity, (div_lt_one hnPos).mpr (Nat.cast_lt.mpr qMax.2.2), ?_⟩
      rw [paperRefinedCellOfReal_eq_ofPt hn R0 M_dir qMax]
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hqMaxS).2).2
    have hConv := paperRefinedPoly_convex R0 M_dir c
    have hSpanLe : ((tMax - tMin : ℤ) : ℝ) ≤ lambdaLine ρc d x0 y0 * (n : ℝ) := by
      by_cases hZeroSpan : tMax = tMin
      · rw [hZeroSpan, sub_self, Int.cast_zero]; exact mul_nonneg hLamNN hnPos.le
      · have hSpanPos : (0 : ℝ) < ((tMax - tMin : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < tMax - tMin)
        unfold lambdaLine pChord
        have hParamMin := lineThroughPt_real_param_eq hn hdNe v (Finset.mem_inter.mp hqMinS).1
        have hParamMax := lineThroughPt_real_param_eq hn hdNe v (Finset.mem_inter.mp hqMaxS).1
        by_cases hH : d.2.natAbs ≤ d.1.natAbs
        · rw [if_pos hH]
          have hrEq : rInfVec d = d.1.natAbs := by unfold rInfVec; omega
          have hDiffXR : PMax.1 - PMin.1 = ((tMax - tMin : ℤ) : ℝ) * (d.1 : ℝ) / (n : ℝ) := by
            dsimp only [PMax, PMin]
            have hC : ((qMax.1.1 : ℝ) - (qMin.1.1 : ℝ)) = ((tMax - tMin : ℤ) : ℝ) * (d.1 : ℝ) := by
              exact_mod_cast hDiffX
            rw [← sub_div, hC]
          have hAbsX : |PMax.1 - PMin.1| = ((tMax - tMin : ℤ) : ℝ) * (rInfVec d : ℝ) / (n : ℝ) := by
            rw [hDiffXR, abs_div, abs_mul, abs_of_pos hSpanPos, abs_of_pos hnPos, hrEq,
                ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          set a := min PMin.1 PMax.1
          set b := max PMin.1 PMax.1
          have ha0 : 0 ≤ a := le_min hPMinMem.1 hPMaxMem.1
          have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
          have hb1 : b ≤ 1 := max_le hPMinMem.2.1.le hPMaxMem.2.1.le
          have hba : b - a = |PMax.1 - PMin.1| := by
            dsimp only [a, b]; rcases le_total PMin.1 PMax.1 with hLe | hLe
            · rw [min_eq_left hLe, max_eq_right hLe, abs_of_nonneg (sub_nonneg.mpr hLe)]
            · rw [min_eq_right hLe, max_eq_left hLe, abs_of_nonpos (sub_nonpos.mpr hLe)]; ring
          have hIntGe : b - a ≤ pH ρc x0 y0 ((d.2 : ℝ) / (d.1 : ℝ)) := by
            unfold pH
            refine intervalIntegral_ge_sub_of_ge_one_on_b2 ha0 hab hb1
              (intervalIntegrable_extendZero_ind_poly_b2 c
                (fun t => (t, y0 + ((d.2 : ℝ) / (d.1 : ℝ)) * (t - x0)))
                (measurable_id.prodMk (measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const)))))
              (fun t => by unfold extendZero; split_ifs; exact hρNN _; exact le_rfl) ?_
            intro t hta htb
            have hSubNe : PMax.1 - PMin.1 ≠ 0 := by
              intro h0; rw [h0, abs_zero] at hAbsX
              have hPos : (0 : ℝ) < ((tMax - tMin : ℤ) : ℝ) * (rInfVec d : ℝ) / (n : ℝ) := by positivity
              linarith
            set θ : ℝ := (t - PMin.1) / (PMax.1 - PMin.1)
            have hθ0 : 0 ≤ θ ∧ θ ≤ 1 := by
              dsimp only [θ, a, b] at hta htb ⊢
              rcases lt_or_gt_of_ne hSubNe with hNeg | hPos
              · have hLe : PMax.1 ≤ PMin.1 := le_of_lt (sub_neg.mp hNeg)
                rw [min_eq_right hLe] at hta; rw [max_eq_left hLe] at htb
                exact ⟨div_nonneg_of_nonpos (by linarith) hNeg.le, (div_le_iff_of_neg hNeg).mpr (by linarith)⟩
              · have hLe : PMin.1 ≤ PMax.1 := le_of_lt (sub_pos.mp hPos)
                rw [min_eq_left hLe] at hta; rw [max_eq_right hLe] at htb
                exact ⟨div_nonneg (by linarith) hPos.le, (div_le_one hPos).mpr (by linarith)⟩
            have hMemConv : (1 - θ) • PMin + θ • PMax ∈ paperRefinedPoly R0 M_dir c :=
              hConv hPMinMem hPMaxMem (by linarith) hθ0.1 (by ring)
            have hPtEq : (1 - θ) • PMin + θ • PMax = (t, y0 + ((d.2 : ℝ) / (d.1 : ℝ)) * (t - x0)) := by
              apply Prod.ext
              · change (1 - θ) * PMin.1 + θ * PMax.1 = t; dsimp only [θ]; field_simp [hSubNe]; ring
              · change (1 - θ) * PMin.2 + θ * PMax.2 = y0 + ((d.2 : ℝ) / (d.1 : ℝ)) * (t - x0)
                have hXEq : (1 - θ) * PMin.1 + θ * PMax.1 = t := by dsimp only [θ]; field_simp [hSubNe]; ring
                have hYMin : PMin.2 = y0 + ((d.2 : ℝ) / (d.1 : ℝ)) * (PMin.1 - x0) := hParamMin.1 hH
                have hYMax : PMax.2 = y0 + ((d.2 : ℝ) / (d.1 : ℝ)) * (PMax.1 - x0) := hParamMax.1 hH
                rw [hYMin, hYMax]
                calc (1 - θ) * (y0 + (d.2 : ℝ) / (d.1 : ℝ) * (PMin.1 - x0)) +
                      θ * (y0 + (d.2 : ℝ) / (d.1 : ℝ) * (PMax.1 - x0))
                    = y0 + (d.2 : ℝ) / (d.1 : ℝ) * (((1 - θ) * PMin.1 + θ * PMax.1) - x0) := by ring
                  _ = _ := by rw [hXEq]
            rw [hPtEq] at hMemConv
            unfold extendZero
            rw [if_pos ⟨hMemConv.1, hMemConv.2.1.le, hMemConv.2.2.1, hMemConv.2.2.2.1.le⟩]
            dsimp only [ρc]; rw [Set.indicator_of_mem hMemConv]
          rw [hba, hAbsX] at hIntGe
          have hStep := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hIntGe hrPos.le) hnPos.le
          have hSimp : ((tMax - tMin : ℤ) : ℝ) * (rInfVec d : ℝ) / (n : ℝ) / (rInfVec d : ℝ) * (n : ℝ) =
              ((tMax - tMin : ℤ) : ℝ) := by field_simp [hrPos.ne', hnPos.ne']
          linarith
        · rw [if_neg hH]
          have hV : d.1.natAbs < d.2.natAbs := by omega
          have hrEq : rInfVec d = d.2.natAbs := by unfold rInfVec; omega
          have hDiffYR : PMax.2 - PMin.2 = ((tMax - tMin : ℤ) : ℝ) * (d.2 : ℝ) / (n : ℝ) := by
            dsimp only [PMax, PMin]
            have hC : ((qMax.2.1 : ℝ) - (qMin.2.1 : ℝ)) = ((tMax - tMin : ℤ) : ℝ) * (d.2 : ℝ) := by
              exact_mod_cast hDiffY
            rw [← sub_div, hC]
          have hAbsY : |PMax.2 - PMin.2| = ((tMax - tMin : ℤ) : ℝ) * (rInfVec d : ℝ) / (n : ℝ) := by
            rw [hDiffYR, abs_div, abs_mul, abs_of_pos hSpanPos, abs_of_pos hnPos, hrEq,
                ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          set a := min PMin.2 PMax.2
          set b := max PMin.2 PMax.2
          have ha0 : 0 ≤ a := le_min hPMinMem.2.2.1 hPMaxMem.2.2.1
          have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
          have hb1 : b ≤ 1 := max_le hPMinMem.2.2.2.1.le hPMaxMem.2.2.2.1.le
          have hba : b - a = |PMax.2 - PMin.2| := by
            dsimp only [a, b]; rcases le_total PMin.2 PMax.2 with hLe | hLe
            · rw [min_eq_left hLe, max_eq_right hLe, abs_of_nonneg (sub_nonneg.mpr hLe)]
            · rw [min_eq_right hLe, max_eq_left hLe, abs_of_nonpos (sub_nonpos.mpr hLe)]; ring
          have hIntGe : b - a ≤ pV ρc x0 y0 ((d.1 : ℝ) / (d.2 : ℝ)) := by
            unfold pV
            refine intervalIntegral_ge_sub_of_ge_one_on_b2 ha0 hab hb1
              (intervalIntegrable_extendZero_ind_poly_b2 c
                (fun t => (x0 + ((d.1 : ℝ) / (d.2 : ℝ)) * (t - y0), t))
                ((measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const))).prodMk measurable_id))
              (fun t => by unfold extendZero; split_ifs; exact hρNN _; exact le_rfl) ?_
            intro t hta htb
            have hSubNe : PMax.2 - PMin.2 ≠ 0 := by
              intro h0; rw [h0, abs_zero] at hAbsY
              have hPos : (0 : ℝ) < ((tMax - tMin : ℤ) : ℝ) * (rInfVec d : ℝ) / (n : ℝ) := by positivity
              linarith
            set θ : ℝ := (t - PMin.2) / (PMax.2 - PMin.2)
            have hθ0 : 0 ≤ θ ∧ θ ≤ 1 := by
              dsimp only [θ, a, b] at hta htb ⊢
              rcases lt_or_gt_of_ne hSubNe with hNeg | hPos
              · have hLe : PMax.2 ≤ PMin.2 := le_of_lt (sub_neg.mp hNeg)
                rw [min_eq_right hLe] at hta; rw [max_eq_left hLe] at htb
                exact ⟨div_nonneg_of_nonpos (by linarith) hNeg.le, (div_le_iff_of_neg hNeg).mpr (by linarith)⟩
              · have hLe : PMin.2 ≤ PMax.2 := le_of_lt (sub_pos.mp hPos)
                rw [min_eq_left hLe] at hta; rw [max_eq_right hLe] at htb
                exact ⟨div_nonneg (by linarith) hPos.le, (div_le_one hPos).mpr (by linarith)⟩
            have hMemConv : (1 - θ) • PMin + θ • PMax ∈ paperRefinedPoly R0 M_dir c :=
              hConv hPMinMem hPMaxMem (by linarith) hθ0.1 (by ring)
            have hPtEq : (1 - θ) • PMin + θ • PMax = (x0 + ((d.1 : ℝ) / (d.2 : ℝ)) * (t - y0), t) := by
              apply Prod.ext
              · change (1 - θ) * PMin.1 + θ * PMax.1 = x0 + ((d.1 : ℝ) / (d.2 : ℝ)) * (t - y0)
                have hYEq : (1 - θ) * PMin.2 + θ * PMax.2 = t := by dsimp only [θ]; field_simp [hSubNe]; ring
                have hXMin : PMin.1 = x0 + ((d.1 : ℝ) / (d.2 : ℝ)) * (PMin.2 - y0) := hParamMin.2 hV
                have hXMax : PMax.1 = x0 + ((d.1 : ℝ) / (d.2 : ℝ)) * (PMax.2 - y0) := hParamMax.2 hV
                rw [hXMin, hXMax]
                calc (1 - θ) * (x0 + (d.1 : ℝ) / (d.2 : ℝ) * (PMin.2 - y0)) +
                      θ * (x0 + (d.1 : ℝ) / (d.2 : ℝ) * (PMax.2 - y0))
                    = x0 + (d.1 : ℝ) / (d.2 : ℝ) * (((1 - θ) * PMin.2 + θ * PMax.2) - y0) := by ring
                  _ = _ := by rw [hYEq]
              · change (1 - θ) * PMin.2 + θ * PMax.2 = t; dsimp only [θ]; field_simp [hSubNe]; ring
            rw [hPtEq] at hMemConv
            unfold extendZero
            rw [if_pos ⟨hMemConv.1, hMemConv.2.1.le, hMemConv.2.2.1, hMemConv.2.2.2.1.le⟩]
            dsimp only [ρc]; rw [Set.indicator_of_mem hMemConv]
          rw [hba, hAbsY] at hIntGe
          have hStep := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hIntGe hrPos.le) hnPos.le
          have hSimp : ((tMax - tMin : ℤ) : ℝ) * (rInfVec d : ℝ) / (n : ℝ) / (rInfVec d : ℝ) * (n : ℝ) =
              ((tMax - tMin : ℤ) : ℝ) := by field_simp [hrPos.ne', hnPos.ne']
          linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hNE
    rw [hNE, Finset.card_empty, Nat.cast_zero]
    linarith [mul_nonneg hLamNN hnPos.le]

/-- Pairwise disjointness of refined polygons gives `∑_{c ∈ S} lambdaLine (1_{poly(c)}) d x y ≤ 1 / rInfVec d`! -/
theorem sum_lambdaLine_refinedPolys_le_inv_rInf {R0 M_dir : ℕ}
    (S : Finset (PaperRefinedCell R0)) {d : ℤ × ℤ} (hdNe : d ≠ (0, 0)) (x0 y0 : ℝ) :
    (∑ c ∈ S, lambdaLine (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ))) d x0 y0) ≤
      (1 : ℝ) / (rInfVec d : ℝ) := by
  have hrPos : (0 : ℝ) < (rInfVec d : ℝ) := by
    have : 0 < rInfVec d := by
      unfold rInfVec; by_contra h0
      exact hdNe (Prod.ext (Int.natAbs_eq_zero.mp (by omega)) (Int.natAbs_eq_zero.mp (by omega)))
    exact_mod_cast this
  have hPtLe1 : ∀ p : ℝ × ℝ,
      (∑ c ∈ S, extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ))) p) ≤ 1 := by
    intro p
    by_cases hIn : 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1
    · set c₀ := paperRefinedCellOfReal R0 M_dir p
      have hOnly : ∀ c ∈ S, c ≠ c₀ →
          extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ))) p = 0 := by
        intro c _ hne
        have hNM : p ∉ paperRefinedPoly R0 M_dir c := fun hp => hne hp.2.2.2.2.symm
        unfold extendZero; split_ifs; rw [Set.indicator_of_notMem hNM]; rfl
      by_cases hc₀ : c₀ ∈ S
      · rw [Finset.sum_eq_single c₀ hOnly (fun h => (h hc₀).elim)]
        unfold extendZero; split_ifs
        · by_cases hp : p ∈ paperRefinedPoly R0 M_dir c₀
          · rw [Set.indicator_of_mem hp]
          · rw [Set.indicator_of_notMem hp]; exact zero_le_one
        · exact zero_le_one
      · rw [Finset.sum_eq_zero fun c hc => hOnly c hc (fun h => hc₀ (h ▸ hc))]; exact zero_le_one
    · rw [Finset.sum_eq_zero fun c _ => by
        have hNM : p ∉ paperRefinedPoly R0 M_dir c := fun hp => hIn ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
        unfold extendZero; split_ifs; rw [Set.indicator_of_notMem hNM]; rfl]
      exact zero_le_one
  unfold lambdaLine pChord
  by_cases hH : d.2.natAbs ≤ d.1.natAbs
  · simp only [hH, ↓reduceIte]
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hrPos.le
    unfold pH
    have hIntC : ∀ c ∈ S, IntervalIntegrable (fun t =>
        extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
          (t, y0 + ((d.2 : ℝ) / (d.1 : ℝ)) * (t - x0))) volume 0 1 := fun c _ =>
      intervalIntegrable_extendZero_ind_poly_b2 c _
        (measurable_id.prodMk (measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const))))
    rw [← intervalIntegral_finset_sum_b2 S _ 0 1 hIntC]
    calc _ ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_finset_sum_b2 S _ 0 1 hIntC)
            intervalIntegrable_const fun t _ => hPtLe1 _
      _ = 1 := by simp
  · simp only [hH, ↓reduceIte]
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hrPos.le
    unfold pV
    have hIntC : ∀ c ∈ S, IntervalIntegrable (fun t =>
        extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
          (x0 + ((d.1 : ℝ) / (d.2 : ℝ)) * (t - y0), t)) volume 0 1 := fun c _ =>
      intervalIntegrable_extendZero_ind_poly_b2 c _
        ((measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const))).prodMk measurable_id)
    rw [← intervalIntegral_finset_sum_b2 S _ 0 1 hIntC]
    calc _ ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_finset_sum_b2 S _ 0 1 hIntC)
            intervalIntegrable_const fun t _ => hPtLe1 _
      _ = 1 := by simp

/-- **EXACT BAND-2 SUBSTANTIAL-CELL `hSubstGeom` + `hLamNN` + `hLamSum` DISCHARGE**:
    For all sufficiently large `n` and ANY Band-2 line `lineThroughPt d v` (`d` primitive, `r = rInfVec d`),
    defines `lamC c := (165000 : ℝ) * lambdaLine (1_{poly(c)}) d (v.1/n) (v.2/n)` and proves:
    1. `0 ≤ lamC c` for all `c`,
    2. `∑ c ∈ A_cur k, lamC c ≤ 165000 / r = certScheduleBaseActual.uMax / r`,
    3. For every substantial cell `c ∈ A_cur k`, `pCell k c * (|L ∩ C| / |C|) ≤ lamC c / n`! -/
theorem exists_N_band2_subst_geom_and_lamSum {R0 M_dir : ℕ} (hM : 0 < M_dir) :
    ∃ N_b2g : ℕ, 3 ≤ N_b2g ∧ ∀ n ≥ N_b2g, ∀ (hn : 0 < n),
      ∀ k < Nat.floor (certMass * (n : ℝ)),
        ∀ {d : ℤ × ℤ}, IsPrimitiveVec d → d ≠ (0, 0) → ∀ v : Fin n × Fin n,
          let lamC : PaperRefinedCell R0 → ℝ := fun c =>
            (165000 : ℝ) * lambdaLine (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
              d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
          (∀ c ∈ unifiedStageActiveCells R0 M_dir (certStageOfStep n k), 0 ≤ lamC c) ∧
          (∑ c ∈ unifiedStageActiveCells R0 M_dir (certStageOfStep n k), lamC c ≤
            (165000 : ℝ) / (rInfVec d : ℝ)) ∧
          (∀ c ∈ unifiedStageActiveCells R0 M_dir (certStageOfStep n k),
            isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c →
            unifiedStagePCell R0 M_dir (certStageOfStep n k) c *
              (((lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) /
                ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) ≤ lamC c / (n : ℝ)) := by
  obtain ⟨N_ne, hNne1, hNEBound⟩ := exists_N_pos_area_cell_nonempty R0 M_dir hM
  obtain ⟨N_area, hAreaBound⟩ := exists_N_areaAcc (R0 := R0) (M_dir := M_dir) hM (by norm_num : (0 : ℝ) < 1 / 100)
  -- Need `n^{1 - 0.10 * certEps0} ≥ 200` so `(1 + 2 / M_sub) * (1 + 1/100) * 160000 ≤ 165000`!
  have hExpPos : 0 < 1 - (1 / 10 : ℝ) * certEps0 := by unfold certEps0; norm_num
  -- Since `1 - 0.1 * certEps0 > 1/2`, for `n ≥ 40000`, `n^{1 - 0.1 * certEps0} ≥ √n ≥ 200`!
  refine ⟨max (max (max N_ne N_area) 40000) 3, le_max_right _ _, fun n hnGe hn k hk d hdPrim hdNe v => ?_⟩
  intro lamC
  have hnNe : N_ne ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe))
  have hnArea : N_area ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe))
  have hn40k : 40000 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMsubGe200 : (200 : ℝ) ≤ (n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0) := by
    have hHalfLe : (1 / 2 : ℝ) ≤ 1 - (1 / 10 : ℝ) * certEps0 := by unfold certEps0; norm_num
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hPow1 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hHalfLe
    have hSqrt : (200 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have h40kR : (40000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40k
      have : Real.sqrt 40000 ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt h40kR
      have h200 : Real.sqrt 40000 = 200 := by
        rw [show (40000 : ℝ) = 200 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    linarith
  refine ⟨fun c _ => ?_, ?_, fun c hc hSub => ?_⟩
  · dsimp only [lamC]
    exact mul_nonneg (by norm_num) (lambdaLine_nonneg_of_nonneg
      (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) _ _ _)
  · calc (∑ c ∈ unifiedStageActiveCells R0 M_dir (certStageOfStep n k), lamC c)
        = (165000 : ℝ) * ∑ c ∈ unifiedStageActiveCells R0 M_dir (certStageOfStep n k),
            lambdaLine (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
              d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) := by
          dsimp only [lamC]; rw [Finset.mul_sum]
      _ ≤ (165000 : ℝ) * ((1 : ℝ) / (rInfVec d : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_lambdaLine_refinedPolys_le_inv_rInf _ hdNe _ _) (by norm_num)
      _ = (165000 : ℝ) / (rInfVec d : ℝ) := by ring
  · have hcP := paperRefinedCell_active_properties hk hc
    have hCardNE : (paperRefinedCellPts hn R0 M_dir c).card ≠ 0 := hNEBound n hnNe hn c hcP.1 hcP.2.1
    have hCardPos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hCardNE)
    have hAcc := (hAreaBound n hnArea hn c hcP.1 hCardNE).2
    have hRatioLe : polyArea R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤
        1 + (1 / 100 : ℝ) := by linarith [(abs_le.mp hAcc).2]
    have hInvCard : polyArea R0 M_dir c / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤
        (101 / 100 : ℝ) / ((n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ hCardPos (sq_pos_of_pos hnPos)]
      have hMul := (div_le_iff₀ hCardPos).mp hRatioLe
      linarith
    have hPCellEq : unifiedStagePCell R0 M_dir (certStageOfStep n k) c =
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n k) c * polyArea R0 M_dir c :=
      unifiedStagePCellGen_eq_vel_mul_polyArea (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass R0 M_dir (certStageOfStep n k) hc
    have hVelNN : 0 ≤ unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n k) c := by unfold unifiedStageCellVelGen; split_ifs <;> positivity
    have hVelLe : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n k) c ≤ 160000 := stage_cell_velocity_le _ c
    set L_c := lambdaLine (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
      d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
    have hLNN : 0 ≤ L_c := lambdaLine_nonneg_of_nonneg
      (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) _ _ _
    have hCntLe := card_refinedCell_inter_lineThroughPt_le hn (M_dir := M_dir) hdPrim hdNe v c
    have hAbsorb : ((lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤
        (101 / 100 : ℝ) * (L_c * (n : ℝ)) := by
      have hS := substantial_additive_absorption (cnt := ((lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ))
        (chord := L_c * (n : ℝ)) (M := 200) hCntLe (le_trans hMsubGe200 hSub) (by norm_num)
      linarith only [hS]
    have hProd : unifiedStagePCell R0 M_dir (certStageOfStep n k) c / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤
        160000 * ((101 / 100 : ℝ) / ((n : ℝ) ^ 2)) := by
      rw [hPCellEq, mul_div_assoc]
      exact mul_le_mul hVelLe hInvCard (div_nonneg (by unfold polyArea; exact ENNReal.toReal_nonneg) hCardPos.le) (by norm_num)
    calc unifiedStagePCell R0 M_dir (certStageOfStep n k) c *
          (((lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) /
            ((paperRefinedCellPts hn R0 M_dir c).card : ℝ))
        = (unifiedStagePCell R0 M_dir (certStageOfStep n k) c / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) *
          ((lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by ring
      _ ≤ (160000 * ((101 / 100 : ℝ) / ((n : ℝ) ^ 2))) * ((101 / 100 : ℝ) * (L_c * (n : ℝ))) :=
          mul_le_mul hProd hAbsorb (Nat.cast_nonneg _) (by positivity)
      _ = (160000 * (101 / 100 : ℝ) * (101 / 100 : ℝ)) * L_c / (n : ℝ) := by field_simp [hnPos.ne']
      _ ≤ (165000 : ℝ) * L_c / (n : ℝ) := by
          apply div_le_div_of_nonneg_right _ hnPos.le
          nlinarith only [hLNN]
      _ = lamC c / (n : ℝ) := rfl

end NoThreeInLine.Closure

