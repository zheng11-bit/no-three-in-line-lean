import Mathlib.Analysis.SpecialFunctions.Log.Basic
import NoThreeInLine.Closure.ConcreteGloFullWiring
import NoThreeInLine.Closure.ConcreteConStkTails

/-!
# Concrete Global Asymptotic Instantiations: Polygon Area Accuracy, Sharp Exponent & Deterministic Rules

Discharges the concrete analytical and deterministic prerequisites for `I_glo` directly on
`concretePaperSpecFull` (ZERO `sorry`, strictly standard Lean axioms):

1. **Universal Lattice-to-Lebesgue Polygon Area Accuracy (`paperRefinedCellPts_card_sub_polyArea_mul_sq_le`,
   `exists_N_areaAcc`)**:
   Using the exact `1/n × 1/n` square tiling of `[0, 1)²` and a universal `5 * n` boundary-square
   bound per linear boundary line (independent of slope, `M_dir`, and `R0`), proves
   `|N_C - polyArea(C) * n²| ≤ 10 * (3 + |D_{≤ R0}|) * n` for EVERY `c : PaperRefinedCell R0` and
   EVERY `n ≥ 1`, hence discharging `hAreaAcc` (`|polyArea * n² / N_C - 1| ≤ ε_area`) uniformly
   over all positive-area refined cells for all sufficiently large `n`;
2. **Exact Telescoping Discrete Blocking Energy & Sharp Open-Site Exponent
   (`concreteAlphaDiscDerivStep_sum_integrals_eq_energy`, `concreteQSlHatGen_ge_of_alphaTot_le`,
   `concretePaperSpecFull_glo_liveWindow_tail_of_tripleTracking_sharp`)**:
   Proves the exact step-integral telescoping identity to the quadratic discrete blocking energy
   `discreteAlphaStepEnergy` and upgrades `concretePaperSpecFull_glo_liveWindow_tail_of_tripleTracking`
   to accept ANY sharp lower bound `qSl_min ≤ concreteQSlHatGen` (e.g. `n^{-(1 - ε_0/2)}`), avoiding
   the crude worst-case `certAlphaDiscDerivMax` exponent;
3. **Deterministic Threshold Discharges (`exists_N_hLow_add_pSub_le_one`,
   `exists_N_targetRate_le_one`, `not_ruleGloTargetLeOne_of_le_one`,
   `not_ruleGloOpenLower_of_qTrack`)**:
   Proves that for all sufficiently large `n`, `hLowMax + pSub ≤ 1`, `targetRate ≤ 1` (hence
   `ruleGloTargetLeOne` NEVER fires), and cell-count tracking `|open(A_c) - qRef| ≤ (1/4) qRef`
   deterministically implies `¬ ruleGloOpenLower spec concreteEmptyThresh`.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical MeasureTheory intervalIntegral
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process NoThreeInLine.Prob

/-! ### 1. Universal 1/n × 1/n Tiling & Polygon Area Accuracy (`hAreaAcc`) -/

private noncomputable def gridSq (n : ℕ) (p : Fin n × Fin n) : Set (ℝ × ℝ) :=
  Set.Ico ((p.1.1 : ℝ) / (n : ℝ)) (((p.1.1 : ℝ) + 1) / (n : ℝ)) ×ˢ
  Set.Ico ((p.2.1 : ℝ) / (n : ℝ)) (((p.2.1 : ℝ) + 1) / (n : ℝ))

private lemma gridSq_measurableSet (n : ℕ) (p : Fin n × Fin n) :
    MeasurableSet (gridSq n p) :=
  measurableSet_Ico.prod measurableSet_Ico

private lemma gridSq_subset_unitSquare {n : ℕ} (hn : 0 < n) (p : Fin n × Fin n) :
    gridSq n p ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  have hp1 : ((p.1.1 : ℝ) + 1) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hnPos]
    have : p.1.1 + 1 ≤ n := p.1.2
    exact_mod_cast this
  have hp2 : ((p.2.1 : ℝ) + 1) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hnPos]
    have : p.2.1 + 1 ≤ n := p.2.2
    exact_mod_cast this
  exact ⟨⟨le_trans (by positivity) hx0, lt_of_lt_of_le hx1 hp1⟩,
         ⟨le_trans (by positivity) hy0, lt_of_lt_of_le hy1 hp2⟩⟩

private lemma gridSq_volume {n : ℕ} (hn : 0 < n) (p : Fin n × Fin n) :
    volume (gridSq n p) = ENNReal.ofReal (1 / ((n : ℝ) ^ 2)) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold gridSq
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  have hLen : ∀ k : ℕ, ((k : ℝ) + 1) / (n : ℝ) - (k : ℝ) / (n : ℝ) = 1 / (n : ℝ) := fun k => by
    field_simp [hnPos.ne']; ring
  rw [hLen p.1.1, hLen p.2.1, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private lemma gridSq_volume_toReal {n : ℕ} (hn : 0 < n) (p : Fin n × Fin n) :
    (volume (gridSq n p)).toReal = 1 / ((n : ℝ) ^ 2) := by
  rw [gridSq_volume hn p, ENNReal.toReal_ofReal (by positivity)]

private lemma gridSq_disjoint {n : ℕ} (hn : 0 < n) {p₁ p₂ : Fin n × Fin n} (hne : p₁ ≠ p₂) :
    Disjoint (gridSq n p₁) (gridSq n p₂) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Set.disjoint_left]
  rintro ⟨x, y⟩ ⟨⟨hx1a, hx1b⟩, ⟨hy1a, hy1b⟩⟩ ⟨⟨hx2a, hx2b⟩, ⟨hy2a, hy2b⟩⟩
  have hEqCoord : ∀ {a b : ℕ} {z : ℝ},
      (a : ℝ) / (n : ℝ) ≤ z → z < ((a : ℝ) + 1) / (n : ℝ) →
      (b : ℝ) / (n : ℝ) ≤ z → z < ((b : ℝ) + 1) / (n : ℝ) → a = b := by
    intro a b z ha1 ha2 hb1 hb2
    have h1 : (a : ℝ) < (b : ℝ) + 1 := by
      have : (a : ℝ) / (n : ℝ) < ((b : ℝ) + 1) / (n : ℝ) := lt_of_le_of_lt ha1 hb2
      exact (div_lt_div_iff_of_pos_right hnPos).mp this
    have h2 : (b : ℝ) < (a : ℝ) + 1 := by
      have : (b : ℝ) / (n : ℝ) < ((a : ℝ) + 1) / (n : ℝ) := lt_of_le_of_lt hb1 ha2
      exact (div_lt_div_iff_of_pos_right hnPos).mp this
    have h1N : a < b + 1 := by exact_mod_cast h1
    have h2N : b < a + 1 := by exact_mod_cast h2
    omega
  apply hne
  ext
  · exact hEqCoord hx1a hx1b hx2a hx2b
  · exact hEqCoord hy1a hy1b hy2a hy2b

private lemma iUnion_gridSq_eq_unitSquare {n : ℕ} (hn : 0 < n) :
    (⋃ p : Fin n × Fin n, gridSq n p) = Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  ext ⟨x, y⟩
  simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ico]
  constructor
  · rintro ⟨p, hp⟩
    exact gridSq_subset_unitSquare hn p hp
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    have hnx0 : 0 ≤ (n : ℝ) * x := by positivity
    have hny0 : 0 ≤ (n : ℝ) * y := by positivity
    have hix : Nat.floor ((n : ℝ) * x) < n := (Nat.floor_lt hnx0).mpr (by nlinarith)
    have hiy : Nat.floor ((n : ℝ) * y) < n := (Nat.floor_lt hny0).mpr (by nlinarith)
    refine ⟨(⟨Nat.floor ((n : ℝ) * x), hix⟩, ⟨Nat.floor ((n : ℝ) * y), hiy⟩), ?_⟩
    unfold gridSq
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · dsimp only; rw [div_le_iff₀ hnPos, mul_comm x (n : ℝ)]; exact Nat.floor_le hnx0
    · dsimp only; rw [lt_div_iff₀ hnPos, mul_comm x (n : ℝ)]; exact Nat.lt_floor_add_one _
    · dsimp only; rw [div_le_iff₀ hnPos, mul_comm y (n : ℝ)]; exact Nat.floor_le hny0
    · dsimp only; rw [lt_div_iff₀ hnPos, mul_comm y (n : ℝ)]; exact Nat.lt_floor_add_one _

private lemma volume_toReal_eq_sum_gridSq {n : ℕ} (hn : 0 < n)
    {E : Set (ℝ × ℝ)} (hMeas : MeasurableSet E)
    (hSub : E ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) :
    (volume E).toReal = ∑ p : Fin n × Fin n, (volume (E ∩ gridSq n p)).toReal := by
  have hDecomp : E = ⋃ p ∈ (Finset.univ : Finset (Fin n × Fin n)), (E ∩ gridSq n p) := by
    ext q
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_inter_iff]
    constructor
    · intro hq
      have hU : q ∈ ⋃ p : Fin n × Fin n, gridSq n p := by
        rw [iUnion_gridSq_eq_unitSquare hn]; exact hSub hq
      rcases Set.mem_iUnion.mp hU with ⟨p, hp⟩
      exact ⟨p, hq, hp⟩
    · rintro ⟨_, hq, _⟩; exact hq
  have hDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n × Fin n)))
      (fun p => E ∩ gridSq n p) := by
    intro p₁ _ p₂ _ hne
    exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right (gridSq_disjoint hn hne)
  have hFin : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)), volume (E ∩ gridSq n p) ≠ ⊤ := by
    intro p _
    have hLe : volume (E ∩ gridSq n p) ≤ volume (gridSq n p) := measure_mono Set.inter_subset_right
    rw [gridSq_volume hn p] at hLe
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLe
  conv_lhs => rw [hDecomp]
  rw [measure_biUnion_finset hDisj (fun p _ => hMeas.inter (gridSq_measurableSet n p)),
      ENNReal.toReal_sum hFin]

/-- 1D integer interval cardinality bound: `|{k : Fin n | |a * k - r| ≤ R}| ≤ ⌊2R/|a|⌋ + 1`. -/
private lemma card_fin_near_const_le {n : ℕ} {a r R : ℝ} (ha : a ≠ 0) (hR : 0 ≤ R) :
    (Finset.univ.filter fun k : Fin n => |a * (k.1 : ℝ) - r| ≤ R).card ≤
      Nat.floor (2 * R / |a|) + 1 := by
  set S := Finset.univ.filter fun k : Fin n => |a * (k.1 : ℝ) - r| ≤ R
  by_cases hNE : S.Nonempty
  · let kMin := S.min' hNE
    let kMax := S.max' hNE
    have hMinMem : kMin ∈ S := S.min'_mem hNE
    have hMaxMem : kMax ∈ S := S.max'_mem hNE
    have hMinLe : kMin.1 ≤ kMax.1 := Fin.le_iff_val_le_val.mp (S.min'_le kMax hMaxMem)
    have h1 : |a * (kMin.1 : ℝ) - r| ≤ R := (Finset.mem_filter.mp hMinMem).2
    have h2 : |a * (kMax.1 : ℝ) - r| ≤ R := (Finset.mem_filter.mp hMaxMem).2
    have hDiff : |a| * ((kMax.1 - kMin.1 : ℕ) : ℝ) ≤ 2 * R := by
      have hCast : ((kMax.1 - kMin.1 : ℕ) : ℝ) = (kMax.1 : ℝ) - (kMin.1 : ℝ) :=
        Nat.cast_sub hMinLe
      rw [hCast, ← abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hMinLe)), ← abs_mul]
      have hEq : a * ((kMax.1 : ℝ) - (kMin.1 : ℝ)) =
          (a * (kMax.1 : ℝ) - r) - (a * (kMin.1 : ℝ) - r) := by ring
      rw [hEq]
      calc |(a * (kMax.1 : ℝ) - r) - (a * (kMin.1 : ℝ) - r)|
          ≤ |a * (kMax.1 : ℝ) - r| + |a * (kMin.1 : ℝ) - r| := abs_sub _ _
        _ ≤ R + R := add_le_add h2 h1
        _ = 2 * R := by ring
    have haPos : 0 < |a| := abs_pos.mpr ha
    have hGapR : ((kMax.1 - kMin.1 : ℕ) : ℝ) ≤ 2 * R / |a| := by
      rw [le_div_iff₀ haPos, mul_comm]; exact hDiff
    have hGapN : kMax.1 - kMin.1 ≤ Nat.floor (2 * R / |a|) :=
      Nat.le_floor hGapR
    have hCardSub : S.card ≤ (Finset.Icc kMin.1 kMax.1).card := by
      have hInj : Set.InjOn (fun k : Fin n => k.1) ↑S := fun x _ y _ h => Fin.ext h
      rw [← Finset.card_image_of_injOn hInj]
      apply Finset.card_le_card
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      exact Finset.mem_Icc.mpr ⟨Fin.le_iff_val_le_val.mp (S.min'_le k hk),
        Fin.le_iff_val_le_val.mp (S.le_max' k hk)⟩
    rw [Nat.card_Icc] at hCardSub
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hNE, Finset.card_empty]
    exact Nat.zero_le _

/-- **Universal `5 * n` Boundary-Square Bound Per Linear Line** (completely independent of slope!):
    For ANY nonzero linear functional `(α, β) ≠ (0, 0)` and ANY constant `γ : ℝ`, the number of
    lattice sites `p ∈ Fin n × Fin n` with `|α (p.1/n) + β (p.2/n) - γ| ≤ (|α| + |β|)/n` is `≤ 5 * n`. -/
theorem card_finProd_near_line_le {n : ℕ} (hn : 0 < n) {α β γ : ℝ} (hNZ : α ≠ 0 ∨ β ≠ 0) :
    (Finset.univ.filter fun p : Fin n × Fin n =>
      |α * ((p.1.1 : ℝ) / (n : ℝ)) + β * ((p.2.1 : ℝ) / (n : ℝ)) - γ| ≤
        (|α| + |β|) / (n : ℝ)).card ≤ 5 * n := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hScale : ∀ p : Fin n × Fin n,
      |α * ((p.1.1 : ℝ) / (n : ℝ)) + β * ((p.2.1 : ℝ) / (n : ℝ)) - γ| ≤ (|α| + |β|) / (n : ℝ) ↔
      |α * (p.1.1 : ℝ) + β * (p.2.1 : ℝ) - γ * (n : ℝ)| ≤ |α| + |β| := fun p => by
    have hEq : α * ((p.1.1 : ℝ) / (n : ℝ)) + β * ((p.2.1 : ℝ) / (n : ℝ)) - γ =
        (α * (p.1.1 : ℝ) + β * (p.2.1 : ℝ) - γ * (n : ℝ)) / (n : ℝ) := by
      field_simp [hnPos.ne']
    rw [hEq, abs_div, abs_of_pos hnPos, div_le_div_iff_of_pos_right hnPos]
  by_cases hCmp : |α| ≤ |β|
  · have hβPos : 0 < |β| := by
      rcases hNZ with hα | hβ
      · exact lt_of_lt_of_le (abs_pos.mpr hα) hCmp
      · exact abs_pos.mpr hβ
    have hβNe : β ≠ 0 := abs_pos.mp hβPos
    have hFloor4 : Nat.floor (2 * (|α| + |β|) / |β|) ≤ 4 := by
      apply Nat.le_of_lt_succ
      rw [Nat.floor_lt (by positivity), div_lt_iff₀ hβPos]
      push_cast; linarith
    have hFiber : ∀ x : Fin n,
        (Finset.univ.filter fun y : Fin n =>
          |α * ((x.1 : ℝ) / (n : ℝ)) + β * ((y.1 : ℝ) / (n : ℝ)) - γ| ≤
            (|α| + |β|) / (n : ℝ)).card ≤ 5 := fun x => by
      have hEqF : (Finset.univ.filter fun y : Fin n =>
          |α * ((x.1 : ℝ) / (n : ℝ)) + β * ((y.1 : ℝ) / (n : ℝ)) - γ| ≤ (|α| + |β|) / (n : ℝ)) =
          (Finset.univ.filter fun y : Fin n =>
            |β * (y.1 : ℝ) - (γ * (n : ℝ) - α * (x.1 : ℝ))| ≤ |α| + |β|) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hScale (x, y)]
        have hSub : α * (x.1 : ℝ) + β * (y.1 : ℝ) - γ * (n : ℝ) =
            β * (y.1 : ℝ) - (γ * (n : ℝ) - α * (x.1 : ℝ)) := by ring
        rw [hSub]
      rw [hEqF]
      exact le_trans (card_fin_near_const_le hβNe (by positivity)) (by omega)
    calc (Finset.univ.filter fun p : Fin n × Fin n =>
            |α * ((p.1.1 : ℝ) / (n : ℝ)) + β * ((p.2.1 : ℝ) / (n : ℝ)) - γ| ≤
              (|α| + |β|) / (n : ℝ)).card
        = ∑ x : Fin n, (Finset.univ.filter fun y : Fin n =>
            |α * ((x.1 : ℝ) / (n : ℝ)) + β * ((y.1 : ℝ) / (n : ℝ)) - γ| ≤
              (|α| + |β|) / (n : ℝ)).card := by
            simp only [Finset.card_filter, Fintype.sum_prod_type]
      _ ≤ ∑ _x : Fin n, 5 := Finset.sum_le_sum fun x _ => hFiber x
      _ = 5 * n := by simp [mul_comm]
  · push Not at hCmp
    have hαPos : 0 < |α| := lt_of_le_of_lt (abs_nonneg β) hCmp
    have hαNe : α ≠ 0 := abs_pos.mp hαPos
    have hFloor4 : Nat.floor (2 * (|α| + |β|) / |α|) ≤ 4 := by
      apply Nat.le_of_lt_succ
      rw [Nat.floor_lt (by positivity), div_lt_iff₀ hαPos]
      push_cast; linarith
    have hFiber : ∀ y : Fin n,
        (Finset.univ.filter fun x : Fin n =>
          |α * ((x.1 : ℝ) / (n : ℝ)) + β * ((y.1 : ℝ) / (n : ℝ)) - γ| ≤
            (|α| + |β|) / (n : ℝ)).card ≤ 5 := fun y => by
      have hEqF : (Finset.univ.filter fun x : Fin n =>
          |α * ((x.1 : ℝ) / (n : ℝ)) + β * ((y.1 : ℝ) / (n : ℝ)) - γ| ≤ (|α| + |β|) / (n : ℝ)) =
          (Finset.univ.filter fun x : Fin n =>
            |α * (x.1 : ℝ) - (γ * (n : ℝ) - β * (y.1 : ℝ))| ≤ |α| + |β|) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hScale (x, y)]
        have hSub : α * (x.1 : ℝ) + β * (y.1 : ℝ) - γ * (n : ℝ) =
            α * (x.1 : ℝ) - (γ * (n : ℝ) - β * (y.1 : ℝ)) := by ring
        rw [hSub]
      rw [hEqF]
      exact le_trans (card_fin_near_const_le hαNe (by positivity)) (by omega)
    calc (Finset.univ.filter fun p : Fin n × Fin n =>
            |α * ((p.1.1 : ℝ) / (n : ℝ)) + β * ((p.2.1 : ℝ) / (n : ℝ)) - γ| ≤
              (|α| + |β|) / (n : ℝ)).card
        = ∑ y : Fin n, (Finset.univ.filter fun x : Fin n =>
            |α * ((x.1 : ℝ) / (n : ℝ)) + β * ((y.1 : ℝ) / (n : ℝ)) - γ| ≤
              (|α| + |β|) / (n : ℝ)).card := by
            simp only [Finset.card_filter, Fintype.sum_prod_type_right]
      _ ≤ ∑ _y : Fin n, 5 := Finset.sum_le_sum fun y _ => hFiber y
      _ = 5 * n := by simp [mul_comm]

private lemma linear_diff_on_gridSq {n : ℕ} (hn : 0 < n) (p : Fin n × Fin n)
    (α β : ℝ) {q : ℝ × ℝ} (hq : q ∈ gridSq n p) :
    |(α * q.1 + β * q.2) - (α * ((p.1.1 : ℝ) / (n : ℝ)) + β * ((p.2.1 : ℝ) / (n : ℝ)))| ≤
      (|α| + |β|) / (n : ℝ) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases hq with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  have hdx : |q.1 - (p.1.1 : ℝ) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx0)]
    have : ((p.1.1 : ℝ) + 1) / (n : ℝ) - (p.1.1 : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
      field_simp [hnPos.ne']; ring
    linarith
  have hdy : |q.2 - (p.2.1 : ℝ) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hy0)]
    have : ((p.2.1 : ℝ) + 1) / (n : ℝ) - (p.2.1 : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
      field_simp [hnPos.ne']; ring
    linarith
  have hEq : (α * q.1 + β * q.2) - (α * ((p.1.1 : ℝ) / (n : ℝ)) + β * ((p.2.1 : ℝ) / (n : ℝ))) =
      α * (q.1 - (p.1.1 : ℝ) / (n : ℝ)) + β * (q.2 - (p.2.1 : ℝ) / (n : ℝ)) := by ring
  rw [hEq]
  calc |α * (q.1 - (p.1.1 : ℝ) / (n : ℝ)) + β * (q.2 - (p.2.1 : ℝ) / (n : ℝ))|
      ≤ |α * (q.1 - (p.1.1 : ℝ) / (n : ℝ))| + |β * (q.2 - (p.2.1 : ℝ) / (n : ℝ))| := abs_add_le _ _
    _ = |α| * |q.1 - (p.1.1 : ℝ) / (n : ℝ)| + |β| * |q.2 - (p.2.1 : ℝ) / (n : ℝ)| := by
          rw [abs_mul, abs_mul]
    _ ≤ |α| * (1 / (n : ℝ)) + |β| * (1 / (n : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hdx (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hdy (abs_nonneg _))
    _ = (|α| + |β|) / (n : ℝ) := by ring

private lemma straddle_halfOpenStrip {n : ℕ} (hn : 0 < n) (p : Fin n × Fin n)
    (α β a b : ℝ) {q₁ q₂ : ℝ × ℝ} (hq₁ : q₁ ∈ gridSq n p) (hq₂ : q₂ ∈ gridSq n p)
    (h1 : a ≤ α * q₁.1 + β * q₁.2 ∧ α * q₁.1 + β * q₁.2 < b)
    (h2 : ¬ (a ≤ α * q₂.1 + β * q₂.2 ∧ α * q₂.1 + β * q₂.2 < b)) :
    |α * ((p.1.1 : ℝ) / (n : ℝ)) + β * ((p.2.1 : ℝ) / (n : ℝ)) - a| ≤ (|α| + |β|) / (n : ℝ) ∨
    |α * ((p.1.1 : ℝ) / (n : ℝ)) + β * ((p.2.1 : ℝ) / (n : ℝ)) - b| ≤ (|α| + |β|) / (n : ℝ) := by
  set v0 := α * ((p.1.1 : ℝ) / (n : ℝ)) + β * ((p.2.1 : ℝ) / (n : ℝ))
  set v1 := α * q₁.1 + β * q₁.2
  set v2 := α * q₂.1 + β * q₂.2
  set δ := (|α| + |β|) / (n : ℝ)
  have hd1 : |v1 - v0| ≤ δ := linear_diff_on_gridSq hn p α β hq₁
  have hd2 : |v2 - v0| ≤ δ := linear_diff_on_gridSq hn p α β hq₂
  rw [abs_le] at hd1 hd2
  by_cases hLo : v2 < a
  · left; rw [abs_le]; constructor <;> linarith [h1.1, hLo, hd1.1, hd1.2, hd2.1, hd2.2]
  · push Not at hLo
    have hHi : b ≤ v2 := by
      by_contra hLt; push Not at hLt; exact h2 ⟨hLo, hLt⟩
    right; rw [abs_le]; constructor <;> linarith [h1.2, hHi, hd1.1, hd1.2, hd2.1, hd2.2]

private lemma straddle_lowerRay {n : ℕ} (hn : 0 < n) (p : Fin n × Fin n)
    (α β a : ℝ) {q₁ q₂ : ℝ × ℝ} (hq₁ : q₁ ∈ gridSq n p) (hq₂ : q₂ ∈ gridSq n p)
    (h1 : a ≤ α * q₁.1 + β * q₁.2) (h2 : ¬ (a ≤ α * q₂.1 + β * q₂.2)) :
    |α * ((p.1.1 : ℝ) / (n : ℝ)) + β * ((p.2.1 : ℝ) / (n : ℝ)) - a| ≤ (|α| + |β|) / (n : ℝ) := by
  set v0 := α * ((p.1.1 : ℝ) / (n : ℝ)) + β * ((p.2.1 : ℝ) / (n : ℝ))
  set v1 := α * q₁.1 + β * q₁.2
  set v2 := α * q₂.1 + β * q₂.2
  set δ := (|α| + |β|) / (n : ℝ)
  have hd1 : |v1 - v0| ≤ δ := linear_diff_on_gridSq hn p α β hq₁
  have hd2 : |v2 - v0| ≤ δ := linear_diff_on_gridSq hn p α β hq₂
  rw [abs_le] at hd1 hd2
  push Not at h2
  rw [abs_le]; constructor <;> linarith [h1, h2, hd1.1, hd1.2, hd2.1, hd2.2]

private def band1LinearCoeffs (M_dir : ℕ) (d : ℤ × ℤ) : ℝ × ℝ :=
  if d = (1, 0) then (0, (M_dir : ℝ))
  else if d = (0, 1) then ((M_dir : ℝ), 0)
  else ((M_dir : ℝ) * (d.2 : ℝ), -((M_dir : ℝ) * (d.1 : ℝ)))

private lemma band1LinearCoeffs_eval (M_dir : ℕ) (d : ℤ × ℤ) (x y : ℝ) :
    (band1LinearCoeffs M_dir d).1 * x + (band1LinearCoeffs M_dir d).2 * y =
      (M_dir : ℝ) * paperBand1InterceptReal d x y := by
  unfold band1LinearCoeffs paperBand1InterceptReal
  split_ifs <;> ring

private lemma band1LinearCoeffs_ne_zero {R0 M_dir : ℕ} (hM : 0 < M_dir) (d : PaperBand1DirIdx R0) :
    (band1LinearCoeffs M_dir d.1).1 ≠ 0 ∨ (band1LinearCoeffs M_dir d.1).2 ≠ 0 := by
  have hMR : (M_dir : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  unfold band1LinearCoeffs
  by_cases h10 : d.1 = (1, 0)
  · simp [h10, hMR]
  · by_cases h01 : d.1 = (0, 1)
    · simp [h10, h01, hMR]
    · simp only [h10, h01, ↓reduceIte]
      have hDir : isPaperBand1Dir R0 d.1 := (Finset.mem_filter.mp d.2).2
      rcases hDir with ⟨_, hEq | hEq⟩ | ⟨_, _, _, _, h1Ne⟩
      · exact (h10 hEq).elim
      · exact (h01 hEq).elim
      · right
        have h1R : (d.1.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h1Ne
        exact neg_ne_zero.mpr (mul_ne_zero hMR h1R)

private lemma mem_paperRefinedPoly_iff_strips (R0 M_dir : ℕ) (c : PaperRefinedCell R0)
    {q : ℝ × ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) :
    q ∈ paperRefinedPoly R0 M_dir c ↔
      ((c.coarseCell.1.1 : ℝ) ≤ 400 * q.1 ∧ 400 * q.1 < (c.coarseCell.1.1 : ℝ) + 1) ∧
      ((c.coarseCell.2.1 : ℝ) ≤ 400 * q.2 ∧ 400 * q.2 < (c.coarseCell.2.1 : ℝ) + 1) ∧
      (match c.phase1Slice with
       | some j => (j.1 : ℝ) ≤ (80000 / 3 : ℝ) * q.2 ∧ (80000 / 3 : ℝ) * q.2 < (j.1 : ℝ) + 1
       | none => (3 / 8 : ℝ) ≤ q.2) ∧
      (∀ d : PaperBand1DirIdx R0,
        (c.band1Band d : ℝ) ≤ (M_dir : ℝ) * paperBand1InterceptReal d.1 q.1 q.2 ∧
        (M_dir : ℝ) * paperBand1InterceptReal d.1 q.1 q.2 < (c.band1Band d : ℝ) + 1) := by
  rcases hq with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  constructor
  · rintro ⟨_, _, _, _, hCell⟩
    have hCoarse := congrArg PaperRefinedCell.coarseCell hCell
    have hSlice := congrArg PaperRefinedCell.phase1Slice hCell
    have hBand := congrArg PaperRefinedCell.band1Band hCell
    unfold paperRefinedCellOfReal at hCoarse hSlice hBand
    dsimp only at hCoarse hSlice hBand
    simp only [hx0, hx1, hy0, hy1, and_self, ↓reduceDIte] at hCoarse
    have hxI := (Nat.floor_eq_iff (by linarith)).mp (congrArg (fun p : M400Cell => p.1.1) hCoarse)
    have hyI := (Nat.floor_eq_iff (by linarith)).mp (congrArg (fun p : M400Cell => p.2.1) hCoarse)
    refine ⟨hxI, hyI, ?_, ?_⟩
    · cases hS : c.phase1Slice with
      | none =>
        rw [hS] at hSlice
        unfold phase1HorizSliceReal at hSlice
        by_contra hLt; push Not at hLt
        simp only [hy0, hLt, and_self, ↓reduceDIte] at hSlice
        simp at hSlice
      | some j =>
        rw [hS] at hSlice
        unfold phase1HorizSliceReal at hSlice
        by_cases hy38 : q.2 < 3 / 8
        · simp only [hy0, hy38, and_self, ↓reduceDIte, Option.some.injEq] at hSlice
          have hjI := (Nat.floor_eq_iff (by linarith)).mp (congrArg Fin.val hSlice)
          have hMul : 80000 * q.2 / 3 = (80000 / 3 : ℝ) * q.2 := by ring
          rw [hMul] at hjI
          exact hjI
        · simp only [hy0, hy38, and_false, ↓reduceDIte] at hSlice
          simp at hSlice
    · intro d
      exact Int.floor_eq_iff.mp (congrFun hBand d)
  · rintro ⟨hxI, hyI, hSl, hBd⟩
    refine ⟨hx0, hx1, hy0, hy1, ?_⟩
    cases c with
    | mk cc ps bb =>
      dsimp only at hxI hyI hSl hBd ⊢
      unfold paperRefinedCellOfReal
      congr 1
      · ext
        · simp only [hx0, hx1, and_self, ↓reduceDIte]
          exact (Nat.floor_eq_iff (by linarith)).mpr hxI
        · simp only [hy0, hy1, and_self, ↓reduceDIte]
          exact (Nat.floor_eq_iff (by linarith)).mpr hyI
      · unfold phase1HorizSliceReal
        cases ps with
        | none =>
          have hNot : ¬ (0 ≤ q.2 ∧ q.2 < 3 / 8) := fun h => by linarith [h.2, hSl]
          simp only [hNot, ↓reduceDIte]
        | some j =>
          have hjLt : (j.1 : ℝ) + 1 ≤ 10000 := by
            have : j.1 + 1 ≤ 10000 := j.2
            exact_mod_cast this
          have hy38 : q.2 < 3 / 8 := by linarith [hSl.2, hjLt]
          simp only [hy0, hy38, and_self, ↓reduceDIte, Option.some.injEq]
          ext
          dsimp only
          have hMul : 80000 * q.2 / 3 = (80000 / 3 : ℝ) * q.2 := by ring
          rw [hMul]
          exact (Nat.floor_eq_iff (by linarith)).mpr hSl
      · funext d
        exact Int.floor_eq_iff.mpr (hBd d)

/-- **Universal Lattice-to-Lebesgue Refined-Cell Area Bound**:
    For EVERY `n ≥ 1`, `M_dir ≥ 1`, `R0`, and `c : PaperRefinedCell R0`,
    `|N_C - polyArea(C) * n²| ≤ 10 * (3 + |D_{≤ R0}|) * n`. -/
theorem paperRefinedCellPts_card_sub_polyArea_mul_sq_le
    {n : ℕ} (hn : 0 < n) {R0 M_dir : ℕ} (hM : 0 < M_dir) (c : PaperRefinedCell R0) :
    |((paperRefinedCellPts hn R0 M_dir c).card : ℝ) - polyArea R0 M_dir c * ((n : ℝ) ^ 2)| ≤
      (10 * (3 + Fintype.card (PaperBand1DirIdx R0)) : ℝ) * (n : ℝ) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn2Pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  set E := paperRefinedPoly R0 M_dir c
  set S := paperRefinedCellPts hn R0 M_dir c
  have hPtMem : ∀ p : Fin n × Fin n, p ∈ S ↔ ((p.1.1 : ℝ) / (n : ℝ), (p.2.1 : ℝ) / (n : ℝ)) ∈ E := by
    intro p
    have hx0 : 0 ≤ (p.1.1 : ℝ) / (n : ℝ) := by positivity
    have hx1 : (p.1.1 : ℝ) / (n : ℝ) < 1 := (div_lt_one hnPos).mpr (Nat.cast_lt.mpr p.1.2)
    have hy0 : 0 ≤ (p.2.1 : ℝ) / (n : ℝ) := by positivity
    have hy1 : (p.2.1 : ℝ) / (n : ℝ) < 1 := (div_lt_one hnPos).mpr (Nat.cast_lt.mpr p.2.2)
    simp only [S, paperRefinedCellPts, Finset.mem_filter, Finset.mem_univ, true_and, E, paperRefinedPoly,
      Set.mem_setOf_eq, hx0, hx1, hy0, hy1, true_and]
    rw [paperRefinedCellOfReal_eq_ofPt hn R0 M_dir p]
  -- Define the explicit finite union of boundary-line neighborhoods `Bdry ⊆ Fin n × Fin n`
  let nearLine : ℝ → ℝ → ℝ → Finset (Fin n × Fin n) := fun α β γ =>
    Finset.univ.filter fun p : Fin n × Fin n =>
      |α * ((p.1.1 : ℝ) / (n : ℝ)) + β * ((p.2.1 : ℝ) / (n : ℝ)) - γ| ≤ (|α| + |β|) / (n : ℝ)
  let B_x : Finset (Fin n × Fin n) :=
    nearLine 400 0 (c.coarseCell.1.1 : ℝ) ∪ nearLine 400 0 ((c.coarseCell.1.1 : ℝ) + 1)
  let B_y : Finset (Fin n × Fin n) :=
    nearLine 0 400 (c.coarseCell.2.1 : ℝ) ∪ nearLine 0 400 ((c.coarseCell.2.1 : ℝ) + 1)
  let B_p1 : Finset (Fin n × Fin n) :=
    match c.phase1Slice with
    | some j => nearLine 0 (80000 / 3) (j.1 : ℝ) ∪ nearLine 0 (80000 / 3) ((j.1 : ℝ) + 1)
    | none => nearLine 0 1 (3 / 8)
  let B_b1 : Finset (Fin n × Fin n) :=
    Finset.univ.biUnion fun d : PaperBand1DirIdx R0 =>
      let ab := band1LinearCoeffs M_dir d.1
      nearLine ab.1 ab.2 (c.band1Band d : ℝ) ∪ nearLine ab.1 ab.2 ((c.band1Band d : ℝ) + 1)
  let Bdry : Finset (Fin n × Fin n) := B_x ∪ B_y ∪ B_p1 ∪ B_b1
  -- Cardinality of `Bdry`: at most `10 * (3 + |D_{≤ R0}|) * n`
  have hCardNear : ∀ {α β γ : ℝ}, α ≠ 0 ∨ β ≠ 0 → (nearLine α β γ).card ≤ 5 * n := fun hNZ =>
    card_finProd_near_line_le hn hNZ
  have hCardBx : B_x.card ≤ 10 * n := by
    calc B_x.card ≤ (nearLine 400 0 _).card + (nearLine 400 0 _).card := Finset.card_union_le _ _
      _ ≤ 5 * n + 5 * n := add_le_add (hCardNear (Or.inl (by norm_num))) (hCardNear (Or.inl (by norm_num)))
      _ = 10 * n := by ring
  have hCardBy : B_y.card ≤ 10 * n := by
    calc B_y.card ≤ (nearLine 0 400 _).card + (nearLine 0 400 _).card := Finset.card_union_le _ _
      _ ≤ 5 * n + 5 * n := add_le_add (hCardNear (Or.inr (by norm_num))) (hCardNear (Or.inr (by norm_num)))
      _ = 10 * n := by ring
  have hCardBp1 : B_p1.card ≤ 10 * n := by
    dsimp only [B_p1]
    cases c.phase1Slice with
    | none =>
      exact le_trans (hCardNear (Or.inr (by norm_num))) (by omega)
    | some j =>
      calc (nearLine 0 (80000 / 3) _ ∪ nearLine 0 (80000 / 3) _).card
          ≤ (nearLine 0 (80000 / 3) _).card + (nearLine 0 (80000 / 3) _).card := Finset.card_union_le _ _
        _ ≤ 5 * n + 5 * n := add_le_add (hCardNear (Or.inr (by norm_num))) (hCardNear (Or.inr (by norm_num)))
        _ = 10 * n := by ring
  have hCardBb1 : B_b1.card ≤ 10 * Fintype.card (PaperBand1DirIdx R0) * n := by
    calc B_b1.card
        ≤ ∑ d : PaperBand1DirIdx R0,
            (nearLine (band1LinearCoeffs M_dir d.1).1 (band1LinearCoeffs M_dir d.1).2 (c.band1Band d : ℝ) ∪
             nearLine (band1LinearCoeffs M_dir d.1).1 (band1LinearCoeffs M_dir d.1).2 ((c.band1Band d : ℝ) + 1)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _d : PaperBand1DirIdx R0, (10 * n) := by
            refine Finset.sum_le_sum fun d _ => ?_
            have hNZ := band1LinearCoeffs_ne_zero hM d
            calc _ ≤ (nearLine _ _ _).card + (nearLine _ _ _).card := Finset.card_union_le _ _
              _ ≤ 5 * n + 5 * n := add_le_add (hCardNear hNZ) (hCardNear hNZ)
              _ = 10 * n := by ring
      _ = 10 * Fintype.card (PaperBand1DirIdx R0) * n := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  have hCardBdry : Bdry.card ≤ 10 * (3 + Fintype.card (PaperBand1DirIdx R0)) * n := by
    dsimp only [Bdry]
    have h1 := Finset.card_union_le (B_x ∪ B_y ∪ B_p1) B_b1
    have h2 := Finset.card_union_le (B_x ∪ B_y) B_p1
    have h3 := Finset.card_union_le B_x B_y
    calc (B_x ∪ B_y ∪ B_p1 ∪ B_b1).card ≤ B_x.card + B_y.card + B_p1.card + B_b1.card := by omega
      _ ≤ 10 * n + 10 * n + 10 * n + 10 * Fintype.card (PaperBand1DirIdx R0) * n := by omega
      _ = 10 * (3 + Fintype.card (PaperBand1DirIdx R0)) * n := by ring
  -- Every square `p ∉ Bdry` is either wholly inside `E` or wholly disjoint from `E`!
  have hStraddle : ∀ p : Fin n × Fin n, ∀ q₁ ∈ gridSq n p, ∀ q₂ ∈ gridSq n p,
      q₁ ∈ E → q₂ ∉ E → p ∈ Bdry := by
    intro p q₁ hq₁ q₂ hq₂ h1 h2
    have h1s := (mem_paperRefinedPoly_iff_strips R0 M_dir c (gridSq_subset_unitSquare hn p hq₁)).mp h1
    have h2s : ¬ (((c.coarseCell.1.1 : ℝ) ≤ 400 * q₂.1 ∧ 400 * q₂.1 < (c.coarseCell.1.1 : ℝ) + 1) ∧
        ((c.coarseCell.2.1 : ℝ) ≤ 400 * q₂.2 ∧ 400 * q₂.2 < (c.coarseCell.2.1 : ℝ) + 1) ∧
        (match c.phase1Slice with
         | some j => (j.1 : ℝ) ≤ (80000 / 3 : ℝ) * q₂.2 ∧ (80000 / 3 : ℝ) * q₂.2 < (j.1 : ℝ) + 1
         | none => (3 / 8 : ℝ) ≤ q₂.2) ∧
        (∀ d : PaperBand1DirIdx R0,
          (c.band1Band d : ℝ) ≤ (M_dir : ℝ) * paperBand1InterceptReal d.1 q₂.1 q₂.2 ∧
          (M_dir : ℝ) * paperBand1InterceptReal d.1 q₂.1 q₂.2 < (c.band1Band d : ℝ) + 1)) :=
      fun h => h2 ((mem_paperRefinedPoly_iff_strips R0 M_dir c (gridSq_subset_unitSquare hn p hq₂)).mpr h)
    by_cases hcx : (c.coarseCell.1.1 : ℝ) ≤ 400 * q₂.1 ∧ 400 * q₂.1 < (c.coarseCell.1.1 : ℝ) + 1
    · by_cases hcy : (c.coarseCell.2.1 : ℝ) ≤ 400 * q₂.2 ∧ 400 * q₂.2 < (c.coarseCell.2.1 : ℝ) + 1
      · by_cases hp1 : (match c.phase1Slice with
            | some j => (j.1 : ℝ) ≤ (80000 / 3 : ℝ) * q₂.2 ∧ (80000 / 3 : ℝ) * q₂.2 < (j.1 : ℝ) + 1
            | none => (3 / 8 : ℝ) ≤ q₂.2)
        · have hNotAll : ¬ ∀ d : PaperBand1DirIdx R0,
              (c.band1Band d : ℝ) ≤ (M_dir : ℝ) * paperBand1InterceptReal d.1 q₂.1 q₂.2 ∧
              (M_dir : ℝ) * paperBand1InterceptReal d.1 q₂.1 q₂.2 < (c.band1Band d : ℝ) + 1 :=
            fun h => h2s ⟨hcx, hcy, hp1, h⟩
          push Not at hNotAll
          rcases hNotAll with ⟨d, hdBad⟩
          have hd1 := h1s.2.2.2 d
          have hBad2 : ¬ ((c.band1Band d : ℝ) ≤ (band1LinearCoeffs M_dir d.1).1 * q₂.1 +
                (band1LinearCoeffs M_dir d.1).2 * q₂.2 ∧
              (band1LinearCoeffs M_dir d.1).1 * q₂.1 + (band1LinearCoeffs M_dir d.1).2 * q₂.2 <
                (c.band1Band d : ℝ) + 1) := by
            rw [band1LinearCoeffs_eval]; exact fun ⟨hL, hR⟩ => not_lt_of_ge (hdBad hL) hR
          have hGood1 : (c.band1Band d : ℝ) ≤ (band1LinearCoeffs M_dir d.1).1 * q₁.1 +
                (band1LinearCoeffs M_dir d.1).2 * q₁.2 ∧
              (band1LinearCoeffs M_dir d.1).1 * q₁.1 + (band1LinearCoeffs M_dir d.1).2 * q₁.2 <
                (c.band1Band d : ℝ) + 1 := by
            rw [band1LinearCoeffs_eval]; exact hd1
          have hSt := straddle_halfOpenStrip hn p (band1LinearCoeffs M_dir d.1).1
            (band1LinearCoeffs M_dir d.1).2 (c.band1Band d : ℝ) ((c.band1Band d : ℝ) + 1)
            hq₁ hq₂ hGood1 hBad2
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, ?_⟩)
          rcases hSt with hL | hR
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hL⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hR⟩)
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          dsimp only [B_p1]
          cases hS : c.phase1Slice with
          | none =>
            rw [hS] at hp1
            have h1' : (3 / 8 : ℝ) ≤ 0 * q₁.1 + 1 * q₁.2 := by
              have hP := h1s.2.2.1; rw [hS] at hP; linarith
            have h2' : ¬ ((3 / 8 : ℝ) ≤ 0 * q₂.1 + 1 * q₂.2) := by
              intro h; exact hp1 (by linarith)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, straddle_lowerRay hn p 0 1 (3 / 8) hq₁ hq₂ h1' h2'⟩
          | some j =>
            rw [hS] at hp1
            have h1' : (j.1 : ℝ) ≤ 0 * q₁.1 + (80000 / 3 : ℝ) * q₁.2 ∧
                0 * q₁.1 + (80000 / 3 : ℝ) * q₁.2 < (j.1 : ℝ) + 1 := by
              have hP := h1s.2.2.1; rw [hS] at hP; constructor <;> linarith [hP.1, hP.2]
            have h2' : ¬ ((j.1 : ℝ) ≤ 0 * q₂.1 + (80000 / 3 : ℝ) * q₂.2 ∧
                0 * q₂.1 + (80000 / 3 : ℝ) * q₂.2 < (j.1 : ℝ) + 1) := by
              intro h; exact hp1 ⟨by linarith [h.1], by linarith [h.2]⟩
            rcases straddle_halfOpenStrip hn p 0 (80000 / 3) (j.1 : ℝ) ((j.1 : ℝ) + 1) hq₁ hq₂ h1' h2' with hL | hR
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hL⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hR⟩)
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        have h1' : (c.coarseCell.2.1 : ℝ) ≤ 0 * q₁.1 + 400 * q₁.2 ∧
            0 * q₁.1 + 400 * q₁.2 < (c.coarseCell.2.1 : ℝ) + 1 := by
          constructor <;> linarith [h1s.2.1.1, h1s.2.1.2]
        have h2' : ¬ ((c.coarseCell.2.1 : ℝ) ≤ 0 * q₂.1 + 400 * q₂.2 ∧
            0 * q₂.1 + 400 * q₂.2 < (c.coarseCell.2.1 : ℝ) + 1) := by
          intro h; exact hcy ⟨by linarith [h.1], by linarith [h.2]⟩
        rcases straddle_halfOpenStrip hn p 0 400 (c.coarseCell.2.1 : ℝ) ((c.coarseCell.2.1 : ℝ) + 1) hq₁ hq₂ h1' h2' with hL | hR
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hL⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hR⟩)
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      have h1' : (c.coarseCell.1.1 : ℝ) ≤ 400 * q₁.1 + 0 * q₁.2 ∧
          400 * q₁.1 + 0 * q₁.2 < (c.coarseCell.1.1 : ℝ) + 1 := by
        constructor <;> linarith [h1s.1.1, h1s.1.2]
      have h2' : ¬ ((c.coarseCell.1.1 : ℝ) ≤ 400 * q₂.1 + 0 * q₂.2 ∧
          400 * q₂.1 + 0 * q₂.2 < (c.coarseCell.1.1 : ℝ) + 1) := by
        intro h; exact hcx ⟨by linarith [h.1], by linarith [h.2]⟩
      rcases straddle_halfOpenStrip hn p 400 0 (c.coarseCell.1.1 : ℝ) ((c.coarseCell.1.1 : ℝ) + 1) hq₁ hq₂ h1' h2' with hL | hR
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hL⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hR⟩)
  -- Compare `S.card` and `polyArea * n²` square-by-square!
  have hCornerIn : ∀ p : Fin n × Fin n, ((p.1.1 : ℝ) / (n : ℝ), (p.2.1 : ℝ) / (n : ℝ)) ∈ gridSq n p := fun p => by
    unfold gridSq
    have hLt : ∀ k : ℕ, (k : ℝ) / (n : ℝ) < ((k : ℝ) + 1) / (n : ℝ) := fun k =>
      (div_lt_div_iff_of_pos_right hnPos).mpr (by linarith)
    exact ⟨⟨le_rfl, hLt p.1.1⟩, ⟨le_rfl, hLt p.2.1⟩⟩
  have hPerSq : ∀ p : Fin n × Fin n,
      |(if p ∈ S then (1 : ℝ) else 0) - (volume (E ∩ gridSq n p)).toReal * ((n : ℝ) ^ 2)| ≤
        if p ∈ Bdry then (1 : ℝ) else 0 := by
    intro p
    have hVolNN : 0 ≤ (volume (E ∩ gridSq n p)).toReal := ENNReal.toReal_nonneg
    have hVolLe : (volume (E ∩ gridSq n p)).toReal ≤ 1 / ((n : ℝ) ^ 2) := by
      rw [← gridSq_volume_toReal hn p]
      apply ENNReal.toReal_mono _ (measure_mono Set.inter_subset_right)
      rw [gridSq_volume hn p]; exact ENNReal.ofReal_ne_top
    have hScaled0 : 0 ≤ (volume (E ∩ gridSq n p)).toReal * ((n : ℝ) ^ 2) := by positivity
    have hScaled1 : (volume (E ∩ gridSq n p)).toReal * ((n : ℝ) ^ 2) ≤ 1 := by
      calc (volume (E ∩ gridSq n p)).toReal * ((n : ℝ) ^ 2)
          ≤ (1 / ((n : ℝ) ^ 2)) * ((n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hVolLe hn2Pos.le
        _ = 1 := by field_simp [hn2Pos.ne']
    by_cases hB : p ∈ Bdry
    · rw [if_pos hB]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    · rw [if_neg hB]
      by_cases hpS : p ∈ S
      · have hSubSq : gridSq n p ⊆ E := fun q hq => by
          by_contra hqNot
          exact hB (hStraddle p _ (hCornerIn p) q hq ((hPtMem p).mp hpS) hqNot)
        have hInter : E ∩ gridSq n p = gridSq n p := Set.inter_eq_right.mpr hSubSq
        rw [if_pos hpS, hInter, gridSq_volume_toReal hn p]
        have : (1 : ℝ) - 1 / ((n : ℝ) ^ 2) * ((n : ℝ) ^ 2) = 0 := by field_simp [hn2Pos.ne']; ring
        rw [this, abs_zero]
      · have hDisjSq : E ∩ gridSq n p = ∅ := by
          ext q; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hqE hqSq
          exact hB (hStraddle p q hqSq _ (hCornerIn p) hqE (mt (hPtMem p).mpr hpS))
        rw [if_neg hpS, hDisjSq, measure_empty, ENNReal.toReal_zero, zero_mul, sub_zero, abs_zero]
  have hAreaSum : polyArea R0 M_dir c * ((n : ℝ) ^ 2) =
      ∑ p : Fin n × Fin n, (volume (E ∩ gridSq n p)).toReal * ((n : ℝ) ^ 2) := by
    unfold polyArea
    rw [volume_toReal_eq_sum_gridSq hn (paperRefinedPoly_measurableSet R0 M_dir c)
          (paperRefinedPoly_subset_unitSquare R0 M_dir c), Finset.sum_mul]
  have hCardSum : (S.card : ℝ) = ∑ p : Fin n × Fin n, (if p ∈ S then (1 : ℝ) else 0) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact congrArg (fun T : Finset (Fin n × Fin n) => (T.card : ℝ)) (by ext p; simp)
  rw [hCardSum, hAreaSum, ← Finset.sum_sub_distrib]
  calc |∑ p : Fin n × Fin n, ((if p ∈ S then (1 : ℝ) else 0) -
          (volume (E ∩ gridSq n p)).toReal * ((n : ℝ) ^ 2))|
      ≤ ∑ p : Fin n × Fin n, |(if p ∈ S then (1 : ℝ) else 0) -
          (volume (E ∩ gridSq n p)).toReal * ((n : ℝ) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Fin n × Fin n, (if p ∈ Bdry then (1 : ℝ) else 0) := Finset.sum_le_sum fun p _ => hPerSq p
    _ = (Bdry.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact congrArg (fun T : Finset (Fin n × Fin n) => (T.card : ℝ)) (by ext p; simp)
    _ ≤ ((10 * (3 + Fintype.card (PaperBand1DirIdx R0)) * n : ℕ) : ℝ) := Nat.cast_le.mpr hCardBdry
    _ = (10 * (3 + Fintype.card (PaperBand1DirIdx R0)) : ℝ) * (n : ℝ) := by push_cast; ring

private lemma paperRefinedPoly_contains_rect {R0 M_dir : ℕ} (c : PaperRefinedCell R0)
    {x0 y0 s_min L_max eps : ℝ}
    (hMem : (x0, y0) ∈ paperRefinedPoly R0 M_dir c)
    (hsMinPos : 0 < s_min) (hLPos : 0 < L_max) (hEpsPos : 0 < eps)
    (hEpsS : eps * L_max = s_min)
    (h80kLe : (80000 : ℝ) ≤ L_max)
    (hMdLe : (M_dir : ℝ) * (2 * ((R0 : ℝ) + 1)) ≤ L_max)
    (hsX1 : s_min ≤ 1 - x0) (hsY1 : s_min ≤ 1 - y0)
    (hsCX : s_min ≤ (c.coarseCell.1.1 : ℝ) + 1 - 400 * x0)
    (hsCY : s_min ≤ (c.coarseCell.2.1 : ℝ) + 1 - 400 * y0)
    (hsP1 : ∀ j, c.phase1Slice = some j → s_min ≤ (j.1 : ℝ) + 1 - (80000 / 3 : ℝ) * y0)
    (hsB1 : ∀ d : PaperBand1DirIdx R0,
      s_min ≤ (c.band1Band d : ℝ) + 1 - (M_dir : ℝ) * paperBand1InterceptReal d.1 x0 y0) :
    Set.Ico (x0 + eps / 2) (x0 + eps) ×ˢ Set.Ico y0 (y0 + eps / (4 * ((R0 : ℝ) + 1))) ⊆
      paperRefinedPoly R0 M_dir c := by
  have hUnit : (x0, y0) ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 :=
    paperRefinedPoly_subset_unitSquare R0 M_dir c hMem
  have hStrips := (mem_paperRefinedPoly_iff_strips R0 M_dir c hUnit).mp hMem
  rcases hUnit with ⟨⟨hx0, _⟩, ⟨hy0, _⟩⟩
  rcases hStrips with ⟨hxI, hyI, hSl, hBd⟩
  have hR0Pos : (0 : ℝ) < (R0 : ℝ) + 1 := by positivity
  have hEpsMulLe : ∀ K : ℝ, K ≤ L_max → K * eps ≤ s_min := fun K hK => by
    calc K * eps ≤ L_max * eps := mul_le_mul_of_nonneg_right hK hEpsPos.le
      _ = s_min := by rw [mul_comm, hEpsS]
  have hEpsLtS : eps < s_min := by
    have h1 : (1 : ℝ) < L_max := by linarith
    calc eps = 1 * eps := (one_mul _).symm
      _ < L_max * eps := mul_lt_mul_of_pos_right h1 hEpsPos
      _ = s_min := by rw [mul_comm, hEpsS]
  have hMLe : (M_dir : ℝ) ≤ L_max := by
    have h1 : (1 : ℝ) ≤ 2 * ((R0 : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) R0]
    calc (M_dir : ℝ) = (M_dir : ℝ) * 1 := (mul_one _).symm
      _ ≤ (M_dir : ℝ) * (2 * ((R0 : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ ≤ L_max := hMdLe
  rintro ⟨x, y⟩ ⟨⟨hxLo, hxHi⟩, ⟨hyLo, hyHi⟩⟩
  set dx : ℝ := x - x0
  set dy : ℝ := y - y0
  have hdxLo : eps / 2 ≤ dx := by dsimp only [dx]; linarith
  have hdxHi : dx < eps := by dsimp only [dx]; linarith
  have hdxPos : 0 < dx := lt_of_lt_of_le (by positivity) hdxLo
  have hdy0 : 0 ≤ dy := by dsimp only [dy]; linarith
  have hdyHi : dy < eps / (4 * ((R0 : ℝ) + 1)) := by dsimp only [dy]; linarith
  have hdyLtEps : dy < eps := by
    have : eps / (4 * ((R0 : ℝ) + 1)) ≤ eps := div_le_self hEpsPos.le (by linarith)
    linarith
  have hUnitXY : (x, y) ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine (mem_paperRefinedPoly_iff_strips R0 M_dir c hUnitXY).mpr ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · linarith [hxI.1]
    · have h400 : 400 * eps ≤ s_min := hEpsMulLe 400 (by linarith)
      linarith [hxI.2]
  · constructor
    · linarith [hyI.1]
    · have h400 : 400 * eps ≤ s_min := hEpsMulLe 400 (by linarith)
      linarith [hyI.2]
  · cases hS : c.phase1Slice with
    | none => rw [hS] at hSl; linarith
    | some j =>
      rw [hS] at hSl
      have hPj := hsP1 j hS
      have h80k : (80000 / 3 : ℝ) * eps ≤ s_min := hEpsMulLe (80000 / 3) (by linarith)
      exact ⟨by linarith [hSl.1], by linarith⟩
  · intro d
    have hdSlack := hsB1 d
    have hdDir : isPaperBand1Dir R0 d.1 := (Finset.mem_filter.mp d.2).2
    have hBdD := hBd d
    unfold paperBand1InterceptReal at hdSlack hBdD ⊢
    by_cases h10 : d.1 = (1, 0)
    · simp only [h10, ↓reduceIte] at hdSlack hBdD ⊢
      constructor
      · have hNN : 0 ≤ (M_dir : ℝ) * dy := mul_nonneg (Nat.cast_nonneg _) hdy0
        have hEq : (M_dir : ℝ) * y = (M_dir : ℝ) * y0 + (M_dir : ℝ) * dy := by dsimp only [dy]; ring
        linarith [hBdD.1]
      · have hEq : (M_dir : ℝ) * y = (M_dir : ℝ) * y0 + (M_dir : ℝ) * dy := by dsimp only [dy]; ring
        by_cases hM0 : M_dir = 0
        · simp [hM0] at hBdD ⊢; exact hBdD.2
        · have hMPos : (0 : ℝ) < (M_dir : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
          have hLt : (M_dir : ℝ) * dy < (M_dir : ℝ) * eps := mul_lt_mul_of_pos_left hdyLtEps hMPos
          have hLe : (M_dir : ℝ) * eps ≤ s_min := hEpsMulLe _ hMLe
          linarith
    · by_cases h01 : d.1 = (0, 1)
      · have hNe0110 : ((0 : ℤ), (1 : ℤ)) ≠ (1, 0) := by decide
        simp only [h01, hNe0110, ↓reduceIte] at hdSlack hBdD ⊢
        constructor
        · have hNN : 0 ≤ (M_dir : ℝ) * dx := mul_nonneg (Nat.cast_nonneg _) hdxPos.le
          have hEq : (M_dir : ℝ) * x = (M_dir : ℝ) * x0 + (M_dir : ℝ) * dx := by dsimp only [dx]; ring
          linarith [hBdD.1]
        · have hEq : (M_dir : ℝ) * x = (M_dir : ℝ) * x0 + (M_dir : ℝ) * dx := by dsimp only [dx]; ring
          by_cases hM0 : M_dir = 0
          · simp [hM0] at hBdD ⊢; exact hBdD.2
          · have hMPos : (0 : ℝ) < (M_dir : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
            have hLt : (M_dir : ℝ) * dx < (M_dir : ℝ) * eps := mul_lt_mul_of_pos_left hdxHi hMPos
            have hLe : (M_dir : ℝ) * eps ≤ s_min := hEpsMulLe _ hMLe
            linarith
      · simp only [h10, h01, ↓reduceIte] at hdSlack hBdD ⊢
        rcases hdDir with ⟨_, hEq | hEq⟩ | ⟨_, _, _, hd2Pos, _⟩
        · exact (h10 hEq).elim
        · exact (h01 hEq).elim
        · have hd2Ge1 : (1 : ℝ) ≤ (d.1.2 : ℝ) := by exact_mod_cast hd2Pos
          have hMemBox := (Finset.mem_filter.mp d.2).1
          have h1Icc := Finset.mem_Icc.mp (Finset.mem_product.mp hMemBox).1
          have h2Icc := Finset.mem_Icc.mp (Finset.mem_product.mp hMemBox).2
          have hd1Abs : |(d.1.1 : ℝ)| ≤ (R0 : ℝ) := by
            rw [abs_le]; constructor <;> exact_mod_cast (by omega)
          have hd2Le : (d.1.2 : ℝ) ≤ (R0 : ℝ) := by exact_mod_cast h2Icc.2
          have hDiffPos : 0 ≤ (d.1.2 : ℝ) * dx - (d.1.1 : ℝ) * dy := by
            have hqdy : (d.1.1 : ℝ) * dy ≤ (R0 : ℝ) * dy :=
              le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hdy0)
                (mul_le_mul_of_nonneg_right hd1Abs hdy0)
            have hR0dy : (R0 : ℝ) * dy ≤ eps / 4 := by
              have hMul := mul_le_mul_of_nonneg_left hdyHi.le (Nat.cast_nonneg R0)
              have hLe1 : (R0 : ℝ) * (eps / (4 * ((R0 : ℝ) + 1))) ≤ eps / 4 := by
                rw [show (R0 : ℝ) * (eps / (4 * ((R0 : ℝ) + 1))) = ((R0 : ℝ) / ((R0 : ℝ) + 1)) * (eps / 4) by
                  field_simp [hR0Pos.ne']]
                calc ((R0 : ℝ) / ((R0 : ℝ) + 1)) * (eps / 4)
                    ≤ 1 * (eps / 4) := mul_le_mul_of_nonneg_right ((div_le_one hR0Pos).mpr (by linarith)) (by positivity)
                  _ = eps / 4 := one_mul _
              linarith
            have hpdx : eps / 2 ≤ (d.1.2 : ℝ) * dx := by
              calc eps / 2 = 1 * (eps / 2) := (one_mul _).symm
                _ ≤ (d.1.2 : ℝ) * dx := mul_le_mul hd2Ge1 hdxLo (by positivity) (by linarith)
            linarith
          have hDiffHi : (d.1.2 : ℝ) * dx - (d.1.1 : ℝ) * dy < 2 * ((R0 : ℝ) + 1) * eps := by
            have h1 : (d.1.2 : ℝ) * dx ≤ (R0 : ℝ) * eps :=
              mul_le_mul hd2Le hdxHi.le hdxPos.le (Nat.cast_nonneg R0)
            have h2 : -((d.1.1 : ℝ) * dy) ≤ (R0 : ℝ) * eps := by
              calc -((d.1.1 : ℝ) * dy) = (-(d.1.1 : ℝ)) * dy := by ring
                _ ≤ |(d.1.1 : ℝ)| * dy := mul_le_mul_of_nonneg_right (neg_le_abs _) hdy0
                _ ≤ (R0 : ℝ) * eps := mul_le_mul hd1Abs hdyLtEps.le hdy0 (Nat.cast_nonneg R0)
            linarith
          have hStepEq : (d.1.2 : ℝ) * x - (d.1.1 : ℝ) * y =
              ((d.1.2 : ℝ) * x0 - (d.1.1 : ℝ) * y0) + ((d.1.2 : ℝ) * dx - (d.1.1 : ℝ) * dy) := by
            dsimp only [dx, dy]; ring
          rw [hStepEq, mul_add]
          constructor
          · have : 0 ≤ (M_dir : ℝ) * ((d.1.2 : ℝ) * dx - (d.1.1 : ℝ) * dy) :=
              mul_nonneg (Nat.cast_nonneg _) hDiffPos
            linarith [hBdD.1]
          · by_cases hM0 : M_dir = 0
            · simp [hM0] at hdSlack hBdD ⊢; linarith [hBdD.2]
            · have hMPos : (0 : ℝ) < (M_dir : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
              have hLt := mul_lt_mul_of_pos_left hDiffHi hMPos
              have hLe : (M_dir : ℝ) * (2 * ((R0 : ℝ) + 1) * eps) ≤ s_min := by
                calc (M_dir : ℝ) * (2 * ((R0 : ℝ) + 1) * eps)
                    = ((M_dir : ℝ) * (2 * ((R0 : ℝ) + 1))) * eps := by ring
                  _ ≤ s_min := hEpsMulLe _ hMdLe
              linarith

private lemma polyArea_pos_of_contains_rect {R0 M_dir : ℕ} (c : PaperRefinedCell R0)
    {x0 y0 eps : ℝ} (hEpsPos : 0 < eps)
    (hSub : Set.Ico (x0 + eps / 2) (x0 + eps) ×ˢ Set.Ico y0 (y0 + eps / (4 * ((R0 : ℝ) + 1))) ⊆
      paperRefinedPoly R0 M_dir c) :
    0 < polyArea R0 M_dir c := by
  have hR0Pos : (0 : ℝ) < (R0 : ℝ) + 1 := by positivity
  have hRectAreaPos : 0 < (eps / 2) * (eps / (4 * ((R0 : ℝ) + 1))) :=
    mul_pos (half_pos hEpsPos) (div_pos hEpsPos (mul_pos (by norm_num) hR0Pos))
  have hRectVol :
      volume (Set.Ico (x0 + eps / 2) (x0 + eps) ×ˢ Set.Ico y0 (y0 + eps / (4 * ((R0 : ℝ) + 1)))) =
        ENNReal.ofReal ((eps / 2) * (eps / (4 * ((R0 : ℝ) + 1)))) := by
    have hSub1 : (x0 + eps) - (x0 + eps / 2) = eps / 2 := by ring
    have hSub2 : (y0 + eps / (4 * ((R0 : ℝ) + 1))) - y0 = eps / (4 * ((R0 : ℝ) + 1)) := by ring
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
        hSub1, hSub2, ← ENNReal.ofReal_mul (half_pos hEpsPos).le]
  have hToRealLe :
      (volume (Set.Ico (x0 + eps / 2) (x0 + eps) ×ˢ Set.Ico y0 (y0 + eps / (4 * ((R0 : ℝ) + 1))))).toReal ≤
        polyArea R0 M_dir c := by
    unfold polyArea
    exact ENNReal.toReal_mono (volume_paperRefinedPoly_ne_top R0 M_dir c) (measure_mono hSub)
  rw [hRectVol, ENNReal.toReal_ofReal hRectAreaPos.le] at hToRealLe
  exact lt_of_lt_of_le hRectAreaPos hToRealLe

/-- **Every Nonempty Refined Macro-Polygon Has Strictly Positive Lebesgue Area**:
    Because every canonical Band-1 direction `(q, p)` has `p ≥ 1` and `|q| ≤ R0` (or is `(1, 0)` or `(0, 1)`)
    and every refined strip is half-open `[a, b)`, perturbing any point `(x₀, y₀) ∈ paperRefinedPoly R0 M_dir c`
    inside the positive-area rectangle `[x₀ + ε/2, x₀ + ε) × [y₀, y₀ + ε/(4(R0+1)))` simultaneously stays
    strictly inside EVERY strip! Hence ZERO degenerate nonempty cells exist! -/
theorem paperRefinedPoly_nonempty_imp_polyArea_pos {R0 M_dir : ℕ} (c : PaperRefinedCell R0)
    (hNE : (paperRefinedPoly R0 M_dir c).Nonempty) :
    0 < polyArea R0 M_dir c := by
  rcases hNE with ⟨⟨x0, y0⟩, hMem⟩
  have hUnit : (x0, y0) ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 :=
    paperRefinedPoly_subset_unitSquare R0 M_dir c hMem
  have hStrips := (mem_paperRefinedPoly_iff_strips R0 M_dir c hUnit).mp hMem
  rcases hUnit with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  rcases hStrips with ⟨hxI, hyI, hSl, hBd⟩
  obtain ⟨s_base, hsBasePos, hB1, hB2, hB3, hB4⟩ :
      ∃ s : ℝ, 0 < s ∧ s ≤ 1 - x0 ∧ s ≤ 1 - y0 ∧
        s ≤ (c.coarseCell.1.1 : ℝ) + 1 - 400 * x0 ∧ s ≤ (c.coarseCell.2.1 : ℝ) + 1 - 400 * y0 := by
    refine ⟨min (min (1 - x0) (1 - y0))
        (min ((c.coarseCell.1.1 : ℝ) + 1 - 400 * x0) ((c.coarseCell.2.1 : ℝ) + 1 - 400 * y0)), ?_,
      le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (min_le_left _ _) (min_le_right _ _),
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
    exact lt_min (lt_min (sub_pos.mpr hx1) (sub_pos.mpr hy1))
      (lt_min (sub_pos.mpr hxI.2) (sub_pos.mpr hyI.2))
  obtain ⟨s_p1, hsP1Pos, hP1Le⟩ :
      ∃ s : ℝ, 0 < s ∧ ∀ j, c.phase1Slice = some j → s ≤ (j.1 : ℝ) + 1 - (80000 / 3 : ℝ) * y0 := by
    cases hS : c.phase1Slice with
    | none => exact ⟨1, by norm_num, fun _ h => nomatch h⟩
    | some j =>
      rw [hS] at hSl
      exact ⟨(j.1 : ℝ) + 1 - (80000 / 3 : ℝ) * y0, sub_pos.mpr hSl.2, fun j' h => by
        injection h with hEq; subst hEq; exact le_rfl⟩
  obtain ⟨s_b1, hsB1Pos, hB1Le⟩ :
      ∃ s : ℝ, 0 < s ∧ ∀ d : PaperBand1DirIdx R0,
        s ≤ (c.band1Band d : ℝ) + 1 - (M_dir : ℝ) * paperBand1InterceptReal d.1 x0 y0 := by
    by_cases hU : (Finset.univ : Finset (PaperBand1DirIdx R0)).Nonempty
    · refine ⟨Finset.univ.inf' hU fun d => (c.band1Band d : ℝ) + 1 - (M_dir : ℝ) * paperBand1InterceptReal d.1 x0 y0,
        (Finset.lt_inf'_iff hU).mpr fun d _ => sub_pos.mpr (hBd d).2,
        fun d => Finset.inf'_le _ (Finset.mem_univ d)⟩
    · exact ⟨1, by norm_num, fun d => (hU ⟨d, Finset.mem_univ d⟩).elim⟩
  set s_min : ℝ := min s_base (min s_p1 s_b1)
  have hsMinPos : 0 < s_min := lt_min hsBasePos (lt_min hsP1Pos hsB1Pos)
  set L_max : ℝ := 80000 + 2 * ((M_dir : ℝ) + 1) * ((R0 : ℝ) + 1)
  have hLPos : 0 < L_max := by positivity
  set eps : ℝ := s_min / L_max
  have hEpsPos : 0 < eps := div_pos hsMinPos hLPos
  have h80kLe : (80000 : ℝ) ≤ L_max :=
    le_add_of_nonneg_right (by positivity : 0 ≤ 2 * ((M_dir : ℝ) + 1) * ((R0 : ℝ) + 1))
  have hMdLe : (M_dir : ℝ) * (2 * ((R0 : ℝ) + 1)) ≤ L_max := by
    have h1 : (M_dir : ℝ) ≤ (M_dir : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    have h2 : (M_dir : ℝ) * (2 * ((R0 : ℝ) + 1)) ≤ ((M_dir : ℝ) + 1) * (2 * ((R0 : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : ((M_dir : ℝ) + 1) * (2 * ((R0 : ℝ) + 1)) = 2 * ((M_dir : ℝ) + 1) * ((R0 : ℝ) + 1) := by ring
    exact le_trans (h3 ▸ h2) (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 80000))
  have hSub := paperRefinedPoly_contains_rect c hMem hsMinPos hLPos hEpsPos
    (div_mul_cancel₀ s_min hLPos.ne') h80kLe hMdLe
    (le_trans (min_le_left _ _) hB1)
    (le_trans (min_le_left _ _) hB2)
    (le_trans (min_le_left _ _) hB3)
    (le_trans (min_le_left _ _) hB4)
    (fun j hS => le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (hP1Le j hS))
    (fun d => le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (hB1Le d))
  exact polyArea_pos_of_contains_rect c hEpsPos hSub

/-- Every refined cell containing at least one lattice point has strictly positive continuum area! -/
theorem paperRefinedCellPts_nonempty_imp_polyArea_pos {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    (c : PaperRefinedCell R0) (hNE : (paperRefinedCellPts hn R0 M_dir c).card ≠ 0) :
    0 < polyArea R0 M_dir c := by
  rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hNE) with ⟨p, hp⟩
  have hEq : paperRefinedCellOfPt hn R0 M_dir p = c := (Finset.mem_filter.mp hp).2
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine paperRefinedPoly_nonempty_imp_polyArea_pos c ⟨((p.1.1 : ℝ) / (n : ℝ), (p.2.1 : ℝ) / (n : ℝ)), ?_⟩
  refine ⟨by positivity, (div_lt_one hnPos).mpr (Nat.cast_lt.mpr p.1.2),
          by positivity, (div_lt_one hnPos).mpr (Nat.cast_lt.mpr p.2.2), ?_⟩
  rw [paperRefinedCellOfReal_eq_ofPt hn R0 M_dir p, hEq]

/-- **Uniform Asymptotic Area Accuracy (`exists_N_areaAcc`)**:
    Discharges `hAreaAcc` in the EXACT form required by `ConcreteGloFullWiring`: for all
    sufficiently large `n` and EVERY `c ∈ paperRefinedCellFinset R0 M_dir` with `(paperRefinedCellPts c).card ≠ 0`,
    BOTH `0 < polyArea R0 M_dir c` AND `|polyArea * n² / card - 1| ≤ ε_area` hold! -/
theorem exists_N_areaAcc {R0 M_dir : ℕ} (hM : 0 < M_dir) {ε_area : ℝ} (hε : 0 < ε_area) :
    ∃ N_area : ℕ, ∀ n ≥ N_area, ∀ (hn : 0 < n),
      ∀ c ∈ paperRefinedCellFinset R0 M_dir,
        (paperRefinedCellPts hn R0 M_dir c).card ≠ 0 →
        0 < polyArea R0 M_dir c ∧
        |polyArea R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) - 1| ≤
          ε_area := by
  let S_pos := (paperRefinedCellFinset R0 M_dir).filter fun c => 0 < polyArea R0 M_dir c
  by_cases hNE : S_pos.Nonempty
  · let a_min : ℝ := S_pos.inf' hNE (polyArea R0 M_dir)
    have haMinPos : 0 < a_min :=
      (Finset.lt_inf'_iff hNE).mpr fun c hc => (Finset.mem_filter.mp hc).2
    let C_b : ℝ := 10 * (3 + (Fintype.card (PaperBand1DirIdx R0) : ℝ))
    have hCbPos : 0 < C_b := by dsimp only [C_b]; positivity
    let N_area : ℕ := max 1 (Nat.ceil ((2 * C_b / a_min) * (1 + 1 / ε_area)) + 1)
    refine ⟨N_area, fun n hnGe hn c hcMem hcNE => ?_⟩
    have hcPos : 0 < polyArea R0 M_dir c :=
      paperRefinedCellPts_nonempty_imp_polyArea_pos hn R0 M_dir c hcNE
    refine ⟨hcPos, ?_⟩
    have haLe : a_min ≤ polyArea R0 M_dir c :=
      Finset.inf'_le (polyArea R0 M_dir) (Finset.mem_filter.mpr ⟨hcMem, hcPos⟩)
    have hnR : (2 * C_b / a_min) * (1 + 1 / ε_area) < (n : ℝ) := by
      have h1 : Nat.ceil ((2 * C_b / a_min) * (1 + 1 / ε_area)) + 1 ≤ n :=
        le_trans (le_max_right _ _) hnGe
      have h2 : (2 * C_b / a_min) * (1 + 1 / ε_area) ≤
          (Nat.ceil ((2 * C_b / a_min) * (1 + 1 / ε_area)) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil ((2 * C_b / a_min) * (1 + 1 / ε_area)) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast h1
      linarith
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hDiff := paperRefinedCellPts_card_sub_polyArea_mul_sq_le hn hM c
    have hDiff' : |((paperRefinedCellPts hn R0 M_dir c).card : ℝ) -
        polyArea R0 M_dir c * ((n : ℝ) ^ 2)| ≤ C_b * (n : ℝ) := by
      simpa only [C_b] using hDiff
    have hCbSmall : 2 * C_b < a_min * (n : ℝ) := by
      have hInv : 0 < 1 / ε_area := by positivity
      have h1 : 2 * C_b / a_min < (n : ℝ) := by
        calc 2 * C_b / a_min = (2 * C_b / a_min) * 1 := by ring
          _ < (2 * C_b / a_min) * (1 + 1 / ε_area) :=
                mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ < (n : ℝ) := hnR
      have := (div_lt_iff₀ haMinPos).mp h1
      linarith
    have hAreaN2 : 2 * C_b * (n : ℝ) < polyArea R0 M_dir c * ((n : ℝ) ^ 2) := by
      have : 2 * C_b * (n : ℝ) < a_min * (n : ℝ) * (n : ℝ) :=
        mul_lt_mul_of_pos_right hCbSmall hnPos
      have : a_min * (n : ℝ) * (n : ℝ) ≤ polyArea R0 M_dir c * ((n : ℝ) ^ 2) := by
        have hSq : a_min * (n : ℝ) * (n : ℝ) = a_min * ((n : ℝ) ^ 2) := by ring
        rw [hSq]; exact mul_le_mul_of_nonneg_right haLe (by positivity)
      linarith
    have hCardLo : (1 / 2 : ℝ) * (polyArea R0 M_dir c * ((n : ℝ) ^ 2)) <
        ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
      have hAbs := (abs_le.mp hDiff').1
      linarith
    have hCardPosR : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) :=
      lt_trans (by positivity) hCardLo
    have hRatioEq : polyArea R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) - 1 =
        (polyArea R0 M_dir c * ((n : ℝ) ^ 2) - ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) /
          ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
      field_simp [hCardPosR.ne']
    rw [hRatioEq, abs_div, abs_of_pos hCardPosR, abs_sub_comm]
    rw [div_le_iff₀ hCardPosR]
    have h2 : 2 * C_b / (a_min * ε_area) < (n : ℝ) := by
      have hEq : (2 * C_b / a_min) * (1 / ε_area) = 2 * C_b / (a_min * ε_area) := by ring
      calc 2 * C_b / (a_min * ε_area) = (2 * C_b / a_min) * (1 / ε_area) := hEq.symm
        _ < (2 * C_b / a_min) * (1 + 1 / ε_area) :=
              mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ < (n : ℝ) := hnR
    have h3 : 2 * C_b < ε_area * a_min * (n : ℝ) := by
      have := (div_lt_iff₀ (mul_pos haMinPos hε)).mp h2
      linarith
    have h4 : C_b * (n : ℝ) ≤ ε_area * ((1 / 2 : ℝ) * (polyArea R0 M_dir c * ((n : ℝ) ^ 2))) := by
      have hA : ε_area * a_min * (n : ℝ) * (n : ℝ) ≤ ε_area * polyArea R0 M_dir c * ((n : ℝ) ^ 2) := by
        have hEq : ε_area * a_min * (n : ℝ) * (n : ℝ) = ε_area * a_min * ((n : ℝ) ^ 2) := by ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haLe hε.le) (by positivity)
      have hMul := mul_lt_mul_of_pos_right h3 hnPos
      linarith
    have h5 : ε_area * ((1 / 2 : ℝ) * (polyArea R0 M_dir c * ((n : ℝ) ^ 2))) ≤
        ε_area * ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) :=
      mul_le_mul_of_nonneg_left hCardLo.le hε.le
    linarith
  · refine ⟨1, fun n _ hn c hcMem hcNE => ?_⟩
    have hcPos := paperRefinedCellPts_nonempty_imp_polyArea_pos hn R0 M_dir c hcNE
    exact (hNE ⟨c, Finset.mem_filter.mpr ⟨hcMem, hcPos⟩⟩).elim

/-! ### 2. Sharp Telescoping Discrete Blocking Energy & Open-Site Exponent -/

/-- Exact discrete quadratic blocking energy at step `j` and vertex `v`. -/
noncomputable def discreteAlphaStepEnergy (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (stageOfStep : ℕ → Fin 10594) {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (j : ℕ)
    (v : Fin n × Fin n) : ℝ :=
  (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
    ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
      ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
        unifiedStepCellDensityGen stageFn valFn massFn stageOfStep n j c₁ *
        unifiedStepCellDensityGen stageFn valFn massFn stageOfStep n j c₂ *
        (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
          (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)

private lemma unifiedStepCellDensityGen_succ (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (stageOfStep : ℕ → Fin 10594) (n j : ℕ) {R0 : ℕ} (c : PaperRefinedCell R0) :
    unifiedStepCellDensityGen stageFn valFn massFn stageOfStep n (j + 1) c =
      unifiedStepCellDensityGen stageFn valFn massFn stageOfStep n j c +
        (1 / (n : ℝ)) * unifiedStageCellVelGen stageFn valFn massFn (stageOfStep j) c := by
  unfold unifiedStepCellDensityGen
  rw [Finset.sum_range_succ, mul_add]

private lemma integral_pair_deriv (a b u v w h : ℝ) :
    (∫ x in (0 : ℝ)..h, (u * (b + x * v) + (a + x * u) * v) * w) =
      ((a + h * u) * (b + h * v) - a * b) * w := by
  have hAff : (fun x : ℝ => (u * (b + x * v) + (a + x * u) * v) * w) =
      fun x => (u * b + a * v) * w + (2 * u * v * w) * x := by funext x; ring
  have hC : IntervalIntegrable (fun _ : ℝ => (u * b + a * v) * w) volume 0 h :=
    continuous_const.intervalIntegrable _ _
  have hX : IntervalIntegrable (fun x : ℝ => (2 * u * v * w) * x) volume 0 h :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [hAff, intervalIntegral.integral_add hC hX,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Exact step-integral telescoping identity: integrating `concreteAlphaDiscDerivStepGen` over
    `[0, 1/n]` equals the exact increment of `discreteAlphaStepEnergy`! -/
theorem concreteAlphaDiscDerivStep_integral_eq_energy_diff
    (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ) (stageOfStep : ℕ → Fin 10594)
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 j : ℕ) (v : Fin n × Fin n) :
    (∫ x in (0 : ℝ)..(1 / (n : ℝ)),
        concreteAlphaDiscDerivStepGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j v x) =
      discreteAlphaStepEnergy stageFn valFn massFn stageOfStep hn R0 M_dir RB2 (j + 1) v -
        discreteAlphaStepEnergy stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j v := by
  let s := paperRefinedCellFinset R0 M_dir
  let u := fun c : PaperRefinedCell R0 => unifiedStageCellVelGen stageFn valFn massFn (stageOfStep j) c
  let ρ := fun c : PaperRefinedCell R0 => unifiedStepCellDensityGen stageFn valFn massFn stageOfStep n j c
  let ρ' := fun c : PaperRefinedCell R0 => unifiedStepCellDensityGen stageFn valFn massFn stageOfStep n (j + 1) c
  let w := fun c d : PaperRefinedCell R0 =>
    (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c) (paperRefinedCellPts hn R0 M_dir d) : ℝ)
  let K : ℝ := 1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))
  let h : ℝ := 1 / (n : ℝ)
  let f := fun (a b : PaperRefinedCell R0) (x : ℝ) =>
    (u a * (ρ b + x * u b) + (ρ a + x * u a) * u b) * w a b
  change (∫ x in (0 : ℝ)..h, K * ∑ a ∈ s, ∑ b ∈ s, f a b x) =
    K * (∑ a ∈ s, ∑ b ∈ s, ρ' a * ρ' b * w a b) - K * (∑ a ∈ s, ∑ b ∈ s, ρ a * ρ b * w a b)
  have hf (a b : PaperRefinedCell R0) : IntervalIntegrable (f a b) volume 0 h := by
    apply Continuous.intervalIntegrable
    dsimp only [f]
    fun_prop
  rw [intervalIntegral.integral_const_mul, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  have hIntA : ∀ a ∈ s, IntervalIntegrable (fun x => ∑ b ∈ s, f a b x) volume 0 h := fun a _ => by
    have hEqF : (fun x => ∑ b ∈ s, f a b x) = ∑ b ∈ s, f a b := by funext x; simp [Finset.sum_apply]
    rw [hEqF]
    exact IntervalIntegrable.sum s fun b _ => hf a b
  have hOuter : (∫ x in (0 : ℝ)..h, ∑ a ∈ s, ∑ b ∈ s, f a b x) =
      ∑ a ∈ s, ∫ x in (0 : ℝ)..h, ∑ b ∈ s, f a b x := by
    simpa only [Finset.sum_apply] using
      intervalIntegral.integral_finsetSum (s := s) (f := fun a x => ∑ b ∈ s, f a b x) hIntA
  rw [hOuter]
  apply Finset.sum_congr rfl
  intro a _
  have hInner : (∫ x in (0 : ℝ)..h, ∑ b ∈ s, f a b x) =
      ∑ b ∈ s, ∫ x in (0 : ℝ)..h, f a b x := by
    simpa only [Finset.sum_apply] using
      intervalIntegral.integral_finsetSum (s := s) (f := fun b x => f a b x)
        (fun b _ => hf a b)
  rw [hInner, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  have hρ (c : PaperRefinedCell R0) : ρ' c = ρ c + h * u c :=
    unifiedStepCellDensityGen_succ stageFn valFn massFn stageOfStep n j c
  rw [hρ a, hρ b]
  exact (integral_pair_deriv (ρ a) (ρ b) (u a) (u b) (w a b) h).trans (by ring)

/-- Exact cumulative sum of step integrals equals `discreteAlphaStepEnergy` at step `k`. -/
theorem concreteAlphaDiscDerivStep_sum_integrals_eq_energy
    (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ) (stageOfStep : ℕ → Fin 10594)
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 k : ℕ) (v : Fin n × Fin n) :
    (∑ j ∈ Finset.range k, ∫ x in (0 : ℝ)..(1 / (n : ℝ)),
        concreteAlphaDiscDerivStepGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j v x) =
      discreteAlphaStepEnergy stageFn valFn massFn stageOfStep hn R0 M_dir RB2 k v := by
  induction k with
  | zero => simp [discreteAlphaStepEnergy, unifiedStepCellDensityGen]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, concreteAlphaDiscDerivStep_integral_eq_energy_diff]
    ring

/-- Sharp lower bound on `concreteQSlHatGen` from any upper bound `a` on `concreteAlphaTotGen`
    (e.g. `a = 1 - certEps0 / 2` gives `q̂_sl ≥ n^{-(1 - ε_0/2)}`, keeping `q̂_sl * n² ≥ n^{1 + ε_0/2}`!). -/
theorem concreteQSlHatGen_ge_of_alphaTot_le
    (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ) (stageOfStep : ℕ → Fin 10594)
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {C0 uMax eta1 a : ℝ} (k : ℕ)
    (c : PaperRefinedCell R0)
    (hAlpha : concreteAlphaTotGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 C0 uMax eta1 k c ≤ a) :
    0 < Real.exp (-(a * Real.log (n : ℝ))) ∧
      Real.exp (-(a * Real.log (n : ℝ))) ≤
        concreteQSlHatGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 C0 uMax eta1 k c := by
  refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_⟩
  exact neg_le_neg (mul_le_mul_of_nonneg_right hAlpha (Real.log_nonneg (by exact_mod_cast hn)))

private lemma concreteAlphaDiscDerivStepGen_continuous_local
    (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ) (stageOfStep : ℕ → Fin 10594)
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 j : ℕ) (v : Fin n × Fin n) :
    Continuous (fun x => concreteAlphaDiscDerivStepGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j v x) := by
  unfold concreteAlphaDiscDerivStepGen
  fun_prop

set_option maxHeartbeats 600000 in
/-- **Exact Cell-Maximum to Pointwise Energy + Oscillation Reduction**:
    Bounds the cumulative cell-maximum blocking exponent `concreteAlphaTotGen` at step `k`
    by ONE site's telescoped quadratic energy `discreteAlphaStepEnergy` plus the integrated
    per-step derivative oscillation `∑ (1/n) * osc j` and the exact low-band exponent! -/
theorem concreteAlphaTotGen_le_discreteEnergy_add_osc
    (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ) (stageOfStep : ℕ → Fin 10594)
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 k : ℕ) (C0 uMax eta1 : ℝ)
    (c : PaperRefinedCell R0) (v : Fin n × Fin n) (osc : ℕ → ℝ)
    (hOsc : ∀ j < k, ∀ x ∈ Set.Icc 0 (1 / (n : ℝ)),
      concreteAlphaDiscDerivBarStepGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j c x ≤
        concreteAlphaDiscDerivStepGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j v x + osc j) :
    concreteAlphaTotGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 C0 uMax eta1 k c ≤
      discreteAlphaStepEnergy stageFn valFn massFn stageOfStep hn R0 M_dir RB2 k v +
        (∑ j ∈ Finset.range k, (1 / (n : ℝ)) * osc j) + 20 * C0 * uMax * eta1 * ((k : ℝ) / (n : ℝ)) := by
  let h : ℝ := 1 / (n : ℝ)
  let p := fun j x => concreteAlphaDiscDerivStepGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j v x
  let m := fun j x => concreteAlphaDiscDerivBarStepGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j c x
  have hStep (j : ℕ) (hj : j < k) :
      (∫ x in (0 : ℝ)..h, m j x) ≤ (∫ x in (0 : ℝ)..h, p j x) + h * osc j := by
    have hp : IntervalIntegrable (p j) volume 0 h :=
      (concreteAlphaDiscDerivStepGen_continuous_local stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j v).intervalIntegrable _ _
    have hm : IntervalIntegrable (m j) volume 0 h :=
      (concreteAlphaDiscDerivBarStepGen_continuous_gen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j c).intervalIntegrable _ _
    have hMono : (∫ x in (0 : ℝ)..h, m j x) ≤ ∫ x in (0 : ℝ)..h, p j x + osc j :=
      intervalIntegral.integral_mono_on (by dsimp only [h]; positivity) hm (hp.add intervalIntegrable_const) (hOsc j hj)
    rwa [intervalIntegral.integral_add hp intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hMono
  unfold concreteAlphaTotGen
  have hSumLe :
      (∑ j ∈ Finset.range k, ∫ x in (0 : ℝ)..h, m j x) ≤
        discreteAlphaStepEnergy stageFn valFn massFn stageOfStep hn R0 M_dir RB2 k v +
          ∑ j ∈ Finset.range k, h * osc j := by
    calc (∑ j ∈ Finset.range k, ∫ x in (0 : ℝ)..h, m j x)
        ≤ ∑ j ∈ Finset.range k, ((∫ x in (0 : ℝ)..h, p j x) + h * osc j) :=
          Finset.sum_le_sum fun j hj => hStep j (Finset.mem_range.mp hj)
      _ = (∑ j ∈ Finset.range k, ∫ x in (0 : ℝ)..h, p j x) + ∑ j ∈ Finset.range k, h * osc j :=
          Finset.sum_add_distrib
      _ = discreteAlphaStepEnergy stageFn valFn massFn stageOfStep hn R0 M_dir RB2 k v +
            ∑ j ∈ Finset.range k, h * osc j := by
          simp only [p, h]
          rw [concreteAlphaDiscDerivStep_sum_integrals_eq_energy stageFn valFn massFn stageOfStep hn R0 M_dir RB2 k v]
  dsimp only [m, h] at hSumLe
  linarith

/-! ### 3. Deterministic Asymptotic Threshold Discharges (`hLow + pSub ≤ 1`, `targetRate ≤ 1`, Empty-Cell) -/

/-- `log n / n ≤ 2 / √n` (elementary bound via `log t ≤ t - 1` applied to `t = √n`). -/
lemma log_div_self_le_two_div_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) / (n : ℝ) ≤ 2 / Real.sqrt (n : ℝ) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSqPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnPos
  have hLogSq : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hSqPos
  have hLogN : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
    rw [Real.log_sqrt hnPos.le]; ring
  have hLogLe : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by linarith
  rw [div_le_div_iff₀ hnPos hSqPos]
  calc Real.log (n : ℝ) * Real.sqrt (n : ℝ)
      ≤ (2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hLogLe hSqPos.le
    _ = 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
    _ = 2 * (n : ℝ) := by rw [Real.mul_self_sqrt hnPos.le]

/-- For ANY `C0 uMax eta1 ≥ 0`, there exists `N₁` such that for all `n ≥ N₁`,
    `spec.hLowMax j + spec.pSub j v ≤ 1` for EVERY step `j ≤ N` and site `v`! -/
theorem exists_N_hLow_add_pSub_le_one {C0 uMax eta1 : ℝ}
    (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1) :
    ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ (hn : 0 < n) (R0 M_dir RB2 j : ℕ),
      j ≤ Nat.floor (certMass * (n : ℝ)) → ∀ (v : Fin n × Fin n),
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      spec.hLowMax j + spec.pSub j v ≤ 1 := by
  let K : ℝ := 20 * C0 * uMax * eta1 + certAlphaDiscDerivMax
  have hKPos : 0 < K := by
    dsimp only [K]; unfold certAlphaDiscDerivMax; positivity
  let N₁ : ℕ := max 3 (Nat.ceil ((2 * K) ^ 2) + 1)
  refine ⟨N₁, fun n hnGe hn R0 M_dir RB2 j hj v => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hnGe
  have hn1 : 1 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hPSub : concretePSub hn R0 M_dir RB2 j v ≤
      certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
    concretePSub_le_const hn3 R0 M_dir RB2 hj v
  have hSumLe : (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax j +
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub j v ≤
      K * (Real.log (n : ℝ) / (n : ℝ)) := by
    change concreteHLowMax C0 uMax eta1 n j + concretePSub hn R0 M_dir RB2 j v ≤ _
    unfold concreteHLowMax
    have hMulDiv : 20 * C0 * uMax * eta1 * Real.log (n : ℝ) / (n : ℝ) =
        20 * C0 * uMax * eta1 * (Real.log (n : ℝ) / (n : ℝ)) := by ring
    rw [hMulDiv]
    dsimp only [K]; linarith [hPSub]
  have hSqGe : 2 * K ≤ Real.sqrt (n : ℝ) := by
    have h1 : (2 * K) ^ 2 ≤ (n : ℝ) := by
      have hCeil : Nat.ceil ((2 * K) ^ 2) ≤ n :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hnGe)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hCeil)
    calc 2 * K = Real.sqrt ((2 * K) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt h1
  have hSqPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnPos
  calc (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax j +
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub j v
      ≤ K * (Real.log (n : ℝ) / (n : ℝ)) := hSumLe
    _ ≤ K * (2 / Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_left (log_div_self_le_two_div_sqrt hn1) hKPos.le
    _ = (2 * K) / Real.sqrt (n : ℝ) := by ring
    _ ≤ 1 := (div_le_one hSqPos).mpr hSqGe

/-- For all sufficiently large `n` (given `hDirCap` and `hMSize`), `spec.targetRate j l ≤ 1` for
    EVERY step `j ≤ N` and EVERY Band-1 line `l`, so `ruleGloTargetLeOne` NEVER fires! -/
theorem exists_N_targetRate_le_one {R0 M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ,
      lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ)) :
    ∃ N₂ : ℕ, ∀ n ≥ N₂, ∀ (hn : 0 < n) (RB2 : ℕ) (C0 uMax eta1 : ℝ),
      ∀ j ≤ Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n R0,
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate j l ≤ 1 := by
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hRatePos : 0 < certMaxStageRate := certMaxStageRate_pos
  let N_sn : ℕ := Nat.ceil (((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir))
  let N_rc : ℕ := Nat.ceil certBand1RateConst
  refine ⟨max 1 (max N_sn N_rc), fun n hnGe hn RB2 C0 uMax eta1 j hj l => ?_⟩
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have hGe : (N_sn : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)
    have hCeil : ((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) hGe
    have hMul := (div_le_iff₀ (by positivity : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir)).mp hCeil
    linarith
  have hLe := concreteTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj l
  have hRcLe : certBand1RateConst ≤ (n : ℝ) := by
    have hGe : (N_rc : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)
    exact le_trans (Nat.le_ceil _) hGe
  exact le_trans hLe ((div_le_one hnPos).mpr hRcLe)

/-- Deterministic discharge of `¬ ruleGloTargetLeOne` whenever `targetRate ≤ 1`. -/
theorem not_ruleGloTargetLeOne_of_le_one {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (hLe : ∀ j < N, ∀ l : L_idx, spec.targetRate j l ≤ 1)
    (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n L_idx) :
    ¬ ruleGloTargetLeOne spec k pref := by
  rintro ⟨hkN, l, _, hGt⟩
  exact not_lt_of_ge (hLe k.1 hkN l) hGt

/-- Deterministic discharge of `¬ ruleGloOpenLower spec concreteEmptyThresh` from relative open-count
    tracking `|open(A_c) - qRef(k, c)| ≤ (1/2) * qRef(k, c)` and `1 ≤ qRef(k, c)`. -/
theorem not_ruleGloOpenLower_of_qTrack {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (qRef : ℕ → C → ℝ)
    (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n L_idx)
    (hTrack : k.1 < N → ∀ c ∈ spec.A_cur k.1,
      1 ≤ qRef k.1 c ∧
      |(((pref (Fin.last k.1)).openSet ∩ spec.cellPts c).card : ℝ) - qRef k.1 c| ≤
        (1 / 2 : ℝ) * qRef k.1 c) :
    ¬ ruleGloOpenLower spec concreteEmptyThresh k pref := by
  rintro ⟨hkN, c, hc, hLt⟩
  rcases hTrack hkN c hc with ⟨hq1, hAbs⟩
  have hLo := (abs_le.mp hAbs).1
  unfold concreteEmptyThresh at hLt
  linarith

end NoThreeInLine.Closure
