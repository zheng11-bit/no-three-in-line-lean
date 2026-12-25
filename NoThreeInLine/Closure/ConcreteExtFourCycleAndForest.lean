import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteExtFamilyInst
import NoThreeInLine.Closure.ConcreteGloDischarge

/-!
# Concrete `I_ext` Two-Level 4-Cycle / 3-Star Packing, Band-2 Hazard Bridge & Composite `I_ext` Tail (`ConcreteExtFourCycleAndForest`)

Completes Step 2 (`I_ext`) directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`
(ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Maximal Pairwise-Disjoint Packing & Off-Line Line-Intersection Uniqueness**:
   - `exists_maximal_disjoint_packing` & canonical `maximalDisjointPacking`;
   - `collinear_offLine_unique_inter`: two distinct lines `L(u, p₁)` and `L(v, p₂)` through off-line
     points intersect in AT MOST ONE point;
   - `offLineFourCycleMidpoints`: contains BOTH `allFourCycleMidpoints R0` AND `threeStarMidpoints RB2`,
     and satisfies the exact deterministic 2-level reduction
     `|offLineFourCycleMidpoints| ≤ 3 * M₁ * (1 + 8 * M₂)`!
2. **Exact Placed-Vertex Weight Cancellation (`extPStep`, `sum_extPStep_mul_exp_neg_hlo_le`)**:
   - Proves `certScheduleBaseActual_band2_budget_sharp` (`20 * C0 * uMax * eta1 * certMass ≤ 0.00001 * certEps0`);
   - Cancels `concreteQSlHatGen j c` identically inside `extPStep j z * exp(-∑_{i < j} h_lo i z)`,
     yielding `∑_{j < k} extPStep j z * exp(-∑_{i < j} h_lo i z) ≤ C_pl / n` with
     `C_pl = (8 / c_cell) * n^{0.00001 * certEps0}` (ZERO `1/qHat` blowup!).
3. **Discharged Super-Polynomial First-Failure Tails for `ruleExtFourCycle` & `ruleExtThreeStar`**:
   - Level 1 (`m = 3`, `concrete_fourCycle_weightSum_le` + `concretePaperSpecFull_mixed_packing_tail_sharp`);
   - Level 2 (`m = 2`, `concrete_cone_weightSum_le` at `R = 1/2` + `concretePaperSpecFull_mixed_packing_tail_sharp`);
   - Proves `concretePaperSpecFull_offLineFourCycle_firstFailure_tail` (`O((N*n⁴ + N*n⁶) * (1/4)^s)`),
     simultaneously discharging BOTH `ruleExtFourCycle` AND `ruleExtThreeStar`!
4. **Deterministic Band-2 Hazard Domination (`not_ruleExtBand2_implies_band2DelProb_lt_hLowMax`) &
   Unified `ruleExtBand2Hazard` / `ruleExtCore` Composite First-Failure Tail**:
   - Proves `band2DelProb spec k st v < concreteHLowMax C0 uMax eta1 n k` deterministically from
     `¬ ruleExtBand2LineBound ∧ ¬ ruleExtBand2Hazard` (discharging the exact Band-2 dominance premise
     needed by `I_glo`!).
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Maximal Pairwise-Disjoint Packing & Off-Line Uniqueness -/

/-- **EXACT MAXIMAL PAIRWISE-DISJOINT PACKING**:
    Every finite collection `R` of objects with nonempty finite supports `supp x` admits a
    pairwise-disjoint subcollection `K ⊆ R` whose support union hits EVERY `x ∈ R`! -/
theorem exists_maximal_disjoint_packing {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : Finset α) (supp : α → Finset β) (hNE : ∀ x ∈ R, (supp x).Nonempty) :
    ∃ K : Finset α, K ⊆ R ∧ (K : Set α).PairwiseDisjoint supp ∧
      ∀ x ∈ R, ∃ y ∈ K, ¬ Disjoint (supp x) (supp y) := by
  let S_all : Finset (Finset α) :=
    R.powerset.filter fun K => (K : Set α).PairwiseDisjoint supp
  have hEmptyMem : (∅ : Finset α) ∈ S_all := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset R), ?_⟩
    simp
  obtain ⟨K, hKMem, hKMax⟩ := Finset.exists_max_image S_all Finset.card ⟨∅, hEmptyMem⟩
  rcases Finset.mem_filter.mp hKMem with ⟨hKSubP, hKDisj⟩
  have hKSub : K ⊆ R := Finset.mem_powerset.mp hKSubP
  refine ⟨K, hKSub, hKDisj, fun x hxR => ?_⟩
  by_contra hAllDisj
  push Not at hAllDisj
  have hxNotMem : x ∉ K := by
    intro hxK
    have hSelf := hAllDisj x hxK
    rcases hNE x hxR with ⟨b, hb⟩
    exact Finset.disjoint_left.mp hSelf hb hb
  have hInsMem : insert x K ∈ S_all := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hxR hKSub), ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | haK
    · rcases Finset.mem_insert.mp hb with rfl | hbK
      · exact absurd rfl hab
      · exact hAllDisj b hbK
    · rcases Finset.mem_insert.mp hb with rfl | hbK
      · exact (hAllDisj a haK).symm
      · exact hKDisj haK hbK hab
  have hLe := hKMax (insert x K) hInsMem
  rw [Finset.card_insert_of_notMem hxNotMem] at hLe
  omega

/-- Canonical maximal pairwise-disjoint packing chosen via `Classical.choose`. -/
noncomputable def maximalDisjointPacking {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : Finset α) (supp : α → Finset β) (hNE : ∀ x ∈ R, (supp x).Nonempty) : Finset α :=
  Classical.choose (exists_maximal_disjoint_packing R supp hNE)

lemma maximalDisjointPacking_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : Finset α) (supp : α → Finset β) (hNE : ∀ x ∈ R, (supp x).Nonempty) :
    maximalDisjointPacking R supp hNE ⊆ R :=
  (Classical.choose_spec (exists_maximal_disjoint_packing R supp hNE)).1

lemma maximalDisjointPacking_pairwiseDisjoint {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : Finset α) (supp : α → Finset β) (hNE : ∀ x ∈ R, (supp x).Nonempty) :
    (maximalDisjointPacking R supp hNE : Set α).PairwiseDisjoint supp :=
  (Classical.choose_spec (exists_maximal_disjoint_packing R supp hNE)).2.1

lemma maximalDisjointPacking_hits {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : Finset α) (supp : α → Finset β) (hNE : ∀ x ∈ R, (supp x).Nonempty)
    {x : α} (hx : x ∈ R) :
    ∃ z ∈ (maximalDisjointPacking R supp hNE).biUnion supp, z ∈ supp x := by
  rcases (Classical.choose_spec (exists_maximal_disjoint_packing R supp hNE)).2.2 x hx with
    ⟨y, hyK, hNotDisj⟩
  rw [Finset.not_disjoint_iff] at hNotDisj
  rcases hNotDisj with ⟨z, hzx, hzy⟩
  exact ⟨z, Finset.mem_biUnion.mpr ⟨y, hyK, hzy⟩, hzx⟩

lemma card_biUnion_supp_le {α β : Type*} [DecidableEq β]
    (K : Finset α) (supp : α → Finset β) (m : ℕ) (hCard : ∀ y ∈ K, (supp y).card ≤ m) :
    (K.biUnion supp).card ≤ m * K.card := by
  calc (K.biUnion supp).card
      ≤ ∑ y ∈ K, (supp y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ K, m := Finset.sum_le_sum hCard
    _ = K.card * m := by rw [Finset.sum_const, smul_eq_mul]
    _ = m * K.card := mul_comm _ _

/-- Elementary `ℤ`-determinant transitivity: if `a ≠ (0, 0)` satisfies `det2 a b₁ = 0` and
    `det2 a b₂ = 0`, then `det2 b₁ b₂ = 0`. -/
private lemma det2_eq_zero_of_parallel {a b₁ b₂ : ℤ × ℤ} (ha : a ≠ (0, 0))
    (h1 : det2 a b₁ = 0) (h2 : det2 a b₂ = 0) : det2 b₁ b₂ = 0 := by
  unfold det2 at h1 h2 ⊢
  have hm1 : a.1 * (b₁.1 * b₂.2 - b₁.2 * b₂.1) = 0 := by
    calc a.1 * (b₁.1 * b₂.2 - b₁.2 * b₂.1)
        = b₁.1 * (a.1 * b₂.2 - a.2 * b₂.1) - b₂.1 * (a.1 * b₁.2 - a.2 * b₁.1) := by ring
      _ = b₁.1 * 0 - b₂.1 * 0 := by rw [h1, h2]
      _ = 0 := by ring
  have hm2 : a.2 * (b₁.1 * b₂.2 - b₁.2 * b₂.1) = 0 := by
    calc a.2 * (b₁.1 * b₂.2 - b₁.2 * b₂.1)
        = b₁.2 * (a.1 * b₂.2 - a.2 * b₂.1) - b₂.2 * (a.1 * b₁.2 - a.2 * b₁.1) := by ring
      _ = b₁.2 * 0 - b₂.2 * 0 := by rw [h1, h2]
      _ = 0 := by ring
  by_cases ha1 : a.1 ≠ 0
  · exact (mul_eq_zero.mp hm1).resolve_left ha1
  · push Not at ha1
    have ha2 : a.2 ≠ 0 := fun h => ha (Prod.ext ha1 h)
    exact (mul_eq_zero.mp hm2).resolve_left ha2

private lemma sub_toZ_ne_zero {n : ℕ} {a b : Fin n × Fin n} (hab : a ≠ b) :
    ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ)) ≠ (0, 0) := by
  intro h0; apply hab
  have h1 : (b.1 : ℤ) = (a.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
  have h2 : (b.2 : ℤ) = (a.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
  exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))

private lemma collinear_symm_13 {a b c : ℤ × ℤ} (h : Collinear a b c) : Collinear c b a := by
  unfold Collinear at h ⊢; linarith

private lemma collinear_symm_23 {a b c : ℤ × ℤ} (h : Collinear a b c) : Collinear a c b := by
  unfold Collinear at h ⊢; linarith

private lemma collinear_symm_12 {a b c : ℤ × ℤ} (h : Collinear a b c) : Collinear b a c := by
  unfold Collinear at h ⊢; linarith

/-- **EXACT LEVEL-3 UNIQUENESS (`collinear_offLine_unique_inter`)**:
    If `w₁` is off line `L(u, v)`, `p₁ ≠ u`, `p₂ ≠ v`, and BOTH `w₁, w₂` lie on `L(u, p₁) ∩ L(v, p₂)`,
    then `w₁ = w₂`! -/
theorem collinear_offLine_unique_inter {n : ℕ} {u v p₁ p₂ w₁ w₂ : Fin n × Fin n}
    (hNC₁ : ¬ Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w₁))
    (hp1u : p₁ ≠ u) (hp2v : p₂ ≠ v)
    (h11 : Collinear (Process.toZ p₁) (Process.toZ w₁) (Process.toZ u))
    (h12 : Collinear (Process.toZ p₁) (Process.toZ w₂) (Process.toZ u))
    (h21 : Collinear (Process.toZ p₂) (Process.toZ w₁) (Process.toZ v))
    (h22 : Collinear (Process.toZ p₂) (Process.toZ w₂) (Process.toZ v)) :
    w₁ = w₂ := by
  by_contra hne
  have hLine1 : det2 ((w₂.1 : ℤ) - (w₁.1 : ℤ), (w₂.2 : ℤ) - (w₁.2 : ℤ))
      ((u.1 : ℤ) - (w₁.1 : ℤ), (u.2 : ℤ) - (w₁.2 : ℤ)) = 0 := by
    have hd1 : det2 ((p₁.1 : ℤ) - (u.1 : ℤ), (p₁.2 : ℤ) - (u.2 : ℤ))
        ((w₁.1 : ℤ) - (u.1 : ℤ), (w₁.2 : ℤ) - (u.2 : ℤ)) = 0 := by
      have hc := (collinear_iff_det2_eq_zero _ _ _).mp (collinear_symm_13 (collinear_symm_23 h11))
      unfold Process.toZ at hc; unfold det2 at hc ⊢; dsimp only at hc ⊢; linarith
    have hd2 : det2 ((p₁.1 : ℤ) - (u.1 : ℤ), (p₁.2 : ℤ) - (u.2 : ℤ))
        ((w₂.1 : ℤ) - (u.1 : ℤ), (w₂.2 : ℤ) - (u.2 : ℤ)) = 0 := by
      have hc := (collinear_iff_det2_eq_zero _ _ _).mp (collinear_symm_13 (collinear_symm_23 h12))
      unfold Process.toZ at hc; unfold det2 at hc ⊢; dsimp only at hc ⊢; linarith
    have hPar := det2_eq_zero_of_parallel (sub_toZ_ne_zero hp1u.symm) hd1 hd2
    unfold det2 at hPar ⊢; dsimp only at hPar ⊢; linarith
  have hLine2 : det2 ((w₂.1 : ℤ) - (w₁.1 : ℤ), (w₂.2 : ℤ) - (w₁.2 : ℤ))
      ((v.1 : ℤ) - (w₁.1 : ℤ), (v.2 : ℤ) - (w₁.2 : ℤ)) = 0 := by
    have hd1 : det2 ((p₂.1 : ℤ) - (v.1 : ℤ), (p₂.2 : ℤ) - (v.2 : ℤ))
        ((w₁.1 : ℤ) - (v.1 : ℤ), (w₁.2 : ℤ) - (v.2 : ℤ)) = 0 := by
      have hc := (collinear_iff_det2_eq_zero _ _ _).mp (collinear_symm_13 (collinear_symm_23 h21))
      unfold Process.toZ at hc; unfold det2 at hc ⊢; dsimp only at hc ⊢; linarith
    have hd2 : det2 ((p₂.1 : ℤ) - (v.1 : ℤ), (p₂.2 : ℤ) - (v.2 : ℤ))
        ((w₂.1 : ℤ) - (v.1 : ℤ), (w₂.2 : ℤ) - (v.2 : ℤ)) = 0 := by
      have hc := (collinear_iff_det2_eq_zero _ _ _).mp (collinear_symm_13 (collinear_symm_23 h22))
      unfold Process.toZ at hc; unfold det2 at hc ⊢; dsimp only at hc ⊢; linarith
    have hPar := det2_eq_zero_of_parallel (sub_toZ_ne_zero hp2v.symm) hd1 hd2
    unfold det2 at hPar ⊢; dsimp only at hPar ⊢; linarith
  have hColUV : det2 ((u.1 : ℤ) - (w₁.1 : ℤ), (u.2 : ℤ) - (w₁.2 : ℤ))
      ((v.1 : ℤ) - (w₁.1 : ℤ), (v.2 : ℤ) - (w₁.2 : ℤ)) = 0 :=
    det2_eq_zero_of_parallel (sub_toZ_ne_zero hne) hLine1 hLine2
  apply hNC₁
  unfold Collinear Process.toZ; unfold det2 at hColUV; dsimp only at hColUV ⊢; linarith

/-- Any witness `p₁ ≠ u` collinear with `u, w` when `¬ Collinear u v w` satisfies `¬ Collinear u v p₁`. -/
lemma not_collinear_witness_of_offLine {n : ℕ} {u v w p₁ : Fin n × Fin n}
    (hNC : ¬ Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w))
    (hp1u : p₁ ≠ u) (hCol1 : Collinear (Process.toZ p₁) (Process.toZ w) (Process.toZ u)) :
    ¬ Collinear (Process.toZ u) (Process.toZ v) (Process.toZ p₁) := by
  intro hColUVP
  apply hNC
  have hd1 : det2 ((p₁.1 : ℤ) - (u.1 : ℤ), (p₁.2 : ℤ) - (u.2 : ℤ))
      ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)) = 0 := by
    have hc := (collinear_iff_det2_eq_zero _ _ _).mp hColUVP
    unfold Process.toZ at hc; unfold det2 at hc ⊢; dsimp only at hc ⊢; linarith
  have hd2 : det2 ((p₁.1 : ℤ) - (u.1 : ℤ), (p₁.2 : ℤ) - (u.2 : ℤ))
      ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ)) = 0 := by
    have hc := (collinear_iff_det2_eq_zero _ _ _).mp hCol1
    unfold Process.toZ at hc; unfold det2 at hc ⊢; dsimp only at hc ⊢; linarith
  have hPar := det2_eq_zero_of_parallel (sub_toZ_ne_zero hp1u.symm) hd1 hd2
  exact (collinear_iff_det2_eq_zero _ _ _).mpr hPar

/-- Two witnesses `p₁, p₂` for an off-line midpoint `w` with `p₁ ≠ w` are automatically distinct! -/
lemma p1_ne_p2_of_offLine {n : ℕ} {u v w p₁ p₂ : Fin n × Fin n}
    (hNC : ¬ Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w))
    (hp1w : p₁ ≠ w)
    (h1 : Collinear (Process.toZ p₁) (Process.toZ w) (Process.toZ u))
    (h2 : Collinear (Process.toZ p₂) (Process.toZ w) (Process.toZ v)) :
    p₁ ≠ p₂ := by
  intro hEq; subst hEq
  apply hNC
  have hd1 : det2 ((p₁.1 : ℤ) - (w.1 : ℤ), (p₁.2 : ℤ) - (w.2 : ℤ))
      ((u.1 : ℤ) - (w.1 : ℤ), (u.2 : ℤ) - (w.2 : ℤ)) = 0 := by
    have hc := (collinear_iff_det2_eq_zero _ _ _).mp h1
    unfold Process.toZ at hc; unfold det2 at hc ⊢; dsimp only at hc ⊢; linarith
  have hd2 : det2 ((p₁.1 : ℤ) - (w.1 : ℤ), (p₁.2 : ℤ) - (w.2 : ℤ))
      ((v.1 : ℤ) - (w.1 : ℤ), (v.2 : ℤ) - (w.2 : ℤ)) = 0 := by
    have hc := (collinear_iff_det2_eq_zero _ _ _).mp h2
    unfold Process.toZ at hc; unfold det2 at hc ⊢; dsimp only at hc ⊢; linarith
  have hPar := det2_eq_zero_of_parallel (sub_toZ_ne_zero hp1w.symm) hd1 hd2
  unfold Collinear Process.toZ; unfold det2 at hPar; dsimp only at hPar ⊢; linarith

/-- **UNRESTRICTED OFF-LINE 4-CYCLE MIDPOINT SET** (contains BOTH `allFourCycleMidpoints R0` AND
    `threeStarMidpoints RB2`, with non-degenerate witnesses `p₁ ≠ u`, `p₂ ≠ v`)! -/
noncomputable def offLineFourCycleMidpoints {n : ℕ}
    (S V : Finset (Fin n × Fin n)) (u v : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  V.filter fun w =>
    ¬ Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w) ∧
    (∃ p₁ ∈ S, p₁ ≠ u ∧ Collinear (Process.toZ p₁) (Process.toZ w) (Process.toZ u)) ∧
    (∃ p₂ ∈ S, p₂ ≠ v ∧ Collinear (Process.toZ p₂) (Process.toZ w) (Process.toZ v))

lemma allFourCycleMidpoints_subset_offLine {n : ℕ} (R0 : ℕ)
    (S V : Finset (Fin n × Fin n)) (u v : Fin n × Fin n) :
    allFourCycleMidpoints R0 S V u v ⊆ offLineFourCycleMidpoints S V u v := by
  intro w hw
  rcases Finset.mem_filter.mp hw with ⟨hwV, hNC, hp1, hp2, _, _⟩
  exact Finset.mem_filter.mpr ⟨hwV, hNC, hp1, hp2⟩

lemma threeStarMidpoints_subset_offLine {n : ℕ} (RB2 : ℕ)
    (S V : Finset (Fin n × Fin n)) (u v x : Fin n × Fin n) :
    threeStarMidpoints RB2 S V u v x ⊆ offLineFourCycleMidpoints S V u v := by
  intro w hw
  rcases Finset.mem_filter.mp hw with ⟨hwV, hNC, _, _, hp1, hp2, _⟩
  exact Finset.mem_filter.mpr ⟨hwV, hNC, hp1, hp2⟩

/-- Level-1 candidate set: all valid off-line 4-cycle triples `(w, p₁, p₂)` for `(u, v)`. -/
noncomputable def fourCycleTripleFinset (n : ℕ) (u v : Fin n × Fin n) :
    Finset ((Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n)) :=
  Finset.univ.filter fun t =>
    let w := t.1
    let p₁ := t.2.1
    let p₂ := t.2.2
    ¬ Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w) ∧
    p₁ ≠ u ∧ Collinear (Process.toZ p₁) (Process.toZ w) (Process.toZ u) ∧
    p₂ ≠ v ∧ Collinear (Process.toZ p₂) (Process.toZ w) (Process.toZ v) ∧
    p₁ ≠ w ∧ p₂ ≠ w ∧ p₁ ≠ p₂

/-- Level-2 candidate set: all valid cone pairs `(w, p₂)` on line `L(u, z*)` off `v`. -/
noncomputable def conePairFinset (n : ℕ) (u v z : Fin n × Fin n) :
    Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  Finset.univ.filter fun t =>
    let w := t.1
    let p₂ := t.2
    ¬ Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w) ∧
    Collinear (Process.toZ z) (Process.toZ w) (Process.toZ u) ∧
    p₂ ≠ v ∧ Collinear (Process.toZ p₂) (Process.toZ w) (Process.toZ v) ∧
    p₂ ≠ w

/-- Support of a Level-1 triple `(w, p₁, p₂)`: `{p₁, p₂} ∪ {w}`. -/
def tripleSupp {n : ℕ} (t : (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  ({t.2.1, t.2.2} : Finset (Fin n × Fin n)) ∪ {t.1}

/-- Support of a Level-2 pair `(w, p₂)`: `{p₂} ∪ {w}`. -/
def pairSupp {n : ℕ} (t : (Fin n × Fin n) × (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  ({t.2} : Finset (Fin n × Fin n)) ∪ {t.1}

/-- **EXACT DETERMINISTIC 2-LEVEL PACKING CARDINALITY REDUCTION**:
    If `Disjoint S V`, `K₁` is a maximal pairwise-disjoint packing of realized Level-1 triples for
    `(u, v)` with `K₁.card ≤ M₁`, and for every `z*` in the support of `K₁`, the maximal
    pairwise-disjoint Level-2 packings `K₂ u v z*` and `K₂ v u z*` each have cardinality `≤ M₂`,
    then `|offLineFourCycleMidpoints S V u v| ≤ 3 * M₁ * (1 + 8 * M₂)`! -/
theorem card_offLineFourCycleMidpoints_le_twoLevel {n M₁ M₂ : ℕ}
    {S V : Finset (Fin n × Fin n)} (hDisj : Disjoint S V) (u v : Fin n × Fin n)
    (K₁ : Finset {t // t ∈ fourCycleTripleFinset n u v})
    (hK₁Hits : ∀ t : {t // t ∈ fourCycleTripleFinset n u v},
      ({t.1.2.1, t.1.2.2} : Finset (Fin n × Fin n)) ⊆ S → t.1.1 ∈ V →
      ∃ z ∈ K₁.biUnion (fun x => tripleSupp x.1), z ∈ tripleSupp t.1)
    (hK₁Card : K₁.card ≤ M₁)
    (K₂ : ∀ (a b z : Fin n × Fin n), Finset {t // t ∈ conePairFinset n a b z})
    (hK₂Hits : ∀ (a b z : Fin n × Fin n), z ≠ a → ¬ Collinear (Process.toZ a) (Process.toZ b) (Process.toZ z) →
      ∀ t : {t // t ∈ conePairFinset n a b z},
        t.1.2 ∈ S → t.1.1 ∈ V →
        ∃ y ∈ (K₂ a b z).biUnion (fun x => pairSupp x.1), y ∈ pairSupp t.1)
    (hK₂Card : ∀ (a b z : Fin n × Fin n),
      z ≠ a → ¬ Collinear (Process.toZ a) (Process.toZ b) (Process.toZ z) →
      (K₂ a b z).card ≤ M₂) :
    (offLineFourCycleMidpoints S V u v).card ≤ 3 * M₁ * (1 + 8 * M₂) := by
  let U₁ : Finset (Fin n × Fin n) := K₁.biUnion (fun x => tripleSupp x.1)
  have hU₁Card : U₁.card ≤ 3 * M₁ := by
    have h1 := card_biUnion_supp_le K₁ (fun x => tripleSupp x.1) 3 (fun x _ => by
      unfold tripleSupp
      have hU := Finset.card_union_le ({x.1.2.1, x.1.2.2} : Finset (Fin n × Fin n)) {x.1.1}
      have h2 := Finset.card_le_two (a := x.1.2.1) (b := x.1.2.2)
      have hS := Finset.card_singleton x.1.1
      omega)
    exact le_trans h1 (Nat.mul_le_mul_left 3 hK₁Card)
  -- For each `z ∈ U₁`, count `w ∈ W` hitting `z` as `w = z`, `p₁ = z`, or `p₂ = z`!
  let W := offLineFourCycleMidpoints S V u v
  let fiberDirect (z : Fin n × Fin n) : Finset (Fin n × Fin n) := {z}
  let fiberSide (a b z : Fin n × Fin n) : Finset (Fin n × Fin n) :=
    W.filter fun w =>
      z ≠ a ∧ ¬ Collinear (Process.toZ a) (Process.toZ b) (Process.toZ z) ∧
      Collinear (Process.toZ z) (Process.toZ w) (Process.toZ a) ∧
      ∃ p₂ ∈ S, p₂ ≠ b ∧ Collinear (Process.toZ p₂) (Process.toZ w) (Process.toZ b)
  have hSideCard : ∀ (a b z : Fin n × Fin n),
      (a = u ∧ b = v ∨ a = v ∧ b = u) → (fiberSide a b z).card ≤ 4 * M₂ := by
    intro a b z hab
    by_cases hGood : z ≠ a ∧ ¬ Collinear (Process.toZ a) (Process.toZ b) (Process.toZ z)
    · rcases hGood with ⟨hza, hNCz⟩
      let U₂ : Finset (Fin n × Fin n) := (K₂ a b z).biUnion (fun x => pairSupp x.1)
      have hU₂Card : U₂.card ≤ 2 * M₂ := by
        have h1 := card_biUnion_supp_le (K₂ a b z) (fun x => pairSupp x.1) 2 (fun x _ => by
          unfold pairSupp
          exact le_trans (Finset.card_union_le _ _) (by simp))
        exact le_trans h1 (Nat.mul_le_mul_left 2 (hK₂Card a b z hza hNCz))
      let slice (y : Fin n × Fin n) : Finset (Fin n × Fin n) :=
        (fiberSide a b z).filter fun w => w = y ∨ (y ≠ b ∧ Collinear (Process.toZ y) (Process.toZ w) (Process.toZ b))
      have hSubSlice : fiberSide a b z ⊆ U₂.biUnion slice := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwW, _, _, hCol1, p₂, hp2S, hp2b, hCol2⟩
        have hwV : w ∈ V := (Finset.mem_filter.mp hwW).1
        have hNCw_uv : ¬ Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w) :=
          (Finset.mem_filter.mp hwW).2.1
        have hNCw : ¬ Collinear (Process.toZ a) (Process.toZ b) (Process.toZ w) := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hNCw_uv
          · exact fun h => hNCw_uv (collinear_symm_12 h)
        have hp2w : p₂ ≠ w := fun h => Finset.disjoint_left.mp hDisj hp2S (h ▸ hwV)
        have htMem : (w, p₂) ∈ conePairFinset n a b z :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNCw, hCol1, hp2b, hCol2, hp2w⟩
        rcases hK₂Hits a b z hza hNCz ⟨(w, p₂), htMem⟩ hp2S hwV with ⟨y, hyU₂, hySupp⟩
        refine Finset.mem_biUnion.mpr ⟨y, hyU₂, Finset.mem_filter.mpr ⟨hw, ?_⟩⟩
        unfold pairSupp at hySupp
        rcases Finset.mem_union.mp hySupp with hP | hW
        · right; rw [Finset.mem_singleton.mp hP]; exact ⟨hp2b, hCol2⟩
        · left; exact (Finset.mem_singleton.mp hW).symm
      have hSliceLe2 : ∀ y ∈ U₂, (slice y).card ≤ 2 := by
        intro y _
        let s1 := (slice y).filter (fun w => w = y)
        let s2 := (slice y).filter (fun w => y ≠ b ∧ Collinear (Process.toZ y) (Process.toZ w) (Process.toZ b))
        have hSub : slice y ⊆ s1 ∪ s2 := fun w hw => by
          rcases (Finset.mem_filter.mp hw).2 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h2⟩)
        have hC1 : s1.card ≤ 1 := Finset.card_le_one.mpr fun w₁ h₁ w₂ h₂ => by
          rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
        have hC2 : s2.card ≤ 1 := Finset.card_le_one.mpr fun w₁ h₁ w₂ h₂ => by
          have hF1 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
          have hF2 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
          have hNCw1 : ¬ Collinear (Process.toZ a) (Process.toZ b) (Process.toZ w₁) := by
            have h0 := (Finset.mem_filter.mp hF1.1).2.1
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h0
            · exact fun h => h0 (collinear_symm_12 h)
          exact collinear_offLine_unique_inter hNCw1 hza (Finset.mem_filter.mp h₁).2.1
            hF1.2.2.2.1 hF2.2.2.2.1 (Finset.mem_filter.mp h₁).2.2 (Finset.mem_filter.mp h₂).2.2
        calc (slice y).card ≤ (s1 ∪ s2).card := Finset.card_le_card hSub
          _ ≤ s1.card + s2.card := Finset.card_union_le _ _
          _ ≤ 1 + 1 := Nat.add_le_add hC1 hC2
          _ = 2 := rfl
      calc (fiberSide a b z).card
          ≤ (U₂.biUnion slice).card := Finset.card_le_card hSubSlice
        _ ≤ ∑ y ∈ U₂, (slice y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ U₂, 2 := Finset.sum_le_sum hSliceLe2
        _ = U₂.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * M₂) * 2 := Nat.mul_le_mul_right 2 hU₂Card
        _ = 4 * M₂ := by ring
    · have hEmp : fiberSide a b z = ∅ := by
        ext w; simp only [fiberSide, Finset.mem_filter, Finset.notMem_empty, iff_false]
        intro h; exact hGood ⟨h.2.1, h.2.2.1⟩
      rw [hEmp, Finset.card_empty]; exact Nat.zero_le _
  have hCover : W ⊆ U₁.biUnion (fun z => fiberDirect z ∪ fiberSide u v z ∪ fiberSide v u z) := by
    intro w hwW
    rcases Finset.mem_filter.mp hwW with ⟨hwV, hNC, ⟨p₁, hp1S, hp1u, hC1⟩, ⟨p₂, hp2S, hp2v, hC2⟩⟩
    have hp1w : p₁ ≠ w := fun h => Finset.disjoint_left.mp hDisj hp1S (h ▸ hwV)
    have hp2w : p₂ ≠ w := fun h => Finset.disjoint_left.mp hDisj hp2S (h ▸ hwV)
    have hp12 : p₁ ≠ p₂ := p1_ne_p2_of_offLine hNC hp1w hC1 hC2
    have htMem : (w, p₁, p₂) ∈ fourCycleTripleFinset n u v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNC, hp1u, hC1, hp2v, hC2, hp1w, hp2w, hp12⟩
    have hPlSub : ({p₁, p₂} : Finset (Fin n × Fin n)) ⊆ S := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hp1S
      · rw [Finset.mem_singleton.mp hx2]; exact hp2S
    rcases hK₁Hits ⟨(w, p₁, p₂), htMem⟩ hPlSub hwV with ⟨z, hzU₁, hzSupp⟩
    refine Finset.mem_biUnion.mpr ⟨z, hzU₁, ?_⟩
    unfold tripleSupp at hzSupp
    rcases Finset.mem_union.mp hzSupp with hPl | hW
    · rcases Finset.mem_insert.mp hPl with rfl | hz2
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_filter.mpr ⟨hwW, hp1u, not_collinear_witness_of_offLine hNC hp1u hC1,
          hC1, p₂, hp2S, hp2v, hC2⟩
      · rw [Finset.mem_singleton.mp hz2]
        refine Finset.mem_union_right _ ?_
        have hNCvu : ¬ Collinear (Process.toZ v) (Process.toZ u) (Process.toZ w) :=
          fun h => hNC (collinear_symm_12 h)
        exact Finset.mem_filter.mpr ⟨hwW, hp2v, not_collinear_witness_of_offLine hNCvu hp2v hC2,
          hC2, p₁, hp1S, hp1u, hC1⟩
    · rw [Finset.mem_singleton.mp hW]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self w))
  calc W.card
      ≤ (U₁.biUnion (fun z => fiberDirect z ∪ fiberSide u v z ∪ fiberSide v u z)).card :=
        Finset.card_le_card hCover
    _ ≤ ∑ z ∈ U₁, (fiberDirect z ∪ fiberSide u v z ∪ fiberSide v u z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ U₁, (1 + 8 * M₂) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have h1 : (fiberDirect z).card = 1 := Finset.card_singleton z
        have h2 : (fiberSide u v z).card ≤ 4 * M₂ := hSideCard u v z (Or.inl ⟨rfl, rfl⟩)
        have h3 : (fiberSide v u z).card ≤ 4 * M₂ := hSideCard v u z (Or.inr ⟨rfl, rfl⟩)
        have hU : (fiberDirect z ∪ fiberSide u v z ∪ fiberSide v u z).card ≤
            (fiberDirect z).card + (fiberSide u v z).card + (fiberSide v u z).card :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        omega
    _ = U₁.card * (1 + 8 * M₂) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (3 * M₁) * (1 + 8 * M₂) := Nat.mul_le_mul_right _ hU₁Card

/-! ### 2. Sharp Placed-Vertex Weight Cancellation (`extPStep`, `sum_extPStep_mul_exp_neg_hlo_le`) -/

/-- Sharp Band-2 drift exponent bound directly from `ScheduleBase.C3_mul_Vmax_sq_mul_eta1_le`
    and `Vmax ≥ 86`: `20 * C0 * uMax * eta1 * certMass ≤ (1 / 100000) * certEps0`! -/
theorem certScheduleBaseActual_band2_budget_sharp :
    20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax *
      certScheduleBaseActual.eta1 * certMass ≤ (1 / 100000 : ℝ) * certEps0 := by
  let p := certScheduleBaseActual
  have h1 := p.C3_mul_Vmax_sq_mul_eta1_le
  have h2 : 20 * p.C0 * p.uMax * p.T ≤ p.C3 := p.C3_ge_prod
  have hV : (86 : ℝ) ≤ (p.Vmax : ℝ) := by exact_mod_cast p.Vmax_ge_86
  have hVSq : (7396 : ℝ) ≤ (p.Vmax : ℝ) ^ 2 := by nlinarith
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hC3Pos : 0 < p.C3 := p.C3_pos
  have hProd : (20 * p.C0 * p.uMax * p.T) * (7396 * p.eta1) ≤ p.C3 * (p.Vmax : ℝ) ^ 2 * p.eta1 := by
    have hA : (20 * p.C0 * p.uMax * p.T) * (7396 * p.eta1) ≤ p.C3 * (7396 * p.eta1) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have hB : p.C3 * (7396 * p.eta1) ≤ p.C3 * ((p.Vmax : ℝ) ^ 2 * p.eta1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hVSq hEtaPos.le) hC3Pos.le
    linarith
  have hT : p.T = certMass := certScheduleBaseActual_T
  have hEps : p.eps0 = certEps0 := certScheduleBaseActual_eps0
  rw [hEps] at h1
  rw [hT] at hProd
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  nlinarith

/-- Deterministic step-`j` placement-probability upper bound `extPStep j z` that cancels
    `concreteQSlHatGen j c` identically when multiplied by `exp(-∑_{i < j} h_lo i z)`! -/
noncomputable def extPStep {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 c_cell : ℝ) (j : ℕ) (z : Fin n × Fin n) : ℝ :=
  if h : ∃ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
      z ∈ paperRefinedCellPts hn R0 M_dir c then
    (4 / (3 * c_cell)) /
      (((n : ℝ) ^ 2) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j (Classical.choose h))
  else 0

lemma extPStep_nonneg {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 c_cell : ℝ} (hcCell : 0 < c_cell) (j : ℕ) (z : Fin n × Fin n) :
    0 ≤ extPStep hn R0 M_dir RB2 C0 uMax eta1 c_cell j z := by
  unfold extPStep
  split_ifs with h
  · have hQPos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j (Classical.choose h) := Real.exp_pos _
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  · exact le_rfl

/-- **DETERMINISTIC DISCHARGE OF `p_step` ON `¬ ruleGloCore`**:
    Whenever `¬ ruleGloCore` and `|cellPts c| * ∏ β_d ≥ c_cell * n²` on all active cells `c ∈ A_cur j`,
    the single-site placement probability at step `j` is bounded by `extPStep j z`! -/
theorem not_ruleGloCore_implies_sitePlaceProb_le_extPStep
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    {c_cell : ℝ} (hcCell : 0 < c_cell)
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (hkN : k.1 < Nat.floor (certMass * (n : ℝ)))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hNotCore : ¬ ruleGloCore hn R0 M_dir RB2 C0 uMax eta1 k pref)
    (hCellBetaLo : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k.1,
      c_cell * ((n : ℝ) ^ 2) ≤
        ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) *
        ∏ d : PaperBand1DirIdx R0,
          band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            (certStageOfStep n) M_dir n k.1 d.1 (c.band1Band d))
    (z : Fin n × Fin n) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := pref (Fin.last k.1)
    (∑ c ∈ spec.A_cur k.1,
      if z ∈ st.openSet ∩ spec.cellPts c then
        spec.pCell k.1 c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
      else 0) ≤ extPStep hn R0 M_dir RB2 C0 uMax eta1 c_cell k.1 z := by
  intro spec st
  have hNotMacro : ¬ ruleGloMacroOpenTrack hn R0 M_dir RB2 C0 uMax eta1 k pref :=
    fun h => hNotCore (Or.inl h)
  have hTolQ : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hEx : ∃ c ∈ spec.A_cur k.1, z ∈ paperRefinedCellPts hn R0 M_dir c
  · let c₀ := Classical.choose hEx
    have hc₀Act : c₀ ∈ spec.A_cur k.1 := (Classical.choose_spec hEx).1
    have hzC₀ : z ∈ paperRefinedCellPts hn R0 M_dir c₀ := (Classical.choose_spec hEx).2
    have hOnly : ∀ c ∈ spec.A_cur k.1, c ≠ c₀ →
        (if z ∈ st.openSet ∩ spec.cellPts c then
          spec.pCell k.1 c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
         else 0) = 0 := by
      intro c _ hne
      have hNotIn : z ∉ st.openSet ∩ spec.cellPts c := by
        intro hzIn
        have hzC : z ∈ paperRefinedCellPts hn R0 M_dir c := (Finset.mem_inter.mp hzIn).2
        exact Finset.disjoint_left.mp (paperRefinedCellPts_disjoint hn R0 M_dir hne) hzC hzC₀
      rw [if_neg hNotIn]
    rw [Finset.sum_eq_single_of_mem c₀ hc₀Act hOnly]
    have hExtEq : extPStep hn R0 M_dir RB2 C0 uMax eta1 c_cell k.1 z =
        (4 / (3 * c_cell)) /
          (((n : ℝ) ^ 2) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₀) := by
      unfold extPStep; exact dif_pos hEx
    rw [hExtEq]
    by_cases hzIn : z ∈ st.openSet ∩ spec.cellPts c₀
    · rw [if_pos hzIn]
      have hpLe1 : spec.pCell k.1 c₀ ≤ 1 := by
        calc spec.pCell k.1 c₀
            ≤ ∑ c ∈ spec.A_cur k.1, spec.pCell k.1 c :=
              Finset.single_le_sum (fun c hc => spec.hp0 k.1 c hc) hc₀Act
          _ = 1 := spec.hpSum k.1
      have hMacro : |((st.openSet ∩ spec.cellPts c₀).card : ℝ) -
          concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c₀| ≤
          certGloCoreRelTol * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c₀ := by
        by_contra hGt; push Not at hGt; exact hNotMacro ⟨hkN, c₀, hc₀Act, hGt⟩
      have hQRefEq : concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c₀ =
          (((paperRefinedCellPts hn R0 M_dir c₀).card : ℝ) *
            ∏ d : PaperBand1DirIdx R0,
              band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                (certStageOfStep n) M_dir n k.1 d.1 (c₀.band1Band d)) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₀ := by
        unfold concreteQRef concreteQRefGen concreteQHatGen; ring
      have hCB := hCellBetaLo c₀ hc₀Act
      have hQSlPos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₀ := Real.exp_pos _
      generalize concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c₀ = qRef at hMacro hQRefEq
      generalize concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₀ = qSl at hQRefEq hQSlPos ⊢
      generalize ((paperRefinedCellPts hn R0 M_dir c₀).card : ℝ) *
          ∏ d : PaperBand1DirIdx R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k.1 d.1 (c₀.band1Band d) = cb at hQRefEq hCB
      have hQRefGe : c_cell * ((n : ℝ) ^ 2) * qSl ≤ qRef := by
        rw [hQRefEq]; exact mul_le_mul_of_nonneg_right hCB hQSlPos.le
      have hQRefPos : 0 < qRef := lt_of_lt_of_le (by positivity) hQRefGe
      have hOpenGe : (3 / 4 : ℝ) * (c_cell * ((n : ℝ) ^ 2) * qSl) ≤
          ((st.openSet ∩ spec.cellPts c₀).card : ℝ) := by
        have h1 := (abs_le.mp hMacro).1
        nlinarith
      have hOpenPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c₀).card : ℝ) :=
        lt_of_lt_of_le (by positivity) hOpenGe
      calc spec.pCell k.1 c₀ / ((st.openSet ∩ spec.cellPts c₀).card : ℝ)
          ≤ 1 / ((st.openSet ∩ spec.cellPts c₀).card : ℝ) :=
            div_le_div_of_nonneg_right hpLe1 hOpenPos.le
        _ ≤ 1 / ((3 / 4 : ℝ) * (c_cell * ((n : ℝ) ^ 2) * qSl)) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) hOpenGe
        _ = (4 / (3 * c_cell)) / (((n : ℝ) ^ 2) * qSl) := by
            field_simp [hcCell.ne', hnPos.ne', hQSlPos.ne']
    · rw [if_neg hzIn]
      have hQSlPos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₀ := Real.exp_pos _
      positivity
  · have hSum0 : (∑ c ∈ spec.A_cur k.1,
        if z ∈ st.openSet ∩ spec.cellPts c then
          spec.pCell k.1 c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      have hNotIn : z ∉ st.openSet ∩ spec.cellPts c := fun hz => hEx ⟨c, hc, (Finset.mem_inter.mp hz).2⟩
      rw [if_neg hNotIn]
    rw [hSum0]; exact extPStep_nonneg hn R0 M_dir RB2 hcCell k.1 z

/-- **EXACT PLACED-VERTEX WEIGHT CANCELLATION (`sum_extPStep_mul_exp_neg_hlo_le`)**:
    Cancels `concreteQSlHatGen j c` identically in EVERY active step `j < k` (`k ≤ N`), proving:
    ```
      ∑_{j < k} extPStep j z * exp(-∑_{i < j} h_lo i z)
        ≤ ((8 / c_cell) * n^{20 * C0 * uMax * eta1 * certMass}) / n!
    ``` -/
theorem sum_extPStep_mul_exp_neg_hlo_le
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 c_cell E_b3 : ℝ}
    (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (hEta : 0 ≤ eta1)
    (hcCell : 0 < c_cell) (hExpEB3 : Real.exp E_b3 ≤ 3)
    (h_lo : ℕ → (Fin n × Fin n) → ℝ)
    (hCancel : ∀ (j : ℕ) (_hj : j < Nat.floor (certMass * (n : ℝ)))
      (c : PaperRefinedCell R0),
      c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j →
      ∀ z ∈ paperRefinedCellPts hn R0 M_dir c,
        Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)) ≤
          Real.exp E_b3 *
            Real.exp (20 * C0 * uMax * eta1 * ((j : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c)
    {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ))) (z : Fin n × Fin n) :
    (∑ j ∈ Finset.range k,
      extPStep hn R0 M_dir RB2 C0 uMax eta1 c_cell j z *
        Real.exp (-(∑ i ∈ Finset.range j, h_lo i z))) ≤
      ((8 / c_cell) * ((n : ℝ) ^ (20 * C0 * uMax * eta1 * certMass))) / (n : ℝ) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hMassNN : 0 ≤ certMass := by unfold certMass; norm_num
  have hMassLe2 : certMass ≤ 2 := by unfold certMass; norm_num
  have hNLe : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ certMass * (n : ℝ) :=
    Nat.floor_le (mul_nonneg hMassNN hnPos.le)
  have hkLe : (k : ℝ) ≤ 2 * (n : ℝ) := by
    have hk1 : (k : ℝ) ≤ (Nat.floor (certMass * (n : ℝ)) : ℝ) := Nat.cast_le.mpr hkN
    nlinarith
  have hTerm : ∀ j ∈ Finset.range k,
      extPStep hn R0 M_dir RB2 C0 uMax eta1 c_cell j z *
        Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)) ≤
      ((4 / c_cell) * ((n : ℝ) ^ (20 * C0 * uMax * eta1 * certMass))) / ((n : ℝ) ^ 2) := by
    intro j hj
    have hjN : j < Nat.floor (certMass * (n : ℝ)) := lt_of_lt_of_le (Finset.mem_range.mp hj) hkN
    unfold extPStep
    split_ifs with hEx
    · let c := Classical.choose hEx
      have hcAct : c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j :=
        (Classical.choose_spec hEx).1
      have hzC : z ∈ paperRefinedCellPts hn R0 M_dir c := (Classical.choose_spec hEx).2
      have hCanc := hCancel j hjN c hcAct z hzC
      have hQPos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c := Real.exp_pos _
      have hjDiv : (j : ℝ) / (n : ℝ) ≤ certMass := by
        rw [div_le_iff₀ hnPos]
        exact le_trans (Nat.cast_le.mpr hjN.le) hNLe
      have hExpB2 : Real.exp (20 * C0 * uMax * eta1 * ((j : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) ≤
          (n : ℝ) ^ (20 * C0 * uMax * eta1 * certMass) := by
        rw [Real.rpow_def_of_pos hnPos, mul_comm (Real.log (n : ℝ))]
        apply Real.exp_le_exp.mpr
        have h1 : 20 * C0 * uMax * eta1 * ((j : ℝ) / (n : ℝ)) ≤ 20 * C0 * uMax * eta1 * certMass :=
          mul_le_mul_of_nonneg_left hjDiv (by positivity)
        exact mul_le_mul_of_nonneg_right h1 hLogNN
      generalize concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c = qSl at hCanc hQPos ⊢
      have hMul := mul_le_mul_of_nonneg_left hCanc
        (by positivity : 0 ≤ (4 / (3 * c_cell)) / (((n : ℝ) ^ 2) * qSl))
      have hSimp : ((4 / (3 * c_cell)) / (((n : ℝ) ^ 2) * qSl)) *
            (Real.exp E_b3 * Real.exp (20 * C0 * uMax * eta1 * ((j : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) * qSl) =
          ((4 * Real.exp E_b3) / (3 * c_cell)) *
            Real.exp (20 * C0 * uMax * eta1 * ((j : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) / ((n : ℝ) ^ 2) := by
        field_simp [hcCell.ne', hnPos.ne', hQPos.ne']
      rw [hSimp] at hMul
      have hC4 : (4 * Real.exp E_b3) / (3 * c_cell) ≤ 4 / c_cell := by
        have h1 : (4 * Real.exp E_b3) / (3 * c_cell) ≤ (4 * 3) / (3 * c_cell) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have h2 : (4 * 3 : ℝ) / (3 * c_cell) = 4 / c_cell := by field_simp [hcCell.ne']
        linarith
      have hNum : ((4 * Real.exp E_b3) / (3 * c_cell)) *
            Real.exp (20 * C0 * uMax * eta1 * ((j : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) ≤
          (4 / c_cell) * ((n : ℝ) ^ (20 * C0 * uMax * eta1 * certMass)) :=
        mul_le_mul hC4 hExpB2 (Real.exp_pos _).le (by positivity)
      exact le_trans hMul (div_le_div_of_nonneg_right hNum (sq_nonneg _))
    · rw [zero_mul]; positivity
  calc (∑ j ∈ Finset.range k, _)
      ≤ ∑ _j ∈ Finset.range k,
          (((4 / c_cell) * ((n : ℝ) ^ (20 * C0 * uMax * eta1 * certMass))) / ((n : ℝ) ^ 2)) :=
        Finset.sum_le_sum hTerm
    _ = (k : ℝ) * (((4 / c_cell) * ((n : ℝ) ^ (20 * C0 * uMax * eta1 * certMass))) / ((n : ℝ) ^ 2)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * (n : ℝ)) * (((4 / c_cell) * ((n : ℝ) ^ (20 * C0 * uMax * eta1 * certMass))) / ((n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hkLe (by positivity)
    _ = ((8 / c_cell) * ((n : ℝ) ^ (20 * C0 * uMax * eta1 * certMass))) / (n : ℝ) := by
        field_simp [hnPos.ne']; ring

/-! ### 3. Asymptotic Ratio Calibration & Super-Polynomial 4-Cycle / 3-Star First-Failure Tails -/

/-- **ASYMPTOTIC CALIBRATION FOR 2-LEVEL 4-CYCLE PACKING**:
    For any `c_cell > 0`, for all large `n`, setting `M₁ = M₂ = ⌊n^{0.007 * certEps0}⌋`,
    `K = Nat.clog 2 (2 * n)`, `C_pl = (8 / c_cell) * n^{(1/100000) * certEps0}`, and
    `h_site_max = certAlphaDiscDerivMax * (ln n / n)`:
    1. `s_ext(n) < M₁`,
    2. Level-1 ratio `W₁ / (M₁ - s_ext(n)) ≤ 1 / 4`,
    3. Level-2 ratio `W₂ / (M₂ - s_ext(n)) ≤ 1 / 4`,
    4. Combined deterministic bound `3 * M₁ * (1 + 8 * M₂) ≤ n^{0.021 * certEps0}`,
    5. Site-hazard cap `(2 * s_ext(n)) * (3 * s_ext(n)) * h_site_max ≤ 1`! -/
theorem exists_N_ext_fourCycle_calibrated {c_cell : ℝ} (hcCell : 0 < c_cell) :
    ∃ N_cal : ℕ, 3 ≤ N_cal ∧ ∀ n ≥ N_cal,
      let s := extMomentOrder n
      let M_lv : ℝ := (n : ℝ) ^ ((7 / 1000 : ℝ) * certEps0)
      let K : ℕ := Nat.log 2 (2 * n) + 1
      let C_pl : ℝ := (8 / c_cell) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0))
      let W₁ : ℝ := 1000 * C_pl ^ 2 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ)
      let W₂ : ℝ := 2 * Real.sqrt 2 * C_pl * (tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 8)
      let h_site_max : ℝ := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))
      2 * n ≤ 2 ^ K ∧
      (s : ℝ) < M_lv ∧
      W₁ / (M_lv - (s : ℝ)) ≤ 1 / 4 ∧
      W₂ / (M_lv - (s : ℝ)) ≤ 1 / 4 ∧
      3 * M_lv * (1 + 8 * M_lv) ≤ (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) ∧
      (((s * 2 : ℕ) : ℝ) * (((s * 3 : ℕ) : ℝ) * h_site_max)) ≤ 1 := by
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  -- Exponent `γ := (1 / 1000) * certEps0 > 0`:
  -- `tauMax(4n²) ≤ (4n²)^γ ≤ 4 * n^{2γ}`, `K ≤ C_K * n^γ`, `s ≤ C_s * n^γ`, `C_pl² = O(n^{0.02 γ})`!
  -- So `W₁ = O(n^{4.02 γ})`, `W₂ = O(n^{3.01 γ})`, while `M_lv = n^{7 γ}` ⇒ ratio `O(n^{-2.98 γ}) ≤ 1/4`!
  let γ : ℝ := (1 / 1000 : ℝ) * certEps0
  have hγPos : 0 < γ := by dsimp only [γ]; positivity
  have hγLe : γ ≤ 1 / 1000 := by dsimp only [γ]; unfold certEps0; norm_num
  obtain ⟨N_tau, hN_tau⟩ := exists_N_tauMax_le_rpow hγPos
  let C_log : ℝ := (2 / γ)
  have hClogPos : 0 < C_log := by dsimp only [C_log]; positivity
  let C_s : ℝ := (4 / γ) ^ 2 + 2
  have hCsPos : 0 < C_s := by dsimp only [C_s]; positivity
  let C_K : ℝ := 2 * (4 / γ) + 4
  have hCKPos : 0 < C_K := by dsimp only [C_K]; positivity
  let A_big : ℝ :=
    max (2 * C_s)
      (max (8 * (1000 * ((8 / c_cell) ^ 2) * (C_K ^ 2) * 4))
        (max (8 * (2 * 2 * (8 / c_cell) * 4 * (4 * C_log + 8)))
          (max 30 (6 * (C_s ^ 2) * certAlphaDiscDerivMax * C_log))))
  have hABigPos : 0 < A_big := by
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 30) ?_
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  let N_pow : ℕ := Nat.ceil ((A_big + 1) ^ (1 / γ)) + 1
  refine ⟨max 3 (max N_tau N_pow), le_max_left _ _, fun n hnGe => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hnGe
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hPowBig : A_big ≤ (n : ℝ) ^ γ := by
    have h1 : Nat.ceil ((A_big + 1) ^ (1 / γ)) ≤ n := by
      have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)
      dsimp only [N_pow] at this; omega
    have hBase : (A_big + 1) ^ (1 / γ) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    calc A_big ≤ A_big + 1 := by linarith
      _ = ((A_big + 1) ^ (1 / γ)) ^ γ := by
            rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hγPos.ne', Real.rpow_one]
      _ ≤ (n : ℝ) ^ γ := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hBase hγPos.le
  have hLogHalf : Real.log (n : ℝ) ≤ C_log * ((n : ℝ) ^ (γ / 2)) := by
    have h1 : Real.log ((n : ℝ) ^ (γ / 2)) ≤ (n : ℝ) ^ (γ / 2) :=
      le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnPos _)) (by linarith)
    rw [Real.log_rpow hnPos] at h1
    have hMul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / γ)
    have hSimp : (2 / γ) * ((γ / 2) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by field_simp [hγPos.ne']
    dsimp only [C_log]; linarith
  have hLogQuarter : Real.log (n : ℝ) ≤ (4 / γ) * ((n : ℝ) ^ (γ / 4)) := by
    have h1 : Real.log ((n : ℝ) ^ (γ / 4)) ≤ (n : ℝ) ^ (γ / 4) :=
      le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnPos _)) (by linarith)
    rw [Real.log_rpow hnPos] at h1
    have hMul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 / γ)
    have hSimp : (4 / γ) * ((γ / 4) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by field_simp [hγPos.ne']
    linarith
  have hSLe : (extMomentOrder n : ℝ) ≤ C_s * ((n : ℝ) ^ (γ / 2)) := by
    unfold extMomentOrder
    have hSq : (Real.log (n : ℝ)) ^ 2 ≤ ((4 / γ) ^ 2) * ((n : ℝ) ^ (γ / 2)) := by
      have h1 := pow_le_pow_left₀ hLogNN hLogQuarter 2
      have h2 : ((n : ℝ) ^ (γ / 4)) ^ 2 = (n : ℝ) ^ (γ / 2) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (γ / 4)) 2, ← Real.rpow_mul hnPos.le]; congr 1; ring
      rw [mul_pow, h2] at h1; exact h1
    have hCeil : (Nat.ceil ((Real.log (n : ℝ)) ^ 2) : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (sq_nonneg _)).le
    have hN1 : (1 : ℝ) ≤ (n : ℝ) ^ (γ / 2) := Real.one_le_rpow hn1 (by positivity)
    dsimp only [C_s]; push_cast; nlinarith
  have hKLe : ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) ≤ C_K * ((n : ℝ) ^ (γ / 2)) := by
    have h2Pow : (2 : ℝ) ^ (Nat.log 2 (2 * n)) ≤ (2 * n : ℕ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * n ≠ 0)
    have hLog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hE : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hSq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) hE
      rwa [Real.log_exp] at this
    have hLogNat : ((Nat.log 2 (2 * n) : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((2 * n : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (2 * n))) h2Pow
      rwa [Real.log_pow] at h1
    have hLog2n : Real.log ((2 * n : ℕ) : ℝ) ≤ Real.log (n : ℝ) + 1 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hnPos.ne']
      have hL21 : Real.log 2 ≤ 1 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
      linarith
    have hNatLe : ((Nat.log 2 (2 * n) : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) + 2 := by nlinarith
    have hN1 : (1 : ℝ) ≤ (n : ℝ) ^ (γ / 2) := Real.one_le_rpow hn1 (by positivity)
    have hN2 : (n : ℝ) ^ (γ / 4) ≤ (n : ℝ) ^ (γ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    dsimp only [C_K]; push_cast
    have hQ : Real.log (n : ℝ) ≤ (4 / γ) * ((n : ℝ) ^ (γ / 2)) :=
      le_trans hLogQuarter (mul_le_mul_of_nonneg_left hN2 (by positivity))
    nlinarith
  have hTauLe : (tauMax (4 * n ^ 2) : ℝ) ≤ 4 * ((n : ℝ) ^ (2 * γ)) := by
    have h4nGe : N_tau ≤ 4 * n ^ 2 := by
      have h1 : N_tau ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)
      nlinarith
    have hT := hN_tau.2 (4 * n ^ 2) h4nGe
    have hCast : ((4 * n ^ 2 : ℕ) : ℝ) ^ γ = (4 : ℝ) ^ γ * ((n : ℝ) ^ (2 * γ)) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          Real.mul_rpow (by norm_num) (sq_nonneg _),
          ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hnPos.le]
      push_cast; rfl
    have h4γ : (4 : ℝ) ^ γ ≤ 4 := by
      calc (4 : ℝ) ^ γ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := Real.rpow_one 4
    rw [hCast] at hT
    exact le_trans hT (mul_le_mul_of_nonneg_right h4γ (Real.rpow_nonneg hnPos.le _))
  -- Now discharge all 6 goals!
  have h2nLe : 2 * n ≤ 2 ^ (Nat.log 2 (2 * n) + 1) :=
    (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (2 * n)).le
  have hMlvEq : (n : ℝ) ^ ((7 / 1000 : ℝ) * certEps0) = (n : ℝ) ^ (7 * γ) := by
    congr 1; dsimp only [γ]; ring
  have hSltHalfM : (extMomentOrder n : ℝ) ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ (7 * γ)) := by
    have hA1 : 2 * C_s ≤ A_big := le_max_left _ _
    have hCsPow : 2 * C_s ≤ (n : ℝ) ^ γ := le_trans hA1 hPowBig
    have hExp : (n : ℝ) ^ γ * (n : ℝ) ^ (γ / 2) ≤ (n : ℝ) ^ (7 * γ) := by
      rw [← Real.rpow_add hnPos]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h1 : 2 * (extMomentOrder n : ℝ) ≤ (2 * C_s) * ((n : ℝ) ^ (γ / 2)) := by linarith
    have h2 : (2 * C_s) * ((n : ℝ) ^ (γ / 2)) ≤ (n : ℝ) ^ γ * (n : ℝ) ^ (γ / 2) :=
      mul_le_mul_of_nonneg_right hCsPow (Real.rpow_nonneg hnPos.le _)
    linarith
  have hMsubS : (1 / 2 : ℝ) * ((n : ℝ) ^ (7 * γ)) ≤ (n : ℝ) ^ (7 * γ) - (extMomentOrder n : ℝ) := by
    linarith
  have hMsubSPos : 0 < (n : ℝ) ^ (7 * γ) - (extMomentOrder n : ℝ) :=
    lt_of_lt_of_le (by positivity) hMsubS
  have hSltM : (extMomentOrder n : ℝ) < (n : ℝ) ^ ((7 / 1000 : ℝ) * certEps0) := by
    rw [hMlvEq]; linarith
  refine ⟨h2nLe, hSltM, ?_, ?_, ?_, ?_⟩
  · -- Goal 3: `W₁ / (M_lv - s) ≤ 1 / 4`
    rw [hMlvEq, div_le_div_iff₀ hMsubSPos (by norm_num : (0 : ℝ) < 4)]
    have hCplSq : ((8 / c_cell) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0))) ^ 2 ≤
        ((8 / c_cell) ^ 2) * ((n : ℝ) ^ γ) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) 2,
          ← Real.rpow_mul hnPos.le]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp only [γ]; linarith)
    have hKSq : ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) ^ 2 ≤ (C_K ^ 2) * ((n : ℝ) ^ γ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hKLe 2
      have h2 : ((n : ℝ) ^ (γ / 2)) ^ 2 = (n : ℝ) ^ γ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnPos.le]; congr 1; ring
      rw [mul_pow, h2] at h1; exact h1
    have hW1 : 1000 * ((8 / c_cell) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0))) ^ 2 *
          ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ) ≤
        (1000 * ((8 / c_cell) ^ 2) * (C_K ^ 2) * 4) * ((n : ℝ) ^ (4 * γ)) := by
      have h1 := mul_le_mul hCplSq hKSq (sq_nonneg _) (by positivity)
      have h2 := mul_le_mul h1 hTauLe (Nat.cast_nonneg _) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1000)
      have hPow : (n : ℝ) ^ γ * (n : ℝ) ^ γ * (n : ℝ) ^ (2 * γ) = (n : ℝ) ^ (4 * γ) := by
        rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
      calc _ ≤ 1000 * ((((8 / c_cell) ^ 2) * ((n : ℝ) ^ γ)) * ((C_K ^ 2) * ((n : ℝ) ^ γ)) *
                (4 * ((n : ℝ) ^ (2 * γ)))) := by linarith only [h3]
        _ = (1000 * ((8 / c_cell) ^ 2) * (C_K ^ 2) * 4) * ((n : ℝ) ^ γ * (n : ℝ) ^ γ * (n : ℝ) ^ (2 * γ)) := by ring
        _ = _ := by rw [hPow]
    have hA2 : 8 * (1000 * ((8 / c_cell) ^ 2) * (C_K ^ 2) * 4) ≤ A_big :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hA2Pow : 8 * (1000 * ((8 / c_cell) ^ 2) * (C_K ^ 2) * 4) ≤ (n : ℝ) ^ γ := le_trans hA2 hPowBig
    have h8W1 : 8 * (1000 * ((8 / c_cell) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0))) ^ 2 *
          ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ)) ≤ (n : ℝ) ^ (7 * γ) := by
      calc _ ≤ (8 * (1000 * ((8 / c_cell) ^ 2) * (C_K ^ 2) * 4)) * ((n : ℝ) ^ (4 * γ)) := by linarith only [hW1]
        _ ≤ ((n : ℝ) ^ γ) * ((n : ℝ) ^ (4 * γ)) := mul_le_mul_of_nonneg_right hA2Pow (by positivity)
        _ = (n : ℝ) ^ (5 * γ) := by rw [← Real.rpow_add hnPos]; congr 1; ring
        _ ≤ (n : ℝ) ^ (7 * γ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hγPos])
    linarith only [h8W1, hMsubS]
  · -- Goal 4: `W₂ / (M_lv - s) ≤ 1 / 4`
    rw [hMlvEq, div_le_div_iff₀ hMsubSPos (by norm_num : (0 : ℝ) < 4)]
    have hSqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hCpl : (8 / c_cell) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) ≤ (8 / c_cell) * ((n : ℝ) ^ γ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp only [γ]; linarith only [hEpsPos])) (by positivity)
    have hLog8 : 4 * Real.log (n : ℝ) + 8 ≤ (4 * C_log + 8) * ((n : ℝ) ^ (γ / 2)) := by
      have hN1 : (1 : ℝ) ≤ (n : ℝ) ^ (γ / 2) := Real.one_le_rpow hn1 (by positivity)
      linarith only [hLogHalf, hN1]
    have hW2 : 2 * Real.sqrt 2 * ((8 / c_cell) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0))) *
          (tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 8) ≤
        (2 * 2 * (8 / c_cell) * 4 * (4 * C_log + 8)) * ((n : ℝ) ^ (4 * γ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hSqrt2 (by norm_num : (0 : ℝ) ≤ 2)) hCpl (by positivity) (by norm_num)
      have h2 := mul_le_mul h1 hTauLe (Nat.cast_nonneg _) (by positivity)
      have h3 := mul_le_mul h2 hLog8 (by positivity) (by positivity)
      have hPow : (n : ℝ) ^ γ * (n : ℝ) ^ (2 * γ) * (n : ℝ) ^ (γ / 2) ≤ (n : ℝ) ^ (4 * γ) := by
        rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hγPos])
      calc _ ≤ (2 * 2 * (8 / c_cell) * 4 * (4 * C_log + 8)) * ((n : ℝ) ^ γ * (n : ℝ) ^ (2 * γ) * (n : ℝ) ^ (γ / 2)) := by linarith only [h3]
        _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)
    have hA3 : 8 * (2 * 2 * (8 / c_cell) * 4 * (4 * C_log + 8)) ≤ A_big :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hA3Pow : 8 * (2 * 2 * (8 / c_cell) * 4 * (4 * C_log + 8)) ≤ (n : ℝ) ^ γ := le_trans hA3 hPowBig
    have h8W2 : 8 * (2 * Real.sqrt 2 * ((8 / c_cell) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0))) *
          (tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 8)) ≤ (n : ℝ) ^ (7 * γ) := by
      calc _ ≤ (8 * (2 * 2 * (8 / c_cell) * 4 * (4 * C_log + 8))) * ((n : ℝ) ^ (4 * γ)) := by linarith only [hW2]
        _ ≤ ((n : ℝ) ^ γ) * ((n : ℝ) ^ (4 * γ)) := mul_le_mul_of_nonneg_right hA3Pow (by positivity)
        _ = (n : ℝ) ^ (5 * γ) := by rw [← Real.rpow_add hnPos]; congr 1; ring
        _ ≤ (n : ℝ) ^ (7 * γ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hγPos])
    linarith only [h8W2, hMsubS]
  · -- Goal 5: `3 * M_lv * (1 + 8 * M_lv) ≤ n^{0.021 * certEps0}`
    have h21 : (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) = (n : ℝ) ^ (21 * γ) := by
      congr 1; dsimp only [γ]; ring
    rw [hMlvEq, h21]
    have hM1 : (1 : ℝ) ≤ (n : ℝ) ^ (7 * γ) := Real.one_le_rpow hn1 (by positivity)
    have h30 : (30 : ℝ) ≤ (n : ℝ) ^ γ :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) hPowBig
    calc 3 * ((n : ℝ) ^ (7 * γ)) * (1 + 8 * ((n : ℝ) ^ (7 * γ)))
        ≤ 30 * (((n : ℝ) ^ (7 * γ)) * ((n : ℝ) ^ (7 * γ))) := by nlinarith only [hM1]
      _ ≤ ((n : ℝ) ^ γ) * (((n : ℝ) ^ (7 * γ)) * ((n : ℝ) ^ (7 * γ))) :=
          mul_le_mul_of_nonneg_right h30 (by positivity)
      _ = (n : ℝ) ^ (15 * γ) := by
          rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (21 * γ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · -- Goal 6: `(2*s) * (3*s) * h_site_max ≤ 1`
    have hSqS : ((extMomentOrder n : ℝ) ^ 2) ≤ (C_s ^ 2) * ((n : ℝ) ^ γ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hSLe 2
      have h2 : ((n : ℝ) ^ (γ / 2)) ^ 2 = (n : ℝ) ^ γ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnPos.le]; congr 1; ring
      rw [mul_pow, h2] at h1; exact h1
    have hA4 : 6 * (C_s ^ 2) * certAlphaDiscDerivMax * C_log ≤ (n : ℝ) ^ γ :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) hPowBig
    have hDerivPos : (0 : ℝ) < certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; norm_num
    have hLHS : (((extMomentOrder n * 2 : ℕ) : ℝ) *
          (((extMomentOrder n * 3 : ℕ) : ℝ) * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))))) =
        (6 * certAlphaDiscDerivMax) * (((extMomentOrder n : ℝ) ^ 2) * Real.log (n : ℝ)) / (n : ℝ) := by
      push_cast; ring
    rw [hLHS, div_le_one hnPos]
    have hProd : ((extMomentOrder n : ℝ) ^ 2) * Real.log (n : ℝ) ≤
        ((C_s ^ 2) * C_log) * ((n : ℝ) ^ (3 * γ / 2)) := by
      have h1 := mul_le_mul hSqS hLogHalf hLogNN (by positivity)
      have hPow : (n : ℝ) ^ γ * (n : ℝ) ^ (γ / 2) = (n : ℝ) ^ (3 * γ / 2) := by
        rw [← Real.rpow_add hnPos]; congr 1; ring
      have hAssoc : (C_s ^ 2 * (n : ℝ) ^ γ) * (C_log * (n : ℝ) ^ (γ / 2)) =
          ((C_s ^ 2) * C_log) * ((n : ℝ) ^ γ * (n : ℝ) ^ (γ / 2)) := by ring
      rw [hAssoc, hPow] at h1; exact h1
    have hExp5 : 5 * γ / 2 ≤ 1 := by linarith only [hγLe]
    calc (6 * certAlphaDiscDerivMax) * (((extMomentOrder n : ℝ) ^ 2) * Real.log (n : ℝ))
        ≤ (6 * certAlphaDiscDerivMax) * (((C_s ^ 2) * C_log) * ((n : ℝ) ^ (3 * γ / 2))) :=
          mul_le_mul_of_nonneg_left hProd (by positivity)
      _ = (6 * (C_s ^ 2) * certAlphaDiscDerivMax * C_log) * ((n : ℝ) ^ (3 * γ / 2)) := by ring
      _ ≤ ((n : ℝ) ^ γ) * ((n : ℝ) ^ (3 * γ / 2)) := mul_le_mul_of_nonneg_right hA4 (by positivity)
      _ = (n : ℝ) ^ (5 * γ / 2) := by rw [← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hExp5
      _ = (n : ℝ) := Real.rpow_one (n : ℝ)

/-- **DISCHARGED FIRST-FAILURE TAIL FOR ALL OFF-LINE 4-CYCLES (`offLineFourCycleMidpoints`)**:
    Simultaneously discharges **BOTH** `ruleExtFourCycle` **AND** `ruleExtThreeStar` with
    super-polynomial decay `≤ (N * n⁴ + N * n⁶) * exp(2) * (1/4)^{extMomentOrder n}`! -/
theorem concretePaperSpecFull_offLineFourCycle_firstFailure_tail
    {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) (hR0RB2 : R0 ≤ RB2)
    (C0 uMax eta1 : ℝ)
    (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (hEta : 0 ≤ eta1)
    (hBand2Sharp : 20 * C0 * uMax * eta1 * certMass ≤ (1 / 100000 : ℝ) * certEps0)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {c_cell Q_min p_col_max M_4cyc E_b3 : ℝ}
    (hcCell : 0 < c_cell) (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max)
    (hM40 : 0 ≤ M_4cyc) (hExpEB3 : Real.exp E_b3 ≤ 3)
    -- Calibration bounds (discharged for all large `n` by `exists_N_ext_fourCycle_calibrated`
    -- and `exists_N_sharp_pairOverlap_le_one`)!
    (hCal :
      let s := extMomentOrder n
      let M_lv : ℝ := (n : ℝ) ^ ((7 / 1000 : ℝ) * certEps0)
      let K : ℕ := Nat.log 2 (2 * n) + 1
      let C_pl : ℝ := (8 / c_cell) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0))
      let W₁ : ℝ := 1000 * C_pl ^ 2 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ)
      let W₂ : ℝ := 2 * Real.sqrt 2 * C_pl * (tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 8)
      let h_site_max : ℝ := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))
      2 * n ≤ 2 ^ K ∧
      (s : ℝ) < M_lv ∧
      W₁ / (M_lv - (s : ℝ)) ≤ 1 / 4 ∧
      W₂ / (M_lv - (s : ℝ)) ≤ 1 / 4 ∧
      3 * M_lv * (1 + 8 * M_lv) ≤ (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) ∧
      (((s * 2 : ℕ) : ℝ) * (((s * 3 : ℕ) : ℝ) * h_site_max)) ≤ 1 ∧
      ((Nat.floor (certMass * (n : ℝ)) : ℝ) *
        ((((s * 3 : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ 1)
    -- Stopping-event guarantees on `j < prefixStop rStop ω`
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
    -- Band-3 + `pSub` site-hazard lower tracking `h_lo`:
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
    μ.probOf (fun ω => ∃ k : Fin (N + 1), k.1 ≤ prefixStop rStop ω ∧
        ∃ u v : Fin n × Fin n,
          ((n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)) <
            ((offLineFourCycleMidpoints (ω k).placed (ω k).openSet u v).card : ℝ)) ≤
      (((N + 1 : ℕ) : ℝ) * (((n : ℝ) ^ 4) + ((n : ℝ) ^ 6)) * Real.exp 2) * ((1 / 4 : ℝ) ^ s) := by
  intro hn N spec μ s
  rcases hCal with ⟨h2K, hSltM, hRat1, hRat2, hComb3, hSiteCap, hPairCap⟩
  let M_lv : ℝ := (n : ℝ) ^ ((7 / 1000 : ℝ) * certEps0)
  let K : ℕ := Nat.log 2 (2 * n) + 1
  let C_pl : ℝ := (8 / c_cell) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0))
  let W₁ : ℝ := 1000 * C_pl ^ 2 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ)
  let W₂ : ℝ := 2 * Real.sqrt 2 * C_pl * (tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 8)
  let h_site_max : ℝ := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hSiteMaxNN : 0 ≤ h_site_max := by
    dsimp only [h_site_max]; unfold certAlphaDiscDerivMax
    have := Real.log_nonneg hn1; positivity
  have hCplNN : 0 ≤ C_pl := by dsimp only [C_pl]; positivity
  -- Common placed-site time-sum upper bound `≤ C_pl / n` for every `k ≤ N` and `z`:
  have hPlSum : ∀ (k : ℕ) (hkN : k ≤ N) (z : Fin n × Fin n),
      (∑ j ∈ Finset.range k,
        extPStep hn R0 M_dir RB2 C0 uMax eta1 c_cell j z *
          Real.exp (-(∑ i ∈ Finset.range j, h_lo i z))) ≤ C_pl / (n : ℝ) := by
    intro k hkN z
    have h1 := sum_extPStep_mul_exp_neg_hlo_le hn R0 M_dir RB2 hC0 huMax hEta hcCell hExpEB3
      h_lo hCancel hkN z
    have hExpMono : (n : ℝ) ^ (20 * C0 * uMax * eta1 * certMass) ≤
        (n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hBand2Sharp
    exact le_trans h1 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hExpMono (by positivity)) hnPos.le)
  -- Helper: canonical Level-1 and Level-2 maximal packings at `(k, ω)`
  let K1Of (k : Fin (N + 1)) (u v : Fin n × Fin n)
      (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :
      Finset {t // t ∈ fourCycleTripleFinset n u v} :=
    maximalDisjointPacking
      (Finset.univ.filter fun t : {t // t ∈ fourCycleTripleFinset n u v} =>
        ({t.1.2.1, t.1.2.2} : Finset (Fin n × Fin n)) ⊆ (ω k).placed ∧ t.1.1 ∈ (ω k).openSet)
      (fun t => tripleSupp t.1)
      (fun t _ => ⟨t.1.1, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩)
  let K2Of (k : Fin (N + 1)) (a b z : Fin n × Fin n)
      (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :
      Finset {t // t ∈ conePairFinset n a b z} :=
    maximalDisjointPacking
      (Finset.univ.filter fun t : {t // t ∈ conePairFinset n a b z} =>
        t.1.2 ∈ (ω k).placed ∧ t.1.1 ∈ (ω k).openSet)
      (fun t => pairSupp t.1)
      (fun t _ => ⟨t.1.1, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩)
  let rDisj : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
    fun k pref => ¬ Disjoint (pref (Fin.last k.1)).placed (pref (Fin.last k.1)).openSet
  let rStop' := orFailureRule rStop rDisj
  have hStopLeSucc : ∀ (r : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N) (ω),
      prefixStop r ω ≤ N + 1 := fun r ω => by
    unfold prefixStop firstFailure; dsimp only
    split_ifs with h
    · exact le_of_lt (Finset.min' _ h).2
    · exact le_rfl
  have hStopEqPos : ∀ ω, 0 < μ.prob ω → prefixStop rStop' ω = prefixStop rStop ω := by
    intro ω hProb
    dsimp only [rStop']
    rw [prefixStop_orFailureRule]
    have hNoDisj : prefixStop rDisj ω = N + 1 := by
      by_contra hNe
      have hLe : prefixStop rDisj ω ≤ N := by have := hStopLeSucc rDisj ω; omega
      rcases (firstFailure_le_iff (fun j => rDisj j (pathPrefix ω j))
        ⟨prefixStop rDisj ω, Nat.lt_succ_of_le hLe⟩).mp le_rfl with ⟨j, _, hBad⟩
      have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j.1 (Nat.le_of_lt_succ j.2)
      have hPt : pathPrefix ω j (Fin.last j.1) = ω j := by unfold pathPrefix; congr 1
      have hFin : (⟨j.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ j.2)⟩ : Fin (N + 1)) = j := Fin.ext rfl
      dsimp only [rDisj] at hBad
      rw [hPt] at hBad
      exact hBad (hFin ▸ hInvSt.2.1.symm)
    rw [hNoDisj]
    exact min_eq_left (hStopLeSucc rStop ω)
  have hGoodStep' : ∀ (k : ℕ) (hk : k ≤ N) (j : ℕ) (hj : j < k) (ω) (hI : j < prefixStop rStop' ω),
      let st := ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩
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
    intro k hk j hj ω hI
    have hjN : j < N := lt_of_lt_of_le hj hk
    have hI' : j < prefixStop rStop ω := by
      dsimp only [rStop'] at hI; rw [prefixStop_orFailureRule] at hI; omega
    have hDisjJ : Disjoint (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).placed
        (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet := by
      by_contra hNotD
      have hLe : prefixStop rStop' ω ≤ j := by
        dsimp only [rStop']; rw [prefixStop_orFailureRule]
        refine le_trans (min_le_right _ _) ?_
        have hFail : rDisj ⟨j, Nat.lt_succ_of_le hjN.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) := by
          have hPt : pathPrefix ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ (Fin.last j) =
              ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ := by unfold pathPrefix; congr 1
          simpa [rDisj, hPt] using hNotD
        exact (firstFailure_le_iff _ ⟨j, Nat.lt_succ_of_le hjN.le⟩).mpr
          ⟨⟨j, Nat.lt_succ_of_le hjN.le⟩, le_rfl, hFail⟩
      omega
    rcases hGoodAll j hjN ω hI' with ⟨hNA, hQGe, hSub1, hPStep, hCol, hM4All⟩
    refine ⟨hNA, hQGe, hSub1, hPStep, hHazB3 j hjN ω hI', hCol, fun u hu v hv huv => ?_⟩
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card (fourCycleMidpoints_subset_all hR0RB2 hDisjJ hu hv)))
      (hM4All u hu v hv huv)
  -- Level-1 probability bound for fixed `(k, u, v)`
  have hProbL1 : ∀ (k : Fin (N + 1)) (u v : Fin n × Fin n),
      μ.probOf (fun ω => k.1 ≤ prefixStop rStop' ω ∧ M_lv ≤ ((K1Of k u v ω).card : ℝ)) ≤
        Real.exp 2 * ((1 / 4 : ℝ) ^ s) := by
    intro k u v
    have hkN : k.1 ≤ N := Nat.le_of_lt_succ k.2
    let F1 := {t // t ∈ fourCycleTripleFinset n u v}
    let plOf1 : F1 → Finset (Fin n × Fin n) := fun f => {f.1.2.1, f.1.2.2}
    let opOf1 : F1 → Finset (Fin n × Fin n) := fun f => {f.1.1}
    have hDisj1 : ∀ f : F1, Disjoint (plOf1 f) (opOf1 f) := fun f => by
      have hf := (Finset.mem_filter.mp f.2).2
      rw [Finset.disjoint_singleton_right]
      intro hMem; rcases Finset.mem_insert.mp hMem with h1 | h2
      · exact hf.2.2.2.2.2.1 h1.symm
      · exact hf.2.2.2.2.2.2.1 (Finset.mem_singleton.mp h2).symm
    have hWeight1 :
        (∑ f : F1,
          (∏ x ∈ opOf1 f, Real.exp (-(∑ j ∈ Finset.range k.1, h_lo j x))) *
          (∏ z ∈ plOf1 f, ∑ j ∈ Finset.range k.1,
            extPStep hn R0 M_dir RB2 C0 uMax eta1 c_cell j z *
              Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)))) ≤ W₁ := by
      have hTerm1 : ∀ f : F1,
          (∏ x ∈ opOf1 f, Real.exp (-(∑ j ∈ Finset.range k.1, h_lo j x))) *
          (∏ z ∈ plOf1 f, ∑ j ∈ Finset.range k.1,
            extPStep hn R0 M_dir RB2 C0 uMax eta1 c_cell j z *
              Real.exp (-(∑ i ∈ Finset.range j, h_lo i z))) ≤
          (C_pl / (n : ℝ)) * (C_pl / (n : ℝ)) := by
        intro f
        have hf := (Finset.mem_filter.mp f.2).2
        have hOpLe : (∏ x ∈ opOf1 f, Real.exp (-(∑ j ∈ Finset.range k.1, h_lo j x))) ≤ 1 := by
          dsimp only [opOf1]; rw [Finset.prod_singleton]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun j hj =>
            hh0 j (lt_of_lt_of_le (Finset.mem_range.mp hj) hkN) f.1.1))
        have hPlLe : (∏ z ∈ plOf1 f, ∑ j ∈ Finset.range k.1,
              extPStep hn R0 M_dir RB2 C0 uMax eta1 c_cell j z *
                Real.exp (-(∑ i ∈ Finset.range j, h_lo i z))) ≤
            (C_pl / (n : ℝ)) * (C_pl / (n : ℝ)) := by
          dsimp only [plOf1]
          rw [Finset.prod_pair hf.2.2.2.2.2.2.2]
          exact mul_le_mul (hPlSum k.1 hkN f.1.2.1) (hPlSum k.1 hkN f.1.2.2)
            (Finset.sum_nonneg fun j _ => mul_nonneg (extPStep_nonneg hn R0 M_dir RB2 hcCell j _) (Real.exp_pos _).le)
            (div_nonneg hCplNN hnPos.le)
        calc _ ≤ 1 * ((C_pl / (n : ℝ)) * (C_pl / (n : ℝ))) :=
              mul_le_mul hOpLe hPlLe (Finset.prod_nonneg fun z _ => Finset.sum_nonneg fun j _ =>
                mul_nonneg (extPStep_nonneg hn R0 M_dir RB2 hcCell j _) (Real.exp_pos _).le) zero_le_one
          _ = _ := one_mul _
      let W_off : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun w => ¬ Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w)
      let P1 (w : Fin n × Fin n) : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun p => p ≠ u ∧ Collinear (Process.toZ u) (Process.toZ w) (Process.toZ p)
      let P2 (w : Fin n × Fin n) : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun p => p ≠ v ∧ Collinear (Process.toZ v) (Process.toZ w) (Process.toZ p)
      have hSubProd : fourCycleTripleFinset n u v ⊆
          W_off.biUnion (fun w => (P1 w).biUnion (fun p₁ => (P2 w).image (fun p₂ => (w, p₁, p₂)))) := by
        intro ⟨w, p₁, p₂⟩ ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨hNC, hp1u, hC1, hp2v, hC2, _, _, _⟩
        refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hNC⟩,
          Finset.mem_biUnion.mpr ⟨p₁, Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, hp1u, collinear_symm_13 hC1⟩,
            Finset.mem_image.mpr ⟨p₂, Finset.mem_filter.mpr ⟨Finset.mem_univ p₂, hp2v, collinear_symm_13 hC2⟩, rfl⟩⟩⟩
      have hCardSub : ((fourCycleTripleFinset n u v).card : ℝ) * ((C_pl / (n : ℝ)) * (C_pl / (n : ℝ))) ≤
          ∑ w ∈ W_off, ∑ _p₁ ∈ P1 w, ∑ _p₂ ∈ P2 w, (C_pl / (n : ℝ)) * (C_pl / (n : ℝ)) := by
        have hCardNat : (fourCycleTripleFinset n u v).card ≤
            ∑ w ∈ W_off, ∑ p₁ ∈ P1 w, (P2 w).card := by
          calc (fourCycleTripleFinset n u v).card
              ≤ (W_off.biUnion (fun w => (P1 w).biUnion (fun p₁ => (P2 w).image (fun p₂ => (w, p₁, p₂))))).card :=
                Finset.card_le_card hSubProd
            _ ≤ ∑ w ∈ W_off, ((P1 w).biUnion (fun p₁ => (P2 w).image (fun p₂ => (w, p₁, p₂)))).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ w ∈ W_off, ∑ p₁ ∈ P1 w, ((P2 w).image (fun p₂ => (w, p₁, p₂))).card :=
                Finset.sum_le_sum fun w _ => Finset.card_biUnion_le
            _ ≤ ∑ w ∈ W_off, ∑ p₁ ∈ P1 w, (P2 w).card :=
                Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun p₁ _ => Finset.card_image_le
        have hEqSum : (∑ w ∈ W_off, ∑ _p₁ ∈ P1 w, ∑ _p₂ ∈ P2 w, (C_pl / (n : ℝ)) * (C_pl / (n : ℝ))) =
            ((∑ w ∈ W_off, ∑ p₁ ∈ P1 w, (P2 w).card : ℕ) : ℝ) * ((C_pl / (n : ℝ)) * (C_pl / (n : ℝ))) := by
          push_cast; simp_rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hEqSum]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCardNat) (by positivity)
      calc (∑ f : F1, _)
          ≤ ∑ _f : F1, ((C_pl / (n : ℝ)) * (C_pl / (n : ℝ))) := Finset.sum_le_sum fun f _ => hTerm1 f
        _ = ((fourCycleTripleFinset n u v).card : ℝ) * ((C_pl / (n : ℝ)) * (C_pl / (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ ∑ w ∈ W_off, ∑ _p₁ ∈ P1 w, ∑ _p₂ ∈ P2 w, (C_pl / (n : ℝ)) * (C_pl / (n : ℝ)) := hCardSub
        _ ≤ W₁ := concrete_fourCycle_weightSum_le (by omega) h2K u v hCplNN
    have hPack := concretePaperSpecFull_mixed_packing_tail_sharp hn R0 M_dir RB2 C0 uMax eta1 rStop'
      plOf1 opOf1 hDisj1 2 3
      (fun f => by dsimp only [plOf1]; exact Finset.card_le_two)
      (fun f => by
        dsimp only [plOf1, opOf1]
        have hU := Finset.card_union_le ({f.1.2.1, f.1.2.2} : Finset (Fin n × Fin n)) {f.1.1}
        have h2 := Finset.card_le_two (a := f.1.2.1) (b := f.1.2.2)
        have hS := Finset.card_singleton f.1.1
        omega)
      (K1Of k u v) hkN
      (fun ω f hf => by
        have hfR := maximalDisjointPacking_subset _ _ _ hf
        have hF := (Finset.mem_filter.mp hfR).2
        have hFin : (⟨k.1, Nat.lt_succ_of_le hkN⟩ : Fin (N + 1)) = k := Fin.ext rfl
        rw [hFin]
        exact ⟨hF.1, Finset.singleton_subset_iff.mpr hF.2⟩)
      (fun ω => maximalDisjointPacking_pairwiseDisjoint _ _ _)
      (s := s) (extPStep hn R0 M_dir RB2 C0 uMax eta1 c_cell) h_lo
      (h_site_max := h_site_max) (Q_min := Q_min) (p_col_max := p_col_max)
      (M_4cyc := M_4cyc) (W_tot := W₁) (M := M_lv)
      hSltM hQPos hColNN hM40 hSiteMaxNN
      (fun j _ z => extPStep_nonneg hn R0 M_dir RB2 hcCell j z)
      (fun j hj u => hh0 j (lt_of_lt_of_le hj hkN) u)
      (fun j hj u => hhMax j (lt_of_lt_of_le hj hkN) u)
      (hGoodStep' k.1 hkN) hWeight1
    have hCpairLe : Real.exp (((s * 2 : ℕ) : ℝ) * (((s * 3 : ℕ) : ℝ) * h_site_max) +
        (k.1 : ℝ) * ((((s * 3 : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ Real.exp 2 := by
      apply Real.exp_le_exp.mpr
      have hKPair : (k.1 : ℝ) * ((((s * 3 : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min)) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) (by positivity)) hPairCap
      linarith
    have hW1NN : 0 ≤ W₁ := by dsimp only [W₁]; positivity
    have hPow1 : (W₁ / (M_lv - (s : ℝ))) ^ s ≤ (1 / 4 : ℝ) ^ s :=
      pow_le_pow_left₀ (div_nonneg hW1NN (sub_pos.mpr hSltM).le) hRat1 s
    exact le_trans hPack (mul_le_mul hCpairLe hPow1 (pow_nonneg (div_nonneg hW1NN (sub_pos.mpr hSltM).le) s)
      (Real.exp_pos _).le)
  -- Level-2 probability bound for fixed `(k, a, b, z)` with `z ≠ a ∧ ¬ Collinear a b z`
  have hProbL2 : ∀ (k : Fin (N + 1)) (a b z : Fin n × Fin n),
      z ≠ a → ¬ Collinear (Process.toZ a) (Process.toZ b) (Process.toZ z) →
      μ.probOf (fun ω => k.1 ≤ prefixStop rStop' ω ∧ M_lv ≤ ((K2Of k a b z ω).card : ℝ)) ≤
        Real.exp 2 * ((1 / 4 : ℝ) ^ s) := by
    intro k a b z hza hNCz
    have hkN : k.1 ≤ N := Nat.le_of_lt_succ k.2
    let F2 := {t // t ∈ conePairFinset n a b z}
    let plOf2 : F2 → Finset (Fin n × Fin n) := fun f => {f.1.2}
    let opOf2 : F2 → Finset (Fin n × Fin n) := fun f => {f.1.1}
    have hDisj2 : ∀ f : F2, Disjoint (plOf2 f) (opOf2 f) := fun f => by
      have hf := (Finset.mem_filter.mp f.2).2
      exact Finset.disjoint_singleton.mpr hf.2.2.2.2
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
      have hΔNe : Δ ≠ (0, 0) := sub_toZ_ne_zero hza.symm
      let e := primVec Δ
      have hePrim : IsPrimitiveVec e := isPrimitiveVec_primVec hΔNe
      have hP0 : det2 ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ)) e ≠ 0 := by
        intro h0; apply hNCz
        have hMul := mul_primVec_eq Δ
        have hDet : det2 ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ)) Δ = 0 := by
          rw [← hMul, det2_smul_right, h0, mul_zero]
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
          have hDiffNe := sub_toZ_ne_zero hwb.symm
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
          Finset.mem_image.mpr ⟨p₂, Finset.mem_filter.mpr ⟨Finset.mem_univ p₂, hp2b, collinear_symm_13 hCol2⟩, rfl⟩⟩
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
      -- Bound `(det2 (b - a) e).natAbs ≤ 4 * n²` and `rEuclid e ≥ 1`!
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
        have hTri : (((b.1 : ℤ) - (a.1 : ℤ)) * e.2 - ((b.2 : ℤ) - (a.2 : ℤ)) * e.1).natAbs ≤
            (((b.1 : ℤ) - (a.1 : ℤ)) * e.2).natAbs + (((b.2 : ℤ) - (a.2 : ℤ)) * e.1).natAbs :=
          Int.natAbs_sub_le _ _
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
        have hDiv : (4 * Real.log (n : ℝ) + 6) / rEuclid e ≤ 4 * Real.log (n : ℝ) + 6 :=
          div_le_self hNN hrEucGe1
        linarith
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
      (fun ω => maximalDisjointPacking_pairwiseDisjoint _ _ _)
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
      linarith
    have hW2NN : 0 ≤ W₂ := by dsimp only [W₂]; have := Real.log_nonneg hn1; positivity
    have hPow2 : (W₂ / (M_lv - (s : ℝ))) ^ s ≤ (1 / 4 : ℝ) ^ s :=
      pow_le_pow_left₀ (div_nonneg hW2NN (sub_pos.mpr hSltM).le) hRat2 s
    exact le_trans hPack (mul_le_mul hCpairLe hPow2 (pow_nonneg (div_nonneg hW2NN (sub_pos.mpr hSltM).le) s)
      (Real.exp_pos _).le)
  -- Union bound: on every positive-probability trajectory, exceeding `n^{0.021 ε₀}` implies
  -- EITHER some `(k, u, v)` has `|K1Of| ≥ M_lv` OR some `(k, a, b, z)` has `|K2Of| ≥ M_lv`!
  let Ev1 (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : Prop :=
    ∃ p : Fin (N + 1) × (Fin n × Fin n) × (Fin n × Fin n),
      p.1.1 ≤ prefixStop rStop' ω ∧ M_lv ≤ ((K1Of p.1 p.2.1 p.2.2 ω).card : ℝ)
  let Ev2 (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : Prop :=
    ∃ p : Fin (N + 1) × (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n),
      p.2.2.2 ≠ p.2.1 ∧ ¬ Collinear (Process.toZ p.2.1) (Process.toZ p.2.2.1) (Process.toZ p.2.2.2) ∧
      p.1.1 ≤ prefixStop rStop' ω ∧ M_lv ≤ ((K2Of p.1 p.2.1 p.2.2.1 p.2.2.2 ω).card : ℝ)
  have hMonoPos : μ.probOf (fun ω => ∃ k : Fin (N + 1), k.1 ≤ prefixStop rStop ω ∧
        ∃ u v : Fin n × Fin n,
          ((n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)) <
            ((offLineFourCycleMidpoints (ω k).placed (ω k).openSet u v).card : ℝ)) ≤
      μ.probOf (fun ω => Ev1 ω ∨ Ev2 ω) := by
    unfold FinProbSpace.probOf
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hP : 0 < μ.prob ω
    · by_cases hL : ∃ k : Fin (N + 1), k.1 ≤ prefixStop rStop ω ∧
          ∃ u v : Fin n × Fin n,
            ((n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)) <
              ((offLineFourCycleMidpoints (ω k).placed (ω k).openSet u v).card : ℝ)
      · rw [if_pos hL]
        have hR : Ev1 ω ∨ Ev2 ω := by
          by_contra hNeither
          dsimp only [Ev1, Ev2] at hNeither
          push Not at hNeither
          rcases hL with ⟨k, hkI, u, v, hGt⟩
          have hkI' : k.1 ≤ prefixStop rStop' ω := by rw [hStopEqPos ω hP]; exact hkI
          have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hP).2.2 k.1 (Nat.le_of_lt_succ k.2)
          have hFin : (⟨k.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ k.2)⟩ : Fin (N + 1)) = k := Fin.ext rfl
          have hDisjK : Disjoint (ω k).placed (ω k).openSet := (hFin ▸ hInvSt.2.1).symm
          have hK1Lt : ((K1Of k u v ω).card : ℝ) < M_lv := hNeither.1 (k, u, v) hkI'
          have hK1Nat : (K1Of k u v ω).card ≤ Nat.floor M_lv :=
            Nat.le_floor hK1Lt.le
          have hK2Nat : ∀ (a b z : Fin n × Fin n),
              z ≠ a → ¬ Collinear (Process.toZ a) (Process.toZ b) (Process.toZ z) →
              (K2Of k a b z ω).card ≤ Nat.floor M_lv := fun a b z hza hNC =>
            Nat.le_floor (hNeither.2 (k, a, b, z) hza hNC hkI').le
          have hCardNat := card_offLineFourCycleMidpoints_le_twoLevel hDisjK u v (K1Of k u v ω)
            (fun t hPl hOp => maximalDisjointPacking_hits _ _ _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hPl, hOp⟩))
            hK1Nat
            (fun a b z => K2Of k a b z ω)
            (fun a b z _ _ t hPl hOp => maximalDisjointPacking_hits _ _ _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hPl, hOp⟩))
            hK2Nat
          have hFlLe : (Nat.floor M_lv : ℝ) ≤ M_lv := Nat.floor_le (by dsimp only [M_lv]; positivity)
          have hCardR : ((offLineFourCycleMidpoints (ω k).placed (ω k).openSet u v).card : ℝ) ≤
              3 * M_lv * (1 + 8 * M_lv) := by
            have hCast : ((offLineFourCycleMidpoints (ω k).placed (ω k).openSet u v).card : ℝ) ≤
                3 * (Nat.floor M_lv : ℝ) * (1 + 8 * (Nat.floor M_lv : ℝ)) := by exact_mod_cast hCardNat
            have hFlNN : (0 : ℝ) ≤ (Nat.floor M_lv : ℝ) := Nat.cast_nonneg _
            nlinarith only [hCast, hFlLe, hFlNN]
          exact not_lt_of_ge (le_trans hCardR hComb3) hGt
        rw [if_pos hR]
      · rw [if_neg hL]; split_ifs; exact hP.le; exact le_rfl
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω)
      simp [h0]
  have hB1 : μ.probOf Ev1 ≤ (((N + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 4)) * (Real.exp 2 * ((1 / 4 : ℝ) ^ s)) := by
    calc μ.probOf Ev1
        ≤ ∑ p : Fin (N + 1) × (Fin n × Fin n) × (Fin n × Fin n),
            μ.probOf (fun ω => p.1.1 ≤ prefixStop rStop' ω ∧ M_lv ≤ ((K1Of p.1 p.2.1 p.2.2 ω).card : ℝ)) :=
          μ.probOf_exists_univ_le _
      _ ≤ ∑ _p : Fin (N + 1) × (Fin n × Fin n) × (Fin n × Fin n), (Real.exp 2 * ((1 / 4 : ℝ) ^ s)) :=
          Finset.sum_le_sum fun p _ => hProbL1 p.1 p.2.1 p.2.2
      _ = (((N + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 4)) * (Real.exp 2 * ((1 / 4 : ℝ) ^ s)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          congr 1; simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring
  have hB2 : μ.probOf Ev2 ≤ (((N + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 6)) * (Real.exp 2 * ((1 / 4 : ℝ) ^ s)) := by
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
      _ = (((N + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 6)) * (Real.exp 2 * ((1 / 4 : ℝ) ^ s)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          congr 1; simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring
  have hOr := le_trans hMonoPos (μ.probOf_or_le Ev1 Ev2)
  linarith

/-- **COROLLARY: DISCHARGED FIRST-FAILURE TAIL FOR BOTH `ruleExtFourCycle` AND `ruleExtThreeStar`**:
    Directly transfers `concretePaperSpecFull_offLineFourCycle_firstFailure_tail` to
    `orFailureRule (ruleExtFourCycle R0) (ruleExtThreeStar R0 RB2)`! -/
theorem concretePaperSpecFull_fourCycle_and_threeStar_firstFailure_tail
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
      let K : ℕ := Nat.log 2 (2 * n) + 1
      let C_pl : ℝ := (8 / c_cell) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0))
      let W₁ : ℝ := 1000 * C_pl ^ 2 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ)
      let W₂ : ℝ := 2 * Real.sqrt 2 * C_pl * (tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 8)
      let h_site_max : ℝ := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))
      2 * n ≤ 2 ^ K ∧
      (s : ℝ) < M_lv ∧
      W₁ / (M_lv - (s : ℝ)) ≤ 1 / 4 ∧
      W₂ / (M_lv - (s : ℝ)) ≤ 1 / 4 ∧
      3 * M_lv * (1 + 8 * M_lv) ≤ (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) ∧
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
    let r43 := orFailureRule (ruleExtFourCycle (n := n) R0) (ruleExtThreeStar (n := n) R0 RB2)
    let s := extMomentOrder n
    μ.probOf (fun ω => prefixStop r43 ω ≤ N ∧ prefixStop r43 ω ≤ prefixStop rStop ω) ≤
      (((N + 1 : ℕ) : ℝ) * (((n : ℝ) ^ 4) + ((n : ℝ) ^ 6)) * Real.exp 2) * ((1 / 4 : ℝ) ^ s) := by
  intro hn N spec μ r43 s
  refine le_trans (μ.probOf_mono ?_)
    (concretePaperSpecFull_offLineFourCycle_firstFailure_tail hn3 R0 M_dir RB2 hR0RB2
      C0 uMax eta1 hC0 huMax hEta hBand2Sharp rStop hcCell hQPos hColNN hM40 hExpEB3
      hCal hGoodAll h_lo hh0 hhMax hHazB3 hCancel)
  rintro ω ⟨hN43, hLe43⟩
  have hEx := (firstFailure_le_iff (fun j => r43 j (pathPrefix ω j))
    ⟨prefixStop r43 ω, Nat.lt_succ_of_le hN43⟩).mp le_rfl
  rcases hEx with ⟨j, hjLeFin, hFail⟩
  have hjLe : j.1 ≤ prefixStop rStop ω := le_trans (Fin.le_iff_val_le_val.mp hjLeFin) hLe43
  have hPt : pathPrefix ω j (Fin.last j.1) = ω j := by unfold pathPrefix; congr 1
  rcases hFail with ⟨u, v, _, hGt4⟩ | ⟨u, v, x, hGt3⟩
  · rw [hPt] at hGt4
    exact ⟨j, hjLe, u, v, lt_of_lt_of_le hGt4
      (Nat.cast_le.mpr (Finset.card_le_card (allFourCycleMidpoints_subset_offLine R0 _ _ u v)))⟩
  · rw [hPt] at hGt3
    exact ⟨j, hjLe, u, v, lt_of_lt_of_le hGt3
      (Nat.cast_le.mpr (Finset.card_le_card (threeStarMidpoints_subset_offLine RB2 _ _ u v x)))⟩

/-! ### 4. Concrete `ruleExtBand2Hazard` & Deterministic `band2DelProb < concreteHLowMax` Bridge -/

/-- **Concrete `I_ext` Band-2 Hazard Failure Rule (`ruleExtBand2Hazard`)**:
    Prefix-adapted rule matching `ConcreteSecondTail.concretePaperSpecFull_band2_hazard_poly_tail`:
    fires iff some site `v` reaches `9 * C0 * eta1 * ln n ≤ ∑_{p ∈ st.placed} band2SiteWeight R0 RB2 v p`. -/
noncomputable def ruleExtBand2Hazard {n : ℕ} (R0 RB2 : ℕ) (C0 eta1 : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))) :=
  fun k pref =>
    let st := pref (Fin.last k.1)
    ∃ v : Fin n × Fin n,
      9 * C0 * eta1 * Real.log (n : ℝ) ≤ ∑ p ∈ st.placed, band2SiteWeight R0 RB2 v p

/-- **DETERMINISTIC BAND-2 HAZARD DOMINATION (`not_ruleExtBand2_implies_band2DelProb_lt_hLowMax`)**:
    Whenever `¬ ruleExtBand2LineBound` AND `¬ ruleExtBand2Hazard` hold at step `k < N`, EVERY site
    `v : Fin n × Fin n` strictly satisfies `band2DelProb spec k st v < concreteHLowMax C0 uMax eta1 n k`
    (discharging the exact Band-2 dominance premise needed by `I_glo`!)! -/
theorem not_ruleExtBand2_implies_band2DelProb_lt_hLowMax
    {n : ℕ} (hn1 : 1 < n) (R0 M_dir RB2 : ℕ) {C0 uMax eta1 : ℝ}
    (hC0 : 0 < C0) (huMax : 0 < uMax) (hEta : 0 < eta1)
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (hkN : k.1 < Nat.floor (certMass * (n : ℝ)))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hNotLine : ¬ ruleExtBand2LineBound
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1)
      R0 RB2 ((21 / 10 : ℝ) * uMax) k pref)
    (hNotHaz : ¬ ruleExtBand2Hazard R0 RB2 C0 eta1 k pref)
    (v : Fin n × Fin n) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    band2DelProb spec k.1 (pref (Fin.last k.1)) v < concreteHLowMax C0 uMax eta1 n k.1 := by
  intro hn spec
  let st := pref (Fin.last k.1)
  have hDLe : (∑ p ∈ st.placed, band2SiteWeight R0 RB2 v p) ≤ 9 * C0 * eta1 * Real.log (n : ℝ) := by
    by_contra hGt; push Not at hGt; exact hNotHaz ⟨v, hGt.le⟩
  have hLineLe : ∀ r ∈ Finset.Ioc R0 RB2, ∀ d ∈ canonPrimDirsOfHeight r,
      realHitProb (spec.A_cur k.1) (spec.pCell k.1) (fun c => st.openSet ∩ spec.cellPts c)
        (lineThroughPt d v) ≤ ((21 / 10 : ℝ) * uMax) / ((r : ℝ) * (n : ℝ)) := by
    intro r hr d hd
    by_contra hGt; push Not at hGt
    exact hNotLine ⟨hkN, v, r, hr, d, hd, hGt⟩
  -- Cover `band2KillerSet spec st v` by the union of canonical Band-2 lines through `v` containing some `p ∈ st.placed`!
  let L_of (p : Fin n × Fin n) : Finset (Fin n × Fin n) :=
    let Δ : ℤ × ℤ := ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ))
    let r := rInfVec (primVec Δ)
    if R0 < r ∧ r ≤ RB2 then lineThroughPt (canonDir (primVec Δ)) v else ∅
  have hCover : band2KillerSet spec st v ⊆ st.placed.biUnion L_of := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨p, hpPl, hTrip⟩
    change isLatticeBand2Triple R0 RB2 p w v at hTrip
    rcases hTrip with ⟨hpw, hwv, hpv, hCol, hGtR0, hLeRB2⟩
    have hu1 : ((w.1 : ℤ) - (p.1 : ℤ), (w.2 : ℤ) - (p.2 : ℤ)) ≠ (0, 0) := sub_toZ_ne_zero hpw
    have hu2 : ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := sub_toZ_ne_zero hpv.symm
    have hDet12 : det2 ((w.1 : ℤ) - (p.1 : ℤ), (w.2 : ℤ) - (p.2 : ℤ))
        ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ)) = 0 := by
      have hc := (collinear_iff_det2_eq_zero _ _ _).mp hCol
      unfold Process.toZ at hc; unfold det2 at hc ⊢; dsimp only at hc ⊢; linarith
    have hEqR := primVec_rInf_eq_of_det2_zero hu1 hu2 hDet12
    have hInBand : R0 < rInfVec (primVec ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ))) ∧
        rInfVec (primVec ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ))) ≤ RB2 :=
      ⟨hEqR ▸ hGtR0, hEqR ▸ hLeRB2⟩
    refine Finset.mem_biUnion.mpr ⟨p, hpPl, ?_⟩
    dsimp only [L_of]; rw [if_pos hInBand]
    unfold lineThroughPt latticeLinePts
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
    set Δ : ℤ × ℤ := ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ))
    have hDetΔW : det2 Δ ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) = 0 := by
      have hc := (collinear_iff_det2_eq_zero _ _ _).mp hCol
      unfold Process.toZ at hc; unfold det2 at hc ⊢; dsimp only [Δ] at hc ⊢; linarith
    rw [← mul_primVec_eq Δ, det2_smul_left] at hDetΔW
    have hg : ((gcdVec Δ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (gcdVec_pos_of_ne_zero hu2).ne'
    have hDetU : det2 (primVec Δ) ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) = 0 :=
      (mul_eq_zero.mp hDetΔW).resolve_left hg
    unfold det2 at hDetU; dsimp only at hDetU
    unfold canonDir; split_ifs <;> linarith
  -- Subadditivity of `realHitProb` over `biUnion`:
  have hSubAdd : realHitProb (spec.A_cur k.1) (spec.pCell k.1) (fun c => st.openSet ∩ spec.cellPts c)
      (band2KillerSet spec st v) ≤
      ∑ p ∈ st.placed, realHitProb (spec.A_cur k.1) (spec.pCell k.1)
        (fun c => st.openSet ∩ spec.cellPts c) (L_of p) := by
    unfold realHitProb
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c hc => ?_
    by_cases h0 : (st.openSet ∩ spec.cellPts c).card = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_div]
      refine mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (spec.hp0 k.1 c hc)
      have hSubC : band2KillerSet spec st v ∩ (st.openSet ∩ spec.cellPts c) ⊆
          st.placed.biUnion (fun p => L_of p ∩ (st.openSet ∩ spec.cellPts c)) := by
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hwK, hwOC⟩
        rcases Finset.mem_biUnion.mp (hCover hwK) with ⟨p, hpPl, hwL⟩
        exact Finset.mem_biUnion.mpr ⟨p, hpPl, Finset.mem_inter.mpr ⟨hwL, hwOC⟩⟩
      exact_mod_cast le_trans (Finset.card_le_card hSubC) Finset.card_biUnion_le
  have hEachP : ∀ p ∈ st.placed,
      realHitProb (spec.A_cur k.1) (spec.pCell k.1) (fun c => st.openSet ∩ spec.cellPts c) (L_of p) ≤
        ((21 / 10 : ℝ) * uMax / (n : ℝ)) * band2SiteWeight R0 RB2 v p := by
    intro p _
    dsimp only [L_of]; unfold band2SiteWeight; dsimp only
    set Δ : ℤ × ℤ := ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ))
    set u := primVec Δ
    set r := rInfVec u
    split_ifs with hBand
    · have hrPos : 0 < r := by omega
      have huNe : u ≠ (0, 0) := by
        intro h0
        have hr0 : r = 0 := by dsimp only [r]; rw [h0]; rfl
        omega
      have hΔNe : Δ ≠ (0, 0) := by
        intro h0; exact huNe (by simp [u, h0, primVec])
      have hdMem : canonDir u ∈ canonPrimDirsOfHeight r :=
        canonDir_mem_canonPrimDirsOfHeight huNe (isPrimitiveVec_primVec hΔNe)
      have hL := hLineLe r (Finset.mem_Ioc.mpr hBand) (canonDir u) hdMem
      have hEq : ((21 / 10 : ℝ) * uMax) / ((r : ℝ) * (n : ℝ)) =
          ((21 / 10 : ℝ) * uMax / (n : ℝ)) * ((1 : ℝ) / (r : ℝ)) := by ring
      linarith
    · unfold realHitProb; simp
  have hB2Le : band2DelProb spec k.1 st v ≤
      ((21 / 10 : ℝ) * uMax / (n : ℝ)) * ∑ p ∈ st.placed, band2SiteWeight R0 RB2 v p := by
    calc band2DelProb spec k.1 st v
        ≤ ∑ p ∈ st.placed, realHitProb (spec.A_cur k.1) (spec.pCell k.1)
            (fun c => st.openSet ∩ spec.cellPts c) (L_of p) := hSubAdd
      _ ≤ ∑ p ∈ st.placed, (((21 / 10 : ℝ) * uMax / (n : ℝ)) * band2SiteWeight R0 RB2 v p) :=
            Finset.sum_le_sum hEachP
      _ = ((21 / 10 : ℝ) * uMax / (n : ℝ)) * ∑ p ∈ st.placed, band2SiteWeight R0 RB2 v p :=
            (Finset.mul_sum _ _ _).symm
  exact band2Hazard_lt_HLowMax_of_D_le hn1 hC0 huMax hEta hDLe hB2Le k.1

/-- **DISCHARGED FIRST-FAILURE TAIL FOR `ruleExtBand2Hazard` (`≤ exp(-1000 * ln n)`)**:
    Whenever `rStop` includes `ruleGloOpenLower spec concreteEmptyThresh` AND `ruleExtBand2LineBound`,
    `ruleExtBand2Hazard` fails first with probability `≤ exp(-1000 * ln n)`! -/
theorem concretePaperSpecFull_band2Hazard_firstFailure_tail
    {n R0 RB2 : ℕ} (hn1 : 1 < n) (hR0 : 0 < R0) (hRB2 : 0 < RB2) (M_dir : ℕ)
    {C0 uMax eta1 : ℝ} (hC0 : 20 ≤ C0) (huMax : 0 ≤ uMax) (hUMaxC0 : 17 * uMax ≤ C0)
    (hEta : 0 < eta1) (hR0Eta : 200 ≤ (R0 : ℝ) * eta1)
    (hRB2Log : Real.log (RB2 : ℝ) ≤ eta1 * Real.log (n : ℝ))
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    (hCoversEmpty : ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (pref),
      ¬ rStop k pref →
        ¬ ruleGloOpenLower (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1)
            concreteEmptyThresh k pref)
    (hCoversB2Line : ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (pref),
      ¬ rStop k pref →
        ¬ ruleExtBand2LineBound (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1)
            R0 RB2 ((21 / 10 : ℝ) * uMax) k pref) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let rHaz := ruleExtBand2Hazard (n := n) R0 RB2 C0 eta1
    μ.probOf (fun ω => prefixStop rHaz ω ≤ N ∧ prefixStop rHaz ω ≤ prefixStop rStop ω) ≤
      Real.exp (-1000 * Real.log (n : ℝ)) := by
  intro hn N spec μ rHaz
  let rPaper := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
                  (orFailureRule (ruleExtBand2LineBound spec R0 RB2 ((21 / 10 : ℝ) * uMax)) rStop)
  have hStopLeOfImp : ∀ (r₁ r₂ : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N),
      (∀ (k : Fin (N + 1)) (pref), r₂ k pref → r₁ k pref) →
      ∀ ω, prefixStop r₁ ω ≤ prefixStop r₂ ω := by
    intro r₁ r₂ hImp ω
    by_cases h2 : prefixStop r₂ ω ≤ N
    · rcases (firstFailure_le_iff (fun j => r₂ j (pathPrefix ω j))
        ⟨prefixStop r₂ ω, Nat.lt_succ_of_le h2⟩).mp le_rfl with ⟨j, hjLe, hj⟩
      exact (firstFailure_le_iff (fun j => r₁ j (pathPrefix ω j))
        ⟨prefixStop r₂ ω, Nat.lt_succ_of_le h2⟩).mpr ⟨j, hjLe, hImp j _ hj⟩
    · have hLe1 : prefixStop r₁ ω ≤ N + 1 := by
        unfold prefixStop firstFailure; dsimp only
        split_ifs with h
        · exact le_of_lt (Finset.min' _ h).2
        · exact le_rfl
      omega
  have hStopEq : ∀ ω, prefixStop rStop ω ≤ prefixStop rPaper ω := fun ω => by
    dsimp only [rPaper]
    rw [prefixStop_orFailureRule, prefixStop_orFailureRule]
    refine le_min ?_ (le_min ?_ le_rfl)
    · exact hStopLeOfImp _ _ (fun k pref h => by by_contra hN; exact hCoversEmpty k pref hN h) ω
    · exact hStopLeOfImp _ _ (fun k pref h => by by_contra hN; exact hCoversB2Line k pref hN h) ω
  have hBase := concretePaperSpecFull_band2_hazard_poly_tail hn1 hR0 hRB2 M_dir
    hC0 huMax hUMaxC0 hEta hR0Eta hRB2Log rStop
  refine le_trans (μ.probOf_mono ?_) hBase
  rintro ω ⟨hHazN, hHazLe⟩
  have hEx := (firstFailure_le_iff (fun j => rHaz j (pathPrefix ω j))
    ⟨prefixStop rHaz ω, Nat.lt_succ_of_le hHazN⟩).mp le_rfl
  rcases hEx with ⟨j, hjLeFin, v, hGe⟩
  have hjLe : j.1 ≤ prefixStop rPaper ω :=
    le_trans (le_trans (Fin.le_iff_val_le_val.mp hjLeFin) hHazLe) (hStopEq ω)
  have hjN : j.1 ≤ N := Nat.le_of_lt_succ j.2
  have hPt : pathPrefix ω j (Fin.last j.1) = ω j := by unfold pathPrefix; congr 1
  rw [hPt] at hGe
  refine ⟨v, j.1, hjN, hjLe, ?_⟩
  unfold concreteBand2Sum placedWeightSum
  rw [dif_pos hjN]
  have hFin : (⟨j.1, Nat.lt_succ_of_le hjN⟩ : Fin (N + 1)) = j := Fin.ext rfl
  rw [hFin]; exact hGe

/-- **UNIFIED `I_ext` CORE COMPOSITE RULE & SUPER-POLYNOMIAL TAIL**:
    Combines:
    1. `ruleExtHighSlopeLineOpen` (sharp high-slope line open counts),
    2. `ruleExtFourCycle` (all Band-2+3 off-line 4-cycle midpoints),
    3. `ruleExtThreeStar` (all Band-3 3-star midpoints),
    4. `ruleExtBand2Hazard` (`D_k^{Band2}(v) < 9 C_0 η_1 ln n`),
    5. `ruleExtBand2LineBound` (Band-2 line hit-probability envelope `≤ 2.1 uMax / (r * n)`),
    6. Any additional `rExtExtra` (cones + finite-depth `C_forest` dyadic pre-extensions)! -/
noncomputable def ruleExtCore {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rExtExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ)))) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))) :=
  orFailureRule (ruleExtHighSlopeLineOpen hn R0 M_dir RB2 C0 uMax eta1)
    (orFailureRule (orFailureRule (ruleExtFourCycle R0) (ruleExtThreeStar R0 RB2))
      (orFailureRule (ruleExtBand2Hazard R0 RB2 C0 eta1)
        (orFailureRule (ruleExtBand2LineBound (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
          R0 RB2 ((21 / 10 : ℝ) * uMax)) rExtExtra)))

/-- **CONCRETE `I_ext` COMPOSITE FIRST-FAILURE TAIL**:
    Splits `prefixStop (ruleExtCore ...)` cleanly across all six components via
    `probOf_prefixStop_or_firstFailure_le`, summing the discharged super-polynomial tails of
    `ruleExtHighSlopeLineOpen`, `ruleExtFourCycle`, `ruleExtThreeStar`, `ruleExtBand2Hazard`
    plus the `ruleExtBand2LineBound` and `rExtExtra` tails! -/
theorem concretePaperSpecFull_extCore_firstFailure_tail
    {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) (hR0 : 0 < R0) (hR0RB2 : R0 ≤ RB2) (hRB2 : 0 < RB2)
    (C0 uMax eta1 : ℝ)
    (hC0_20 : 20 ≤ C0) (huMax : 0 ≤ uMax) (hUMaxC0 : 17 * uMax ≤ C0)
    (hEta : 0 < eta1) (hR0Eta : 200 ≤ (R0 : ℝ) * eta1)
    (hRB2Log : Real.log (RB2 : ℝ) ≤ eta1 * Real.log (n : ℝ))
    (hBand2Sharp : 20 * C0 * uMax * eta1 * certMass ≤ (1 / 100000 : ℝ) * certEps0)
    (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    (hCoversEmpty : ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (pref),
      ¬ rStop k pref →
        ¬ ruleGloOpenLower (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1)
            concreteEmptyThresh k pref)
    (hCoversB2Line : ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (pref),
      ¬ rStop k pref →
        ¬ ruleExtBand2LineBound (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1)
            R0 RB2 ((21 / 10 : ℝ) * uMax) k pref)
    {c_cell Q_min p_col_max M_4cyc E_b3 p_b2line p_extra : ℝ}
    (hcCell : 0 < c_cell) (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max)
    (hM40 : 0 ≤ M_4cyc) (hEB3 : 0 ≤ E_b3) (hExpEB3 : Real.exp E_b3 ≤ 3)
    (hCal :
      let s := extMomentOrder n
      let M_lv : ℝ := (n : ℝ) ^ ((7 / 1000 : ℝ) * certEps0)
      let K : ℕ := Nat.log 2 (2 * n) + 1
      let C_pl : ℝ := (8 / c_cell) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0))
      let W₁ : ℝ := 1000 * C_pl ^ 2 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ)
      let W₂ : ℝ := 2 * Real.sqrt 2 * C_pl * (tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 8)
      let h_site_max : ℝ := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))
      2 * n ≤ 2 ^ K ∧
      (s : ℝ) < M_lv ∧
      W₁ / (M_lv - (s : ℝ)) ≤ 1 / 4 ∧
      W₂ / (M_lv - (s : ℝ)) ≤ 1 / 4 ∧
      3 * M_lv * (1 + 8 * M_lv) ≤ (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) ∧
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
        0 ≤ spec.hLowMax j ∧
        (∀ v, 0 ≤ spec.pSub j v ∧ spec.hLowMax j + spec.pSub j v ≤ 1) ∧
        (∀ z, (∑ c ∈ spec.A_cur j,
            if z ∈ st.openSet ∩ spec.cellPts c then
              spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
            else 0) ≤ extPStep hn R0 M_dir RB2 C0 uMax eta1 c_cell j z) ∧
        (∀ u v : Fin n × Fin n, u ≠ v →
          RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
            (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
        (∀ u v : Fin n × Fin n, u ≠ v → u ∈ st.openSet → v ∈ st.openSet →
          ((allFourCycleMidpoints R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc))
    -- Unified Band-3 + `pSub` site-hazard lower tracking `h_lo`:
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
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 j c)
    (hLiveBeforeActive : ∀ (k : ℕ) (hk : k < Nat.floor (certMass * (n : ℝ)))
      (c : PaperRefinedCell R0),
      c ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k →
      ∀ j < k, ∀ v ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c,
        v ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).livePts j)
    -- Remaining `ruleExtBand2LineBound` and `rExtExtra` tails:
    (hB2LineTail :
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let rL2 := ruleExtBand2LineBound spec R0 RB2 ((21 / 10 : ℝ) * uMax)
      μ.probOf (fun ω => prefixStop rL2 ω ≤ N ∧ prefixStop rL2 ω ≤ prefixStop rStop ω) ≤ p_b2line)
    (hExtraTail :
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.probOf (fun ω => prefixStop rExtExtra ω ≤ N ∧ prefixStop rExtExtra ω ≤ prefixStop rStop ω) ≤ p_extra) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let rExt := ruleExtCore hn R0 M_dir RB2 C0 uMax eta1 rExtExtra
    let s := extMomentOrder n
    μ.probOf (fun ω => prefixStop rExt ω ≤ N ∧ prefixStop rExt ω ≤ prefixStop rStop ω) ≤
      ((N : ℝ) * ((n : ℝ) ^ 4) * ((paperRefinedCellFinset R0 M_dir).card : ℝ) * Real.exp 1 +
       ((N + 1 : ℕ) : ℝ) * (((n : ℝ) ^ 4) + ((n : ℝ) ^ 6)) * Real.exp 2) * ((1 / 4 : ℝ) ^ s) +
      Real.exp (-1000 * Real.log (n : ℝ)) + p_b2line + p_extra := by
  intro hn N spec μ rExt s
  have hPair1 : ((N : ℝ) * (((s : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ 1 := by
    have h1 := hCal.2.2.2.2.2.2
    have hs13 : (s : ℝ) ≤ ((s * 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ s * 3)
    have hSq := pow_le_pow_left₀ (Nat.cast_nonneg _) hs13 2
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSq (by positivity))
      (Nat.cast_nonneg _)) h1
  -- Piece 1: `ruleExtHighSlopeLineOpen` (adding `hLowLive` to `h_lo` cancels Band-2 drift identically!)
  have hTail1 :
      μ.probOf (fun ω => prefixStop (ruleExtHighSlopeLineOpen hn R0 M_dir RB2 C0 uMax eta1) ω ≤ N ∧
        prefixStop (ruleExtHighSlopeLineOpen hn R0 M_dir RB2 C0 uMax eta1) ω ≤ prefixStop rStop ω) ≤
      ((N : ℝ) * ((n : ℝ) ^ 4) * ((paperRefinedCellFinset R0 M_dir).card : ℝ) * Real.exp 1) * ((1 / 4 : ℝ) ^ s) := by
    have hH := concretePaperSpecFull_highSlopeLine_open_firstFailure_tail hn3 R0 M_dir RB2 hR0RB2 hRB2
      C0 uMax eta1 rStop hQPos hColNN hM40 hEB3 hExpEB3
      (fun j hj ω hI => by
        rcases hGoodAll j hj ω hI with ⟨hNA, hQGe, hLow0, hSubAll, _, hColAll, hM4All⟩
        exact ⟨hNA, hQGe, hLow0, hSubAll, hColAll, hM4All⟩)
      (fun k hk c hc => by
        refine ⟨fun j v => hLowLive spec j v + h_lo j v, ?_, ?_⟩
        · intro j hj ω hI
          dsimp only
          intro v _ hvO
          have hB3 := hHazB3 j (lt_trans hj hk) ω hI v hvO
          linarith
        · intro v hvC
          have hSumLow : (∑ j ∈ Finset.range k, hLowLive spec j v) =
              20 * C0 * uMax * eta1 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ) := by
            have hEach : ∀ j ∈ Finset.range k,
                hLowLive spec j v = (20 * C0 * uMax * eta1 * Real.log (n : ℝ)) / (n : ℝ) := by
              intro j hj
              unfold hLowLive
              rw [if_pos (hLiveBeforeActive k hk c hc j (Finset.mem_range.mp hj) v hvC)]
              rfl
            rw [Finset.sum_congr rfl hEach, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
          rw [Finset.sum_add_distrib, neg_add, Real.exp_add, hSumLow]
          have hCanc := hCancel k hk c hc v hvC
          have hMul := mul_le_mul_of_nonneg_left hCanc
            (Real.exp_pos (-(20 * C0 * uMax * eta1 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ)))).le
          have hInv : Real.exp (-(20 * C0 * uMax * eta1 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ))) *
              (Real.exp E_b3 *
                Real.exp (20 * C0 * uMax * eta1 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) *
                concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) =
              Real.exp E_b3 *
                concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c := by
            have hCancel1 :
                Real.exp (-(20 * C0 * uMax * eta1 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ))) *
                  Real.exp (20 * C0 * uMax * eta1 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) = 1 := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            linear_combination
              (Real.exp E_b3 * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) * hCancel1
          linarith)
    have hExp1 : Real.exp ((N : ℝ) * (((s : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr hPair1
    calc _ ≤ ((N : ℝ) * ((n : ℝ) ^ 4) * ((paperRefinedCellFinset R0 M_dir).card : ℝ)) *
              (Real.exp ((N : ℝ) * (((s : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) * ((1 / 4 : ℝ) ^ s)) := hH
      _ ≤ ((N : ℝ) * ((n : ℝ) ^ 4) * ((paperRefinedCellFinset R0 M_dir).card : ℝ)) *
            (Real.exp 1 * ((1 / 4 : ℝ) ^ s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hExp1 (by positivity)) (by positivity)
      _ = _ := by ring
  -- Piece 2: `ruleExtFourCycle` ∨ `ruleExtThreeStar`
  have hTail2 := concretePaperSpecFull_fourCycle_and_threeStar_firstFailure_tail hn3 R0 M_dir RB2 hR0RB2
    C0 uMax eta1 (by linarith) huMax hEta.le hBand2Sharp rStop hcCell hQPos hColNN hM40 hExpEB3 hCal
    (fun j hj ω hI => by
      rcases hGoodAll j hj ω hI with ⟨hNA, hQGe, hLow0, hSubAll, hPStep, hColAll, hM4All⟩
      exact ⟨hNA, hQGe, fun u => by linarith [(hSubAll u).2], hPStep,
        fun u _ v _ huv hHS => hColAll u v huv hHS,
        fun u hu v hv huv => hM4All u v huv hu hv⟩)
    h_lo hh0 hhMax hHazB3 hCancel
  -- Piece 3: `ruleExtBand2Hazard`
  have hTail3 := concretePaperSpecFull_band2Hazard_firstFailure_tail (by omega : 1 < n) hR0 hRB2 M_dir
    hC0_20 huMax hUMaxC0 hEta hR0Eta hRB2Log rStop hCoversEmpty hCoversB2Line
  -- Split `rExt = orFailureRule r1 (orFailureRule r2 (orFailureRule r3 (orFailureRule r4 r5)))`!
  let r4 : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
    ruleExtBand2LineBound (N := N) spec R0 RB2 ((21 / 10 : ℝ) * uMax)
  let r345 : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
    orFailureRule (ruleExtBand2Hazard R0 RB2 C0 eta1) (orFailureRule r4 rExtExtra)
  let r2345 : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
    orFailureRule (orFailureRule (ruleExtFourCycle R0) (ruleExtThreeStar R0 RB2)) r345
  have hS1 := probOf_prefixStop_or_firstFailure_le μ
    (ruleExtHighSlopeLineOpen hn R0 M_dir RB2 C0 uMax eta1) r2345 rStop
  have hS2 := probOf_prefixStop_or_firstFailure_le μ
    (orFailureRule (ruleExtFourCycle R0) (ruleExtThreeStar R0 RB2)) r345 rStop
  have hS3 := probOf_prefixStop_or_firstFailure_le μ
    (ruleExtBand2Hazard R0 RB2 C0 eta1) (orFailureRule r4 rExtExtra) rStop
  have hS4 := probOf_prefixStop_or_firstFailure_le μ r4 rExtExtra rStop
  dsimp only [rExt, ruleExtCore]
  dsimp only [r2345, r345, r4] at hS1 hS2 hS3 hS4
  dsimp only at hTail2 hTail3 hB2LineTail hExtraTail
  linarith

end NoThreeInLine.Closure
