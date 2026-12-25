import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.FrozenCoupling
import NoThreeInLine.Closure.ConcreteConDischarge
import NoThreeInLine.Closure.ConcreteConSeqSandwich

/-!
# Concrete `I_con` Exact SeqGrid → Kim–Vu Independent-Split Window Bridge (`ConcreteConWindowBridge`)

Bridges our exact zero-TV sequential-cursor Bernoulli-grid coupling (`ConcreteConSeqGrid` +
`ConcreteConSeqSandwich`) directly into `ConcreteConDischarge.concretePaperSpecFull_frozenWindow_tail_coupled`
and `FrozenCoupling.frozen_microscopic_survival_and_loss_cover` (ZERO `sorry`, ZERO `native_decide`,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Exact `Fin N` Reindexing of Bernoulli Product Spaces (`bernProdSpace_equiv_probOf`)**:
   - Reindexes `seqGridPiHi` and `seqGridPiLo` via `Fintype.equivFin` onto `Fin N_hi` and `Fin N_lo`
     with ZERO TV error (`seqGridProbSpace_hi_fin_marginal_eq`, `seqGridProbSpace_lo_fin_marginal_eq`);
   - Proves explicit grid-tick-independent cardinality bounds for pairwise-disjoint cell partitions:
     `N_hi ≤ n² + m₁ |L_idx| + n²` and `N_lo ≤ 2 n² + 2 m₁ |L_idx| + n²` (completely independent of
     `L_lo c` and `L_mid c`!).
2. **Exact Multilinear Hypergraph-Polynomial Aggregation & Boolean Deduplication**:
   - `prod_bitReal_mul_eq_prod_union`: exact idempotent deduplication
     `(∏ i ∈ e₁, bitReal (ω i)) * (∏ i ∈ e₂, bitReal (ω i)) = ∏ i ∈ e₁ ∪ e₂, bitReal (ω i)`;
   - `sum_weighted_edge_eq_hypergraphPoly` & `partialExpect_of_weighted_edge`: converts ANY finite
     nonnegative weighted monomial sum `∑ a ∈ I, c a * ∏ i ∈ edge a, bitReal (ω i)` directly into
     `hypergraphPoly H w ω` with exact `partialExpect` evaluation!
   - `bitReal_or_le_add`: exact independent-split upper bound `bitReal (a || b) ≤ bitReal a + bitReal b`
     decomposing every `π_hi` deletion/witness indicator into pure nonnegative monomials in `π_lo`.
3. **Exact Microscopic Upper & Lower Sandwiches on `SeqGridSample`**:
   - `seqGridSample_upper_microscopic_sandwich`: proves `V_real ≤ Y_+^{dist} + Y_+^{diag} + Y_+^{prom}`
     directly from `seqGridSample_deterministic_sandwich` clauses `(1)`, `(2)`, `(4)` (both `t₀ = 0`
     and `t₀ > 0`!);
   - `seqGridSample_lower_microscopic_sandwich`: directly discharges all microscopic laws
     (`hOpenLaw`, `hAcceptLaw`, `hLine1Law`, `hLine0Law`) of
     `FrozenCoupling.frozen_microscopic_survival_and_loss_cover` from
     `seqGridSample_deterministic_sandwich` clauses `(3)`, `(4)`, `(6)`, proving
     `Y_-^{dist} - (lossD1 + lossD2_one + lossD2_zero + lossD2_rej + lossD34 + lossD5) ≤ V_real`
     deterministically on EVERY positive-probability non-failed `SeqGridSample`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Process NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Exact `Fin N` Reindexing of `bernProdSpace`, `seqGridPiHi`, and `seqGridPiLo` -/

/-- Exact pushforward of `bernProdSpace p` along ANY finite equivalence `e : α ≃ β`! -/
theorem bernProdSpace_equiv_probOf {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (p : α → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1)
    (E : (β → Bool) → Prop) :
    (bernProdSpace p hp0 hp1).probOf (fun f => E (f ∘ e.symm)) =
    (bernProdSpace (p ∘ e.symm) (fun b => hp0 (e.symm b)) (fun b => hp1 (e.symm b))).probOf E := by
  let eFun : (α → Bool) ≃ (β → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  unfold FinProbSpace.probOf bernProdSpace; dsimp only
  rw [← Equiv.sum_comp eFun]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hApp : eFun f = f ∘ e.symm := rfl
  rw [hApp]
  by_cases hE : E (f ∘ e.symm)
  · simp only [hE, ↓reduceIte]
    unfold bernWeight
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  · simp only [hE, ↓reduceIte]

/-- Canonical `Fin` equivalence for `SeqGridHiIdx`. -/
noncomputable def seqGridHiEquivFin {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (m₁ : ℕ) (A_win : Finset C) :
    SeqGridHiIdx spec st₀ m₁ A_win ≃ Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) :=
  Fintype.equivFin (SeqGridHiIdx spec st₀ m₁ A_win)

/-- Canonical `Fin` equivalence for `SeqGridLoIdx`. -/
noncomputable def seqGridLoEquivFin {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (m₁ : ℕ) (A_win : Finset C) :
    SeqGridLoIdx spec st₀ m₁ A_win ≃ Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)) :=
  Fintype.equivFin (SeqGridLoIdx spec st₀ m₁ A_win)

/-- `Fin N_hi`-indexed upper Bernoulli projection on `SeqGridSample`. -/
noncomputable def seqGridPiHiFin {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) :
    Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → Bool :=
  seqGridPiHi s ∘ (seqGridHiEquivFin spec st₀ m₁ A_win).symm

/-- `Fin N_lo`-indexed lower+split Bernoulli projection on `SeqGridSample`. -/
noncomputable def seqGridPiLoFin {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) :
    Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)) → Bool :=
  seqGridPiLo s ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm

/-- Exact `Fin N_hi` Bernoulli marginal for `seqGridPiHiFin` under `seqGridProbSpace`! -/
theorem seqGridProbSpace_hi_fin_marginal_eq {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    (E : (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → Bool) → Prop) :
    let eHi := seqGridHiEquivFin spec st₀ m₁ A_win
    let pHi := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ eHi.symm
    have hp0 : ∀ i, 0 ≤ pHi i := fun i =>
      (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eHi.symm i)).1
    have hp1 : ∀ i, pHi i ≤ 1 := fun i =>
      (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eHi.symm i)).2
    (seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).probOf
        (fun s => E (seqGridPiHiFin s)) =
    (bernProdSpace pHi hp0 hp1).probOf E := by
  intro eHi pHi hp0 hp1
  unfold seqGridPiHiFin
  rw [seqGridProbSpace_hi_marginal_eq spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
    p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (fun f => E (f ∘ eHi.symm))]
  exact bernProdSpace_equiv_probOf eHi (seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi) _ _ E

/-- Exact `Fin N_lo` Bernoulli marginal for `seqGridPiLoFin` under `seqGridProbSpace`! -/
theorem seqGridProbSpace_lo_fin_marginal_eq {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    (E : (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)) → Bool) → Prop) :
    let eLo := seqGridLoEquivFin spec st₀ m₁ A_win
    let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ eLo.symm
    have hp0 : ∀ i, 0 ≤ pLo i := fun i =>
      (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eLo.symm i)).1
    have hp1 : ∀ i, pLo i ≤ 1 := fun i =>
      (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eLo.symm i)).2
    (seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).probOf
        (fun s => E (seqGridPiLoFin s)) =
    (bernProdSpace pLo hp0 hp1).probOf E := by
  intro eLo pLo hp0 hp1
  unfold seqGridPiLoFin
  rw [seqGridProbSpace_lo_marginal_eq spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
    p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (fun f => E (f ∘ eLo.symm))]
  exact bernProdSpace_equiv_probOf eLo (seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi) _ _ E

/-- Tick-independent cardinality bound for `SeqGridHiIdx` and `SeqGridLoIdx` whenever active cells
    in `A_win` are pairwise disjoint: `N_hi ≤ 2 n² + m₁ |L_idx|` and `N_lo ≤ 3 n² + 2 m₁ |L_idx|`! -/
theorem card_seqGridIdx_le_of_disjoint {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (m₁ : ℕ) (A_win : Finset C)
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂)) :
    Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win) ≤ 2 * (n * n) + m₁ * Fintype.card L_idx ∧
    Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win) ≤ 3 * (n * n) + 2 * (m₁ * Fintype.card L_idx) := by
  have hSigLe : Fintype.card ((c : {c : C // c ∈ A_win}) × {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) ≤
      n * n := by
    have hInj : Function.Injective (fun p : (c : {c : C // c ∈ A_win}) × {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} => p.2.1) := by
      rintro ⟨⟨c₁, hc₁⟩, ⟨x₁, hx₁⟩⟩ ⟨⟨c₂, hc₂⟩, ⟨x₂, hx₂⟩⟩ hEq
      dsimp only at hEq
      have hcEq : c₁ = c₂ := by
        by_contra hNe
        exact Finset.disjoint_left.mp (hDisj c₁ hc₁ c₂ hc₂ hNe)
          (Finset.mem_inter.mp hx₁).2 (hEq ▸ (Finset.mem_inter.mp hx₂).2)
      subst hcEq; subst hEq; rfl
    calc Fintype.card ((c : {c : C // c ∈ A_win}) × {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
        ≤ Fintype.card (Fin n × Fin n) := Fintype.card_le_of_injective _ hInj
      _ = n * n := by simp
  constructor
  · unfold SeqGridHiIdx
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · unfold SeqGridLoIdx
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega

/-! ### 2. Exact Boolean Monomial Deduplication & `HypergraphPoly` Aggregation -/

lemma bitReal_nonneg (b : Bool) : 0 ≤ bitReal b := by
  unfold bitReal; split_ifs <;> norm_num

lemma bitReal_mul_self (b : Bool) : bitReal b * bitReal b = bitReal b := by
  cases b <;> unfold bitReal <;> simp

lemma bitReal_or_le_add (a b : Bool) : bitReal (a || b) ≤ bitReal a + bitReal b := by
  cases a <;> cases b <;> unfold bitReal <;> norm_num

lemma bitReal_le_of_imp {a b : Bool} (h : a = true → b = true) : bitReal a ≤ bitReal b := by
  cases a
  · cases b <;> unfold bitReal <;> norm_num
  · rw [h rfl]

private lemma ordered_pair_bitReal_sum_ge_two {Wit : Type*} [DecidableEq Wit]
    (Ω' : Finset Wit) (f : Wit → Bool) {w₁ w₂ : Wit}
    (hw₁ : w₁ ∈ Ω') (hw₂ : w₂ ∈ Ω'.erase w₁)
    (hf₁ : f w₁ = true) (hf₂ : f w₂ = true) :
    2 ≤ ∑ u₁ ∈ Ω', ∑ u₂ ∈ Ω'.erase u₁, bitReal (f u₁) * bitReal (f u₂) := by
  have hw₂Mem : w₂ ∈ Ω' := Finset.mem_of_mem_erase hw₂
  have hw₂Ne : w₂ ≠ w₁ := Finset.ne_of_mem_erase hw₂
  have hw₁Er : w₁ ∈ Ω'.erase w₂ := Finset.mem_erase.mpr ⟨hw₂Ne.symm, hw₁⟩
  have hT1 : 1 ≤ ∑ u₂ ∈ Ω'.erase w₁, bitReal (f w₁) * bitReal (f u₂) :=
    calc (1 : ℝ) = bitReal (f w₁) * bitReal (f w₂) := by rw [hf₁, hf₂]; unfold bitReal; norm_num
      _ ≤ ∑ u₂ ∈ Ω'.erase w₁, bitReal (f w₁) * bitReal (f u₂) :=
          Finset.single_le_sum (f := fun u₂ => bitReal (f w₁) * bitReal (f u₂))
            (fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _)) hw₂
  have hT2 : 1 ≤ ∑ u₂ ∈ Ω'.erase w₂, bitReal (f w₂) * bitReal (f u₂) :=
    calc (1 : ℝ) = bitReal (f w₂) * bitReal (f w₁) := by rw [hf₁, hf₂]; unfold bitReal; norm_num
      _ ≤ ∑ u₂ ∈ Ω'.erase w₂, bitReal (f w₂) * bitReal (f u₂) :=
          Finset.single_le_sum (f := fun u₂ => bitReal (f w₂) * bitReal (f u₂))
            (fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _)) hw₁Er
  have hSubPair : ({w₁, w₂} : Finset Wit) ⊆ Ω' := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact hw₁
    · rw [Finset.mem_singleton.mp hx2]; exact hw₂Mem
  calc (2 : ℝ) ≤ (∑ u₂ ∈ Ω'.erase w₁, bitReal (f w₁) * bitReal (f u₂)) +
          (∑ u₂ ∈ Ω'.erase w₂, bitReal (f w₂) * bitReal (f u₂)) := by linarith
    _ = ∑ u₁ ∈ ({w₁, w₂} : Finset _), ∑ u₂ ∈ Ω'.erase u₁, bitReal (f u₁) * bitReal (f u₂) :=
          (Finset.sum_pair (f := fun u₁ => ∑ u₂ ∈ Ω'.erase u₁, bitReal (f u₁) * bitReal (f u₂)) hw₂Ne.symm).symm
    _ ≤ ∑ u₁ ∈ Ω', ∑ u₂ ∈ Ω'.erase u₁, bitReal (f u₁) * bitReal (f u₂) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSubPair
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _))

private lemma sum_sub_six_mul {α β : Type*} (A : Finset α) (B : α → Finset β)
    (c a1 a2 a3 a4 a5 a6 : α → β → ℝ) :
    (∑ f ∈ A, ∑ w ∈ B f, c f w) -
      ((∑ f ∈ A, ∑ w ∈ B f, c f w * a1 f w) +
       (∑ f ∈ A, ∑ w ∈ B f, c f w * a2 f w) +
       (∑ f ∈ A, ∑ w ∈ B f, c f w * a3 f w) +
       (∑ f ∈ A, ∑ w ∈ B f, c f w * a4 f w) +
       (∑ f ∈ A, ∑ w ∈ B f, c f w * a5 f w) +
       (∑ f ∈ A, ∑ w ∈ B f, c f w * a6 f w)) =
    ∑ f ∈ A, ∑ w ∈ B f, c f w * (1 - (a1 f w + a2 f w + a3 f w + a4 f w + a5 f w + a6 f w)) := by
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun w _ => by ring

/-- **Exact Boolean Monomial Deduplication (`prod_bitReal_mul_eq_prod_union`)**:
    Multiplying two multilinear Boolean monomials `e₁` and `e₂` collapses shared coordinates via
    `bitReal (ω i)² = bitReal (ω i)` directly to `∏ i ∈ e₁ ∪ e₂, bitReal (ω i)`! -/
theorem prod_bitReal_mul_eq_prod_union {ι : Type*} [DecidableEq ι]
    (e₁ e₂ : Finset ι) (ω : ι → Bool) :
    (∏ i ∈ e₁, bitReal (ω i)) * (∏ i ∈ e₂, bitReal (ω i)) =
    ∏ i ∈ e₁ ∪ e₂, bitReal (ω i) := by
  have hSplit1 : e₁ = (e₁ \ e₂) ∪ (e₁ ∩ e₂) := (Finset.sdiff_union_inter e₁ e₂).symm
  have hSplit2 : e₂ = (e₂ \ e₁) ∪ (e₁ ∩ e₂) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter e₂ e₁).symm
  have hDisj1 : Disjoint (e₁ \ e₂) (e₁ ∩ e₂) := Finset.disjoint_sdiff_inter e₁ e₂
  have hDisj2 : Disjoint (e₂ \ e₁) (e₁ ∩ e₂) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter e₂ e₁
  have hU : e₁ ∪ e₂ = ((e₁ \ e₂) ∪ (e₂ \ e₁)) ∪ (e₁ ∩ e₂) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hDisjLR : Disjoint (e₁ \ e₂) (e₂ \ e₁) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hDisjAll : Disjoint ((e₁ \ e₂) ∪ (e₂ \ e₁)) (e₁ ∩ e₂) :=
    Finset.disjoint_union_left.mpr ⟨hDisj1, hDisj2⟩
  have hL1 : ∏ i ∈ e₁, bitReal (ω i) =
      (∏ i ∈ e₁ \ e₂, bitReal (ω i)) * (∏ i ∈ e₁ ∩ e₂, bitReal (ω i)) := by
    conv_lhs => rw [hSplit1]
    exact Finset.prod_union hDisj1
  have hL2 : ∏ i ∈ e₂, bitReal (ω i) =
      (∏ i ∈ e₂ \ e₁, bitReal (ω i)) * (∏ i ∈ e₁ ∩ e₂, bitReal (ω i)) := by
    conv_lhs => rw [hSplit2]
    exact Finset.prod_union hDisj2
  rw [hL1, hL2, hU, Finset.prod_union hDisjAll, Finset.prod_union hDisjLR]
  have hIdemp : (∏ i ∈ e₁ ∩ e₂, bitReal (ω i)) * (∏ i ∈ e₁ ∩ e₂, bitReal (ω i)) =
      ∏ i ∈ e₁ ∩ e₂, bitReal (ω i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => bitReal_mul_self (ω i)
  calc ((∏ i ∈ e₁ \ e₂, bitReal (ω i)) * (∏ i ∈ e₁ ∩ e₂, bitReal (ω i))) *
        ((∏ i ∈ e₂ \ e₁, bitReal (ω i)) * (∏ i ∈ e₁ ∩ e₂, bitReal (ω i)))
      = (∏ i ∈ e₁ \ e₂, bitReal (ω i)) * (∏ i ∈ e₂ \ e₁, bitReal (ω i)) *
          ((∏ i ∈ e₁ ∩ e₂, bitReal (ω i)) * (∏ i ∈ e₁ ∩ e₂, bitReal (ω i))) := by ring
    _ = (∏ i ∈ e₁ \ e₂, bitReal (ω i)) * (∏ i ∈ e₂ \ e₁, bitReal (ω i)) *
          (∏ i ∈ e₁ ∩ e₂, bitReal (ω i)) := by rw [hIdemp]

/-- **Exact `HypergraphPoly` Aggregation (`sum_weighted_edge_eq_hypergraphPoly`)**:
    Groups any finite weighted monomial sum `∑ a ∈ I, wt a * ∏ i ∈ edge a, bitReal (ω i)` by its
    hyperedge `edge a : Finset (Fin N)`, producing an EXACT `hypergraphPoly H w ω` with exact
    `partialExpect` identity! -/
theorem sum_weighted_edge_eq_hypergraphPoly {α : Type*} [DecidableEq α] {N : ℕ}
    (I : Finset α) (wt : α → ℝ) (edge : α → Finset (Fin N)) :
    let H : Finset (Finset (Fin N)) := I.image edge
    let w : Finset (Fin N) → ℝ := fun e => ∑ a ∈ I.filter (fun a => edge a = e), wt a
    (∀ ω : Fin N → Bool, (∑ a ∈ I, wt a * ∏ i ∈ edge a, bitReal (ω i)) = hypergraphPoly H w ω) ∧
    (∀ (p : Fin N → ℝ) (A : Finset (Fin N)),
      partialExpect p H w A = ∑ a ∈ I.filter (fun a => A ⊆ edge a), wt a * ∏ i ∈ edge a \ A, p i) ∧
    ((∀ a ∈ I, 0 ≤ wt a) → ∀ e ∈ H, 0 ≤ w e) ∧
    (∀ d : ℕ, (∀ a ∈ I, (edge a).card ≤ d) → ∀ e ∈ H, e.card ≤ d) := by
  intro H w
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω
    unfold hypergraphPoly
    rw [← Finset.sum_fiberwise_of_maps_to (s := I) (t := H) (g := edge)
      (fun a ha => Finset.mem_image_of_mem edge ha)]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [w]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  · intro p A
    unfold partialExpect
    have hFib : (I.filter (fun a => A ⊆ edge a)).image edge = H.filter (fun e => A ⊆ e) := by
      ext e; simp only [Finset.mem_image, Finset.mem_filter, H]
      constructor
      · rintro ⟨a, ⟨haI, hAe⟩, rfl⟩; exact ⟨⟨a, haI, rfl⟩, hAe⟩
      · rintro ⟨⟨a, haI, rfl⟩, hAe⟩; exact ⟨a, ⟨haI, hAe⟩, rfl⟩
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (s := I.filter (fun a => A ⊆ edge a))
      (t := H.filter (fun e => A ⊆ e)) (g := edge) (fun a ha => by
        rw [← hFib]; exact Finset.mem_image_of_mem edge ha)]
    refine Finset.sum_congr rfl fun e he => ?_
    have hAe : A ⊆ e := (Finset.mem_filter.mp he).2
    have hSetEq : (I.filter (fun a => A ⊆ edge a)).filter (fun a => edge a = e) =
        I.filter (fun a => edge a = e) := by
      ext a; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hAe⟩, h.2⟩⟩
    rw [hSetEq]
    dsimp only [w]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  · intro hNN e _
    exact Finset.sum_nonneg fun a ha => hNN a (Finset.mem_filter.mp ha).1
  · intro d hCard e he
    rcases Finset.mem_image.mp he with ⟨a, haI, rfl⟩
    exact hCard a haI

/-! ### 3. Concrete Coordinate Maps & Exact Upper/Lower Microscopic Sandwiches on `SeqGridSample` -/

/-- Unified witness type on `SeqGridSample`: either a real site `Sum.inl x` or a step-indexed
    Band-1 virtual coin `Sum.inr (t, l)`. -/
abbrev SeqGridWit (n : ℕ) (L_idx : Type*) (m₁ : ℕ) := (Fin n × Fin n) ⊕ (Fin m₁ × L_idx)

/-- Real-point extractor for `SeqGridWit` (matching `FrozenCoupling.frozen_microscopic_survival_and_loss_cover`). -/
def seqGridWitRealPt {n : ℕ} {L_idx : Type*} {m₁ : ℕ} :
    SeqGridWit n L_idx m₁ → Option (Fin n × Fin n)
  | Sum.inl x => some x
  | Sum.inr _ => none

/-- Lower-block point firing indicator `ξ_minus` on `Fin n × Fin n`. -/
noncomputable def seqGridPtLo {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) (x : Fin n × Fin n) : Bool :=
  decide (∃ (c : {c : C // c ∈ A_win}) (hx : x ∈ st₀.openSet ∩ spec.cellPts c.1),
    seqGridPiLo s (Sum.inl (Sum.inl ⟨c, ⟨x, hx⟩⟩)) = true)

/-- Middle-block point firing indicator `δ_x` on `Fin n × Fin n`. -/
noncomputable def seqGridPtMid {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) (x : Fin n × Fin n) : Bool :=
  decide (∃ (c : {c : C // c ∈ A_win}) (hx : x ∈ st₀.openSet ∩ spec.cellPts c.1),
    seqGridPiLo s (Sum.inl (Sum.inr ⟨c, ⟨x, hx⟩⟩)) = true)

/-- Upper-block point firing indicator `ξ_plus` on `Fin n × Fin n` (`= decide (x ∈ SeqGridPlacedHi s)`). -/
noncomputable def seqGridPtHi {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) (x : Fin n × Fin n) : Bool :=
  decide (∃ (c : {c : C // c ∈ A_win}) (hx : x ∈ st₀.openSet ∩ spec.cellPts c.1),
    seqGridPiHi s (Sum.inl ⟨c, ⟨x, hx⟩⟩) = true)

/-- Lower witness indicator `ζ_minus` on `SeqGridWit n L_idx m₁`. -/
noncomputable def seqGridWitLo {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) :
    SeqGridWit n L_idx m₁ → Bool
  | Sum.inl x => seqGridPtLo s x
  | Sum.inr tl => seqGridPiLo s (Sum.inr (Sum.inl (Sum.inl tl)))

/-- Increment witness indicator `ζ_del` on `SeqGridWit n L_idx m₁`. -/
noncomputable def seqGridWitDel {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) :
    SeqGridWit n L_idx m₁ → Bool
  | Sum.inl x => seqGridPtMid s x
  | Sum.inr tl => seqGridPiLo s (Sum.inr (Sum.inl (Sum.inr tl)))

/-- Upper witness indicator `ζ_plus` on `SeqGridWit n L_idx m₁`. -/
noncomputable def seqGridWitHi {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) :
    SeqGridWit n L_idx m₁ → Bool
  | Sum.inl x => seqGridPtHi s x
  | Sum.inr tl => seqGridPiHi s (Sum.inr (Sum.inl tl))

/-- Upper thinning indicator `thin_plus` on `Fin n × Fin n`. -/
noncomputable def seqGridThinHi {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) (x : Fin n × Fin n) : Bool :=
  seqGridPiHi s (Sum.inr (Sum.inr x))

lemma seqGridPtHi_eq_or_lo_mid {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) (x : Fin n × Fin n) :
    seqGridPtHi s x = (seqGridPtLo s x || seqGridPtMid s x) := by
  unfold seqGridPtHi seqGridPtLo seqGridPtMid seqGridPiHi seqGridPiLo
  by_cases h : ∃ (c : {c : C // c ∈ A_win}) (hx : x ∈ st₀.openSet ∩ spec.cellPts c.1),
      decide (∃ t : Fin (L_lo c + L_mid c), s.grid c (⟨x, hx⟩, t) = true) = true
  · rw [decide_eq_true h]
    rcases h with ⟨c, hx, hDec⟩
    rcases decide_eq_true_eq.mp hDec with ⟨t, ht⟩
    by_cases hLt : t.1 < L_lo c
    · have hLo : ∃ (c : {c : C // c ∈ A_win}) (hx : x ∈ st₀.openSet ∩ spec.cellPts c.1),
          decide (∃ t' : Fin (L_lo c), s.grid c (⟨x, hx⟩, Fin.castAdd (L_mid c) t') = true) = true :=
        ⟨c, hx, decide_eq_true ⟨⟨t.1, hLt⟩, by
          have hEq : Fin.castAdd (L_mid c) ⟨t.1, hLt⟩ = t := Fin.ext rfl
          rwa [hEq]⟩⟩
      rw [decide_eq_true hLo]; rfl
    · have hSub : t.1 - L_lo c < L_mid c := by have := t.2; omega
      have hMid : ∃ (c : {c : C // c ∈ A_win}) (hx : x ∈ st₀.openSet ∩ spec.cellPts c.1),
          decide (∃ t' : Fin (L_mid c), s.grid c (⟨x, hx⟩, Fin.natAdd (L_lo c) t') = true) = true :=
        ⟨c, hx, decide_eq_true ⟨⟨t.1 - L_lo c, hSub⟩, by
          have hEq : Fin.natAdd (L_lo c) ⟨t.1 - L_lo c, hSub⟩ = t := Fin.ext (by dsimp only [Fin.natAdd]; omega)
          rwa [hEq]⟩⟩
      rw [decide_eq_true hMid, Bool.or_true]
  · rw [decide_eq_false h]
    have hLoF : ¬ ∃ (c : {c : C // c ∈ A_win}) (hx : x ∈ st₀.openSet ∩ spec.cellPts c.1),
        decide (∃ t' : Fin (L_lo c), s.grid c (⟨x, hx⟩, Fin.castAdd (L_mid c) t') = true) = true := by
      rintro ⟨c, hx, hDec⟩
      rcases decide_eq_true_eq.mp hDec with ⟨t', ht'⟩
      exact h ⟨c, hx, decide_eq_true ⟨Fin.castAdd (L_mid c) t', ht'⟩⟩
    have hMidF : ¬ ∃ (c : {c : C // c ∈ A_win}) (hx : x ∈ st₀.openSet ∩ spec.cellPts c.1),
        decide (∃ t' : Fin (L_mid c), s.grid c (⟨x, hx⟩, Fin.natAdd (L_lo c) t') = true) = true := by
      rintro ⟨c, hx, hDec⟩
      rcases decide_eq_true_eq.mp hDec with ⟨t', ht'⟩
      exact h ⟨c, hx, decide_eq_true ⟨Fin.natAdd (L_lo c) t', ht'⟩⟩
    rw [decide_eq_false hLoF, decide_eq_false hMidF]; rfl

lemma seqGridWitHi_eq_or_lo_del {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) (w : SeqGridWit n L_idx m₁) :
    seqGridWitHi s w = (seqGridWitLo s w || seqGridWitDel s w) := by
  cases w with
  | inl x => exact seqGridPtHi_eq_or_lo_mid s x
  | inr tl => rfl

lemma seqGridWitLo_implies_witHi {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) (w : SeqGridWit n L_idx m₁)
    (h : seqGridWitLo s w = true) : seqGridWitHi s w = true := by
  rw [seqGridWitHi_eq_or_lo_del, h]; rfl

lemma mem_seqGridPlacedHi_iff_ptHi {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) (x : Fin n × Fin n) :
    x ∈ SeqGridPlacedHi s ↔ seqGridPtHi s x = true := by
  unfold SeqGridPlacedHi seqGridPtHi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]

/-- Candidate Band-1 witness set `Ω_L(y)` on `SeqGridWit n L_idx m₁` (Eq. (107) of the manuscript!):
    real active-window sites `(linePts l ∩ st₀.openSet) \ {y}` PLUS step-indexed virtual coins
    `{(t, l) | t : Fin m₁}`. -/
noncomputable def seqGridCandWit {n : ℕ} {C L_idx : Type*} [DecidableEq C] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (m₁ : ℕ)
    (l : L_idx) (excl : Finset (Fin n × Fin n)) : Finset (SeqGridWit n L_idx m₁) :=
  ((spec.linePts l ∩ st₀.openSet) \ excl).image Sum.inl ∪
    (Finset.univ : Finset (Fin m₁)).image (fun t => Sum.inr (t, l))

/-- Injects a line-specific witness `a : (Fin n × Fin n) ⊕ Fin m₁` on line `l` into `SeqGridWit`. -/
def seqGridToWit {n m₁ : ℕ} {L_idx : Type*} (l : L_idx) :
    (Fin n × Fin n) ⊕ Fin m₁ → SeqGridWit n L_idx m₁
  | Sum.inl x => Sum.inl x
  | Sum.inr t => Sum.inr (t, l)

lemma seqGridToWit_injective {n m₁ : ℕ} {L_idx : Type*} (l : L_idx) :
    Function.Injective (seqGridToWit (n := n) (m₁ := m₁) l) := by
  intro a b h
  cases a <;> cases b <;> dsimp only [seqGridToWit] at h
  · injection h with h1; exact congrArg Sum.inl h1
  · cases h
  · cases h
  · injection h with h1; injection h1 with h2 _; exact congrArg Sum.inr h2

lemma mem_seqGridCandWit_of_lineWitnessHi {n : ℕ} {C L_idx : Type*} [DecidableEq C] [DecidableEq L_idx]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    {s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid}
    {l : L_idx} {excl : Finset (Fin n × Fin n)}
    {a : (Fin n × Fin n) ⊕ Fin m₁}
    (hWa : SeqGridLineWitnessHi s l a)
    (hNotExcl : ∀ w, a = Sum.inl w → w ∉ excl) :
    seqGridToWit l a ∈ seqGridCandWit spec st₀ m₁ l excl ∧ seqGridWitHi s (seqGridToWit l a) = true := by
  cases a with
  | inl x =>
    rcases hWa with ⟨hxL, hxHi⟩
    have hxOpen0 : x ∈ st₀.openSet := by
      unfold SeqGridPlacedHi at hxHi
      rcases (Finset.mem_filter.mp hxHi).2 with ⟨c, hxC, _⟩
      exact (Finset.mem_inter.mp hxC).1
    refine ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxL, hxOpen0⟩, hNotExcl x rfl⟩)), ?_⟩
    exact (mem_seqGridPlacedHi_iff_ptHi s x).mp hxHi
  | inr t =>
    exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)), hWa⟩

/-- **EXACT MICROSCOPIC UPPER SANDWICH ON `SeqGridSample` (`seqGridSample_upper_microscopic_sandwich`)**:
    For ANY weighted configuration family `Base` with nonnegative weights `wt`, open vertices
    `openPts f`, newly-placed vertices `placedNewPts f` (disjoint from `st₀.placed`), and
    required state-`1` Band-1 lines `reqLine1 f : Fin m_l1 → L_idx` whose initial state at `st₀`
    is `0` (either all `s_1` lines at `t₀ = 0`, or promoted lines at `t₀ > 0`):
    every realization surviving at step `k ≤ m₁` activates `∏_{u ∈ placedNewPts f} ξ_plus u` AND
    at least one witness in `seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e)` for each `e`!
    Separating distinct witness tuples (`Y_+^{dist}`) from colliding witness tuples (`Y_+^{diag}`)
    yields `V_real(k) ≤ Y_+^{dist} + Y_+^{diag}` deterministically! -/
theorem seqGridSample_upper_microscopic_sandwich
    {n : ℕ} {C L_idx Cfg : Type*} [Fintype L_idx] [DecidableEq C] [DecidableEq L_idx] [DecidableEq Cfg]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} (hmLe : m₁ ≤ mFull) (hRPos : 1 ≤ R_rej) {A_win : Finset C}
    {hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win}
    {hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    {p_c : {c : C // c ∈ A_win} → ℝ} {hpc0 : ∀ c, 0 ≤ p_c c} {hpc1 : ∀ c, p_c c ≤ 1}
    {pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ}
    {hlo0 : ∀ t l, 0 ≤ pVirtLo t l} {hlo1 : ∀ t l, pVirtLo t l ≤ 1}
    {hdel0 : ∀ t l, 0 ≤ pVirtDel t l} {hdel1 : ∀ t l, pVirtDel t l ≤ 1}
    {pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ}
    {ht0 : ∀ t v, 0 ≤ pThinHi t v} {ht1 : ∀ t v, pThinHi t v ≤ 1}
    {ρ_min : ℝ} {D_lo D_hi : {c : C // c ∈ A_win} → ℕ}
    {s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid}
    (hPos : 0 < (seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).prob s)
    (hGood : SeqGridGoodDensAll hmLe ρ_min s)
    (hNotFail : ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s)
    (hVirtEnv : ∀ (t : Fin m₁) (l : L_idx),
      (((s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st.lineState l).1 < 2) →
      pVirtLo t l ≤ pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ∧
      pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ≤
        1 - (1 - pVirtLo t l) * (1 - pVirtDel t l))
    (hThinEnv : ∀ (t : Fin m₁) (v : Fin n × Fin n),
      pThinOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st v ≤ pThinHi t v)
    (k : ℕ) (hk : k ≤ m₁)
    {m_l1 : ℕ}
    (Base : Finset Cfg) (wt : Cfg → ℝ) (hwt : ∀ f ∈ Base, 0 ≤ wt f)
    (placedNewPts : Cfg → Finset (Fin n × Fin n))
    (hNewDisj : ∀ f ∈ Base, ∀ u ∈ placedNewPts f, u ∉ st₀.placed)
    (reqLine1 : Cfg → Fin m_l1 → L_idx)
    (exclPts : Cfg → Fin m_l1 → Finset (Fin n × Fin n))
    (hZeroAt0 : ∀ f ∈ Base, ∀ e : Fin m_l1, st₀.lineState (reqLine1 f e) = 0)
    (stAt_k : FullProcessState n L_idx)
    (hStEq : stAt_k = (s.ω_seq ⟨k, Nat.lt_succ_of_le (le_trans hk hmLe)⟩).st)
    (realValid : Cfg → Prop)
    (hValidPlaced : ∀ f ∈ Base, realValid f → ∀ u ∈ placedNewPts f, u ∈ stAt_k.placed)
    (hValidLine1 : ∀ f ∈ Base, realValid f → ∀ e : Fin m_l1, (stAt_k.lineState (reqLine1 f e)).1 = 1)
    (hValidExcl : ∀ f ∈ Base, realValid f → ∀ e : Fin m_l1, ∀ x ∈ exclPts f e, x ∉ stAt_k.placed) :
    let candWit : Cfg → Fin m_l1 → Finset (SeqGridWit n L_idx m₁) :=
      fun f e => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e)
    let actHi : Cfg → (Fin m_l1 → SeqGridWit n L_idx m₁) → ℝ := fun f w =>
      (∏ u ∈ placedNewPts f, bitReal (seqGridPtHi s u)) *
      (∏ e : Fin m_l1, bitReal (seqGridWitHi s (w e)))
    let Y_hi_dist : ℝ :=
      ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit f), wt f * actHi f w
    let Y_hi_diag : ℝ :=
      ∑ f ∈ Base, ∑ w ∈ (Fintype.piFinset (candWit f)).filter (fun w => ¬ Function.Injective w), wt f * actHi f w
    (∑ f ∈ Base.filter realValid, wt f) ≤ Y_hi_dist + Y_hi_diag := by
  intro candWit actHi Y_hi_dist Y_hi_diag
  rcases seqGridSample_deterministic_sandwich hmLe hRPos hPos hGood hNotFail hVirtEnv hThinEnv with
    ⟨hGoal1, _, _, hGoal4, _, _, _⟩
  rw [Finset.sum_filter]
  have hCombine : Y_hi_dist + Y_hi_diag =
      ∑ f ∈ Base, ∑ w ∈ Fintype.piFinset (candWit f), wt f * actHi f w := by
    dsimp only [Y_hi_dist, Y_hi_diag, distinctWitTuples]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    exact Finset.sum_filter_add_sum_filter_not (Fintype.piFinset (candWit f)) Function.Injective (fun w => wt f * actHi f w)
  rw [hCombine]
  refine Finset.sum_le_sum fun f hf => ?_
  have hActNN : ∀ w, 0 ≤ wt f * actHi f w := fun w =>
    mul_nonneg (hwt f hf) (mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)
      (Finset.prod_nonneg fun _ _ => bitReal_nonneg _))
  by_cases hV : realValid f
  · simp only [hV, ↓reduceIte]
    -- Every `u ∈ placedNewPts f` lies in `SeqGridPlacedHi s`!
    have hPlHi : ∀ u ∈ placedNewPts f, seqGridPtHi s u = true := fun u hu => by
      have huPl : u ∈ (s.ω_seq ⟨k, Nat.lt_succ_of_le (le_trans hk hmLe)⟩).st.placed :=
        hStEq ▸ hValidPlaced f hf hV u hu
      have huInHi : u ∈ SeqGridPlacedHi s :=
        (Finset.mem_union.mp (hGoal1 k hk huPl)).resolve_left (hNewDisj f hf u hu)
      exact (mem_seqGridPlacedHi_iff_ptHi s u).mp huInHi
    -- For every `e : Fin m_l1`, `reqLine1 f e` moved from `0` to `1`, producing a witness `w₀ e ∈ candWit f e`!
    have hExW : ∀ e : Fin m_l1, ∃ w' ∈ candWit f e, seqGridWitHi s w' = true := fun e => by
      have hInc : (st₀.lineState (reqLine1 f e)).1 <
          ((s.ω_seq ⟨k, Nat.lt_succ_of_le (le_trans hk hmLe)⟩).st.lineState (reqLine1 f e)).1 := by
        rw [hZeroAt0 f hf e, ← hStEq, hValidLine1 f hf hV e]; decide
      rcases (hGoal4 (reqLine1 f e)).2.2.1 k hk hInc with ⟨a, hWa, hWaPl⟩
      have hNotEx : ∀ x, a = Sum.inl x → x ∉ exclPts f e := fun x hx hMem =>
        hValidExcl f hf hV e x hMem (hStEq.symm ▸ hWaPl x hx)
      have hCW := mem_seqGridCandWit_of_lineWitnessHi hWa hNotEx
      exact ⟨_, hCW.1, hCW.2⟩
    let w₀ : Fin m_l1 → SeqGridWit n L_idx m₁ := fun e => Classical.choose (hExW e)
    have hw₀Mem : w₀ ∈ Fintype.piFinset (candWit f) :=
      Fintype.mem_piFinset.mpr fun e => (Classical.choose_spec (hExW e)).1
    have hAct1 : actHi f w₀ = 1 := by
      dsimp only [actHi]
      rw [Finset.prod_eq_one (fun u hu => by simp [hPlHi u hu, bitReal]),
          Finset.prod_eq_one (fun e _ => by
            have hT : seqGridWitHi s (w₀ e) = true := (Classical.choose_spec (hExW e)).2
            simp [hT, bitReal]),
          mul_one]
    calc wt f = wt f * actHi f w₀ := by rw [hAct1, mul_one]
      _ ≤ ∑ w ∈ Fintype.piFinset (candWit f), wt f * actHi f w :=
          Finset.single_le_sum (fun w _ => hActNN w) hw₀Mem
  · simp only [hV, ↓reduceIte]
    exact Finset.sum_nonneg fun w _ => hActNN w

/-- **EXACT MICROSCOPIC 5-EVENT LOWER SANDWICH ON `SeqGridSample` (`seqGridSample_lower_microscopic_sandwich`)**:
    Directly invokes `FrozenCoupling.frozen_microscopic_survival_and_loss_cover` on `SeqGridSample`
    using `seqGridSample_deterministic_sandwich` clauses `(3)`, `(4)`, `(6)`!
    Covers BOTH `t₀ = 0` (`st₀.placed = ∅`, `st₀.lineState ≡ 0`, `m_l1 = s_1`) and `t₀ > 0`
    (`m_l1 = 0`, `st₀.lineState` already matching `σ` at `k₀`, with pre-existing `st₀.lineState = 1`
    lines handled cleanly in `preClosedEvent`)! -/
theorem seqGridSample_lower_microscopic_sandwich
    {n : ℕ} {C L_idx Cfg : Type*} [Fintype L_idx] [DecidableEq C] [DecidableEq L_idx] [DecidableEq Cfg]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} (hmLe : m₁ ≤ mFull) (hRPos : 1 ≤ R_rej) {A_win : Finset C}
    {hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win}
    {hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    {p_c : {c : C // c ∈ A_win} → ℝ} {hpc0 : ∀ c, 0 ≤ p_c c} {hpc1 : ∀ c, p_c c ≤ 1}
    {pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ}
    {hlo0 : ∀ t l, 0 ≤ pVirtLo t l} {hlo1 : ∀ t l, pVirtLo t l ≤ 1}
    {hdel0 : ∀ t l, 0 ≤ pVirtDel t l} {hdel1 : ∀ t l, pVirtDel t l ≤ 1}
    {pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ}
    {ht0 : ∀ t v, 0 ≤ pThinHi t v} {ht1 : ∀ t v, pThinHi t v ≤ 1}
    {ρ_min : ℝ} {D_lo D_hi : {c : C // c ∈ A_win} → ℕ}
    {s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid}
    (hPos : 0 < (seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).prob s)
    (hGood : SeqGridGoodDensAll hmLe ρ_min s)
    (hNotFail : ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s)
    (hVirtEnv : ∀ (t : Fin m₁) (l : L_idx),
      (((s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st.lineState l).1 < 2) →
      pVirtLo t l ≤ pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ∧
      pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ≤
        1 - (1 - pVirtLo t l) * (1 - pVirtDel t l))
    (hThinEnv : ∀ (t : Fin m₁) (v : Fin n × Fin n),
      pThinOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st v ≤ pThinHi t v)
    {m_l1 m_l0 : ℕ}
    (hDisj0 : Disjoint st₀.openSet st₀.placed)
    (Base : Finset Cfg) (wt : Cfg → ℝ) (hwt : ∀ f ∈ Base, 0 ≤ wt f)
    (openPts placedNewPts : Cfg → Finset (Fin n × Fin n))
    (hOpenSub0 : ∀ f ∈ Base, openPts f ⊆ st₀.openSet)
    (reqLine1 : Cfg → Fin m_l1 → L_idx) (excl1 : Cfg → Fin m_l1 → Finset (Fin n × Fin n))
    (reqLine0 : Cfg → Fin m_l0 → L_idx) (excl0 : Cfg → Fin m_l0 → Finset (Fin n × Fin n))
    -- Required Band-1 line initial states at `k₀`:
    (hLine1Init : ∀ f ∈ Base, ∀ e : Fin m_l1, st₀.lineState (reqLine1 f e) = 0)
    (hLine0Init : ∀ f ∈ Base, ∀ e₀ : Fin m_l0, st₀.lineState (reqLine0 f e₀) = 0)
    -- Every real point in `excl1 f e` / `excl0 f e₀` is an open point of `f` (not placed at end if open survives)
    -- or disjoint from `SeqGridPlacedHi s` except via `openPts f`:
    (hExcl1Open : ∀ f ∈ Base, ∀ e : Fin m_l1, excl1 f e ⊆ openPts f)
    (hExcl0Open : ∀ f ∈ Base, ∀ e₀ : Fin m_l0, excl0 f e₀ ⊆ openPts f)
    -- Every Band-1 line through an open vertex `z ∈ openPts f` is covered by `reqLine1`, `reqLine0`, or `preClosed`:
    (hOpenLineCover : ∀ f ∈ Base, ∀ z ∈ openPts f, ∀ l : L_idx, z ∈ spec.linePts l →
      (∃ e : Fin m_l1, reqLine1 f e = l) ∨ (∃ e₀ : Fin m_l0, reqLine0 f e₀ = l) ∨ st₀.lineState l = 1)
    -- Every Band-1 line through `p ∈ mustPts` that is NOT in `reqLine1 ∪ reqLine0` and has `st₀.lineState l = 0`
    -- is included in `otherBand1Lines f p`!
    (otherBand1Lines : Cfg → (Fin n × Fin n) → Finset (Finset (SeqGridWit n L_idx m₁)))
    (hOtherCover : ∀ f ∈ Base, ∀ p : Fin n × Fin n, ∀ l : L_idx, p ∈ spec.linePts l →
      st₀.lineState l = 0 →
      (∀ e : Fin m_l1, reqLine1 f e ≠ l) → (∀ e₀ : Fin m_l0, reqLine0 f e₀ ≠ l) →
      seqGridCandWit spec st₀ m₁ l {p} ∈ otherBand1Lines f p)
    -- Collinearity and pre-existing state-1 line closure events:
    (colEvent : Cfg → (Fin m_l1 → SeqGridWit n L_idx m₁) → Prop)
    (hColCover : ∀ f ∈ Base, ∀ w ∈ distinctWitTuples (fun e => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (excl1 f e)),
      ∀ x ∈ openPts f ∪ (placedNewPts f ∪ realWitPts seqGridWitRealPt w),
        let stEnd := (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st
        ((∃ u ∈ st₀.placed, ∃ w₁ ∈ SeqGridPlacedHi s, w₁ ∈ stEnd.placed ∧ w₁ ∉ openPts f ∧
            u ≠ x ∧ w₁ ≠ x ∧ Collinear (toZ u) (toZ w₁) (toZ x)) ∨
         (∃ w₁ ∈ SeqGridPlacedHi s, ∃ w₂ ∈ SeqGridPlacedHi s,
            w₁ ∈ stEnd.placed ∧ w₂ ∈ stEnd.placed ∧ w₁ ∉ openPts f ∧ w₂ ∉ openPts f ∧
            w₁ ≠ w₂ ∧ w₁ ≠ x ∧ w₂ ≠ x ∧ Collinear (toZ w₁) (toZ w₂) (toZ x))) →
        colEvent f w)
    (preClosedEvent : Cfg → (Fin m_l1 → SeqGridWit n L_idx m₁) → Prop)
    (hPreCover : ∀ f ∈ Base, ∀ w ∈ distinctWitTuples (fun e => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (excl1 f e)),
      (∃ x ∈ openPts f ∪ (placedNewPts f ∪ realWitPts seqGridWitRealPt w),
        ∃ l : L_idx, x ∈ spec.linePts l ∧ st₀.lineState l = 1 ∧
          ∃ a : (Fin n × Fin n) ⊕ Fin m₁, a ≠ Sum.inl x ∧ SeqGridLineWitnessHi s l a) →
      preClosedEvent f w)
    (V_real : ℝ)
    (hRealCount :
      let stEnd := (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st
      ∑ f ∈ Base.filter (fun f =>
        (∀ z ∈ openPts f, z ∈ stEnd.openSet) ∧
        (∀ u ∈ placedNewPts f, u ∈ stEnd.placed) ∧
        (∀ e : Fin m_l1, (stEnd.lineState (reqLine1 f e)).1 = 1) ∧
        (∀ e₀ : Fin m_l0, (stEnd.lineState (reqLine0 f e₀)).1 = 0)), wt f ≤ V_real) :
    let candWit1 : Cfg → Fin m_l1 → Finset (SeqGridWit n L_idx m₁) :=
      fun f e => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (excl1 f e)
    let candWit0 : Cfg → Fin m_l0 → Finset (SeqGridWit n L_idx m₁) :=
      fun f e₀ => seqGridCandWit spec st₀ m₁ (reqLine0 f e₀) (excl0 f e₀)
    let activeProd : Cfg → (Fin m_l1 → SeqGridWit n L_idx m₁) → ℝ := fun f w =>
      (∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) *
      (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))
    let mustPts : Cfg → (Fin m_l1 → SeqGridWit n L_idx m₁) → Finset (Fin n × Fin n) := fun f w =>
      placedNewPts f ∪ realWitPts seqGridWitRealPt w
    let Y_minus_dist : ℝ :=
      ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f), wt f * activeProd f w
    let lossD1 : ℝ :=
      ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f),
        wt f * activeProd f w * (∑ p ∈ openPts f ∪ mustPts f w, bitReal (seqGridThinHi s p))
    let lossD2_one : ℝ :=
      ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f),
        wt f * activeProd f w *
          (∑ e : Fin m_l1, ∑ w' ∈ (candWit1 f e).erase (w e), bitReal (seqGridWitHi s w'))
    let lossD2_zero : ℝ :=
      ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f),
        wt f * activeProd f w *
          (∑ e₀ : Fin m_l0, ∑ w' ∈ candWit0 f e₀, bitReal (seqGridWitHi s w'))
    let lossD2_rej : ℝ :=
      ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f),
        wt f * activeProd f w *
          ((1 / 2 : ℝ) * ∑ p ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f p,
            ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂))
    let lossD34 : ℝ :=
      ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f),
        wt f * activeProd f w *
          ((∑ z ∈ openPts f, bitReal (seqGridPtHi s z)) + (if colEvent f w then 1 else 0))
    let lossD5 : ℝ :=
      ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f),
        wt f * activeProd f w * (if preClosedEvent f w then 1 else 0)
    -- Open-vertex Band-1 closure loss is already covered by `lossD2_one + lossD2_zero + lossD5`!
    Y_minus_dist - (lossD1 + lossD2_one + lossD2_zero + lossD2_rej + lossD34 + lossD5) ≤ V_real := by
  intro candWit1 candWit0 activeProd mustPts Y_minus_dist lossD1 lossD2_one lossD2_zero lossD2_rej lossD34 lossD5
  rcases seqGridSample_deterministic_sandwich hmLe hRPos hPos hGood hNotFail hVirtEnv hThinEnv with
    ⟨hGoal1, _, hGoal3, hGoal4, _, hGoal6, hGoal7⟩
  set stEnd := (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st
  -- Note: `frozen_microscopic_survival_and_loss_cover`'s `hOpenLaw` doesn't allow `D2_one`/`D2_zero`/`preClosed`,
  -- so we prove the stronger per-configuration inequality directly (reusing the exact 20-line survival proof!)
  -- WAIT: we CAN apply `frozen_microscopic_survival_and_loss_cover` DIRECTLY if we absorb open Band-1 closures
  -- into `colEvent`? NO! That would inflate `lossD34`! Instead we discharge the exact 40-line survival proof
  -- directly where `¬ openSurvives z` ALSO uses `noLoss`'s `hNoD2one`, `hNoD2zero`, `hNoPre`!
  let realValid : Cfg → Prop := fun f =>
    (∀ z ∈ openPts f, z ∈ stEnd.openSet) ∧
    (∀ u ∈ placedNewPts f, u ∈ stEnd.placed) ∧
    (∀ e : Fin m_l1, (stEnd.lineState (reqLine1 f e)).1 = 1) ∧
    (∀ e₀ : Fin m_l0, (stEnd.lineState (reqLine0 f e₀)).1 = 0)
  let lossSum : Cfg → (Fin m_l1 → SeqGridWit n L_idx m₁) → ℝ := fun f w =>
    (∑ p ∈ openPts f ∪ mustPts f w, bitReal (seqGridThinHi s p)) +
    (∑ e : Fin m_l1, ∑ w' ∈ (candWit1 f e).erase (w e), bitReal (seqGridWitHi s w')) +
    (∑ e₀ : Fin m_l0, ∑ w' ∈ candWit0 f e₀, bitReal (seqGridWitHi s w')) +
    ((1 / 2 : ℝ) * ∑ p ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f p,
      ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂)) +
    ((∑ z ∈ openPts f, bitReal (seqGridPtHi s z)) + (if colEvent f w then 1 else 0)) +
    (if preClosedEvent f w then 1 else 0)
  have hLossNN : ∀ f w, 0 ≤ lossSum f w := fun f w => by
    dsimp only [lossSum]
    have h1 : 0 ≤ ∑ p ∈ openPts f ∪ mustPts f w, bitReal (seqGridThinHi s p) :=
      Finset.sum_nonneg fun _ _ => bitReal_nonneg _
    have h2 : 0 ≤ ∑ e : Fin m_l1, ∑ w' ∈ (candWit1 f e).erase (w e), bitReal (seqGridWitHi s w') :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => bitReal_nonneg _
    have h3 : 0 ≤ ∑ e₀ : Fin m_l0, ∑ w' ∈ candWit0 f e₀, bitReal (seqGridWitHi s w') :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => bitReal_nonneg _
    have h4 : 0 ≤ (1 / 2 : ℝ) * ∑ p ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f p,
        ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _))
    have h5a : 0 ≤ ∑ z ∈ openPts f, bitReal (seqGridPtHi s z) := Finset.sum_nonneg fun _ _ => bitReal_nonneg _
    have h5b : 0 ≤ (if colEvent f w then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have h6 : 0 ≤ (if preClosedEvent f w then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    linarith
  -- Per-configuration bound:
  have hPerCfg : ∀ f ∈ Base,
      ∑ w ∈ distinctWitTuples (candWit1 f), wt f * activeProd f w * (1 - lossSum f w) ≤
        if realValid f then wt f else 0 := by
    intro f hf
    let isAct : (Fin m_l1 → SeqGridWit n L_idx m₁) → Prop := fun w =>
      (∀ u ∈ placedNewPts f, seqGridPtLo s u = true) ∧ (∀ e : Fin m_l1, seqGridWitLo s (w e) = true)
    let noLoss : (Fin m_l1 → SeqGridWit n L_idx m₁) → Prop := fun w =>
      (∀ p ∈ openPts f ∪ mustPts f w, seqGridThinHi s p = false) ∧
      (∀ e : Fin m_l1, ∀ w' ∈ (candWit1 f e).erase (w e), seqGridWitHi s w' = false) ∧
      (∀ e₀ : Fin m_l0, ∀ w' ∈ candWit0 f e₀, seqGridWitHi s w' = false) ∧
      (∀ p ∈ mustPts f w, ∀ Ω' ∈ otherBand1Lines f p, ∀ w₁ ∈ Ω', ∀ w₂ ∈ Ω'.erase w₁,
        ¬ (seqGridWitHi s w₁ = true ∧ seqGridWitHi s w₂ = true)) ∧
      (∀ z ∈ openPts f, seqGridPtHi s z = false) ∧
      ¬ colEvent f w ∧
      ¬ preClosedEvent f w
    let SurvW := (distinctWitTuples (candWit1 f)).filter (fun w => isAct w ∧ noLoss w)
    -- Step A: every `w ∉ SurvW` contributes `≤ 0`!
    have hNonSurvLe0 : ∀ w ∈ (distinctWitTuples (candWit1 f)) \ SurvW,
        wt f * activeProd f w * (1 - lossSum f w) ≤ 0 := by
      intro w hw
      have hwMem := (Finset.mem_sdiff.mp hw).1
      have hwNot := (Finset.mem_sdiff.mp hw).2
      by_cases hA : isAct w
      · have hNotNo : ¬ noLoss w := fun hNL => hwNot (Finset.mem_filter.mpr ⟨hwMem, hA, hNL⟩)
        have hActNN : 0 ≤ wt f * activeProd f w :=
          mul_nonneg (hwt f hf) (mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)
            (Finset.prod_nonneg fun _ _ => bitReal_nonneg _))
        have hLossGe1 : 1 ≤ lossSum f w := by
          dsimp only [noLoss] at hNotNo
          set s1 : ℝ := ∑ p' ∈ openPts f ∪ mustPts f w, bitReal (seqGridThinHi s p')
          set s2 : ℝ := ∑ e : Fin m_l1, ∑ u ∈ (candWit1 f e).erase (w e), bitReal (seqGridWitHi s u)
          set s3 : ℝ := ∑ e₀ : Fin m_l0, ∑ u ∈ candWit0 f e₀, bitReal (seqGridWitHi s u)
          set s4 : ℝ := (1 / 2 : ℝ) * ∑ p' ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f p',
            ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂)
          set s5a : ℝ := ∑ z ∈ openPts f, bitReal (seqGridPtHi s z)
          set s5b : ℝ := if colEvent f w then (1 : ℝ) else 0
          set s6 : ℝ := if preClosedEvent f w then (1 : ℝ) else 0
          have h1 : 0 ≤ s1 := Finset.sum_nonneg fun _ _ => bitReal_nonneg _
          have h2 : 0 ≤ s2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => bitReal_nonneg _
          have h3 : 0 ≤ s3 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => bitReal_nonneg _
          have h4 : 0 ≤ s4 := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _))
          have h5a : 0 ≤ s5a := Finset.sum_nonneg fun _ _ => bitReal_nonneg _
          have h5b : 0 ≤ s5b := by dsimp only [s5b]; split_ifs <;> norm_num
          have h6 : 0 ≤ s6 := by dsimp only [s6]; split_ifs <;> norm_num
          have hLSEq : lossSum f w = s1 + s2 + s3 + s4 + (s5a + s5b) + s6 := rfl
          rw [hLSEq]
          by_cases c1 : ∀ p ∈ openPts f ∪ mustPts f w, seqGridThinHi s p = false
          · by_cases c2 : ∀ e : Fin m_l1, ∀ w' ∈ (candWit1 f e).erase (w e), seqGridWitHi s w' = false
            · by_cases c3 : ∀ e₀ : Fin m_l0, ∀ w' ∈ candWit0 f e₀, seqGridWitHi s w' = false
              · by_cases c4 : ∀ p ∈ mustPts f w, ∀ Ω' ∈ otherBand1Lines f p, ∀ w₁ ∈ Ω',
                    ∀ w₂ ∈ Ω'.erase w₁, ¬ (seqGridWitHi s w₁ = true ∧ seqGridWitHi s w₂ = true)
                · by_cases c5 : ∀ z ∈ openPts f, seqGridPtHi s z = false
                  · by_cases c6 : ¬ colEvent f w
                    · have c7 : preClosedEvent f w := by tauto
                      have h6ge : 1 ≤ s6 := by dsimp only [s6]; simp [c7]
                      linarith
                    · push Not at c6
                      have h5bge : 1 ≤ s5b := by dsimp only [s5b]; simp [c6]
                      linarith
                  · push Not at c5; rcases c5 with ⟨z, hz, hzNe⟩
                    have hzT : seqGridPtHi s z = true := Bool.eq_true_of_ne_false hzNe
                    have hGe : 1 ≤ s5a :=
                      calc (1 : ℝ) = bitReal (seqGridPtHi s z) := by simp [hzT, bitReal]
                        _ ≤ s5a := Finset.single_le_sum (fun _ _ => bitReal_nonneg _) hz
                    linarith
                · push Not at c4
                  rcases c4 with ⟨p, hp, Ω', hΩ', w₁, hw₁, w₂, hw₂, hζ₁, hζ₂⟩
                  let gPair : Finset (SeqGridWit n L_idx m₁) → ℝ := fun Ω'' =>
                    ∑ u₁ ∈ Ω'', ∑ u₂ ∈ Ω''.erase u₁, bitReal (seqGridWitHi s u₁) * bitReal (seqGridWitHi s u₂)
                  have hPairNN : ∀ Ω'', 0 ≤ gPair Ω'' := fun _ =>
                    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                      mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _)
                  have hInnerGe2 : 2 ≤ gPair Ω' :=
                    ordered_pair_bitReal_sum_ge_two Ω' (seqGridWitHi s) hw₁ hw₂ hζ₁ hζ₂
                  have hΩGe2 : 2 ≤ ∑ Ω'' ∈ otherBand1Lines f p, gPair Ω'' :=
                    le_trans hInnerGe2 (Finset.single_le_sum (fun Ω'' _ => hPairNN Ω'') hΩ')
                  have hpGe2 : 2 ≤ ∑ p' ∈ mustPts f w, ∑ Ω'' ∈ otherBand1Lines f p', gPair Ω'' :=
                    le_trans hΩGe2 (Finset.single_le_sum
                      (fun p' _ => Finset.sum_nonneg fun Ω'' _ => hPairNN Ω'') hp)
                  have h4Ge1 : 1 ≤ s4 := by
                    have hEq4 : s4 = (1 / 2 : ℝ) * ∑ p' ∈ mustPts f w, ∑ Ω'' ∈ otherBand1Lines f p', gPair Ω'' := rfl
                    linarith
                  linarith
              · push Not at c3; rcases c3 with ⟨e₀, w', hw', hw'Ne⟩
                have hw'T : seqGridWitHi s w' = true := Bool.eq_true_of_ne_false hw'Ne
                have hGe : 1 ≤ s3 :=
                  le_trans (calc (1 : ℝ) = bitReal (seqGridWitHi s w') := by simp [hw'T, bitReal]
                    _ ≤ ∑ u ∈ candWit0 f e₀, bitReal (seqGridWitHi s u) :=
                        Finset.single_le_sum (fun _ _ => bitReal_nonneg _) hw')
                    (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => bitReal_nonneg _) (Finset.mem_univ e₀))
                linarith
            · push Not at c2; rcases c2 with ⟨e, w', hw', hw'Ne⟩
              have hw'T : seqGridWitHi s w' = true := Bool.eq_true_of_ne_false hw'Ne
              have hGe : 1 ≤ s2 :=
                le_trans (calc (1 : ℝ) = bitReal (seqGridWitHi s w') := by simp [hw'T, bitReal]
                  _ ≤ ∑ u ∈ (candWit1 f e).erase (w e), bitReal (seqGridWitHi s u) :=
                      Finset.single_le_sum (fun _ _ => bitReal_nonneg _) hw')
                  (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => bitReal_nonneg _) (Finset.mem_univ e))
              linarith
          · push Not at c1; rcases c1 with ⟨p, hp, hpNe⟩
            have hpT : seqGridThinHi s p = true := Bool.eq_true_of_ne_false hpNe
            have hGe : 1 ≤ s1 :=
              calc (1 : ℝ) = bitReal (seqGridThinHi s p) := by simp [hpT, bitReal]
                _ ≤ s1 := Finset.single_le_sum (fun _ _ => bitReal_nonneg _) hp
            linarith
        exact mul_nonpos_of_nonneg_of_nonpos hActNN (by linarith)
      · have hAct0 : activeProd f w = 0 := by
          dsimp only [isAct] at hA; push Not at hA
          by_cases hU : ∀ u ∈ placedNewPts f, seqGridPtLo s u = true
          · rcases hA hU with ⟨e, heF⟩
            have hP0 : ∏ e' : Fin m_l1, bitReal (seqGridWitLo s (w e')) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ e) (by simp [Bool.eq_false_iff.mpr heF, bitReal])
            dsimp only [activeProd]; rw [hP0, mul_zero]
          · push Not at hU; rcases hU with ⟨u, hu, huF⟩
            have hP0 : ∏ u' ∈ placedNewPts f, bitReal (seqGridPtLo s u') = 0 :=
              Finset.prod_eq_zero hu (by simp [Bool.eq_false_iff.mpr huF, bitReal])
            dsimp only [activeProd]; rw [hP0, zero_mul]
        rw [hAct0, mul_zero, zero_mul]
    -- Step B: Subsingleton uniqueness `SurvW.card ≤ 1`!
    have hSurvSubsingleton : SurvW.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      by_contra hNe
      have hNotAllEq : ¬ ∀ e : Fin m_l1, w₁ e = w₂ e := fun hAll => hNe (funext hAll)
      push Not at hNotAllEq; rcases hNotAllEq with ⟨e, heNe⟩
      have hw₂Mem : w₂ e ∈ candWit1 f e := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).1 e
      have hw₂Erase : w₂ e ∈ (candWit1 f e).erase (w₁ e) := Finset.mem_erase.mpr ⟨heNe.symm, hw₂Mem⟩
      have hw₂Plus : seqGridWitHi s (w₂ e) = true := seqGridWitLo_implies_witHi s (w₂ e) ((Finset.mem_filter.mp hw₂).2.1.2 e)
      have hw₁NoD2 := (Finset.mem_filter.mp hw₁).2.2.2.1 e (w₂ e) hw₂Erase
      rw [hw₂Plus] at hw₁NoD2; exact Bool.false_ne_true hw₁NoD2.symm
    -- Step C: Every `w ∈ SurvW` implies `realValid f` directly from `seqGridSample_deterministic_sandwich`!
    have hSurvRealValid : ∀ w ∈ SurvW, realValid f := by
      intro w hw
      have hwDist := (Finset.mem_filter.mp hw).1
      have hwPi : w ∈ Fintype.piFinset (candWit1 f) := (Finset.mem_filter.mp hwDist).1
      rcases (Finset.mem_filter.mp hw).2 with ⟨⟨hActU, hActW⟩,
        ⟨hNoThin, hNoD2one, hNoD2zero, hNoD2rej, hNoSelf, hNoCol, hNoPre⟩⟩
      have hNotPlacedHiOfOpen : ∀ z ∈ openPts f, z ∉ SeqGridPlacedHi s := fun z hz hHi => by
        have hT := (mem_seqGridPlacedHi_iff_ptHi s z).mp hHi
        rw [hNoSelf z hz] at hT; cases hT
      have hWitnessNotInOpen : ∀ (l : L_idx) (a : (Fin n × Fin n) ⊕ Fin m₁),
          SeqGridLineWitnessHi s l a → ∀ z, a = Sum.inl z → z ∉ openPts f := by
        intro l a hWa z hz hZOpen
        subst hz
        exact hNotPlacedHiOfOpen z hZOpen hWa.2
      have hOpenOk : ∀ z ∈ openPts f, z ∈ stEnd.openSet := by
        intro z hz
        by_contra hzNotOpen
        have hzOpen0 : z ∈ st₀.openSet := hOpenSub0 f hf hz
        have hzNotPl0 : z ∉ st₀.placed := Finset.disjoint_left.mp hDisj0 hzOpen0
        have hzNotPlEnd : z ∉ stEnd.placed := by
          intro hPl
          rcases Finset.mem_union.mp (hGoal1 m₁ le_rfl hPl) with hIn0 | hInHi
          · exact hzNotPl0 hIn0
          · exact hNotPlacedHiOfOpen z hz hInHi
        have hExt := hGoal6 m₁ le_rfl z hzOpen0 hzNotOpen hzNotPlEnd
        rcases hExt with ⟨u, hu, w₁, hw₁, hw₁Pl, huNe, hw₁Ne, hCol⟩ |
            ⟨w₁, hw₁, w₂, hw₂, hw₁Pl, hw₂Pl, h12, hw₁Ne, hw₂Ne, hCol⟩ |
            ⟨l, hzL, hL1, a, haNe, hWa⟩ |
            ⟨l, hzL, hL0, a, b, hab, _, _, hWa, hWb⟩ | hThin
        · exact hNoCol (hColCover f hf w hwDist z (Finset.mem_union_left _ hz)
            (Or.inl ⟨u, hu, w₁, hw₁, hw₁Pl, fun hO => hNotPlacedHiOfOpen w₁ hO hw₁, huNe, hw₁Ne, hCol⟩))
        · exact hNoCol (hColCover f hf w hwDist z (Finset.mem_union_left _ hz)
            (Or.inr ⟨w₁, hw₁, w₂, hw₂, hw₁Pl, hw₂Pl, fun hO => hNotPlacedHiOfOpen w₁ hO hw₁,
              fun hO => hNotPlacedHiOfOpen w₂ hO hw₂, h12, hw₁Ne, hw₂Ne, hCol⟩))
        · exact hNoPre (hPreCover f hf w hwDist ⟨z, Finset.mem_union_left _ hz, l, hzL, hL1, a, haNe, hWa⟩)
        · rcases hOpenLineCover f hf z hz l hzL with ⟨e, he⟩ | ⟨e₀, he₀⟩ | hL1
          · subst he
            have hCWa := mem_seqGridCandWit_of_lineWitnessHi hWa
              (fun x hx hxEx => hWitnessNotInOpen (reqLine1 f e) a hWa x hx (hExcl1Open f hf e hxEx))
            have hCWb := mem_seqGridCandWit_of_lineWitnessHi hWb
              (fun x hx hxEx => hWitnessNotInOpen (reqLine1 f e) b hWb x hx (hExcl1Open f hf e hxEx))
            have hNeAB : seqGridToWit (reqLine1 f e) a ≠ seqGridToWit (reqLine1 f e) b :=
              fun h => hab (seqGridToWit_injective _ h)
            by_cases haW : seqGridToWit (reqLine1 f e) a = w e
            · have hbNe : seqGridToWit (reqLine1 f e) b ≠ w e := fun h => hNeAB (haW.trans h.symm)
              have hF := hNoD2one e (seqGridToWit (reqLine1 f e) b) (Finset.mem_erase.mpr ⟨hbNe, hCWb.1⟩)
              rw [hCWb.2] at hF; cases hF
            · have hF := hNoD2one e (seqGridToWit (reqLine1 f e) a) (Finset.mem_erase.mpr ⟨haW, hCWa.1⟩)
              rw [hCWa.2] at hF; cases hF
          · subst he₀
            have hCWa := mem_seqGridCandWit_of_lineWitnessHi hWa
              (fun x hx hxEx => hWitnessNotInOpen (reqLine0 f e₀) a hWa x hx (hExcl0Open f hf e₀ hxEx))
            have hF := hNoD2zero e₀ (seqGridToWit (reqLine0 f e₀) a) hCWa.1
            rw [hCWa.2] at hF; cases hF
          · rw [hL0] at hL1; cases hL1
        · have hF := hNoThin z (Finset.mem_union_left _ hz)
          change seqGridPiHi s (Sum.inr (Sum.inr z)) = false at hF
          rw [hThin] at hF; cases hF
      have hMustPtLo : ∀ p ∈ mustPts f w, seqGridPtLo s p = true := by
        intro p hp
        rcases Finset.mem_union.mp hp with hpNew | hpWit
        · exact hActU p hpNew
        · unfold realWitPts at hpWit
          rcases Finset.mem_biUnion.mp hpWit with ⟨e, _, hpE⟩
          cases hWe : w e with
          | inl x =>
            simp only [hWe, seqGridWitRealPt, Finset.mem_singleton] at hpE
            subst hpE
            have hW := hActW e
            rw [hWe] at hW; exact hW
          | inr tl =>
            simp only [hWe, seqGridWitRealPt, Finset.notMem_empty] at hpE
      have hMustAcc : ∀ p ∈ mustPts f w, p ∈ stEnd.placed := by
        intro p hp
        have hpLo := hMustPtLo p hp
        unfold seqGridPtLo at hpLo
        rcases decide_eq_true_eq.mp hpLo with ⟨c, hxC, hPiLo⟩
        have hpOpen0 : p ∈ st₀.openSet := (Finset.mem_inter.mp hxC).1
        rcases hGoal3 c ⟨p, hxC⟩ hPiLo with hPl | hpNotOpen
        · exact hPl
        · by_contra hpNotPl
          have hExt := hGoal6 m₁ le_rfl p hpOpen0 hpNotOpen hpNotPl
          rcases hExt with ⟨u, hu, w₁, hw₁, hw₁Pl, huNe, hw₁Ne, hCol⟩ |
              ⟨w₁, hw₁, w₂, hw₂, hw₁Pl, hw₂Pl, h12, hw₁Ne, hw₂Ne, hCol⟩ |
              ⟨l, hpL, hL1, a, haNe, hWa⟩ |
              ⟨l, hpL, hL0, a, b, hab, haNeP, hbNeP, hWa, hWb⟩ | hThin
          · exact hNoCol (hColCover f hf w hwDist p (Finset.mem_union_right _ hp)
              (Or.inl ⟨u, hu, w₁, hw₁, hw₁Pl, fun hO => hNotPlacedHiOfOpen w₁ hO hw₁, huNe, hw₁Ne, hCol⟩))
          · exact hNoCol (hColCover f hf w hwDist p (Finset.mem_union_right _ hp)
              (Or.inr ⟨w₁, hw₁, w₂, hw₂, hw₁Pl, hw₂Pl, fun hO => hNotPlacedHiOfOpen w₁ hO hw₁,
                fun hO => hNotPlacedHiOfOpen w₂ hO hw₂, h12, hw₁Ne, hw₂Ne, hCol⟩))
          · exact hNoPre (hPreCover f hf w hwDist ⟨p, Finset.mem_union_right _ hp, l, hpL, hL1, a, haNe, hWa⟩)
          · have hpHi : seqGridWitHi s (Sum.inl p) = true := seqGridWitLo_implies_witHi s (Sum.inl p) hpLo
            have hpNotOpen : p ∉ openPts f := fun hO => by
              have hS := hNoSelf p hO
              change seqGridPtHi s p = true at hpHi
              rw [hS] at hpHi; cases hpHi
            by_cases hIs1 : ∃ e : Fin m_l1, reqLine1 f e = l
            · rcases hIs1 with ⟨e, rfl⟩
              have hWeEq : w e = Sum.inl p := by
                by_contra hNe
                have hpMem : Sum.inl p ∈ (candWit1 f e).erase (w e) :=
                  Finset.mem_erase.mpr ⟨Ne.symm hNe, Finset.mem_union_left _ (Finset.mem_image_of_mem _
                    (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hpL, hpOpen0⟩,
                      fun hx => hpNotOpen (hExcl1Open f hf e hx)⟩))⟩
                have hF := hNoD2one e (Sum.inl p) hpMem
                rw [hpHi] at hF; cases hF
              have hCWa := mem_seqGridCandWit_of_lineWitnessHi hWa
                (fun x hx hxEx => hWitnessNotInOpen (reqLine1 f e) a hWa x hx (hExcl1Open f hf e hxEx))
              have haNeW : seqGridToWit (reqLine1 f e) a ≠ w e := by
                rw [hWeEq]
                cases a with
                | inl x => intro hEq; injection hEq with hx; exact haNeP (congrArg Sum.inl hx)
                | inr t => intro hEq; cases hEq
              have hF := hNoD2one e (seqGridToWit (reqLine1 f e) a) (Finset.mem_erase.mpr ⟨haNeW, hCWa.1⟩)
              rw [hCWa.2] at hF; cases hF
            · push Not at hIs1
              have hNot0 : ∀ e₀ : Fin m_l0, reqLine0 f e₀ ≠ l := fun e₀ hEq => by
                have hpMem : Sum.inl p ∈ candWit0 f e₀ :=
                  Finset.mem_union_left _ (Finset.mem_image_of_mem _
                    (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hEq.symm ▸ hpL, hpOpen0⟩,
                      fun hx => hpNotOpen (hExcl0Open f hf e₀ hx)⟩))
                have hF := hNoD2zero e₀ (Sum.inl p) hpMem
                rw [hpHi] at hF; cases hF
              have hΩMem := hOtherCover f hf p l hpL hL0 hIs1 hNot0
              have hCWa := mem_seqGridCandWit_of_lineWitnessHi hWa
                (fun x hx hxS => haNeP (hx.trans (congrArg Sum.inl (Finset.mem_singleton.mp hxS))))
              have hCWb := mem_seqGridCandWit_of_lineWitnessHi hWb
                (fun x hx hxS => hbNeP (hx.trans (congrArg Sum.inl (Finset.mem_singleton.mp hxS))))
              have hNeAB : seqGridToWit l a ≠ seqGridToWit l b := fun h => hab (seqGridToWit_injective _ h)
              exact hNoD2rej p hp _ hΩMem (seqGridToWit l a) hCWa.1 (seqGridToWit l b)
                (Finset.mem_erase.mpr ⟨hNeAB.symm, hCWb.1⟩) ⟨hCWa.2, hCWb.2⟩
          · have hF := hNoThin p (Finset.mem_union_right _ hp)
            change seqGridPiHi s (Sum.inr (Sum.inr p)) = false at hF
            rw [hThin] at hF; cases hF
      have hLine1Ok : ∀ e : Fin m_l1, (stEnd.lineState (reqLine1 f e)).1 = 1 := by
        intro e
        have hInit0 := hLine1Init f hf e
        have hGe1 : 1 ≤ (stEnd.lineState (reqLine1 f e)).1 := by
          have hwMem : w e ∈ candWit1 f e := Fintype.mem_piFinset.mp hwPi e
          have hwLo := hActW e
          cases hWe : w e with
          | inl x =>
            rw [hWe] at hwMem
            rcases Finset.mem_union.mp hwMem with hInL | hInR
            · rcases Finset.mem_image.mp hInL with ⟨x', hx', hxEq⟩
              injection hxEq with hxEq'; subst hxEq'
              have hxInter := (Finset.mem_sdiff.mp hx').1
              have hxL : x' ∈ spec.linePts (reqLine1 f e) := (Finset.mem_inter.mp hxInter).1
              have hxOpen0 : x' ∈ st₀.openSet := (Finset.mem_inter.mp hxInter).2
              have hxNot0 : x' ∉ st₀.placed := Finset.disjoint_left.mp hDisj0 hxOpen0
              have hxMust : x' ∈ mustPts f w := Finset.mem_union_right _ (by
                unfold realWitPts
                refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, ?_⟩
                simp [hWe, seqGridWitRealPt])
              have hxPlEnd : x' ∈ stEnd.placed := hMustAcc x' hxMust
              have hBump := hGoal7 (reqLine1 f e) x' hxL hxNot0 hxPlEnd
              rw [hInit0] at hBump; simpa using hBump
            · rcases Finset.mem_image.mp hInR with ⟨_, _, hEq⟩; cases hEq
          | inr tl =>
            rw [hWe] at hwMem hwLo
            rcases Finset.mem_union.mp hwMem with hInL | hInR
            · rcases Finset.mem_image.mp hInL with ⟨_, _, hEq⟩; cases hEq
            · rcases Finset.mem_image.mp hInR with ⟨t, _, hEq⟩
              injection hEq with hEq'; subst hEq'
              have hBump := (hGoal4 (reqLine1 f e)).2.1 ⟨t, hwLo⟩
              rw [hInit0] at hBump; simpa using hBump
        have hNe2 : (stEnd.lineState (reqLine1 f e)).1 ≠ 2 := by
          intro hEq2
          have hFin2 : stEnd.lineState (reqLine1 f e) = 2 := Fin.ext hEq2
          rcases (hGoal4 (reqLine1 f e)).2.2.2 m₁ le_rfl hInit0 hFin2 with ⟨a, b, hab, hWa, hWb, _, _⟩
          have hCWa := mem_seqGridCandWit_of_lineWitnessHi hWa
            (fun x hx hxEx => hWitnessNotInOpen (reqLine1 f e) a hWa x hx (hExcl1Open f hf e hxEx))
          have hCWb := mem_seqGridCandWit_of_lineWitnessHi hWb
            (fun x hx hxEx => hWitnessNotInOpen (reqLine1 f e) b hWb x hx (hExcl1Open f hf e hxEx))
          have hNeAB : seqGridToWit (reqLine1 f e) a ≠ seqGridToWit (reqLine1 f e) b :=
            fun h => hab (seqGridToWit_injective _ h)
          by_cases haW : seqGridToWit (reqLine1 f e) a = w e
          · have hbNe : seqGridToWit (reqLine1 f e) b ≠ w e := fun h => hNeAB (haW.trans h.symm)
            have hF := hNoD2one e (seqGridToWit (reqLine1 f e) b) (Finset.mem_erase.mpr ⟨hbNe, hCWb.1⟩)
            rw [hCWb.2] at hF; cases hF
          · have hF := hNoD2one e (seqGridToWit (reqLine1 f e) a) (Finset.mem_erase.mpr ⟨haW, hCWa.1⟩)
            rw [hCWa.2] at hF; cases hF
        have hLt3 := (stEnd.lineState (reqLine1 f e)).2
        omega
      have hLine0Ok : ∀ e₀ : Fin m_l0, (stEnd.lineState (reqLine0 f e₀)).1 = 0 := by
        intro e₀
        by_contra hNe0
        have hInit0 := hLine0Init f hf e₀
        have hInc : (st₀.lineState (reqLine0 f e₀)).1 < (stEnd.lineState (reqLine0 f e₀)).1 := by
          rw [hInit0]; simp; omega
        rcases (hGoal4 (reqLine0 f e₀)).2.2.1 m₁ le_rfl hInc with ⟨a, hWa, _⟩
        have hCWa := mem_seqGridCandWit_of_lineWitnessHi hWa
          (fun x hx hxEx => hWitnessNotInOpen (reqLine0 f e₀) a hWa x hx (hExcl0Open f hf e₀ hxEx))
        have hF := hNoD2zero e₀ (seqGridToWit (reqLine0 f e₀) a) hCWa.1
        rw [hCWa.2] at hF; cases hF
      exact ⟨hOpenOk, fun u hu => hMustAcc u (Finset.mem_union_left _ hu), hLine1Ok, hLine0Ok⟩
    -- Combine Steps A, B, C!
    have hSplit :
        (∑ w ∈ distinctWitTuples (candWit1 f), wt f * activeProd f w * (1 - lossSum f w)) =
        (∑ w ∈ SurvW, wt f * activeProd f w * (1 - lossSum f w)) +
        (∑ w ∈ (distinctWitTuples (candWit1 f)) \ SurvW, wt f * activeProd f w * (1 - lossSum f w)) := by
      have hSub : SurvW ⊆ distinctWitTuples (candWit1 f) := Finset.filter_subset _ _
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSub]
    have hDiffLe0 :
        (∑ w ∈ (distinctWitTuples (candWit1 f)) \ SurvW, wt f * activeProd f w * (1 - lossSum f w)) ≤ 0 :=
      Finset.sum_nonpos hNonSurvLe0
    have hSurvBound :
        (∑ w ∈ SurvW, wt f * activeProd f w * (1 - lossSum f w)) ≤ if realValid f then wt f else 0 := by
      by_cases hEmp : SurvW = ∅
      · rw [hEmp, Finset.sum_empty]
        split_ifs
        · exact hwt f hf
        · exact le_rfl
      · rcases Finset.nonempty_iff_ne_empty.mpr hEmp with ⟨w₀, hw₀⟩
        have hSing : SurvW = {w₀} := by
          ext w'
          simp only [Finset.mem_singleton]
          exact ⟨fun hw' => Finset.card_le_one.mp hSurvSubsingleton w' hw' w₀ hw₀, fun hEq => hEq ▸ hw₀⟩
        have hRV : realValid f := hSurvRealValid w₀ hw₀
        rw [hSing, Finset.sum_singleton]
        simp only [hRV, ↓reduceIte]
        have hAct1 : activeProd f w₀ = 1 := by
          rcases (Finset.mem_filter.mp hw₀).2.1 with ⟨hU, hW⟩
          dsimp only [activeProd]
          rw [Finset.prod_eq_one (fun u hu => by rw [hU u hu]; unfold bitReal; norm_num),
              Finset.prod_eq_one (fun e _ => by rw [hW e]; unfold bitReal; norm_num), mul_one]
        rw [hAct1, mul_one]
        have hSubLe1 : 1 - lossSum f w₀ ≤ 1 := sub_le_self 1 (hLossNN f w₀)
        calc wt f * (1 - lossSum f w₀) ≤ wt f * 1 := mul_le_mul_of_nonneg_left hSubLe1 (hwt f hf)
          _ = wt f := mul_one _
    rw [hSplit]
    exact le_trans (add_le_of_nonpos_right hDiffLe0) hSurvBound
  have hAlg :
      Y_minus_dist - (lossD1 + lossD2_one + lossD2_zero + lossD2_rej + lossD34 + lossD5) =
      ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f), wt f * activeProd f w * (1 - lossSum f w) :=
    sum_sub_six_mul Base (fun f => distinctWitTuples (candWit1 f)) (fun f w => wt f * activeProd f w) _ _ _ _ _ _
  calc Y_minus_dist - (lossD1 + lossD2_one + lossD2_zero + lossD2_rej + lossD34 + lossD5)
      = ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f), wt f * activeProd f w * (1 - lossSum f w) := hAlg
    _ ≤ ∑ f ∈ Base, (if realValid f then wt f else 0) := Finset.sum_le_sum hPerCfg
    _ = ∑ f ∈ Base.filter realValid, wt f := (Finset.sum_filter _ _).symm
    _ ≤ V_real := hRealCount

/-! ### 4. Exact Zero-Probability Padding onto Fixed `Fin N_hi` / `Fin N_lo` -/

/-- Pads a Bernoulli probability vector `p : Fin M → ℝ` to `Fin N` (`M ≤ N`) with dummy probability `0`. -/
def padBernProb {M N : ℕ} (_hMN : M ≤ N) (p : Fin M → ℝ) : Fin N → ℝ :=
  fun i => if hi : i.1 < M then p ⟨i.1, hi⟩ else 0

lemma padBernProb_bounds {M N : ℕ} (hMN : M ≤ N) {p : Fin M → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (i : Fin N) :
    0 ≤ padBernProb hMN p i ∧ padBernProb hMN p i ≤ 1 := by
  unfold padBernProb
  split_ifs with hi
  · exact ⟨hp0 _, hp1 _⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Pads a Boolean vector `ξ : Fin M → Bool` to `Fin N` (`M ≤ N`) with `false` on dummy coordinates. -/
def padBoolVec {M N : ℕ} (_hMN : M ≤ N) (ξ : Fin M → Bool) : Fin N → Bool :=
  fun i => if hi : i.1 < M then ξ ⟨i.1, hi⟩ else false

/-- Exact pushforward of `bernProdSpace p` under zero-probability padding `padBoolVec hMN`! -/
theorem bernProdSpace_pad_fin_probOf {M N : ℕ} (hMN : M ≤ N)
    (p : Fin M → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (E : (Fin N → Bool) → Prop) :
    (bernProdSpace p hp0 hp1).probOf (fun ξ => E (padBoolVec hMN ξ)) =
    (bernProdSpace (padBernProb hMN p)
      (fun i => (padBernProb_bounds hMN hp0 hp1 i).1)
      (fun i => (padBernProb_bounds hMN hp0 hp1 i).2)).probOf E := by
  unfold FinProbSpace.probOf bernProdSpace; dsimp only
  let S_zero : Finset (Fin N → Bool) := Finset.univ.filter (fun ζ => ∀ i : Fin N, M ≤ i.1 → ζ i = false)
  have hPadMem : ∀ ξ : Fin M → Bool, padBoolVec hMN ξ ∈ S_zero := fun ξ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [padBoolVec, not_lt.mpr hi]⟩
  have hOffZero : ∀ ζ : Fin N → Bool, ζ ∉ S_zero →
      bernWeight (padBernProb hMN p) ζ = 0 := by
    intro ζ hNot
    have hNotAll : ¬ ∀ i : Fin N, M ≤ i.1 → ζ i = false := fun h => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    push Not at hNotAll; rcases hNotAll with ⟨i, hiGe, hiNe⟩
    have hiT : ζ i = true := Bool.eq_true_of_ne_false hiNe
    unfold bernWeight
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hiT, padBernProb, not_lt.mpr hiGe]
  have hRhsRestrict :
      (∑ ζ : Fin N → Bool, if E ζ then bernWeight (padBernProb hMN p) ζ else 0) =
      ∑ ζ ∈ S_zero, if E ζ then bernWeight (padBernProb hMN p) ζ else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun ζ _ hNot => ?_
    split_ifs
    · exact hOffZero ζ hNot
    · rfl
  rw [hRhsRestrict]
  refine Finset.sum_bij (fun ξ _ => padBoolVec hMN ξ) (fun ξ _ => hPadMem ξ) ?_ ?_ ?_
  · intro ξ₁ _ ξ₂ _ hEq
    funext j
    have hAt := congrFun hEq (Fin.castLE hMN j)
    simpa [padBoolVec, j.2] using hAt
  · intro ζ hζ
    refine ⟨fun j => ζ (Fin.castLE hMN j), Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : i.1 < M
    · simp only [padBoolVec, hi, ↓reduceDIte]; rfl
    · have hF := (Finset.mem_filter.mp hζ).2 i (not_lt.mp hi)
      simp only [padBoolVec, hi, ↓reduceDIte, hF]
  · intro ξ _
    by_cases hE : E (padBoolVec hMN ξ)
    · simp only [hE, ↓reduceIte]
      unfold bernWeight
      let S_lo : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.1 < M)
      have hProdSplit :
          (∏ i : Fin N, if padBoolVec hMN ξ i = true then padBernProb hMN p i else 1 - padBernProb hMN p i) =
          (∏ i ∈ S_lo, if padBoolVec hMN ξ i = true then padBernProb hMN p i else 1 - padBernProb hMN p i) *
          (∏ i ∈ S_loᶜ, if padBoolVec hMN ξ i = true then padBernProb hMN p i else 1 - padBernProb hMN p i) :=
        (Finset.prod_mul_prod_compl S_lo _).symm
      rw [hProdSplit]
      have hCompl1 : (∏ i ∈ S_loᶜ, if padBoolVec hMN ξ i = true then padBernProb hMN p i else 1 - padBernProb hMN p i) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hNotLt : ¬ i.1 < M := by simpa [S_lo] using hi
          simp [padBoolVec, padBernProb, hNotLt]
      rw [hCompl1, mul_one]
      refine Finset.prod_bij (fun j _ => Fin.castLE hMN j)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩) ?_ ?_ ?_
      · intro j₁ _ j₂ _ hEq; exact Fin.ext (by simpa using congrArg Fin.val hEq)
      · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _; simp [padBoolVec, padBernProb, j.2]
    · simp only [hE, ↓reduceIte]

/-- Maps a hypergraph `(H, w)` from `Fin M` into `Fin N` (`M ≤ N`) along `Fin.castLEEmb hMN`. -/
noncomputable def padHypergraph {M N : ℕ} (hMN : M ≤ N)
    (H : Finset (Finset (Fin M))) : Finset (Finset (Fin N)) :=
  H.image (fun e => e.map (Fin.castLEEmb hMN))

/-- Pulls back weights along `Fin.castLEEmb hMN` (`0` on edges outside the image). -/
noncomputable def padHyperWeight {M N : ℕ} (hMN : M ≤ N)
    (w : Finset (Fin M) → ℝ) (eN : Finset (Fin N)) : ℝ :=
  if h : ∃ e : Finset (Fin M), e.map (Fin.castLEEmb hMN) = eN then w (Classical.choose h) else 0

lemma padHyperWeight_map {M N : ℕ} (hMN : M ≤ N) (w : Finset (Fin M) → ℝ) (e : Finset (Fin M)) :
    padHyperWeight hMN w (e.map (Fin.castLEEmb hMN)) = w e := by
  unfold padHyperWeight
  have hEx : ∃ e' : Finset (Fin M), e'.map (Fin.castLEEmb hMN) = e.map (Fin.castLEEmb hMN) := ⟨e, rfl⟩
  simp only [hEx, ↓reduceDIte]
  have hEq := Finset.map_injective (Fin.castLEEmb hMN) (Classical.choose_spec hEx)
  rw [hEq]

/-- Exact `hypergraphPoly`, `partialExpect`, weight-nonnegativity, and degree preservation under `padHypergraph`! -/
theorem padHypergraph_preserves_all {M N : ℕ} (hMN : M ≤ N)
    (H : Finset (Finset (Fin M))) (w : Finset (Fin M) → ℝ) :
    (∀ ξ : Fin M → Bool,
      hypergraphPoly (padHypergraph hMN H) (padHyperWeight hMN w) (padBoolVec hMN ξ) =
      hypergraphPoly H w ξ) ∧
    (∀ (p : Fin M → ℝ) (A : Finset (Fin N)),
      partialExpect (padBernProb hMN p) (padHypergraph hMN H) (padHyperWeight hMN w) A =
      if hA : ∀ i ∈ A, i.1 < M then
        partialExpect p H w (A.attach.image fun i => ⟨i.1.1, hA i.1 i.2⟩)
      else 0) ∧
    ((∀ e ∈ H, 0 ≤ w e) → ∀ eN ∈ padHypergraph hMN H, 0 ≤ padHyperWeight hMN w eN) ∧
    (∀ d, (∀ e ∈ H, e.card ≤ d) → ∀ eN ∈ padHypergraph hMN H, eN.card ≤ d) := by
  have hMapInj : Function.Injective (fun e : Finset (Fin M) => e.map (Fin.castLEEmb hMN)) :=
    Finset.map_injective (Fin.castLEEmb hMN)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ξ
    unfold hypergraphPoly padHypergraph
    rw [Finset.sum_image (fun e₁ _ e₂ _ h => hMapInj h)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [padHyperWeight_map, Finset.prod_map]
    congr 1; refine Finset.prod_congr rfl fun j _ => ?_
    simp [padBoolVec, j.2]
  · intro p A
    split_ifs with hA
    · unfold partialExpect padHypergraph
      let A_M : Finset (Fin M) := A.attach.image fun i => ⟨i.1.1, hA i.1 i.2⟩
      have hAMMap : A_M.map (Fin.castLEEmb hMN) = A := by
        ext i; simp only [Finset.mem_map, A_M, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨j, ⟨i', hi', hEq⟩, rfl⟩
          have hVal : (Fin.castLEEmb hMN j).1 = i'.1 := by
            have := congrArg Fin.val hEq; simpa using this.symm
          exact (Fin.ext hVal.symm) ▸ hi'
        · intro hiA
          refine ⟨⟨i.1, hA i hiA⟩, ⟨i, hiA, rfl⟩, Fin.ext rfl⟩
      have hFiltEq : (H.image (fun e => e.map (Fin.castLEEmb hMN))).filter (fun eN => A ⊆ eN) =
          (H.filter (fun e => A_M ⊆ e)).image (fun e => e.map (Fin.castLEEmb hMN)) := by
        ext eN
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨e, heH, rfl⟩, hSub⟩
          refine ⟨e, ⟨heH, ?_⟩, rfl⟩
          intro j hj
          have hMem : Fin.castLEEmb hMN j ∈ e.map (Fin.castLEEmb hMN) :=
            hSub (hAMMap ▸ Finset.mem_map_of_mem _ hj)
          exact (Finset.mem_map' (Fin.castLEEmb hMN)).mp hMem
        · rintro ⟨e, ⟨heH, hSub⟩, rfl⟩
          refine ⟨⟨e, heH, rfl⟩, ?_⟩
          rw [← hAMMap]; exact Finset.map_subset_map.mpr hSub
      rw [hFiltEq, Finset.sum_image (fun e₁ _ e₂ _ h => hMapInj h)]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [padHyperWeight_map]
      congr 1
      have hSdiff : e.map (Fin.castLEEmb hMN) \ A = (e \ A_M).map (Fin.castLEEmb hMN) := by
        rw [← hAMMap, Finset.map_sdiff]
      rw [hSdiff, Finset.prod_map]
      exact Finset.prod_congr rfl fun j _ => by simp [padBernProb, j.2]
    · unfold partialExpect padHypergraph
      refine Finset.sum_eq_zero fun eN heN => ?_
      rcases Finset.mem_filter.mp heN with ⟨heImg, hSub⟩
      rcases Finset.mem_image.mp heImg with ⟨e, _, rfl⟩
      exfalso; apply hA; intro i hi
      rcases Finset.mem_map.mp (hSub hi) with ⟨j, _, rfl⟩
      exact j.2
  · intro hNN eN heN
    rcases Finset.mem_image.mp heN with ⟨e, heH, rfl⟩
    rw [padHyperWeight_map]; exact hNN e heH
  · intro d hCard eN heN
    rcases Finset.mem_image.mp heN with ⟨e, heH, rfl⟩
    rw [Finset.card_map]; exact hCard e heH

/-! ### 5. Exact Padded Fixed-Dimension `Fin N_hi` / `Fin N_lo` Marginals & Coordinate-Monomial Split -/

/-- Exact fixed-dimension `Fin N_hi` Bernoulli marginal for `padBoolVec hCardHi (seqGridPiHiFin s)`! -/
theorem seqGridProbSpace_hi_pad_marginal_eq {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull N_hi : ℕ) (A_win : Finset C)
    (hCardHi : Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win) ≤ N_hi)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    (E : (Fin N_hi → Bool) → Prop) :
    let eHi := seqGridHiEquivFin spec st₀ m₁ A_win
    let pHiSmall := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ eHi.symm
    let pHiPad := padBernProb hCardHi pHiSmall
    have hp0 : ∀ i, 0 ≤ pHiPad i := fun i =>
      (padBernProb_bounds hCardHi
        (fun j => (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eHi.symm j)).1)
        (fun j => (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eHi.symm j)).2) i).1
    have hp1 : ∀ i, pHiPad i ≤ 1 := fun i =>
      (padBernProb_bounds hCardHi
        (fun j => (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eHi.symm j)).1)
        (fun j => (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eHi.symm j)).2) i).2
    (seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).probOf
        (fun s => E (padBoolVec hCardHi (seqGridPiHiFin s))) =
    (bernProdSpace pHiPad hp0 hp1).probOf E := by
  intro eHi pHiSmall pHiPad hp0 hp1
  rw [seqGridProbSpace_hi_fin_marginal_eq spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
    p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (fun ξ => E (padBoolVec hCardHi ξ))]
  exact bernProdSpace_pad_fin_probOf hCardHi pHiSmall _ _ E

/-- Exact fixed-dimension `Fin N_lo` Bernoulli marginal for `padBoolVec hCardLo (seqGridPiLoFin s)`! -/
theorem seqGridProbSpace_lo_pad_marginal_eq {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull N_lo : ℕ) (A_win : Finset C)
    (hCardLo : Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win) ≤ N_lo)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    (E : (Fin N_lo → Bool) → Prop) :
    let eLo := seqGridLoEquivFin spec st₀ m₁ A_win
    let pLoSmall := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ eLo.symm
    let pLoPad := padBernProb hCardLo pLoSmall
    have hp0 : ∀ i, 0 ≤ pLoPad i := fun i =>
      (padBernProb_bounds hCardLo
        (fun j => (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eLo.symm j)).1)
        (fun j => (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eLo.symm j)).2) i).1
    have hp1 : ∀ i, pLoPad i ≤ 1 := fun i =>
      (padBernProb_bounds hCardLo
        (fun j => (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eLo.symm j)).1)
        (fun j => (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eLo.symm j)).2) i).2
    (seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).probOf
        (fun s => E (padBoolVec hCardLo (seqGridPiLoFin s))) =
    (bernProdSpace pLoPad hp0 hp1).probOf E := by
  intro eLo pLoSmall pLoPad hp0 hp1
  rw [seqGridProbSpace_lo_fin_marginal_eq spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
    p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (fun ξ => E (padBoolVec hCardLo ξ))]
  exact bernProdSpace_pad_fin_probOf hCardLo pLoSmall _ _ E

/-- Under pairwise-disjoint cells in `A_win`, `bitReal (seqGridPtHi s x)` equals the sum over
    `c ∈ A_win` (with `x ∈ st₀.openSet ∩ cellPts c`, at most ONE term!) of `bitReal (seqGridPiHi s ...)`,
    and is bounded above by the exact independent-split sum `bitReal (X_lo) + bitReal (X_mid)` in `seqGridPiLo`! -/
theorem seqGridPt_coord_identities {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) (x : Fin n × Fin n) :
    (bitReal (seqGridPtHi s x) =
      ∑ c : {c : C // c ∈ A_win},
        if hx : x ∈ st₀.openSet ∩ spec.cellPts c.1 then
          bitReal (seqGridPiHi s (Sum.inl ⟨c, ⟨x, hx⟩⟩))
        else 0) ∧
    (bitReal (seqGridPtLo s x) =
      ∑ c : {c : C // c ∈ A_win},
        if hx : x ∈ st₀.openSet ∩ spec.cellPts c.1 then
          bitReal (seqGridPiLo s (Sum.inl (Sum.inl ⟨c, ⟨x, hx⟩⟩)))
        else 0) ∧
    (bitReal (seqGridPtHi s x) ≤
      ∑ c : {c : C // c ∈ A_win},
        if hx : x ∈ st₀.openSet ∩ spec.cellPts c.1 then
          bitReal (seqGridPiLo s (Sum.inl (Sum.inl ⟨c, ⟨x, hx⟩⟩))) +
          bitReal (seqGridPiLo s (Sum.inl (Sum.inr ⟨c, ⟨x, hx⟩⟩)))
        else 0) := by
  have hUniq : ∀ (c₁ c₂ : {c : C // c ∈ A_win}),
      x ∈ st₀.openSet ∩ spec.cellPts c₁.1 → x ∈ st₀.openSet ∩ spec.cellPts c₂.1 → c₁ = c₂ := by
    intro c₁ c₂ h1 h2
    by_contra hNe
    have hNeV : c₁.1 ≠ c₂.1 := fun h => hNe (Subtype.ext h)
    exact Finset.disjoint_left.mp (hDisj c₁.1 c₁.2 c₂.1 c₂.2 hNeV)
      (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  by_cases hEx : ∃ c : {c : C // c ∈ A_win}, x ∈ st₀.openSet ∩ spec.cellPts c.1
  · rcases hEx with ⟨c₀, hx₀⟩
    have hSumCollapse : ∀ (f : (c : {c : C // c ∈ A_win}) → (x ∈ st₀.openSet ∩ spec.cellPts c.1) → ℝ),
        (∑ c : {c : C // c ∈ A_win}, if hx : x ∈ st₀.openSet ∩ spec.cellPts c.1 then f c hx else 0) =
        f c₀ hx₀ := fun f => by
      rw [Finset.sum_eq_single c₀]
      · simp only [hx₀, ↓reduceDIte]
      · intro c _ hne
        have hNot : ¬ (x ∈ st₀.openSet ∩ spec.cellPts c.1) := fun hx => hne (hUniq c c₀ hx hx₀)
        simp only [hNot, ↓reduceDIte]
      · intro h; exact (h (Finset.mem_univ c₀)).elim
    have hHiEq : seqGridPtHi s x = seqGridPiHi s (Sum.inl ⟨c₀, ⟨x, hx₀⟩⟩) := by
      unfold seqGridPtHi
      cases hB : seqGridPiHi s (Sum.inl ⟨c₀, ⟨x, hx₀⟩⟩)
      · rw [decide_eq_false]
        rintro ⟨c, hx, hT⟩
        have hc : c = c₀ := hUniq c c₀ hx hx₀
        subst hc; rw [hB] at hT; cases hT
      · exact decide_eq_true ⟨c₀, hx₀, hB⟩
    have hLoEq : seqGridPtLo s x = seqGridPiLo s (Sum.inl (Sum.inl ⟨c₀, ⟨x, hx₀⟩⟩)) := by
      unfold seqGridPtLo
      cases hB : seqGridPiLo s (Sum.inl (Sum.inl ⟨c₀, ⟨x, hx₀⟩⟩))
      · rw [decide_eq_false]
        rintro ⟨c, hx, hT⟩
        have hc : c = c₀ := hUniq c c₀ hx hx₀
        subst hc; rw [hB] at hT; cases hT
      · exact decide_eq_true ⟨c₀, hx₀, hB⟩
    have hMidEq : seqGridPtMid s x = seqGridPiLo s (Sum.inl (Sum.inr ⟨c₀, ⟨x, hx₀⟩⟩)) := by
      unfold seqGridPtMid
      cases hB : seqGridPiLo s (Sum.inl (Sum.inr ⟨c₀, ⟨x, hx₀⟩⟩))
      · rw [decide_eq_false]
        rintro ⟨c, hx, hT⟩
        have hc : c = c₀ := hUniq c c₀ hx hx₀
        subst hc; rw [hB] at hT; cases hT
      · exact decide_eq_true ⟨c₀, hx₀, hB⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hSumCollapse, hHiEq]
    · rw [hSumCollapse, hLoEq]
    · rw [hSumCollapse, seqGridPtHi_eq_or_lo_mid, hLoEq, hMidEq]
      exact bitReal_or_le_add _ _
  · push Not at hEx
    have hHiF : seqGridPtHi s x = false := decide_eq_false fun ⟨c, hx, _⟩ => hEx c hx
    have hLoF : seqGridPtLo s x = false := decide_eq_false fun ⟨c, hx, _⟩ => hEx c hx
    refine ⟨?_, ?_, ?_⟩
    · rw [hHiF]; simp [bitReal, hEx]
    · rw [hLoF]; simp [bitReal, hEx]
    · rw [hHiF]; simp [bitReal, hEx]

end NoThreeInLine.Closure
