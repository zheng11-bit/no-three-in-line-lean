import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteExtPeeling
import NoThreeInLine.Closure.ConcreteGloDischarge

/-!
# Concrete `I_ext` Mixed Placed/Open Forest Factorization, Distinct-Pair Deletion Hazards, and `concretePaperSpecFull` Instantiations

Directly discharges the remaining core probabilistic and geometric `I_ext` obligations on
`markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` (ZERO `sorry`, ZERO `native_decide`,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Exact Tower-Product, Disjoint-Packing & Conditional Bonferroni Joint-Survival Engines**
   (ported from independently verified `DyadicTupleTowerProbe`, `DyadicTuplePackingProbe`, and
   `DyadicJointSurvivalProbe`):
   - `prefix_requirement_prob_le_prod`: general adapted prefix-requirement tower bound;
   - `condExp_all_survive_le_exp`: exact conditional second-order Bonferroni exponential for surviving
     all retained deletions `∀ p ∈ U, ¬ deleted p` in terms of single-site and distinct-pair hazards;
   - `realized_packing_moment_le_sum_tuple_prob`: turns realized disjoint packing factorial moments
     into sums of ordered vertex-disjoint tuple probabilities.
2. **Exact Mixed Placed + Retained-Open Joint Factorization on `fullThreeBandKernel`
   (`fullThreeBandKernel_placed_and_open_prob_le`, `fullThreeBandKernel_placed_and_open_exp_prob_le`)**:
   - Proves directly from first principles on `markovPathSpace (fullThreeBandKernel spec)` (ZERO
     `hMomentK`!) that for ANY placed subset `T_pl` and retained-open subset `U_op`, summing over
     injective birth schedules `τ : T_pl ↪ Fin k` yields:
     ```
       ℙ(k ≤ I ∧ T_pl ⊆ (ω k).placed ∧ U_op ⊆ (ω k).openSet)
         ≤ (1 / surv_lo)^{|T_pl|} * exp(∑_{j < k} pair_err j)
           * (∏_{z ∈ T_pl} ∑_{j < k} p_step j z)
           * (∏_{u ∈ U_op} exp(-∑_{j < k} h_lo j u))!
     ```
3. **Exact One-Step Distinct-Pair Deletion Hazard on `fullThreeBandKernel`
   (`fullThreeBandKernel_oneStep_pairDel_prob_le`) & General-Position Geometric Intersection Cap
   (`card_geometricBlocked_inter_offLine_le`)**:
   - Directly decomposes `ℙ(u ∉ (ω (j+1)).openSet ∧ v ∉ (ω (j+1)).openSet | ℱ_j)` (`u ≠ v`) into
     shared geometric blocking, shared Band-1 virtual line closure, independent distinct virtual
     lines, cross geometric/virtual/thinning products, and independent thinning × thinning;
   - Proves deterministically from `GeneralPosition S` that for `u ≠ v`, every off-line joint
     geometric blocker `w ∈ (geometricBlocked S u ∩ geometricBlocked S v) \ line(u, v)` is uniquely
     pinned by a pair `(p₁, p₂) ∈ S × S`, giving at most `S.card ^ 2` off-line joint blockers!
4. **Concrete `concretePaperSpecFull` Instantiations of `ConcreteExtPeeling` (ZERO `hMomentK`!)**:
   - `concretePaperSpecFull_placed_inter_tail_of_openLower` & `concretePaperSpecFull_placed_family_tail_of_openLower`;
   - `concretePaperSpecFull_forest_peeling_tail_of_openLower`: directly plugs `concretePaperSpecFull_oneStep_place_bound`
     into `fullThreeBandKernel_forest_peeling_tail` using only the cell-level open lower bound `Q_lo`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process NoThreeInLine.Prob
open NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Exact Prefix-Requirement Tower, Disjoint-Packing, and Conditional Bonferroni Survival -/

/-- Indicator function `1_E : Ω → ℝ`. -/
noncomputable def evInd {Ω : Type*} (E : Ω → Prop) (ω : Ω) : ℝ :=
  if E ω then 1 else 0

lemma probOf_eq_expect_evInd {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω) (E : Ω → Prop) :
    μ.probOf E = μ.expect (evInd E) := by
  unfold FinProbSpace.probOf FinProbSpace.expect evInd
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : E ω <;> simp [h]

private lemma expect_mul_const_local {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω) (X : Ω → ℝ) (c : ℝ) :
    μ.expect (fun ω => X ω * c) = μ.expect X * c := by
  unfold FinProbSpace.expect
  rw [Finset.sum_mul]
  simp only [mul_assoc]

/-- One-step adapted prefix-hazard multiplication inequality (from verified `DyadicTupleTowerProbe`). -/
theorem intersection_prob_le_of_prefix_hazard {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω)
    (F : FinFiltration Ω) (j : ℕ) (Good Next : Ω → Prop) {c : ℝ}
    (hMeas : IsMeasurable F j (evInd Good))
    (hK : ∀ ω, Good ω → μ.condExp F j (evInd Next) ω ≤ c) :
    μ.probOf (fun ω => Good ω ∧ Next ω) ≤ μ.probOf Good * c := by
  rw [probOf_eq_expect_evInd, probOf_eq_expect_evInd]
  have hInd : evInd (fun ω => Good ω ∧ Next ω) = fun ω => evInd Good ω * evInd Next ω := by
    funext ω
    by_cases hG : Good ω <;> by_cases hN : Next ω <;> simp [evInd, hG, hN]
  rw [hInd, ← μ.expect_condExp F j (fun ω => evInd Good ω * evInd Next ω), ← expect_mul_const_local]
  refine μ.expect_mono fun ω => ?_
  rw [μ.condExp_mul_of_measurable F j hMeas (evInd Next) ω]
  by_cases hG : Good ω
  · simpa [evInd, hG] using hK ω hG
  · simp [evInd, hG]

/-- Multi-step adapted prefix-requirement tower bound (from verified `DyadicTupleTowerProbe`). -/
theorem prefix_requirement_prob_le_prod {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω)
    (F : FinFiltration Ω) (E Next : ℕ → Ω → Prop) (cap : ℕ → ℝ) (N : ℕ)
    (hMeas : ∀ j < N, IsMeasurable F j (evInd (E j)))
    (hNest : ∀ j < N, ∀ ω, E (j + 1) ω → E j ω ∧ Next j ω)
    (hCap : ∀ j < N, 0 ≤ cap j)
    (hK : ∀ j < N, ∀ ω, E j ω → μ.condExp F j (evInd (Next j)) ω ≤ cap j) :
    μ.probOf (E N) ≤ μ.probOf (E 0) * (∏ j ∈ Finset.range N, cap j) := by
  induction N with
  | zero => simp
  | succ j ih =>
    have hPrev := ih (fun i hi => hMeas i (Nat.lt_succ_of_lt hi))
      (fun i hi => hNest i (Nat.lt_succ_of_lt hi)) (fun i hi => hCap i (Nat.lt_succ_of_lt hi))
      (fun i hi => hK i (Nat.lt_succ_of_lt hi))
    calc μ.probOf (E (j + 1))
        ≤ μ.probOf (fun ω => E j ω ∧ Next j ω) := μ.probOf_mono (hNest j (Nat.lt_succ_self j))
      _ ≤ μ.probOf (E j) * cap j :=
          intersection_prob_le_of_prefix_hazard μ F j (E j) (Next j)
            (hMeas j (Nat.lt_succ_self j)) (hK j (Nat.lt_succ_self j))
      _ ≤ (μ.probOf (E 0) * (∏ i ∈ Finset.range j, cap i)) * cap j :=
          mul_le_mul_of_nonneg_right hPrev (hCap j (Nat.lt_succ_self j))
      _ = μ.probOf (E 0) * (∏ i ∈ Finset.range (j + 1), cap i) := by
          rw [Finset.prod_range_succ, mul_assoc]

private lemma bonferroni_indicator_ge {α : Type*} [DecidableEq α] (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (∑ a ∈ s, if P a then (1 : ℝ) else 0) -
      (∑ a ∈ s, ∑ b ∈ s.erase a, if P a ∧ P b then (1 : ℝ) else 0) ≤
    if ∃ a ∈ s, P a then (1 : ℝ) else 0 := by
  set t := s.filter P
  have h1 : (∑ a ∈ s, if P a then (1 : ℝ) else 0) = (t.card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : (∑ a ∈ s, ∑ b ∈ s.erase a, if P a ∧ P b then (1 : ℝ) else 0) =
      (t.card : ℝ) * ((t.card : ℝ) - 1) := by
    have hRewrite : ∀ a ∈ s,
        (∑ b ∈ s.erase a, if P a ∧ P b then (1 : ℝ) else 0) =
        if P a then ((t.card : ℝ) - 1) else 0 := fun a ha => by
      by_cases hPa : P a
      · rw [ite_eq_left_iff.mpr fun h => absurd hPa h]
        have hMemT : a ∈ t := Finset.mem_filter.mpr ⟨ha, hPa⟩
        have hF : (s.erase a).filter P = t.erase a := by
          ext b; simp only [t, Finset.mem_filter, Finset.mem_erase]; tauto
        have hSum : (∑ b ∈ s.erase a, if P a ∧ P b then (1 : ℝ) else 0) =
            (((s.erase a).filter P).card : ℝ) := by
          trans (∑ b ∈ s.erase a, if P b then (1 : ℝ) else 0)
          · refine Finset.sum_congr rfl fun b _ => by simp [hPa]
          · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hSum, hF, Finset.card_erase_of_mem hMemT,
            Nat.cast_sub (Finset.card_pos.mpr ⟨a, hMemT⟩), Nat.cast_one]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hPa]
        refine Finset.sum_eq_zero fun b _ => by simp [hPa]
    rw [Finset.sum_congr rfl hRewrite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2]
  by_cases hNe : t.Nonempty
  · have hEx : ∃ a ∈ s, P a := by
      rcases hNe with ⟨a, ha⟩
      exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
    rw [ite_eq_left_iff.mpr fun h => absurd hEx h]
    nlinarith [sq_nonneg ((t.card : ℝ) - 1)]
  · have hCard0 : t.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hNe)
    have hNotEx : ¬ ∃ a ∈ s, P a := by
      rintro ⟨a, ha, hPa⟩; exact hNe ⟨a, Finset.mem_filter.mpr ⟨ha, hPa⟩⟩
    rw [ite_eq_right_iff.mpr fun h => absurd h hNotEx, hCard0]; norm_num

private lemma condExp_finset_sum_local {Ω P : Type*} [Fintype Ω] [DecidableEq P]
    (μ : FinProbSpace Ω) (F : FinFiltration Ω) (j : ℕ) (ω : Ω) (A : Finset P) (f : P → Ω → ℝ) :
    μ.condExp F j (fun ω' => ∑ p ∈ A, f p ω') ω = ∑ p ∈ A, μ.condExp F j (f p) ω := by
  induction A using Finset.induction_on with
  | empty => simp [FinProbSpace.condExp]
  | @insert p A hp ih =>
    simp only [Finset.sum_insert hp]
    rw [μ.condExp_add, ih]

private lemma condExp_sub_local {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω) (F : FinFiltration Ω)
    (j : ℕ) (X Y : Ω → ℝ) (ω : Ω) :
    μ.condExp F j (fun z => X z - Y z) ω = μ.condExp F j X ω - μ.condExp F j Y ω := by
  have h : (fun z => X z - Y z) = (fun z => X z + (-1 : ℝ) * Y z) := by funext z; ring
  rw [h, μ.condExp_add, μ.condExp_const_mul]; ring

/-- **Conditional Second-Order Bonferroni Joint Survival Exponential**
    (from verified `DyadicJointSurvivalProbe`):
    bounds `ℙ(∀ p ∈ A, ¬ deleted p | ℱ_j)` by `exp(-∑ single_hazard + ∑ distinct_pair_hazard)`. -/
theorem condExp_all_survive_le_exp {Ω P : Type*} [Fintype Ω] [DecidableEq P]
    (μ : FinProbSpace Ω) (F : FinFiltration Ω) (j : ℕ) (ω : Ω) (A : Finset P)
    (deleted : P → Ω → Prop) :
    μ.condExp F j (evInd (fun w => ∀ p ∈ A, ¬ deleted p w)) ω ≤
      Real.exp (-(∑ p ∈ A, μ.condExp F j (evInd (deleted p)) ω) +
        ∑ p ∈ A, ∑ q ∈ A.erase p, μ.condExp F j (evInd (fun w => deleted p w ∧ deleted q w)) ω) := by
  by_cases hFiber : μ.fiberProb F j ω = 0
  · simp [FinProbSpace.condExp, hFiber, (Real.exp_pos _).le]
  have hPoint : ∀ w,
      evInd (fun w => ∀ p ∈ A, ¬ deleted p w) w ≤
        1 - ((∑ p ∈ A, evInd (deleted p) w) -
          ∑ p ∈ A, ∑ q ∈ A.erase p, evInd (fun w => deleted p w ∧ deleted q w) w) := by
    intro w
    have hb := bonferroni_indicator_ge A (fun p => deleted p w)
    have hEq : evInd (fun w => ∀ p ∈ A, ¬ deleted p w) w =
        1 - (if ∃ p ∈ A, deleted p w then (1 : ℝ) else 0) := by
      by_cases h : ∃ p ∈ A, deleted p w
      · have h' : ¬ (∀ p ∈ A, ¬ deleted p w) := by
          rcases h with ⟨p, hp, hDel⟩; exact fun hAll => hAll p hp hDel
        simp [evInd, h, h']
      · have h' : ∀ p ∈ A, ¬ deleted p w := fun p hp hDel => h ⟨p, hp, hDel⟩
        simp [evInd, h, h']
    rw [hEq]
    have hpairs : (∑ p ∈ A, ∑ q ∈ A.erase p, evInd (fun z => deleted p z ∧ deleted q z) w) =
        ∑ p ∈ A, ∑ q ∈ A.erase p, if deleted p w ∧ deleted q w then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      by_cases hDel : deleted p w ∧ deleted q w <;> simp [evInd, hDel]
    rw [hpairs]
    exact sub_le_sub_left (by simpa only [evInd] using hb) 1
  have h := μ.condExp_mono F j hPoint ω
  rw [condExp_sub_local, μ.condExp_const F j 1 ω hFiber, condExp_sub_local] at h
  simp only [condExp_finset_sum_local] at h
  refine h.trans ?_
  have hExp := Real.add_one_le_exp (-(∑ p ∈ A, μ.condExp F j (evInd (deleted p)) ω) +
        ∑ p ∈ A, ∑ q ∈ A.erase p, μ.condExp F j (evInd (fun w => deleted p w ∧ deleted q w)) ω)
  linarith

private theorem pairwise_tuple_count_ge_descFactorial {F P : Type*} [Fintype F] [DecidableEq F]
    [DecidableEq P] (S K : Finset F) (sites : F → Finset P)
    (s : ℕ) (hK : K ⊆ S) (hdis : (K : Set F).PairwiseDisjoint sites) :
    K.card.descFactorial s ≤
      ((Finset.univ : Finset (Fin s ↪ F)).filter fun f =>
        (∀ i, f i ∈ S) ∧ Pairwise (fun i j => Disjoint (sites (f i)) (sites (f j)))).card := by
  let valEmb : {f : F // f ∈ K} ↪ F := ⟨Subtype.val, Subtype.val_injective⟩
  have hCard : Fintype.card (Fin s ↪ {f : F // f ∈ K}) ≤
      ((Finset.univ : Finset (Fin s ↪ F)).filter fun f =>
        (∀ i, f i ∈ S) ∧ Pairwise (fun i j => Disjoint (sites (f i)) (sites (f j)))).card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun f : Fin s ↪ {f : F // f ∈ K} => f.trans valEmb) ?_ ?_
    · intro f _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hK (f i).2, fun i j hij => ?_⟩
      apply hdis (f i).2 (f j).2
      intro heq
      exact hij (f.injective (Subtype.ext heq))
    · intro f _ g _ hEq
      ext i; exact DFunLike.congr_fun hEq i
  rwa [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe] at hCard

private theorem expect_finset_sum_local {Ω ι : Type*} [Fintype Ω] [DecidableEq ι] (μ : FinProbSpace Ω)
    (S : Finset ι) (f : ι → Ω → ℝ) :
    μ.expect (fun ω => ∑ x ∈ S, f x ω) = ∑ x ∈ S, μ.expect (f x) := by
  induction S using Finset.induction_on with
  | empty => simp [FinProbSpace.expect]
  | @insert x S hx ih =>
    simp only [Finset.sum_insert hx]
    rw [μ.expect_add, ih]

/-- **Realized Disjoint Packing Factorial-Moment Bridge** (from verified `DyadicTuplePackingProbe`):
    bounds the `s`-th factorial moment of ANY pairwise site-disjoint realized packing `K ω ⊆ R ω`
    by the sum of joint success probabilities of ordered vertex-disjoint `s`-tuples! -/
theorem realized_packing_moment_le_sum_tuple_prob {Ω F P : Type*} [Fintype Ω] [Fintype F]
    [DecidableEq F] [DecidableEq P]
    (μ : FinProbSpace Ω) (Good : Ω → Prop) (R K : Ω → Finset F) (sites : F → Finset P)
    (s : ℕ) (hK : ∀ ω, K ω ⊆ R ω) (hDis : ∀ ω, (K ω : Set F).PairwiseDisjoint sites) :
    μ.expect (fun ω => if Good ω ∧ (s : ℝ) ≤ ((K ω).card : ℝ) then
      (((K ω).card : ℝ) - (s : ℝ)) ^ s else 0) ≤
      ∑ f : Fin s ↪ F, μ.probOf (fun ω => Good ω ∧
        (∀ i, f i ∈ R ω) ∧ Pairwise (fun i j => Disjoint (sites (f i)) (sites (f j)))) := by
  let E := fun (f : Fin s ↪ F) ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
    Pairwise (fun i j => Disjoint (sites (f i)) (sites (f j)))
  have hPoint (ω : Ω) : (if Good ω ∧ (s : ℝ) ≤ ((K ω).card : ℝ) then
      (((K ω).card : ℝ) - (s : ℝ)) ^ s else 0) ≤ ∑ f : Fin s ↪ F, evInd (E f) ω := by
    by_cases h : Good ω ∧ (s : ℝ) ≤ ((K ω).card : ℝ)
    · rw [ite_eq_left_iff.mpr fun hc => absurd h hc]
      have hs : s ≤ (K ω).card := by exact_mod_cast h.2
      have hFact : ((K ω).card - s) ^ s ≤ (K ω).card.descFactorial s :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_sub_le_descFactorial (K ω).card s)
      have hCast : (((K ω).card : ℝ) - (s : ℝ)) ^ s ≤ ((K ω).card.descFactorial s : ℝ) := by
        rw [← Nat.cast_sub hs, ← Nat.cast_pow]; exact_mod_cast hFact
      refine hCast.trans ?_
      have hEq : (∑ f : Fin s ↪ F, evInd (E f) ω) =
          (((Finset.univ : Finset (Fin s ↪ F)).filter fun f =>
            (∀ i, f i ∈ R ω) ∧ Pairwise (fun i j => Disjoint (sites (f i)) (sites (f j)))).card : ℝ) := by
        simp only [evInd, E, h.1, true_and]
        rw [← Finset.sum_filter]; simp
      rw [hEq]
      exact_mod_cast pairwise_tuple_count_ge_descFactorial (R ω) (K ω) sites s (hK ω) (hDis ω)
    · rw [ite_eq_right_iff.mpr fun hc => absurd hc h]
      exact Finset.sum_nonneg fun f _ => by unfold evInd; split_ifs <;> norm_num
  calc _ ≤ μ.expect (fun ω => ∑ f : Fin s ↪ F, evInd (E f) ω) := μ.expect_mono hPoint
    _ = _ := by
        rw [expect_finset_sum_local]
        exact Finset.sum_congr rfl fun f _ => (probOf_eq_expect_evInd μ (E f)).symm

/-! ### 2. Exact Mixed Placed + Pre-Placement & Retained-Open Joint Factorization on `fullThreeBandKernel` -/

/-- Exact one-step placement dichotomy from `fullThreeBandTrans_validStep`: on every positive-probability
    transition of `fullThreeBandTrans`, either `next.placed = st.placed` OR there exists an OPEN site
    `w ∈ st.openSet` with `next.placed = insert w st.placed`. -/
lemma fullThreeBandTrans_placed_eq_or_insert_open
    {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st next : FullProcessState n L_idx)
    (hPos : 0 < fullThreeBandTrans spec k st next) :
    next.placed = st.placed ∨ ∃ w ∈ st.openSet, next.placed = insert w st.placed := by
  have hValid := fullThreeBandTrans_validStep spec k st next hPos
  unfold ValidStep FullProcessState.toProcessState at hValid
  dsimp only at hValid
  cases hAb : st.aborted
  · rw [hAb] at hValid
    simp only [Bool.false_eq_true, ↓reduceIte] at hValid
    rcases hValid with ⟨_, hPEq, _⟩ | ⟨w, hwOpen, _, hPEq, _⟩
    · exact Or.inl hPEq
    · exact Or.inr ⟨w, hwOpen, hPEq⟩
  · rw [hAb] at hValid
    simp only [↓reduceIte] at hValid
    exact Or.inl (congrArg ProcessState.placed hValid)

/-- Helper: on any positive-probability trajectory of `fullThreeBandKernel`, every site
    `z ∈ (ω k).placed` has a birth step `j < k` where `z ∈ (ω (j+1)).placed \ (ω j).placed`,
    and at that birth step `z ∈ (ω j).openSet`! -/
private lemma fullThreeBandKernel_exists_birth_step
    {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    {ω : Fin (N + 1) → FullProcessState n L_idx}
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω)
    {k : ℕ} (hk : k ≤ N) {z : Fin n × Fin n}
    (hz : z ∈ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed) :
    ∃ j : Fin k,
      z ∈ (ω ⟨j.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le j.2 hk)⟩).placed ∧
      z ∉ (ω ⟨j.1, lt_of_lt_of_le (lt_trans j.2 (Nat.lt_succ_self k)) (Nat.succ_le_succ hk)⟩).placed ∧
      z ∈ (ω ⟨j.1, lt_of_lt_of_le (lt_trans j.2 (Nat.lt_succ_self k)) (Nat.succ_le_succ hk)⟩).openSet := by
  induction k with
  | zero =>
    have hInit : ω 0 = initFullState n L_idx := by
      by_contra hne
      have h0 : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω = 0 := by
        change (if ω 0 = initFullState n L_idx then (1 : ℝ) else 0) * _ = 0
        rw [ite_eq_right_iff.mpr fun h => absurd h hne, zero_mul]
      rw [h0] at hProb; exact lt_irrefl 0 hProb
    have hIdx0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) = 0 := rfl
    rw [hIdx0, hInit] at hz
    exact absurd hz (Finset.notMem_empty z)
  | succ m ih =>
    have hm : m ≤ N := Nat.le_of_succ_le hk
    by_cases hOld : z ∈ (ω ⟨m, Nat.lt_succ_of_le hm⟩).placed
    · obtain ⟨j, hj1, hj2, hj3⟩ := ih hm hOld
      exact ⟨j.castSucc, hj1, hj2, hj3⟩
    · have hmLt : m < N := Nat.lt_of_succ_le hk
      have hTransPos : 0 < fullThreeBandTrans spec m (ω ⟨m, Nat.lt_succ_of_le hm⟩)
          (ω ⟨m + 1, Nat.lt_succ_of_le hk⟩) := by
        by_contra hLe; push Not at hLe
        have h0 : fullThreeBandTrans spec m (ω ⟨m, Nat.lt_succ_of_le hm⟩)
            (ω ⟨m + 1, Nat.lt_succ_of_le hk⟩) = 0 :=
          le_antisymm hLe ((fullThreeBandKernel spec).nonneg m _ _)
        have hProd0 : (∏ i : Fin N, (fullThreeBandKernel spec).trans i.1 (ω i.castSucc) (ω i.succ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (⟨m, hmLt⟩ : Fin N)) h0
        have hP0 : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω = 0 := by
          change (if ω 0 = initFullState n L_idx then (1 : ℝ) else 0) * _ = 0
          rw [hProd0, mul_zero]
        rw [hP0] at hProb; exact lt_irrefl 0 hProb
      rcases fullThreeBandTrans_placed_eq_or_insert_open spec m _ _ hTransPos with hEq | ⟨w, hwOpen, hIns⟩
      · rw [hEq] at hz; exact absurd hz hOld
      · have hzIns : z ∈ insert w (ω ⟨m, Nat.lt_succ_of_le hm⟩).placed := hIns ▸ hz
        have hzw : z = w := (Finset.mem_insert.mp hzIns).resolve_right hOld
        exact ⟨Fin.last m, hz, hOld, hzw ▸ hwOpen⟩

private lemma fullThreeBandKernel_birth_step_inj
    {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    {ω : Fin (N + 1) → FullProcessState n L_idx}
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω)
    {j : ℕ} (hj : j < N) {z₁ z₂ : Fin n × Fin n}
    (h1In : z₁ ∈ (ω ⟨j + 1, Nat.succ_lt_succ hj⟩).placed)
    (h1Out : z₁ ∉ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed)
    (h2In : z₂ ∈ (ω ⟨j + 1, Nat.succ_lt_succ hj⟩).placed)
    (h2Out : z₂ ∉ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed) :
    z₁ = z₂ := by
  have hTransPos : 0 < fullThreeBandTrans spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)
      (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) := by
    by_contra hLe; push Not at hLe
    have h0 : fullThreeBandTrans spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)
        (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) = 0 :=
      le_antisymm hLe ((fullThreeBandKernel spec).nonneg j _ _)
    have hProd0 : (∏ i : Fin N, (fullThreeBandKernel spec).trans i.1 (ω i.castSucc) (ω i.succ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : Fin N)) h0
    have hP0 : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω = 0 := by
      change (if ω 0 = initFullState n L_idx then (1 : ℝ) else 0) * _ = 0
      rw [hProd0, mul_zero]
    rw [hP0] at hProb; exact lt_irrefl 0 hProb
  rcases fullThreeBandTrans_placed_eq_or_insert_open spec j _ _ hTransPos with hEq | ⟨w, _, hIns⟩
  · rw [hEq] at h1In; exact absurd h1In h1Out
  · rw [hIns] at h1In h2In
    have h1w : z₁ = w := (Finset.mem_insert.mp h1In).resolve_right h1Out
    have h2w : z₂ = w := (Finset.mem_insert.mp h2In).resolve_right h2Out
    exact h1w.trans h2w.symm

/-- Active surviving target set at step `j` for a fixed birth schedule `τ : {z // z ∈ T_pl} ↪ Fin k`:
    all retained-open sites `U_op` PLUS all placed sites `z ∈ T_pl` whose birth time satisfies `j < (τ z).1`
    (so they MUST remain open through step `j + 1` in order to still be open when selected at `τ z`!). -/
noncomputable def aliveAtSchedule {n k : ℕ} (T_pl U_op : Finset (Fin n × Fin n))
    (τ : {z // z ∈ T_pl} ↪ Fin k) (j : ℕ) : Finset (Fin n × Fin n) :=
  U_op ∪ T_pl.filter (fun z => ∃ hz : z ∈ T_pl, j < (τ ⟨z, hz⟩).1)

lemma aliveAtSchedule_subset_union {n k : ℕ} (T_pl U_op : Finset (Fin n × Fin n))
    (τ : {z // z ∈ T_pl} ↪ Fin k) (j : ℕ) :
    aliveAtSchedule T_pl U_op τ j ⊆ U_op ∪ T_pl :=
  Finset.union_subset_union_right (Finset.filter_subset _ _)

lemma aliveAtSchedule_anti {n k : ℕ} (T_pl U_op : Finset (Fin n × Fin n))
    (τ : {z // z ∈ T_pl} ↪ Fin k) {j₁ j₂ : ℕ} (hLe : j₁ ≤ j₂) :
    aliveAtSchedule T_pl U_op τ j₂ ⊆ aliveAtSchedule T_pl U_op τ j₁ := by
  intro x hx
  rcases Finset.mem_union.mp hx with hU | hT
  · exact Finset.mem_union_left _ hU
  · rcases Finset.mem_filter.mp hT with ⟨hxT, hz, hLt⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxT, hz, lt_of_le_of_lt hLe hLt⟩)

/-- **EXACT PRE-PLACEMENT-SURVIVAL-INTEGRATED MIXED PLACED + OPEN JOINT FACTORIZATION ON `fullThreeBandKernel`**:
    For ANY placed subset `T_pl` and retained-open subset `U_op`, integrates ALL pre-placement survival
    factors `exp(-∑_{i < j} h_lo i z)` DIRECTLY INSIDE each placed vertex's time sum `∑_{j < k} p_step j z`,
    completely eliminating the `1/q` loss!
    ```
      ℙ(k ≤ I ∧ T_pl ⊆ (ω k).placed ∧ U_op ⊆ (ω k).openSet)
        ≤ exp(|T_pl| * h_max + ∑_{j < k} pair_err j)
          * (∏_{u ∈ U_op} exp(-∑_{j < k} h_lo j u))
          * (∏_{z ∈ T_pl} ∑_{j < k} p_step j z * exp(-∑_{i < j} h_lo i z))!
    ```
    Notice also that `hSingleLo` and `hPairHi` are ONLY ever queried on `u, v ∈ (ω j).openSet`! -/
theorem fullThreeBandKernel_placed_and_open_exp_prob_le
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
      (∀ z ∈ T_pl,
        (∑ c ∈ spec.A_cur j,
          if z ∈ st.openSet ∩ spec.cellPts c then
            spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
          else 0) ≤ p_step j z))
    (hSingleLo : ∀ (j : ℕ) (hj : j < k), ∀ ω, j < prefixStop rStop ω →
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
      let ℱ := pathFiltration (FullProcessState n L_idx) N
      let st := ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩
      ∀ u ∈ U_op ∪ T_pl, u ∈ st.openSet →
        h_lo j u ≤ μ.condExp ℱ j (evInd fun ω' => u ∉ (ω' ⟨j + 1, Nat.succ_lt_succ (lt_of_lt_of_le hj hk)⟩).openSet) ω)
    (hPairHi : ∀ (j : ℕ) (hj : j < k), ∀ ω, j < prefixStop rStop ω →
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
      let ℱ := pathFiltration (FullProcessState n L_idx) N
      let st := ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩
      ∀ A ⊆ U_op ∪ T_pl, A ⊆ st.openSet →
        (∑ u ∈ A, ∑ v ∈ A.erase u,
          μ.condExp ℱ j (evInd fun ω' =>
            u ∉ (ω' ⟨j + 1, Nat.succ_lt_succ (lt_of_lt_of_le hj hk)⟩).openSet ∧
            v ∉ (ω' ⟨j + 1, Nat.succ_lt_succ (lt_of_lt_of_le hj hk)⟩).openSet) ω) ≤ pair_err j) :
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
  -- If `T_pl` and `U_op` overlap, the event has probability `0` since `st.placed` and `st.openSet` are disjoint!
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
          apply hDisjTU
          rw [Finset.disjoint_left]
          intro x hxPl hxOp
          exact Finset.disjoint_left.mp hInvK.2.1 (hOp hxOp) (hPl hxPl)
        simp only [hNotEv, ↓reduceIte]
      · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hProb) (μ.prob_nonneg ω)
        split_ifs <;> simp [h0]
    rw [hZero]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
      (Finset.prod_nonneg fun z hz => Finset.sum_nonneg fun j hj =>
        mul_nonneg (hp0 j (Finset.mem_range.mp hj) z hz) (Real.exp_pos _).le)
  -- Main case: `Disjoint T_pl U_op`. For each schedule `τ : {z // z ∈ T_pl} ↪ Fin k`,
  -- track BOTH placement at `j ∈ Im(τ)` AND survival of `aliveAtSchedule T_pl U_op τ j` at `j ∉ Im(τ)`
  -- (plus keeping `aliveAtSchedule T_pl U_op τ (j+1) ⊆ (ω (j+1)).openSet` at every step so every site is open)!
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
  -- Step 1: Bound `μ.probOf (PrefEv τ k)` for each fixed injective schedule `τ`!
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
          have hPrefJ : j ≤ I ω ∧
              (∀ (i : ℕ) (hi : i ≤ j),
                aliveAtSchedule T_pl U_op τ i ⊆ (ω ⟨i, Nat.lt_succ_of_le (le_trans (le_trans hi hjLe) hk)⟩).openSet) ∧
              ∀ i < j, StepReq τ i ω := by
            have := hG.1; dsimp only [PrefEv] at this; rwa [dif_pos hjLe] at this
          dsimp only [cap]
          rw [dif_pos hjLt]
          split_ifs with hEx
          · set z := Classical.choose hEx
            by_cases hFib : μ.fiberProb ℱ j ω = 0
            · have h0 : μ.condExp ℱ j (evInd (StepReq τ j)) ω = 0 := by
                unfold FinProbSpace.condExp; rw [ite_eq_left_iff.mpr fun h => absurd hFib h]
              rw [h0]; exact hp0 j hjLt z.1 z.2
            · rcases hGoodStep j hjLt ω hG.2 with ⟨hNA, hNE, hPSt⟩
              have hFibNN : 0 ≤ μ.fiberProb ℱ j ω := by
                unfold FinProbSpace.fiberProb
                exact Finset.sum_nonneg fun ω' _ => by split_ifs; exact μ.prob_nonneg _; exact le_rfl
              have hMono : μ.condExp ℱ j (evInd (StepReq τ j)) ω ≤
                  μ.condExp ℱ j (fun ω' => if z.1 ∈ (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩).placed ∧
                    z.1 ∉ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).placed then (1 : ℝ) else 0) ω := by
                unfold FinProbSpace.condExp
                rw [ite_eq_right_iff.mpr fun h => absurd h hFib,
                    ite_eq_right_iff.mpr fun h => absurd h hFib]
                refine div_le_div_of_nonneg_right ?_ hFibNN
                refine Finset.sum_le_sum fun ω' _ => ?_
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
            have hEqFn : evInd (StepReq τ j) =
                evInd (fun ω' => ∀ u ∈ Aj, ¬ (u ∉ (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩).openSet)) := by
              funext ω'
              simp only [evInd, StepReq, hjLt, hEx, ↓reduceDIte, Aj]
              have hIff : aliveAtSchedule T_pl U_op τ j ⊆ (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩).openSet ↔
                  ∀ u ∈ aliveAtSchedule T_pl U_op τ j, ¬ (u ∉ (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩).openSet) := by
                simp [Finset.subset_iff]
              by_cases h : aliveAtSchedule T_pl U_op τ j ⊆ (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩).openSet
              · rw [if_pos h, if_pos (hIff.mp h)]
              · have h' : ¬ ∀ u ∈ aliveAtSchedule T_pl U_op τ j, ¬ (u ∉ (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩).openSet) :=
                  fun hc => h (hIff.mpr hc)
                rw [if_neg h, if_neg h']
            rw [hEqFn]
            refine le_trans (condExp_all_survive_le_exp μ ℱ j ω Aj
              (fun u ω' => u ∉ (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩).openSet)) ?_
            dsimp only [survCap]
            apply Real.exp_le_exp.mpr
            have hS := Finset.sum_le_sum (fun u hu =>
              hSingleLo j hjLt ω hG.2 u (hAjSubUT hu) (hAjOpen hu))
            have hP := hPairHi j hjLt ω hG.2 Aj hAjSubUT hAjOpen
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
    -- Now rewrite `∏ j ∈ range k, cap j` into the exact integrated pre-placement survival form!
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
        dsimp only [cap]
        rw [dif_pos (τ z).2, dif_pos hEx, hCh]
      have hSurvOnGe : Real.exp (-((T_pl.card : ℝ) * h_max)) ≤ ∏ j ∈ ImT, survCap j.1 := by
        have hCardIm : ImT.card = T_pl.card := by
          dsimp only [ImT]
          rw [Finset.card_image_of_injective _ τ.injective, Finset.card_univ, Fintype.card_coe]
        dsimp only [survCap]
        rw [← Real.exp_sum]
        apply Real.exp_le_exp.mpr
        have hSumLe : ∑ j ∈ ImT, (-h_max) ≤
            ∑ j ∈ ImT, (-(∑ u ∈ aliveAtSchedule T_pl U_op τ j.1, h_lo j.1 u) + pair_err j.1) :=
          Finset.sum_le_sum fun j _ => by
            linarith [hMaxGe j.1 j.2 (aliveAtSchedule T_pl U_op τ j.1) (aliveAtSchedule_subset_union T_pl U_op τ j.1)]
        rw [Finset.sum_const, nsmul_eq_mul, hCardIm] at hSumLe
        linarith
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
          intro j
          unfold aliveAtSchedule
          have hDisjJ : Disjoint U_op (T_pl.filter fun z => ∃ hz : z ∈ T_pl, j.1 < (τ ⟨z, hz⟩).1) :=
            Disjoint.mono_right (Finset.filter_subset _ _) hDisjTU.symm
          rw [Finset.sum_union hDisjJ]
          congr 1
          rw [Finset.sum_filter, ← Finset.sum_coe_sort T_pl]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hIff : (∃ hz : z.1 ∈ T_pl, j.1 < (τ ⟨z.1, hz⟩).1) ↔ j.1 < (τ z).1 :=
            ⟨fun ⟨_, h⟩ => h, fun h => ⟨z.2, h⟩⟩
          by_cases hLt : j.1 < (τ z).1
          · rw [ite_eq_left_iff.mpr fun h => absurd (hIff.mpr hLt) h,
                ite_eq_left_iff.mpr fun h => absurd hLt h]
          · rw [ite_eq_right_iff.mpr fun h => absurd (hIff.mp h) hLt,
                ite_eq_right_iff.mpr fun h => absurd h hLt]
        simp_rw [hSplitAlive]
        rw [Finset.sum_add_distrib]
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
            have hMul := mul_le_mul_of_nonneg_right hOneLe (mul_nonneg hPNN hOffNN)
            linarith
        _ = Real.exp ((T_pl.card : ℝ) * h_max) *
              ((∏ j ∈ ImT, survCap j.1) * (∏ j ∈ ImTᶜ, survCap j.1)) *
              (∏ z : {z // z ∈ T_pl}, p_step (τ z).1 z.1) := by ring
        _ = Real.exp ((T_pl.card : ℝ) * h_max) *
              (∏ j : Fin k, survCap j.1) *
              (∏ z : {z // z ∈ T_pl}, p_step (τ z).1 z.1) := by
            rw [← Finset.prod_union hDisj, hCov]
        _ = Real.exp ((T_pl.card : ℝ) * h_max + ∑ j ∈ Finset.range k, pair_err j) *
              (∏ u ∈ U_op, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
              (∏ z : {z // z ∈ T_pl}, p_step (τ z).1 z.1 * Real.exp (-(∑ i ∈ Finset.range (τ z).1, h_lo i z.1))) := by
            rw [hFullSurvEq, Real.exp_add, Finset.prod_mul_distrib]; ring
    exact le_trans (hTower k le_rfl) hProdComp
  -- Step 2: Cover `{k ≤ I ∧ T_pl ⊆ (ω k).placed ∧ U_op ⊆ (ω k).openSet}` on positive-prob paths by `⋃_τ PrefEv τ k`!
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
          | zero =>
            intro m₁ hLe hm₂
            have hm10 : m₁ = 0 := Nat.eq_zero_of_le_zero hLe
            subst hm10
            exact Finset.Subset.refl _
          | succ m ih =>
            intro m₁ hLe hm₂
            rcases Nat.eq_or_lt_of_le hLe with rfl | hLt
            · exact Finset.Subset.refl _
            · have hLe' : m₁ ≤ m := Nat.lt_succ_iff.mp hLt
              have hStepPos : 0 < fullThreeBandTrans spec m (ω ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm₂)⟩)
                  (ω ⟨m + 1, Nat.lt_succ_of_le hm₂⟩) := by
                by_contra hNP; push Not at hNP
                have h0 := le_antisymm hNP ((fullThreeBandKernel spec).nonneg m _ _)
                have hP0 : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω = 0 := by
                  change (if ω 0 = initFullState n L_idx then (1 : ℝ) else 0) * _ = 0
                  rw [Finset.prod_eq_zero (Finset.mem_univ (⟨m, Nat.lt_of_succ_le hm₂⟩ : Fin N)) h0, mul_zero]
                rw [hP0] at hProb; exact lt_irrefl 0 hProb
              exact Finset.Subset.trans (fullThreeBandTrans_openSet_subset spec m _ _ hStepPos)
                (ih m₁ hLe' (Nat.le_of_succ_le hm₂))
        have hExTau : ∃ τ : {z // z ∈ T_pl} ↪ Fin k, PrefEv τ k ω := by
          have hBirth : ∀ z : {z // z ∈ T_pl}, ∃ j : Fin k,
              z.1 ∈ (ω ⟨j.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le j.2 hk)⟩).placed ∧
              z.1 ∉ (ω ⟨j.1, lt_of_lt_of_le (lt_trans j.2 (Nat.lt_succ_self k)) (Nat.succ_le_succ hk)⟩).placed ∧
              z.1 ∈ (ω ⟨j.1, lt_of_lt_of_le (lt_trans j.2 (Nat.lt_succ_self k)) (Nat.succ_le_succ hk)⟩).openSet :=
            fun z => fullThreeBandKernel_exists_birth_step spec hProb hk (hEv.2.1 z.2)
          let f : {z // z ∈ T_pl} → Fin k := fun z => Classical.choose (hBirth z)
          have hfSpec : ∀ z : {z // z ∈ T_pl},
              z.1 ∈ (ω ⟨(f z).1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le (f z).2 hk)⟩).placed ∧
              z.1 ∉ (ω ⟨(f z).1, lt_of_lt_of_le (lt_trans (f z).2 (Nat.lt_succ_self k)) (Nat.succ_le_succ hk)⟩).placed ∧
              z.1 ∈ (ω ⟨(f z).1, lt_of_lt_of_le (lt_trans (f z).2 (Nat.lt_succ_self k)) (Nat.succ_le_succ hk)⟩).openSet :=
            fun z => Classical.choose_spec (hBirth z)
          have hfInj : Function.Injective f := fun z₁ z₂ hEq => by
            have h1 := hfSpec z₁
            have h2 := hfSpec z₂
            rw [hEq] at h1
            exact Subtype.ext (fullThreeBandKernel_birth_step_inj spec hProb
              (lt_of_lt_of_le (f z₂).2 hk) h1.1 h1.2.1 h2.1 h2.2.1)
          let τ : {z // z ∈ T_pl} ↪ Fin k := ⟨f, hfInj⟩
          have hAliveOpen : ∀ (m : ℕ) (hm : m ≤ k),
              aliveAtSchedule T_pl U_op τ m ⊆ (ω ⟨m, Nat.lt_succ_of_le (le_trans hm hk)⟩).openSet := by
            intro m hm x hx
            rcases Finset.mem_union.mp hx with hU | hT
            · exact hOpenMono k m hm hk (hEv.2.2 hU)
            · rcases Finset.mem_filter.mp hT with ⟨hxT, hxT', hLt⟩
              have hBirthOpen := (hfSpec ⟨x, hxT'⟩).2.2
              exact hOpenMono (f ⟨x, hxT'⟩).1 m (le_of_lt hLt) (le_trans (f ⟨x, hxT'⟩).2.le hk) hBirthOpen
          refine ⟨τ, ?_⟩
          dsimp only [PrefEv]
          rw [dif_pos le_rfl]
          refine ⟨hEv.1, hAliveOpen, fun j hj => ?_⟩
          dsimp only [StepReq]
          rw [dif_pos hj]
          split_ifs with hEx
          · set z := Classical.choose hEx
            have hzEq : f z = ⟨j, hj⟩ := Classical.choose_spec hEx
            have hSpecZ := hfSpec z
            have hVal : (f z).1 = j := congrArg Fin.val hzEq
            refine ⟨by simpa only [hVal] using hSpecZ.1,
                    by simpa only [hVal] using hSpecZ.2.1,
                    hAliveOpen (j + 1) hj⟩
          · intro x hx
            rcases Finset.mem_union.mp hx with hU | hT
            · exact hOpenMono k (j + 1) hj hk (hEv.2.2 hU)
            · rcases Finset.mem_filter.mp hT with ⟨hxT, hxT', hLt⟩
              have hBirthOpen := (hfSpec ⟨x, hxT'⟩).2.2
              exact hOpenMono (f ⟨x, hxT'⟩).1 (j + 1) hLt (le_trans (f ⟨x, hxT'⟩).2.le hk) hBirthOpen
        rw [if_pos hEv, if_pos hExTau]
      · rw [if_neg hEv]
        split_ifs
        · exact hProb.le
        · exact le_rfl
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hProb) (μ.prob_nonneg ω)
      simp [h0]
  -- Step 3: Union bound over all injections `τ : {z // z ∈ T_pl} ↪ Fin k`, then factor via `Fintype.prod_sum`!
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
      _ = ∏ z : {z // z ∈ T_pl}, ∑ j : Fin k, g z j :=
          (Fintype.prod_sum g).symm
      _ = ∏ z : {z // z ∈ T_pl}, ∑ j ∈ Finset.range k,
            p_step j z.1 * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z.1)) :=
          Finset.prod_congr rfl fun z _ =>
            Fin.sum_univ_eq_sum_range (fun j => p_step j z.1 * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z.1))) k
      _ = ∏ z ∈ T_pl, ∑ j ∈ Finset.range k,
            p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)) :=
          Finset.prod_coe_sort T_pl (fun z => ∑ j ∈ Finset.range k, p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)))
  calc μ.probOf (fun ω => k ≤ I ω ∧ T_pl ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∧
          U_op ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet)
      ≤ μ.probOf (fun ω => ∃ τ : {z // z ∈ T_pl} ↪ Fin k, PrefEv τ k ω) := hCover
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
    _ ≤ Real.exp ((T_pl.card : ℝ) * h_max + ∑ j ∈ Finset.range k, pair_err j) *
          (∏ u ∈ U_op, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
          (∏ z ∈ T_pl, ∑ j ∈ Finset.range k,
            p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z))) :=
        mul_le_mul_of_nonneg_left hSumInjLe hFactorNN

/-! ### 2b. Exact Retained Band-3 + Combined `pThin` Survival Bound (Single-Coin Faithful!) -/

private lemma sum_bernWeight_all_false_local {P : Type*} [Fintype P] [DecidableEq P]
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

lemma pSub_le_pThin_of_live {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx) (v : Fin n × Fin n)
    (hv : v ∈ st.openSet ∩ spec.livePts k) (hSub : spec.pSub k v ≤ 1) :
    spec.pSub k v ≤ pThinOfState spec k st v := by
  unfold pThinOfState
  rw [if_pos hv]
  refine le_min hSub (le_max_of_le_right ?_)
  linarith [le_max_left 0 (spec.hLowMax k - band2DelProb spec k st v)]

private lemma stepFromCoins_member_implies_retained {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx) (w v : Fin n × Fin n)
    (virt : L_idx → Bool) (thin : (Fin n × Fin n) → Bool)
    (h : v ∈ (stepFromCoins spec.linePts st w virt thin).openSet) :
    w ∉ band3KillerSet spec st v ∧ thin v = false := by
  unfold stepFromCoins at h
  have hFilter := Finset.mem_filter.mp h
  refine ⟨?_, hFilter.2⟩
  intro hw
  have hGeo : v ∈ geometricBlocked st.placed w := (Finset.mem_filter.mp hw).2.1
  exact (Finset.mem_sdiff.mp hFilter.1).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hGeo))

/-- **Single-Coin-Faithful Retained Joint Survival Bound** (ported from verified `DyadicConcreteSurvivalProbe`):
    retains Band-3 killers and the single combined `pThin` coin (using `pSub ≤ pThin` on live open sites,
    never falsely splitting `pThin` into two independent coins!). -/
theorem fullThreeBandKernel_oneStep_survive_le_retained {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N) (A : Finset (Fin n × Fin n))
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (hLive : A ⊆ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.livePts k)
    (hSub : ∀ v ∈ A, spec.pSub k v ≤ 1) :
    (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
      (pathFiltration (FullProcessState n L_idx) N) k
      (evInd (fun ω' => ∀ v ∈ A, v ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet)) ω ≤
      let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
      (∑ c ∈ spec.A_cur k, spec.pCell k c *
        ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c,
            if ∀ v ∈ A, w ∉ band3KillerSet spec st v then (1 : ℝ) else 0)) *
        (∏ v ∈ A, (1 - spec.pSub k v)) := by
  let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
  let f : FullProcessState n L_idx → ℝ := evInd (fun next => ∀ v ∈ A, v ∈ next.openSet)
  let cl (w : Fin n × Fin n) : ℝ := if ∀ v ∈ A, w ∉ band3KillerSet spec st v then 1 else 0
  let sep := ∏ v ∈ A, (1 - spec.pSub k v)
  change (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
    (pathFiltration (FullProcessState n L_idx) N) k (fun ω' => f (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) ω ≤
    (∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
      ∑ w ∈ st.openSet ∩ spec.cellPts c, cl w)) * sep
  rw [fullThreeBandKernel_oneStep_expect spec hk f ω hFiber hNotAb hNonempty]
  have hLocal (w : Fin n × Fin n) (virt : L_idx → Bool) :
      (∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
          f (stepFromCoins spec.linePts st w virt thin)) ≤ cl w * sep := by
    have hPt (thin : (Fin n × Fin n) → Bool) : f (stepFromCoins spec.linePts st w virt thin) ≤
        cl w * (if ∀ v ∈ A, thin v = false then (1 : ℝ) else 0) := by
      by_cases hh : ∀ v ∈ A, v ∈ (stepFromCoins spec.linePts st w virt thin).openSet
      · have hp : ∀ v ∈ A, w ∉ band3KillerSet spec st v :=
          fun v hv => (stepFromCoins_member_implies_retained spec st w v virt thin (hh v hv)).1
        have hT : ∀ v ∈ A, thin v = false :=
          fun v hv => (stepFromCoins_member_implies_retained spec st w v virt thin (hh v hv)).2
        dsimp only [f, evInd, cl]
        rw [if_pos hh, if_pos hp, if_pos hT, one_mul]
      · unfold f evInd cl
        rw [if_neg hh]
        split_ifs <;> norm_num
    calc _ ≤ ∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
              (cl w * (if ∀ v ∈ A, thin v = false then (1 : ℝ) else 0)) := by
          refine Finset.sum_le_sum fun thin _ => mul_le_mul_of_nonneg_left (hPt thin) ?_
          exact bernWeight_nonneg (fun v => (pThinOfState_bounds spec k st v).1)
            (fun v => (pThinOfState_bounds spec k st v).2) thin
      _ = cl w * (∏ v ∈ A, (1 - pThinOfState spec k st v)) := by
          simp_rw [mul_left_comm (bernWeight _ _) (cl w)]
          rw [← Finset.mul_sum, sum_bernWeight_all_false_local]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left ?_ (by unfold cl; split_ifs <;> norm_num)
          exact prod_le_prod_real (fun v _ => sub_nonneg.mpr (pThinOfState_bounds spec k st v).2)
            (fun v hv => sub_le_sub_left (pSub_le_pThin_of_live spec k st v (hLive hv) (hSub v hv)) 1)
  calc _ ≤ ∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ w ∈ st.openSet ∩ spec.cellPts c, cl w * sep) := by
        refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ?_ (spec.hp0 k c hc)
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
        calc _ ≤ ∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt * (cl w * sep) := by
              refine Finset.sum_le_sum fun virt _ => mul_le_mul_of_nonneg_left (hLocal w virt) ?_
              exact bernWeight_nonneg (fun l => (pVirtOfState_bounds spec k st l).1)
                (fun l => (pVirtOfState_bounds spec k st l).2) virt
          _ = _ := by rw [← Finset.sum_mul, sum_bernWeight, one_mul]
    _ = _ := by simp only [← Finset.sum_mul, ← mul_assoc]

/-! ### 3. Exact One-Step Distinct-Pair Deletion Hazard & General-Position Geometric Intersection Cap -/

/-- Exact one-step shared geometric pair-deletion probability on `fullThreeBandKernel`:
    `∑ c ∈ A_cur k, pCell k c * |(V_k(c) ∩ geometricBlocked S u ∩ geometricBlocked S v)| / |V_k(c)|`. -/
noncomputable def geomPairDelProb {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (u v : Fin n × Fin n) : ℝ :=
  realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
    (geometricBlocked st.placed u ∩ geometricBlocked st.placed v)

/-- Exact one-step single-site geometric deletion probability `realHitProb ... (geometricBlocked S u)`. -/
noncomputable def geomDelProb {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (u : Fin n × Fin n) : ℝ :=
  realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
    (geometricBlocked st.placed u)

/-- **DETERMINISTIC GENERAL-POSITION OFF-LINE JOINT GEOMETRIC BLOCKER CAP**:
    For ANY set `S` and ANY two distinct non-placed lattice sites `u ≠ v` (`u ∉ S`, `v ∉ S`), every
    joint geometric blocker `w ∈ geometricBlocked S u ∩ geometricBlocked S v` NOT lying on the line
    `L(u, v)` is uniquely determined as the intersection of `L(p₁, u)` and `L(p₂, v)` for some
    `(p₁, p₂) ∈ S × S`. Hence `|((geometricBlocked S u ∩ geometricBlocked S v).filter (¬ Collinear u v ·))| ≤ S.card ^ 2`! -/
theorem card_geometricBlocked_inter_offLine_le {n : ℕ} {S : Finset (Fin n × Fin n)}
    {u v : Fin n × Fin n} (huv : u ≠ v) (huS : u ∉ S) (hvS : v ∉ S) :
    ((geometricBlocked S u ∩ geometricBlocked S v).filter fun w =>
      ¬ Collinear (toZ u) (toZ v) (toZ w)).card ≤ S.card ^ 2 := by
  let Off := (geometricBlocked S u ∩ geometricBlocked S v).filter fun w =>
    ¬ Collinear (toZ u) (toZ v) (toZ w)
  have hDet : ∀ w ∈ Off, ∃ pq : (Fin n × Fin n) × (Fin n × Fin n),
      pq ∈ S ×ˢ S ∧ Collinear (toZ pq.1) (toZ u) (toZ w) ∧ Collinear (toZ pq.2) (toZ v) (toZ w) := by
    intro w hw
    have hInter := (Finset.mem_filter.mp hw).1
    have hNotCol : ¬ Collinear (toZ u) (toZ v) (toZ w) := (Finset.mem_filter.mp hw).2
    have hwu : w ≠ u := fun h => hNotCol (by subst h; unfold Collinear; ring)
    have hwv : w ≠ v := fun h => hNotCol (by subst h; unfold Collinear; ring)
    have hBu := (Finset.mem_filter.mp (Finset.mem_inter.mp hInter).1).2
    have hBv := (Finset.mem_filter.mp (Finset.mem_inter.mp hInter).2).2
    rcases hBu with rfl | ⟨p₁, hp₁, hC1⟩
    · exact absurd rfl hwu
    · rcases hBv with rfl | ⟨p₂, hp₂, hC2⟩
      · exact absurd rfl hwv
      · exact ⟨(p₁, p₂), Finset.mem_product.mpr ⟨hp₁, hp₂⟩, hC1, hC2⟩
  let wit : (Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n) := fun w =>
    if hw : w ∈ Off then Classical.choose (hDet w hw) else (u, v)
  have hMaps : Set.MapsTo wit (Off : Set (Fin n × Fin n)) ((S ×ˢ S : Finset _) : Set _) := by
    intro w hw
    have hwF : w ∈ Off := Finset.mem_coe.mp hw
    dsimp only [wit]; rw [dif_pos hwF]
    exact Finset.mem_coe.mpr (Classical.choose_spec (hDet w hwF)).1
  have hInj : Set.InjOn wit (Off : Set (Fin n × Fin n)) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hw1F : w₁ ∈ Off := Finset.mem_coe.mp hw₁
    have hw2F : w₂ ∈ Off := Finset.mem_coe.mp hw₂
    dsimp only [wit] at hEq
    rw [dif_pos hw1F, dif_pos hw2F] at hEq
    set pq := Classical.choose (hDet w₁ hw1F)
    have h1 := Classical.choose_spec (hDet w₁ hw1F)
    have h2 := Classical.choose_spec (hDet w₂ hw2F)
    rw [← hEq] at h2
    by_contra hne
    have hZne : toZ w₁ ≠ toZ w₂ := fun h => hne (toZ_injective h)
    have hNotCol1 : ¬ Collinear (toZ u) (toZ v) (toZ w₁) := (Finset.mem_filter.mp hw1F).2
    have hpu : pq.1 ≠ u := fun h => huS (h ▸ (Finset.mem_product.mp h1.1).1)
    have hpv : pq.2 ≠ v := fun h => hvS (h ▸ (Finset.mem_product.mp h1.1).2)
    have hColUW : Collinear (toZ w₁) (toZ w₂) (toZ u) := by
      have hpzu : toZ pq.1 ≠ toZ u := fun h => hpu (toZ_injective h)
      exact collinear_three_of_line hpzu h1.2.1 h2.2.1 (by unfold Collinear; ring)
    have hColVW : Collinear (toZ w₁) (toZ w₂) (toZ v) := by
      have hpzv : toZ pq.2 ≠ toZ v := fun h => hpv (toZ_injective h)
      exact collinear_three_of_line hpzv h1.2.2 h2.2.2 (by unfold Collinear; ring)
    exact hNotCol1 (collinear_three_of_line hZne hColUW hColVW (by unfold Collinear; ring))
  calc Off.card ≤ (S ×ˢ S).card := Finset.card_le_card_of_injOn wit hMaps hInj
    _ = S.card ^ 2 := by rw [Finset.card_product, sq]

/-- Exact Step-(2) real-placement killer set for open site `x`: all sites `w` whose placement deletes
    `x` either via `geometricBlocked st.placed x` OR by closing a state-1 Band-1 line `l ∈ band1CloseSet st x`. -/
noncomputable def step2KillerSet {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx) (x : Fin n × Fin n) :
    Finset (Fin n × Fin n) :=
  geometricBlocked st.placed x ∪ (band1CloseSet spec st x).biUnion spec.linePts

/-- Exact one-step shared Step-(2) pair-deletion probability on `fullThreeBandKernel`. -/
noncomputable def step2PairDelProb {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (u v : Fin n × Fin n) : ℝ :=
  realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
    (step2KillerSet spec st u ∩ step2KillerSet spec st v)

/-- Exact one-step single-site Step-(2) deletion probability on `fullThreeBandKernel`. -/
noncomputable def step2DelProb {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (u : Fin n × Fin n) : ℝ :=
  realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
    (step2KillerSet spec st u)

/-- Exact Bernoulli product pair-marginal `∑ b, bernWeight p b * 1_{b i₁} * 1_{b i₂} = p i₁ * p i₂` for `i₁ ≠ i₂`. -/
private lemma sum_bernWeight_pair_ite_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) {i₁ i₂ : ι} (hne : i₁ ≠ i₂) :
    (∑ b : ι → Bool, bernWeight p b *
      ((if b i₁ = true then (1 : ℝ) else 0) * (if b i₂ = true then (1 : ℝ) else 0))) = p i₁ * p i₂ := by
  have hTerm : ∀ b : ι → Bool,
      bernWeight p b * ((if b i₁ = true then (1 : ℝ) else 0) * (if b i₂ = true then (1 : ℝ) else 0)) =
      ∏ i : ι, (if b i then p i else 1 - p i) *
        (if i = i₁ ∨ i = i₂ then (if b i = true then (1 : ℝ) else 0) else 1) := by
    intro b
    unfold bernWeight
    rw [Finset.prod_mul_distrib]
    congr 1
    have hPairSet : (Finset.univ.filter fun i : ι => i = i₁ ∨ i = i₂) = ({i₁, i₂} : Finset ι) := by
      ext i; simp
    rw [← Finset.prod_filter, hPairSet, Finset.prod_pair hne]
  simp_rw [hTerm]
  rw [sum_boolFun_prod (fun i bv =>
    (if bv then p i else 1 - p i) *
      (if i = i₁ ∨ i = i₂ then (if bv = true then (1 : ℝ) else 0) else 1))]
  have hFac : ∀ i : ι,
      ((if (true : Bool) then p i else 1 - p i) *
          (if i = i₁ ∨ i = i₂ then (if (true : Bool) = true then (1 : ℝ) else 0) else 1) +
       (if (false : Bool) then p i else 1 - p i) *
          (if i = i₁ ∨ i = i₂ then (if (false : Bool) = true then (1 : ℝ) else 0) else 1)) =
      if i = i₁ ∨ i = i₂ then p i else 1 := fun i => by
    by_cases h : i = i₁ ∨ i = i₂ <;> simp [h]
  rw [Finset.prod_congr rfl fun i _ => hFac i, ← Finset.prod_filter]
  have hPairSet : (Finset.univ.filter fun i : ι => i = i₁ ∨ i = i₂) = ({i₁, i₂} : Finset ι) := by
    ext i; simp
  rw [hPairSet, Finset.prod_pair hne]

/-- Exact faithful deletion dichotomy for `stepFromCoins`: an open site `x ∈ st.openSet` is deleted
    in `stepFromCoins` ONLY if `w ∈ step2KillerSet spec st x`, OR a virtual coin fires on a state-1
    Band-1 line `l ∈ band1CloseSet spec st x`, OR `thin x = true`! -/
lemma stepFromCoins_notMem_openSet_imp {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx)
    (w : Fin n × Fin n) (virt : L_idx → Bool) (thin : (Fin n × Fin n) → Bool)
    {x : Fin n × Fin n} (hx : x ∈ st.openSet)
    (hNot : x ∉ (stepFromCoins spec.linePts st w virt thin).openSet) :
    w ∈ step2KillerSet spec st x ∨
    (∃ l ∈ band1CloseSet spec st x, virt l = true) ∨
    thin x = true := by
  by_contra hNo; push Not at hNo
  rcases hNo with ⟨hNS2, hNV, hNT⟩
  apply hNot
  unfold stepFromCoins
  refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, ?_⟩, ?_⟩
  · intro hU
    rcases Finset.mem_union.mp hU with hGR | hV
    · rcases Finset.mem_union.mp hGR with hG | hR
      · apply hNS2
        refine Finset.mem_union_left _ ?_
        rcases (Finset.mem_filter.mp hG).2 with rfl | ⟨p, hp, hCol⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨p, hp, by rwa [collinear_symm_23]⟩⟩
      · rcases Finset.mem_biUnion.mp hR with ⟨l, _, hxl⟩
        by_cases hCond : w ∈ spec.linePts l ∧ st.lineState l = 1
        · rw [if_pos hCond] at hxl
          apply hNS2
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, ?_, hCond.1⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, hCond.2, hxl⟩
        · rw [if_neg hCond] at hxl
          exact Finset.notMem_empty x hxl
    · rcases Finset.mem_biUnion.mp hV with ⟨l, _, hxl⟩
      by_cases hCond : ((st.lineState l).1 < 2 ∧ w ∉ spec.linePts l ∧ virt l = true) ∧
          (if (st.lineState l).1 < 2 ∧ w ∉ spec.linePts l ∧ virt l = true then
            bumpLineState (if w ∈ spec.linePts l then bumpLineState (st.lineState l) else st.lineState l)
           else if w ∈ spec.linePts l then bumpLineState (st.lineState l) else st.lineState l) = 2
      · rw [if_pos hCond] at hxl
        have hBump2 : bumpLineState (st.lineState l) = 2 := by
          have h2 := hCond.2
          rw [if_pos hCond.1, if_neg hCond.1.2.1] at h2
          exact h2
        have hSt1 : st.lineState l = 1 := by
          have hLt2 := hCond.1.1
          have hVal := congrArg Fin.val hBump2
          unfold bumpLineState at hVal
          rw [dif_pos hLt2] at hVal
          exact Fin.ext (by simp only at hVal; omega)
        have hlMem : l ∈ band1CloseSet spec st x :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ l, hSt1, hxl⟩
        exact hNV l hlMem hCond.1.2.2
      · rw [if_neg hCond] at hxl
        exact Finset.notMem_empty x hxl
  · cases htx : thin x
    · rfl
    · exact absurd htx hNT

/-- **EXACT ONE-STEP DISTINCT-PAIR DELETION HAZARD ON `fullThreeBandKernel` (`fullThreeBandKernel_oneStep_pairDel_prob_le`)**:
    For ANY distinct open sites `u ≠ v` (`u, v ∈ st.openSet`), proves directly from
    `fullThreeBandKernel_oneStep_expect` and `stepFromCoins` that:
    ```
      ℙ(u ∉ (ω (j+1)).openSet ∧ v ∉ (ω (j+1)).openSet | ℱ_j)
        ≤ step2PairDelProb spec j st u v
        + ∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, pVirtOfState spec j st l
        + (∑ l ∈ band1CloseSet spec st u, pVirtOfState spec j st l) *
          (∑ l ∈ band1CloseSet spec st v, pVirtOfState spec j st l)
        + step2DelProb spec j st u * ((∑ l ∈ band1CloseSet spec st v, pVirtOfState spec j st l) + pThinOfState spec j st v)
        + step2DelProb spec j st v * ((∑ l ∈ band1CloseSet spec st u, pVirtOfState spec j st l) + pThinOfState spec j st u)
        + (∑ l ∈ band1CloseSet spec st u, pVirtOfState spec j st l) * pThinOfState spec j st v
        + (∑ l ∈ band1CloseSet spec st v, pVirtOfState spec j st l) * pThinOfState spec j st u
        + pThinOfState spec j st u * pThinOfState spec j st v!
    ``` -/
theorem fullThreeBandKernel_oneStep_pairDel_prob_le
    {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    {k : ℕ} (hk : k < N)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    {u v : Fin n × Fin n} (huv : u ≠ v)
    (hu : u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet)
    (hv : v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
    let ℱ := pathFiltration (FullProcessState n L_idx) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let rv_u := ∑ l ∈ band1CloseSet spec st u, pVirtOfState spec k st l
    let rv_v := ∑ l ∈ band1CloseSet spec st v, pVirtOfState spec k st l
    let pt_u := pThinOfState spec k st u
    let pt_v := pThinOfState spec k st v
    μ.condExp ℱ k (evInd fun ω' =>
      u ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ∧
      v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet) ω ≤
      step2PairDelProb spec k st u v +
      (∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, pVirtOfState spec k st l) +
      rv_u * rv_v +
      step2DelProb spec k st u * (rv_v + pt_v) +
      step2DelProb spec k st v * (rv_u + pt_u) +
      rv_u * pt_v + rv_v * pt_u + pt_u * pt_v := by
  intro μ ℱ st rv_u rv_v pt_u pt_v
  let f : FullProcessState n L_idx → ℝ := fun next =>
    if u ∉ next.openSet ∧ v ∉ next.openSet then 1 else 0
  have hStep := fullThreeBandKernel_oneStep_expect spec hk f ω hFiber hNotAb hNonempty
  have hEqF : evInd (fun ω' : Fin (N + 1) → FullProcessState n L_idx =>
      u ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ∧
      v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet) =
      (fun ω' => f (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) := by
    funext ω'; dsimp only [evInd, f]
    by_cases h : u ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ∧
        v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet <;> simp [h]
  rw [hEqF, hStep]
  have hpv0 : ∀ l, 0 ≤ pVirtOfState spec k st l := fun l => (pVirtOfState_bounds spec k st l).1
  have hpv1 : ∀ l, pVirtOfState spec k st l ≤ 1 := fun l => (pVirtOfState_bounds spec k st l).2
  have hpt0 : ∀ z, 0 ≤ pThinOfState spec k st z := fun z => (pThinOfState_bounds spec k st z).1
  have hpt1 : ∀ z, pThinOfState spec k st z ≤ 1 := fun z => (pThinOfState_bounds spec k st z).2
  have hInner : ∀ w : Fin n × Fin n,
      (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
        ∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
          f (stepFromCoins spec.linePts st w virt thin)) ≤
      (if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0) +
      (∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, pVirtOfState spec k st l) +
      rv_u * rv_v +
      (if w ∈ step2KillerSet spec st u then (1 : ℝ) else 0) * (rv_v + pt_v) +
      (if w ∈ step2KillerSet spec st v then (1 : ℝ) else 0) * (rv_u + pt_u) +
      rv_u * pt_v + rv_v * pt_u + pt_u * pt_v := by
    intro w
    let gu : ℝ := if w ∈ step2KillerSet spec st u then 1 else 0
    let gv : ℝ := if w ∈ step2KillerSet spec st v then 1 else 0
    let vu : (L_idx → Bool) → ℝ := fun virt => ∑ l ∈ band1CloseSet spec st u, if virt l = true then 1 else 0
    let vv : (L_idx → Bool) → ℝ := fun virt => ∑ l ∈ band1CloseSet spec st v, if virt l = true then 1 else 0
    let tu : ((Fin n × Fin n) → Bool) → ℝ := fun thin => if thin u = true then 1 else 0
    let tv : ((Fin n × Fin n) → Bool) → ℝ := fun thin => if thin v = true then 1 else 0
    have hPointCoin : ∀ virt thin,
        f (stepFromCoins spec.linePts st w virt thin) ≤
        (if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0) +
        (∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, if virt l = true then (1 : ℝ) else 0) +
        (∑ l₁ ∈ band1CloseSet spec st u, ∑ l₂ ∈ (band1CloseSet spec st v).erase l₁,
          (if virt l₁ = true then (1 : ℝ) else 0) * (if virt l₂ = true then (1 : ℝ) else 0)) +
        gu * (vv virt + tv thin) + gv * (vu virt + tu thin) +
        vu virt * tv thin + vv virt * tu thin + tu thin * tv thin := by
      intro virt thin
      have hNonnegRHS : ∀ (a b c d e g h i : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ g → 0 ≤ h → 0 ≤ i →
          0 ≤ a + b + c + d + e + g + h + i := fun _ _ _ _ _ _ _ _ ha hb hc hd he hg hh hi => by linarith
      have hgu0 : 0 ≤ gu := by dsimp only [gu]; split_ifs <;> norm_num
      have hgv0 : 0 ≤ gv := by dsimp only [gv]; split_ifs <;> norm_num
      have hvu0 : 0 ≤ vu virt := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hvv0 : 0 ≤ vv virt := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have htu0 : 0 ≤ tu thin := by dsimp only [tu]; split_ifs <;> norm_num
      have htv0 : 0 ≤ tv thin := by dsimp only [tv]; split_ifs <;> norm_num
      have hT1_0 : 0 ≤ if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0 := by
        split_ifs <;> norm_num
      have hT2_0 : 0 ≤ ∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, if virt l = true then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hT3_0 : 0 ≤ ∑ l₁ ∈ band1CloseSet spec st u, ∑ l₂ ∈ (band1CloseSet spec st v).erase l₁,
          (if virt l₁ = true then (1 : ℝ) else 0) * (if virt l₂ = true then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      dsimp only [f]
      by_cases hBoth : u ∉ (stepFromCoins spec.linePts st w virt thin).openSet ∧
          v ∉ (stepFromCoins spec.linePts st w virt thin).openSet
      · rw [ite_eq_left_iff.mpr fun h => absurd hBoth h]
        have hDu := stepFromCoins_notMem_openSet_imp spec st w virt thin hu hBoth.1
        have hDv := stepFromCoins_notMem_openSet_imp spec st w virt thin hv hBoth.2
        have h1_vu : ∀ l ∈ band1CloseSet spec st u, virt l = true → 1 ≤ vu virt := fun l hl hvl => by
          calc (1 : ℝ) = if virt l = true then 1 else 0 := by rw [ite_eq_left_iff.mpr fun h => absurd hvl h]
            _ ≤ ∑ l' ∈ band1CloseSet spec st u, if virt l' = true then (1 : ℝ) else 0 :=
                Finset.single_le_sum (f := fun l' => if virt l' = true then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) hl
        have h1_vv : ∀ l ∈ band1CloseSet spec st v, virt l = true → 1 ≤ vv virt := fun l hl hvl => by
          calc (1 : ℝ) = if virt l = true then 1 else 0 := by rw [ite_eq_left_iff.mpr fun h => absurd hvl h]
            _ ≤ ∑ l' ∈ band1CloseSet spec st v, if virt l' = true then (1 : ℝ) else 0 :=
                Finset.single_le_sum (f := fun l' => if virt l' = true then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) hl
        rcases hDu with hGu | ⟨lu, hlu, hvlu⟩ | hTu <;> rcases hDv with hGv | ⟨lv, hlv, hvlv⟩ | hTv
        · have hI : (if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun h => absurd (Finset.mem_inter.mpr ⟨hGu, hGv⟩) h
          linarith [mul_nonneg hgu0 (add_nonneg hvv0 htv0), mul_nonneg hgv0 (add_nonneg hvu0 htu0),
            mul_nonneg hvu0 htv0, mul_nonneg hvv0 htu0, mul_nonneg htu0 htv0]
        · have hge : 1 ≤ gu * (vv virt + tv thin) := by
            have hgu1 : gu = 1 := ite_eq_left_iff.mpr fun h => absurd hGu h
            have hvv1 := h1_vv lv hlv hvlv
            rw [hgu1, one_mul]; linarith
          linarith [mul_nonneg hgv0 (add_nonneg hvu0 htu0), mul_nonneg hvu0 htv0, mul_nonneg hvv0 htu0, mul_nonneg htu0 htv0]
        · have hge : 1 ≤ gu * (vv virt + tv thin) := by
            have hgu1 : gu = 1 := ite_eq_left_iff.mpr fun h => absurd hGu h
            have htv1 : tv thin = 1 := ite_eq_left_iff.mpr fun h => absurd hTv h
            rw [hgu1, one_mul, htv1]; linarith
          linarith [mul_nonneg hgv0 (add_nonneg hvu0 htu0), mul_nonneg hvu0 htv0, mul_nonneg hvv0 htu0, mul_nonneg htu0 htv0]
        · have hge : 1 ≤ gv * (vu virt + tu thin) := by
            have hgv1 : gv = 1 := ite_eq_left_iff.mpr fun h => absurd hGv h
            have hvu1 := h1_vu lu hlu hvlu
            rw [hgv1, one_mul]; linarith
          linarith [mul_nonneg hgu0 (add_nonneg hvv0 htv0), mul_nonneg hvu0 htv0, mul_nonneg hvv0 htu0, mul_nonneg htu0 htv0]
        · by_cases hEqL : lu = lv
          · subst hEqL
            have hge : 1 ≤ ∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, if virt l = true then (1 : ℝ) else 0 := by
              calc (1 : ℝ) = if virt lu = true then 1 else 0 := by rw [ite_eq_left_iff.mpr fun h => absurd hvlu h]
                _ ≤ _ := Finset.single_le_sum (f := fun l => if virt l = true then (1 : ℝ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_inter.mpr ⟨hlu, hlv⟩)
            linarith [mul_nonneg hgu0 (add_nonneg hvv0 htv0), mul_nonneg hgv0 (add_nonneg hvu0 htu0),
              mul_nonneg hvu0 htv0, mul_nonneg hvv0 htu0, mul_nonneg htu0 htv0]
          · have hge : 1 ≤ ∑ l₁ ∈ band1CloseSet spec st u, ∑ l₂ ∈ (band1CloseSet spec st v).erase l₁,
                (if virt l₁ = true then (1 : ℝ) else 0) * (if virt l₂ = true then (1 : ℝ) else 0) := by
              have hIn : 1 ≤ ∑ l₂ ∈ (band1CloseSet spec st v).erase lu,
                  (if virt lu = true then (1 : ℝ) else 0) * (if virt l₂ = true then (1 : ℝ) else 0) := by
                calc (1 : ℝ) = (if virt lu = true then (1 : ℝ) else 0) * (if virt lv = true then (1 : ℝ) else 0) := by
                      rw [ite_eq_left_iff.mpr fun h => absurd hvlu h, ite_eq_left_iff.mpr fun h => absurd hvlv h, one_mul]
                  _ ≤ _ := Finset.single_le_sum
                      (f := fun l₂ => (if virt lu = true then (1 : ℝ) else 0) * (if virt l₂ = true then (1 : ℝ) else 0))
                      (fun _ _ => by split_ifs <;> norm_num)
                      (Finset.mem_erase.mpr ⟨Ne.symm hEqL, hlv⟩)
              exact le_trans hIn (Finset.single_le_sum
                (f := fun l₁ => ∑ l₂ ∈ (band1CloseSet spec st v).erase l₁,
                  (if virt l₁ = true then (1 : ℝ) else 0) * (if virt l₂ = true then (1 : ℝ) else 0))
                (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hlu)
            linarith [mul_nonneg hgu0 (add_nonneg hvv0 htv0), mul_nonneg hgv0 (add_nonneg hvu0 htu0),
              mul_nonneg hvu0 htv0, mul_nonneg hvv0 htu0, mul_nonneg htu0 htv0]
        · have hge : 1 ≤ vu virt * tv thin := by
            have hvu1 := h1_vu lu hlu hvlu
            have htv1 : tv thin = 1 := ite_eq_left_iff.mpr fun h => absurd hTv h
            rw [htv1, mul_one]; exact hvu1
          linarith [mul_nonneg hgu0 (add_nonneg hvv0 htv0), mul_nonneg hgv0 (add_nonneg hvu0 htu0),
            mul_nonneg hvv0 htu0, mul_nonneg htu0 htv0]
        · have hge : 1 ≤ gv * (vu virt + tu thin) := by
            have hgv1 : gv = 1 := ite_eq_left_iff.mpr fun h => absurd hGv h
            have htu1 : tu thin = 1 := ite_eq_left_iff.mpr fun h => absurd hTu h
            rw [hgv1, one_mul, htu1]; linarith
          linarith [mul_nonneg hgu0 (add_nonneg hvv0 htv0), mul_nonneg hvu0 htv0, mul_nonneg hvv0 htu0, mul_nonneg htu0 htv0]
        · have hge : 1 ≤ vv virt * tu thin := by
            have hvv1 := h1_vv lv hlv hvlv
            have htu1 : tu thin = 1 := ite_eq_left_iff.mpr fun h => absurd hTu h
            rw [htu1, mul_one]; exact hvv1
          linarith [mul_nonneg hgu0 (add_nonneg hvv0 htv0), mul_nonneg hgv0 (add_nonneg hvu0 htu0),
            mul_nonneg hvu0 htv0, mul_nonneg htu0 htv0]
        · have hge : 1 ≤ tu thin * tv thin := by
            have htu1 : tu thin = 1 := ite_eq_left_iff.mpr fun h => absurd hTu h
            have htv1 : tv thin = 1 := ite_eq_left_iff.mpr fun h => absurd hTv h
            rw [htu1, htv1, one_mul]
          linarith [mul_nonneg hgu0 (add_nonneg hvv0 htv0), mul_nonneg hgv0 (add_nonneg hvu0 htu0),
            mul_nonneg hvu0 htv0, mul_nonneg hvv0 htu0]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hBoth]
        exact hNonnegRHS _ _ _ _ _ _ _ _ hT1_0 hT2_0 hT3_0
          (mul_nonneg hgu0 (add_nonneg hvv0 htv0)) (mul_nonneg hgv0 (add_nonneg hvu0 htu0))
          (mul_nonneg hvu0 htv0) (mul_nonneg hvv0 htu0) (mul_nonneg htu0 htv0)
    have hThinAvg : ∀ virt : L_idx → Bool,
        (∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
          f (stepFromCoins spec.linePts st w virt thin)) ≤
        (if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0) +
        (∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, if virt l = true then (1 : ℝ) else 0) +
        (∑ l₁ ∈ band1CloseSet spec st u, ∑ l₂ ∈ (band1CloseSet spec st v).erase l₁,
          (if virt l₁ = true then (1 : ℝ) else 0) * (if virt l₂ = true then (1 : ℝ) else 0)) +
        gu * (vv virt + pt_v) + gv * (vu virt + pt_u) +
        vu virt * pt_v + vv virt * pt_u + pt_u * pt_v := by
      intro virt
      have hConst : ∀ c : ℝ, (∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin * c) = c := fun c => by
        rw [← Finset.sum_mul, sum_bernWeight, one_mul]
      have hTu : (∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin * tu thin) = pt_u :=
        sum_bernWeight_ite_true (pThinOfState spec k st) u
      have hTv : (∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin * tv thin) = pt_v :=
        sum_bernWeight_ite_true (pThinOfState spec k st) v
      have hTuv : (∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin * (tu thin * tv thin)) = pt_u * pt_v :=
        sum_bernWeight_pair_ite_true (pThinOfState spec k st) huv
      have hLinear :
          (∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
            ((if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0) +
             (∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, if virt l = true then (1 : ℝ) else 0) +
             (∑ l₁ ∈ band1CloseSet spec st u, ∑ l₂ ∈ (band1CloseSet spec st v).erase l₁,
               (if virt l₁ = true then (1 : ℝ) else 0) * (if virt l₂ = true then (1 : ℝ) else 0)) +
             gu * (vv virt + tv thin) + gv * (vu virt + tu thin) +
             vu virt * tv thin + vv virt * tu thin + tu thin * tv thin)) =
          (if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0) +
          (∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, if virt l = true then (1 : ℝ) else 0) +
          (∑ l₁ ∈ band1CloseSet spec st u, ∑ l₂ ∈ (band1CloseSet spec st v).erase l₁,
            (if virt l₁ = true then (1 : ℝ) else 0) * (if virt l₂ = true then (1 : ℝ) else 0)) +
          gu * (vv virt + pt_v) + gv * (vu virt + pt_u) +
          vu virt * pt_v + vv virt * pt_u + pt_u * pt_v := by
        have hSplit : ∀ thin : (Fin n × Fin n) → Bool,
            bernWeight (pThinOfState spec k st) thin *
              ((if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0) +
               (∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, if virt l = true then (1 : ℝ) else 0) +
               (∑ l₁ ∈ band1CloseSet spec st u, ∑ l₂ ∈ (band1CloseSet spec st v).erase l₁,
                 (if virt l₁ = true then (1 : ℝ) else 0) * (if virt l₂ = true then (1 : ℝ) else 0)) +
               gu * (vv virt + tv thin) + gv * (vu virt + tu thin) +
               vu virt * tv thin + vv virt * tu thin + tu thin * tv thin) =
            bernWeight (pThinOfState spec k st) thin *
              ((if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0) +
               (∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, if virt l = true then (1 : ℝ) else 0) +
               (∑ l₁ ∈ band1CloseSet spec st u, ∑ l₂ ∈ (band1CloseSet spec st v).erase l₁,
                 (if virt l₁ = true then (1 : ℝ) else 0) * (if virt l₂ = true then (1 : ℝ) else 0)) +
               gu * vv virt + gv * vu virt) +
            (gu + vu virt) * (bernWeight (pThinOfState spec k st) thin * tv thin) +
            (gv + vv virt) * (bernWeight (pThinOfState spec k st) thin * tu thin) +
            bernWeight (pThinOfState spec k st) thin * (tu thin * tv thin) := fun thin => by ring
        simp_rw [hSplit, Finset.sum_add_distrib, ← Finset.mul_sum, hConst, hTu, hTv, hTuv]
        ring
      calc _ ≤ _ := Finset.sum_le_sum fun thin _ =>
              mul_le_mul_of_nonneg_left (hPointCoin virt thin) (bernWeight_nonneg hpt0 hpt1 thin)
        _ = _ := hLinear
    have hVirtConst : ∀ c : ℝ, (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt * c) = c := fun c => by
      rw [← Finset.sum_mul, sum_bernWeight, one_mul]
    have hVirtSum : ∀ S : Finset L_idx,
        (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
          (∑ l ∈ S, if virt l = true then (1 : ℝ) else 0)) = ∑ l ∈ S, pVirtOfState spec k st l := fun S => by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => sum_bernWeight_ite_true (pVirtOfState spec k st) l
    have hVirtPair :
        (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
          (∑ l₁ ∈ band1CloseSet spec st u, ∑ l₂ ∈ (band1CloseSet spec st v).erase l₁,
            (if virt l₁ = true then (1 : ℝ) else 0) * (if virt l₂ = true then (1 : ℝ) else 0))) ≤
        rv_u * rv_v := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hEq1 : (∑ l₁ ∈ band1CloseSet spec st u, ∑ virt : L_idx → Bool,
            ∑ l₂ ∈ (band1CloseSet spec st v).erase l₁,
              bernWeight (pVirtOfState spec k st) virt *
                ((if virt l₁ = true then (1 : ℝ) else 0) * (if virt l₂ = true then (1 : ℝ) else 0))) =
          ∑ l₁ ∈ band1CloseSet spec st u, ∑ l₂ ∈ (band1CloseSet spec st v).erase l₁,
            pVirtOfState spec k st l₁ * pVirtOfState spec k st l₂ := by
        refine Finset.sum_congr rfl fun l₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l₂ hl₂ =>
          sum_bernWeight_pair_ite_true (pVirtOfState spec k st) (Ne.symm (Finset.mem_erase.mp hl₂).1)
      rw [hEq1]
      calc _ ≤ ∑ l₁ ∈ band1CloseSet spec st u, ∑ l₂ ∈ band1CloseSet spec st v,
              pVirtOfState spec k st l₁ * pVirtOfState spec k st l₂ :=
            Finset.sum_le_sum fun l₁ _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun l₂ _ _ => mul_nonneg (hpv0 l₁) (hpv0 l₂))
        _ = rv_u * rv_v := by
            dsimp only [rv_u, rv_v]
            simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
    calc _ ≤ ∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
              ((if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0) +
               (∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, if virt l = true then (1 : ℝ) else 0) +
               (∑ l₁ ∈ band1CloseSet spec st u, ∑ l₂ ∈ (band1CloseSet spec st v).erase l₁,
                 (if virt l₁ = true then (1 : ℝ) else 0) * (if virt l₂ = true then (1 : ℝ) else 0)) +
               gu * (vv virt + pt_v) + gv * (vu virt + pt_u) +
               vu virt * pt_v + vv virt * pt_u + pt_u * pt_v) :=
          Finset.sum_le_sum fun virt _ =>
            mul_le_mul_of_nonneg_left (hThinAvg virt) (bernWeight_nonneg hpv0 hpv1 virt)
      _ ≤ _ := by
          have hSplitV : ∀ virt : L_idx → Bool,
              bernWeight (pVirtOfState spec k st) virt *
                ((if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0) +
                 (∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, if virt l = true then (1 : ℝ) else 0) +
                 (∑ l₁ ∈ band1CloseSet spec st u, ∑ l₂ ∈ (band1CloseSet spec st v).erase l₁,
                   (if virt l₁ = true then (1 : ℝ) else 0) * (if virt l₂ = true then (1 : ℝ) else 0)) +
                 gu * (vv virt + pt_v) + gv * (vu virt + pt_u) +
                 vu virt * pt_v + vv virt * pt_u + pt_u * pt_v) =
              bernWeight (pVirtOfState spec k st) virt *
                ((if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0) +
                 gu * pt_v + gv * pt_u + pt_u * pt_v) +
              bernWeight (pVirtOfState spec k st) virt *
                (∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, if virt l = true then (1 : ℝ) else 0) +
              bernWeight (pVirtOfState spec k st) virt *
                (∑ l₁ ∈ band1CloseSet spec st u, ∑ l₂ ∈ (band1CloseSet spec st v).erase l₁,
                  (if virt l₁ = true then (1 : ℝ) else 0) * (if virt l₂ = true then (1 : ℝ) else 0)) +
              (gv + pt_v) * (bernWeight (pVirtOfState spec k st) virt * vu virt) +
              (gu + pt_u) * (bernWeight (pVirtOfState spec k st) virt * vv virt) := fun virt => by ring
          simp_rw [hSplitV]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum (a := gv + pt_v),
            ← Finset.mul_sum (a := gu + pt_u), hVirtConst]
          dsimp only [vu, vv, gu, gv]
          rw [hVirtSum, hVirtSum, hVirtSum]
          have hGoalEq :
              ((if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0) +
                (if w ∈ step2KillerSet spec st u then (1 : ℝ) else 0) * pt_v +
                (if w ∈ step2KillerSet spec st v then (1 : ℝ) else 0) * pt_u + pt_u * pt_v) +
              (∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, pVirtOfState spec k st l) +
              rv_u * rv_v +
              ((if w ∈ step2KillerSet spec st v then (1 : ℝ) else 0) + pt_v) * rv_u +
              ((if w ∈ step2KillerSet spec st u then (1 : ℝ) else 0) + pt_u) * rv_v =
              (if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0) +
              (∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, pVirtOfState spec k st l) +
              rv_u * rv_v +
              (if w ∈ step2KillerSet spec st u then (1 : ℝ) else 0) * (rv_v + pt_v) +
              (if w ∈ step2KillerSet spec st v then (1 : ℝ) else 0) * (rv_u + pt_u) +
              rv_u * pt_v + rv_v * pt_u + pt_u * pt_v := by ring
          rw [← hGoalEq]
          exact add_le_add (add_le_add (add_le_add le_rfl hVirtPair) le_rfl) le_rfl
  have hCellSum : ∀ (S : Finset (Fin n × Fin n)),
      (∑ c ∈ spec.A_cur k, spec.pCell k c *
        ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ S then (1 : ℝ) else 0)) =
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) S := fun S => by
    unfold realHitProb
    refine Finset.sum_congr rfl fun c hc => ?_
    have hNe := hNonempty c hc
    rw [ite_eq_right_iff.mpr fun h => absurd h hNe]
    have hCardEq : (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ S then (1 : ℝ) else 0) =
        ((S ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext w; simp [Finset.mem_inter, and_comm]
    rw [hCardEq]; ring
  have hConstSum : ∀ (K_const : ℝ),
      (∑ c ∈ spec.A_cur k, spec.pCell k c *
        ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ _w ∈ st.openSet ∩ spec.cellPts c, K_const)) = K_const := fun K_const => by
    have hEach : ∀ c ∈ spec.A_cur k,
        spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ _w ∈ st.openSet ∩ spec.cellPts c, K_const) = spec.pCell k c * K_const := fun c hc => by
      have hPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hNonempty c hc))
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp [hPos.ne']
    rw [Finset.sum_congr rfl hEach, ← Finset.sum_mul, spec.hpSum k, one_mul]
  calc (∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c, _))
      ≤ ∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c,
            ((if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0) +
             (∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, pVirtOfState spec k st l) +
             rv_u * rv_v +
             (if w ∈ step2KillerSet spec st u then (1 : ℝ) else 0) * (rv_v + pt_v) +
             (if w ∈ step2KillerSet spec st v then (1 : ℝ) else 0) * (rv_u + pt_u) +
             rv_u * pt_v + rv_v * pt_u + pt_u * pt_v)) :=
        Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hInner w) (by positivity))
          (spec.hp0 k c hc)
    _ = _ := by
        have hSplitOuter : ∀ c ∈ spec.A_cur k,
            spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ w ∈ st.openSet ∩ spec.cellPts c,
                ((if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0) +
                 (∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, pVirtOfState spec k st l) +
                 rv_u * rv_v +
                 (if w ∈ step2KillerSet spec st u then (1 : ℝ) else 0) * (rv_v + pt_v) +
                 (if w ∈ step2KillerSet spec st v then (1 : ℝ) else 0) * (rv_u + pt_u) +
                 rv_u * pt_v + rv_v * pt_u + pt_u * pt_v)) =
            spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ w ∈ st.openSet ∩ spec.cellPts c,
                if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0) +
            (rv_v + pt_v) * (spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ step2KillerSet spec st u then (1 : ℝ) else 0)) +
            (rv_u + pt_u) * (spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ step2KillerSet spec st v then (1 : ℝ) else 0)) +
            spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ _w ∈ st.openSet ∩ spec.cellPts c,
                ((∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, pVirtOfState spec k st l) +
                 rv_u * rv_v + rv_u * pt_v + rv_v * pt_u + pt_u * pt_v)) := fun c _ => by
          have h1 : (∑ w ∈ st.openSet ∩ spec.cellPts c,
              ((if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0) +
               (∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, pVirtOfState spec k st l) +
               rv_u * rv_v +
               (if w ∈ step2KillerSet spec st u then (1 : ℝ) else 0) * (rv_v + pt_v) +
               (if w ∈ step2KillerSet spec st v then (1 : ℝ) else 0) * (rv_u + pt_u) +
               rv_u * pt_v + rv_v * pt_u + pt_u * pt_v)) =
              (∑ w ∈ st.openSet ∩ spec.cellPts c,
                if w ∈ step2KillerSet spec st u ∩ step2KillerSet spec st v then (1 : ℝ) else 0) +
              (rv_v + pt_v) * (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ step2KillerSet spec st u then (1 : ℝ) else 0) +
              (rv_u + pt_u) * (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ step2KillerSet spec st v then (1 : ℝ) else 0) +
              (∑ _w ∈ st.openSet ∩ spec.cellPts c,
                ((∑ l ∈ band1CloseSet spec st u ∩ band1CloseSet spec st v, pVirtOfState spec k st l) +
                 rv_u * rv_v + rv_u * pt_v + rv_v * pt_u + pt_u * pt_v)) := by
            symm
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
                ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun w _ => by ring
          rw [h1]; ring
        rw [Finset.sum_congr rfl hSplitOuter, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hCellSum, hCellSum, hCellSum, hConstSum]
        unfold step2PairDelProb step2DelProb; ring

/-! ### 4. Concrete `concretePaperSpecFull` Instantiations of `ConcreteExtPeeling` (ZERO `hMomentK`!) -/

/-- Exact concrete one-step placement upper bound `concretePlaceBound Q_lo j z`:
    returns `pCell j c(z) / Q_lo j c(z)` when `c(z) ∈ A_cur j`, else `0`. -/
noncomputable def concretePlaceBound {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (Q_lo : ℕ → PaperRefinedCell R0 → ℝ)
    (j : ℕ) (z : Fin n × Fin n) : ℝ :=
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  let cz := paperRefinedCellOfPt hn R0 M_dir z
  if cz ∈ spec.A_cur j then spec.pCell j cz / Q_lo j cz else 0

lemma concretePlaceBound_nonneg {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (Q_lo : ℕ → PaperRefinedCell R0 → ℝ)
    (j : ℕ) (hQLoPos : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j, 0 < Q_lo j c)
    (z : Fin n × Fin n) :
    0 ≤ concretePlaceBound hn R0 M_dir RB2 C0 uMax eta1 Q_lo j z := by
  unfold concretePlaceBound
  dsimp only
  split_ifs with hc
  · exact div_nonneg ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hp0 j _ hc) (hQLoPos _ hc).le
  · exact le_rfl

/-- **CONCRETE `concretePaperSpecFull` 1-VERTEX PLACED-COUNT FAMILY TAIL (ZERO `hMomentK`!)**:
    Simultaneously bounds `|(ω k).placed ∩ B r|` across ANY finite family `B : ι → Finset (Fin n × Fin n)`
    and ALL steps `k ≤ min N (I ω)` using ONLY the cell-level open lower bound `Q_lo ≤ |V_j(c)|`! -/
theorem concretePaperSpecFull_placed_family_tail_of_openLower
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    (Q_lo : ℕ → PaperRefinedCell R0 → ℝ)
    (hQLoPos : ∀ j < N, ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j, 0 < Q_lo j c)
    (hOpenGood : ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      ∀ c ∈ spec.A_cur j, Q_lo j c ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ))
    {ι : Type*} [Fintype ι] (B : ι → Finset (Fin n × Fin n))
    (s : ℕ) (M_B : ι → ℕ → ℝ)
    (hMBPos : ∀ r : ι, ∀ k ≤ N, 0 < M_B r k)
    (hMBGe : ∀ r : ι, ∀ k ≤ N,
      (∑ z ∈ B r, ∑ j ∈ Finset.range k, concretePlaceBound hn R0 M_dir RB2 C0 uMax eta1 Q_lo j z) ≤ M_B r k) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let I := prefixStop rStop
    μ.probOf (fun ω => ∃ r : ι, ∃ k : Fin (N + 1), k.1 ≤ I ω ∧
        Real.exp 1 * M_B r k.1 + (s : ℝ) ≤ (((ω k).placed ∩ B r).card : ℝ)) ≤
      ((N + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) * Real.exp (-(s : ℝ)) := by
  intro spec μ I
  have hGoodStep : ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStop ω →
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0) ∧
      (∀ z : Fin n × Fin n,
        (∑ c ∈ spec.A_cur j,
          if z ∈ st.openSet ∩ spec.cellPts c then
            spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
          else 0) ≤ concretePlaceBound hn R0 M_dir RB2 C0 uMax eta1 Q_lo j z) := by
    intro j hj ω hI
    rcases hOpenGood j hj ω hI with ⟨hNA, hGe⟩
    refine ⟨hNA, fun c hc => ?_, fun z =>
      concretePaperSpecFull_oneStep_place_bound hn R0 M_dir RB2 C0 uMax eta1 j _ Q_lo
        (hQLoPos j hj) hGe z⟩
    have hPos : (0 : ℝ) < ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ spec.cellPts c).card :=
      lt_of_lt_of_le (hQLoPos j hj c hc) (hGe c hc)
    exact (Nat.cast_pos.mp hPos).ne'
  have hPair :
      μ.probOf (fun ω => ∃ r : ι, ∃ k : Fin (N + 1), k.1 ≤ I ω ∧
        Real.exp 1 * M_B r k.1 + (s : ℝ) ≤ (((ω k).placed ∩ B r).card : ℝ)) ≤
      μ.probOf (fun ω => ∃ p : ι × Fin (N + 1), p.2.1 ≤ I ω ∧
        Real.exp 1 * M_B p.1 p.2.1 + (s : ℝ) ≤ (((ω p.2).placed ∩ B p.1).card : ℝ)) :=
    μ.probOf_mono fun ω ⟨r, k, hk, hX⟩ => ⟨(r, k), hk, hX⟩
  calc _ ≤ ∑ p : ι × Fin (N + 1),
            μ.probOf (fun ω => p.2.1 ≤ I ω ∧
              Real.exp 1 * M_B p.1 p.2.1 + (s : ℝ) ≤ (((ω p.2).placed ∩ B p.1).card : ℝ)) :=
          le_trans hPair (μ.probOf_exists_univ_le _)
    _ ≤ ∑ _p : ι × Fin (N + 1), Real.exp (-(s : ℝ)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hkN : p.2.1 ≤ N := Nat.le_of_lt_succ p.2.2
          exact fullThreeBandKernel_placed_inter_tail spec rStop
            (concretePlaceBound hn R0 M_dir RB2 C0 uMax eta1 Q_lo)
            (fun j hj z => concretePlaceBound_nonneg hn R0 M_dir RB2 C0 uMax eta1 Q_lo j (hQLoPos j hj) z)
            hGoodStep (B p.1) hkN s (hMBPos p.1 p.2.1 hkN) (hMBGe p.1 p.2.1 hkN)
    _ = ((N + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) * Real.exp (-(s : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul]; ring

/-- **CONCRETE `concretePaperSpecFull` `K`-VERTEX FOREST PEELING TAIL (ZERO `hMomentK`!)**:
    Instantiates `fullThreeBandKernel_forest_peeling_tail` directly onto `concretePaperSpecFull`
    using ONLY the cell-level open lower bound `Q_lo ≤ |V_j(c)|`! -/
theorem concretePaperSpecFull_forest_peeling_tail_of_openLower
    {n N K : ℕ} (hn : 0 < n) (hKPos : 0 < K) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    (Q_lo : ℕ → PaperRefinedCell R0 → ℝ)
    (hQLoPos : ∀ j < N, ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j, 0 < Q_lo j c)
    (hOpenGood : ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      ∀ c ∈ spec.A_cur j, Q_lo j c ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ))
    (template : ConcreteForestTemplate n K) {k : ℕ} (hk : k ≤ N)
    {s : ℕ} (hsPos : 0 < s) (C_sub : ℕ)
    (stepScale : Fin K → ℝ)
    (hStep : ∀ (j : Fin K) (prev : (i : Fin K) → i.1 < j.1 → Fin n × Fin n),
      (∑ z ∈ template.cand j prev, ∑ t ∈ Finset.range k,
        concretePlaceBound hn R0 M_dir RB2 C0 uMax eta1 Q_lo t z) ≤ stepScale j) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let I := prefixStop rStop
    μ.probOf (fun ω =>
        k ≤ I ω ∧
        (∀ v : Fin n × Fin n,
          embeddingVertexDeg (forestEmbeddings template (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed) v ≤ C_sub) ∧
        s * K * C_sub < (forestEmbeddings template (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed).card) ≤
      (Real.exp 1 * (∏ j : Fin K, stepScale j) / (s : ℝ)) ^ s := by
  intro spec μ I
  have hGoodStep : ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStop ω →
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0) ∧
      (∀ z : Fin n × Fin n,
        (∑ c ∈ spec.A_cur j,
          if z ∈ st.openSet ∩ spec.cellPts c then
            spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
          else 0) ≤ concretePlaceBound hn R0 M_dir RB2 C0 uMax eta1 Q_lo j z) := by
    intro j hj ω hI
    rcases hOpenGood j hj ω hI with ⟨hNA, hGe⟩
    refine ⟨hNA, fun c hc => ?_, fun z =>
      concretePaperSpecFull_oneStep_place_bound hn R0 M_dir RB2 C0 uMax eta1 j _ Q_lo
        (hQLoPos j hj) hGe z⟩
    have hPos : (0 : ℝ) < ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ spec.cellPts c).card :=
      lt_of_lt_of_le (hQLoPos j hj c hc) (hGe c hc)
    exact (Nat.cast_pos.mp hPos).ne'
  exact fullThreeBandKernel_forest_peeling_tail hn hKPos spec rStop
    (concretePlaceBound hn R0 M_dir RB2 C0 uMax eta1 Q_lo)
    (fun j hj z => concretePlaceBound_nonneg hn R0 M_dir RB2 C0 uMax eta1 Q_lo j (hQLoPos j hj) z)
    hGoodStep template hk hsPos C_sub stepScale hStep

/-! ### 5. Exact Conditional Small-Overlap Bounds Discharging `pairErr` in `ConcreteGloTail.stateLabeledDriftErr` -/

private lemma paperBand1InterceptInt_eq_iff_det {n R0 : ℕ} (d : PaperBand1DirIdx R0)
    (u v : Fin n × Fin n) :
    paperBand1InterceptInt d.1 (u.1.1 : ℤ) (u.2.1 : ℤ) =
      paperBand1InterceptInt d.1 (v.1.1 : ℤ) (v.2.1 : ℤ) ↔
    d.1.2 * ((u.1.1 : ℤ) - (v.1.1 : ℤ)) = d.1.1 * ((u.2.1 : ℤ) - (v.2.1 : ℤ)) := by
  unfold paperBand1InterceptInt
  split_ifs with h1 h2
  · rw [h1]; dsimp only; omega
  · rw [h2]; dsimp only; omega
  · constructor <;> intro h <;> linarith

/-- Distinct canonical Band-1 directions `d₁ ≠ d₂` are non-collinear (`det(d₁, d₂) ≠ 0`). -/
lemma paperBand1Dir_det_ne_zero {R0 : ℕ} {d₁ d₂ : PaperBand1DirIdx R0} (hne : d₁ ≠ d₂) :
    d₁.1.1 * d₂.1.2 - d₁.1.2 * d₂.1.1 ≠ 0 := by
  intro hDet
  have h1 := (Finset.mem_filter.mp d₁.2).2
  have h2 := (Finset.mem_filter.mp d₂.2).2
  have hEqProd : d₁.1.1 * d₂.1.2 = d₁.1.2 * d₂.1.1 := sub_eq_zero.mp hDet
  apply hne
  apply Subtype.ext
  rcases h1 with ⟨_, h10 | h01⟩ | ⟨hP1, _, _, h1yPos, h1xNe⟩
  · rcases h2 with ⟨_, h20 | h21⟩ | ⟨_, _, _, h2yPos, _⟩
    · exact h10.trans h20.symm
    · rw [h10, h21] at hEqProd; norm_num at hEqProd
    · rw [h10] at hEqProd; dsimp only at hEqProd; omega
  · rcases h2 with ⟨_, h20 | h21⟩ | ⟨_, _, _, _, h2xNe⟩
    · rw [h01, h20] at hEqProd; norm_num at hEqProd
    · exact h01.trans h21.symm
    · rw [h01] at hEqProd; dsimp only at hEqProd; exact absurd (by omega : d₂.1.1 = 0) h2xNe
  · rcases h2 with ⟨_, h20 | h21⟩ | ⟨hP2, _, _, h2yPos, _⟩
    · rw [h20] at hEqProd; dsimp only at hEqProd; omega
    · rw [h21] at hEqProd; dsimp only at hEqProd; exact absurd (by omega : d₁.1.1 = 0) h1xNe
    · have hAbsEq : d₁.1.1.natAbs * d₂.1.2.natAbs = d₁.1.2.natAbs * d₂.1.1.natAbs := by
        have h := congrArg Int.natAbs hEqProd
        simpa only [Int.natAbs_mul] using h
      unfold IsPrimitiveVec at hP1 hP2
      have hCop1 : Nat.Coprime d₁.1.2.natAbs d₁.1.1.natAbs := Nat.Coprime.symm hP1
      have hCop2 : Nat.Coprime d₂.1.2.natAbs d₂.1.1.natAbs := Nat.Coprime.symm hP2
      have hDvd12 : d₁.1.2.natAbs ∣ d₂.1.2.natAbs :=
        hCop1.dvd_of_dvd_mul_left ⟨d₂.1.1.natAbs, hAbsEq⟩
      have hDvd21 : d₂.1.2.natAbs ∣ d₁.1.2.natAbs :=
        hCop2.dvd_of_dvd_mul_left ⟨d₁.1.1.natAbs, by linarith⟩
      have hYAbs : d₁.1.2.natAbs = d₂.1.2.natAbs := Nat.dvd_antisymm hDvd12 hDvd21
      have hYEq : d₁.1.2 = d₂.1.2 := by omega
      have hXEq : d₁.1.1 = d₂.1.1 := by
        rw [hYEq] at hEqProd
        have hDiff : (d₁.1.1 - d₂.1.1) * d₂.1.2 = 0 := by linarith
        rcases mul_eq_zero.mp hDiff with hSub | h0
        · exact sub_eq_zero.mp hSub
        · omega
      exact Prod.ext hXEq hYEq

/-- Two distinct Band-1 lines through `v` meet ONLY at `v`! -/
lemma band1Line_inter_band1Line_sub_singleton {n R0 : ℕ} {d₁ d₂ : PaperBand1DirIdx R0}
    (hne : d₁ ≠ d₂) (v w : Fin n × Fin n)
    (hw1 : w ∈ latticeLinePts (band1LineOfPtDir d₁ v).dir (band1LineOfPtDir d₁ v).toLatticeIntercept)
    (hw2 : w ∈ latticeLinePts (band1LineOfPtDir d₂ v).dir (band1LineOfPtDir d₂ v).toLatticeIntercept) :
    w = v := by
  have hE1 := (paperBand1InterceptInt_eq_iff_det d₁ w v).mp ((paperBand1Line_mem_iff _ w).mp hw1)
  have hE2 := (paperBand1InterceptInt_eq_iff_det d₂ w v).mp ((paperBand1Line_mem_iff _ w).mp hw2)
  have hDet : d₁.1.1 * d₂.1.2 - d₁.1.2 * d₂.1.1 ≠ 0 := paperBand1Dir_det_ne_zero hne
  have hXMul : (d₁.1.1 * d₂.1.2 - d₁.1.2 * d₂.1.1) * ((w.1.1 : ℤ) - (v.1.1 : ℤ)) = 0 := by
    calc (d₁.1.1 * d₂.1.2 - d₁.1.2 * d₂.1.1) * ((w.1.1 : ℤ) - (v.1.1 : ℤ))
        = d₁.1.1 * (d₂.1.2 * ((w.1.1 : ℤ) - (v.1.1 : ℤ))) -
          d₂.1.1 * (d₁.1.2 * ((w.1.1 : ℤ) - (v.1.1 : ℤ))) := by ring
      _ = d₁.1.1 * (d₂.1.1 * ((w.2.1 : ℤ) - (v.2.1 : ℤ))) -
          d₂.1.1 * (d₁.1.1 * ((w.2.1 : ℤ) - (v.2.1 : ℤ))) := by rw [hE1, hE2]
      _ = 0 := by ring
  have hYMul : (d₁.1.1 * d₂.1.2 - d₁.1.2 * d₂.1.1) * ((w.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 := by
    calc (d₁.1.1 * d₂.1.2 - d₁.1.2 * d₂.1.1) * ((w.2.1 : ℤ) - (v.2.1 : ℤ))
        = d₂.1.2 * (d₁.1.1 * ((w.2.1 : ℤ) - (v.2.1 : ℤ))) -
          d₁.1.2 * (d₂.1.1 * ((w.2.1 : ℤ) - (v.2.1 : ℤ))) := by ring
      _ = d₂.1.2 * (d₁.1.2 * ((w.1.1 : ℤ) - (v.1.1 : ℤ))) -
          d₁.1.2 * (d₂.1.2 * ((w.1.1 : ℤ) - (v.1.1 : ℤ))) := by rw [← hE1, ← hE2]
      _ = 0 := by ring
  have hX0 : (w.1.1 : ℤ) - (v.1.1 : ℤ) = 0 := (mul_eq_zero.mp hXMul).resolve_left hDet
  have hY0 : (w.2.1 : ℤ) - (v.2.1 : ℤ) = 0 := (mul_eq_zero.mp hYMul).resolve_left hDet
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- If a Band-1 line `L_d(v)` contains NO placed point in `S`, then `geometricBlocked S v ∩ L_d(v) ⊆ {v}`! -/
lemma geometricBlocked_inter_band1Line_sub_singleton {n R0 : ℕ} {S : Finset (Fin n × Fin n)}
    (d : PaperBand1DirIdx R0) (v w : Fin n × Fin n)
    (hNoPlaced : ∀ p ∈ S, p ∉ latticeLinePts (band1LineOfPtDir d v).dir (band1LineOfPtDir d v).toLatticeIntercept)
    (hwGeo : w ∈ geometricBlocked S v)
    (hwLine : w ∈ latticeLinePts (band1LineOfPtDir d v).dir (band1LineOfPtDir d v).toLatticeIntercept) :
    w = v := by
  by_contra hne
  rcases (Finset.mem_filter.mp hwGeo).2 with rfl | ⟨p, hpS, hCol⟩
  · exact hne rfl
  · have hE := (paperBand1InterceptInt_eq_iff_det d w v).mp ((paperBand1Line_mem_iff _ w).mp hwLine)
    have hColEq : ((p.1.1 : ℤ) - (v.1.1 : ℤ)) * ((w.2.1 : ℤ) - (v.2.1 : ℤ)) =
        ((p.2.1 : ℤ) - (v.2.1 : ℤ)) * ((w.1.1 : ℤ) - (v.1.1 : ℤ)) := by
      unfold Collinear Process.toZ at hCol; dsimp only at hCol; linarith
    have hD1 : (d.1.2 * ((p.1.1 : ℤ) - (v.1.1 : ℤ)) - d.1.1 * ((p.2.1 : ℤ) - (v.2.1 : ℤ))) *
        ((w.1.1 : ℤ) - (v.1.1 : ℤ)) = 0 := by
      calc _ = d.1.2 * ((p.1.1 : ℤ) - (v.1.1 : ℤ)) * ((w.1.1 : ℤ) - (v.1.1 : ℤ)) -
                d.1.1 * (((p.2.1 : ℤ) - (v.2.1 : ℤ)) * ((w.1.1 : ℤ) - (v.1.1 : ℤ))) := by ring
        _ = d.1.2 * ((p.1.1 : ℤ) - (v.1.1 : ℤ)) * ((w.1.1 : ℤ) - (v.1.1 : ℤ)) -
              d.1.1 * (((p.1.1 : ℤ) - (v.1.1 : ℤ)) * ((w.2.1 : ℤ) - (v.2.1 : ℤ))) := by rw [← hColEq]
        _ = ((p.1.1 : ℤ) - (v.1.1 : ℤ)) *
              (d.1.2 * ((w.1.1 : ℤ) - (v.1.1 : ℤ)) - d.1.1 * ((w.2.1 : ℤ) - (v.2.1 : ℤ))) := by ring
        _ = 0 := by rw [hE, sub_self, mul_zero]
    have hD2 : (d.1.2 * ((p.1.1 : ℤ) - (v.1.1 : ℤ)) - d.1.1 * ((p.2.1 : ℤ) - (v.2.1 : ℤ))) *
        ((w.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 := by
      calc _ = d.1.2 * (((p.1.1 : ℤ) - (v.1.1 : ℤ)) * ((w.2.1 : ℤ) - (v.2.1 : ℤ))) -
                d.1.1 * ((p.2.1 : ℤ) - (v.2.1 : ℤ)) * ((w.2.1 : ℤ) - (v.2.1 : ℤ)) := by ring
        _ = d.1.2 * (((p.2.1 : ℤ) - (v.2.1 : ℤ)) * ((w.1.1 : ℤ) - (v.1.1 : ℤ))) -
              d.1.1 * ((p.2.1 : ℤ) - (v.2.1 : ℤ)) * ((w.2.1 : ℤ) - (v.2.1 : ℤ)) := by rw [hColEq]
        _ = ((p.2.1 : ℤ) - (v.2.1 : ℤ)) *
              (d.1.2 * ((w.1.1 : ℤ) - (v.1.1 : ℤ)) - d.1.1 * ((w.2.1 : ℤ) - (v.2.1 : ℤ))) := by ring
        _ = 0 := by rw [hE, sub_self, mul_zero]
    have hDiffNe : (w.1.1 : ℤ) - (v.1.1 : ℤ) ≠ 0 ∨ (w.2.1 : ℤ) - (v.2.1 : ℤ) ≠ 0 := by
      by_contra hBoth; push Not at hBoth
      apply hne
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have hZero : d.1.2 * ((p.1.1 : ℤ) - (v.1.1 : ℤ)) - d.1.1 * ((p.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 := by
      rcases hDiffNe with hx | hy
      · exact (mul_eq_zero.mp hD1).resolve_right hx
      · exact (mul_eq_zero.mp hD2).resolve_right hy
    have hpLine : p ∈ latticeLinePts (band1LineOfPtDir d v).dir (band1LineOfPtDir d v).toLatticeIntercept :=
      (paperBand1Line_mem_iff _ p).mpr ((paperBand1InterceptInt_eq_iff_det d p v).mpr (sub_eq_zero.mp hZero))
    exact hNoPlaced p hpS hpLine

/-- **Core State-0 Geometric Disjointness Lemma**: for ANY open site `v ∈ st.openSet` and ANY
    state-0 Band-1 direction `d` (`siteStateSig st v d = false`), `FullBand1Invariant` forces:
    1. `st.lineState (band1LineOfPtDir d v) = 0`;
    2. `step2KillerSet spec st v ∩ spec.linePts (band1LineOfPtDir d v) ⊆ {v}`! -/
lemma step2KillerSet_inter_state0_band1Line_sub_singleton {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) {st : FullProcessState n (PaperBand1LineIdx n R0)}
    (hInv : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st)
    {v : Fin n × Fin n} (hv : v ∈ st.openSet) (d : PaperBand1DirIdx R0)
    (hSig0 : siteStateSig st v d = false) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let l := band1LineOfPtDir d v
    st.lineState l = 0 ∧
    ∀ w ∈ step2KillerSet spec st v ∩ spec.linePts l, w = v := by
  intro spec l
  have hvL : v ∈ spec.linePts l := mem_latticeLinePts_band1LineOfPtDir d v
  have hNe2 : st.lineState l ≠ 2 := fun h2 => Finset.disjoint_left.mp (hInv.1 l h2) hv hvL
  have hNe1 : st.lineState l ≠ 1 := fun h1 => by
    have : siteStateSig st v d = true := decide_eq_true h1
    rw [hSig0] at this; cases this
  have hSt0 : st.lineState l = 0 := Fin.ext (by
    have hLt3 := (st.lineState l).2
    have hV1 : (st.lineState l).1 ≠ 1 := fun h => hNe1 (Fin.ext h)
    have hV2 : (st.lineState l).1 ≠ 2 := fun h => hNe2 (Fin.ext h)
    omega)
  refine ⟨hSt0, fun w hw => ?_⟩
  rcases Finset.mem_inter.mp hw with ⟨hwK, hwL⟩
  rcases Finset.mem_union.mp hwK with hwGeo | hwB1
  · have hNoPl : ∀ p ∈ st.placed, p ∉ latticeLinePts l.dir l.toLatticeIntercept := fun p hp hpL => by
      have hGe1 := hInv.2 l p hp hpL
      rw [hSt0] at hGe1; omega
    exact geometricBlocked_inter_band1Line_sub_singleton d v w hNoPl hwGeo hwL
  · rcases Finset.mem_biUnion.mp hwB1 with ⟨l', hl', hwL'⟩
    have hl'F := (Finset.mem_filter.mp hl').2
    have hEqL' : l' = band1LineOfPtDir l'.dirIdx v :=
      (mem_latticeLinePts_iff_eq_band1LineOfPtDir l' v).mp hl'F.2
    have hdNe : l'.dirIdx ≠ d := by
      intro hdEq
      have hlEq : l' = l := by rw [hEqL', hdEq]
      rw [hlEq, hSt0] at hl'F
      exact absurd hl'F.1 (by decide)
    rw [hEqL'] at hwL'
    exact band1Line_inter_band1Line_sub_singleton hdNe v w hwL' hwL

/-- Elementary inequality `virtualHitProb target h_real ≤ target` whenever `0 ≤ h_real ≤ target ≤ 1` and `h_real < 1`. -/
lemma virtualHitProb_le_target_of_le {target h_real : ℝ}
    (h0 : 0 ≤ h_real) (hLe : h_real ≤ target) (hT1 : target ≤ 1) (hLt1 : h_real < 1) :
    virtualHitProb target h_real ≤ target := by
  unfold virtualHitProb
  rw [if_neg hLt1.ne]
  refine le_trans (min_le_right _ _) (max_le (by linarith) ?_)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Exact characterization of Band-1 line bump in `stepFromCoins` when `(st.lineState l).1 < 2`:
    a bump occurs ONLY if `w ∈ spec.linePts l ∨ virt l = true`. -/
private lemma stepFromCoins_bump_imp {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx)
    (w : Fin n × Fin n) (virt : L_idx → Bool) (thin : (Fin n × Fin n) → Bool)
    {l : L_idx} (hLt2 : (st.lineState l).1 < 2)
    (hBump : (stepFromCoins spec.linePts st w virt thin).lineState l = bumpLineState (st.lineState l)) :
    w ∈ spec.linePts l ∨ virt l = true := by
  by_contra hNo; push Not at hNo
  rcases hNo with ⟨hwOut, hvFalse⟩
  have hNextEq : (stepFromCoins spec.linePts st w virt thin).lineState l = st.lineState l := by
    unfold stepFromCoins; dsimp only
    have hNF : ¬ ((st.lineState l).1 < 2 ∧ w ∉ spec.linePts l ∧ virt l = true) := fun h => hvFalse h.2.2
    rw [if_neg hNF, if_neg hwOut]
  rw [hNextEq] at hBump
  have hVal := congrArg Fin.val hBump
  unfold bumpLineState at hVal
  rw [dif_pos hLt2] at hVal
  simp only at hVal; omega

/-- Generic abstract version of the state-0 death-and-hit overlap bound (avoids unfolding `concretePaperSpecFull`). -/
private theorem fullThreeBandKernel_oneStep_died_and_hit_le_gen
    {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    {v : Fin n × Fin n} (hv : v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet)
    {l : L_idx}
    (hSt0 : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).lineState l = 0)
    (hInterSub : ∀ w ∈ step2KillerSet spec (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v ∩ spec.linePts l, w = v)
    (hSlackL :
      let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) < 1) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
    let ℱ := pathFiltration (FullProcessState n L_idx) N
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    μ.condExp ℱ k (fun ω' =>
      if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ∧
         (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState l = bumpLineState (st.lineState l)
      then (1 : ℝ) else 0) ω ≤
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) {v} +
      (step2DelProb spec k st v +
       2 * (∑ l' ∈ band1CloseSet spec st v, pVirtOfState spec k st l') +
       2 * pThinOfState spec k st v) * spec.targetRate k l := by
  intro μ ℱ st
  have hLt2 : (st.lineState l).1 < 2 := by rw [hSt0]; decide
  have hlNotClose : l ∉ band1CloseSet spec st v := fun hMem => by
    have h1 := (Finset.mem_filter.mp hMem).2.1
    rw [hSt0] at h1; exact absurd h1 (by decide)
  have hPV_le_tar : pVirtOfState spec k st l ≤ spec.targetRate k l := by
    unfold pVirtOfState
    rw [if_pos hLt2]
    have hR0 : 0 ≤ realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) :=
      (realHitProb_bounds _ _ _ _ (spec.hp0 k) (spec.hpSum k).le).1
    exact virtualHitProb_le_target_of_le hR0 hSlackL.1 hSlackL.2.1 hSlackL.2.2
  let rv := ∑ l' ∈ band1CloseSet spec st v, pVirtOfState spec k st l'
  let pv_l := pVirtOfState spec k st l
  let pt_v := pThinOfState spec k st v
  let f : FullProcessState n L_idx → ℝ := fun next =>
    if v ∉ next.openSet ∧ next.lineState l = bumpLineState (st.lineState l) then 1 else 0
  have hStep := fullThreeBandKernel_oneStep_expect spec hk f ω hFiber hNotAb hNonempty
  have hEqF : (fun ω' : Fin (N + 1) → FullProcessState n L_idx =>
      if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ∧
         (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState l = bumpLineState (st.lineState l)
      then (1 : ℝ) else 0) =
      (fun ω' => f (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) := rfl
  rw [hEqF, hStep]
  have hpv0 : ∀ l', 0 ≤ pVirtOfState spec k st l' := fun l' => (pVirtOfState_bounds spec k st l').1
  have hpv1 : ∀ l', pVirtOfState spec k st l' ≤ 1 := fun l' => (pVirtOfState_bounds spec k st l').2
  have hpt0 : ∀ z, 0 ≤ pThinOfState spec k st z := fun z => (pThinOfState_bounds spec k st z).1
  have hpt1 : ∀ z, pThinOfState spec k st z ≤ 1 := fun z => (pThinOfState_bounds spec k st z).2
  have hInner : ∀ w : Fin n × Fin n,
      (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
        ∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
          f (stepFromCoins spec.linePts st w virt thin)) ≤
      (if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
      (if w ∈ step2KillerSet spec st v then (1 : ℝ) else 0) * pv_l +
      (if w ∈ spec.linePts l then (1 : ℝ) else 0) * (rv + pt_v) +
      (rv + pt_v) * pv_l := by
    intro w
    let gv : ℝ := if w ∈ step2KillerSet spec st v then 1 else 0
    let gl : ℝ := if w ∈ spec.linePts l then 1 else 0
    let vv : (L_idx → Bool) → ℝ := fun virt =>
      ∑ l' ∈ band1CloseSet spec st v, if virt l' = true then 1 else 0
    let vl : (L_idx → Bool) → ℝ := fun virt => if virt l = true then 1 else 0
    let tv : ((Fin n × Fin n) → Bool) → ℝ := fun thin => if thin v = true then 1 else 0
    have hPointCoin : ∀ virt thin,
        f (stepFromCoins spec.linePts st w virt thin) ≤
        (if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
        gv * vl virt + gl * (vv virt + tv thin) + (vv virt + tv thin) * vl virt := by
      intro virt thin
      have hgv0 : 0 ≤ gv := by dsimp only [gv]; split_ifs <;> norm_num
      have hgl0 : 0 ≤ gl := by dsimp only [gl]; split_ifs <;> norm_num
      have hvv0 : 0 ≤ vv virt := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hvl0 : 0 ≤ vl virt := by dsimp only [vl]; split_ifs <;> norm_num
      have htv0 : 0 ≤ tv thin := by dsimp only [tv]; split_ifs <;> norm_num
      have hW0 : 0 ≤ if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      dsimp only [f]
      by_cases hBoth : v ∉ (stepFromCoins spec.linePts st w virt thin).openSet ∧
          (stepFromCoins spec.linePts st w virt thin).lineState l = bumpLineState (st.lineState l)
      · rw [ite_eq_left_iff.mpr fun h => absurd hBoth h]
        have hDv := stepFromCoins_notMem_openSet_imp spec st w virt thin hv hBoth.1
        have hHl := stepFromCoins_bump_imp spec st w virt thin hLt2 hBoth.2
        have h1_vv : ∀ l' ∈ band1CloseSet spec st v, virt l' = true → 1 ≤ vv virt := fun l' hl' hvl' => by
          calc (1 : ℝ) = if virt l' = true then 1 else 0 := by rw [ite_eq_left_iff.mpr fun h => absurd hvl' h]
            _ ≤ ∑ l'' ∈ band1CloseSet spec st v, if virt l'' = true then (1 : ℝ) else 0 :=
                Finset.single_le_sum (f := fun l'' => if virt l'' = true then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) hl'
        rcases hDv with hGv | ⟨l', hl', hvl'⟩ | hTv <;> rcases hHl with hGl | hVl
        · have hwEq : w = v := hInterSub w (Finset.mem_inter.mpr ⟨hGv, hGl⟩)
          have hW1 : (if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun h => absurd (Finset.mem_singleton.mpr hwEq) h
          linarith [mul_nonneg hgv0 hvl0, mul_nonneg hgl0 (add_nonneg hvv0 htv0),
            mul_nonneg (add_nonneg hvv0 htv0) hvl0]
        · have hgv1 : gv = 1 := ite_eq_left_iff.mpr fun h => absurd hGv h
          have hvl1 : vl virt = 1 := ite_eq_left_iff.mpr fun h => absurd hVl h
          rw [hgv1, hvl1, mul_one]
          linarith [mul_nonneg hgl0 (add_nonneg hvv0 htv0), mul_nonneg (add_nonneg hvv0 htv0) (by norm_num : (0 : ℝ) ≤ 1)]
        · have hgl1 : gl = 1 := ite_eq_left_iff.mpr fun h => absurd hGl h
          have hvv1 := h1_vv l' hl' hvl'
          rw [hgl1, one_mul]
          linarith [mul_nonneg hgv0 hvl0, mul_nonneg (add_nonneg hvv0 htv0) hvl0]
        · have hvv1 := h1_vv l' hl' hvl'
          have hvl1 : vl virt = 1 := ite_eq_left_iff.mpr fun h => absurd hVl h
          rw [hvl1, mul_one]
          linarith [mul_nonneg hgv0 (by norm_num : (0 : ℝ) ≤ 1), mul_nonneg hgl0 (add_nonneg hvv0 htv0)]
        · have hgl1 : gl = 1 := ite_eq_left_iff.mpr fun h => absurd hGl h
          have htv1 : tv thin = 1 := ite_eq_left_iff.mpr fun h => absurd hTv h
          rw [hgl1, htv1, one_mul]
          linarith [mul_nonneg hgv0 hvl0, mul_nonneg (add_nonneg hvv0 (by norm_num : (0 : ℝ) ≤ 1)) hvl0]
        · have htv1 : tv thin = 1 := ite_eq_left_iff.mpr fun h => absurd hTv h
          have hvl1 : vl virt = 1 := ite_eq_left_iff.mpr fun h => absurd hVl h
          rw [htv1, hvl1, mul_one]
          linarith [mul_nonneg hgv0 (by norm_num : (0 : ℝ) ≤ 1), mul_nonneg hgl0 (add_nonneg hvv0 (by norm_num : (0 : ℝ) ≤ 1))]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hBoth]
        linarith [mul_nonneg hgv0 hvl0, mul_nonneg hgl0 (add_nonneg hvv0 htv0),
          mul_nonneg (add_nonneg hvv0 htv0) hvl0]
    have hThinAvg : ∀ virt,
        (∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
          f (stepFromCoins spec.linePts st w virt thin)) ≤
        (if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
        gv * vl virt + gl * (vv virt + pt_v) + (vv virt + pt_v) * vl virt := by
      intro virt
      have hConst : ∀ c : ℝ, (∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin * c) = c := fun c => by
        rw [← Finset.sum_mul, sum_bernWeight, one_mul]
      have hTv : (∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin * tv thin) = pt_v :=
        sum_bernWeight_ite_true (pThinOfState spec k st) v
      calc _ ≤ ∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
                ((if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
                 gv * vl virt + gl * (vv virt + tv thin) + (vv virt + tv thin) * vl virt) :=
            Finset.sum_le_sum fun thin _ =>
              mul_le_mul_of_nonneg_left (hPointCoin virt thin) (bernWeight_nonneg hpt0 hpt1 thin)
        _ = _ := by
            have hSp : ∀ thin : (Fin n × Fin n) → Bool,
                bernWeight (pThinOfState spec k st) thin *
                  ((if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
                   gv * vl virt + gl * (vv virt + tv thin) + (vv virt + tv thin) * vl virt) =
                bernWeight (pThinOfState spec k st) thin *
                  ((if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
                   gv * vl virt + gl * vv virt + vv virt * vl virt) +
                (gl + vl virt) * (bernWeight (pThinOfState spec k st) thin * tv thin) := fun thin => by ring
            simp_rw [hSp, Finset.sum_add_distrib, ← Finset.mul_sum, hConst, hTv]; ring
    have hVirtConst : ∀ c : ℝ, (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt * c) = c := fun c => by
      rw [← Finset.sum_mul, sum_bernWeight, one_mul]
    have hVl : (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt * vl virt) = pv_l :=
      sum_bernWeight_ite_true (pVirtOfState spec k st) l
    have hVv : (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt * vv virt) = rv := by
      dsimp only [vv, rv]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l' _ => sum_bernWeight_ite_true (pVirtOfState spec k st) l'
    have hVvVl : (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt * (vv virt * vl virt)) = rv * pv_l := by
      dsimp only [vv, vl, rv, pv_l]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hEach : ∀ l' ∈ band1CloseSet spec st v,
          (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
            ((if virt l' = true then (1 : ℝ) else 0) * (if virt l = true then (1 : ℝ) else 0))) =
          pVirtOfState spec k st l' * pVirtOfState spec k st l := fun l' hl' =>
        sum_bernWeight_pair_ite_true (pVirtOfState spec k st) (fun hEq => hlNotClose (hEq ▸ hl'))
      rw [Finset.sum_congr rfl hEach, ← Finset.sum_mul]
    calc _ ≤ ∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
              ((if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
               gv * vl virt + gl * (vv virt + pt_v) + (vv virt + pt_v) * vl virt) :=
          Finset.sum_le_sum fun virt _ =>
            mul_le_mul_of_nonneg_left (hThinAvg virt) (bernWeight_nonneg hpv0 hpv1 virt)
      _ = _ := by
          have hSp : ∀ virt : L_idx → Bool,
              bernWeight (pVirtOfState spec k st) virt *
                ((if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
                 gv * vl virt + gl * (vv virt + pt_v) + (vv virt + pt_v) * vl virt) =
              bernWeight (pVirtOfState spec k st) virt *
                ((if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) + gl * pt_v) +
              (gv + pt_v) * (bernWeight (pVirtOfState spec k st) virt * vl virt) +
              gl * (bernWeight (pVirtOfState spec k st) virt * vv virt) +
              bernWeight (pVirtOfState spec k st) virt * (vv virt * vl virt) := fun virt => by ring
          simp_rw [hSp, Finset.sum_add_distrib, ← Finset.mul_sum, hVirtConst, hVl, hVv, hVvVl]; ring
  have hCellSum : ∀ (S : Finset (Fin n × Fin n)),
      (∑ c ∈ spec.A_cur k, spec.pCell k c *
        ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ S then (1 : ℝ) else 0)) =
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) S := fun S => by
    unfold realHitProb
    refine Finset.sum_congr rfl fun c hc => ?_
    have hNe := hNonempty c hc
    rw [ite_eq_right_iff.mpr fun h => absurd h hNe]
    have hCardEq : (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ S then (1 : ℝ) else 0) =
        ((S ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext w; simp [Finset.mem_inter, and_comm]
    rw [hCardEq]; ring
  have hConstSum : ∀ (K_const : ℝ),
      (∑ c ∈ spec.A_cur k, spec.pCell k c *
        ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ _w ∈ st.openSet ∩ spec.cellPts c, K_const)) = K_const := fun K_const => by
    have hEach : ∀ c ∈ spec.A_cur k,
        spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ _w ∈ st.openSet ∩ spec.cellPts c, K_const) = spec.pCell k c * K_const := fun c hc => by
      have hPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hNonempty c hc))
      rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hPos.ne']
    rw [Finset.sum_congr rfl hEach, ← Finset.sum_mul, spec.hpSum k, one_mul]
  have hS2NN : 0 ≤ step2DelProb spec k st v :=
    (realHitProb_bounds _ _ _ _ (spec.hp0 k) (spec.hpSum k).le).1
  have hRvNN : 0 ≤ rv := Finset.sum_nonneg fun l' _ => hpv0 l'
  have hPtNN : 0 ≤ pt_v := hpt0 v
  calc (∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c, _))
      ≤ ∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c,
            ((if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
             (if w ∈ step2KillerSet spec st v then (1 : ℝ) else 0) * pv_l +
             (if w ∈ spec.linePts l then (1 : ℝ) else 0) * (rv + pt_v) +
             (rv + pt_v) * pv_l)) :=
        Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hInner w) (by positivity))
          (spec.hp0 k c hc)
    _ = realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) {v} +
        step2DelProb spec k st v * pv_l +
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) * (rv + pt_v) +
        (rv + pt_v) * pv_l := by
        have hSplitOuter : ∀ c ∈ spec.A_cur k,
            spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ w ∈ st.openSet ∩ spec.cellPts c,
                ((if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
                 (if w ∈ step2KillerSet spec st v then (1 : ℝ) else 0) * pv_l +
                 (if w ∈ spec.linePts l then (1 : ℝ) else 0) * (rv + pt_v) +
                 (rv + pt_v) * pv_l)) =
            spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
            pv_l * (spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ step2KillerSet spec st v then (1 : ℝ) else 0)) +
            (rv + pt_v) * (spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ spec.linePts l then (1 : ℝ) else 0)) +
            spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ _w ∈ st.openSet ∩ spec.cellPts c, (rv + pt_v) * pv_l) := fun c _ => by
          have h1 : (∑ w ∈ st.openSet ∩ spec.cellPts c,
              ((if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
               (if w ∈ step2KillerSet spec st v then (1 : ℝ) else 0) * pv_l +
               (if w ∈ spec.linePts l then (1 : ℝ) else 0) * (rv + pt_v) +
               (rv + pt_v) * pv_l)) =
              (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
              pv_l * (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ step2KillerSet spec st v then (1 : ℝ) else 0) +
              (rv + pt_v) * (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ spec.linePts l then (1 : ℝ) else 0) +
              (∑ _w ∈ st.openSet ∩ spec.cellPts c, (rv + pt_v) * pv_l) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
                ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun w _ => by ring
          rw [h1]; ring
        rw [Finset.sum_congr rfl hSplitOuter, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hCellSum, hCellSum, hCellSum, hConstSum]
        unfold step2DelProb; ring
    _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_left hPV_le_tar hS2NN
        have h2 := mul_le_mul_of_nonneg_right hSlackL.1 (add_nonneg hRvNN hPtNN)
        have h3 := mul_le_mul_of_nonneg_left hPV_le_tar (add_nonneg hRvNN hPtNN)
        linarith

/-- Generic abstract version of the distinct-line hit-hit overlap bound (avoids unfolding `concretePaperSpecFull`). -/
private theorem fullThreeBandKernel_oneStep_distinct_hit_le_gen
    {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    {v : Fin n × Fin n} {l₁ l₂ : L_idx} (hlNe : l₁ ≠ l₂)
    (hLt2_1 : ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).lineState l₁).1 < 2)
    (hLt2_2 : ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).lineState l₂).1 < 2)
    (hInterSub : ∀ w, w ∈ spec.linePts l₁ → w ∈ spec.linePts l₂ → w = v)
    (hSl1 :
      let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₁) ≤
        spec.targetRate k l₁ ∧
      spec.targetRate k l₁ ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₁) < 1)
    (hSl2 :
      let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₂) ≤
        spec.targetRate k l₂ ∧
      spec.targetRate k l₂ ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₂) < 1) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
    let ℱ := pathFiltration (FullProcessState n L_idx) N
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    μ.condExp ℱ k (fun ω' =>
      if (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState l₁ = bumpLineState (st.lineState l₁) ∧
         (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState l₂ = bumpLineState (st.lineState l₂)
      then (1 : ℝ) else 0) ω ≤
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) {v} +
      3 * spec.targetRate k l₁ * spec.targetRate k l₂ := by
  intro μ ℱ st
  have hR1_0 : 0 ≤ realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₁) :=
    (realHitProb_bounds _ _ _ _ (spec.hp0 k) (spec.hpSum k).le).1
  have hR2_0 : 0 ≤ realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₂) :=
    (realHitProb_bounds _ _ _ _ (spec.hp0 k) (spec.hpSum k).le).1
  have hPV1_le : pVirtOfState spec k st l₁ ≤ spec.targetRate k l₁ := by
    unfold pVirtOfState; rw [if_pos hLt2_1]
    exact virtualHitProb_le_target_of_le hR1_0 hSl1.1 hSl1.2.1 hSl1.2.2
  have hPV2_le : pVirtOfState spec k st l₂ ≤ spec.targetRate k l₂ := by
    unfold pVirtOfState; rw [if_pos hLt2_2]
    exact virtualHitProb_le_target_of_le hR2_0 hSl2.1 hSl2.2.1 hSl2.2.2
  let pv1 := pVirtOfState spec k st l₁
  let pv2 := pVirtOfState spec k st l₂
  let f : FullProcessState n L_idx → ℝ := fun next =>
    if next.lineState l₁ = bumpLineState (st.lineState l₁) ∧
       next.lineState l₂ = bumpLineState (st.lineState l₂) then 1 else 0
  have hStep := fullThreeBandKernel_oneStep_expect spec hk f ω hFiber hNotAb hNonempty
  have hEqF : (fun ω' : Fin (N + 1) → FullProcessState n L_idx =>
      if (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState l₁ = bumpLineState (st.lineState l₁) ∧
         (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState l₂ = bumpLineState (st.lineState l₂)
      then (1 : ℝ) else 0) =
      (fun ω' => f (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) := rfl
  rw [hEqF, hStep]
  have hpv0 : ∀ l', 0 ≤ pVirtOfState spec k st l' := fun l' => (pVirtOfState_bounds spec k st l').1
  have hpv1 : ∀ l', pVirtOfState spec k st l' ≤ 1 := fun l' => (pVirtOfState_bounds spec k st l').2
  have hpt0 : ∀ z, 0 ≤ pThinOfState spec k st z := fun z => (pThinOfState_bounds spec k st z).1
  have hpt1 : ∀ z, pThinOfState spec k st z ≤ 1 := fun z => (pThinOfState_bounds spec k st z).2
  have hInner : ∀ w : Fin n × Fin n,
      (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
        ∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
          f (stepFromCoins spec.linePts st w virt thin)) ≤
      (if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
      (if w ∈ spec.linePts l₁ then (1 : ℝ) else 0) * pv2 +
      (if w ∈ spec.linePts l₂ then (1 : ℝ) else 0) * pv1 +
      pv1 * pv2 := by
    intro w
    let g1 : ℝ := if w ∈ spec.linePts l₁ then 1 else 0
    let g2 : ℝ := if w ∈ spec.linePts l₂ then 1 else 0
    let v1 : (L_idx → Bool) → ℝ := fun virt => if virt l₁ = true then 1 else 0
    let v2 : (L_idx → Bool) → ℝ := fun virt => if virt l₂ = true then 1 else 0
    have hPointCoin : ∀ virt thin,
        f (stepFromCoins spec.linePts st w virt thin) ≤
        (if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
        g1 * v2 virt + g2 * v1 virt + v1 virt * v2 virt := by
      intro virt thin
      have hg1_0 : 0 ≤ g1 := by dsimp only [g1]; split_ifs <;> norm_num
      have hg2_0 : 0 ≤ g2 := by dsimp only [g2]; split_ifs <;> norm_num
      have hv1_0 : 0 ≤ v1 virt := by dsimp only [v1]; split_ifs <;> norm_num
      have hv2_0 : 0 ≤ v2 virt := by dsimp only [v2]; split_ifs <;> norm_num
      have hW0 : 0 ≤ if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      dsimp only [f]
      by_cases hBoth : (stepFromCoins spec.linePts st w virt thin).lineState l₁ = bumpLineState (st.lineState l₁) ∧
          (stepFromCoins spec.linePts st w virt thin).lineState l₂ = bumpLineState (st.lineState l₂)
      · rw [ite_eq_left_iff.mpr fun h => absurd hBoth h]
        have hH1 := stepFromCoins_bump_imp spec st w virt thin hLt2_1 hBoth.1
        have hH2 := stepFromCoins_bump_imp spec st w virt thin hLt2_2 hBoth.2
        rcases hH1 with hG1 | hV1 <;> rcases hH2 with hG2 | hV2
        · have hwEq : w = v := hInterSub w hG1 hG2
          have hW1 : (if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun h => absurd (Finset.mem_singleton.mpr hwEq) h
          linarith [mul_nonneg hg1_0 hv2_0, mul_nonneg hg2_0 hv1_0, mul_nonneg hv1_0 hv2_0]
        · have hg1_1 : g1 = 1 := ite_eq_left_iff.mpr fun h => absurd hG1 h
          have hv2_1 : v2 virt = 1 := ite_eq_left_iff.mpr fun h => absurd hV2 h
          rw [hg1_1, hv2_1, mul_one]
          linarith [mul_nonneg hg2_0 hv1_0, mul_nonneg hv1_0 (by norm_num : (0 : ℝ) ≤ 1)]
        · have hg2_1 : g2 = 1 := ite_eq_left_iff.mpr fun h => absurd hG2 h
          have hv1_1 : v1 virt = 1 := ite_eq_left_iff.mpr fun h => absurd hV1 h
          rw [hg2_1, hv1_1, mul_one]
          linarith [mul_nonneg hg1_0 hv2_0, mul_nonneg (by norm_num : (0 : ℝ) ≤ 1) hv2_0]
        · have hv1_1 : v1 virt = 1 := ite_eq_left_iff.mpr fun h => absurd hV1 h
          have hv2_1 : v2 virt = 1 := ite_eq_left_iff.mpr fun h => absurd hV2 h
          rw [hv1_1, hv2_1, mul_one]
          linarith [mul_nonneg hg1_0 (by norm_num : (0 : ℝ) ≤ 1), mul_nonneg hg2_0 (by norm_num : (0 : ℝ) ≤ 1)]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hBoth]
        linarith [mul_nonneg hg1_0 hv2_0, mul_nonneg hg2_0 hv1_0, mul_nonneg hv1_0 hv2_0]
    have hThinAvg : ∀ virt,
        (∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
          f (stepFromCoins spec.linePts st w virt thin)) ≤
        (if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
        g1 * v2 virt + g2 * v1 virt + v1 virt * v2 virt := fun virt => by
      calc _ ≤ ∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
                ((if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
                 g1 * v2 virt + g2 * v1 virt + v1 virt * v2 virt) :=
            Finset.sum_le_sum fun thin _ =>
              mul_le_mul_of_nonneg_left (hPointCoin virt thin) (bernWeight_nonneg hpt0 hpt1 thin)
        _ = _ := by rw [← Finset.sum_mul, sum_bernWeight, one_mul]
    have hVirtConst : ∀ c : ℝ, (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt * c) = c := fun c => by
      rw [← Finset.sum_mul, sum_bernWeight, one_mul]
    have hV1 : (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt * v1 virt) = pv1 :=
      sum_bernWeight_ite_true (pVirtOfState spec k st) l₁
    have hV2 : (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt * v2 virt) = pv2 :=
      sum_bernWeight_ite_true (pVirtOfState spec k st) l₂
    have hV12 : (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt * (v1 virt * v2 virt)) = pv1 * pv2 :=
      sum_bernWeight_pair_ite_true (pVirtOfState spec k st) hlNe
    calc _ ≤ ∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
              ((if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
               g1 * v2 virt + g2 * v1 virt + v1 virt * v2 virt) :=
          Finset.sum_le_sum fun virt _ =>
            mul_le_mul_of_nonneg_left (hThinAvg virt) (bernWeight_nonneg hpv0 hpv1 virt)
      _ = _ := by
          have hSp : ∀ virt : L_idx → Bool,
              bernWeight (pVirtOfState spec k st) virt *
                ((if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
                 g1 * v2 virt + g2 * v1 virt + v1 virt * v2 virt) =
              bernWeight (pVirtOfState spec k st) virt *
                (if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
              g1 * (bernWeight (pVirtOfState spec k st) virt * v2 virt) +
              g2 * (bernWeight (pVirtOfState spec k st) virt * v1 virt) +
              bernWeight (pVirtOfState spec k st) virt * (v1 virt * v2 virt) := fun virt => by ring
          simp_rw [hSp, Finset.sum_add_distrib, ← Finset.mul_sum, hVirtConst, hV1, hV2, hV12]; ring
  have hCellSum : ∀ (S : Finset (Fin n × Fin n)),
      (∑ c ∈ spec.A_cur k, spec.pCell k c *
        ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ S then (1 : ℝ) else 0)) =
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) S := fun S => by
    unfold realHitProb
    refine Finset.sum_congr rfl fun c hc => ?_
    have hNe := hNonempty c hc
    rw [ite_eq_right_iff.mpr fun h => absurd h hNe]
    have hCardEq : (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ S then (1 : ℝ) else 0) =
        ((S ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext w; simp [Finset.mem_inter, and_comm]
    rw [hCardEq]; ring
  have hConstSum : ∀ (K_const : ℝ),
      (∑ c ∈ spec.A_cur k, spec.pCell k c *
        ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ _w ∈ st.openSet ∩ spec.cellPts c, K_const)) = K_const := fun K_const => by
    have hEach : ∀ c ∈ spec.A_cur k,
        spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ _w ∈ st.openSet ∩ spec.cellPts c, K_const) = spec.pCell k c * K_const := fun c hc => by
      have hPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hNonempty c hc))
      rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hPos.ne']
    rw [Finset.sum_congr rfl hEach, ← Finset.sum_mul, spec.hpSum k, one_mul]
  have hT1NN : 0 ≤ spec.targetRate k l₁ := le_trans hR1_0 hSl1.1
  have hT2NN : 0 ≤ spec.targetRate k l₂ := le_trans hR2_0 hSl2.1
  calc (∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c, _))
      ≤ ∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c,
            ((if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
             (if w ∈ spec.linePts l₁ then (1 : ℝ) else 0) * pv2 +
             (if w ∈ spec.linePts l₂ then (1 : ℝ) else 0) * pv1 +
             pv1 * pv2)) :=
        Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hInner w) (by positivity))
          (spec.hp0 k c hc)
    _ = realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) {v} +
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₁) * pv2 +
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₂) * pv1 +
        pv1 * pv2 := by
        have hSplitOuter : ∀ c ∈ spec.A_cur k,
            spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ w ∈ st.openSet ∩ spec.cellPts c,
                ((if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
                 (if w ∈ spec.linePts l₁ then (1 : ℝ) else 0) * pv2 +
                 (if w ∈ spec.linePts l₂ then (1 : ℝ) else 0) * pv1 +
                 pv1 * pv2)) =
            spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
            pv2 * (spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ spec.linePts l₁ then (1 : ℝ) else 0)) +
            pv1 * (spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ spec.linePts l₂ then (1 : ℝ) else 0)) +
            spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ _w ∈ st.openSet ∩ spec.cellPts c, pv1 * pv2) := fun c _ => by
          have h1 : (∑ w ∈ st.openSet ∩ spec.cellPts c,
              ((if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
               (if w ∈ spec.linePts l₁ then (1 : ℝ) else 0) * pv2 +
               (if w ∈ spec.linePts l₂ then (1 : ℝ) else 0) * pv1 +
               pv1 * pv2)) =
              (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ ({v} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0) +
              pv2 * (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ spec.linePts l₁ then (1 : ℝ) else 0) +
              pv1 * (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ spec.linePts l₂ then (1 : ℝ) else 0) +
              (∑ _w ∈ st.openSet ∩ spec.cellPts c, pv1 * pv2) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
                ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun w _ => by ring
          rw [h1]; ring
        rw [Finset.sum_congr rfl hSplitOuter, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hCellSum, hCellSum, hCellSum, hConstSum]; ring
    _ ≤ _ := by
        have h1 := mul_le_mul hSl1.1 hPV2_le (hpv0 l₂) hT1NN
        have h2 := mul_le_mul hSl2.1 hPV1_le (hpv0 l₁) hT2NN
        have h3 := mul_le_mul hPV1_le hPV2_le (hpv0 l₂) hT1NN
        linarith

/-- **EXACT CONDITIONAL STATE-0 DEATH-AND-HIT OVERLAP BOUND (09:53 CRITICAL FIX DISCHARGED!)**:
    For ANY open site `v ∈ st.openSet` and ANY current **state-0** Band-1 direction `d`
    (`siteStateSig st v d = false`), proves directly on `fullThreeBandKernel (concretePaperSpecFull ...)`
    that `ℙ(died v ∧ hit v d | ℱ_k) = O((ln n) / n²)`! -/
theorem concretePaperSpecFull_pairErr_state0_died_hit_le
    {n N k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) (hk : k < N)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hFiber : (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).fiberProb
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c).card ≠ 0)
    (hInv : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
      (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩))
    {v : Fin n × Fin n} (hv : v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet)
    (d : PaperBand1DirIdx R0)
    (hSig0 : siteStateSig (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v d = false)
    (hSlackL :
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
      let l := band1LineOfPtDir d v
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) < 1) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    let l := band1LineOfPtDir d v
    μ.condExp ℱ k (fun ω' =>
      if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ∧
         (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState l = bumpLineState (st.lineState l)
      then (1 : ℝ) else 0) ω ≤
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) {v} +
      (step2DelProb spec k st v +
       2 * (∑ l' ∈ band1CloseSet spec st v, pVirtOfState spec k st l') +
       2 * pThinOfState spec k st v) * spec.targetRate k l := by
  rcases step2KillerSet_inter_state0_band1Line_sub_singleton hn R0 M_dir RB2 C0 uMax eta1 hInv hv d hSig0 with
    ⟨hSt0, hInterSub⟩
  exact fullThreeBandKernel_oneStep_died_and_hit_le_gen (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
    hk ω hFiber hNotAb hNonempty hv hSt0 hInterSub hSlackL

/-- **EXACT CONDITIONAL DISTINCT-DIRECTION HIT-HIT OVERLAP BOUND**:
    For ANY open site `v ∈ st.openSet` and ANY two distinct Band-1 directions `d₁ ≠ d₂`, proves
    directly on `fullThreeBandKernel (concretePaperSpecFull ...)` that
    `ℙ(hit v d₁ ∧ hit v d₂ | ℱ_k) ≤ placeProb(v) + 3 * targetRate(L_{d₁}(v)) * targetRate(L_{d₂}(v)) = O(1 / n²)`! -/
theorem concretePaperSpecFull_pairErr_distinct_hit_le
    {n N k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) (hk : k < N)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hFiber : (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).fiberProb
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c).card ≠ 0)
    (hInv : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
      (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩))
    {v : Fin n × Fin n} (hv : v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet)
    {d₁ d₂ : PaperBand1DirIdx R0} (hdNe : d₁ ≠ d₂)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) < 1) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    let l₁ := band1LineOfPtDir d₁ v
    let l₂ := band1LineOfPtDir d₂ v
    μ.condExp ℱ k (fun ω' =>
      if (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState l₁ = bumpLineState (st.lineState l₁) ∧
         (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState l₂ = bumpLineState (st.lineState l₂)
      then (1 : ℝ) else 0) ω ≤
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) {v} +
      3 * spec.targetRate k l₁ * spec.targetRate k l₂ := by
  let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
  let l₁ := band1LineOfPtDir d₁ v
  let l₂ := band1LineOfPtDir d₂ v
  have hlNe : l₁ ≠ l₂ := fun h => hdNe (band1LineOfPtDir_injective v h)
  have hLt2_1 : (st.lineState l₁).1 < 2 := by
    have hNe2 : st.lineState l₁ ≠ 2 := fun h2 =>
      Finset.disjoint_left.mp (hInv.1 l₁ h2) hv (mem_latticeLinePts_band1LineOfPtDir d₁ v)
    have hLt3 := (st.lineState l₁).2
    have hV2 : (st.lineState l₁).1 ≠ 2 := fun h => hNe2 (Fin.ext h)
    omega
  have hLt2_2 : (st.lineState l₂).1 < 2 := by
    have hNe2 : st.lineState l₂ ≠ 2 := fun h2 =>
      Finset.disjoint_left.mp (hInv.1 l₂ h2) hv (mem_latticeLinePts_band1LineOfPtDir d₂ v)
    have hLt3 := (st.lineState l₂).2
    have hV2 : (st.lineState l₂).1 ≠ 2 := fun h => hNe2 (Fin.ext h)
    omega
  exact fullThreeBandKernel_oneStep_distinct_hit_le_gen (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
    hk ω hFiber hNotAb hNonempty hlNe hLt2_1 hLt2_2
    (fun w hw1 hw2 => band1Line_inter_band1Line_sub_singleton hdNe v w hw1 hw2)
    (hSlackAll l₁ hLt2_1) (hSlackAll l₂ hLt2_2)

end NoThreeInLine.Closure
