import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Prob.Freedman
import NoThreeInLine.Prob.PoissonRejection

/-!
# Kim–Vu Multivariate Polynomial Concentration Inequality (Lemma 8.3)

Formalizes **Lemma 8.3** (Kim & Vu 2000, Theorem 1.1) on independent Bernoulli product spaces
`bernProdSpace p` over `Fin N → Bool` with ZERO `sorry` and ZERO custom axioms:

- `bitFiltration N`: coordinate-by-coordinate exposure filtration `ℱ_k` on `Fin N → Bool`;
- `condExp_bitFiltration_coord`: exact fiber-factorization conditional expectation
  `E[g(ω_k) | ℱ_k] = p_k * g true + (1 - p_k) * g false` via `sum_boolFun_prod`;
- `partialExpect p H w A`: exact partial-derivative expectation `E[∂_A Y]`;
- `doobPoly p H w k`: exact Doob exposure martingale `E[Y | ℱ_k]` with exact increment
  `doobPoly (k + 1) ω - doobPoly k ω = (bitReal (ω k) - p k) * Y_k ω`, where `Y_k` and
  `S = ∑_k p_k Y_k` are nonnegative multilinear polynomials of degree `≤ d - 1` whose partial
  expectations obey `E(Y_k), E'(Y_k) ≤ E'` and `E(S) ≤ d E`, `E'(S) ≤ d E'`;
- **`kim_vu_concentration` (Lemma 8.3)**:
  For every degree-`d` nonnegative multilinear polynomial `Y = ∑_{e ∈ H} w_e ∏_{i ∈ e} x_i`
  in independent `Bernoulli(p_i)` variables, and any `0 ≤ E' ≤ E`, `1 ≤ λ` with
  `E[Y] ≤ E` and `max_{|A| ≥ 1} E[∂_A Y] ≤ E'`,
  ```
    P(|Y - E[Y]| > kvConst d * √(E * E') * λ^d) ≤ 2 * (N + 2)^d * exp(-λ)
  ```
  with `kvConst d ≤ 8^d * √(d!)` (`kvConst_le_eight_pow_mul_sqrt_fact`).
-/

namespace NoThreeInLine.Prob

open scoped BigOperators Classical

/-! ### 1. Coordinate-Exposure Filtration and Exact Product Conditional Expectation -/

/-- Coordinate-exposure filtration on `Fin N → Bool`: at step `k`, coordinates `i.1 < k` are
    revealed (`some (ω i)`) and coordinates `i.1 ≥ k` are hidden (`none`). -/
def bitFiltration (N : ℕ) : FinProbSpace.FinFiltration (Fin N → Bool) where
  Hist := fun _ => Fin N → Option Bool
  hist := fun k ω i => if i.1 < k then some (ω i) else none
  refine := by
    intro k ω₁ ω₂ hEq
    funext i
    by_cases hi : i.1 < k
    · have hi1 : i.1 < k + 1 := by omega
      have h := congrFun hEq i
      simp only [hi1, ↓reduceIte, Option.some.injEq] at h
      simp only [hi, ↓reduceIte, h]
    · simp only [hi, ↓reduceIte]

lemma bitFiltration_hist_eq_iff {N k : ℕ} {ω₁ ω₂ : Fin N → Bool} :
    (bitFiltration N).hist k ω₁ = (bitFiltration N).hist k ω₂ ↔
      ∀ i : Fin N, i.1 < k → ω₁ i = ω₂ i := by
  constructor
  · intro hEq i hi
    have h := congrFun hEq i
    simp only [bitFiltration, hi, ↓reduceIte, Option.some.injEq] at h
    exact h
  · intro hAll
    funext i
    dsimp only [bitFiltration]
    split_ifs with hi
    · rw [hAll i hi]
    · rfl

/-- Exact product-measure fiber-expectation formula: for any `k < N` (`idx = ⟨k, hk⟩`) and
    any function `g : Bool → ℝ`, whenever `fiberProb ≠ 0`,
    `E[g(ω_k) | ℱ_k](ω) = p_k * g true + (1 - p_k) * g false`. -/
theorem condExp_bitFiltration_coord {N : ℕ} (p : Fin N → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {k : ℕ} (hk : k < N) (g : Bool → ℝ) (ω : Fin N → Bool)
    (hF : (bernProdSpace p hp0 hp1).fiberProb (bitFiltration N) k ω ≠ 0) :
    (bernProdSpace p hp0 hp1).condExp (bitFiltration N) k (fun ω' => g (ω' ⟨k, hk⟩)) ω =
      p ⟨k, hk⟩ * g true + (1 - p ⟨k, hk⟩) * g false := by
  set idx : Fin N := ⟨k, hk⟩
  let μ := bernProdSpace p hp0 hp1
  let preProd : ℝ := ∏ i : Fin N, if i.1 < k then (if ω i then p i else 1 - p i) else 1
  have hFactorSum : ∀ h : Bool → ℝ,
      (∑ ω' : Fin N → Bool,
        if (bitFiltration N).hist k ω' = (bitFiltration N).hist k ω then
          μ.prob ω' * h (ω' idx)
        else 0) =
      preProd * (p idx * h true + (1 - p idx) * h false) := by
    intro h
    let F : Fin N → Bool → ℝ := fun i b =>
      if i.1 < k then
        if b = ω i then (if b then p i else 1 - p i) else 0
      else if i = idx then
        (if b then p i else 1 - p i) * h b
      else
        if b then p i else 1 - p i
    have hTerm : ∀ ω' : Fin N → Bool,
        (if (bitFiltration N).hist k ω' = (bitFiltration N).hist k ω then
          μ.prob ω' * h (ω' idx) else 0) =
        ∏ i : Fin N, F i (ω' i) := by
      intro ω'
      by_cases hEq : (bitFiltration N).hist k ω' = (bitFiltration N).hist k ω
      · simp only [hEq, ↓reduceIte]
        have hAgree := bitFiltration_hist_eq_iff.mp hEq
        have hProd : ∏ i : Fin N, F i (ω' i) =
            (∏ i : Fin N, if ω' i then p i else 1 - p i) * (∏ i : Fin N, if i = idx then h (ω' i) else 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          dsimp only [F]
          by_cases hik : i.1 < k
          · have hne : i ≠ idx := by intro he; subst he; exact Nat.lt_irrefl k hik
            simp only [hik, hAgree i hik, hne, ↓reduceIte, mul_one]
          · by_cases hiIdx : i = idx
            · subst hiIdx; simp [idx]
            · simp only [hik, hiIdx, ↓reduceIte, mul_one]
        rw [hProd, Finset.prod_ite_eq' Finset.univ idx (fun i => h (ω' i))]
        simp only [Finset.mem_univ, ↓reduceIte]
        rfl
      · simp only [hEq, ↓reduceIte]
        have hNotAll : ¬ ∀ i : Fin N, i.1 < k → ω' i = ω i :=
          mt bitFiltration_hist_eq_iff.mpr hEq
        push Not at hNotAll
        rcases hNotAll with ⟨j, hjk, hjne⟩
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        dsimp only [F]
        simp only [hjk, hjne, ↓reduceIte]
    simp_rw [hTerm]
    rw [sum_boolFun_prod F]
    have hSplit : ∀ i : Fin N,
        F i true + F i false =
        (if i.1 < k then (if ω i then p i else 1 - p i) else 1) *
        (if i = idx then p idx * h true + (1 - p idx) * h false else 1) := by
      intro i
      dsimp only [F]
      by_cases hik : i.1 < k
      · have hne : i ≠ idx := by intro he; subst he; exact Nat.lt_irrefl k hik
        simp only [hik, hne, ↓reduceIte, mul_one]
        cases ω i <;> simp
      · by_cases hiIdx : i = idx
        · subst hiIdx
          simp [idx]
        · simp [hik, hiIdx]
    rw [Finset.prod_congr rfl fun i _ => hSplit i, Finset.prod_mul_distrib,
        Finset.prod_ite_eq' Finset.univ idx]
    simp [preProd]
  have hDen : μ.fiberProb (bitFiltration N) k ω = preProd := by
    have h1 := hFactorSum (fun _ => 1)
    have hEq : μ.fiberProb (bitFiltration N) k ω =
        ∑ ω' : Fin N → Bool,
          if (bitFiltration N).hist k ω' = (bitFiltration N).hist k ω then μ.prob ω' * 1 else 0 := by
      unfold FinProbSpace.fiberProb
      refine Finset.sum_congr rfl fun ω' _ => by split_ifs <;> ring
    rw [hEq, h1]
    ring
  unfold FinProbSpace.condExp
  simp only [hF, ↓reduceIte]
  have hNum := hFactorSum g
  change (∑ ω' : Fin N → Bool,
      if (bitFiltration N).hist k ω' = (bitFiltration N).hist k ω then
        μ.prob ω' * g (ω' idx) else 0) / μ.fiberProb (bitFiltration N) k ω = _
  rw [hNum, hDen]
  have hPreNe : preProd ≠ 0 := by rw [← hDen]; exact hF
  exact mul_div_cancel_left₀ _ hPreNe

lemma condExp_bitReal_sub_p {N : ℕ} (p : Fin N → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {k : ℕ} (hk : k < N) (ω : Fin N → Bool) :
    (bernProdSpace p hp0 hp1).condExp (bitFiltration N) k
      (fun ω' => bitReal (ω' ⟨k, hk⟩) - p ⟨k, hk⟩) ω = 0 := by
  by_cases hF : (bernProdSpace p hp0 hp1).fiberProb (bitFiltration N) k ω = 0
  · unfold FinProbSpace.condExp; simp only [hF, ↓reduceIte]
  · rw [condExp_bitFiltration_coord p hp0 hp1 hk (fun b => bitReal b - p ⟨k, hk⟩) ω hF]
    unfold bitReal; simp; ring

lemma condExp_bitReal_sub_p_sq_le {N : ℕ} (p : Fin N → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {k : ℕ} (hk : k < N) (ω : Fin N → Bool) :
    (bernProdSpace p hp0 hp1).condExp (bitFiltration N) k
      (fun ω' => (bitReal (ω' ⟨k, hk⟩) - p ⟨k, hk⟩) ^ 2) ω ≤
      p ⟨k, hk⟩ * (1 - p ⟨k, hk⟩) := by
  by_cases hF : (bernProdSpace p hp0 hp1).fiberProb (bitFiltration N) k ω = 0
  · unfold FinProbSpace.condExp; simp only [hF, ↓reduceIte]
    exact mul_nonneg (hp0 _) (sub_nonneg.mpr (hp1 _))
  · rw [condExp_bitFiltration_coord p hp0 hp1 hk (fun b => (bitReal b - p ⟨k, hk⟩) ^ 2) ω hF]
    unfold bitReal; simp; nlinarith

/-! ### 2. Partial Expectations, Doob Exposure Polynomials, and Exact Increment Decomposition -/

/-- Exact partial-derivative expectation `E[∂_A Y] = ∑_{e ∈ H, A ⊆ e} w e * ∏_{i ∈ e \ A} p i`. -/
def partialExpect {N : ℕ} (p : Fin N → ℝ) (H : Finset (Finset (Fin N)))
    (w : Finset (Fin N) → ℝ) (A : Finset (Fin N)) : ℝ :=
  ∑ e ∈ H.filter (fun e => A ⊆ e), w e * ∏ i ∈ e \ A, p i

lemma partialExpect_empty {N : ℕ} (p : Fin N → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (H : Finset (Finset (Fin N))) (w : Finset (Fin N) → ℝ) :
    partialExpect p H w ∅ = (bernProdSpace p hp0 hp1).expect (hypergraphPoly H w) := by
  rw [bernProdSpace_expect_poly]
  unfold partialExpect
  have hFilt : H.filter (fun e => (∅ : Finset (Fin N)) ⊆ e) = H := by
    ext e; simp
  rw [hFilt]
  refine Finset.sum_congr rfl fun e _ => by simp

lemma partialExpect_nonneg {N : ℕ} {p : Fin N → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    {H : Finset (Finset (Fin N))} {w : Finset (Fin N) → ℝ}
    (hw : ∀ e ∈ H, 0 ≤ w e) (A : Finset (Fin N)) :
    0 ≤ partialExpect p H w A :=
  Finset.sum_nonneg fun e he =>
    mul_nonneg (hw e (Finset.mem_filter.mp he).1) (Finset.prod_nonneg fun i _ => hp0 i)

/-- Exact Doob exposure polynomial `E[Y | ℱ_k]` on `Fin N → Bool`. -/
def doobPoly {N : ℕ} (p : Fin N → ℝ) (H : Finset (Finset (Fin N)))
    (w : Finset (Fin N) → ℝ) (k : ℕ) (ω : Fin N → Bool) : ℝ :=
  ∑ e ∈ H, w e * (∏ i ∈ e.filter (fun i : Fin N => i.1 < k), bitReal (ω i)) *
                 (∏ i ∈ e.filter (fun i : Fin N => k ≤ i.1), p i)

lemma doobPoly_zero {N : ℕ} (p : Fin N → ℝ) (H : Finset (Finset (Fin N)))
    (w : Finset (Fin N) → ℝ) (ω : Fin N → Bool) :
    doobPoly p H w 0 ω = ∑ e ∈ H, w e * ∏ i ∈ e, p i := by
  unfold doobPoly
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : e.filter (fun i : Fin N => i.1 < 0) = ∅ := by ext i; simp
  have h2 : e.filter (fun i : Fin N => 0 ≤ i.1) = e := by ext i; simp
  rw [h1, h2, Finset.prod_empty, mul_one]

lemma doobPoly_full {N : ℕ} (p : Fin N → ℝ) (H : Finset (Finset (Fin N)))
    (w : Finset (Fin N) → ℝ) (ω : Fin N → Bool) :
    doobPoly p H w N ω = hypergraphPoly H w ω := by
  unfold doobPoly hypergraphPoly
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : e.filter (fun i : Fin N => i.1 < N) = e := by
    ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; exact i.2
  have h2 : e.filter (fun i : Fin N => N ≤ i.1) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
    intro _; exact i.2
  rw [h1, h2, Finset.prod_empty, mul_one]

lemma doobPoly_isMeasurable {N : ℕ} (p : Fin N → ℝ) (H : Finset (Finset (Fin N)))
    (w : Finset (Fin N) → ℝ) (k : ℕ) :
    FinProbSpace.IsMeasurable (bitFiltration N) k (doobPoly p H w k) := by
  intro ω₁ ω₂ hEq
  have hAgree := bitFiltration_hist_eq_iff.mp hEq
  unfold doobPoly
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 2
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [hAgree i (Finset.mem_filter.mp hi).2]

/-- Conditional derivative hypergraph `H_k` at coordinate `idx = ⟨k, hk⟩` (edges restricted to `< k`). -/
def condDerivH {N : ℕ} (H : Finset (Finset (Fin N))) (k : Fin N) : Finset (Finset (Fin N)) :=
  (H.filter (fun e => k ∈ e)).image (fun e => e.filter (fun i : Fin N => i.1 < k.1))

/-- Conditional derivative weights `w_k(f)` on `H_k`: sums `w(e) * ∏_{i ∈ e, i > k} p_i`. -/
def condDerivW {N : ℕ} (p : Fin N → ℝ) (H : Finset (Finset (Fin N)))
    (w : Finset (Fin N) → ℝ) (k : Fin N) (f : Finset (Fin N)) : ℝ :=
  ∑ e ∈ (H.filter (fun e => k ∈ e)).filter (fun e => e.filter (fun i : Fin N => i.1 < k.1) = f),
    w e * ∏ i ∈ e.filter (fun i : Fin N => k.1 < i.1), p i

lemma condDerivW_nonneg {N : ℕ} {p : Fin N → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    {H : Finset (Finset (Fin N))} {w : Finset (Fin N) → ℝ} (hw : ∀ e ∈ H, 0 ≤ w e)
    (k : Fin N) (f : Finset (Fin N)) :
    0 ≤ condDerivW p H w k f :=
  Finset.sum_nonneg fun e he =>
    mul_nonneg (hw e (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)
      (Finset.prod_nonneg fun i _ => hp0 i)

lemma condDerivH_deg {N d : ℕ} {H : Finset (Finset (Fin N))}
    (hDeg : ∀ e ∈ H, e.card ≤ d + 1) (k : Fin N) :
    ∀ f ∈ condDerivH H k, f.card ≤ d := by
  intro f hf
  rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩
  have heF := Finset.mem_filter.mp he
  have hSub : e.filter (fun i : Fin N => i.1 < k.1) ⊆ e.erase k := by
    intro i hi
    have hiF := Finset.mem_filter.mp hi
    refine Finset.mem_erase.mpr ⟨?_, hiF.1⟩
    intro hEq; subst hEq; exact Nat.lt_irrefl _ hiF.2
  have hCard : (e.erase k).card = e.card - 1 := Finset.card_erase_of_mem heF.2
  have heDeg := hDeg e heF.1
  calc (e.filter (fun i : Fin N => i.1 < k.1)).card
      ≤ (e.erase k).card := Finset.card_le_card hSub
    _ = e.card - 1 := hCard
    _ ≤ d := by omega

lemma condDerivPoly_isMeasurable {N : ℕ} (p : Fin N → ℝ) (H : Finset (Finset (Fin N)))
    (w : Finset (Fin N) → ℝ) (k : Fin N) :
    FinProbSpace.IsMeasurable (bitFiltration N) k.1
      (hypergraphPoly (condDerivH H k) (condDerivW p H w k)) := by
  intro ω₁ ω₂ hEq
  have hAgree := bitFiltration_hist_eq_iff.mp hEq
  unfold hypergraphPoly
  refine Finset.sum_congr rfl fun f hf => ?_
  rcases Finset.mem_image.mp hf with ⟨e, _, rfl⟩
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [hAgree i (Finset.mem_filter.mp hi).2]

/-- Exact sum expansion of `hypergraphPoly (condDerivH H k) (condDerivW p H w k)`. -/
lemma hypergraphPoly_condDeriv_eq {N : ℕ} (p : Fin N → ℝ) (H : Finset (Finset (Fin N)))
    (w : Finset (Fin N) → ℝ) (k : Fin N) (ω : Fin N → Bool) :
    hypergraphPoly (condDerivH H k) (condDerivW p H w k) ω =
      ∑ e ∈ H.filter (fun e => k ∈ e),
        w e * (∏ i ∈ e.filter (fun i : Fin N => i.1 < k.1), bitReal (ω i)) *
              (∏ i ∈ e.filter (fun i : Fin N => k.1 < i.1), p i) := by
  unfold hypergraphPoly condDerivW
  set Hk := H.filter (fun e => k ∈ e)
  have hPart : Hk = (condDerivH H k).biUnion (fun f => Hk.filter (fun e => e.filter (fun i : Fin N => i.1 < k.1) = f)) := by
    ext e
    simp only [Hk, Finset.mem_biUnion, Finset.mem_filter, condDerivH, Finset.mem_image]
    constructor
    · intro he; exact ⟨e.filter (fun i : Fin N => i.1 < k.1), ⟨e, he, rfl⟩, he, rfl⟩
    · rintro ⟨_, _, he, _⟩; exact he
  have hDisj : (condDerivH H k : Set (Finset (Fin N))).PairwiseDisjoint
      (fun f => Hk.filter (fun e => e.filter (fun i : Fin N => i.1 < k.1) = f)) := by
    intro f₁ _ f₂ _ hne; show Disjoint _ _; rw [Finset.disjoint_left]
    intro e h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  conv_rhs => rw [hPart]; rw [Finset.sum_biUnion hDisj]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [(Finset.mem_filter.mp he).2]; ring

/-- **Exact One-Step Doob Increment Identity**:
    `doobPoly (k + 1) ω - doobPoly k ω = (bitReal (ω k) - p k) * Y_k(ω)`. -/
theorem doobPoly_succ_sub {N : ℕ} (p : Fin N → ℝ) (H : Finset (Finset (Fin N)))
    (w : Finset (Fin N) → ℝ) {k : ℕ} (hk : k < N) (ω : Fin N → Bool) :
    doobPoly p H w (k + 1) ω - doobPoly p H w k ω =
      (bitReal (ω ⟨k, hk⟩) - p ⟨k, hk⟩) *
        hypergraphPoly (condDerivH H ⟨k, hk⟩) (condDerivW p H w ⟨k, hk⟩) ω := by
  set idx : Fin N := ⟨k, hk⟩
  rw [hypergraphPoly_condDeriv_eq, Finset.mul_sum]
  unfold doobPoly
  rw [← Finset.sum_sub_distrib]
  have hSplit :
      ∑ e ∈ H,
        (w e * (∏ i ∈ e.filter (fun i : Fin N => i.1 < k + 1), bitReal (ω i)) *
               (∏ i ∈ e.filter (fun i : Fin N => k + 1 ≤ i.1), p i) -
         w e * (∏ i ∈ e.filter (fun i : Fin N => i.1 < k), bitReal (ω i)) *
               (∏ i ∈ e.filter (fun i : Fin N => k ≤ i.1), p i)) =
      ∑ e ∈ H.filter (fun e => idx ∈ e),
        (w e * (∏ i ∈ e.filter (fun i : Fin N => i.1 < k + 1), bitReal (ω i)) *
               (∏ i ∈ e.filter (fun i : Fin N => k + 1 ≤ i.1), p i) -
         w e * (∏ i ∈ e.filter (fun i : Fin N => i.1 < k), bitReal (ω i)) *
               (∏ i ∈ e.filter (fun i : Fin N => k ≤ i.1), p i)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro e he hNot
    have hNotMem : idx ∉ e := fun h => hNot (Finset.mem_filter.mpr ⟨he, h⟩)
    have hf1 : e.filter (fun i : Fin N => i.1 < k + 1) = e.filter (fun i : Fin N => i.1 < k) := by
      ext i; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, hlt⟩
        refine ⟨hi, ?_⟩
        have hne : i.1 ≠ k := fun h => hNotMem (by convert hi; exact Fin.ext h.symm)
        omega
      · rintro ⟨hi, hlt⟩; exact ⟨hi, by omega⟩
    have hf2 : e.filter (fun i : Fin N => k + 1 ≤ i.1) = e.filter (fun i : Fin N => k ≤ i.1) := by
      ext i; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, hge⟩; exact ⟨hi, by omega⟩
      · rintro ⟨hi, hge⟩
        refine ⟨hi, ?_⟩
        have hne : i.1 ≠ k := fun h => hNotMem (by convert hi; exact Fin.ext h.symm)
        omega
    rw [hf1, hf2, sub_self]
  rw [hSplit]
  refine Finset.sum_congr rfl fun e he => ?_
  have hMem : idx ∈ e := (Finset.mem_filter.mp he).2
  have hf1 : e.filter (fun i : Fin N => i.1 < k + 1) =
      insert idx (e.filter (fun i : Fin N => i.1 < k)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hi, hlt⟩
      by_cases hik : i.1 = k
      · left; exact Fin.ext hik
      · right; exact ⟨hi, by omega⟩
    · rintro (rfl | ⟨hi, hlt⟩)
      · exact ⟨hMem, Nat.lt_succ_self k⟩
      · exact ⟨hi, by omega⟩
  have hf2 : e.filter (fun i : Fin N => k ≤ i.1) =
      insert idx (e.filter (fun i : Fin N => k + 1 ≤ i.1)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hi, hge⟩
      by_cases hik : i.1 = k
      · left; exact Fin.ext hik
      · right; exact ⟨hi, by omega⟩
    · rintro (rfl | ⟨hi, hge⟩)
      · exact ⟨hMem, le_rfl⟩
      · exact ⟨hi, by omega⟩
  have hf3 : e.filter (fun i : Fin N => k + 1 ≤ i.1) = e.filter (fun i : Fin N => idx.1 < i.1) := by
    ext i; simp only [Finset.mem_filter, idx]; constructor <;> rintro ⟨hi, h⟩ <;> exact ⟨hi, by omega⟩
  have hNot1 : idx ∉ e.filter (fun i : Fin N => i.1 < k) := by simp [idx]
  have hNot2 : idx ∉ e.filter (fun i : Fin N => k + 1 ≤ i.1) := by simp [idx]
  rw [hf1, hf2, Finset.prod_insert hNot1, Finset.prod_insert hNot2, hf3]
  ring

/-- **Exact Partial Expectation Identity for `Y_k`**:
    If every element of `A` has index `< k`, `E[∂_A Y_k] = E[∂_{insert k A} Y]`;
    otherwise `E[∂_A Y_k] = 0`! -/
theorem partialExpect_condDeriv_eq {N : ℕ} (p : Fin N → ℝ) (H : Finset (Finset (Fin N)))
    (w : Finset (Fin N) → ℝ) (k : Fin N) (A : Finset (Fin N)) :
    partialExpect p (condDerivH H k) (condDerivW p H w k) A =
      if ∀ i ∈ A, i.1 < k.1 then partialExpect p H w (insert k A) else 0 := by
  split_ifs with hA
  · unfold partialExpect condDerivW
    set HkA := H.filter (fun e => insert k A ⊆ e)
    set FkA := (condDerivH H k).filter (fun f => A ⊆ f)
    have hPart : HkA = FkA.biUnion (fun f =>
        (H.filter (fun e => k ∈ e)).filter (fun e => e.filter (fun i : Fin N => i.1 < k.1) = f)) := by
      ext e
      simp only [HkA, FkA, Finset.mem_biUnion, Finset.mem_filter, condDerivH, Finset.mem_image]
      constructor
      · intro ⟨he, hIns⟩
        have hkE : k ∈ e := hIns (Finset.mem_insert_self k A)
        have hSubF : A ⊆ e.filter (fun i : Fin N => i.1 < k.1) := fun i hi =>
          Finset.mem_filter.mpr ⟨hIns (Finset.mem_insert_of_mem hi), hA i hi⟩
        exact ⟨e.filter (fun i : Fin N => i.1 < k.1), ⟨⟨e, ⟨he, hkE⟩, rfl⟩, hSubF⟩, ⟨he, hkE⟩, rfl⟩
      · rintro ⟨f, ⟨_, hAf⟩, ⟨he, hkE⟩, rfl⟩
        refine ⟨he, Finset.insert_subset_iff.mpr ⟨hkE, fun i hi => (Finset.mem_filter.mp (hAf hi)).1⟩⟩
    have hDisj : (FkA : Set (Finset (Fin N))).PairwiseDisjoint
        (fun f => (H.filter (fun e => k ∈ e)).filter (fun e => e.filter (fun i : Fin N => i.1 < k.1) = f)) := by
      intro f₁ _ f₂ _ hne; show Disjoint _ _; rw [Finset.disjoint_left]
      intro e h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    conv_rhs => rw [hPart]; rw [Finset.sum_biUnion hDisj]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← (Finset.mem_filter.mp he).2, mul_assoc]
    congr 1
    have hDisjE : Disjoint (e.filter (fun i : Fin N => k.1 < i.1))
        ((e.filter (fun i : Fin N => i.1 < k.1)) \ A) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2
      omega
    rw [← Finset.prod_union hDisjE]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro (⟨hi, hgt⟩ | ⟨⟨hi, hlt⟩, hiA⟩)
      · refine ⟨hi, ?_⟩
        rintro (rfl | hiA')
        · exact Nat.lt_irrefl _ hgt
        · have := hA i hiA'; omega
      · refine ⟨hi, ?_⟩
        rintro (rfl | hiA')
        · exact Nat.lt_irrefl _ hlt
        · exact hiA hiA'
    · rintro ⟨hi, hNotIns⟩
      have hne : i ≠ k := fun h => hNotIns (Or.inl h)
      have hNotA : i ∉ A := fun h => hNotIns (Or.inr h)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact Or.inr ⟨⟨hi, hlt⟩, hNotA⟩
      · exact Or.inl ⟨hi, hgt⟩
  · unfold partialExpect
    have hEmpty : (condDerivH H k).filter (fun f => A ⊆ f) = ∅ := by
      ext f
      simp only [Finset.mem_filter, condDerivH, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨e, _, rfl⟩ hSub
      apply hA
      intro i hi
      exact (Finset.mem_filter.mp (hSub hi)).2
    rw [hEmpty, Finset.sum_empty]

/-- Variance-sum hypergraph `H_S = ⋃_k condDerivH H k` of degree `≤ d - 1`. -/
def varSumH {N : ℕ} (H : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) :=
  Finset.univ.biUnion (fun k : Fin N => condDerivH H k)

/-- Variance-sum weights `w_S(f) = ∑_k p_k * condDerivW p H w k f`. -/
def varSumW {N : ℕ} (p : Fin N → ℝ) (H : Finset (Finset (Fin N)))
    (w : Finset (Fin N) → ℝ) (f : Finset (Fin N)) : ℝ :=
  ∑ k : Fin N, p k * condDerivW p H w k f

lemma varSumW_nonneg {N : ℕ} {p : Fin N → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    {H : Finset (Finset (Fin N))} {w : Finset (Fin N) → ℝ} (hw : ∀ e ∈ H, 0 ≤ w e)
    (f : Finset (Fin N)) : 0 ≤ varSumW p H w f :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hp0 k) (condDerivW_nonneg hp0 hw k f)

lemma varSumH_deg {N d : ℕ} {H : Finset (Finset (Fin N))}
    (hDeg : ∀ e ∈ H, e.card ≤ d + 1) :
    ∀ f ∈ varSumH H, f.card ≤ d := by
  intro f hf
  rcases Finset.mem_biUnion.mp hf with ⟨k, _, hfk⟩
  exact condDerivH_deg hDeg k f hfk

lemma hypergraphPoly_varSum_eq {N : ℕ} (p : Fin N → ℝ) (H : Finset (Finset (Fin N)))
    (w : Finset (Fin N) → ℝ) (ω : Fin N → Bool) :
    hypergraphPoly (varSumH H) (varSumW p H w) ω =
      ∑ k : Fin N, p k * hypergraphPoly (condDerivH H k) (condDerivW p H w k) ω := by
  unfold hypergraphPoly varSumW
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  simp_rw [mul_assoc]
  have hSub : condDerivH H k ⊆ varSumH H :=
    Finset.subset_biUnion_of_mem (fun j : Fin N => condDerivH H j) (Finset.mem_univ k)
  symm
  refine Finset.sum_subset hSub ?_
  intro f _ hfNot
  have hZero : condDerivW p H w k f = 0 := by
    unfold condDerivW
    refine Finset.sum_eq_zero fun e he => ?_
    exfalso
    have heF := Finset.mem_filter.mp he
    exact hfNot (Finset.mem_image.mpr ⟨e, heF.1, heF.2⟩)
  rw [hZero]; ring

/-- Exact partial expectation bound for `varSumH / varSumW`:
    `E[∂_A S] ≤ (d + 1) * E[∂_A Y]` for EVERY subset `A` (including `A = ∅`)! -/
theorem partialExpect_varSum_le {N d : ℕ} {p : Fin N → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    {H : Finset (Finset (Fin N))} {w : Finset (Fin N) → ℝ}
    (hw : ∀ e ∈ H, 0 ≤ w e) (hDeg : ∀ e ∈ H, e.card ≤ d + 1)
    (A : Finset (Fin N)) :
    partialExpect p (varSumH H) (varSumW p H w) A ≤
      ((d + 1 : ℕ) : ℝ) * partialExpect p H w A := by
  have hExpand : partialExpect p (varSumH H) (varSumW p H w) A =
      ∑ k : Fin N, p k * partialExpect p (condDerivH H k) (condDerivW p H w k) A := by
    unfold partialExpect varSumW
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    simp_rw [mul_assoc]
    have hSub : (condDerivH H k).filter (fun f => A ⊆ f) ⊆ (varSumH H).filter (fun f => A ⊆ f) :=
      Finset.filter_subset_filter _
        (Finset.subset_biUnion_of_mem (fun j : Fin N => condDerivH H j) (Finset.mem_univ k))
    symm
    refine Finset.sum_subset hSub ?_
    intro f hf hfNot
    have hfA : A ⊆ f := (Finset.mem_filter.mp hf).2
    have hNotC : f ∉ condDerivH H k := fun h => hfNot (Finset.mem_filter.mpr ⟨h, hfA⟩)
    have hZero : condDerivW p H w k f = 0 := by
      unfold condDerivW
      refine Finset.sum_eq_zero fun e he => ?_
      exfalso; have heF := Finset.mem_filter.mp he
      exact hNotC (Finset.mem_image.mpr ⟨e, heF.1, heF.2⟩)
    rw [hZero]; ring
  rw [hExpand]
  simp_rw [partialExpect_condDeriv_eq]
  have hLeSum :
      ∑ k : Fin N, p k * (if ∀ i ∈ A, i.1 < k.1 then partialExpect p H w (insert k A) else 0) ≤
      ∑ k : Fin N, ∑ e ∈ H.filter (fun e => A ⊆ e),
        if k ∈ e \ A then w e * ∏ i ∈ e \ A, p i else 0 := by
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hA
    · have hkNotA : k ∉ A := fun hkA => Nat.lt_irrefl k.1 (hA k hkA)
      unfold partialExpect
      rw [Finset.mul_sum]
      have hEq1 :
          ∑ e ∈ H.filter (fun e => A ⊆ e), (if k ∈ e \ A then w e * ∏ i ∈ e \ A, p i else 0) =
          ∑ e ∈ H.filter (fun e => insert k A ⊆ e), p k * (w e * ∏ i ∈ e \ insert k A, p i) := by
        symm
        have hFiltEq : (H.filter (fun e => A ⊆ e)).filter (fun e => k ∈ e \ A) =
            H.filter (fun e => insert k A ⊆ e) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.insert_subset_iff]
          tauto
        rw [← Finset.sum_filter, hFiltEq]
        refine Finset.sum_congr rfl fun e he => ?_
        have hkE : k ∈ e := (Finset.mem_filter.mp he).2 (Finset.mem_insert_self k A)
        have hSdiff : e \ A = insert k (e \ insert k A) := by
          ext i; simp only [Finset.mem_sdiff, Finset.mem_insert]
          by_cases hik : i = k
          · subst hik; simp [hkE, hkNotA]
          · simp [hik]
        have hNotIn : k ∉ e \ insert k A := by simp
        rw [hSdiff, Finset.prod_insert hNotIn]; ring
      rw [hEq1]
    · rw [mul_zero]
      exact Finset.sum_nonneg fun e he => by
        split_ifs
        · exact mul_nonneg (hw e (Finset.mem_filter.mp he).1) (Finset.prod_nonneg fun i _ => hp0 i)
        · exact le_rfl
  calc ∑ k : Fin N, p k * (if ∀ i ∈ A, i.1 < k.1 then partialExpect p H w (insert k A) else 0)
      ≤ ∑ k : Fin N, ∑ e ∈ H.filter (fun e => A ⊆ e),
          if k ∈ e \ A then w e * ∏ i ∈ e \ A, p i else 0 := hLeSum
    _ = ∑ e ∈ H.filter (fun e => A ⊆ e), ((e \ A).card : ℝ) * (w e * ∏ i ∈ e \ A, p i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter]
        have hEqF : Finset.univ.filter (fun k : Fin N => k ∈ e \ A) = e \ A := by ext k; simp
        rw [hEqF, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ H.filter (fun e => A ⊆ e), ((d + 1 : ℕ) : ℝ) * (w e * ∏ i ∈ e \ A, p i) := by
        refine Finset.sum_le_sum fun e he => ?_
        have hCard : ((e \ A).card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset)
            (hDeg e (Finset.mem_filter.mp he).1)
        exact mul_le_mul_of_nonneg_right hCard
          (mul_nonneg (hw e (Finset.mem_filter.mp he).1) (Finset.prod_nonneg fun i _ => hp0 i))
    _ = ((d + 1 : ℕ) : ℝ) * partialExpect p H w A := (Finset.mul_sum _ _ _).symm

/-! ### 3. Kim–Vu Constants and Main Theorem (Lemma 8.3) -/

/-- Exact recursive Kim–Vu constant `C_0 = 0`, `C_{d+1} = 2 √(d+1) (1 + C_d)`. -/
noncomputable def kvConst : ℕ → ℝ
  | 0 => 0
  | d + 1 => 2 * Real.sqrt ((d + 1 : ℕ) : ℝ) * (1 + kvConst d)

lemma kvConst_nonneg (d : ℕ) : 0 ≤ kvConst d := by
  induction d with
  | zero => simp [kvConst]
  | succ d ih => unfold kvConst; positivity

/-- Comparison with the standard manuscript constant: `kvConst d ≤ 8^d * √(d!)` for all `d`. -/
theorem kvConst_le_eight_pow_mul_sqrt_fact (d : ℕ) :
    kvConst d ≤ 8 ^ d * Real.sqrt ((Nat.factorial d : ℕ) : ℝ) := by
  induction d with
  | zero => simp [kvConst]
  | succ d ih =>
    unfold kvConst
    have hFact : Real.sqrt (((Nat.factorial (d + 1) : ℕ) : ℝ)) =
        Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.sqrt ((Nat.factorial d : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
    rw [hFact, pow_succ]
    have h1 : 1 ≤ 8 ^ d * Real.sqrt ((Nat.factorial d : ℕ) : ℝ) := by
      have h8 : (1 : ℝ) ≤ 8 ^ d := one_le_pow₀ (by norm_num)
      have hf : (1 : ℝ) ≤ Real.sqrt ((Nat.factorial d : ℕ) : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.factorial_pos d)
      nlinarith
    have hSqNN : 0 ≤ Real.sqrt ((d + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
    have hSum : 1 + kvConst d ≤ 2 * (8 ^ d * Real.sqrt ((Nat.factorial d : ℕ) : ℝ)) := by linarith
    calc 2 * Real.sqrt ((d + 1 : ℕ) : ℝ) * (1 + kvConst d)
        ≤ 2 * Real.sqrt ((d + 1 : ℕ) : ℝ) * (2 * (8 ^ d * Real.sqrt ((Nat.factorial d : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hSum (by positivity)
      _ = 4 * (8 ^ d * (Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.sqrt ((Nat.factorial d : ℕ) : ℝ))) := by ring
      _ ≤ 8 * (8 ^ d * (Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.sqrt ((Nat.factorial d : ℕ) : ℝ))) := by
          have : 0 ≤ 8 ^ d * (Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.sqrt ((Nat.factorial d : ℕ) : ℝ)) := by
            positivity
          linarith
      _ = 8 ^ d * 8 * (Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.sqrt ((Nat.factorial d : ℕ) : ℝ)) := by ring

/-- When `E' = 0` (`∀ A ≠ ∅, E[∂_A Y] ≤ 0`), every nonempty edge with positive weight vanishes on
    all positive-probability configurations, so `Y = E[Y]` almost surely! -/
lemma probOf_ne_expect_eq_zero_of_E'_zero {N : ℕ} (p : Fin N → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (H : Finset (Finset (Fin N))) (w : Finset (Fin N) → ℝ)
    (hw : ∀ e ∈ H, 0 ≤ w e)
    (hE'0 : ∀ A : Finset (Fin N), A.Nonempty → partialExpect p H w A ≤ 0) :
    (bernProdSpace p hp0 hp1).probOf
      (fun ω => hypergraphPoly H w ω ≠ (bernProdSpace p hp0 hp1).expect (hypergraphPoly H w)) = 0 := by
  let μ := bernProdSpace p hp0 hp1
  have hZeroTerm : ∀ e ∈ H, e.Nonempty →
      w e * ∏ i ∈ e, p i = 0 ∧ ∀ ω, μ.prob ω > 0 → w e * ∏ i ∈ e, bitReal (ω i) = 0 := by
    intro e he hNe
    rcases hNe with ⟨k, hk⟩
    have hPE0 : partialExpect p H w {k} = 0 :=
      le_antisymm (hE'0 {k} ⟨k, Finset.mem_singleton_self k⟩) (partialExpect_nonneg hp0 hw {k})
    have hMemF : e ∈ H.filter (fun e' => {k} ⊆ e') :=
      Finset.mem_filter.mpr ⟨he, Finset.singleton_subset_iff.mpr hk⟩
    have hTerm0 : w e * ∏ i ∈ e \ {k}, p i = 0 := by
      have hLe : w e * ∏ i ∈ e \ {k}, p i ≤ partialExpect p H w {k} :=
        Finset.single_le_sum (f := fun e' => w e' * ∏ i ∈ e' \ {k}, p i)
          (fun e' he' => mul_nonneg (hw e' (Finset.mem_filter.mp he').1)
            (Finset.prod_nonneg fun i _ => hp0 i)) hMemF
      have hNN : 0 ≤ w e * ∏ i ∈ e \ {k}, p i :=
        mul_nonneg (hw e he) (Finset.prod_nonneg fun i _ => hp0 i)
      linarith
    have hProdEq : w e * ∏ i ∈ e, p i = p k * (w e * ∏ i ∈ e \ {k}, p i) := by
      have hIns : e = insert k (e \ {k}) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        by_cases hik : i = k <;> simp [hik, hk]
      have hNot : k ∉ e \ {k} := by simp
      have hP : ∏ i ∈ e, p i = p k * ∏ i ∈ e \ {k}, p i := by
        conv_lhs => rw [hIns]
        exact Finset.prod_insert hNot
      rw [hP]; ring
    refine ⟨by rw [hProdEq, hTerm0, mul_zero], fun ω hProb => ?_⟩
    by_cases hAllTrue : ∀ i ∈ e, ω i = true
    · have hpPos : ∀ i ∈ e, 0 < p i := by
        intro i hi
        by_contra hNotPos
        have hpi0 : p i = 0 := le_antisymm (not_lt.mp hNotPos) (hp0 i)
        have hW0 : μ.prob ω = 0 := by
          show bernWeight p ω = 0
          unfold bernWeight
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [hAllTrue i hi, hpi0]
        linarith
      have hProdPos : 0 < ∏ i ∈ e \ {k}, p i :=
        Finset.prod_pos fun i hi => hpPos i (Finset.mem_sdiff.mp hi).1
      have hw0 : w e = 0 := (mul_eq_zero.mp hTerm0).resolve_right hProdPos.ne'
      rw [hw0, zero_mul]
    · push Not at hAllTrue
      rcases hAllTrue with ⟨i, hi, hiFalse⟩
      have hB0 : bitReal (ω i) = 0 := by
        have : ω i = false := Bool.eq_false_iff.mpr hiFalse
        simp [this, bitReal]
      have hP0 : ∏ j ∈ e, bitReal (ω j) = 0 := Finset.prod_eq_zero hi hB0
      rw [hP0, mul_zero]
  unfold FinProbSpace.probOf
  refine Finset.sum_eq_zero fun ω _ => ?_
  split_ifs with hNe
  · by_contra hPos
    have hGt : 0 < μ.prob ω := lt_of_le_of_ne (μ.prob_nonneg ω) (Ne.symm hPos)
    apply hNe
    rw [bernProdSpace_expect_poly]
    unfold hypergraphPoly
    refine Finset.sum_congr rfl fun e he => ?_
    by_cases hEmpty : e = ∅
    · subst hEmpty; simp
    · have hZ := hZeroTerm e he (Finset.nonempty_iff_ne_empty.mpr hEmpty)
      rw [hZ.1, hZ.2 ω hGt]
  · rfl

/-- **Lemma 8.4 (Kim–Vu 2000, Theorem 1.1 — Multivariate Polynomial Concentration)**:
    For every nonnegative multilinear hypergraph polynomial `Y(ω) = ∑_{e ∈ H} w e ∏_{i ∈ e} x_i`
    of degree `≤ d` in `N` independent `Bernoulli(p_i)` random variables, if `0 ≤ E' ≤ E`,
    `1 ≤ λ`, `E[Y] ≤ E`, and `E[∂_A Y] ≤ E'` for every nonempty `A`, then
    ```
      P(|Y - E[Y]| > kvConst d * √(E * E') * λ^d) ≤ 2 * (N + 2)^d * exp(-λ).
    ``` -/
theorem kim_vu_concentration {N : ℕ} (p : Fin N → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (d : ℕ) (H : Finset (Finset (Fin N))) (w : Finset (Fin N) → ℝ)
    (hw : ∀ e ∈ H, 0 ≤ w e) (hDeg : ∀ e ∈ H, e.card ≤ d)
    {E E' lam : ℝ} (hE'0 : 0 ≤ E') (hE'E : E' ≤ E) (hLam : 1 ≤ lam)
    (hE0 : partialExpect p H w ∅ ≤ E)
    (hE' : ∀ A : Finset (Fin N), A.Nonempty → partialExpect p H w A ≤ E') :
    let μ := bernProdSpace p hp0 hp1
    μ.probOf (fun ω =>
        kvConst d * Real.sqrt (E * E') * lam ^ d <
          |hypergraphPoly H w ω - μ.expect (hypergraphPoly H w)|) ≤
      2 * ((N + 2 : ℝ) ^ d) * Real.exp (-lam) := by
  induction d generalizing H w E E' with
  | zero =>
    intro μ
    have hConst : ∀ ω, hypergraphPoly H w ω = μ.expect (hypergraphPoly H w) := by
      intro ω
      rw [bernProdSpace_expect_poly]
      unfold hypergraphPoly
      refine Finset.sum_congr rfl fun e he => ?_
      have hEmp : e = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hDeg e he))
      subst hEmp; simp
    have hZero : μ.probOf (fun ω => kvConst 0 * Real.sqrt (E * E') * lam ^ 0 <
        |hypergraphPoly H w ω - μ.expect (hypergraphPoly H w)|) = 0 := by
      unfold FinProbSpace.probOf
      refine Finset.sum_eq_zero fun ω _ => ?_
      split_ifs with hLt
      · exfalso
        dsimp only at hLt
        rw [hConst ω, sub_self, abs_zero] at hLt
        simp [kvConst] at hLt
      · rfl
    rw [hZero]; positivity
  | succ d ih =>
    intro μ
    -- Degenerate case `E' = 0`: `Y = E[Y]` almost surely!
    by_cases hE'Zero : E' = 0
    · subst hE'Zero
      have hSub : μ.probOf (fun ω =>
          kvConst (d + 1) * Real.sqrt (E * 0) * lam ^ (d + 1) <
            |hypergraphPoly H w ω - μ.expect (hypergraphPoly H w)|) ≤
          μ.probOf (fun ω => hypergraphPoly H w ω ≠ μ.expect (hypergraphPoly H w)) := by
        apply μ.probOf_mono
        intro ω hLt hEq
        rw [hEq, sub_self, abs_zero, mul_zero, Real.sqrt_zero, mul_zero, zero_mul] at hLt
        exact lt_irrefl 0 hLt
      rw [probOf_ne_expect_eq_zero_of_E'_zero p hp0 hp1 H w hw hE'] at hSub
      exact le_trans hSub (by positivity)
    -- Main case: `0 < E' ≤ E`
    have hE'pos : 0 < E' := lt_of_le_of_ne hE'0 (Ne.symm hE'Zero)
    have hEpos : 0 < E := lt_of_lt_of_le hE'pos hE'E
    have hLamPos : 0 < lam := by linarith
    have hdPos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    set Cprev : ℝ := kvConst d
    have hCprevNN : 0 ≤ Cprev := kvConst_nonneg d
    set B : ℝ := (1 + Cprev) * E' * lam ^ d
    set S_max : ℝ := ((d + 1 : ℕ) : ℝ) * (1 + Cprev) * E * lam ^ d
    set ν : ℝ := B * S_max
    set a : ℝ := kvConst (d + 1) * Real.sqrt (E * E') * lam ^ (d + 1)
    have hBpos : 0 < B := by positivity
    have hSmaxPos : 0 < S_max := by positivity
    have hνpos : 0 < ν := mul_pos hBpos hSmaxPos
    have haPos : 0 < a := by
      dsimp only [a]; unfold kvConst
      have : 0 < Real.sqrt (E * E') := Real.sqrt_pos.mpr (mul_pos hEpos hE'pos)
      have : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hdPos
      positivity
    -- Define conditional-derivative polynomials `Yk` and variance-sum polynomial `S`
    let Yk : Fin N → (Fin N → Bool) → ℝ := fun k =>
      hypergraphPoly (condDerivH H k) (condDerivW p H w k)
    let S : (Fin N → Bool) → ℝ := hypergraphPoly (varSumH H) (varSumW p H w)
    -- 1. Induction hypothesis for each `Yk k` (`k : Fin N`)
    have hTailYk : ∀ k : Fin N,
        μ.probOf (fun ω => B < Yk k ω) ≤ 2 * ((N + 2 : ℝ) ^ d) * Real.exp (-lam) := by
      intro k
      have hIH := ih (condDerivH H k) (condDerivW p H w k)
        (fun f _ => condDerivW_nonneg hp0 hw k f)
        (condDerivH_deg hDeg k)
        (E := E') (E' := E') hE'0 le_rfl
        (by
          rw [partialExpect_condDeriv_eq]
          simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte]
          exact hE' (insert k ∅) ⟨k, Finset.mem_insert_self k ∅⟩)
        (by
          intro A _
          rw [partialExpect_condDeriv_eq]
          split_ifs
          · exact hE' (insert k A) ⟨k, Finset.mem_insert_self k A⟩
          · exact hE'0)
      refine le_trans (μ.probOf_mono ?_) hIH
      intro ω hGt
      have hExpLe : μ.expect (Yk k) ≤ E' := by
        rw [← partialExpect_empty p hp0 hp1, partialExpect_condDeriv_eq]
        simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte]
        exact hE' (insert k ∅) ⟨k, Finset.mem_insert_self k ∅⟩
      have hSqrt : Real.sqrt (E' * E') = E' := Real.sqrt_mul_self hE'0
      have hLam1 : 1 ≤ lam ^ d := one_le_pow₀ hLam
      have hLeAbs : Yk k ω - μ.expect (Yk k) ≤ |Yk k ω - μ.expect (Yk k)| := le_abs_self _
      have hBge : E' + Cprev * Real.sqrt (E' * E') * lam ^ d ≤ B := by
        rw [hSqrt]; dsimp only [B, Cprev]; nlinarith [hE'pos, hLam1]
      linarith
    -- 2. Induction hypothesis for `S`
    have hTailS : μ.probOf (fun ω => S_max < S ω) ≤ 2 * ((N + 2 : ℝ) ^ d) * Real.exp (-lam) := by
      have hIH := ih (varSumH H) (varSumW p H w)
        (fun f _ => varSumW_nonneg hp0 hw f)
        (varSumH_deg hDeg)
        (E := ((d + 1 : ℕ) : ℝ) * E) (E' := ((d + 1 : ℕ) : ℝ) * E')
        (by positivity) (mul_le_mul_of_nonneg_left hE'E hdPos.le)
        (le_trans (partialExpect_varSum_le hp0 hw hDeg ∅) (mul_le_mul_of_nonneg_left hE0 hdPos.le))
        (fun A hA => le_trans (partialExpect_varSum_le hp0 hw hDeg A)
          (mul_le_mul_of_nonneg_left (hE' A hA) hdPos.le))
      refine le_trans (μ.probOf_mono ?_) hIH
      intro ω hGt
      have hExpLe : μ.expect S ≤ ((d + 1 : ℕ) : ℝ) * E := by
        rw [← partialExpect_empty p hp0 hp1]
        exact le_trans (partialExpect_varSum_le hp0 hw hDeg ∅)
          (mul_le_mul_of_nonneg_left hE0 hdPos.le)
      have hSqrtLe : Real.sqrt (((d + 1 : ℕ) : ℝ) * E * (((d + 1 : ℕ) : ℝ) * E')) ≤
          ((d + 1 : ℕ) : ℝ) * E := by
        have hEq : ((d + 1 : ℕ) : ℝ) * E * (((d + 1 : ℕ) : ℝ) * E') ≤
            (((d + 1 : ℕ) : ℝ) * E) ^ 2 := by nlinarith [hE'E, hEpos, hdPos]
        calc Real.sqrt (((d + 1 : ℕ) : ℝ) * E * (((d + 1 : ℕ) : ℝ) * E'))
            ≤ Real.sqrt ((((d + 1 : ℕ) : ℝ) * E) ^ 2) := Real.sqrt_le_sqrt hEq
          _ = ((d + 1 : ℕ) : ℝ) * E := Real.sqrt_sq (by positivity)
      have hLam1 : 1 ≤ lam ^ d := one_le_pow₀ hLam
      have hLeAbs : S ω - μ.expect S ≤ |S ω - μ.expect S| := le_abs_self _
      have hSge : ((d + 1 : ℕ) : ℝ) * E +
          Cprev * Real.sqrt (((d + 1 : ℕ) : ℝ) * E * (((d + 1 : ℕ) : ℝ) * E')) * lam ^ d ≤ S_max := by
        have h1 : Cprev * Real.sqrt (((d + 1 : ℕ) : ℝ) * E * (((d + 1 : ℕ) : ℝ) * E')) * lam ^ d ≤
            Cprev * (((d + 1 : ℕ) : ℝ) * E) * lam ^ d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrtLe hCprevNN) (by positivity)
        dsimp only [S_max, Cprev]; nlinarith [hLam1, mul_pos hdPos hEpos]
      linarith
    -- 3. Truncated Doob martingale `M_k` (for both `+M` and `-M`) using `freedman_supermartingale`
    let truncStep : ℕ → (Fin N → Bool) → ℝ := fun j ω =>
      if hj : j < N then
        if Yk ⟨j, hj⟩ ω ≤ B then
          (bitReal (ω ⟨j, hj⟩) - p ⟨j, hj⟩) * Yk ⟨j, hj⟩ ω
        else 0
      else 0
    let M : ℕ → (Fin N → Bool) → ℝ := fun k ω => ∑ j ∈ Finset.range k, truncStep j ω
    have hM0 : ∀ ω, M 0 ω = 0 := fun _ => by simp [M]
    have hM_step : ∀ j < N, ∀ ω, M (j + 1) ω - M j ω = truncStep j ω := by
      intro j _ ω; dsimp only [M]; rw [Finset.sum_range_succ]; ring
    have hM_adapt : ∀ k ≤ N, FinProbSpace.IsMeasurable (bitFiltration N) k (M k) := by
      intro k _ ω₁ ω₂ hEq
      dsimp only [M]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hAgree := bitFiltration_hist_eq_iff.mp hEq
      dsimp only [truncStep]
      by_cases hlt : j < N
      · simp only [hlt, ↓reduceDIte]
        have hHistJ : (bitFiltration N).hist j ω₁ = (bitFiltration N).hist j ω₂ :=
          bitFiltration_hist_eq_iff.mpr fun i hi => hAgree i (lt_trans hi hjk)
        have hYeq : Yk ⟨j, hlt⟩ ω₁ = Yk ⟨j, hlt⟩ ω₂ :=
          condDerivPoly_isMeasurable p H w ⟨j, hlt⟩ ω₁ ω₂ hHistJ
        have hBit : ω₁ ⟨j, hlt⟩ = ω₂ ⟨j, hlt⟩ := hAgree ⟨j, hlt⟩ hjk
        simp only [hYeq, hBit]
      · simp only [hlt, ↓reduceDIte]
    have hTrunc_abs : ∀ j < N, ∀ ω, |truncStep j ω| ≤ B := by
      intro j hj ω
      dsimp only [truncStep]
      simp only [hj, ↓reduceDIte]
      split_ifs with hY
      · have hYnn : 0 ≤ Yk ⟨j, hj⟩ ω := by
          dsimp only [Yk]; unfold hypergraphPoly
          exact Finset.sum_nonneg fun f _ => mul_nonneg (condDerivW_nonneg hp0 hw _ f)
            (Finset.prod_nonneg fun i _ => by unfold bitReal; split_ifs <;> norm_num)
        have hDiff : |bitReal (ω ⟨j, hj⟩) - p ⟨j, hj⟩| ≤ 1 := by
          unfold bitReal
          cases ω ⟨j, hj⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg (hp0 _)]
            exact hp1 _
          · simp only [↓reduceIte, abs_of_nonneg (sub_nonneg.mpr (hp1 _))]
            linarith [hp0 ⟨j, hj⟩]
        rw [abs_mul, abs_of_nonneg hYnn]
        calc |bitReal (ω ⟨j, hj⟩) - p ⟨j, hj⟩| * Yk ⟨j, hj⟩ ω
            ≤ 1 * B := mul_le_mul hDiff hY hYnn zero_le_one
          _ = B := one_mul B
      · rw [abs_zero]; exact hBpos.le
    have hTrunc_cond : ∀ j < N, ∀ ω, μ.condExp (bitFiltration N) j (truncStep j) ω = 0 := by
      intro j hj ω
      let coeff : (Fin N → Bool) → ℝ := fun ω' =>
        if Yk ⟨j, hj⟩ ω' ≤ B then Yk ⟨j, hj⟩ ω' else 0
      have hCoeffMeas : FinProbSpace.IsMeasurable (bitFiltration N) j coeff := by
        intro ω₁ ω₂ hEq
        have hYeq : Yk ⟨j, hj⟩ ω₁ = Yk ⟨j, hj⟩ ω₂ :=
          condDerivPoly_isMeasurable p H w ⟨j, hj⟩ ω₁ ω₂ hEq
        dsimp only [coeff]; rw [hYeq]
      have hEq : truncStep j = fun ω' => coeff ω' * (bitReal (ω' ⟨j, hj⟩) - p ⟨j, hj⟩) := by
        funext ω'; dsimp only [truncStep, coeff]; simp only [hj, ↓reduceDIte]; split_ifs <;> ring
      rw [hEq, μ.condExp_mul_of_measurable (bitFiltration N) j hCoeffMeas,
          condExp_bitReal_sub_p p hp0 hp1 hj ω, mul_zero]
    have hTrunc_var : ∀ (j : ℕ) (hj : j < N) (ω : Fin N → Bool),
        μ.condExp (bitFiltration N) j (fun ω' => (truncStep j ω') ^ 2) ω ≤
          B * (p ⟨j, hj⟩ * Yk ⟨j, hj⟩ ω) := by
      intro j hj ω
      let coeffSq : (Fin N → Bool) → ℝ := fun ω' =>
        if Yk ⟨j, hj⟩ ω' ≤ B then (Yk ⟨j, hj⟩ ω') ^ 2 else 0
      have hCoeffMeas : FinProbSpace.IsMeasurable (bitFiltration N) j coeffSq := by
        intro ω₁ ω₂ hEq
        have hYeq : Yk ⟨j, hj⟩ ω₁ = Yk ⟨j, hj⟩ ω₂ :=
          condDerivPoly_isMeasurable p H w ⟨j, hj⟩ ω₁ ω₂ hEq
        dsimp only [coeffSq]; rw [hYeq]
      have hEq : (fun ω' => (truncStep j ω') ^ 2) =
          fun ω' => coeffSq ω' * (bitReal (ω' ⟨j, hj⟩) - p ⟨j, hj⟩) ^ 2 := by
        funext ω'; dsimp only [truncStep, coeffSq]; simp only [hj, ↓reduceDIte]; split_ifs <;> ring
      rw [hEq, μ.condExp_mul_of_measurable (bitFiltration N) j hCoeffMeas]
      have hYnn : 0 ≤ Yk ⟨j, hj⟩ ω := by
        dsimp only [Yk]; unfold hypergraphPoly
        exact Finset.sum_nonneg fun f _ => mul_nonneg (condDerivW_nonneg hp0 hw _ f)
          (Finset.prod_nonneg fun i _ => by unfold bitReal; split_ifs <;> norm_num)
      have hCsqNN : 0 ≤ coeffSq ω := by dsimp only [coeffSq]; split_ifs <;> positivity
      calc coeffSq ω * μ.condExp (bitFiltration N) j
              (fun ω' => (bitReal (ω' ⟨j, hj⟩) - p ⟨j, hj⟩) ^ 2) ω
          ≤ coeffSq ω * (p ⟨j, hj⟩ * (1 - p ⟨j, hj⟩)) :=
            mul_le_mul_of_nonneg_left (condExp_bitReal_sub_p_sq_le p hp0 hp1 hj ω) hCsqNN
        _ ≤ coeffSq ω * p ⟨j, hj⟩ := by
            apply mul_le_mul_of_nonneg_left _ hCsqNN
            have := hp0 ⟨j, hj⟩; have := hp1 ⟨j, hj⟩; nlinarith
        _ ≤ (B * Yk ⟨j, hj⟩ ω) * p ⟨j, hj⟩ := by
            apply mul_le_mul_of_nonneg_right _ (hp0 ⟨j, hj⟩)
            dsimp only [coeffSq]; split_ifs with hY
            · nlinarith
            · exact mul_nonneg hBpos.le hYnn
        _ = B * (p ⟨j, hj⟩ * Yk ⟨j, hj⟩ ω) := by ring
    -- Exponent check: `a² / (2 * (ν + a * B / 3)) ≥ lam`!
    have hExpRate : lam ≤ a ^ 2 / (2 * (ν + a * B / 3)) := by
      have hDenPos : 0 < 2 * (ν + a * B / 3) := by positivity
      rw [le_div_iff₀ hDenPos]
      have hSqD : (Real.sqrt ((d + 1 : ℕ) : ℝ)) ^ 2 = ((d + 1 : ℕ) : ℝ) := Real.sq_sqrt hdPos.le
      have hSqEE : (Real.sqrt (E * E')) ^ 2 = E * E' := Real.sq_sqrt (mul_pos hEpos hE'pos).le
      have hA_sq : a ^ 2 =
          4 * ((d + 1 : ℕ) : ℝ) * (1 + Cprev) ^ 2 * (E * E') * lam ^ (2 * d + 2) := by
        dsimp only [a]; unfold kvConst
        have hPow : (lam ^ (d + 1)) ^ 2 = lam ^ (2 * d + 2) := by rw [← pow_mul]; congr 1; omega
        calc (2 * Real.sqrt ((d + 1 : ℕ) : ℝ) * (1 + Cprev) * Real.sqrt (E * E') * lam ^ (d + 1)) ^ 2
            = 4 * (Real.sqrt ((d + 1 : ℕ) : ℝ)) ^ 2 * (1 + Cprev) ^ 2 *
                (Real.sqrt (E * E')) ^ 2 * (lam ^ (d + 1)) ^ 2 := by ring
          _ = 4 * ((d + 1 : ℕ) : ℝ) * (1 + Cprev) ^ 2 * (E * E') * lam ^ (2 * d + 2) := by
                rw [hSqD, hSqEE, hPow]
      have hNuEq : ν = ((d + 1 : ℕ) : ℝ) * (1 + Cprev) ^ 2 * (E * E') * lam ^ (2 * d) := by
        dsimp only [ν, B, S_max]
        have hPow : lam ^ d * lam ^ d = lam ^ (2 * d) := by rw [← pow_add]; congr 1; omega
        calc (1 + Cprev) * E' * lam ^ d * (((d + 1 : ℕ) : ℝ) * (1 + Cprev) * E * lam ^ d)
            = ((d + 1 : ℕ) : ℝ) * (1 + Cprev) ^ 2 * (E * E') * (lam ^ d * lam ^ d) := by ring
          _ = ((d + 1 : ℕ) : ℝ) * (1 + Cprev) ^ 2 * (E * E') * lam ^ (2 * d) := by rw [hPow]
      have hSqrtDLe : Real.sqrt ((d + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
        have hGe1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
        calc Real.sqrt ((d + 1 : ℕ) : ℝ) ≤ Real.sqrt ((((d + 1 : ℕ) : ℝ)) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = ((d + 1 : ℕ) : ℝ) := Real.sqrt_sq hdPos.le
      have hSqrtELe : Real.sqrt (E * E') * E' ≤ E * E' := by
        have h1 : Real.sqrt (E * E') ≤ E := by
          calc Real.sqrt (E * E') ≤ Real.sqrt (E ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = E := Real.sqrt_sq hEpos.le
        exact mul_le_mul_of_nonneg_right h1 hE'pos.le
      have hAB_le : a * B ≤
          2 * ((d + 1 : ℕ) : ℝ) * (1 + Cprev) ^ 2 * (E * E') * lam ^ (2 * d + 1) := by
        dsimp only [a, B]; unfold kvConst
        have hPow : lam ^ (d + 1) * lam ^ d = lam ^ (2 * d + 1) := by rw [← pow_add]; congr 1; omega
        calc 2 * Real.sqrt ((d + 1 : ℕ) : ℝ) * (1 + Cprev) * Real.sqrt (E * E') * lam ^ (d + 1) *
              ((1 + Cprev) * E' * lam ^ d)
            = 2 * (1 + Cprev) ^ 2 * lam ^ (2 * d + 1) *
                (Real.sqrt ((d + 1 : ℕ) : ℝ) * (Real.sqrt (E * E') * E')) := by rw [← hPow]; ring
          _ ≤ 2 * (1 + Cprev) ^ 2 * lam ^ (2 * d + 1) * (((d + 1 : ℕ) : ℝ) * (E * E')) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact mul_le_mul hSqrtDLe hSqrtELe (by positivity) hdPos.le
          _ = 2 * ((d + 1 : ℕ) : ℝ) * (1 + Cprev) ^ 2 * (E * E') * lam ^ (2 * d + 1) := by ring
      have hNuLe : ν ≤ ((d + 1 : ℕ) : ℝ) * (1 + Cprev) ^ 2 * (E * E') * lam ^ (2 * d + 1) := by
        rw [hNuEq, pow_succ]
        have hNN : 0 ≤ ((d + 1 : ℕ) : ℝ) * (1 + Cprev) ^ 2 * (E * E') * lam ^ (2 * d) := by positivity
        calc ((d + 1 : ℕ) : ℝ) * (1 + Cprev) ^ 2 * (E * E') * lam ^ (2 * d)
            = ((d + 1 : ℕ) : ℝ) * (1 + Cprev) ^ 2 * (E * E') * lam ^ (2 * d) * 1 := (mul_one _).symm
          _ ≤ ((d + 1 : ℕ) : ℝ) * (1 + Cprev) ^ 2 * (E * E') * lam ^ (2 * d) * lam :=
              mul_le_mul_of_nonneg_left hLam hNN
          _ = ((d + 1 : ℕ) : ℝ) * (1 + Cprev) ^ 2 * (E * E') * (lam ^ (2 * d) * lam) := by ring
      have hPowSucc : lam ^ (2 * d + 2) = lam * lam ^ (2 * d + 1) := by
        rw [pow_succ']
      rw [hA_sq, hPowSucc]
      set U : ℝ := ((d + 1 : ℕ) : ℝ) * (1 + Cprev) ^ 2 * (E * E') * lam ^ (2 * d + 1)
      have hUnn : 0 ≤ U := by positivity
      have h1 : ν + a * B / 3 ≤ (5 / 3) * U := by linarith
      have h2 : lam * (2 * (ν + a * B / 3)) ≤ lam * ((10 / 3) * U) :=
        mul_le_mul_of_nonneg_left (by linarith) hLamPos.le
      nlinarith [hLamPos, hUnn]
    -- 4. Apply Freedman to `+M` and `-M`
    have hFreedPos : μ.probOf (fun ω => a ≤ M N ω ∧
        ∑ j ∈ Finset.range N, μ.condExp (bitFiltration N) j (fun ω' => (M (j + 1) ω' - M j ω') ^ 2) ω ≤ ν) ≤
        Real.exp (-lam) := by
      have hF := μ.freedman_supermartingale (bitFiltration N) N M hM0 hM_adapt hBpos
        (fun j hj ω => by rw [hM_step j hj ω]; exact (abs_le.mp (hTrunc_abs j hj ω)).2)
        (fun j hj ω => by
          have hEq : (fun ω' => M (j + 1) ω' - M j ω') = truncStep j := funext (hM_step j hj)
          rw [hEq, hTrunc_cond j hj ω])
        haPos hνpos
      calc μ.probOf (fun ω => a ≤ M N ω ∧
            ∑ j ∈ Finset.range N, μ.condExp (bitFiltration N) j (fun ω' => (M (j + 1) ω' - M j ω') ^ 2) ω ≤ ν)
          ≤ μ.probOf (fun ω => ∃ k ≤ N, a ≤ M k ω ∧
              ∑ j ∈ Finset.range k, μ.condExp (bitFiltration N) j (fun ω' => (M (j + 1) ω' - M j ω') ^ 2) ω ≤ ν) :=
            μ.probOf_mono fun ω h => ⟨N, le_rfl, h.1, h.2⟩
        _ ≤ Real.exp (-(a ^ 2 / (2 * (ν + a * B / 3)))) := hF
        _ ≤ Real.exp (-lam) := Real.exp_le_exp.mpr (by linarith)
    let negM : ℕ → (Fin N → Bool) → ℝ := fun k ω => -M k ω
    have hFreedNeg : μ.probOf (fun ω => a ≤ negM N ω ∧
        ∑ j ∈ Finset.range N, μ.condExp (bitFiltration N) j (fun ω' => (negM (j + 1) ω' - negM j ω') ^ 2) ω ≤ ν) ≤
        Real.exp (-lam) := by
      have hF := μ.freedman_supermartingale (bitFiltration N) N negM
        (fun ω => by simp [negM, hM0 ω])
        (fun k hk ω₁ ω₂ hEq => by dsimp only [negM]; rw [hM_adapt k hk ω₁ ω₂ hEq])
        hBpos
        (fun j hj ω => by
          have : negM (j + 1) ω - negM j ω = -truncStep j ω := by
            dsimp only [negM]; linarith [hM_step j hj ω]
          rw [this]; linarith [(abs_le.mp (hTrunc_abs j hj ω)).1])
        (fun j hj ω => by
          have hEq : (fun ω' => negM (j + 1) ω' - negM j ω') = fun ω' => (-1 : ℝ) * truncStep j ω' := by
            funext ω'; dsimp only [negM]; linarith [hM_step j hj ω']
          rw [hEq, μ.condExp_const_mul, hTrunc_cond j hj ω, mul_zero])
        haPos hνpos
      calc μ.probOf (fun ω => a ≤ negM N ω ∧
            ∑ j ∈ Finset.range N, μ.condExp (bitFiltration N) j (fun ω' => (negM (j + 1) ω' - negM j ω') ^ 2) ω ≤ ν)
          ≤ μ.probOf (fun ω => ∃ k ≤ N, a ≤ negM k ω ∧
              ∑ j ∈ Finset.range k, μ.condExp (bitFiltration N) j (fun ω' => (negM (j + 1) ω' - negM j ω') ^ 2) ω ≤ ν) :=
            μ.probOf_mono fun ω h => ⟨N, le_rfl, h.1, h.2⟩
        _ ≤ Real.exp (-(a ^ 2 / (2 * (ν + a * B / 3)))) := hF
        _ ≤ Real.exp (-lam) := Real.exp_le_exp.mpr (by linarith)
    -- 5. Deterministic event inclusion on the good event `G := {∀ k, Yk k ≤ B} ∧ {S ≤ S_max}`
    let bad : (Fin N → Bool) → Prop := fun ω =>
      (∃ k : Fin N, B < Yk k ω) ∨ S_max < S ω
    have hOnGood : ∀ ω, ¬ bad ω →
        M N ω = hypergraphPoly H w ω - μ.expect (hypergraphPoly H w) ∧
        ∑ j ∈ Finset.range N, μ.condExp (bitFiltration N) j (fun ω' => (M (j + 1) ω' - M j ω') ^ 2) ω ≤ ν := by
      intro ω hGood
      have hYkLe : ∀ k : Fin N, Yk k ω ≤ B := by
        intro k; by_contra hGt; exact hGood (Or.inl ⟨k, lt_of_not_ge hGt⟩)
      have hSLe : S ω ≤ S_max := by
        by_contra hGt; exact hGood (Or.inr (lt_of_not_ge hGt))
      constructor
      · have hTele : M N ω = doobPoly p H w N ω - doobPoly p H w 0 ω := by
          have hSumEq : M N ω = ∑ j ∈ Finset.range N, (doobPoly p H w (j + 1) ω - doobPoly p H w j ω) := by
            dsimp only [M]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hlt : j < N := Finset.mem_range.mp hj
            dsimp only [truncStep]
            simp only [hlt, ↓reduceDIte, hYkLe ⟨j, hlt⟩, ↓reduceIte]
            rw [doobPoly_succ_sub p H w hlt ω]
          rw [hSumEq, Finset.sum_range_sub (fun k => doobPoly p H w k ω) N]
        rw [hTele, doobPoly_full, doobPoly_zero, bernProdSpace_expect_poly]
      · have hSumV :
            ∑ j ∈ Finset.range N, μ.condExp (bitFiltration N) j (fun ω' => (M (j + 1) ω' - M j ω') ^ 2) ω ≤
            B * S ω := by
          have hStepLe : ∀ (j : ℕ) (hj : j < N),
              μ.condExp (bitFiltration N) j (fun ω' => (M (j + 1) ω' - M j ω') ^ 2) ω ≤
              B * (p ⟨j, hj⟩ * Yk ⟨j, hj⟩ ω) := by
            intro j hj
            have hEq : (fun ω' => (M (j + 1) ω' - M j ω') ^ 2) = fun ω' => (truncStep j ω') ^ 2 := by
              funext ω'; rw [hM_step j hj ω']
            rw [hEq]
            exact hTrunc_var j hj ω
          have hReindex :
              ∑ j ∈ Finset.range N, (if hj : j < N then B * (p ⟨j, hj⟩ * Yk ⟨j, hj⟩ ω) else 0) =
              B * S ω := by
            rw [show S ω = ∑ k : Fin N, p k * Yk k ω from hypergraphPoly_varSum_eq p H w ω,
                Finset.mul_sum]
            symm
            calc ∑ k : Fin N, B * (p k * Yk k ω)
                = ∑ k : Fin N, (if hk : k.1 < N then B * (p ⟨k.1, hk⟩ * Yk ⟨k.1, hk⟩ ω) else 0) :=
                  Finset.sum_congr rfl fun k _ => by simp only [k.2, ↓reduceDIte]
              _ = ∑ j ∈ Finset.range N, (if hj : j < N then B * (p ⟨j, hj⟩ * Yk ⟨j, hj⟩ ω) else 0) :=
                  Fin.sum_univ_eq_sum_range (fun j => if hj : j < N then B * (p ⟨j, hj⟩ * Yk ⟨j, hj⟩ ω) else 0) N
          calc ∑ j ∈ Finset.range N, μ.condExp (bitFiltration N) j (fun ω' => (M (j + 1) ω' - M j ω') ^ 2) ω
              ≤ ∑ j ∈ Finset.range N, (if hj : j < N then B * (p ⟨j, hj⟩ * Yk ⟨j, hj⟩ ω) else 0) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hlt : j < N := Finset.mem_range.mp hj
                simp only [hlt, ↓reduceDIte]
                exact hStepLe j hlt
            _ = B * S ω := hReindex
        exact le_trans hSumV (mul_le_mul_of_nonneg_left hSLe hBpos.le)
    -- 6. Union bound over `bad`, `+M` Freedman, and `-M` Freedman
    let evPos : (Fin N → Bool) → Prop := fun ω =>
      a ≤ M N ω ∧ ∑ j ∈ Finset.range N, μ.condExp (bitFiltration N) j (fun ω' => (M (j + 1) ω' - M j ω') ^ 2) ω ≤ ν
    let evNeg : (Fin N → Bool) → Prop := fun ω =>
      a ≤ negM N ω ∧ ∑ j ∈ Finset.range N, μ.condExp (bitFiltration N) j (fun ω' => (negM (j + 1) ω' - negM j ω') ^ 2) ω ≤ ν
    have hUnion : μ.probOf (fun ω => a < |hypergraphPoly H w ω - μ.expect (hypergraphPoly H w)|) ≤
        μ.probOf bad + μ.probOf evPos + μ.probOf evNeg := by
      have hSub : μ.probOf (fun ω => a < |hypergraphPoly H w ω - μ.expect (hypergraphPoly H w)|) ≤
          μ.probOf (fun ω => (bad ω ∨ evPos ω) ∨ evNeg ω) := by
        apply μ.probOf_mono
        intro ω hGt
        by_cases hB : bad ω
        · exact Or.inl (Or.inl hB)
        · have ⟨hMeq, hVle⟩ := hOnGood ω hB
          have hVneg : ∑ j ∈ Finset.range N,
              μ.condExp (bitFiltration N) j (fun ω' => (negM (j + 1) ω' - negM j ω') ^ 2) ω ≤ ν := by
            have hEqSum : ∀ j, (fun ω' => (negM (j + 1) ω' - negM j ω') ^ 2) =
                fun ω' => (M (j + 1) ω' - M j ω') ^ 2 := by
              intro j; funext ω'; dsimp only [negM]; ring
            simp_rw [hEqSum]; exact hVle
          rw [← hMeq] at hGt
          rcases lt_abs.mp hGt with hPos | hNeg
          · exact Or.inl (Or.inr ⟨hPos.le, hVle⟩)
          · exact Or.inr ⟨by dsimp only [negM]; linarith, hVneg⟩
      have h1 := μ.probOf_or_le (fun ω => bad ω ∨ evPos ω) evNeg
      have h2 := μ.probOf_or_le bad evPos
      linarith
    have hBadLe : μ.probOf bad ≤ ((N + 1 : ℝ)) * (2 * ((N + 2 : ℝ) ^ d) * Real.exp (-lam)) := by
      have h1 := μ.probOf_or_le (fun ω => ∃ k : Fin N, B < Yk k ω) (fun ω => S_max < S ω)
      have h2 : μ.probOf (fun ω => ∃ k : Fin N, B < Yk k ω) ≤
          ∑ k : Fin N, μ.probOf (fun ω => B < Yk k ω) :=
        μ.probOf_exists_univ_le (fun k ω => B < Yk k ω)
      have h3 : ∑ k : Fin N, μ.probOf (fun ω => B < Yk k ω) ≤
          (N : ℝ) * (2 * ((N + 2 : ℝ) ^ d) * Real.exp (-lam)) := by
        calc ∑ k : Fin N, μ.probOf (fun ω => B < Yk k ω)
            ≤ ∑ _k : Fin N, (2 * ((N + 2 : ℝ) ^ d) * Real.exp (-lam)) :=
              Finset.sum_le_sum fun k _ => hTailYk k
          _ = (N : ℝ) * (2 * ((N + 2 : ℝ) ^ d) * Real.exp (-lam)) := by simp
      linarith [hTailS]
    have hPowGe1 : (1 : ℝ) ≤ (N + 2 : ℝ) ^ d := one_le_pow₀ (by linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity])
    calc μ.probOf (fun ω => a < |hypergraphPoly H w ω - μ.expect (hypergraphPoly H w)|)
        ≤ μ.probOf bad + μ.probOf evPos + μ.probOf evNeg := hUnion
      _ ≤ ((N + 1 : ℝ)) * (2 * ((N + 2 : ℝ) ^ d) * Real.exp (-lam)) + Real.exp (-lam) + Real.exp (-lam) := by
          linarith [hBadLe, hFreedPos, hFreedNeg]
      _ ≤ ((N + 1 : ℝ)) * (2 * ((N + 2 : ℝ) ^ d) * Real.exp (-lam)) +
            2 * ((N + 2 : ℝ) ^ d) * Real.exp (-lam) := by
          have : 0 < Real.exp (-lam) := Real.exp_pos _
          nlinarith [hPowGe1]
      _ = 2 * ((N + 2 : ℝ) ^ (d + 1)) * Real.exp (-lam) := by rw [pow_succ]; ring

end NoThreeInLine.Prob
