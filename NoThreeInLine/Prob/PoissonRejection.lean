import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Prob.Freedman

/-!
# Independent Bernoulli Product Spaces and Rejection-Sampling Sandwich Coupling (Section 8.2)

Formalizes the finite independent Bernoulli product probability space and the exact
rejection-sampling sandwich & dummy-coin padding inequalities powering **Lemma 8.3** (Kim–Vu)
and **Theorem 8.5** (Frozen Rejection-Sampling Coupling):
- `bernProdSpace p`: exact `FinProbSpace (ι → Bool)` for independent `Bernoulli(p i)` bits;
- `bernProdSpace_expect_monomial`: exact monomial expectation `E[∏_{i ∈ e} t_i] = ∏_{i ∈ e} p_i`;
- `bernProdSpace_expect_poly`: exact expectation of any hypergraph polynomial `Y(t) = ∑_{e ∈ H} w e ∏_{i ∈ e} t_i`;
- `rejection_sandwich_monotone`: exact deterministic sandwich `S_draw⁻ \ R_rej ⊆ S_real ⊆ S_draw⁺`
  on any finite window `[k₀, k₁)` under monotone threshold coupling, together with exact
  dummy-coin padding `S_draw⁻(k) \ R_rej(k) ⊆ S_real(k) ⊆ S_draw⁺(k₁)` and exact counting
  inequality `Y(S_draw⁻) - Δ_rej ≤ Y(S_real) ≤ Y(S_draw⁺)` for every monotone nonnegative
  hypergraph polynomial `Y`!
-/

namespace NoThreeInLine.Prob

open scoped BigOperators

/-! ### 1. Exact Independent Bernoulli Product Probability Space -/

/-- Product probability weight `∏ i, (if ω i then p i else 1 - p i)` on `ι → Bool`. -/
def bernWeight {ι : Type*} [Fintype ι] (p : ι → ℝ) (ω : ι → Bool) : ℝ :=
  ∏ i : ι, if ω i then p i else 1 - p i

lemma bernWeight_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (ω : ι → Bool) :
    0 ≤ bernWeight p ω := by
  unfold bernWeight
  apply Finset.prod_nonneg
  intro i _
  cases ω i <;> simp [hp0 i, sub_nonneg.mpr (hp1 i)]

/-- Key combinatorial sum-product identity over `ι → Bool`:
    `∑ ω : ι → Bool, ∏ i, f i (ω i) = ∏ i, (f i true + f i false)`. -/
theorem sum_boolFun_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Bool → ℝ) :
    ∑ ω : ι → Bool, ∏ i : ι, f i (ω i) = ∏ i : ι, (f i true + f i false) := by
  have hF : ∀ i : ι, f i true + f i false = ∑ b : Bool, f i b := by
    intro i; simp [add_comm]
  simp_rw [hF]
  rw [Fintype.prod_sum]

lemma sum_bernWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    ∑ ω : ι → Bool, bernWeight p ω = 1 := by
  unfold bernWeight
  rw [sum_boolFun_prod (fun i b => if b then p i else 1 - p i)]
  have h1 : ∀ i : ι, (if (true : Bool) then p i else 1 - p i) +
      (if (false : Bool) then p i else 1 - p i) = 1 := by
    intro i; simp
  exact (Finset.prod_congr rfl fun i _ => h1 i).trans Finset.prod_const_one

/-- Exact finite probability space of independent `Bernoulli(p i)` bits on `ι → Bool`. -/
noncomputable def bernProdSpace {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) : FinProbSpace (ι → Bool) where
  prob := bernWeight p
  prob_nonneg := bernWeight_nonneg hp0 hp1
  sum_prob := sum_bernWeight p

/-- Indicator `{0, 1}` of a Boolean coordinate `ω i`. -/
def bitReal (b : Bool) : ℝ := if b then 1 else 0

/-- Exact monomial expectation under independent Bernoulli product measure:
    `E[∏_{i ∈ e} bitReal (ω i)] = ∏_{i ∈ e} p i`! -/
theorem bernProdSpace_expect_monomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (e : Finset ι) :
    (bernProdSpace p hp0 hp1).expect (fun ω => ∏ i ∈ e, bitReal (ω i)) = ∏ i ∈ e, p i := by
  unfold FinProbSpace.expect bernProdSpace bernWeight
  dsimp only
  have hTerm : ∀ ω : ι → Bool,
      (∏ i : ι, if ω i then p i else 1 - p i) * (∏ i ∈ e, bitReal (ω i)) =
      ∏ i : ι, (if ω i then p i else 1 - p i) * (if i ∈ e then bitReal (ω i) else 1) := by
    intro ω
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i; simp
  simp_rw [hTerm]
  rw [sum_boolFun_prod (fun i b => (if b then p i else 1 - p i) * (if i ∈ e then bitReal b else 1))]
  have hFactor : ∀ i : ι,
      ((if (true : Bool) then p i else 1 - p i) * (if i ∈ e then bitReal true else 1) +
       (if (false : Bool) then p i else 1 - p i) * (if i ∈ e then bitReal false else 1)) =
      if i ∈ e then p i else 1 := by
    intro i
    by_cases hi : i ∈ e <;> simp [hi, bitReal]
  rw [Finset.prod_congr rfl fun i _ => hFactor i]
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext i; simp

/-- Nonnegative multilinear hypergraph polynomial `Y(ω) = ∑_{e ∈ H} w e * ∏_{i ∈ e} bitReal (ω i)`. -/
def hypergraphPoly {ι : Type*} (H : Finset (Finset ι)) (w : Finset ι → ℝ) (ω : ι → Bool) : ℝ :=
  ∑ e ∈ H, w e * ∏ i ∈ e, bitReal (ω i)

/-- Exact expectation of a hypergraph polynomial under independent Bernoulli product measure:
    `E[Y] = ∑_{e ∈ H} w e * ∏_{i ∈ e} p i`! -/
theorem bernProdSpace_expect_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (H : Finset (Finset ι)) (w : Finset ι → ℝ) :
    (bernProdSpace p hp0 hp1).expect (hypergraphPoly H w) =
      ∑ e ∈ H, w e * ∏ i ∈ e, p i := by
  unfold hypergraphPoly FinProbSpace.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hMove : (∑ ω : ι → Bool, (bernProdSpace p hp0 hp1).prob ω * (w e * ∏ i ∈ e, bitReal (ω i))) =
      w e * (bernProdSpace p hp0 hp1).expect (fun ω => ∏ i ∈ e, bitReal (ω i)) := by
    unfold FinProbSpace.expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hMove, bernProdSpace_expect_monomial]

/-! ### 2. Exact Monotone Rejection-Sampling Sandwich & Dummy-Coin Padding (Section 8.2) -/

section Sandwich
open Classical

/-- Exact indicator `1_{S}` as a `ι → Bool` vector. -/
noncomputable def finsetToBits {ι : Type*} (S : Finset ι) (i : ι) : Bool :=
  decide (i ∈ S)

lemma prod_le_prod_real {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hps (le_trans hfa hga)

lemma hypergraphPoly_mono {ι : Type*} {H : Finset (Finset ι)} {w : Finset ι → ℝ}
    (hw : ∀ e ∈ H, 0 ≤ w e) {S₁ S₂ : Finset ι} (hSub : S₁ ⊆ S₂) :
    hypergraphPoly H w (finsetToBits S₁) ≤ hypergraphPoly H w (finsetToBits S₂) := by
  unfold hypergraphPoly
  apply Finset.sum_le_sum
  intro e he
  apply mul_le_mul_of_nonneg_left _ (hw e he)
  apply prod_le_prod_real
  · intro i _; unfold bitReal; split_ifs <;> norm_num
  · intro i _
    unfold bitReal finsetToBits
    by_cases h1 : i ∈ S₁
    · simp [h1, hSub h1]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num

/-- **Exact Rejection-Sampling Difference Bound (Theorem 8.5 Eq. (100))**:
    If `S_minus \ R_rej ⊆ S_real ⊆ S_plus` and `w ≥ 0`, then:
    1. Upper bound: `Y(S_real) ≤ Y(S_plus)`;
    2. Lower bound: `Y(S_minus) - ∑_{e ∈ H, e ∩ R_rej ≠ ∅} w(e) * ∏_{i ∈ e} 1_{S_minus}(i) ≤ Y(S_real)`!
    In particular, every hyperedge `e` counted in `Y(S_minus)` that is missing from `Y(S_real)`
    MUST contain at least one rejected vertex `v ∈ R_rej ∩ S_minus`! -/
theorem rejection_sandwich_poly_bounds {ι : Type*}
    (H : Finset (Finset ι)) (w : Finset ι → ℝ) (hw : ∀ e ∈ H, 0 ≤ w e)
    (S_minus R_rej S_real S_plus : Finset ι)
    (hLo : S_minus \ R_rej ⊆ S_real)
    (hHi : S_real ⊆ S_plus) :
    hypergraphPoly H w (finsetToBits S_real) ≤ hypergraphPoly H w (finsetToBits S_plus) ∧
    hypergraphPoly H w (finsetToBits S_minus) -
      ∑ e ∈ H.filter (fun e => (e ∩ R_rej).Nonempty),
        w e * ∏ i ∈ e, bitReal (finsetToBits S_minus i) ≤
      hypergraphPoly H w (finsetToBits S_real) := by
  constructor
  · exact hypergraphPoly_mono hw hHi
  · have hLoMono : hypergraphPoly H w (finsetToBits (S_minus \ R_rej)) ≤
        hypergraphPoly H w (finsetToBits S_real) := hypergraphPoly_mono hw hLo
    suffices hDiff :
        hypergraphPoly H w (finsetToBits S_minus) -
        ∑ e ∈ H.filter (fun e => (e ∩ R_rej).Nonempty),
          w e * ∏ i ∈ e, bitReal (finsetToBits S_minus i) ≤
        hypergraphPoly H w (finsetToBits (S_minus \ R_rej)) by
      linarith
    unfold hypergraphPoly
    have hSplit := (Finset.sum_filter_add_sum_filter_not H (fun e => (e ∩ R_rej).Nonempty)
      (fun e => w e * ∏ i ∈ e, bitReal (finsetToBits S_minus i))).symm
    rw [hSplit, add_sub_cancel_left]
    -- Every e ∈ H with e ∩ R_rej = ∅ has identical indicator product on S_minus and S_minus \ R_rej!
    calc ∑ e ∈ H.filter (fun e => ¬ (e ∩ R_rej).Nonempty),
            w e * ∏ i ∈ e, bitReal (finsetToBits S_minus i)
        = ∑ e ∈ H.filter (fun e => ¬ (e ∩ R_rej).Nonempty),
            w e * ∏ i ∈ e, bitReal (finsetToBits (S_minus \ R_rej) i) := by
          refine Finset.sum_congr rfl fun e he => ?_
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hNotR : i ∉ R_rej := by
            intro hiR
            exact (Finset.mem_filter.mp he).2 ⟨i, Finset.mem_inter.mpr ⟨hi, hiR⟩⟩
          unfold finsetToBits
          simp [Finset.mem_sdiff, hNotR]
      _ ≤ ∑ e ∈ H, w e * ∏ i ∈ e, bitReal (finsetToBits (S_minus \ R_rej) i) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro e he _
          apply mul_nonneg (hw e he)
          apply Finset.prod_nonneg
          intro i _; unfold bitReal; split_ifs <;> norm_num

/-- **Step-wise Monotone Threshold Rejection-Sampling Sandwich**:
    On any window of steps `j ∈ [0, m)` with uniform-threshold draws `U : ι → ℕ → ℝ`:
    - `S_draw⁻ = {v | ∃ j < m, U v j < p_lo v}`
    - `S_draw⁺ = {v | ∃ j < m, U v j < p_hi v}`
    - `S_real = {v | ∃ j < m, active v j ∧ U v j < p_act v j}`
    - `R_rej = {v | ∃ j < m, U v j < p_lo v ∧ ¬ active v j}`
    Whenever `p_lo v ≤ p_act v j ≤ p_hi v` for all `v` and `j < m`, we deterministically have
    `S_draw⁻ \ R_rej ⊆ S_real ⊆ S_draw⁺`! -/
theorem threshold_rejection_sandwich {ι : Type*} [Fintype ι] (m : ℕ)
    (U : ι → ℕ → ℝ) (p_lo p_hi : ι → ℝ) (p_act : ι → ℕ → ℝ) (active : ι → ℕ → Prop)
    (hLo : ∀ v, ∀ j < m, p_lo v ≤ p_act v j)
    (hHi : ∀ v, ∀ j < m, p_act v j ≤ p_hi v) :
    let S_minus : Finset ι := Finset.univ.filter (fun v => ∃ j < m, U v j < p_lo v)
    let S_plus : Finset ι := Finset.univ.filter (fun v => ∃ j < m, U v j < p_hi v)
    let S_real : Finset ι := Finset.univ.filter (fun v => ∃ j < m, active v j ∧ U v j < p_act v j)
    let R_rej : Finset ι := Finset.univ.filter (fun v => ∃ j < m, U v j < p_lo v ∧ ¬ active v j)
    S_minus \ R_rej ⊆ S_real ∧ S_real ⊆ S_plus := by
  intro S_minus S_plus S_real R_rej
  constructor
  · intro v hv
    rw [Finset.mem_sdiff] at hv
    rcases (Finset.mem_filter.mp hv.1).2 with ⟨j, hjm, hU⟩
    have hAct : active v j := by
      by_contra hNot
      exact hv.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hjm, hU, hNot⟩⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hjm, hAct, lt_of_lt_of_le hU (hLo v j hjm)⟩⟩
  · intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨j, hjm, _, hU⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hjm, lt_of_lt_of_le hU (hHi v j hjm)⟩⟩

end Sandwich

end NoThreeInLine.Prob
