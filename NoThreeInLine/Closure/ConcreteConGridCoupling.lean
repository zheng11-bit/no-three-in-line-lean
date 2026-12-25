import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteConFullWiring

/-!
# Concrete `I_con` Exact Zero-TV-Error 3-Block Bernoulli-Grid to `rejAugKernel` Coupling (`ConcreteConGridCoupling`)

Constructs the genuine finite-space, **ZERO total-variation error** coupling between independent
3-block Bernoulli grids + monotone upper-envelope virtual/thinning coins and the exact multi-step
rejection-augmented Markov kernel `rejAugKernel` of `fullThreeBandKernel`:

1. **Exact Lower Chernoff Tail, Monotone Bernoulli Coin Coupling & Injective Uniform Projection**:
   - `bernHitCount_chernoff_lower`: exact lower Chernoff tail for independent Bernoullis via `bernHitCount_mgf (-η)`.
   - `bernProdSpace_reindex`: exact pushforward equality of `bernProdSpace` along any equivalence `e : ι₁ ≃ ι₂`.
   - `condBernBitWeight`: exact conditional Bernoulli weight given upper coin `hi ~ Bern(q)` preserving `Bern(p)`
     **IDENTICALLY** for ALL `p, q ∈ [0, 1]`, and guaranteeing `b = true → hi = true` deterministically whenever `p ≤ q`.
   - `unif_proj_inj_eq`: pushing `∏_{i : I} Unif(V i)` forward along any injective `φ : J → I` yields
     `∏_{j : J} Unif(V (φ j))` **IDENTICALLY**.
2. **Exact Single-Firing Extractor & Uniform Stream Identity (`bernGrid_streamOf_exact_unif`)**:
   - On `F × Fin L → Bool`, extracts the ordered list `extractSF g : List F` of unique single-firing sites across
     ticks `t = 0, ..., L - 1` and pads to length `M` with independent uniform fallback `fb : Fin M → F`.
   - Proves by induction on `L` (generalized over `M`) that for EVERY single-firing tick pattern `ξ : Fin L → Bool`
     and EVERY output vector `u : Fin M → F`, the joint weight equals `bernWeight q_sf ξ * (1 / |F|^M)` — hence
     `streamOf g fb` has **EXACT** i.i.d. `Unif(F)` marginal (ZERO TV error!).
   - Proves exact upper/lower deterministic inclusions (`streamOf_mem_or_of_lt_sfCount`,
     `or_left_mem_streamOf_of_noMulti`) and the multi-firing union bound `bernGrid_multiFire_prob_le`.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Process NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Lower Chernoff Tail, Reindexing, Monotone Coin Coupling & Injective Uniform Projection -/

/-- Exact Chernoff lower tail for `bernHitCount S bits` under `bernWeight p` via `bernHitCount_mgf (-η)`. -/
theorem bernHitCount_chernoff_lower {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (S : Finset ι) {η : ℝ} (hη : 0 ≤ η) (a : ℝ) :
    (∑ bits : ι → Bool, bernWeight p bits * (if bernHitCount S bits ≤ a then (1 : ℝ) else 0)) ≤
      Real.exp ((Real.exp (-η) - 1) * (∑ i ∈ S, p i) + η * a) := by
  have hExpPos : 0 < Real.exp (-η * a) := Real.exp_pos _
  have hStep :
      (∑ bits : ι → Bool, bernWeight p bits * (if bernHitCount S bits ≤ a then (1 : ℝ) else 0)) *
        Real.exp (-η * a) ≤
      ∑ bits : ι → Bool, bernWeight p bits * Real.exp ((-η) * bernHitCount S bits) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun bits _ => ?_
    have hbw : 0 ≤ bernWeight p bits := bernWeight_nonneg hp0 hp1 bits
    by_cases h : bernHitCount S bits ≤ a
    · rw [ite_eq_left_iff.mpr fun hc => absurd h hc, mul_one]
      have hArg : -η * a ≤ (-η) * bernHitCount S bits := by nlinarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hArg) hbw
    · rw [ite_eq_right_iff.mpr fun hc => absurd hc h, mul_zero, zero_mul]
      exact mul_nonneg hbw (Real.exp_pos _).le
  have hDiv := (le_div_iff₀ hExpPos).mpr (le_trans hStep (bernHitCount_mgf p hp0 hp1 S (-η)))
  rw [← Real.exp_sub] at hDiv
  have hArgEq : (Real.exp (-η) - 1) * (∑ i ∈ S, p i) - -η * a =
      (Real.exp (-η) - 1) * (∑ i ∈ S, p i) + η * a := by ring
  rwa [hArgEq] at hDiv

/-- Reindexing `bernProdSpace` along any equivalence `e : ι₁ ≃ ι₂` preserves probabilities identically. -/
theorem bernProdSpace_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (p : ι₂ → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (E : (ι₂ → Bool) → Prop) :
    (bernProdSpace (fun i : ι₁ => p (e i)) (fun i => hp0 (e i)) (fun i => hp1 (e i))).probOf
      (fun bits => E (fun j => bits (e.symm j))) =
    (bernProdSpace p hp0 hp1).probOf E := by
  unfold FinProbSpace.probOf bernProdSpace
  dsimp only
  let eFun : (ι₁ → Bool) ≃ (ι₂ → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  rw [← Equiv.sum_comp eFun]
  refine Finset.sum_congr rfl fun bits _ => ?_
  have hFun : (fun j : ι₂ => bits (e.symm j)) = eFun bits := rfl
  have hW : bernWeight (fun i : ι₁ => p (e i)) bits = bernWeight p (eFun bits) := by
    unfold bernWeight
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hEv : eFun bits (e i) = bits i := by
      change bits (e.symm (e i)) = bits i
      rw [e.symm_apply_apply]
    rw [hEv]
  rw [hW]; rfl

/-- Single-bit Bernoulli weight `Bern(p)`. -/
def bernBitWeight (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

lemma bernBitWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernBitWeight p b := by
  cases b <;> unfold bernBitWeight <;> simp <;> linarith

lemma sum_bernBitWeight (p : ℝ) :
    ∑ b : Bool, bernBitWeight p b = 1 := by
  simp [bernBitWeight]

/-- Exact monotone conditional Bernoulli weight `ℙ[b | hi]` for coupling `b ~ Bern(p)` beneath
    `hi ~ Bern(q)`: preserves marginal `Bern(p)` IDENTICALLY for all `p, q ∈ [0, 1]`, and forces
    `b = true → hi = true` deterministically whenever `p ≤ q`! -/
noncomputable def condBernBitWeight (q p : ℝ) (hi b : Bool) : ℝ :=
  if p ≤ q then
    if hi then
      if b then (if q = 0 then 0 else p / q) else (1 - (if q = 0 then 0 else p / q))
    else
      if b then 0 else 1
  else
    bernBitWeight p b

lemma condBernBitWeight_nonneg {q p : ℝ} (hq0 : 0 ≤ q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hi b : Bool) : 0 ≤ condBernBitWeight q p hi b := by
  unfold condBernBitWeight
  by_cases hle : p ≤ q
  · rw [ite_eq_left_iff.mpr fun h => absurd hle h]
    cases hi
    · cases b <;> simp
    · by_cases hq : q = 0
      · cases b <;> simp [hq]
      · have hqPos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
        have hDiv0 : 0 ≤ p / q := div_nonneg hp0 hqPos.le
        have hDiv1 : p / q ≤ 1 := (div_le_one hqPos).mpr hle
        cases b <;> simp [hq] <;> linarith
  · rw [ite_eq_right_iff.mpr fun h => absurd h hle]
    exact bernBitWeight_nonneg hp0 hp1 b

lemma sum_condBernBitWeight (q p : ℝ) (hi : Bool) :
    ∑ b : Bool, condBernBitWeight q p hi b = 1 := by
  unfold condBernBitWeight
  by_cases hle : p ≤ q
  · simp only [hle, ↓reduceIte]
    cases hi <;> simp
  · simp only [hle, ↓reduceIte]
    exact sum_bernBitWeight p

/-- Exact marginal identity: averaging `condBernBitWeight q p hi b` over `hi ~ Bern(q)` recovers
    `bernBitWeight p b` IDENTICALLY for ALL `0 ≤ p, q ≤ 1`! -/
lemma sum_bernBitWeight_mul_condBernBitWeight {q p : ℝ} (hp0 : 0 ≤ p) (b : Bool) :
    ∑ hi : Bool, bernBitWeight q hi * condBernBitWeight q p hi b = bernBitWeight p b := by
  unfold condBernBitWeight bernBitWeight
  by_cases hle : p ≤ q
  · simp only [hle, ↓reduceIte]
    by_cases hq : q = 0
    · have hpEq : p = 0 := le_antisymm (hq ▸ hle) hp0
      cases b <;> simp [hq, hpEq]
    · cases b
      · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, hq]
        field_simp [hq]; ring
      · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, hq]
        field_simp [hq]; ring
  · simp only [hle, ↓reduceIte]
    cases b <;> simp <;> ring

/-- Deterministic monotonicity: whenever `p ≤ q` and `0 < condBernBitWeight q p hi b`, `b = true → hi = true`! -/
lemma condBernBitWeight_mono_of_pos {q p : ℝ} (hle : p ≤ q) {hi b : Bool}
    (hPos : 0 < condBernBitWeight q p hi b) (hb : b = true) : hi = true := by
  subst hb
  cases hi
  · unfold condBernBitWeight at hPos
    rw [ite_eq_left_iff.mpr fun h => absurd hle h] at hPos
    simp at hPos
  · rfl

/-- Vectorized conditional Bernoulli weight `ℙ[bits | hi]` across any `[Fintype ι]`. -/
noncomputable def condBernVecWeight {ι : Type*} [Fintype ι] (q p : ι → ℝ)
    (hi bits : ι → Bool) : ℝ :=
  ∏ i : ι, condBernBitWeight (q i) (p i) (hi i) (bits i)

lemma condBernVecWeight_nonneg {ι : Type*} [Fintype ι] {q p : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hi bits : ι → Bool) : 0 ≤ condBernVecWeight q p hi bits :=
  Finset.prod_nonneg fun i _ => condBernBitWeight_nonneg (hq0 i) (hp0 i) (hp1 i) (hi i) (bits i)

lemma sum_condBernVecWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (q p : ι → ℝ) (hi : ι → Bool) :
    ∑ bits : ι → Bool, condBernVecWeight q p hi bits = 1 := by
  unfold condBernVecWeight
  rw [← Fintype.prod_sum (fun i b => condBernBitWeight (q i) (p i) (hi i) b)]
  exact Finset.prod_eq_one fun i _ => sum_condBernBitWeight (q i) (p i) (hi i)

/-- Exact vectorized marginal preservation: averaging `condBernVecWeight q p hi bits` over
    `hi ~ bernWeight q` recovers `bernWeight p bits` IDENTICALLY! -/
lemma sum_bernWeight_mul_condBernVecWeight {ι : Type*} [Fintype ι] [DecidableEq ι] {q p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (bits : ι → Bool) :
    ∑ hi : ι → Bool, bernWeight q hi * condBernVecWeight q p hi bits = bernWeight p bits := by
  unfold bernWeight condBernVecWeight
  have hFac : ∀ hi : ι → Bool,
      (∏ i : ι, if hi i then q i else 1 - q i) * (∏ i : ι, condBernBitWeight (q i) (p i) (hi i) (bits i)) =
      ∏ i : ι, bernBitWeight (q i) (hi i) * condBernBitWeight (q i) (p i) (hi i) (bits i) := fun hi => by
    rw [← Finset.prod_mul_distrib]; rfl
  simp_rw [hFac]
  rw [← Fintype.prod_sum (fun i h => bernBitWeight (q i) h * condBernBitWeight (q i) (p i) h (bits i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sum_bernBitWeight_mul_condBernBitWeight (hp0 i) (bits i)]
  rfl

/-- Vectorized deterministic monotonicity: if `∀ i, p i ≤ q i` and `0 < condBernVecWeight q p hi bits`,
    then `∀ i, bits i = true → hi i = true`! -/
lemma condBernVecWeight_mono_of_pos {ι : Type*} [Fintype ι] {q p : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hle : ∀ i, p i ≤ q i) {hi bits : ι → Bool}
    (hPos : 0 < condBernVecWeight q p hi bits) :
    ∀ i : ι, bits i = true → hi i = true := by
  intro i hbi
  have hFiPos : 0 < condBernBitWeight (q i) (p i) (hi i) (bits i) := by
    by_contra hLe0
    have hEq0 : condBernBitWeight (q i) (p i) (hi i) (bits i) = 0 :=
      le_antisymm (not_lt.mp hLe0) (condBernBitWeight_nonneg (hq0 i) (hp0 i) (hp1 i) (hi i) (bits i))
    have hP0 : condBernVecWeight q p hi bits = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hEq0
    linarith
  exact condBernBitWeight_mono_of_pos (hle i) hFiPos hbi

/-- **Exact Injective Projection of a Product Uniform Distribution (`unif_proj_inj_eq`)**:
    For ANY finite index type `I`, nonempty finite fiber types `V : I → Type*`, finite target `J`,
    and injective map `φ : J → I`, summing `1 / ∏ i, |V i|` over all `f : ∀ i, V i` matching a
    given `u : ∀ j, V (φ j)` yields `1 / ∏ j, |V (φ j)|` **IDENTICALLY**! -/
theorem unif_proj_inj_eq {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (V : I → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (hVPos : ∀ i, 0 < Fintype.card (V i))
    (φ : J → I) (hInj : Function.Injective φ)
    (u : (j : J) → V (φ j)) :
    (∑ f : (i : I) → V i,
      if (fun j : J => f (φ j)) = u then (1 / (∏ i : I, (Fintype.card (V i) : ℝ))) else 0) =
    1 / (∏ j : J, (Fintype.card (V (φ j)) : ℝ)) := by
  -- Split `I` into `S := image φ` and `Sᶜ`!
  let S : Finset I := Finset.univ.image φ
  have hCardPosI : ∀ i : I, (0 : ℝ) < (Fintype.card (V i) : ℝ) := fun i => Nat.cast_pos.mpr (hVPos i)
  have hProdSPos : 0 < ∏ i ∈ S, (Fintype.card (V i) : ℝ) := Finset.prod_pos fun i _ => hCardPosI i
  have hProdCPos : 0 < ∏ i ∈ Sᶜ, (Fintype.card (V i) : ℝ) := Finset.prod_pos fun i _ => hCardPosI i
  have hProdSplit : (∏ i : I, (Fintype.card (V i) : ℝ)) =
      (∏ i ∈ S, (Fintype.card (V i) : ℝ)) * (∏ i ∈ Sᶜ, (Fintype.card (V i) : ℝ)) := by
    rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  have hProdSEq : (∏ i ∈ S, (Fintype.card (V i) : ℝ)) = ∏ j : J, (Fintype.card (V (φ j)) : ℝ) := by
    dsimp only [S]
    rw [Finset.prod_image (fun j₁ _ j₂ _ h => hInj h)]
  -- Count fibers `{f | ∀ j, f (φ j) = u j}` via bijection with `(i : {i // i ∈ Sᶜ}) → V i.1`!
  let T : Finset ((i : I) → V i) := Finset.univ.filter (fun f => (fun j : J => f (φ j)) = u)
  have hFibCard : (T.card : ℝ) = ∏ i ∈ Sᶜ, (Fintype.card (V i) : ℝ) := by
    have hBij : T.card = Fintype.card ((i : {x : I // x ∈ Sᶜ}) → V i.1) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun f _ => fun i : {x : I // x ∈ Sᶜ} => f i.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro f₁ hf₁ f₂ hf₂ hEq
        have h1 : (fun j : J => f₁ (φ j)) = u := (Finset.mem_filter.mp hf₁).2
        have h2 : (fun j : J => f₂ (φ j)) = u := (Finset.mem_filter.mp hf₂).2
        funext i
        by_cases hi : i ∈ S
        · rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
          exact (congrFun h1 j).trans (congrFun h2 j).symm
        · have hiC : i ∈ Sᶜ := Finset.mem_compl.mpr hi
          exact congrFun hEq ⟨i, hiC⟩
      · intro g _
        let f : (i : I) → V i := fun i =>
          if h : ∃ j : J, φ j = i then
            (Classical.choose_spec h) ▸ u (Classical.choose h)
          else
            g ⟨i, Finset.mem_compl.mpr fun hi => by
              rcases Finset.mem_image.mp hi with ⟨j, _, hj⟩; exact h ⟨j, hj⟩⟩
        have hfMatch : ∀ j : J, f (φ j) = u j := fun j => by
          dsimp only [f]
          have hEx : ∃ j' : J, φ j' = φ j := ⟨j, rfl⟩
          simp only [hEx, ↓reduceDIte]
          have hCh : Classical.choose hEx = j := hInj (Classical.choose_spec hEx)
          have hGen : ∀ (a : J) (hEq : φ a = φ j), a = j → hEq ▸ u a = u j := by
            rintro a hEq rfl; rfl
          exact hGen (Classical.choose hEx) (Classical.choose_spec hEx) hCh
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext hfMatch⟩, ?_⟩
        funext ⟨i, hiC⟩
        dsimp only [f]
        have hNo : ¬ ∃ j : J, φ j = i := by
          rintro ⟨j, rfl⟩
          exact Finset.mem_compl.mp hiC (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        simp only [hNo, ↓reduceDIte]
    rw [hBij, Fintype.card_pi, Nat.cast_prod]
    exact Finset.prod_coe_sort Sᶜ (fun i => (Fintype.card (V i) : ℝ))
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (T.card : ℝ) * (1 / ∏ i : I, (Fintype.card (V i) : ℝ)) = _
  rw [hFibCard, hProdSplit, hProdSEq]
  field_simp [hProdSPos.ne', hProdCPos.ne']

/-! ### 2. Exact Single-Firing Extractor & Uniform Stream Identity on a Finite Bernoulli Grid -/

/-- Canonical single-firing column indicator for site `x : F`. -/
def singleFireCol {F : Type*} [DecidableEq F] (x : F) : F → Bool :=
  fun y => decide (y = x)

/-- Predicate that a column `col : F → Bool` fires at a UNIQUE site. -/
def isSingleFireCol {F : Type*} (col : F → Bool) : Prop :=
  ∃ x : F, col x = true ∧ ∀ y : F, y ≠ x → col y = false

/-- Extracts the unique firing site of a single-firing column, or `none` otherwise. -/
noncomputable def sfSiteOfCol {F : Type*} (col : F → Bool) : Option F :=
  if h : isSingleFireCol col then some (Classical.choose h) else none

lemma isSingleFireCol_singleFireCol {F : Type*} [DecidableEq F] (x : F) :
    isSingleFireCol (singleFireCol x) :=
  ⟨x, by simp [singleFireCol], fun y hy => by simp [singleFireCol, hy]⟩

lemma sfSiteOfCol_singleFireCol {F : Type*} [DecidableEq F] (x : F) :
    sfSiteOfCol (singleFireCol x) = some x := by
  unfold sfSiteOfCol
  have h := isSingleFireCol_singleFireCol x
  simp only [h, ↓reduceDIte]
  congr 1
  have hSpec := Classical.choose_spec h
  have h1 := hSpec.1
  simpa [singleFireCol] using h1

lemma eq_singleFireCol_of_sfSiteOfCol_eq_some {F : Type*} [DecidableEq F]
    {col : F → Bool} {x : F} (h : sfSiteOfCol col = some x) :
    col = singleFireCol x := by
  unfold sfSiteOfCol at h
  by_cases hSF : isSingleFireCol col
  · simp only [hSF, ↓reduceDIte, Option.some.injEq] at h
    have hSpec := Classical.choose_spec hSF
    rw [h] at hSpec
    funext y
    by_cases hy : y = x
    · subst hy; simp [singleFireCol, hSpec.1]
    · simp [singleFireCol, hy, hSpec.2 y hy]
  · simp only [hSF, ↓reduceDIte, reduceCtorEq] at h

lemma sfSiteOfCol_eq_some_iff {F : Type*} [DecidableEq F] (col : F → Bool) (x : F) :
    sfSiteOfCol col = some x ↔ col = singleFireCol x :=
  ⟨eq_singleFireCol_of_sfSiteOfCol_eq_some, fun h => h ▸ sfSiteOfCol_singleFireCol x⟩

lemma sfSiteOfCol_eq_none_iff {F : Type*} (col : F → Bool) :
    sfSiteOfCol col = none ↔ ¬ isSingleFireCol col := by
  unfold sfSiteOfCol
  by_cases h : isSingleFireCol col
  · simp [h]
  · simp [h]

lemma bernWeight_singleFireCol {F : Type*} [Fintype F] [DecidableEq F]
    (p : ℝ) (x : F) :
    bernWeight (fun _ : F => p) (singleFireCol x) = p * (1 - p) ^ (Fintype.card F - 1) := by
  unfold bernWeight singleFireCol
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
  simp only [↓reduceIte, decide_true]
  congr 1
  have hRest : (∏ y ∈ Finset.univ.erase x, if decide (y = x) = true then p else 1 - p) =
      ∏ _y ∈ Finset.univ.erase x, (1 - p) :=
    Finset.prod_congr rfl fun y hy => by
      have hne : y ≠ x := (Finset.mem_erase.mp hy).1
      simp [hne]
  rw [hRest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]

/-- Ordered list of unique single-firing sites across ticks `0, 1, ..., L - 1` of a grid `g : F × Fin L → Bool`. -/
noncomputable def extractSF {F : Type*} (L : ℕ) (g : F × Fin L → Bool) : List F :=
  (List.finRange L).filterMap (fun t => sfSiteOfCol (fun x => g (x, t)))

/-- Length-`M` proposal stream extracted from `extractSF L g` and padded by fallback `fb : Fin M → F`. -/
noncomputable def streamOf {F : Type*} (L M : ℕ) (g : F × Fin L → Bool) (fb : Fin M → F) : Fin M → F :=
  fun i => if h : i.1 < (extractSF L g).length then (extractSF L g)[i.1]'h else fb i

/-- Single-firing tick indicator vector `π_sf L g : Fin L → Bool`. -/
noncomputable def sfTicksOf {F : Type*} (L : ℕ) (g : F × Fin L → Bool) : Fin L → Bool :=
  fun t => decide (isSingleFireCol (fun x => g (x, t)))

/-- Multi-firing predicate at tick `t` of a grid `g : F × Fin L → Bool`: at least two distinct sites fire! -/
def isMultiFireTick {F : Type*} {L : ℕ} (g : F × Fin L → Bool) (t : Fin L) : Prop :=
  ∃ x y : F, x ≠ y ∧ g (x, t) = true ∧ g (y, t) = true

lemma extractSF_zero {F : Type*} (g : F × Fin 0 → Bool) : extractSF 0 g = [] := by
  unfold extractSF; simp

lemma extractSF_succ {F : Type*} (L : ℕ) (g : F × Fin (L + 1) → Bool) :
    extractSF (L + 1) g =
      match sfSiteOfCol (fun x => g (x, 0)) with
      | none => extractSF L (fun p => g (p.1, p.2.succ))
      | some x₀ => x₀ :: extractSF L (fun p => g (p.1, p.2.succ)) := by
  unfold extractSF
  rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
  cases h0 : sfSiteOfCol (fun x => g (x, 0)) <;> rfl

lemma extractSF_add {F : Type*} (L₁ L₂ : ℕ) (g : F × Fin (L₁ + L₂) → Bool) :
    extractSF (L₁ + L₂) g =
      extractSF L₁ (fun p => g (p.1, Fin.castAdd L₂ p.2)) ++
      extractSF L₂ (fun p => g (p.1, Fin.natAdd L₁ p.2)) := by
  induction L₁ with
  | zero =>
    have h0 : extractSF 0 (fun p => g (p.1, Fin.castAdd L₂ p.2)) = [] := extractSF_zero _
    rw [h0, List.nil_append]
    unfold extractSF
    have hEqL : (List.finRange (0 + L₂)) = (List.finRange L₂).map (Fin.natAdd 0) := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      ext; simp
    rw [hEqL, List.filterMap_map]; rfl
  | succ L₁ ih =>
    have hSucc : (L₁ + 1) + L₂ = (L₁ + L₂) + 1 := by omega
    have hRange : List.finRange ((L₁ + 1) + L₂) =
        (⟨0, by omega⟩ : Fin ((L₁ + 1) + L₂)) ::
          (List.finRange (L₁ + L₂)).map (fun t => ⟨t.1 + 1, by omega⟩) := by
      refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
      cases i with
      | zero => ext; simp
      | succ j => ext; simp
    unfold extractSF at ih ⊢
    rw [hRange, List.filterMap_cons, List.filterMap_map]
    rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
    have hZeroEq : (⟨0, by omega⟩ : Fin ((L₁ + 1) + L₂)) = Fin.castAdd L₂ (0 : Fin (L₁ + 1)) := by
      ext; simp
    rw [hZeroEq]
    have hTail : (List.finRange (L₁ + L₂)).filterMap
          (fun t => sfSiteOfCol (fun x => g (x, ⟨t.1 + 1, by omega⟩))) =
        (List.finRange L₁).filterMap
          (fun t => sfSiteOfCol (fun x => g (x, Fin.castAdd L₂ t.succ))) ++
        (List.finRange L₂).filterMap
          (fun t => sfSiteOfCol (fun x => g (x, Fin.natAdd (L₁ + 1) t))) := by
      have hInst := ih (fun p => g (p.1, ⟨p.2.1 + 1, by omega⟩))
      convert hInst using 2
      · refine congrArg (List.filterMap · (List.finRange L₁)) (funext fun t => ?_)
        congr 1
      · refine congrArg (List.filterMap · (List.finRange L₂)) (funext fun t => ?_)
        congr 1; funext x; congr 1; exact Prod.ext rfl (Fin.ext (by show (L₁ + 1) + t.1 = (L₁ + t.1) + 1; omega))
    cases sfSiteOfCol (fun x => g (x, Fin.castAdd L₂ (0 : Fin (L₁ + 1)))) with
    | none => exact hTail
    | some x₀ => exact congrArg (x₀ :: ·) hTail

/-- Length of `extractSF L g` equals the exact single-firing tick count `bernHitCount Finset.univ (sfTicksOf L g)`! -/
lemma extractSF_length_eq_bernHitCount {F : Type*} (L : ℕ) (g : F × Fin L → Bool) :
    ((extractSF L g).length : ℝ) = bernHitCount Finset.univ (sfTicksOf L g) := by
  induction L with
  | zero =>
    rw [extractSF_zero, List.length_nil, Nat.cast_zero]
    unfold bernHitCount; simp
  | succ L ih =>
    rw [extractSF_succ]
    have hHitSucc : bernHitCount Finset.univ (sfTicksOf (L + 1) g) =
        bitReal (sfTicksOf (L + 1) g 0) + bernHitCount Finset.univ (sfTicksOf L (fun p => g (p.1, p.2.succ))) := by
      unfold bernHitCount
      rw [Fin.sum_univ_succ]; rfl
    rw [hHitSucc]
    cases h0 : sfSiteOfCol (fun x => g (x, 0)) with
    | none =>
      have hNotSF : ¬ isSingleFireCol (fun x => g (x, 0)) := (sfSiteOfCol_eq_none_iff _).mp h0
      have hBit0 : bitReal (sfTicksOf (L + 1) g 0) = 0 := by
        unfold sfTicksOf bitReal; simp [hNotSF]
      rw [hBit0, zero_add, ih]
    | some x₀ =>
      have hSF : isSingleFireCol (fun x => g (x, 0)) := by
        by_contra hNot
        have hN := (sfSiteOfCol_eq_none_iff _).mpr hNot
        rw [hN] at h0; cases h0
      have hBit1 : bitReal (sfTicksOf (L + 1) g 0) = 1 := by
        unfold sfTicksOf bitReal; simp [hSF]
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, hBit1, ih]; ring

/-- Every element of `extractSF L g` fired in `g` at some tick `t : Fin L`! -/
lemma mem_extractSF_implies_fires {F : Type*} [DecidableEq F] {L : ℕ} {g : F × Fin L → Bool} {x : F}
    (hx : x ∈ extractSF L g) : ∃ t : Fin L, g (x, t) = true := by
  unfold extractSF at hx
  rcases List.mem_filterMap.mp hx with ⟨t, _, ht⟩
  have hCol := eq_singleFireCol_of_sfSiteOfCol_eq_some ht
  refine ⟨t, ?_⟩
  have hEv := congrFun hCol x
  simpa [singleFireCol] using hEv

/-- Upper containment: if `i.1 < (extractSF L g).length`, then `streamOf L M g fb i` fired in `g`! -/
lemma streamOf_fires_of_lt_length {F : Type*} [DecidableEq F] {L M : ℕ}
    {g : F × Fin L → Bool} {fb : Fin M → F} {i : Fin M}
    (hi : i.1 < (extractSF L g).length) :
    ∃ t : Fin L, g (streamOf L M g fb i, t) = true := by
  unfold streamOf
  simp only [hi, ↓reduceDIte]
  exact mem_extractSF_implies_fires (List.getElem_mem hi)

/-- Lower containment: on a 2-block grid `F × Fin (L_lo + L_mid)`, if no tick in `Fin L_lo` multi-fires
    and `(extractSF L_lo left).length ≤ K ≤ M`, then EVERY site `x` firing in `Fin L_lo` appears among
    the first `K` entries of `streamOf (L_lo + L_mid) M g fb`! -/
theorem left_fire_mem_streamOf_of_noMulti {F : Type*} [DecidableEq F]
    {L_lo L_mid M K : ℕ} {g : F × Fin (L_lo + L_mid) → Bool} {fb : Fin M → F}
    (hNoMulti : ∀ t : Fin L_lo, ¬ isMultiFireTick (fun p => g (p.1, Fin.castAdd L_mid p.2)) t)
    (hLenLe : (extractSF L_lo (fun p => g (p.1, Fin.castAdd L_mid p.2))).length ≤ K)
    (hKM : K ≤ M)
    {x : F} (hFire : ∃ t : Fin L_lo, g (x, Fin.castAdd L_mid t) = true) :
    ∃ i : Fin M, i.1 < K ∧ streamOf (L_lo + L_mid) M g fb i = x := by
  rcases hFire with ⟨t, ht⟩
  set gL : F × Fin L_lo → Bool := fun p => g (p.1, Fin.castAdd L_mid p.2)
  have hSFCol : sfSiteOfCol (fun y => gL (y, t)) = some x := by
    rw [sfSiteOfCol_eq_some_iff]
    funext y
    by_cases hy : y = x
    · subst hy; simpa [singleFireCol] using ht
    · simp only [singleFireCol, hy, decide_false]
      cases hgy : gL (y, t)
      · rfl
      · exfalso; exact hNoMulti t ⟨x, y, Ne.symm hy, ht, hgy⟩
  have hxMemL : x ∈ extractSF L_lo gL :=
    List.mem_filterMap.mpr ⟨t, List.mem_finRange t, hSFCol⟩
  rcases List.mem_iff_getElem.mp hxMemL with ⟨idx, hIdxLen, hIdxEq⟩
  have hIdxK : idx < K := lt_of_lt_of_le hIdxLen hLenLe
  have hIdxM : idx < M := lt_of_lt_of_le hIdxK hKM
  refine ⟨⟨idx, hIdxM⟩, hIdxK, ?_⟩
  unfold streamOf
  have hExtAdd := extractSF_add L_lo L_mid g
  have hIdxTot : idx < (extractSF (L_lo + L_mid) g).length := by
    rw [hExtAdd, List.length_append]; dsimp only [gL] at hIdxLen; omega
  simp only [hIdxTot, ↓reduceDIte]
  have hGetEq : (extractSF (L_lo + L_mid) g)[idx]'hIdxTot = (extractSF L_lo gL)[idx]'hIdxLen := by
    simp only [hExtAdd]
    exact List.getElem_append_left hIdxLen
  rw [hGetEq, hIdxEq]

/-- **EXACT SINGLE-FIRING EXTRACTED STREAM UNIFORMITY (`bernGrid_streamOf_exact_unif`)**:
    Under `bernGrid(p) ⊗ Unif(Fin M → F)` on ANY nonempty finite `F`, for EVERY single-firing
    tick pattern `ξ : Fin L → Bool` and EVERY target vector `u : Fin M → F`,
    ```
      ℙ[sfTicksOf L g = ξ ∧ streamOf L M g fb = u] = bernWeight q_sf ξ * (1 / |F|^M) !
    ```
    ZERO total-variation error — conditioned on ANY tick pattern `ξ`, `streamOf L M g fb` is
    EXACTLY i.i.d. `Unif(F)`! -/
theorem bernGrid_streamOf_exact_unif {F : Type*} [Fintype F] [DecidableEq F]
    (hF : 0 < Fintype.card F) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (L M : ℕ) (ξ : Fin L → Bool) (u : Fin M → F),
      let q_sf : ℝ := (Fintype.card F : ℝ) * (p * (1 - p) ^ (Fintype.card F - 1))
      (∑ g : F × Fin L → Bool, ∑ fb : Fin M → F,
        if sfTicksOf L g = ξ ∧ streamOf L M g fb = u then
          bernWeight (fun _ : F × Fin L => p) g * (1 / ((Fintype.card F : ℝ) ^ M))
        else 0) =
      bernWeight (fun _ : Fin L => q_sf) ξ * (1 / ((Fintype.card F : ℝ) ^ M)) := by
  intro L
  have hFPos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr hF
  set w_sf : ℝ := p * (1 - p) ^ (Fintype.card F - 1)
  set q_sf : ℝ := (Fintype.card F : ℝ) * w_sf
  have hNonSFSum : (∑ col : F → Bool, if ¬ isSingleFireCol col then bernWeight (fun _ : F => p) col else 0) =
      1 - q_sf := by
    have hSplit : (∑ col : F → Bool, if isSingleFireCol col then bernWeight (fun _ : F => p) col else 0) +
        (∑ col : F → Bool, if ¬ isSingleFireCol col then bernWeight (fun _ : F => p) col else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      trans (∑ col : F → Bool, bernWeight (fun _ : F => p) col)
      · refine Finset.sum_congr rfl fun col _ => by by_cases h : isSingleFireCol col <;> simp [h]
      · exact sum_bernWeight _
    have hYes : (∑ col : F → Bool, if isSingleFireCol col then bernWeight (fun _ : F => p) col else 0) = q_sf := by
      have hB := bernProd_anySingleFire_prob_eq (F := F) hp0 hp1
      unfold FinProbSpace.probOf bernProdSpace at hB; dsimp only at hB
      dsimp only [q_sf, w_sf]; unfold isSingleFireCol
      exact hB
    linarith
  induction L with
  | zero =>
    intro M ξ u
    dsimp only
    have hB1 : bernWeight (fun _ : Fin 0 => q_sf) ξ = 1 := by unfold bernWeight; simp
    rw [hB1, one_mul]
    have hUniqG : (Finset.univ : Finset (F × Fin 0 → Bool)) = {fun p => Fin.elim0 p.2} := by
      ext g; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext ⟨_, t⟩; exact Fin.elim0 t
    rw [hUniqG, Finset.sum_singleton]
    have hBW : bernWeight (fun _ : F × Fin 0 => p) (fun p => Fin.elim0 p.2) = 1 := by
      unfold bernWeight
      exact Finset.prod_eq_one fun ⟨_, t⟩ _ => Fin.elim0 t
    have hSfEq : sfTicksOf 0 (fun p : F × Fin 0 => Fin.elim0 p.2) = ξ := funext fun t => Fin.elim0 t
    have hStrEq : ∀ fb : Fin M → F, streamOf 0 M (fun p => Fin.elim0 p.2) fb = fb := fun fb => by
      funext i; unfold streamOf; rw [extractSF_zero]; simp
    simp_rw [hBW, one_mul, hSfEq, hStrEq]
    rw [Finset.sum_eq_single u]
    · simp
    · intro fb _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ u)).elim
  | succ L ih =>
    intro M ξ u
    dsimp only
    -- Split `g : F × Fin (L + 1) → Bool` into `(col₀ : F → Bool, g' : F × Fin L → Bool)`!
    let eTick : Option (Fin L) ≃ Fin (L + 1) := {
      toFun := fun o => o.elim 0 Fin.succ
      invFun := fun t => Fin.cases none some t
      left_inv := fun o => by cases o <;> simp
      right_inv := fun t => by refine Fin.cases (by simp) (fun j => by simp) t
    }
    let eGrid : ((F → Bool) × (F × Fin L → Bool)) ≃ (F × Fin (L + 1) → Bool) := {
      toFun := fun p => fun xt => Fin.cases (p.1 xt.1) (fun t => p.2 (xt.1, t)) xt.2
      invFun := fun g => (fun x => g (x, 0), fun p => g (p.1, p.2.succ))
      left_inv := fun ⟨c0, g'⟩ => Prod.ext (funext fun x => rfl) (funext fun ⟨x, t⟩ => rfl)
      right_inv := fun g => funext fun ⟨x, t⟩ => Fin.cases rfl (fun _ => rfl) t
    }
    rw [← Equiv.sum_comp eGrid, Fintype.sum_prod_type]
    have hWFac : ∀ (c0 : F → Bool) (g' : F × Fin L → Bool),
        bernWeight (fun _ : F × Fin (L + 1) => p) (eGrid (c0, g')) =
        bernWeight (fun _ : F => p) c0 * bernWeight (fun _ : F × Fin L => p) g' := fun c0 g' => by
      unfold bernWeight
      rw [Fintype.prod_prod_type, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [Fin.prod_univ_succ]; rfl
    have hXiFac : bernWeight (fun _ : Fin (L + 1) => q_sf) ξ =
        (if ξ 0 = true then q_sf else 1 - q_sf) * bernWeight (fun _ : Fin L => q_sf) (fun t => ξ t.succ) := by
      unfold bernWeight; rw [Fin.prod_univ_succ]
    rw [hXiFac]
    set ξ' : Fin L → Bool := fun t => ξ t.succ
    have hSfIff : ∀ (c0 : F → Bool) (g' : F × Fin L → Bool),
        (sfTicksOf (L + 1) (eGrid (c0, g')) = ξ) ↔
          (decide (isSingleFireCol c0) = ξ 0 ∧ sfTicksOf L g' = ξ') := fun c0 g' => by
      constructor
      · intro hEq
        refine ⟨congrFun hEq 0, funext fun t => congrFun hEq t.succ⟩
      · rintro ⟨h0, h'⟩
        funext t
        refine Fin.cases h0 (fun j => congrFun h' j) t
    cases hXi0 : ξ 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hTerm : ∀ (c0 : F → Bool) (g' : F × Fin L → Bool) (fb : Fin M → F),
          (if sfTicksOf (L + 1) (eGrid (c0, g')) = ξ ∧ streamOf (L + 1) M (eGrid (c0, g')) fb = u then
            bernWeight (fun _ : F × Fin (L + 1) => p) (eGrid (c0, g')) * (1 / ((Fintype.card F : ℝ) ^ M))
          else 0) =
          (if ¬ isSingleFireCol c0 then bernWeight (fun _ : F => p) c0 else 0) *
          (if sfTicksOf L g' = ξ' ∧ streamOf L M g' fb = u then
            bernWeight (fun _ : F × Fin L => p) g' * (1 / ((Fintype.card F : ℝ) ^ M))
          else 0) := by
        intro c0 g' fb
        rw [hWFac c0 g']
        by_cases hSF : isSingleFireCol c0
        · have hNot : ¬ (sfTicksOf (L + 1) (eGrid (c0, g')) = ξ ∧ streamOf (L + 1) M (eGrid (c0, g')) fb = u) := by
            rintro ⟨h1, _⟩
            have h0 := ((hSfIff c0 g').mp h1).1
            rw [hXi0] at h0; simp [hSF] at h0
          rw [ite_eq_right_iff.mpr fun h => absurd h hNot,
              ite_eq_right_iff.mpr fun h => absurd h (not_not.mpr hSF), zero_mul]
        · have hNone : sfSiteOfCol c0 = none := (sfSiteOfCol_eq_none_iff c0).mpr hSF
          have hStr : streamOf (L + 1) M (eGrid (c0, g')) fb = streamOf L M g' fb := by
            funext i; unfold streamOf
            have hExt := extractSF_succ L (eGrid (c0, g'))
            have hC0 : (fun x => eGrid (c0, g') (x, 0)) = c0 := rfl
            have hG' : (fun p : F × Fin L => eGrid (c0, g') (p.1, p.2.succ)) = g' := rfl
            rw [hC0, hG', hNone] at hExt; dsimp only at hExt; rw [hExt]
          have hCondIff : (sfTicksOf (L + 1) (eGrid (c0, g')) = ξ ∧ streamOf (L + 1) M (eGrid (c0, g')) fb = u) ↔
              (sfTicksOf L g' = ξ' ∧ streamOf L M g' fb = u) := by
            rw [hSfIff, hXi0, hStr]
            simp [hSF]
          rw [ite_eq_left_iff.mpr fun h => absurd hSF h]
          by_cases hR : sfTicksOf L g' = ξ' ∧ streamOf L M g' fb = u
          · rw [ite_eq_left_iff.mpr fun h => absurd (hCondIff.mpr hR) h,
                ite_eq_left_iff.mpr fun h => absurd hR h]; ring
          · rw [ite_eq_right_iff.mpr fun h => absurd (hCondIff.mp h) hR,
                ite_eq_right_iff.mpr fun h => absurd h hR, mul_zero]
      simp_rw [hTerm, ← Finset.mul_sum, ← Finset.sum_mul, hNonSFSum, ih M ξ' u]
      ring
    | true =>
      simp only [↓reduceIte]
      -- Only single-firing columns `c0 = singleFireCol x₀` contribute!
      have hOnlySF : ∀ (c0 : F → Bool), ¬ isSingleFireCol c0 →
          (∑ g' : F × Fin L → Bool, ∑ fb : Fin M → F,
            if sfTicksOf (L + 1) (eGrid (c0, g')) = ξ ∧ streamOf (L + 1) M (eGrid (c0, g')) fb = u then
              bernWeight (fun _ : F × Fin (L + 1) => p) (eGrid (c0, g')) * (1 / ((Fintype.card F : ℝ) ^ M))
            else 0) = 0 := fun c0 hNot =>
        Finset.sum_eq_zero fun g' _ => Finset.sum_eq_zero fun fb _ =>
          ite_eq_right_iff.mpr fun ⟨h1, _⟩ => by
            have h0 := ((hSfIff c0 g').mp h1).1
            rw [hXi0] at h0; simp [hNot] at h0
      have hSumOverX :
          (∑ c0 : F → Bool, ∑ g' : F × Fin L → Bool, ∑ fb : Fin M → F,
            if sfTicksOf (L + 1) (eGrid (c0, g')) = ξ ∧ streamOf (L + 1) M (eGrid (c0, g')) fb = u then
              bernWeight (fun _ : F × Fin (L + 1) => p) (eGrid (c0, g')) * (1 / ((Fintype.card F : ℝ) ^ M))
            else 0) =
          ∑ x₀ : F, ∑ g' : F × Fin L → Bool, ∑ fb : Fin M → F,
            if sfTicksOf (L + 1) (eGrid (singleFireCol x₀, g')) = ξ ∧
                streamOf (L + 1) M (eGrid (singleFireCol x₀, g')) fb = u then
              bernWeight (fun _ : F × Fin (L + 1) => p) (eGrid (singleFireCol x₀, g')) * (1 / ((Fintype.card F : ℝ) ^ M))
            else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (singleFireCol (F := F))))]
        · rw [Finset.sum_image]
          intro x₁ _ x₂ _ hEq
          have hEv := congrFun hEq x₁
          simpa [singleFireCol] using hEv.symm
        · intro c0 _ hc0
          apply hOnlySF c0
          rintro ⟨x₀, hx1, hx2⟩
          apply hc0
          refine Finset.mem_image.mpr ⟨x₀, Finset.mem_univ _, ?_⟩
          funext y
          by_cases hy : y = x₀
          · subst hy; simp [singleFireCol, hx1]
          · simp [singleFireCol, hy, hx2 y hy]
      rw [hSumOverX]
      cases M with
      | zero =>
        have hTerm0 : ∀ (x₀ : F) (g' : F × Fin L → Bool) (fb : Fin 0 → F),
            (if sfTicksOf (L + 1) (eGrid (singleFireCol x₀, g')) = ξ ∧
                streamOf (L + 1) 0 (eGrid (singleFireCol x₀, g')) fb = u then
              bernWeight (fun _ : F × Fin (L + 1) => p) (eGrid (singleFireCol x₀, g')) * (1 / ((Fintype.card F : ℝ) ^ 0))
            else 0) =
            w_sf * (if sfTicksOf L g' = ξ' ∧ streamOf L 0 g' fb = u then
              bernWeight (fun _ : F × Fin L => p) g' * (1 / ((Fintype.card F : ℝ) ^ 0))
            else 0) := by
          intro x₀ g' fb
          rw [hWFac, bernWeight_singleFireCol]
          have hStr1 : streamOf (L + 1) 0 (eGrid (singleFireCol x₀, g')) fb = u := funext fun i => Fin.elim0 i
          have hStr2 : streamOf L 0 g' fb = u := funext fun i => Fin.elim0 i
          have hCondIff : (sfTicksOf (L + 1) (eGrid (singleFireCol x₀, g')) = ξ ∧
              streamOf (L + 1) 0 (eGrid (singleFireCol x₀, g')) fb = u) ↔
              (sfTicksOf L g' = ξ' ∧ streamOf L 0 g' fb = u) := by
            rw [hSfIff, hXi0, hStr1, hStr2]; simp [isSingleFireCol_singleFireCol x₀]
          by_cases hR : sfTicksOf L g' = ξ' ∧ streamOf L 0 g' fb = u
          · rw [ite_eq_left_iff.mpr fun h => absurd (hCondIff.mpr hR) h,
                ite_eq_left_iff.mpr fun h => absurd hR h]; dsimp only [w_sf]; ring
          · rw [ite_eq_right_iff.mpr fun h => absurd (hCondIff.mp h) hR,
                ite_eq_right_iff.mpr fun h => absurd h hR, mul_zero]
        simp_rw [hTerm0, ← Finset.mul_sum, ih 0 ξ' u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [q_sf]; ring
      | succ M' =>
        -- Split `fb : Fin (M' + 1) → F` via `Fin.consEquiv`!
        let eFb : (F × (Fin M' → F)) ≃ (Fin (M' + 1) → F) := Fin.consEquiv (fun _ => F)
        set u' : Fin M' → F := fun j => u j.succ
        have hStrSplit : ∀ (x₀ : F) (g' : F × Fin L → Bool) (fb0 : F) (fb' : Fin M' → F),
            (streamOf (L + 1) (M' + 1) (eGrid (singleFireCol x₀, g')) (eFb (fb0, fb')) = u) ↔
              (x₀ = u 0 ∧ streamOf L M' g' fb' = u') := by
          intro x₀ g' fb0 fb'
          have hExt : extractSF (L + 1) (eGrid (singleFireCol x₀, g')) = x₀ :: extractSF L g' := by
            have h := extractSF_succ L (eGrid (singleFireCol x₀, g'))
            have hC0 : (fun x => eGrid (singleFireCol x₀, g') (x, 0)) = singleFireCol x₀ := rfl
            have hG' : (fun p : F × Fin L => eGrid (singleFireCol x₀, g') (p.1, p.2.succ)) = g' := rfl
            rw [hC0, hG', sfSiteOfCol_singleFireCol] at h
            exact h
          constructor
          · intro hEq
            refine ⟨?_, funext fun j => ?_⟩
            · have h0 := congrFun hEq 0
              unfold streamOf at h0
              have hPos0 : (0 : ℕ) < (extractSF (L + 1) (eGrid (singleFireCol x₀, g'))).length := by
                rw [hExt]; simp
              simp only [Fin.val_zero, hPos0, ↓reduceDIte] at h0
              simpa [hExt] using h0
            · have hj := congrFun hEq j.succ
              unfold streamOf at hj ⊢
              have hLenIff : (j.succ.1 < (extractSF (L + 1) (eGrid (singleFireCol x₀, g'))).length) ↔
                  j.1 < (extractSF L g').length := by
                rw [hExt, List.length_cons, Fin.val_succ]; omega
              by_cases hLt : j.1 < (extractSF L g').length
              · have hLt1 : j.succ.1 < (extractSF (L + 1) (eGrid (singleFireCol x₀, g'))).length := hLenIff.mpr hLt
                simp only [hLt1, ↓reduceDIte] at hj
                simp only [hLt, ↓reduceDIte]
                simpa [hExt] using hj
              · have hNLt1 : ¬ (j.succ.1 < (extractSF (L + 1) (eGrid (singleFireCol x₀, g'))).length) :=
                  fun h => hLt (hLenIff.mp h)
                simp only [hNLt1, ↓reduceDIte] at hj
                simp only [hLt, ↓reduceDIte]
                simpa [eFb, Fin.consEquiv, Fin.cons_succ] using hj
          · rintro ⟨hx0, hEq'⟩
            funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · unfold streamOf
              have hPos0 : (0 : ℕ) < (extractSF (L + 1) (eGrid (singleFireCol x₀, g'))).length := by
                rw [hExt]; simp
              simp only [Fin.val_zero, hPos0, ↓reduceDIte]
              simpa [hExt] using hx0
            · have hj := congrFun hEq' j
              unfold streamOf at hj ⊢
              have hLenIff : (j.succ.1 < (extractSF (L + 1) (eGrid (singleFireCol x₀, g'))).length) ↔
                  j.1 < (extractSF L g').length := by
                rw [hExt, List.length_cons, Fin.val_succ]; omega
              by_cases hLt : j.1 < (extractSF L g').length
              · have hLt1 : j.succ.1 < (extractSF (L + 1) (eGrid (singleFireCol x₀, g'))).length := hLenIff.mpr hLt
                simp only [hLt, ↓reduceDIte] at hj
                simp only [hLt1, ↓reduceDIte]
                simpa [hExt] using hj
              · have hNLt1 : ¬ (j.succ.1 < (extractSF (L + 1) (eGrid (singleFireCol x₀, g'))).length) :=
                  fun h => hLt (hLenIff.mp h)
                simp only [hLt, ↓reduceDIte] at hj
                simp only [hNLt1, ↓reduceDIte]
                simpa [eFb, Fin.consEquiv, Fin.cons_succ] using hj
        -- Collapse `x₀` to `u 0`, sum freely over `fb0 : F`, and apply `ih M' ξ' u'`!
        rw [Finset.sum_eq_single (u 0)]
        · trans (∑ g' : F × Fin L → Bool, ∑ pFb : F × (Fin M' → F),
              if sfTicksOf (L + 1) (eGrid (singleFireCol (u 0), g')) = ξ ∧
                  streamOf (L + 1) (M' + 1) (eGrid (singleFireCol (u 0), g')) (eFb pFb) = u then
                bernWeight (fun _ : F × Fin (L + 1) => p) (eGrid (singleFireCol (u 0), g')) *
                  (1 / ((Fintype.card F : ℝ) ^ (M' + 1)))
              else 0)
          · refine Finset.sum_congr rfl fun g' _ => (Equiv.sum_comp eFb _).symm
          · simp_rw [Fintype.sum_prod_type]
            have hInner : ∀ (g' : F × Fin L → Bool) (fb0 : F) (fb' : Fin M' → F),
                (if sfTicksOf (L + 1) (eGrid (singleFireCol (u 0), g')) = ξ ∧
                    streamOf (L + 1) (M' + 1) (eGrid (singleFireCol (u 0), g')) (eFb (fb0, fb')) = u then
                  bernWeight (fun _ : F × Fin (L + 1) => p) (eGrid (singleFireCol (u 0), g')) *
                    (1 / ((Fintype.card F : ℝ) ^ (M' + 1)))
                else 0) =
                (w_sf / (Fintype.card F : ℝ)) *
                  (if sfTicksOf L g' = ξ' ∧ streamOf L M' g' fb' = u' then
                    bernWeight (fun _ : F × Fin L => p) g' * (1 / ((Fintype.card F : ℝ) ^ M'))
                  else 0) := by
              intro g' fb0 fb'
              rw [hWFac, bernWeight_singleFireCol]
              have hCond : (sfTicksOf (L + 1) (eGrid (singleFireCol (u 0), g')) = ξ ∧
                  streamOf (L + 1) (M' + 1) (eGrid (singleFireCol (u 0), g')) (eFb (fb0, fb')) = u) ↔
                  (sfTicksOf L g' = ξ' ∧ streamOf L M' g' fb' = u') := by
                rw [hSfIff, hXi0, hStrSplit]
                simp [isSingleFireCol_singleFireCol (u 0)]
              by_cases hR : sfTicksOf L g' = ξ' ∧ streamOf L M' g' fb' = u'
              · rw [ite_eq_left_iff.mpr fun h => absurd (hCond.mpr hR) h,
                    ite_eq_left_iff.mpr fun h => absurd hR h]
                dsimp only [w_sf]; rw [pow_succ]; field_simp [hFPos.ne']
              · rw [ite_eq_right_iff.mpr fun h => absurd (hCond.mp h) hR,
                    ite_eq_right_iff.mpr fun h => absurd h hR, mul_zero]
            simp_rw [hInner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
            rw [ih M' ξ' u']
            dsimp only [q_sf]; rw [pow_succ]; field_simp [hFPos.ne']
        · intro x₀ _ hne
          refine Finset.sum_eq_zero fun g' _ => Finset.sum_eq_zero fun fb _ => ?_
          have hFbEq : fb = eFb (eFb.symm fb) := (eFb.apply_symm_apply fb).symm
          refine ite_eq_right_iff.mpr fun ⟨_, hStr⟩ => ?_
          rw [hFbEq] at hStr
          exact (hne ((hStrSplit x₀ g' (eFb.symm fb).1 (eFb.symm fb).2).mp hStr).1).elim
        · intro h; exact (h (Finset.mem_univ (u 0))).elim

/-- **EXACT MARGINAL UNIFORMITY OF `streamOf` (`bernGrid_streamOf_marginal_eq_unif`)**:
    Summing `bernGrid_streamOf_exact_unif` over all tick patterns `ξ : Fin L → Bool` proves
    that `streamOf L M g fb` has **EXACT** `Unif(Fin M → F)` distribution (ZERO TV error!)! -/
theorem bernGrid_streamOf_marginal_eq_unif {F : Type*} [Fintype F] [DecidableEq F]
    (hF : 0 < Fintype.card F) (L M : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : Fin M → F) :
    (∑ g : F × Fin L → Bool, ∑ fb : Fin M → F,
      if streamOf L M g fb = u then
        bernWeight (fun _ : F × Fin L => p) g * (1 / ((Fintype.card F : ℝ) ^ M))
      else 0) =
    1 / ((Fintype.card F : ℝ) ^ M) := by
  set q_sf : ℝ := (Fintype.card F : ℝ) * (p * (1 - p) ^ (Fintype.card F - 1))
  have hPart : ∀ (g : F × Fin L → Bool) (fb : Fin M → F),
      (if streamOf L M g fb = u then
        bernWeight (fun _ : F × Fin L => p) g * (1 / ((Fintype.card F : ℝ) ^ M))
      else 0) =
      ∑ ξ : Fin L → Bool,
        if sfTicksOf L g = ξ ∧ streamOf L M g fb = u then
          bernWeight (fun _ : F × Fin L => p) g * (1 / ((Fintype.card F : ℝ) ^ M))
        else 0 := fun g fb => by
    rw [Finset.sum_eq_single (sfTicksOf L g)]
    · simp
    · intro ξ _ hne; exact ite_eq_right_iff.mpr fun ⟨h1, _⟩ => (hne h1.symm).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hPart]
  rw [Finset.sum_comm]
  have hSwap : (∑ g : F × Fin L → Bool, ∑ ξ : Fin L → Bool, ∑ fb : Fin M → F,
        if sfTicksOf L g = ξ ∧ streamOf L M g fb = u then
          bernWeight (fun _ : F × Fin L => p) g * (1 / ((Fintype.card F : ℝ) ^ M))
        else 0) =
      ∑ ξ : Fin L → Bool, ∑ g : F × Fin L → Bool, ∑ fb : Fin M → F,
        if sfTicksOf L g = ξ ∧ streamOf L M g fb = u then
          bernWeight (fun _ : F × Fin L => p) g * (1 / ((Fintype.card F : ℝ) ^ M))
        else 0 := Finset.sum_comm
  have hL : (∑ fb : Fin M → F, ∑ g : F × Fin L → Bool, ∑ ξ : Fin L → Bool,
        if sfTicksOf L g = ξ ∧ streamOf L M g fb = u then
          bernWeight (fun _ : F × Fin L => p) g * (1 / ((Fintype.card F : ℝ) ^ M))
        else 0) =
      ∑ ξ : Fin L → Bool, ∑ g : F × Fin L → Bool, ∑ fb : Fin M → F,
        if sfTicksOf L g = ξ ∧ streamOf L M g fb = u then
          bernWeight (fun _ : F × Fin L => p) g * (1 / ((Fintype.card F : ℝ) ^ M))
        else 0 := by
    rw [Finset.sum_comm]
    calc _ = ∑ g : F × Fin L → Bool, ∑ ξ : Fin L → Bool, ∑ fb : Fin M → F,
            if sfTicksOf L g = ξ ∧ streamOf L M g fb = u then
              bernWeight (fun _ : F × Fin L => p) g * (1 / ((Fintype.card F : ℝ) ^ M))
            else 0 := Finset.sum_congr rfl fun g _ => Finset.sum_comm
      _ = _ := hSwap
  rw [hL]
  simp_rw [bernGrid_streamOf_exact_unif hF hp0 hp1 L M _ u, ← Finset.sum_mul, sum_bernWeight, one_mul]

/-- **Multi-Firing Union Bound on a Finite Bernoulli Grid (`bernGrid_multiFire_prob_le`)**:
    On `bernProdSpace (fun _ : F × Fin L => p)`, the probability that ANY tick `t : Fin L` has
    two distinct firing sites is AT MOST `(L : ℝ) * ((Fintype.card F : ℝ) * p) ^ 2`! -/
theorem bernGrid_multiFire_prob_le {F : Type*} [Fintype F] [DecidableEq F]
    (L : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernProdSpace (fun _ : F × Fin L => p) (fun _ => hp0) (fun _ => hp1)).probOf
      (fun g => ∃ t : Fin L, isMultiFireTick g t) ≤
    (L : ℝ) * ((Fintype.card F : ℝ) * p) ^ 2 := by
  let μ := bernProdSpace (fun _ : F × Fin L => p) (fun _ => hp0) (fun _ => hp1)
  have hPair : ∀ (t : Fin L) (x y : F), x ≠ y →
      μ.probOf (fun g => g (x, t) = true ∧ g (y, t) = true) = p ^ 2 := by
    intro t x y hxy
    let e : Finset (F × Fin L) := {(x, t), (y, t)}
    have hNe : (x, t) ≠ (y, t) := fun h => hxy (congrArg Prod.fst h)
    have hMon := bernProdSpace_expect_monomial (fun _ : F × Fin L => p) (fun _ => hp0) (fun _ => hp1) e
    have hProdP : (∏ _i ∈ e, p) = p ^ 2 := by
      dsimp only [e]; rw [Finset.prod_pair hNe]; ring
    have hExpEq : μ.expect (fun g => ∏ i ∈ e, bitReal (g i)) =
        μ.probOf (fun g => g (x, t) = true ∧ g (y, t) = true) := by
      unfold FinProbSpace.expect FinProbSpace.probOf
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only [e]; rw [Finset.prod_pair hNe]
      by_cases hx : g (x, t) = true <;> by_cases hy : g (y, t) = true <;> simp [bitReal, hx, hy]
    rw [← hExpEq, hMon, hProdP]
  have hTick : ∀ t : Fin L, μ.probOf (fun g => isMultiFireTick g t) ≤ ((Fintype.card F : ℝ) * p) ^ 2 := by
    intro t
    have hSub : μ.probOf (fun g => isMultiFireTick g t) ≤
        μ.probOf (fun g => ∃ xy : F × F, xy.1 ≠ xy.2 ∧ g (xy.1, t) = true ∧ g (xy.2, t) = true) :=
      μ.probOf_mono fun g ⟨x, y, hxy, hx, hy⟩ => ⟨(x, y), hxy, hx, hy⟩
    refine le_trans hSub (le_trans (μ.probOf_exists_univ_le _) ?_)
    calc (∑ xy : F × F, μ.probOf (fun g => xy.1 ≠ xy.2 ∧ g (xy.1, t) = true ∧ g (xy.2, t) = true))
        ≤ ∑ xy : F × F, p ^ 2 := Finset.sum_le_sum fun ⟨x, y⟩ _ => by
          by_cases hxy : x ≠ y
          · have hEq : μ.probOf (fun g => x ≠ y ∧ g (x, t) = true ∧ g (y, t) = true) =
                μ.probOf (fun g => g (x, t) = true ∧ g (y, t) = true) :=
              le_antisymm (μ.probOf_mono fun _ h => h.2) (μ.probOf_mono fun _ h => ⟨hxy, h⟩)
            rw [hEq, hPair t x y hxy]
          · have hZ : μ.probOf (fun g => x ≠ y ∧ g (x, t) = true ∧ g (y, t) = true) = 0 := by
              unfold FinProbSpace.probOf
              exact Finset.sum_eq_zero fun g _ => by simp [hxy]
            rw [hZ]; exact sq_nonneg p
      _ = ((Fintype.card F : ℝ) * p) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]; ring
  calc μ.probOf (fun g => ∃ t : Fin L, isMultiFireTick g t)
      ≤ ∑ t : Fin L, μ.probOf (fun g => isMultiFireTick g t) := μ.probOf_exists_univ_le _
    _ ≤ ∑ _t : Fin L, ((Fintype.card F : ℝ) * p) ^ 2 := Finset.sum_le_sum fun t _ => hTick t
    _ = (L : ℝ) * ((Fintype.card F : ℝ) * p) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### 3. Exact Zero-TV-Error 3-Block Multi-Cell + Monotone-Coin Coupling to `rejAugKernel` -/

/-- Visit count of cell `c` across the `m₁`-step cell sequence `cOf : Fin m₁ → C`. -/
def cellVisitCount {m₁ : ℕ} {C : Type*} [DecidableEq C] (cOf : Fin m₁ → C) (c : C) : ℕ :=
  ((Finset.univ : Finset (Fin m₁)).filter fun s => cOf s = c).card

/-- Zero-based visit index of step `t : Fin m₁` among earlier visits to the same cell `cOf t`. -/
def visitIdx {m₁ : ℕ} {C : Type*} [DecidableEq C] (cOf : Fin m₁ → C) (t : Fin m₁) : Fin m₁ :=
  ⟨((Finset.univ : Finset (Fin m₁)).filter fun s => s.1 < t.1 ∧ cOf s = cOf t).card, by
    have hSub : ((Finset.univ : Finset (Fin m₁)).filter fun s => s.1 < t.1 ∧ cOf s = cOf t) ⊆
        Finset.univ.erase t := by
      intro s hs
      have hLt : s.1 < t.1 := (Finset.mem_filter.mp hs).2.1
      exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hLt; omega, Finset.mem_univ s⟩
    have hCard := Finset.card_le_card hSub
    rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin] at hCard
    have hPos : 0 < m₁ := Nat.lt_of_le_of_lt (Nat.zero_le _) t.2
    omega⟩

lemma visitIdx_lt_cellVisitCount {m₁ : ℕ} {C : Type*} [DecidableEq C]
    (cOf : Fin m₁ → C) (t : Fin m₁) :
    (visitIdx cOf t).1 < cellVisitCount cOf (cOf t) := by
  unfold visitIdx cellVisitCount
  dsimp only
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      fun ht => lt_irrefl t.1 (Finset.mem_filter.mp ht).2.1⟩
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.2⟩

/-- Injectivity of `t ↦ (cOf t, visitIdx cOf t)` on `Fin m₁`! -/
lemma visitIdx_pair_inj {m₁ : ℕ} {C : Type*} [DecidableEq C] (cOf : Fin m₁ → C) :
    Function.Injective (fun t : Fin m₁ => (cOf t, visitIdx cOf t)) := by
  intro t₁ t₂ hEq
  have hcEq : cOf t₁ = cOf t₂ := congrArg Prod.fst hEq
  have hvEq : (visitIdx cOf t₁).1 = (visitIdx cOf t₂).1 := congrArg (fun p => p.2.1) hEq
  rcases lt_trichotomy t₁.1 t₂.1 with hLt | hEqVal | hGt
  · exfalso
    have hCardLt : (visitIdx cOf t₁).1 < (visitIdx cOf t₂).1 := by
      unfold visitIdx; dsimp only
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨t₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLt, hcEq⟩,
          fun ht => lt_irrefl t₁.1 (Finset.mem_filter.mp ht).2.1⟩
      · intro s hs
        rcases (Finset.mem_filter.mp hs).2 with ⟨hsLt, hsC⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hsLt hLt, hsC.trans hcEq⟩
    omega
  · exact Fin.ext hEqVal
  · exfalso
    have hCardLt : (visitIdx cOf t₂).1 < (visitIdx cOf t₁).1 := by
      unfold visitIdx; dsimp only
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨t₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGt, hcEq.symm⟩,
          fun ht => lt_irrefl t₂.1 (Finset.mem_filter.mp ht).2.1⟩
      · intro s hs
        rcases (Finset.mem_filter.mp hs).2 with ⟨hsLt, hsC⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hsLt hGt, hsC.trans hcEq.symm⟩
    omega

/-- Surjectivity of `visitIdx`: every index `i < cellVisitCount cOf c` is attained by a step `t` visiting `c`! -/
lemma exists_step_of_lt_cellVisitCount {m₁ : ℕ} {C : Type*} [DecidableEq C]
    (cOf : Fin m₁ → C) (c : C) {i : ℕ} (hi : i < cellVisitCount cOf c) :
    ∃ t : Fin m₁, cOf t = c ∧ (visitIdx cOf t).1 = i := by
  let S : Finset (Fin m₁) := Finset.univ.filter fun t => cOf t = c
  let T : Finset ℕ := Finset.range (cellVisitCount cOf c)
  have hMap : Set.MapsTo (fun t : Fin m₁ => (visitIdx cOf t).1) (S : Set (Fin m₁)) (T : Set ℕ) := by
    intro t ht
    have hct : cOf t = c := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hct ▸ visitIdx_lt_cellVisitCount cOf t))
  have hInj : Set.InjOn (fun t : Fin m₁ => (visitIdx cOf t).1) (S : Set (Fin m₁)) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    have hc1 : cOf t₁ = c := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
    have hc2 : cOf t₂ = c := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
    exact visitIdx_pair_inj cOf (Prod.ext (hc1.trans hc2.symm) (Fin.ext hEq))
  have hCard : T.card ≤ S.card := by
    dsimp only [T, S, cellVisitCount]; rw [Finset.card_range]
  have hImgSub : S.image (fun t : Fin m₁ => (visitIdx cOf t).1) ⊆ T := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨t, htS, rfl⟩
    have hct : cOf t = c := (Finset.mem_filter.mp htS).2
    exact Finset.mem_range.mpr (hct ▸ visitIdx_lt_cellVisitCount cOf t)
  have hImgCard : T.card ≤ (S.image (fun t : Fin m₁ => (visitIdx cOf t).1)).card := by
    rw [Finset.card_image_of_injOn hInj]; exact hCard
  have hImgEq : S.image (fun t : Fin m₁ => (visitIdx cOf t).1) = T :=
    Finset.eq_of_subset_of_card_le hImgSub hImgCard
  have hiMem : i ∈ S.image (fun t : Fin m₁ => (visitIdx cOf t).1) :=
    hImgEq.symm ▸ Finset.mem_range.mpr hi
  rcases Finset.mem_image.mp hiMem with ⟨t, htS, htEq⟩
  exact ⟨t, (Finset.mem_filter.mp htS).2, htEq⟩

/-- Proposal-and-upper-coin-conditioned one-step transition weight for `rejAugKernel`. -/
noncomputable def rejAugTransGivenCoin {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R' k₀ t : ℕ)
    (c : C) (u : Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c})
    (pV : L_idx → ℝ) (pT : (Fin n × Fin n) → ℝ)
    (vHi : L_idx → Bool) (tHi : (Fin n × Fin n) → Bool)
    (aug next : RejAugState n L_idx) : ℝ :=
  let j := k₀ + t
  if aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
      (∀ c' ∈ spec.A_cur j, (aug.st.openSet ∩ spec.cellPts c').card ≠ 0) then
    (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
      ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
        ∑ vc : L_idx → Bool,
          condBernVecWeight pV (pVirtOfState spec j aug.st) vHi vc *
            ∑ tc : (Fin n × Fin n) → Bool,
              condBernVecWeight pT (pThinOfState spec j aug.st) tHi tc *
                (if next = rejAugStepState spec.linePts aug
                    (aug.st.openSet ∩ spec.cellPts c) (R' + 1) (fun r => (u r).1) fb vc tc
                  then (1 : ℝ) else 0)
  else
    if next.allProps = aug.allProps ∧ next.firstOpen = aug.firstOpen ∧
        next.anyExhaust = aug.anyExhaust then
      fullThreeBandTrans spec j aug.st next.st
    else 0

/-- Proposal-conditioned one-step transition weight (after averaging out `(vHi, tHi)`). -/
noncomputable def rejAugTransGivenCU {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R' k₀ t : ℕ)
    (c : C) (u : Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c})
    (aug next : RejAugState n L_idx) : ℝ :=
  let j := k₀ + t
  if aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
      (∀ c' ∈ spec.A_cur j, (aug.st.openSet ∩ spec.cellPts c').card ≠ 0) then
    (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
      ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
        ∑ vc : L_idx → Bool,
          bernWeight (pVirtOfState spec j aug.st) vc *
            ∑ tc : (Fin n × Fin n) → Bool,
              bernWeight (pThinOfState spec j aug.st) tc *
                (if next = rejAugStepState spec.linePts aug
                    (aug.st.openSet ∩ spec.cellPts c) (R' + 1) (fun r => (u r).1) fb vc tc
                  then (1 : ℝ) else 0)
  else
    if next.allProps = aug.allProps ∧ next.firstOpen = aug.firstOpen ∧
        next.anyExhaust = aug.anyExhaust then
      fullThreeBandTrans spec j aug.st next.st
    else 0

lemma rejAugTransGivenCoin_nonneg {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R' k₀ t : ℕ)
    (c : C) (u : Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c})
    {pV : L_idx → ℝ} (hpV0 : ∀ l, 0 ≤ pV l)
    {pT : (Fin n × Fin n) → ℝ} (hpT0 : ∀ v, 0 ≤ pT v)
    (vHi : L_idx → Bool) (tHi : (Fin n × Fin n) → Bool)
    (aug next : RejAugState n L_idx) :
    0 ≤ rejAugTransGivenCoin spec st₀ R' k₀ t c u pV pT vHi tHi aug next := by
  unfold rejAugTransGivenCoin; dsimp only
  split_ifs
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun fb _ => Finset.sum_nonneg fun vc _ => ?_)
    refine mul_nonneg (condBernVecWeight_nonneg hpV0 (fun l => (pVirtOfState_bounds spec _ aug.st l).1)
      (fun l => (pVirtOfState_bounds spec _ aug.st l).2) vHi vc) ?_
    refine Finset.sum_nonneg fun tc _ => mul_nonneg
      (condBernVecWeight_nonneg hpT0 (fun v => (pThinOfState_bounds spec _ aug.st v).1)
        (fun v => (pThinOfState_bounds spec _ aug.st v).2) tHi tc) ?_
    split_ifs <;> norm_num
  · exact (fullThreeBandKernel spec).nonneg (k₀ + t) aug.st next.st
  · exact le_rfl

private lemma sum_two_weights_indicator {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (w1 : α → ℝ) (w2 : β → ℝ) (hw1 : ∑ a, w1 a = 1) (hw2 : ∑ b, w2 b = 1) (f : α → β → γ) :
    (∑ c : γ, ∑ a : α, w1 a * ∑ b : β, w2 b * (if c = f a b then (1 : ℝ) else 0)) = 1 := by
  rw [Finset.sum_comm]
  have hA : ∀ a : α, (∑ c : γ, w1 a * ∑ b : β, w2 b * (if c = f a b then (1 : ℝ) else 0)) = w1 a := fun a => by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hB : ∀ b : β, (∑ c : γ, w2 b * (if c = f a b then (1 : ℝ) else 0)) = w2 b := fun b => by
      rw [← Finset.mul_sum, Finset.sum_eq_single (f a b)]
      · simp
      · intro c _ hne; exact ite_eq_right_iff.mpr fun h => (hne h).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl fun b _ => hB b, hw2, mul_one]
  rw [Finset.sum_congr rfl fun a _ => hA a, hw1]

lemma sum_rejAugTransGivenCoin_eq_one {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R' k₀ t : ℕ)
    (c : C) (hc : c ∈ spec.A_cur (k₀ + t))
    (u : Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c})
    (pV : L_idx → ℝ) (pT : (Fin n × Fin n) → ℝ)
    (vHi : L_idx → Bool) (tHi : (Fin n × Fin n) → Bool)
    (aug : RejAugState n L_idx) :
    ∑ next : RejAugState n L_idx,
      rejAugTransGivenCoin spec st₀ R' k₀ t c u pV pT vHi tHi aug next = 1 := by
  set j := k₀ + t
  by_cases hG : aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
      (∀ c' ∈ spec.A_cur j, (aug.st.openSet ∩ spec.cellPts c').card ≠ 0)
  · have hUnf : ∀ next, rejAugTransGivenCoin spec st₀ R' k₀ t c u pV pT vHi tHi aug next =
        (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
            ∑ vc : L_idx → Bool,
              condBernVecWeight pV (pVirtOfState spec j aug.st) vHi vc *
                ∑ tc : (Fin n × Fin n) → Bool,
                  condBernVecWeight pT (pThinOfState spec j aug.st) tHi tc *
                    (if next = rejAugStepState spec.linePts aug
                        (aug.st.openSet ∩ spec.cellPts c) (R' + 1) (fun r => (u r).1) fb vc tc
                      then (1 : ℝ) else 0) := fun next => by
      unfold rejAugTransGivenCoin; dsimp only; exact ite_eq_left_iff.mpr fun h => absurd hG h
    simp_rw [hUnf, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hIn : ∀ fb ∈ aug.st.openSet ∩ spec.cellPts c,
        (∑ next : RejAugState n L_idx, ∑ vc : L_idx → Bool,
          condBernVecWeight pV (pVirtOfState spec j aug.st) vHi vc *
            ∑ tc : (Fin n × Fin n) → Bool,
              condBernVecWeight pT (pThinOfState spec j aug.st) tHi tc *
                (if next = rejAugStepState spec.linePts aug
                    (aug.st.openSet ∩ spec.cellPts c) (R' + 1) (fun r => (u r).1) fb vc tc
                  then (1 : ℝ) else 0)) = 1 := fun fb _ =>
      sum_two_weights_indicator
        (condBernVecWeight pV (pVirtOfState spec j aug.st) vHi)
        (condBernVecWeight pT (pThinOfState spec j aug.st) tHi)
        (sum_condBernVecWeight _ _ _) (sum_condBernVecWeight _ _ _)
        (fun vc tc => rejAugStepState spec.linePts aug
          (aug.st.openSet ∩ spec.cellPts c) (R' + 1) (fun r => (u r).1) fb vc tc)
    rw [Finset.sum_congr rfl hIn, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hVPos : (0 : ℝ) < ((aug.st.openSet ∩ spec.cellPts c).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hG.2.2 c hc))
    field_simp [hVPos.ne']
  · have hUnf : ∀ next, rejAugTransGivenCoin spec st₀ R' k₀ t c u pV pT vHi tHi aug next =
        if next.allProps = aug.allProps ∧ next.firstOpen = aug.firstOpen ∧
            next.anyExhaust = aug.anyExhaust then
          fullThreeBandTrans spec j aug.st next.st
        else 0 := fun next => by
      unfold rejAugTransGivenCoin; dsimp only; exact ite_eq_right_iff.mpr fun h => absurd h hG
    simp_rw [hUnf]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun next : RejAugState n L_idx => next.st) (fun _ _ => Finset.mem_univ _)]
    have hFib : ∀ nextSt : FullProcessState n L_idx,
        (∑ next ∈ Finset.univ.filter (fun next : RejAugState n L_idx => next.st = nextSt),
          if next.allProps = aug.allProps ∧ next.firstOpen = aug.firstOpen ∧
              next.anyExhaust = aug.anyExhaust then
            fullThreeBandTrans spec j aug.st next.st else 0) =
        fullThreeBandTrans spec j aug.st nextSt := by
      intro nextSt
      let target : RejAugState n L_idx := ⟨nextSt, aug.allProps, aug.firstOpen, aug.anyExhaust⟩
      rw [Finset.sum_eq_single target]
      · simp [target]
      · intro next hMem hne
        have hst : next.st = nextSt := (Finset.mem_filter.mp hMem).2
        refine ite_eq_right_iff.mpr fun ⟨h1, h2, h3⟩ => ?_
        exfalso; apply hne
        cases next; dsimp only [target] at hst h1 h2 h3 ⊢; subst hst h1 h2 h3; rfl
      · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim
    simp_rw [hFib]
    exact (fullThreeBandKernel spec).sum_one j aug.st

/-- Averaging `rejAugTransGivenCoin` over `(vHi, tHi) ~ bernWeight pV × bernWeight pT` recovers
    `rejAugTransGivenCU` **IDENTICALLY**! -/
lemma sum_coin_rejAugTransGivenCoin_eq {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R' k₀ t : ℕ)
    (c : C) (u : Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c})
    (pV : L_idx → ℝ) (pT : (Fin n × Fin n) → ℝ)
    (aug next : RejAugState n L_idx) :
    (∑ vHi : L_idx → Bool, ∑ tHi : (Fin n × Fin n) → Bool,
      bernWeight pV vHi * bernWeight pT tHi *
        rejAugTransGivenCoin spec st₀ R' k₀ t c u pV pT vHi tHi aug next) =
    rejAugTransGivenCU spec st₀ R' k₀ t c u aug next := by
  set j := k₀ + t
  by_cases hG : aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
      (∀ c' ∈ spec.A_cur j, (aug.st.openSet ∩ spec.cellPts c').card ≠ 0)
  · have hLUnf : ∀ vHi tHi, rejAugTransGivenCoin spec st₀ R' k₀ t c u pV pT vHi tHi aug next =
        (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
            ∑ vc : L_idx → Bool,
              condBernVecWeight pV (pVirtOfState spec j aug.st) vHi vc *
                ∑ tc : (Fin n × Fin n) → Bool,
                  condBernVecWeight pT (pThinOfState spec j aug.st) tHi tc *
                    (if next = rejAugStepState spec.linePts aug
                        (aug.st.openSet ∩ spec.cellPts c) (R' + 1) (fun r => (u r).1) fb vc tc
                      then (1 : ℝ) else 0) := fun _ _ => by
      unfold rejAugTransGivenCoin; dsimp only; exact ite_eq_left_iff.mpr fun h => absurd hG h
    have hRUnf : rejAugTransGivenCU spec st₀ R' k₀ t c u aug next =
        (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
            ∑ vc : L_idx → Bool, bernWeight (pVirtOfState spec j aug.st) vc *
              ∑ tc : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec j aug.st) tc *
                (if next = rejAugStepState spec.linePts aug
                    (aug.st.openSet ∩ spec.cellPts c) (R' + 1) (fun r => (u r).1) fb vc tc
                  then (1 : ℝ) else 0) := by
      unfold rejAugTransGivenCU; dsimp only; exact ite_eq_left_iff.mpr fun h => absurd hG h
    simp_rw [hLUnf]; rw [hRUnf]
    have hPull : ∀ (vHi : L_idx → Bool) (tHi : (Fin n × Fin n) → Bool),
        bernWeight pV vHi * bernWeight pT tHi *
          ((1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
            ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
              ∑ vc : L_idx → Bool,
                condBernVecWeight pV (pVirtOfState spec j aug.st) vHi vc *
                  ∑ tc : (Fin n × Fin n) → Bool,
                    condBernVecWeight pT (pThinOfState spec j aug.st) tHi tc *
                      (if next = rejAugStepState spec.linePts aug
                          (aug.st.openSet ∩ spec.cellPts c) (R' + 1) (fun r => (u r).1) fb vc tc
                        then (1 : ℝ) else 0)) =
        (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
            ∑ vc : L_idx → Bool,
              (bernWeight pV vHi * condBernVecWeight pV (pVirtOfState spec j aug.st) vHi vc) *
                ∑ tc : (Fin n × Fin n) → Bool,
                  (bernWeight pT tHi * condBernVecWeight pT (pThinOfState spec j aug.st) tHi tc) *
                    (if next = rejAugStepState spec.linePts aug
                        (aug.st.openSet ∩ spec.cellPts c) (R' + 1) (fun r => (u r).1) fb vc tc
                      then (1 : ℝ) else 0) := by
      intro vHi tHi
      rw [← mul_assoc, mul_comm (bernWeight pV vHi * bernWeight pT tHi), mul_assoc]
      congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun fb _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun vc _ => ?_
      rw [← mul_assoc, mul_comm (bernWeight pV vHi * bernWeight pT tHi), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun tc _ => by ring
    simp_rw [hPull]
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have hSwap1 : ∀ fb ∈ aug.st.openSet ∩ spec.cellPts c,
        (∑ vHi : L_idx → Bool, ∑ tHi : (Fin n × Fin n) → Bool,
          ∑ vc : L_idx → Bool,
            (bernWeight pV vHi * condBernVecWeight pV (pVirtOfState spec j aug.st) vHi vc) *
              ∑ tc : (Fin n × Fin n) → Bool,
                (bernWeight pT tHi * condBernVecWeight pT (pThinOfState spec j aug.st) tHi tc) *
                  (if next = rejAugStepState spec.linePts aug
                      (aug.st.openSet ∩ spec.cellPts c) (R' + 1) (fun r => (u r).1) fb vc tc
                    then (1 : ℝ) else 0)) =
        ∑ vc : L_idx → Bool, bernWeight (pVirtOfState spec j aug.st) vc *
          ∑ tc : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec j aug.st) tc *
            (if next = rejAugStepState spec.linePts aug
                (aug.st.openSet ∩ spec.cellPts c) (R' + 1) (fun r => (u r).1) fb vc tc
              then (1 : ℝ) else 0) := by
      intro fb _
      have hVStep : ∀ vHi : L_idx → Bool,
          (∑ tHi : (Fin n × Fin n) → Bool, ∑ vc : L_idx → Bool,
            (bernWeight pV vHi * condBernVecWeight pV (pVirtOfState spec j aug.st) vHi vc) *
              ∑ tc : (Fin n × Fin n) → Bool,
                (bernWeight pT tHi * condBernVecWeight pT (pThinOfState spec j aug.st) tHi tc) *
                  (if next = rejAugStepState spec.linePts aug
                      (aug.st.openSet ∩ spec.cellPts c) (R' + 1) (fun r => (u r).1) fb vc tc
                    then (1 : ℝ) else 0)) =
          ∑ vc : L_idx → Bool,
            (bernWeight pV vHi * condBernVecWeight pV (pVirtOfState spec j aug.st) vHi vc) *
              ∑ tc : (Fin n × Fin n) → Bool,
                bernWeight (pThinOfState spec j aug.st) tc *
                  (if next = rejAugStepState spec.linePts aug
                      (aug.st.openSet ∩ spec.cellPts c) (R' + 1) (fun r => (u r).1) fb vc tc
                    then (1 : ℝ) else 0) := by
        intro vHi
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun vc _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun tc _ => ?_
        rw [← Finset.sum_mul]
        congr 1
        exact sum_bernWeight_mul_condBernVecWeight (fun v => (pThinOfState_bounds spec j aug.st v).1) tc
      simp_rw [hVStep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun vc _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      exact sum_bernWeight_mul_condBernVecWeight (fun l => (pVirtOfState_bounds spec j aug.st l).1) vc
    trans (∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
        ∑ vHi : L_idx → Bool, ∑ tHi : (Fin n × Fin n) → Bool,
          ∑ vc : L_idx → Bool,
            (bernWeight pV vHi * condBernVecWeight pV (pVirtOfState spec j aug.st) vHi vc) *
              ∑ tc : (Fin n × Fin n) → Bool,
                (bernWeight pT tHi * condBernVecWeight pT (pThinOfState spec j aug.st) tHi tc) *
                  (if next = rejAugStepState spec.linePts aug
                      (aug.st.openSet ∩ spec.cellPts c) (R' + 1) (fun r => (u r).1) fb vc tc
                    then (1 : ℝ) else 0))
    · rw [Finset.sum_comm]
      calc _ = ∑ vHi : L_idx → Bool, ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
                ∑ tHi : (Fin n × Fin n) → Bool, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    · exact Finset.sum_congr rfl hSwap1
  · set rhs : ℝ := if next.allProps = aug.allProps ∧ next.firstOpen = aug.firstOpen ∧
        next.anyExhaust = aug.anyExhaust then fullThreeBandTrans spec j aug.st next.st else 0
    have hLUnf : ∀ vHi tHi, rejAugTransGivenCoin spec st₀ R' k₀ t c u pV pT vHi tHi aug next = rhs := fun _ _ => by
      unfold rejAugTransGivenCoin; dsimp only; exact ite_eq_right_iff.mpr fun h => absurd h hG
    have hRUnf : rejAugTransGivenCU spec st₀ R' k₀ t c u aug next = rhs := by
      unfold rejAugTransGivenCU; dsimp only; exact ite_eq_right_iff.mpr fun h => absurd h hG
    simp_rw [hLUnf]; rw [hRUnf]
    have hIn : ∀ vHi : L_idx → Bool,
        (∑ tHi : (Fin n × Fin n) → Bool, bernWeight pV vHi * bernWeight pT tHi * rhs) =
        bernWeight pV vHi * rhs := fun vHi => by
      have h1 : ∀ tHi, bernWeight pV vHi * bernWeight pT tHi * rhs = bernWeight pT tHi * (bernWeight pV vHi * rhs) :=
        fun _ => by ring
      simp_rw [h1, ← Finset.sum_mul, sum_bernWeight, one_mul]
    simp_rw [hIn, ← Finset.sum_mul, sum_bernWeight, one_mul]

/-- Averaging `rejAugTransGivenCU` over `(c, u)` recovers `rejAugTrans` **IDENTICALLY**! -/
lemma sum_cu_rejAugTransGivenCU_eq {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R' k₀ t : ℕ)
    (hFNe : ∀ c ∈ spec.A_cur (k₀ + t), (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (aug next : RejAugState n L_idx) :
    (∑ c : {c : C // c ∈ spec.A_cur (k₀ + t)},
      spec.pCell (k₀ + t) c.1 *
        ((1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (R' + 1))) *
          ∑ u : Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
            rejAugTransGivenCU spec st₀ R' k₀ t c.1 u aug next)) =
    rejAugTrans spec st₀ (R' + 1) k₀ t aug next := by
  set j := k₀ + t
  by_cases hG : aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
      (∀ c' ∈ spec.A_cur j, (aug.st.openSet ∩ spec.cellPts c').card ≠ 0)
  · have hL : ∀ c : {c : C // c ∈ spec.A_cur j},
        spec.pCell j c.1 * ((1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (R' + 1))) *
          ∑ u : Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
            rejAugTransGivenCU spec st₀ R' k₀ t c.1 u aug next) =
        (fun c : C => spec.pCell j c * ((1 / (((st₀.openSet ∩ spec.cellPts c).card : ℝ) ^ (R' + 1))) *
          ∑ u : Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c},
            (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
                ∑ vc : L_idx → Bool, bernWeight (pVirtOfState spec j aug.st) vc *
                  ∑ tc : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec j aug.st) tc *
                    (if next = rejAugStepState spec.linePts aug (aug.st.openSet ∩ spec.cellPts c) (R' + 1)
                        (fun r => (u r).1) fb vc tc then (1 : ℝ) else 0))) c.1 := fun c => by
      congr 1; congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      unfold rejAugTransGivenCU; dsimp only; exact ite_eq_left_iff.mpr fun h => absurd hG h
    let F : C → ℝ := fun c => spec.pCell j c * ((1 / (((st₀.openSet ∩ spec.cellPts c).card : ℝ) ^ (R' + 1))) *
      ∑ u : Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c},
        (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
            ∑ vc : L_idx → Bool, bernWeight (pVirtOfState spec j aug.st) vc *
              ∑ tc : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec j aug.st) tc *
                (if next = rejAugStepState spec.linePts aug (aug.st.openSet ∩ spec.cellPts c) (R' + 1)
                    (fun r => (u r).1) fb vc tc then (1 : ℝ) else 0))
    have hR : rejAugTrans spec st₀ (R' + 1) k₀ t aug next = ∑ c ∈ spec.A_cur j, F c := by
      unfold rejAugTrans; dsimp only; exact ite_eq_left_iff.mpr fun h => absurd hG h
    rw [hR, Finset.sum_congr rfl fun c _ => hL c]
    exact Finset.sum_coe_sort (spec.A_cur j) F
  · set rhs : ℝ := if next.allProps = aug.allProps ∧ next.firstOpen = aug.firstOpen ∧
        next.anyExhaust = aug.anyExhaust then fullThreeBandTrans spec j aug.st next.st else 0
    have hLUnf : ∀ (c : {c : C // c ∈ spec.A_cur j})
        (u : Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
        rejAugTransGivenCU spec st₀ R' k₀ t c.1 u aug next = rhs := fun _ _ => by
      unfold rejAugTransGivenCU; dsimp only; exact ite_eq_right_iff.mpr fun h => absurd h hG
    have hRUnf : rejAugTrans spec st₀ (R' + 1) k₀ t aug next = rhs := by
      unfold rejAugTrans; dsimp only; exact ite_eq_right_iff.mpr fun h => absurd h hG
    simp_rw [hLUnf]; rw [hRUnf]
    have hEach : ∀ c : {c : C // c ∈ spec.A_cur j},
        (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (R' + 1))) *
          (∑ _u : Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}, rhs) = rhs := by
      intro c
      have hCardPos : (0 : ℝ) < ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) :=
        Nat.cast_pos.mpr (hFNe c.1 c.2).card_pos
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc]
      have hPowPos : (0 : ℝ) < ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (R' + 1) := pow_pos hCardPos _
      have hOne : (1 / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (R' + 1)) *
          ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (R' + 1) = 1 := by field_simp [hPowPos.ne']
      rw [hOne, one_mul]
    simp_rw [hEach, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort (spec.A_cur j) (fun c => spec.pCell j c), spec.hpSum j, one_mul]

/-- Exact finite sample space of the 3-block multi-cell Bernoulli-grid + monotone-coin coupling
    to `rejAugKernel` over window `[k₀, k₀ + m₁)` and full suffix `[k₀, k₀ + mFull]`. -/
structure GridRejSample {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R' k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (L_lo L_mid L_ext : {c : C // c ∈ A_win} → ℕ) where
  grid   : (c : {c : C // c ∈ A_win}) →
            ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} ×
              Fin ((L_lo c + L_mid c) + L_ext c) → Bool)
  fb1    : (c : {c : C // c ∈ A_win}) → (Fin m₁ → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
  fb2    : (c : {c : C // c ∈ A_win}) → (Fin (m₁ * R') → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
  cSeq   : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}
  virtHi : Fin m₁ → L_idx → Bool
  thinHi : Fin m₁ → (Fin n × Fin n) → Bool
  ω_aug  : Fin (mFull + 1) → RejAugState n L_idx

noncomputable instance instFintypeGridRejSample {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R' k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (L_lo L_mid L_ext : {c : C // c ∈ A_win} → ℕ) :
    Fintype (GridRejSample spec st₀ R' k₀ m₁ mFull A_win L_lo L_mid L_ext) :=
  Fintype.ofEquiv
    (((c : {c : C // c ∈ A_win}) →
        ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} ×
          Fin ((L_lo c + L_mid c) + L_ext c) → Bool)) ×
     ((c : {c : C // c ∈ A_win}) → (Fin m₁ → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})) ×
     ((c : {c : C // c ∈ A_win}) → (Fin (m₁ * R') → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})) ×
     ((t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}) ×
     (Fin m₁ → L_idx → Bool) ×
     (Fin m₁ → (Fin n × Fin n) → Bool) ×
     (Fin (mFull + 1) → RejAugState n L_idx))
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
      invFun := fun s => (s.grid, s.fb1, s.fb2, s.cSeq, s.virtHi, s.thinHi, s.ω_aug)
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }

/-- Fast one-shot expansion of `∑ s : GridRejSample ..., f s` without recursive `simp_rw [Fintype.sum_prod_type]`. -/
private lemma sum_GridRejSample {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R' k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid L_ext : {c : C // c ∈ A_win} → ℕ}
    (f : GridRejSample spec st₀ R' k₀ m₁ mFull A_win L_lo L_mid L_ext → ℝ) :
    (∑ s : GridRejSample spec st₀ R' k₀ m₁ mFull A_win L_lo L_mid L_ext, f s) =
      ∑ g, ∑ f1, ∑ f2, ∑ cs, ∑ vh, ∑ th, ∑ ω, f ⟨g, f1, f2, cs, vh, th, ω⟩ := by
  let T1 := (c : {c : C // c ∈ A_win}) →
    ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin ((L_lo c + L_mid c) + L_ext c) → Bool)
  let T2 := (c : {c : C // c ∈ A_win}) → (Fin m₁ → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
  let T3 := (c : {c : C // c ∈ A_win}) → (Fin (m₁ * R') → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
  let T4 := (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}
  let T5 := Fin m₁ → L_idx → Bool
  let T6 := Fin m₁ → (Fin n × Fin n) → Bool
  let T7 := Fin (mFull + 1) → RejAugState n L_idx
  let e : (T1 × T2 × T3 × T4 × T5 × T6 × T7) ≃
      GridRejSample spec st₀ R' k₀ m₁ mFull A_win L_lo L_mid L_ext :=
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
      invFun := fun s => (s.grid, s.fb1, s.fb2, s.cSeq, s.virtHi, s.thinHi, s.ω_aug)
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f1 _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f2 _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun cs _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun vh _ => ?_
  rw [Fintype.sum_prod_type]; rfl

/-- First-block slice `Fin (L_lo c + L_mid c)` of cell `c`'s 3-block Bernoulli grid. -/
def gridFirstBlock {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {A_win : Finset C} {L_lo L_mid L_ext : {c : C // c ∈ A_win} → ℕ}
    (grid : (c : {c : C // c ∈ A_win}) →
      ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} ×
        Fin ((L_lo c + L_mid c) + L_ext c) → Bool))
    (c : {c : C // c ∈ A_win}) :
    {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool :=
  fun p => grid c (p.1, Fin.castAdd (L_ext c) p.2)

/-- Extra-block slice `Fin (L_ext c)` of cell `c`'s 3-block Bernoulli grid. -/
def gridExtBlock {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {A_win : Finset C} {L_lo L_mid L_ext : {c : C // c ∈ A_win} → ℕ}
    (grid : (c : {c : C // c ∈ A_win}) →
      ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} ×
        Fin ((L_lo c + L_mid c) + L_ext c) → Bool))
    (c : {c : C // c ∈ A_win}) :
    {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_ext c) → Bool :=
  fun p => grid c (p.1, Fin.natAdd (L_lo c + L_mid c) p.2)

/-- Deterministic `(R' + 1)`-tuple of frozen proposals consumed at window step `t : Fin m₁`
    from per-cell uniform streams `(s1, s2)` indexed by `visitIdx`. -/
def stepProposalsOfStreams {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R' k₀ m₁ : ℕ} {A_win : Finset C}
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (s1 : (c : {c : C // c ∈ A_win}) → (Fin m₁ → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}))
    (s2 : (c : {c : C // c ∈ A_win}) → (Fin (m₁ * R') → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}))
    (cSeq : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)})
    (t : Fin m₁) :
    Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts (cSeq t).1} :=
  let cAct : {c : C // c ∈ A_win} := ⟨(cSeq t).1, hAWin t (cSeq t).2⟩
  let vi : Fin m₁ := visitIdx (fun s : Fin m₁ => (cSeq s).1) t
  Fin.cases (s1 cAct vi) (fun r : Fin R' =>
    s2 cAct ⟨vi.1 * R' + r.1, by
      have hv : vi.1 + 1 ≤ m₁ := vi.2
      have hr : r.1 < R' := r.2
      have hMul : (vi.1 + 1) * R' ≤ m₁ * R' := Nat.mul_le_mul_right R' hv
      nlinarith⟩)

/-- Extracted step proposals of a `GridRejSample`. -/
noncomputable def gridRejProposals {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R' k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid L_ext : {c : C // c ∈ A_win} → ℕ}
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (s : GridRejSample spec st₀ R' k₀ m₁ mFull A_win L_lo L_mid L_ext) (t : Fin m₁) :
    Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts (s.cSeq t).1} :=
  stepProposalsOfStreams hAWin
    (fun c => streamOf (L_lo c + L_mid c) m₁ (gridFirstBlock s.grid c) (s.fb1 c))
    (fun c => streamOf (L_ext c) (m₁ * R') (gridExtBlock s.grid c) (s.fb2 c))
    s.cSeq t

/-- Conditional `RejAugState` Markov kernel given `(uSeq, cSeq, virtHi, thinHi)` on `[0, m₁)` and
    standard `rejAugKernel` on `[m₁, mFull)`. -/
noncomputable def rejAugGivenKernel {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R' k₀ m₁ : ℕ)
    (pVirtHi : Fin m₁ → L_idx → ℝ) (hpV0 : ∀ t l, 0 ≤ pVirtHi t l)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ) (hpT0 : ∀ t v, 0 ≤ pThinHi t v)
    (cSeq : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)})
    (uSeq : (t : Fin m₁) → Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts (cSeq t).1})
    (virtHi : Fin m₁ → L_idx → Bool) (thinHi : Fin m₁ → (Fin n × Fin n) → Bool) :
    MarkovKernel (RejAugState n L_idx) where
  trans t aug next :=
    if ht : t < m₁ then
      rejAugTransGivenCoin spec st₀ R' k₀ t (cSeq ⟨t, ht⟩).1 (uSeq ⟨t, ht⟩)
        (pVirtHi ⟨t, ht⟩) (pThinHi ⟨t, ht⟩) (virtHi ⟨t, ht⟩) (thinHi ⟨t, ht⟩) aug next
    else
      rejAugTrans spec st₀ (R' + 1) k₀ t aug next
  nonneg t aug next := by
    by_cases ht : t < m₁
    · simp only [ht, ↓reduceDIte]
      exact rejAugTransGivenCoin_nonneg spec st₀ R' k₀ t _ _ (hpV0 ⟨t, ht⟩) (hpT0 ⟨t, ht⟩) _ _ aug next
    · simp only [ht, ↓reduceDIte]
      exact rejAugTrans_nonneg spec st₀ (R' + 1) k₀ t aug next
  sum_one t aug := by
    by_cases ht : t < m₁
    · simp only [ht, ↓reduceDIte]
      exact sum_rejAugTransGivenCoin_eq_one spec st₀ R' k₀ t _ (cSeq ⟨t, ht⟩).2 _ _ _ _ _ aug
    · simp only [ht, ↓reduceDIte]
      exact rejAugTrans_sum_one spec st₀ (R' + 1) k₀ t aug

/-- Exact finite probability space `gridRejProbSpace` coupling the 3-block Bernoulli grids,
    independent upper-envelope virtual/thinning coins, and `rejAugKernel` with ZERO TV error! -/
noncomputable def gridRejProbSpace {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R' k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (L_lo L_mid L_ext : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtHi : Fin m₁ → L_idx → ℝ) (hpV0 : ∀ t l, 0 ≤ pVirtHi t l) (hpV1 : ∀ t l, pVirtHi t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ) (hpT0 : ∀ t v, 0 ≤ pThinHi t v) (hpT1 : ∀ t v, pThinHi t v ≤ 1) :
    FinProbSpace (GridRejSample spec st₀ R' k₀ m₁ mFull A_win L_lo L_mid L_ext) where
  prob s :=
    (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (s.grid c)) *
    (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
    (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
    (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (s.cSeq t).1) *
    (∏ t : Fin m₁, bernWeight (pVirtHi t) (s.virtHi t)) *
    (∏ t : Fin m₁, bernWeight (pThinHi t) (s.thinHi t)) *
    pathWeight (rejAugGivenKernel spec st₀ R' k₀ m₁ pVirtHi hpV0 pThinHi hpT0
      s.cSeq (gridRejProposals hAWin s) s.virtHi s.thinHi) (initRejAugState st₀) mFull s.ω_aug
  prob_nonneg s := by
    have h1 : 0 ≤ ∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (s.grid c) :=
      Finset.prod_nonneg fun c _ => bernWeight_nonneg (fun _ => hpc0 c) (fun _ => hpc1 c) (s.grid c)
    have h2 : 0 ≤ ∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have h3 : 0 ≤ ∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R'))) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have h4 : 0 ≤ ∏ t : Fin m₁, spec.pCell (k₀ + t.1) (s.cSeq t).1 :=
      Finset.prod_nonneg fun t _ => spec.hp0 (k₀ + t.1) (s.cSeq t).1 (s.cSeq t).2
    have h5 : 0 ≤ ∏ t : Fin m₁, bernWeight (pVirtHi t) (s.virtHi t) :=
      Finset.prod_nonneg fun t _ => bernWeight_nonneg (hpV0 t) (hpV1 t) (s.virtHi t)
    have h6 : 0 ≤ ∏ t : Fin m₁, bernWeight (pThinHi t) (s.thinHi t) :=
      Finset.prod_nonneg fun t _ => bernWeight_nonneg (hpT0 t) (hpT1 t) (s.thinHi t)
    have h7 : 0 ≤ pathWeight (rejAugGivenKernel spec st₀ R' k₀ m₁ pVirtHi hpV0 pThinHi hpT0
        s.cSeq (gridRejProposals hAWin s) s.virtHi s.thinHi) (initRejAugState st₀) mFull s.ω_aug :=
      pathWeight_nonneg _ _ _ _
    positivity
  sum_prob := by
    rw [sum_GridRejSample]
    -- 1. Sum out `ω_aug` (= 1 via `markovPathSpace.sum_prob`)!
    have hSumAug :
        ∀ (g : (c : {c : C // c ∈ A_win}) →
            ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} ×
              Fin ((L_lo c + L_mid c) + L_ext c) → Bool))
          (f1 : (c : {c : C // c ∈ A_win}) → (Fin m₁ → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}))
          (f2 : (c : {c : C // c ∈ A_win}) → (Fin (m₁ * R') → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}))
          (cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)})
          (vh : Fin m₁ → L_idx → Bool) (th : Fin m₁ → (Fin n × Fin n) → Bool),
        (∑ ω : Fin (mFull + 1) → RejAugState n L_idx,
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtHi t) (vh t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) *
          pathWeight (rejAugGivenKernel spec st₀ R' k₀ m₁ pVirtHi hpV0 pThinHi hpT0 cs
            (gridRejProposals hAWin ⟨g, f1, f2, cs, vh, th, ω⟩) vh th) (initRejAugState st₀) mFull ω) =
        (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
        (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
        (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
        (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
        (∏ t : Fin m₁, bernWeight (pVirtHi t) (vh t)) *
        (∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) := by
      intro g f1 f2 cs vh th
      rw [← Finset.mul_sum]
      have hIndep : (∑ ω : Fin (mFull + 1) → RejAugState n L_idx,
          pathWeight (rejAugGivenKernel spec st₀ R' k₀ m₁ pVirtHi hpV0 pThinHi hpT0 cs
            (gridRejProposals hAWin ⟨g, f1, f2, cs, vh, th, ω⟩) vh th)
            (initRejAugState st₀) mFull ω) = 1 :=
        (markovPathSpace (rejAugGivenKernel spec st₀ R' k₀ m₁ pVirtHi hpV0 pThinHi hpT0 cs
          (stepProposalsOfStreams hAWin
            (fun c => streamOf (L_lo c + L_mid c) m₁ (gridFirstBlock g c) (f1 c))
            (fun c => streamOf (L_ext c) (m₁ * R') (gridExtBlock g c) (f2 c)) cs) vh th)
          (initRejAugState st₀) mFull).sum_prob
      rw [hIndep, mul_one]
    simp_rw [hSumAug]
    -- 2. Sum out `thinHi`, `virtHi`, `cSeq`, `fb2`, `fb1`, `grid` each = 1!
    have hThin1 : (∑ th : Fin m₁ → (Fin n × Fin n) → Bool, ∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) = 1 := by
      rw [← Fintype.prod_sum (fun t tc => bernWeight (pThinHi t) tc)]
      exact Finset.prod_eq_one fun t _ => sum_bernWeight _
    have hVirt1 : (∑ vh : Fin m₁ → L_idx → Bool, ∏ t : Fin m₁, bernWeight (pVirtHi t) (vh t)) = 1 := by
      rw [← Fintype.prod_sum (fun t vc => bernWeight (pVirtHi t) vc)]
      exact Finset.prod_eq_one fun t _ => sum_bernWeight _
    have hCS1 : (∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
        ∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) = 1 := by
      rw [← Fintype.prod_sum (fun (t : Fin m₁) (c : {c : C // c ∈ spec.A_cur (k₀ + t.1)}) => spec.pCell (k₀ + t.1) c.1)]
      exact Finset.prod_eq_one fun t _ => by
        rw [Finset.sum_coe_sort (spec.A_cur (k₀ + t.1)) (fun c => spec.pCell (k₀ + t.1) c), spec.hpSum]
    have hFb2 : (∑ _f2 : (c : {c : C // c ∈ A_win}) → (Fin (m₁ * R') → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
        ∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) = 1 := by
      rw [← Fintype.prod_sum (fun (c : {c : C // c ∈ A_win})
        (_f : Fin (m₁ * R') → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) =>
        1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))]
      refine Finset.prod_eq_one fun c _ => ?_
      have hPos : (0 : ℝ) < ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R') :=
        pow_pos (Nat.cast_pos.mpr (hFNe c.1 c.2).card_pos) _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
      field_simp [hPos.ne']
    have hFb1 : (∑ _f1 : (c : {c : C // c ∈ A_win}) → (Fin m₁ → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
        ∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) = 1 := by
      rw [← Fintype.prod_sum (fun (c : {c : C // c ∈ A_win})
        (_f : Fin m₁ → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) =>
        1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))]
      refine Finset.prod_eq_one fun c _ => ?_
      have hPos : (0 : ℝ) < ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁ :=
        pow_pos (Nat.cast_pos.mpr (hFNe c.1 c.2).card_pos) _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
      field_simp [hPos.ne']
    have hG1 : (∑ g : (c : {c : C // c ∈ A_win}) →
        ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} ×
          Fin ((L_lo c + L_mid c) + L_ext c) → Bool),
        ∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) = 1 := by
      rw [← Fintype.prod_sum (fun c gc => bernWeight (fun _ => p_c c) gc)]
      exact Finset.prod_eq_one fun c _ => sum_bernWeight _
    have hPeel : ∀ (g : (c : {c : C // c ∈ A_win}) →
        ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} ×
          Fin ((L_lo c + L_mid c) + L_ext c) → Bool)),
        (∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
          ∑ vh : Fin m₁ → L_idx → Bool, ∑ th : Fin m₁ → (Fin n × Fin n) → Bool,
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtHi t) (vh t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))) =
        (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
        (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
        (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) := by
      intro g
      have h1 : ∀ (cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}) (vh : Fin m₁ → L_idx → Bool),
          (∑ th : Fin m₁ → (Fin n × Fin n) → Bool,
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtHi t) (vh t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))) =
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtHi t) (vh t)) := fun cs vh => by
        rw [← Finset.mul_sum, hThin1, mul_one]
      have h2 : ∀ (cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}),
          (∑ vh : Fin m₁ → L_idx → Bool,
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtHi t) (vh t))) =
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) := fun cs => by
        rw [← Finset.mul_sum, hVirt1, mul_one]
      simp_rw [h1, h2]
      rw [← Finset.mul_sum, hCS1, mul_one]
    simp_rw [hPeel]
    refine (Finset.sum_congr rfl fun g _ => ?_).trans hG1
    have hPeel2 : (∑ _f1 : (c : {c : C // c ∈ A_win}) → (Fin m₁ → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
        ∑ _f2 : (c : {c : C // c ∈ A_win}) → (Fin (m₁ * R') → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R'))))) =
        ∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c) := by
      have hStep2 : ∀ (_f1 : (c : {c : C // c ∈ A_win}) → (Fin m₁ → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})),
          (∑ _f2 : (c : {c : C // c ∈ A_win}) → (Fin (m₁ * R') → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
            (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
            (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
            (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R'))))) =
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) := fun _ => by
        rw [← Finset.mul_sum, hFb2, mul_one]
      rw [Finset.sum_congr rfl fun f1 _ => hStep2 f1, ← Finset.mul_sum, hFb1, mul_one]
    exact hPeel2

/-- **Base-Marginal Projection of `gridRejProbSpace`**:
    Any event depending ONLY on `(grid, cSeq, virtHi, thinHi)` integrates out `(fb1, fb2, ω_aug)`
    identically to `1`, leaving the exact independent product law on `(grid, cSeq, virtHi, thinHi)`! -/
theorem gridRejProbSpace_marginal_base {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R' k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (L_lo L_mid L_ext : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtHi : Fin m₁ → L_idx → ℝ) (hpV0 : ∀ t l, 0 ≤ pVirtHi t l) (hpV1 : ∀ t l, pVirtHi t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ) (hpT0 : ∀ t v, 0 ≤ pThinHi t v) (hpT1 : ∀ t v, pThinHi t v ≤ 1)
    (E : ((c : {c : C // c ∈ A_win}) →
            ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} ×
              Fin ((L_lo c + L_mid c) + L_ext c) → Bool)) →
          ((t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}) →
          (Fin m₁ → L_idx → Bool) → (Fin m₁ → (Fin n × Fin n) → Bool) → Prop) :
    (gridRejProbSpace spec st₀ R' k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid L_ext
        p_c hpc0 hpc1 pVirtHi hpV0 hpV1 pThinHi hpT0 hpT1).probOf
      (fun s => E s.grid s.cSeq s.virtHi s.thinHi) =
    ∑ g, ∑ cs, ∑ vh, ∑ th,
      if E g cs vh th then
        (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
        (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
        (∏ t : Fin m₁, bernWeight (pVirtHi t) (vh t)) *
        (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
      else 0 := by
  unfold FinProbSpace.probOf gridRejProbSpace; dsimp only
  rw [sum_GridRejSample]
  -- Collapse `ω_aug` to `1`!
  have hAug : ∀ g f1 f2 cs vh th,
      (∑ ω : Fin (mFull + 1) → RejAugState n L_idx,
        if E g cs vh th then
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtHi t) (vh t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) *
          pathWeight (rejAugGivenKernel spec st₀ R' k₀ m₁ pVirtHi hpV0 pThinHi hpT0 cs
            (gridRejProposals hAWin ⟨g, f1, f2, cs, vh, th, ω⟩) vh th) (initRejAugState st₀) mFull ω
        else 0) =
      (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
      (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
      (if E g cs vh th then
        (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
        (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
        (∏ t : Fin m₁, bernWeight (pVirtHi t) (vh t)) *
        (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
      else 0) := by
    intro g f1 f2 cs vh th
    by_cases hE : E g cs vh th
    · simp only [hE, ↓reduceIte]
      rw [← Finset.mul_sum]
      have h1 : (∑ ω : Fin (mFull + 1) → RejAugState n L_idx,
          pathWeight (rejAugGivenKernel spec st₀ R' k₀ m₁ pVirtHi hpV0 pThinHi hpT0 cs
            (gridRejProposals hAWin ⟨g, f1, f2, cs, vh, th, ω⟩) vh th)
            (initRejAugState st₀) mFull ω) = 1 :=
        (markovPathSpace (rejAugGivenKernel spec st₀ R' k₀ m₁ pVirtHi hpV0 pThinHi hpT0 cs
          (stepProposalsOfStreams hAWin
            (fun c => streamOf (L_lo c + L_mid c) m₁ (gridFirstBlock g c) (f1 c))
            (fun c => streamOf (L_ext c) (m₁ * R') (gridExtBlock g c) (f2 c)) cs) vh th)
          (initRejAugState st₀) mFull).sum_prob
      rw [h1, mul_one]; ring
    · simp only [hE, ↓reduceIte, Finset.sum_const_zero, mul_zero]
  simp_rw [hAug]
  have hFb2 : (∑ _f2 : (c : {c : C // c ∈ A_win}) → (Fin (m₁ * R') → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
      ∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) = 1 := by
    rw [← Fintype.prod_sum (fun (c : {c : C // c ∈ A_win})
      (_f : Fin (m₁ * R') → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) =>
      1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))]
    refine Finset.prod_eq_one fun c _ => ?_
    have hPos : (0 : ℝ) < ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R') :=
      pow_pos (Nat.cast_pos.mpr (hFNe c.1 c.2).card_pos) _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
    field_simp [hPos.ne']
  have hFb1 : (∑ _f1 : (c : {c : C // c ∈ A_win}) → (Fin m₁ → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
      ∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) = 1 := by
    rw [← Fintype.prod_sum (fun (c : {c : C // c ∈ A_win})
      (_f : Fin m₁ → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) =>
      1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))]
    refine Finset.prod_eq_one fun c _ => ?_
    have hPos : (0 : ℝ) < ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁ :=
      pow_pos (Nat.cast_pos.mpr (hFNe c.1 c.2).card_pos) _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
    field_simp [hPos.ne']
  refine Finset.sum_congr rfl fun g _ => ?_
  have hInner :
      (∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
        ∑ vh : Fin m₁ → L_idx → Bool, ∑ th : Fin m₁ → (Fin n × Fin n) → Bool,
        (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
        (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
        (if E g cs vh th then
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtHi t) (vh t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
        else 0)) =
      (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
      (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
      (∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
        ∑ vh : Fin m₁ → L_idx → Bool, ∑ th : Fin m₁ → (Fin n × Fin n) → Bool,
        if E g cs vh th then
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtHi t) (vh t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
        else 0) := by simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hInner]
  have hPullF :
      (∑ _f1 : (c : {c : C // c ∈ A_win}) → (Fin m₁ → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
        ∑ _f2 : (c : {c : C // c ∈ A_win}) → (Fin (m₁ * R') → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
          (∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
            ∑ vh : Fin m₁ → L_idx → Bool, ∑ th : Fin m₁ → (Fin n × Fin n) → Bool,
            if E g cs vh th then
              (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
              (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
              (∏ t : Fin m₁, bernWeight (pVirtHi t) (vh t)) *
              (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
            else 0)) =
      (∑ _f1 : (c : {c : C // c ∈ A_win}) → (Fin m₁ → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
        ∑ _f2 : (c : {c : C // c ∈ A_win}) → (Fin (m₁ * R') → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R'))))) *
      (∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
        ∑ vh : Fin m₁ → L_idx → Bool, ∑ th : Fin m₁ → (Fin n × Fin n) → Bool,
        if E g cs vh th then
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtHi t) (vh t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
        else 0) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
  have hF12 : (∑ _f1 : (c : {c : C // c ∈ A_win}) → (Fin m₁ → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
      ∑ _f2 : (c : {c : C // c ∈ A_win}) → (Fin (m₁ * R') → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
        (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
        (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R'))))) = 1 := by
    refine (Finset.sum_congr rfl fun _ _ => ?_).trans hFb1
    rw [← Finset.mul_sum, hFb2, mul_one]
  rw [hPullF, hF12, one_mul]

/-- **EXACT ZERO-TV `rejAugKernel` MARGINAL THEOREM (`gridRejProbSpace_aug_marginal_eq`)**:
    Projecting `gridRejProbSpace` onto `s.ω_aug` reproduces
    `markovPathSpace (rejAugKernel spec st₀ (R' + 1) k₀) (initRejAugState st₀) mFull` **IDENTICALLY**! -/
theorem gridRejProbSpace_aug_marginal_eq {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R' k₀ m₁ mFull : ℕ) (hmLe : m₁ ≤ mFull) (A_win : Finset C)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (L_lo L_mid L_ext : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtHi : Fin m₁ → L_idx → ℝ) (hpV0 : ∀ t l, 0 ≤ pVirtHi t l) (hpV1 : ∀ t l, pVirtHi t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ) (hpT0 : ∀ t v, 0 ≤ pThinHi t v) (hpT1 : ∀ t v, pThinHi t v ≤ 1)
    (E : (Fin (mFull + 1) → RejAugState n L_idx) → Prop) :
    (gridRejProbSpace spec st₀ R' k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid L_ext
        p_c hpc0 hpc1 pVirtHi hpV0 hpV1 pThinHi hpT0 hpT1).probOf
      (fun s => E s.ω_aug) =
    (markovPathSpace (rejAugKernel spec st₀ (R' + 1) k₀) (initRejAugState st₀) mFull).probOf E := by
  -- Prove exact atom-by-atom marginal equality for every `ω : Fin (mFull + 1) → RejAugState n L_idx`!
  let CAct := {c : C // c ∈ A_win}
  let FCell : CAct → Type := fun c => {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}
  have hFCardPos : ∀ c : CAct, 0 < Fintype.card (FCell c) := fun c => by
    dsimp only [FCell]; rw [Fintype.card_coe]; exact (hFNe c.1 c.2).card_pos
  -- Step A: For fixed `(cSeq, uSeq, ω)`, averaging `pathWeight (rejAugGivenKernel ...)` over `(vh, th)`
  -- yields exact `pathWeightGivenCU`!
  let pathWeightGivenCU :
      (cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}) →
      ((t : Fin m₁) → Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts (cs t).1}) →
      (Fin (mFull + 1) → RejAugState n L_idx) → ℝ := fun cs us ω =>
    (if ω 0 = initRejAugState st₀ then (1 : ℝ) else 0) *
    (∏ t : Fin m₁, rejAugTransGivenCU spec st₀ R' k₀ t.1 (cs t).1 (us t)
      (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩)) *
    (∏ t : Fin (mFull - m₁), rejAugTrans spec st₀ (R' + 1) k₀ (m₁ + t.1)
      (ω ⟨m₁ + t.1, by omega⟩) (ω ⟨m₁ + t.1 + 1, by omega⟩))
  have hSplitPW : ∀ cs us vh th (ω : Fin (mFull + 1) → RejAugState n L_idx),
      pathWeight (rejAugGivenKernel spec st₀ R' k₀ m₁ pVirtHi hpV0 pThinHi hpT0 cs us vh th)
        (initRejAugState st₀) mFull ω =
      (if ω 0 = initRejAugState st₀ then (1 : ℝ) else 0) *
      (∏ t : Fin m₁, rejAugTransGivenCoin spec st₀ R' k₀ t.1 (cs t).1 (us t)
        (pVirtHi t) (pThinHi t) (vh t) (th t) (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩)) *
      (∏ t : Fin (mFull - m₁), rejAugTrans spec st₀ (R' + 1) k₀ (m₁ + t.1)
        (ω ⟨m₁ + t.1, by omega⟩) (ω ⟨m₁ + t.1 + 1, by omega⟩)) := by
    intro cs us vh th ω
    unfold pathWeight; rw [mul_assoc]; congr 1
    let eFin : Fin m₁ ⊕ Fin (mFull - m₁) ≃ Fin mFull :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmLe))
    rw [← Equiv.prod_comp eFin, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun t _ => ?_
      have htEq : (eFin (Sum.inl t)).1 = t.1 := rfl
      unfold rejAugGivenKernel; dsimp only
      have htLt : (eFin (Sum.inl t)).1 < m₁ := htEq ▸ t.2
      simp only [htLt, ↓reduceDIte]
      have hT : (⟨(eFin (Sum.inl t)).1, htLt⟩ : Fin m₁) = t := Fin.ext htEq
      have hC1 : (eFin (Sum.inl t)).castSucc = ⟨t.1, by omega⟩ := Fin.ext htEq
      have hC2 : (eFin (Sum.inl t)).succ = ⟨t.1 + 1, by omega⟩ := Fin.ext (by simp [htEq])
      rw [hC1, hC2]
      have hCong : ∀ (a b : Fin m₁), a = b →
          rejAugTransGivenCoin spec st₀ R' k₀ a.1 (cs a).1 (us a)
            (pVirtHi a) (pThinHi a) (vh a) (th a) (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩) =
          rejAugTransGivenCoin spec st₀ R' k₀ b.1 (cs b).1 (us b)
            (pVirtHi b) (pThinHi b) (vh b) (th b) (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩) := by
        rintro a _ rfl; rfl
      exact hCong ⟨(eFin (Sum.inl t)).1, htLt⟩ t hT
    · refine Finset.prod_congr rfl fun t _ => ?_
      have htEq : (eFin (Sum.inr t)).1 = m₁ + t.1 := rfl
      unfold rejAugGivenKernel; dsimp only
      have htNotLt : ¬ ((eFin (Sum.inr t)).1 < m₁) := by omega
      simp only [htNotLt, ↓reduceDIte]
      have hC1 : (eFin (Sum.inr t)).castSucc = ⟨m₁ + t.1, by omega⟩ := Fin.ext htEq
      have hC2 : (eFin (Sum.inr t)).succ = ⟨m₁ + t.1 + 1, by omega⟩ := Fin.ext (by simp [htEq])
      rw [hC1, hC2, htEq]
  have hAvgCoin : ∀ cs us ω,
      (∑ vh : Fin m₁ → L_idx → Bool, ∑ th : Fin m₁ → (Fin n × Fin n) → Bool,
        (∏ t : Fin m₁, bernWeight (pVirtHi t) (vh t)) *
        (∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) *
        pathWeight (rejAugGivenKernel spec st₀ R' k₀ m₁ pVirtHi hpV0 pThinHi hpT0 cs us vh th)
          (initRejAugState st₀) mFull ω) =
      pathWeightGivenCU cs us ω := by
    intro cs us ω
    simp_rw [hSplitPW]
    set initW := if ω 0 = initRejAugState st₀ then (1 : ℝ) else 0
    set tailW := ∏ t : Fin (mFull - m₁), rejAugTrans spec st₀ (R' + 1) k₀ (m₁ + t.1)
      (ω ⟨m₁ + t.1, by omega⟩) (ω ⟨m₁ + t.1 + 1, by omega⟩)
    have hRearr : ∀ (vh : Fin m₁ → L_idx → Bool) (th : Fin m₁ → (Fin n × Fin n) → Bool),
        (∏ t : Fin m₁, bernWeight (pVirtHi t) (vh t)) *
        (∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) *
        (initW * (∏ t : Fin m₁, rejAugTransGivenCoin spec st₀ R' k₀ t.1 (cs t).1 (us t)
          (pVirtHi t) (pThinHi t) (vh t) (th t) (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩)) * tailW) =
        (initW * tailW) * ∏ t : Fin m₁,
          (bernWeight (pVirtHi t) (vh t) * bernWeight (pThinHi t) (th t) *
            rejAugTransGivenCoin spec st₀ R' k₀ t.1 (cs t).1 (us t)
              (pVirtHi t) (pThinHi t) (vh t) (th t) (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩)) := by
      intro vh th
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
    simp_rw [hRearr, ← Finset.mul_sum]
    let eVT : (Fin m₁ → (L_idx → Bool) × ((Fin n × Fin n) → Bool)) ≃
        (Fin m₁ → L_idx → Bool) × (Fin m₁ → (Fin n × Fin n) → Bool) :=
      { toFun := fun f => (fun t => (f t).1, fun t => (f t).2)
        invFun := fun p t => (p.1 t, p.2 t)
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hProdSum :
        (∑ vh : Fin m₁ → L_idx → Bool, ∑ th : Fin m₁ → (Fin n × Fin n) → Bool,
          ∏ t : Fin m₁,
            (bernWeight (pVirtHi t) (vh t) * bernWeight (pThinHi t) (th t) *
              rejAugTransGivenCoin spec st₀ R' k₀ t.1 (cs t).1 (us t)
                (pVirtHi t) (pThinHi t) (vh t) (th t) (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩))) =
        ∏ t : Fin m₁, rejAugTransGivenCU spec st₀ R' k₀ t.1 (cs t).1 (us t)
          (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩) := by
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eVT]
      dsimp only [eVT]
      trans (∏ t : Fin m₁, ∑ p : (L_idx → Bool) × ((Fin n × Fin n) → Bool),
        bernWeight (pVirtHi t) p.1 * bernWeight (pThinHi t) p.2 *
          rejAugTransGivenCoin spec st₀ R' k₀ t.1 (cs t).1 (us t)
            (pVirtHi t) (pThinHi t) p.1 p.2 (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩))
      · exact (Fintype.prod_sum (fun (t : Fin m₁) (p : (L_idx → Bool) × ((Fin n × Fin n) → Bool)) =>
          bernWeight (pVirtHi t) p.1 * bernWeight (pThinHi t) p.2 *
            rejAugTransGivenCoin spec st₀ R' k₀ t.1 (cs t).1 (us t)
              (pVirtHi t) (pThinHi t) p.1 p.2 (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩))).symm
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type]
      exact sum_coin_rejAugTransGivenCoin_eq spec st₀ R' k₀ t.1 (cs t).1 (us t)
        (pVirtHi t) (pThinHi t) (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩)
    rw [hProdSum]; dsimp only [pathWeightGivenCU]; ring
  -- Step B: For fixed `(cSeq, ω)`, summing `(grid, fb1, fb2)` pushes `stepProposals` forward
  -- to EXACT uniform `∏ t : Fin m₁, 1 / |F_{c_t}|^{R' + 1}`!
  have hAvgGrid : ∀ (cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)})
      (ω : Fin (mFull + 1) → RejAugState n L_idx),
      (∑ g : (c : CAct) → (FCell c × Fin ((L_lo c + L_mid c) + L_ext c) → Bool),
        ∑ f1 : (c : CAct) → (Fin m₁ → FCell c),
          ∑ f2 : (c : CAct) → (Fin (m₁ * R') → FCell c),
            (∏ c : CAct, bernWeight (fun _ => p_c c) (g c)) *
            (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
            (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
            pathWeightGivenCU cs
              (stepProposalsOfStreams hAWin
                (fun c => streamOf (L_lo c + L_mid c) m₁ (gridFirstBlock g c) (f1 c))
                (fun c => streamOf (L_ext c) (m₁ * R') (gridExtBlock g c) (f2 c)) cs) ω) =
      ∑ us : (t : Fin m₁) → Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts (cs t).1},
        (∏ t : Fin m₁, (1 / (((st₀.openSet ∩ spec.cellPts (cs t).1).card : ℝ) ^ (R' + 1)))) *
          pathWeightGivenCU cs us ω := by
    intro cs ω
    -- First push `(g, f1, f2)` forward to `(s1, s2)` via `bernGrid_streamOf_marginal_eq_unif`!
    have hToStreams :
        (∑ g : (c : CAct) → (FCell c × Fin ((L_lo c + L_mid c) + L_ext c) → Bool),
          ∑ f1 : (c : CAct) → (Fin m₁ → FCell c),
            ∑ f2 : (c : CAct) → (Fin (m₁ * R') → FCell c),
              (∏ c : CAct, bernWeight (fun _ => p_c c) (g c)) *
              (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
              (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
              pathWeightGivenCU cs
                (stepProposalsOfStreams hAWin
                  (fun c => streamOf (L_lo c + L_mid c) m₁ (gridFirstBlock g c) (f1 c))
                  (fun c => streamOf (L_ext c) (m₁ * R') (gridExtBlock g c) (f2 c)) cs) ω) =
        ∑ s1 : (c : CAct) → (Fin m₁ → FCell c),
          ∑ s2 : (c : CAct) → (Fin (m₁ * R') → FCell c),
            (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
            (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
            pathWeightGivenCU cs (stepProposalsOfStreams hAWin s1 s2 cs) ω := by
      -- Fiberwise over `(s1, s2)`!
      let proj : ((c : CAct) → (FCell c × Fin ((L_lo c + L_mid c) + L_ext c) → Bool)) ×
          ((c : CAct) → (Fin m₁ → FCell c)) × ((c : CAct) → (Fin (m₁ * R') → FCell c)) →
          ((c : CAct) → (Fin m₁ → FCell c)) × ((c : CAct) → (Fin (m₁ * R') → FCell c)) :=
        fun t => (fun c => streamOf (L_lo c + L_mid c) m₁ (gridFirstBlock t.1 c) (t.2.1 c),
                  fun c => streamOf (L_ext c) (m₁ * R') (gridExtBlock t.1 c) (t.2.2 c))
      have hToProd3 :
          (∑ g : (c : CAct) → (FCell c × Fin ((L_lo c + L_mid c) + L_ext c) → Bool),
            ∑ f1 : (c : CAct) → (Fin m₁ → FCell c),
              ∑ f2 : (c : CAct) → (Fin (m₁ * R') → FCell c),
                (∏ c : CAct, bernWeight (fun _ => p_c c) (g c)) *
                (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
                (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
                pathWeightGivenCU cs
                  (stepProposalsOfStreams hAWin
                    (fun c => streamOf (L_lo c + L_mid c) m₁ (gridFirstBlock g c) (f1 c))
                    (fun c => streamOf (L_ext c) (m₁ * R') (gridExtBlock g c) (f2 c)) cs) ω) =
          ∑ x : ((c : CAct) → (FCell c × Fin ((L_lo c + L_mid c) + L_ext c) → Bool)) ×
              ((c : CAct) → (Fin m₁ → FCell c)) × ((c : CAct) → (Fin (m₁ * R') → FCell c)),
            (∏ c : CAct, bernWeight (fun _ => p_c c) (x.1 c)) *
            (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
            (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
            pathWeightGivenCU cs (stepProposalsOfStreams hAWin (proj x).1 (proj x).2 cs) ω := by
        symm; rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun g _ => Fintype.sum_prod_type _
      rw [hToProd3]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := proj)
        (fun _ _ => Finset.mem_univ _)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s2 _ => ?_
      rw [Finset.sum_filter]
      have hConst : ∀ x,
          (if proj x = (s1, s2) then
            (∏ c : CAct, bernWeight (fun _ => p_c c) (x.1 c)) *
            (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
            (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
            pathWeightGivenCU cs (stepProposalsOfStreams hAWin (proj x).1 (proj x).2 cs) ω
          else 0) =
          (if proj x = (s1, s2) then
            (∏ c : CAct, bernWeight (fun _ => p_c c) (x.1 c)) *
            (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
            (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R'))))
          else 0) * pathWeightGivenCU cs (stepProposalsOfStreams hAWin s1 s2 cs) ω := by
        intro x
        by_cases hp : proj x = (s1, s2)
        · rw [ite_eq_left_iff.mpr fun h => absurd hp h, ite_eq_left_iff.mpr fun h => absurd hp h, hp]
        · rw [ite_eq_right_iff.mpr fun h => absurd h hp, ite_eq_right_iff.mpr fun h => absurd h hp, zero_mul]
      trans (∑ a,
          (if proj a = (s1, s2) then
            (∏ c : CAct, bernWeight (fun _ => p_c c) (a.1 c)) *
            (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
            (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R'))))
          else 0) * pathWeightGivenCU cs (stepProposalsOfStreams hAWin s1 s2 cs) ω)
      · exact Finset.sum_congr rfl fun a _ => by convert hConst a
      rw [← Finset.sum_mul]
      congr 1
      -- Factor across `c : CAct` and split each cell's grid into `(gFirst c, gExt c)`!
      let eCell (c : CAct) :
          ((FCell c × Fin (L_lo c + L_mid c) → Bool) × (FCell c × Fin (L_ext c) → Bool)) ≃
          (FCell c × Fin ((L_lo c + L_mid c) + L_ext c) → Bool) :=
        (Equiv.sumArrowEquivProdArrow _ _ Bool).symm.trans
          (Equiv.arrowCongr
            ((Equiv.prodSumDistrib (FCell c) (Fin (L_lo c + L_mid c)) (Fin (L_ext c))).symm.trans
              (Equiv.prodCongr (Equiv.refl (FCell c)) finSumFinEquiv))
            (Equiv.refl Bool))
      let eAll : ((c : CAct) →
            ((FCell c × Fin (L_lo c + L_mid c) → Bool) × (FCell c × Fin (L_ext c) → Bool)) ×
            (Fin m₁ → FCell c) × (Fin (m₁ * R') → FCell c)) ≃
          (((c : CAct) → (FCell c × Fin ((L_lo c + L_mid c) + L_ext c) → Bool)) ×
            ((c : CAct) → (Fin m₁ → FCell c)) × ((c : CAct) → (Fin (m₁ * R') → FCell c))) :=
        { toFun := fun F => (fun c => eCell c (F c).1, fun c => (F c).2.1, fun c => (F c).2.2)
          invFun := fun t c => ((eCell c).symm (t.1 c), t.2.1 c, t.2.2 c)
          left_inv := fun F => funext fun c => by simp
          right_inv := fun ⟨g, f1, f2⟩ => Prod.ext (funext fun c => by simp) (Prod.ext rfl rfl) }
      rw [← Equiv.sum_comp eAll]
      have hPerCell : ∀ F,
          (if proj (eAll F) = (s1, s2) then
            (∏ c : CAct, bernWeight (fun _ => p_c c) ((eAll F).1 c)) *
            (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
            (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R'))))
          else 0) =
          ∏ c : CAct,
            ((if streamOf (L_lo c + L_mid c) m₁ (F c).1.1 (F c).2.1 = s1 c then
                bernWeight (fun _ => p_c c) (F c).1.1 * (1 / (((Fintype.card (FCell c) : ℝ) ^ m₁)))
              else 0) *
             (if streamOf (L_ext c) (m₁ * R') (F c).1.2 (F c).2.2 = s2 c then
                bernWeight (fun _ => p_c c) (F c).1.2 * (1 / (((Fintype.card (FCell c) : ℝ) ^ (m₁ * R'))))
              else 0)) := by
        intro F
        have hFirstEq : ∀ c : CAct, gridFirstBlock (eAll F).1 c = (F c).1.1 := fun c => by
          funext ⟨x, t⟩
          dsimp only [gridFirstBlock, eAll, eCell]
          have hInv : ((Equiv.prodSumDistrib (FCell c) (Fin (L_lo c + L_mid c)) (Fin (L_ext c))).symm.trans
              (Equiv.prodCongr (Equiv.refl (FCell c)) finSumFinEquiv)).symm (x, Fin.castAdd (L_ext c) t) =
              Sum.inl (x, t) := by
            apply Equiv.injective ((Equiv.prodSumDistrib (FCell c) (Fin (L_lo c + L_mid c)) (Fin (L_ext c))).symm.trans
              (Equiv.prodCongr (Equiv.refl (FCell c)) finSumFinEquiv))
            simp [finSumFinEquiv_apply_left]
          change (Equiv.sumArrowEquivProdArrow _ _ Bool).symm (F c).1 _ = (F c).1.1 (x, t)
          rw [hInv]; rfl
        have hExtEq : ∀ c : CAct, gridExtBlock (eAll F).1 c = (F c).1.2 := fun c => by
          funext ⟨x, t⟩
          dsimp only [gridExtBlock, eAll, eCell]
          have hInv : ((Equiv.prodSumDistrib (FCell c) (Fin (L_lo c + L_mid c)) (Fin (L_ext c))).symm.trans
              (Equiv.prodCongr (Equiv.refl (FCell c)) finSumFinEquiv)).symm (x, Fin.natAdd (L_lo c + L_mid c) t) =
              Sum.inr (x, t) := by
            apply Equiv.injective ((Equiv.prodSumDistrib (FCell c) (Fin (L_lo c + L_mid c)) (Fin (L_ext c))).symm.trans
              (Equiv.prodCongr (Equiv.refl (FCell c)) finSumFinEquiv))
            simp [finSumFinEquiv_apply_right]
          change (Equiv.sumArrowEquivProdArrow _ _ Bool).symm (F c).1 _ = (F c).1.2 (x, t)
          rw [hInv]; rfl
        have hWCell : ∀ c : CAct,
            bernWeight (fun _ => p_c c) ((eAll F).1 c) =
            bernWeight (fun _ => p_c c) (F c).1.1 * bernWeight (fun _ => p_c c) (F c).1.2 := fun c => by
          unfold bernWeight
          let eI := (Equiv.prodSumDistrib (FCell c) (Fin (L_lo c + L_mid c)) (Fin (L_ext c))).symm.trans
            (Equiv.prodCongr (Equiv.refl (FCell c)) finSumFinEquiv)
          rw [← Equiv.prod_comp eI, Fintype.prod_sum_type]
          congr 1
          · refine Finset.prod_congr rfl fun xt _ => ?_
            have hEv : (eAll F).1 c (eI (Sum.inl xt)) = (F c).1.1 xt := by
              change (Equiv.sumArrowEquivProdArrow _ _ Bool).symm (F c).1 (eI.symm (eI (Sum.inl xt))) = (F c).1.1 xt
              rw [Equiv.symm_apply_apply]; rfl
            rw [hEv]
          · refine Finset.prod_congr rfl fun xt _ => ?_
            have hEv : (eAll F).1 c (eI (Sum.inr xt)) = (F c).1.2 xt := by
              change (Equiv.sumArrowEquivProdArrow _ _ Bool).symm (F c).1 (eI.symm (eI (Sum.inr xt))) = (F c).1.2 xt
              rw [Equiv.symm_apply_apply]; rfl
            rw [hEv]
        have hProjIff : (proj (eAll F) = (s1, s2)) ↔
            ∀ c : CAct, streamOf (L_lo c + L_mid c) m₁ (F c).1.1 (F c).2.1 = s1 c ∧
                        streamOf (L_ext c) (m₁ * R') (F c).1.2 (F c).2.2 = s2 c := by
          constructor
          · intro hEq c
            refine ⟨?_, ?_⟩
            · have h1 := congrFun (congrArg Prod.fst hEq) c
              dsimp only [proj] at h1; rw [hFirstEq c] at h1; exact h1
            · have h2 := congrFun (congrArg Prod.snd hEq) c
              dsimp only [proj] at h2; rw [hExtEq c] at h2; exact h2
          · intro hAll
            refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
            · dsimp only [proj]; rw [hFirstEq c]; exact (hAll c).1
            · dsimp only [proj]; rw [hExtEq c]; exact (hAll c).2
        by_cases hp : proj (eAll F) = (s1, s2)
        · rw [ite_eq_left_iff.mpr fun h => absurd hp h]
          have hAll := hProjIff.mp hp
          have hRhs : (∏ c : CAct,
              ((if streamOf (L_lo c + L_mid c) m₁ (F c).1.1 (F c).2.1 = s1 c then
                  bernWeight (fun _ => p_c c) (F c).1.1 * (1 / (((Fintype.card (FCell c) : ℝ) ^ m₁)))
                else 0) *
               (if streamOf (L_ext c) (m₁ * R') (F c).1.2 (F c).2.2 = s2 c then
                  bernWeight (fun _ => p_c c) (F c).1.2 * (1 / (((Fintype.card (FCell c) : ℝ) ^ (m₁ * R'))))
                else 0))) =
              ∏ c : CAct,
                ((bernWeight (fun _ => p_c c) (F c).1.1 * bernWeight (fun _ => p_c c) (F c).1.2) *
                 (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁)) *
                 (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) := by
            refine Finset.prod_congr rfl fun c _ => ?_
            rw [ite_eq_left_iff.mpr fun h => absurd (hAll c).1 h,
                ite_eq_left_iff.mpr fun h => absurd (hAll c).2 h]
            have hCard : Fintype.card (FCell c) = (st₀.openSet ∩ spec.cellPts c.1).card := Fintype.card_coe _
            rw [hCard]; ring
          rw [hRhs, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          simp_rw [hWCell]
        · rw [ite_eq_right_iff.mpr fun h => absurd h hp]
          have hNotAll : ¬ ∀ c : CAct, streamOf (L_lo c + L_mid c) m₁ (F c).1.1 (F c).2.1 = s1 c ∧
              streamOf (L_ext c) (m₁ * R') (F c).1.2 (F c).2.2 = s2 c := fun h => hp (hProjIff.mpr h)
          push Not at hNotAll
          rcases hNotAll with ⟨c₀, hc₀⟩
          symm; refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
          by_cases h1 : streamOf (L_lo c₀ + L_mid c₀) m₁ (F c₀).1.1 (F c₀).2.1 = s1 c₀
          · have h2 := hc₀ h1
            rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
          · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
      simp_rw [hPerCell]
      rw [← Fintype.prod_sum (fun c (t : ((FCell c × Fin (L_lo c + L_mid c) → Bool) × (FCell c × Fin (L_ext c) → Bool)) ×
            (Fin m₁ → FCell c) × (Fin (m₁ * R') → FCell c)) =>
        (if streamOf (L_lo c + L_mid c) m₁ t.1.1 t.2.1 = s1 c then
            bernWeight (fun _ => p_c c) t.1.1 * (1 / (((Fintype.card (FCell c) : ℝ) ^ m₁)))
          else 0) *
        (if streamOf (L_ext c) (m₁ * R') t.1.2 t.2.2 = s2 c then
            bernWeight (fun _ => p_c c) t.1.2 * (1 / (((Fintype.card (FCell c) : ℝ) ^ (m₁ * R'))))
          else 0))]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hEx2 : ∀ g1 g2,
          (∑ p2 : (Fin m₁ → FCell c) × (Fin (m₁ * R') → FCell c),
            (if streamOf (L_lo c + L_mid c) m₁ g1 p2.1 = s1 c then
              bernWeight (fun _ => p_c c) g1 * (1 / (((Fintype.card (FCell c) : ℝ) ^ m₁)))
            else 0) *
            (if streamOf (L_ext c) (m₁ * R') g2 p2.2 = s2 c then
              bernWeight (fun _ => p_c c) g2 * (1 / (((Fintype.card (FCell c) : ℝ) ^ (m₁ * R'))))
            else 0)) =
          ∑ f1 : Fin m₁ → FCell c, ∑ f2 : Fin (m₁ * R') → FCell c,
            (if streamOf (L_lo c + L_mid c) m₁ g1 f1 = s1 c then
              bernWeight (fun _ => p_c c) g1 * (1 / (((Fintype.card (FCell c) : ℝ) ^ m₁)))
            else 0) *
            (if streamOf (L_ext c) (m₁ * R') g2 f2 = s2 c then
              bernWeight (fun _ => p_c c) g2 * (1 / (((Fintype.card (FCell c) : ℝ) ^ (m₁ * R'))))
            else 0) := fun _ _ => Fintype.sum_prod_type _
      simp_rw [hEx2]
      have hFactC :
          (∑ g1 : FCell c × Fin (L_lo c + L_mid c) → Bool,
            ∑ g2 : FCell c × Fin (L_ext c) → Bool,
              ∑ f1 : Fin m₁ → FCell c,
                ∑ f2 : Fin (m₁ * R') → FCell c,
                  (if streamOf (L_lo c + L_mid c) m₁ g1 f1 = s1 c then
                    bernWeight (fun _ => p_c c) g1 * (1 / (((Fintype.card (FCell c) : ℝ) ^ m₁)))
                  else 0) *
                  (if streamOf (L_ext c) (m₁ * R') g2 f2 = s2 c then
                    bernWeight (fun _ => p_c c) g2 * (1 / (((Fintype.card (FCell c) : ℝ) ^ (m₁ * R'))))
                  else 0)) =
          (∑ g1 : FCell c × Fin (L_lo c + L_mid c) → Bool, ∑ f1 : Fin m₁ → FCell c,
            if streamOf (L_lo c + L_mid c) m₁ g1 f1 = s1 c then
              bernWeight (fun _ => p_c c) g1 * (1 / (((Fintype.card (FCell c) : ℝ) ^ m₁)))
            else 0) *
          (∑ g2 : FCell c × Fin (L_ext c) → Bool, ∑ f2 : Fin (m₁ * R') → FCell c,
            if streamOf (L_ext c) (m₁ * R') g2 f2 = s2 c then
              bernWeight (fun _ => p_c c) g2 * (1 / (((Fintype.card (FCell c) : ℝ) ^ (m₁ * R'))))
            else 0) := by
        simp_rw [← Finset.mul_sum]
        have hSwap : ∀ g1 : FCell c × Fin (L_lo c + L_mid c) → Bool,
            (∑ g2 : FCell c × Fin (L_ext c) → Bool, ∑ f1 : Fin m₁ → FCell c,
              (if streamOf (L_lo c + L_mid c) m₁ g1 f1 = s1 c then
                bernWeight (fun _ => p_c c) g1 * (1 / (((Fintype.card (FCell c) : ℝ) ^ m₁)))
              else 0) *
              ∑ f2 : Fin (m₁ * R') → FCell c,
                if streamOf (L_ext c) (m₁ * R') g2 f2 = s2 c then
                  bernWeight (fun _ => p_c c) g2 * (1 / (((Fintype.card (FCell c) : ℝ) ^ (m₁ * R'))))
                else 0) =
            (∑ f1 : Fin m₁ → FCell c,
              if streamOf (L_lo c + L_mid c) m₁ g1 f1 = s1 c then
                bernWeight (fun _ => p_c c) g1 * (1 / (((Fintype.card (FCell c) : ℝ) ^ m₁)))
              else 0) *
            (∑ g2 : FCell c × Fin (L_ext c) → Bool, ∑ f2 : Fin (m₁ * R') → FCell c,
              if streamOf (L_ext c) (m₁ * R') g2 f2 = s2 c then
                bernWeight (fun _ => p_c c) g2 * (1 / (((Fintype.card (FCell c) : ℝ) ^ (m₁ * R'))))
              else 0) := fun g1 => by
          rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [hSwap, ← Finset.sum_mul]
      rw [hFactC,
          bernGrid_streamOf_marginal_eq_unif (hFCardPos c) (L_lo c + L_mid c) m₁ (hpc0 c) (hpc1 c) (s1 c),
          bernGrid_streamOf_marginal_eq_unif (hFCardPos c) (L_ext c) (m₁ * R') (hpc0 c) (hpc1 c) (s2 c)]
      have hCard : Fintype.card (FCell c) = (st₀.openSet ∩ spec.cellPts c.1).card := Fintype.card_coe _
      rw [hCard]
    rw [hToStreams]
    -- Now push uniform `(s1, s2)` forward to `stepProposalsOfStreams` via `unif_proj_inj_eq`!
    let I := (CAct × Fin m₁) ⊕ (CAct × Fin (m₁ * R'))
    let V : I → Type := fun i => FCell (Sum.elim Prod.fst Prod.fst i)
    let J := Fin m₁ × Fin (R' + 1)
    let φ : J → I := fun jr =>
      let cAct : CAct := ⟨(cs jr.1).1, hAWin jr.1 (cs jr.1).2⟩
      let vi : Fin m₁ := visitIdx (fun s : Fin m₁ => (cs s).1) jr.1
      Fin.cases (Sum.inl (cAct, vi)) (fun r : Fin R' =>
        Sum.inr (cAct, ⟨vi.1 * R' + r.1, by
          have hv : vi.1 + 1 ≤ m₁ := vi.2
          have hr : r.1 < R' := r.2
          have hMul : (vi.1 + 1) * R' ≤ m₁ * R' := Nat.mul_le_mul_right R' hv
          nlinarith⟩)) jr.2
    have hφInj : Function.Injective φ := by
      intro ⟨t₁, r₁⟩ ⟨t₂, r₂⟩ hEq
      refine Fin.cases (motive := fun r₁ => ∀ r₂, φ (t₁, r₁) = φ (t₂, r₂) → (t₁, r₁) = (t₂, r₂)) ?_ ?_ r₁ r₂ hEq
      · intro r₂
        refine Fin.cases (motive := fun r₂ => φ (t₁, 0) = φ (t₂, r₂) → (t₁, 0) = (t₂, r₂)) ?_ ?_ r₂
        · intro h
          dsimp only [φ] at h
          rw [Fin.cases_zero, Fin.cases_zero] at h
          injection h with hP
          have h1 : (⟨(cs t₁).1, hAWin t₁ (cs t₁).2⟩ : CAct) = ⟨(cs t₂).1, hAWin t₂ (cs t₂).2⟩ := congrArg Prod.fst hP
          have h2 : visitIdx (fun s : Fin m₁ => (cs s).1) t₁ = visitIdx (fun s : Fin m₁ => (cs s).1) t₂ :=
            congrArg Prod.snd hP
          have ht : t₁ = t₂ := visitIdx_pair_inj (fun s : Fin m₁ => (cs s).1)
            (Prod.ext (congrArg Subtype.val h1) h2)
          exact Prod.ext ht rfl
        · intro r₂' h
          dsimp only [φ] at h
          rw [Fin.cases_zero, Fin.cases_succ] at h
          cases h
      · intro r₁' r₂
        refine Fin.cases (motive := fun r₂ => φ (t₁, r₁'.succ) = φ (t₂, r₂) → (t₁, r₁'.succ) = (t₂, r₂)) ?_ ?_ r₂
        · intro h
          dsimp only [φ] at h
          rw [Fin.cases_succ, Fin.cases_zero] at h
          cases h
        · intro r₂' h
          dsimp only [φ] at h
          rw [Fin.cases_succ, Fin.cases_succ] at h
          injection h with hP
          have h1 : (⟨(cs t₁).1, hAWin t₁ (cs t₁).2⟩ : CAct) = ⟨(cs t₂).1, hAWin t₂ (cs t₂).2⟩ := congrArg Prod.fst hP
          have h2 : (visitIdx (fun s : Fin m₁ => (cs s).1) t₁).1 * R' + r₁'.1 =
              (visitIdx (fun s : Fin m₁ => (cs s).1) t₂).1 * R' + r₂'.1 :=
            congrArg (fun p : CAct × Fin (m₁ * R') => p.2.1) hP
          have hr1 : r₁'.1 < R' := r₁'.2
          have hr2 : r₂'.1 < R' := r₂'.2
          have hRPos : 0 < R' := Nat.lt_of_le_of_lt (Nat.zero_le _) hr1
          have hDiv1 : (visitIdx (fun s : Fin m₁ => (cs s).1) t₁).1 =
              ((visitIdx (fun s : Fin m₁ => (cs s).1) t₁).1 * R' + r₁'.1) / R' := by
            rw [mul_comm _ R', Nat.mul_add_div hRPos, Nat.div_eq_of_lt hr1, add_zero]
          have hDiv2 : (visitIdx (fun s : Fin m₁ => (cs s).1) t₂).1 =
              ((visitIdx (fun s : Fin m₁ => (cs s).1) t₂).1 * R' + r₂'.1) / R' := by
            rw [mul_comm _ R', Nat.mul_add_div hRPos, Nat.div_eq_of_lt hr2, add_zero]
          have hViEq : visitIdx (fun s : Fin m₁ => (cs s).1) t₁ = visitIdx (fun s : Fin m₁ => (cs s).1) t₂ :=
            Fin.ext (by rw [hDiv1, h2, ← hDiv2])
          have htEq : t₁ = t₂ := visitIdx_pair_inj (fun s : Fin m₁ => (cs s).1)
            (Prod.ext (congrArg Subtype.val h1) hViEq)
          have hrEq : r₁' = r₂' := Fin.ext (by rw [htEq] at h2; omega)
          exact Prod.ext htEq (congrArg Fin.succ hrEq)
    have hVPos : ∀ i : I, 0 < Fintype.card (V i) := fun i => by
      cases i with
      | inl p => exact hFCardPos p.1
      | inr p => exact hFCardPos p.1
    -- Equivalence between `(s1, s2)` and `(i : I) → V i`, and between `us` and `(jr : J) → V (φ jr)`!
    let eI : (((c : CAct) → (Fin m₁ → FCell c)) × ((c : CAct) → (Fin (m₁ * R') → FCell c))) ≃ ((i : I) → V i) :=
      { toFun := fun p i => Sum.casesOn i (fun q => p.1 q.1 q.2) (fun q => p.2 q.1 q.2)
        invFun := fun f => (fun c j => f (Sum.inl (c, j)), fun c j => f (Sum.inr (c, j)))
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => funext fun i => by cases i <;> rfl }
    have hVφEq : ∀ jr : J, V (φ jr) = {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts (cs jr.1).1} := fun ⟨t, r⟩ =>
      Fin.cases rfl (fun _ => rfl) r
    let eJ : ((t : Fin m₁) → Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts (cs t).1}) ≃
        ((jr : J) → V (φ jr)) :=
      { toFun := fun us jr => (hVφEq jr).symm ▸ us jr.1 jr.2
        invFun := fun u t r => (hVφEq (t, r)) ▸ u (t, r)
        left_inv := fun us => funext fun t => funext fun r => by
          cases r using Fin.cases <;> rfl
        right_inv := fun u => funext fun ⟨t, r⟩ => by
          cases r using Fin.cases <;> rfl }
    have hProjMatch : ∀ p, eJ (stepProposalsOfStreams hAWin p.1 p.2 cs) = fun jr : J => eI p (φ jr) := fun ⟨s1, s2⟩ => by
      funext ⟨t, r⟩
      cases r using Fin.cases <;> rfl
    have hProdI : (∏ i : I, (Fintype.card (V i) : ℝ)) =
        (∏ c : CAct, (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁)) *
        (∏ c : CAct, (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R'))) := by
      dsimp only [I]
      rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
      congr 1
      · refine Finset.prod_congr rfl fun c _ => ?_
        have hY : ∀ y : Fin m₁, (Fintype.card (V (Sum.inl (c, y))) : ℝ) =
            ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) := fun _ => by
          dsimp only [V, FCell]; exact_mod_cast Fintype.card_coe _
        rw [Finset.prod_congr rfl fun y _ => hY y, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · refine Finset.prod_congr rfl fun c _ => ?_
        have hY : ∀ y : Fin (m₁ * R'), (Fintype.card (V (Sum.inr (c, y))) : ℝ) =
            ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) := fun _ => by
          dsimp only [V, FCell]; exact_mod_cast Fintype.card_coe _
        rw [Finset.prod_congr rfl fun y _ => hY y, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hProdJ : (∏ jr : J, (Fintype.card (V (φ jr)) : ℝ)) =
        ∏ t : Fin m₁, (((st₀.openSet ∩ spec.cellPts (cs t).1).card : ℝ) ^ (R' + 1)) := by
      dsimp only [J]
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun t _ => ?_
      have hEachR : ∀ r : Fin (R' + 1), (Fintype.card (V (φ (t, r))) : ℝ) =
          ((st₀.openSet ∩ spec.cellPts (cs t).1).card : ℝ) := fun r => by
        cases r using Fin.cases
        · dsimp only [φ, V, FCell]; exact_mod_cast Fintype.card_coe _
        · dsimp only [φ, V, FCell]; exact_mod_cast Fintype.card_coe _
      simp_rw [hEachR, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    -- Fiberwise sum over `us` using `unif_proj_inj_eq`!
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eI.symm]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun f : (i : I) → V i => eJ.symm (fun jr : J => f (φ jr))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun us _ => ?_
    rw [Finset.sum_filter]
    have hWInv : (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
        (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) =
        1 / (∏ i : I, (Fintype.card (V i) : ℝ)) := by
      rw [hProdI, Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const_one,
        div_mul_div_comm, one_mul]
    have hWInvJ : (∏ t : Fin m₁, (1 / (((st₀.openSet ∩ spec.cellPts (cs t).1).card : ℝ) ^ (R' + 1)))) =
        1 / (∏ jr : J, (Fintype.card (V (φ jr)) : ℝ)) := by
      rw [hProdJ, Finset.prod_div_distrib, Finset.prod_const_one]
    have hStepEq : ∀ f : (i : I) → V i,
        (if eJ.symm (fun jr : J => f (φ jr)) = us then
          (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
          (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
          pathWeightGivenCU cs (stepProposalsOfStreams hAWin (eI.symm f).1 (eI.symm f).2 cs) ω
        else 0) =
        (if (fun jr : J => f (φ jr)) = eJ us then
          1 / (∏ i : I, (Fintype.card (V i) : ℝ)) else 0) * pathWeightGivenCU cs us ω := by
      intro f
      have hSP : stepProposalsOfStreams hAWin (eI.symm f).1 (eI.symm f).2 cs =
          eJ.symm (fun jr : J => f (φ jr)) := by
        apply eJ.injective
        rw [hProjMatch, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hIff : (eJ.symm (fun jr : J => f (φ jr)) = us) ↔ ((fun jr : J => f (φ jr)) = eJ us) :=
        ⟨fun h => h ▸ (eJ.apply_symm_apply _).symm, fun h => by rw [h, eJ.symm_apply_apply]⟩
      rw [hSP, hWInv]
      by_cases hc : (fun jr : J => f (φ jr)) = eJ us
      · rw [ite_eq_left_iff.mpr fun h => absurd (hIff.mpr hc) h,
            ite_eq_left_iff.mpr fun h => absurd hc h, hIff.mpr hc]
      · rw [ite_eq_right_iff.mpr fun h => absurd (hIff.mp h) hc,
            ite_eq_right_iff.mpr fun h => absurd h hc, zero_mul]
    simp_rw [hStepEq, ← Finset.sum_mul, unif_proj_inj_eq V hVPos φ hφInj (eJ us), hWInvJ]
  -- Step C: Assemble the atom-by-atom equality for every `ω : Fin (mFull + 1) → RejAugState n L_idx`!
  have hAtom : ∀ ω : Fin (mFull + 1) → RejAugState n L_idx,
      (∑ s : GridRejSample spec st₀ R' k₀ m₁ mFull A_win L_lo L_mid L_ext,
        if s.ω_aug = ω then
          (gridRejProbSpace spec st₀ R' k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid L_ext
            p_c hpc0 hpc1 pVirtHi hpV0 hpV1 pThinHi hpT0 hpT1).prob s
        else 0) =
      pathWeight (rejAugKernel spec st₀ (R' + 1) k₀) (initRejAugState st₀) mFull ω := by
    intro ω
    rw [sum_GridRejSample]
    -- Collapse the innermost sum over `ω'` to `ω`!
    have hColl : ∀ g f1 f2 cs vh th,
        (∑ ω' : Fin (mFull + 1) → RejAugState n L_idx,
          if ω' = ω then
            (gridRejProbSpace spec st₀ R' k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid L_ext
              p_c hpc0 hpc1 pVirtHi hpV0 hpV1 pThinHi hpT0 hpT1).prob ⟨g, f1, f2, cs, vh, th, ω'⟩
          else 0) =
        (∏ c : CAct, bernWeight (fun _ => p_c c) (g c)) *
        (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
        (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
        (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
        ((∏ t : Fin m₁, bernWeight (pVirtHi t) (vh t)) *
         (∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) *
         pathWeight (rejAugGivenKernel spec st₀ R' k₀ m₁ pVirtHi hpV0 pThinHi hpT0 cs
           (stepProposalsOfStreams hAWin
             (fun c => streamOf (L_lo c + L_mid c) m₁ (gridFirstBlock g c) (f1 c))
             (fun c => streamOf (L_ext c) (m₁ * R') (gridExtBlock g c) (f2 c)) cs) vh th)
           (initRejAugState st₀) mFull ω) := by
      intro g f1 f2 cs vh th
      rw [Finset.sum_eq_single ω]
      · simp only [↓reduceIte]; unfold gridRejProbSpace gridRejProposals; dsimp only; ring
      · intro ω' _ hne; exact ite_eq_right_iff.mpr fun h => (hne h).elim
      · intro h; exact (h (Finset.mem_univ ω)).elim
    simp_rw [hColl, ← Finset.mul_sum, hAvgCoin]
    -- Reorder `∑ g, ∑ f1, ∑ f2, ∑ cs` to `∑ cs, ∑ g, ∑ f1, ∑ f2` and apply `hAvgGrid`!
    have hSwapCS :
        (∑ g : (c : CAct) → (FCell c × Fin ((L_lo c + L_mid c) + L_ext c) → Bool),
          ∑ f1 : (c : CAct) → (Fin m₁ → FCell c),
            ∑ f2 : (c : CAct) → (Fin (m₁ * R') → FCell c),
              ∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
                (∏ c : CAct, bernWeight (fun _ => p_c c) (g c)) *
                (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
                (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
                (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
                pathWeightGivenCU cs
                  (stepProposalsOfStreams hAWin
                    (fun c => streamOf (L_lo c + L_mid c) m₁ (gridFirstBlock g c) (f1 c))
                    (fun c => streamOf (L_ext c) (m₁ * R') (gridExtBlock g c) (f2 c)) cs) ω) =
        ∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∑ g : (c : CAct) → (FCell c × Fin ((L_lo c + L_mid c) + L_ext c) → Bool),
            ∑ f1 : (c : CAct) → (Fin m₁ → FCell c),
              ∑ f2 : (c : CAct) → (Fin (m₁ * R') → FCell c),
                (∏ c : CAct, bernWeight (fun _ => p_c c) (g c)) *
                (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
                (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
                pathWeightGivenCU cs
                  (stepProposalsOfStreams hAWin
                    (fun c => streamOf (L_lo c + L_mid c) m₁ (gridFirstBlock g c) (f1 c))
                    (fun c => streamOf (L_ext c) (m₁ * R') (gridExtBlock g c) (f2 c)) cs) ω) := by
      have h1 : ∀ (g : (c : CAct) → (FCell c × Fin ((L_lo c + L_mid c) + L_ext c) → Bool))
          (f1 : (c : CAct) → (Fin m₁ → FCell c)),
          (∑ f2 : (c : CAct) → (Fin (m₁ * R') → FCell c),
            ∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
              (∏ c : CAct, bernWeight (fun _ => p_c c) (g c)) *
              (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
              (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
              (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
              pathWeightGivenCU cs
                (stepProposalsOfStreams hAWin
                  (fun c => streamOf (L_lo c + L_mid c) m₁ (gridFirstBlock g c) (f1 c))
                  (fun c => streamOf (L_ext c) (m₁ * R') (gridExtBlock g c) (f2 c)) cs) ω) =
          ∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
            ∑ f2 : (c : CAct) → (Fin (m₁ * R') → FCell c),
              (∏ c : CAct, bernWeight (fun _ => p_c c) (g c)) *
              (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
              (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
              (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
              pathWeightGivenCU cs
                (stepProposalsOfStreams hAWin
                  (fun c => streamOf (L_lo c + L_mid c) m₁ (gridFirstBlock g c) (f1 c))
                  (fun c => streamOf (L_ext c) (m₁ * R') (gridExtBlock g c) (f2 c)) cs) ω :=
        fun _ _ => Finset.sum_comm
      simp_rw [h1]
      have h2 : ∀ (g : (c : CAct) → (FCell c × Fin ((L_lo c + L_mid c) + L_ext c) → Bool)),
          (∑ f1 : (c : CAct) → (Fin m₁ → FCell c),
            ∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
              ∑ f2 : (c : CAct) → (Fin (m₁ * R') → FCell c),
                (∏ c : CAct, bernWeight (fun _ => p_c c) (g c)) *
                (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
                (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
                (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
                pathWeightGivenCU cs
                  (stepProposalsOfStreams hAWin
                    (fun c => streamOf (L_lo c + L_mid c) m₁ (gridFirstBlock g c) (f1 c))
                    (fun c => streamOf (L_ext c) (m₁ * R') (gridExtBlock g c) (f2 c)) cs) ω) =
          ∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
            ∑ f1 : (c : CAct) → (Fin m₁ → FCell c),
              ∑ f2 : (c : CAct) → (Fin (m₁ * R') → FCell c),
                (∏ c : CAct, bernWeight (fun _ => p_c c) (g c)) *
                (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ m₁))) *
                (∏ c : CAct, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R')))) *
                (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
                pathWeightGivenCU cs
                  (stepProposalsOfStreams hAWin
                    (fun c => streamOf (L_lo c + L_mid c) m₁ (gridFirstBlock g c) (f1 c))
                    (fun c => streamOf (L_ext c) (m₁ * R') (gridExtBlock g c) (f2 c)) cs) ω :=
        fun _ => Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun cs _ => ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f1 _ => Finset.sum_congr rfl fun f2 _ => by ring
    rw [hSwapCS]
    simp_rw [hAvgGrid]
    -- Collapse `∑ cs, ∑ us` step-by-step via `Fintype.prod_sum` + `sum_cu_rejAugTransGivenCU_eq`!
    set initW := if ω 0 = initRejAugState st₀ then (1 : ℝ) else 0
    set tailW := ∏ t : Fin (mFull - m₁), rejAugTrans spec st₀ (R' + 1) k₀ (m₁ + t.1)
      (ω ⟨m₁ + t.1, by omega⟩) (ω ⟨m₁ + t.1 + 1, by omega⟩)
    let StepChoice (t : Fin m₁) := Σ c : {c : C // c ∈ spec.A_cur (k₀ + t.1)},
      (Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    have hToSigma :
        (∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          ∑ us : (t : Fin m₁) → Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts (cs t).1},
            (∏ t : Fin m₁, (1 / (((st₀.openSet ∩ spec.cellPts (cs t).1).card : ℝ) ^ (R' + 1)))) *
              pathWeightGivenCU cs us ω) =
        (initW * tailW) *
          ∑ F : (t : Fin m₁) → StepChoice t,
            ∏ t : Fin m₁,
              spec.pCell (k₀ + t.1) (F t).1.1 *
                (1 / (((st₀.openSet ∩ spec.cellPts (F t).1.1).card : ℝ) ^ (R' + 1))) *
                rejAugTransGivenCU spec st₀ R' k₀ t.1 (F t).1.1 (F t).2
                  (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩) := by
      let eSig : ((t : Fin m₁) → StepChoice t) ≃
          Σ cs : ((t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}),
            ((t : Fin m₁) → Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts (cs t).1}) :=
        { toFun := fun F => ⟨fun t => (F t).1, fun t => (F t).2⟩
          invFun := fun ⟨cs, us⟩ t => ⟨cs t, us t⟩
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [Finset.mul_sum, ← Equiv.sum_comp eSig.symm, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun cs _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun us _ => ?_
      have hEv : (∏ t : Fin m₁,
          spec.pCell (k₀ + t.1) (eSig.symm ⟨cs, us⟩ t).1.1 *
            (1 / (((st₀.openSet ∩ spec.cellPts (eSig.symm ⟨cs, us⟩ t).1.1).card : ℝ) ^ (R' + 1))) *
            rejAugTransGivenCU spec st₀ R' k₀ t.1 (eSig.symm ⟨cs, us⟩ t).1.1 (eSig.symm ⟨cs, us⟩ t).2
              (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩)) =
        ∏ t : Fin m₁,
          spec.pCell (k₀ + t.1) (cs t).1 *
            (1 / (((st₀.openSet ∩ spec.cellPts (cs t).1).card : ℝ) ^ (R' + 1))) *
            rejAugTransGivenCU spec st₀ R' k₀ t.1 (cs t).1 (us t)
              (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩) := rfl
      rw [hEv]
      dsimp only [pathWeightGivenCU, initW, tailW]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
    rw [hToSigma]
    rw [← Fintype.prod_sum (fun (t : Fin m₁) (sc : StepChoice t) =>
      spec.pCell (k₀ + t.1) sc.1.1 *
        (1 / (((st₀.openSet ∩ spec.cellPts sc.1.1).card : ℝ) ^ (R' + 1))) *
        rejAugTransGivenCU spec st₀ R' k₀ t.1 sc.1.1 sc.2
          (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩))]
    have hEachStep : ∀ t : Fin m₁,
        (∑ sc : StepChoice t,
          spec.pCell (k₀ + t.1) sc.1.1 *
            (1 / (((st₀.openSet ∩ spec.cellPts sc.1.1).card : ℝ) ^ (R' + 1))) *
            rejAugTransGivenCU spec st₀ R' k₀ t.1 sc.1.1 sc.2
              (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩)) =
        rejAugTrans spec st₀ (R' + 1) k₀ t.1 (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩) := by
      intro t
      dsimp only [StepChoice]
      rw [Fintype.sum_sigma]
      have hMulIn : ∀ c : {c : C // c ∈ spec.A_cur (k₀ + t.1)},
          (∑ u : Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
            spec.pCell (k₀ + t.1) c.1 *
              (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (R' + 1))) *
              rejAugTransGivenCU spec st₀ R' k₀ t.1 c.1 u
                (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩)) =
          spec.pCell (k₀ + t.1) c.1 *
            ((1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (R' + 1))) *
              ∑ u : Fin (R' + 1) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
                rejAugTransGivenCU spec st₀ R' k₀ t.1 c.1 u
                  (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩)) := fun c => by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      simp_rw [hMulIn]
      exact sum_cu_rejAugTransGivenCU_eq spec st₀ R' k₀ t.1
        (fun c hc => hFNe c (hAWin t hc)) (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩)
    simp_rw [hEachStep]
    -- Recombine `initW * (∏ t : Fin m₁, ...) * tailW` into `pathWeight`!
    unfold pathWeight; dsimp only [rejAugKernel]
    have hRecomb : (∏ t : Fin mFull, rejAugTrans spec st₀ (R' + 1) k₀ t.1 (ω t.castSucc) (ω t.succ)) =
        (∏ t : Fin m₁, rejAugTrans spec st₀ (R' + 1) k₀ t.1 (ω ⟨t.1, by omega⟩) (ω ⟨t.1 + 1, by omega⟩)) *
        tailW := by
      let eFin : Fin m₁ ⊕ Fin (mFull - m₁) ≃ Fin mFull :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmLe))
      rw [← Equiv.prod_comp eFin, Fintype.prod_sum_type]
      rfl
    rw [hRecomb]; dsimp only [initW]; ring
  -- Conclude for arbitrary event `E` by fiberwise sum over `ω`!
  unfold FinProbSpace.probOf markovPathSpace; dsimp only
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun s : GridRejSample spec st₀ R' k₀ m₁ mFull A_win L_lo L_mid L_ext => s.ω_aug)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hE : E ω
  · rw [ite_eq_left_iff.mpr fun h => absurd hE h, ← hAtom ω, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s.ω_aug = ω
    · simp only [hs, hE, ↓reduceIte]
    · simp only [hs, ↓reduceIte]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hE]
    exact Finset.sum_eq_zero fun s hs => by
      have hEq : s.ω_aug = ω := (Finset.mem_filter.mp hs).2
      simp only [hEq, hE, ↓reduceIte]

end NoThreeInLine.Closure
