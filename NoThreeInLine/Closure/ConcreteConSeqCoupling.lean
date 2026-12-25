import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteConGridCoupling

/-!
# Exact Zero-TV Sequential-Cursor Rejection-Sampling & Two-Sided Coin Coupling (`ConcreteConSeqCoupling`)

Constructs the exact **paper Section 8.2 / Theorem 8.5** sequential-cursor rejection-sampling coupling
directly on `condPrefixProbSpace (markovPathSpace (fullThreeBandKernel spec) ...) k₀ pref₀ hPos`
with **ZERO TV error** and **ZERO `(R_rej)` density blowup** (`D_c^+ = (1 + ε_win) μ_c` instead of
`R_rej * μ_c`!), ZERO `sorry`, ZERO `native_decide`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`:

1. **Two-Sided Monotone Bernoulli Coin Coupling (`condBernBitWeight2` / `condBernVecWeight2`)**:
   Couples any `b ~ Bern(p)` to independent `(lo, del) ~ Bern(q_lo) × Bern(q_del)` (with
   `q_hi = 1 - (1 - q_lo)(1 - q_del)`) so that:
   - marginal of `b` is **EXACTLY** `Bern(p)` unconditionally for ALL `p ∈ [0, 1]`,
   - whenever `q_lo ≤ p ≤ q_hi`, deterministically `lo = true → b = true` AND `b = true → (lo || del) = true`!
   Handles both `t₀ = 0` (two-sided Band-1 virtual witnesses `η_{L,i}^- ≤ η_{L,i}^{real} ≤ η_{L,i}^+`)
   and `t₀ > 0` (`q_lo = 0`, one-sided upper coupling).
2. **General Block-OR Pushforward (`bernProdSpace_blockOr_marginal_eq`)**:
   Pushes independent Bernoulli blocks `(i : I) → (J i → Bool)` forward along blockwise OR
   `i ↦ decide (∃ j : J i, x i j = true)` to exact `bernProdSpace (fun i => 1 - ∏ j, (1 - p i j))`.
3. **Single-Draw Recursive Sequential Rejection Kernel (`seqRejDrawTrans`, `seqRejKernel`)**:
   Models exact sequential cursor consumption `ptr c` from frozen uniform streams `FCell c`,
   consuming ONLY `r* + 1` draws (geometric stopping time, NOT all `R_rej` retries!):
   - `seqRejPathSpace_marginal_eq_shifted`: exact lumpability to `shiftedKernel (fullThreeBandKernel spec) k₀`;
   - `seqRejPathSpace_glue_marginal_eq_condPrefix`: exact pushforward to `condPrefixProbSpace`;
   - `seqRejPathSpace_ptr_upper_prob_le`: exact exponential supermartingale tail bound
     `ℙ[GoodDens ∧ D_hi ≤ ptr_{m₁}(c₀)] ≤ exp(-λ D_hi + (M(λ) - 1) μ_{c₀})`!
   - `seqRejPathSpace_exhaust_prob_le`: exact exhaustion bound `ℙ[GoodDens ∧ anyExhaust] ≤ m₁ * (1 - ρ_min)^{R_rej}`!
4. **Exact Zero-TV Stream-Grid Coupling (`seqGridProbSpace`)**:
   Couples `seqRejKernel` to ONE Bernoulli grid `g c : FCell c × Fin (L_lo c + L_mid c) → Bool`
   per active cell `c ∈ A_win`, two-sided Band-1 virtual coins `(virtLo, virtDel)`, and thinning coins `thinHi`
   with ZERO TV error on `ω_seq`, `π_hi`, and `π_lo`, deterministic sandwich
   `S_draw^- \ R_rej ⊆ S_{k^*} \ S_{k₀} ⊆ S_draw^+`, and explicit failure probability bound!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Process NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Two-Sided Monotone Bernoulli Coupling & General Block-OR Pushforward -/

/-- Exact two-sided monotone conditional weight `ℙ(b | lo, del)` coupling `b ~ Bern(p)` to
    independent `(lo, del) ~ Bern(q_lo) × Bern(q_del)` with `q_hi = 1 - (1 - q_lo)(1 - q_del)`:
    - Unconditionally preserves exact marginal `Bern(p)` for ALL `p, q_lo, q_del ∈ [0, 1]`;
    - Whenever `q_lo ≤ p ≤ q_hi`, enforces `lo = true → b = true` and `b = true → (lo || del) = true`! -/
noncomputable def condBernBitWeight2 (q_lo q_del p : ℝ) (lo del b : Bool) : ℝ :=
  let q_hi : ℝ := 1 - (1 - q_lo) * (1 - q_del)
  if q_lo ≤ p ∧ p ≤ q_hi then
    if lo then
      if b then 1 else 0
    else if del then
      let gap := q_hi - q_lo
      if gap = 0 then (if b then 1 else 0)
      else if b then (p - q_lo) / gap else (q_hi - p) / gap
    else
      if b then 0 else 1
  else
    bernBitWeight p b

lemma condBernBitWeight2_nonneg {q_lo q_del p : ℝ}
    (hlo0 : 0 ≤ q_lo) (hlo1 : q_lo ≤ 1) (hdel0 : 0 ≤ q_del) (hdel1 : q_del ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (lo del b : Bool) :
    0 ≤ condBernBitWeight2 q_lo q_del p lo del b := by
  unfold condBernBitWeight2
  dsimp only
  set q_hi : ℝ := 1 - (1 - q_lo) * (1 - q_del)
  have hGapNN : 0 ≤ q_hi - q_lo := by
    dsimp only [q_hi]
    have : (1 - q_lo) * (1 - q_del) ≤ 1 - q_lo := by nlinarith
    linarith
  split_ifs with hIn hLo hB1 hDel hGap0 hB2 hB3 hB4
  all_goals first
    | exact zero_le_one
    | exact le_rfl
    | exact bernBitWeight_nonneg hp0 hp1 b
    | exact div_nonneg (sub_nonneg.mpr hIn.1) hGapNN
    | exact div_nonneg (sub_nonneg.mpr hIn.2) hGapNN

lemma sum_condBernBitWeight2 (q_lo q_del p : ℝ) (lo del : Bool) :
    ∑ b : Bool, condBernBitWeight2 q_lo q_del p lo del b = 1 := by
  rw [Fintype.sum_bool]
  unfold condBernBitWeight2; dsimp only
  set q_hi : ℝ := 1 - (1 - q_lo) * (1 - q_del)
  by_cases hIn : q_lo ≤ p ∧ p ≤ q_hi
  · rw [ite_eq_left_iff.mpr fun h => absurd hIn h, ite_eq_left_iff.mpr fun h => absurd hIn h]
    cases lo
    · cases del
      · simp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hg : q_hi - q_lo = 0
        · simp [hg]
        · simp only [hg, ↓reduceIte]; field_simp [hg]; ring
    · simp
  · rw [ite_eq_right_iff.mpr fun h => absurd h hIn, ite_eq_right_iff.mpr fun h => absurd h hIn]
    unfold bernBitWeight; simp only [↓reduceIte, Bool.false_eq_true]; ring

/-- Exact unconditional two-sided marginal preservation: averaging `condBernBitWeight2 q_lo q_del p lo del b`
    over independent `(lo, del) ~ Bern(q_lo) × Bern(q_del)` recovers `bernBitWeight p b` IDENTICALLY! -/
lemma sum_bernBitWeight_mul_condBernBitWeight2 {q_lo q_del p : ℝ} (b : Bool) :
    (∑ lo : Bool, ∑ del : Bool,
      bernBitWeight q_lo lo * bernBitWeight q_del del * condBernBitWeight2 q_lo q_del p lo del b) =
    bernBitWeight p b := by
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  unfold condBernBitWeight2 bernBitWeight; dsimp only
  set q_hi : ℝ := 1 - (1 - q_lo) * (1 - q_del)
  have hGapEq : q_hi - q_lo = (1 - q_lo) * q_del := by dsimp only [q_hi]; ring
  by_cases hIn : q_lo ≤ p ∧ p ≤ q_hi
  · simp_rw [ite_eq_left_iff.mpr fun h => absurd hIn h]
    by_cases hg : q_hi - q_lo = 0
    · have hpEq : p = q_lo := by linarith [hIn.1, hIn.2]
      have hProd0 : (1 - q_lo) * q_del = 0 := by linarith
      cases b <;> simp only [hg, ↓reduceIte, Bool.false_eq_true, hpEq] <;> nlinarith
    · cases b
      · simp only [hg, ↓reduceIte, Bool.false_eq_true]
        have h1 : (1 - q_lo) * q_del * ((q_hi - p) / (q_hi - q_lo)) = q_hi - p := by
          rw [← hGapEq]; field_simp [hg]
        dsimp only [q_hi] at h1 ⊢
        linarith
      · simp only [hg, ↓reduceIte, Bool.false_eq_true]
        have h1 : (1 - q_lo) * q_del * ((p - q_lo) / (q_hi - q_lo)) = p - q_lo := by
          rw [← hGapEq]; field_simp [hg]
        linarith
  · simp_rw [ite_eq_right_iff.mpr fun h => absurd h hIn]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

/-- Deterministic two-sided sandwich whenever `q_lo ≤ p ≤ q_hi`:
    if `0 < condBernBitWeight2 q_lo q_del p lo del b`, then
    `(lo = true → b = true)` AND `(b = true → (lo || del) = true)`! -/
lemma condBernBitWeight2_sandwich_of_pos {q_lo q_del p : ℝ}
    (hLo : q_lo ≤ p) (hHi : p ≤ 1 - (1 - q_lo) * (1 - q_del))
    {lo del b : Bool} (hPos : 0 < condBernBitWeight2 q_lo q_del p lo del b) :
    (lo = true → b = true) ∧ (b = true → (lo || del) = true) := by
  unfold condBernBitWeight2 at hPos; dsimp only at hPos
  have hIn : q_lo ≤ p ∧ p ≤ 1 - (1 - q_lo) * (1 - q_del) := ⟨hLo, hHi⟩
  rw [ite_eq_left_iff.mpr fun h => absurd hIn h] at hPos
  constructor
  · intro hlo
    rw [hlo] at hPos; simp only [↓reduceIte] at hPos
    cases b
    · simp at hPos
    · rfl
  · intro hb
    cases lo
    · cases del
      · rw [hb] at hPos; simp at hPos
      · rfl
    · rfl

/-- Vectorized two-sided monotone conditional weight on `ι → Bool`. -/
noncomputable def condBernVecWeight2 {ι : Type*} [Fintype ι]
    (q_lo q_del p : ι → ℝ) (lo del bits : ι → Bool) : ℝ :=
  ∏ i : ι, condBernBitWeight2 (q_lo i) (q_del i) (p i) (lo i) (del i) (bits i)

lemma condBernVecWeight2_nonneg {ι : Type*} [Fintype ι] {q_lo q_del p : ι → ℝ}
    (hlo0 : ∀ i, 0 ≤ q_lo i) (hlo1 : ∀ i, q_lo i ≤ 1)
    (hdel0 : ∀ i, 0 ≤ q_del i) (hdel1 : ∀ i, q_del i ≤ 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (lo del bits : ι → Bool) :
    0 ≤ condBernVecWeight2 q_lo q_del p lo del bits :=
  Finset.prod_nonneg fun i _ =>
    condBernBitWeight2_nonneg (hlo0 i) (hlo1 i) (hdel0 i) (hdel1 i) (hp0 i) (hp1 i) (lo i) (del i) (bits i)

lemma sum_condBernVecWeight2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q_lo q_del p : ι → ℝ) (lo del : ι → Bool) :
    ∑ bits : ι → Bool, condBernVecWeight2 q_lo q_del p lo del bits = 1 := by
  unfold condBernVecWeight2
  rw [← Fintype.prod_sum (fun i b => condBernBitWeight2 (q_lo i) (q_del i) (p i) (lo i) (del i) b)]
  exact Finset.prod_eq_one fun i _ => sum_condBernBitWeight2 (q_lo i) (q_del i) (p i) (lo i) (del i)

lemma sum_bernWeight_mul_condBernVecWeight2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q_lo q_del p : ι → ℝ) (bits : ι → Bool) :
    (∑ lo : ι → Bool, ∑ del : ι → Bool,
      bernWeight q_lo lo * bernWeight q_del del * condBernVecWeight2 q_lo q_del p lo del bits) =
    bernWeight p bits := by
  let eLD : (ι → Bool × Bool) ≃ (ι → Bool) × (ι → Bool) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eLD]
  have hFac : ∀ f : ι → Bool × Bool,
      bernWeight q_lo (eLD f).1 * bernWeight q_del (eLD f).2 *
        condBernVecWeight2 q_lo q_del p (eLD f).1 (eLD f).2 bits =
      ∏ i : ι, bernBitWeight (q_lo i) (f i).1 * bernBitWeight (q_del i) (f i).2 *
        condBernBitWeight2 (q_lo i) (q_del i) (p i) (f i).1 (f i).2 (bits i) := fun f => by
    unfold bernWeight condBernVecWeight2
    dsimp only [eLD]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rfl
  simp_rw [hFac]
  rw [← Fintype.prod_sum (fun (i : ι) (ld : Bool × Bool) =>
    bernBitWeight (q_lo i) ld.1 * bernBitWeight (q_del i) ld.2 *
      condBernBitWeight2 (q_lo i) (q_del i) (p i) ld.1 ld.2 (bits i))]
  unfold bernWeight
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  exact sum_bernBitWeight_mul_condBernBitWeight2 (bits i)

lemma condBernVecWeight2_sandwich_of_pos {ι : Type*} [Fintype ι] {q_lo q_del p : ι → ℝ}
    (hlo0 : ∀ i, 0 ≤ q_lo i) (hlo1 : ∀ i, q_lo i ≤ 1)
    (hdel0 : ∀ i, 0 ≤ q_del i) (hdel1 : ∀ i, q_del i ≤ 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hLo : ∀ i, q_lo i ≤ p i) (hHi : ∀ i, p i ≤ 1 - (1 - q_lo i) * (1 - q_del i))
    {lo del bits : ι → Bool} (hPos : 0 < condBernVecWeight2 q_lo q_del p lo del bits) :
    ∀ i : ι, (lo i = true → bits i = true) ∧ (bits i = true → (lo i || del i) = true) := by
  intro i
  have hFiPos : 0 < condBernBitWeight2 (q_lo i) (q_del i) (p i) (lo i) (del i) (bits i) := by
    by_contra hLe0
    have hEq0 : condBernBitWeight2 (q_lo i) (q_del i) (p i) (lo i) (del i) (bits i) = 0 :=
      le_antisymm (not_lt.mp hLe0)
        (condBernBitWeight2_nonneg (hlo0 i) (hlo1 i) (hdel0 i) (hdel1 i) (hp0 i) (hp1 i) _ _ _)
    have hP0 : condBernVecWeight2 q_lo q_del p lo del bits = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hEq0
    linarith
  exact condBernBitWeight2_sandwich_of_pos (hLo i) (hHi i) hFiPos

/-- Single-block OR identity for ANY finite index type `J` and arbitrary bit probabilities `p : J → ℝ`! -/
lemma sum_bernWeight_blockOr {J : Type*} [Fintype J] [DecidableEq J]
    (p : J → ℝ) (b : Bool) :
    (∑ y : J → Bool, if decide (∃ j : J, y j = true) = b then bernWeight p y else 0) =
    bernBitWeight (1 - ∏ j : J, (1 - p j)) b := by
  have hFalse :
      (∑ y : J → Bool, if decide (∃ j : J, y j = true) = false then bernWeight p y else 0) =
      ∏ j : J, (1 - p j) := by
    have hIff : ∀ y : J → Bool, (decide (∃ j : J, y j = true) = false) ↔ y = (fun _ => false) := by
      intro y
      simp only [decide_eq_false_iff_not, not_exists, Bool.not_eq_true]
      exact ⟨fun h => funext h, fun h j => congrFun h j⟩
    rw [Finset.sum_eq_single (fun _ => false)]
    · rw [ite_eq_left_iff.mpr fun h => absurd ((hIff _).mpr rfl) h]
      unfold bernWeight; simp
    · intro y _ hne
      exact ite_eq_right_iff.mpr fun h => absurd ((hIff y).mp h) hne
    · intro h; exact (h (Finset.mem_univ _)).elim
  cases b
  · rw [hFalse]; unfold bernBitWeight; simp
  · have hTot :
        (∑ y : J → Bool, if decide (∃ j : J, y j = true) = true then bernWeight p y else 0) +
        (∑ y : J → Bool, if decide (∃ j : J, y j = true) = false then bernWeight p y else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      trans (∑ y : J → Bool, bernWeight p y)
      · refine Finset.sum_congr rfl fun y _ => ?_
        cases decide (∃ j : J, y j = true) <;> simp
      · exact sum_bernWeight p
    unfold bernBitWeight; simp only [↓reduceIte]; linarith

/-- **EXACT GENERAL BLOCK-OR PUSHFORWARD OF A PRODUCT BERNOULLI MEASURE (`bernProdSpace_blockOr_marginal_eq`)**:
    For ANY finite family of finite block types `J : I → Type*` and probabilities `p i j ∈ [0, 1]`,
    pushing `(i : I) → J i → Bool` forward along `i ↦ decide (∃ j : J i, x i j = true)` yields
    `bernProdSpace (fun i => 1 - ∏ j : J i, (1 - p i j))` **IDENTICALLY**! -/
theorem bernProdSpace_blockOr_marginal_eq
    {I : Type*} [Fintype I] [DecidableEq I]
    (J : I → Type*) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (p : (i : I) → J i → ℝ) (hp0 : ∀ i j, 0 ≤ p i j) (hp1 : ∀ i j, p i j ≤ 1)
    (E : (I → Bool) → Prop) :
    let q : I → ℝ := fun i => 1 - ∏ j : J i, (1 - p i j)
    have hq0 : ∀ i, 0 ≤ q i := fun i => sub_nonneg.mpr <|
      (Finset.prod_induction (fun j : J i => 1 - p i j) (fun x => 0 ≤ x ∧ x ≤ 1)
        (fun a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ =>
          ⟨mul_nonneg ha0 hb0, le_trans (mul_le_mul_of_nonneg_right ha1 hb0) (by linarith)⟩)
        ⟨zero_le_one, le_rfl⟩
        (fun j _ => ⟨sub_nonneg.mpr (hp1 i j), by linarith [hp0 i j]⟩)).2
    have hq1 : ∀ i, q i ≤ 1 := fun i =>
      sub_le_self 1 (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hp1 i j))
    (∑ x : (i : I) → J i → Bool,
      if E (fun i => decide (∃ j : J i, x i j = true)) then
        ∏ i : I, bernWeight (p i) (x i)
      else 0) =
    (bernProdSpace q hq0 hq1).probOf E := by
  intro q hq0 hq1
  let π : ((i : I) → J i → Bool) → (I → Bool) := fun x i => decide (∃ j : J i, x i j = true)
  have hAtom : ∀ u : I → Bool,
      (∑ x : (i : I) → J i → Bool, if π x = u then ∏ i : I, bernWeight (p i) (x i) else 0) =
      bernWeight q u := by
    intro u
    have hFac : ∀ x : (i : I) → J i → Bool,
        (if π x = u then ∏ i : I, bernWeight (p i) (x i) else 0) =
        ∏ i : I, if decide (∃ j : J i, x i j = true) = u i then bernWeight (p i) (x i) else 0 := by
      intro x
      by_cases hx : π x = u
      · rw [ite_eq_left_iff.mpr fun h => absurd hx h]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hi : decide (∃ j : J i, x i j = true) = u i := congrFun hx i
        rw [ite_eq_left_iff.mpr fun h => absurd hi h]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hx]
        have hEx : ∃ i : I, decide (∃ j : J i, x i j = true) ≠ u i := by
          by_contra hAll; push Not at hAll; exact hx (funext hAll)
        rcases hEx with ⟨i₀, hi₀⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h => absurd h hi₀)
    simp_rw [hFac]
    rw [← Fintype.prod_sum (fun i y => if decide (∃ j : J i, y j = true) = u i then bernWeight (p i) y else 0)]
    unfold bernWeight
    refine Finset.prod_congr rfl fun i _ => ?_
    exact sum_bernWeight_blockOr (p i) (u i)
  unfold FinProbSpace.probOf bernProdSpace; dsimp only
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hE : E u
  · rw [ite_eq_left_iff.mpr fun h => absurd hE h, ← hAtom u, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (if π x = u then if E (π x) then ∏ i, bernWeight (p i) (x i) else 0 else 0) =
      if π x = u then ∏ i, bernWeight (p i) (x i) else 0
    by_cases hx : π x = u
    · rw [ite_eq_left_iff.mpr fun h => absurd hx h, hx,
          ite_eq_left_iff.mpr fun h => absurd hE h,
          ite_eq_left_iff.mpr fun h => absurd rfl h]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hx,
          ite_eq_right_iff.mpr fun h => absurd h hx]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hE]
    exact Finset.sum_eq_zero fun x hx => by
      have hEq : π x = u := (Finset.mem_filter.mp hx).2
      change (if E (π x) then ∏ i, bernWeight (p i) (x i) else 0) = 0
      rw [hEq, ite_eq_right_iff.mpr fun h => absurd h hE]

/-! ### 2. Single-Draw Recursive Sequential-Cursor Rejection Kernel (`seqRejDrawTrans`, `seqRejKernel`) -/

/-- State of the exact sequential-cursor rejection sampler on a window of length `m₁`:
    - `st`: current `FullProcessState n L_idx`;
    - `ptr c`: exact number of frozen uniform draws consumed so far from cell `c`'s stream (capped at `M_cap`);
    - `anyExhaust`: whether any step exhausted all `R_rej` retries and fell back to `Unif(V)`. -/
structure SeqRejState (n : ℕ) (L_idx CAct : Type*) (M_cap : ℕ) where
  st : FullProcessState n L_idx
  ptr : CAct → Fin (M_cap + 1)
  anyExhaust : Bool

noncomputable instance instFintypeSeqRejState (n : ℕ) (L_idx CAct : Type*)
    [Fintype L_idx] [Fintype CAct] (M_cap : ℕ) :
    Fintype (SeqRejState n L_idx CAct M_cap) :=
  Fintype.ofEquiv
    (FullProcessState n L_idx × (CAct → Fin (M_cap + 1)) × Bool)
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      invFun := fun s => (s.st, s.ptr, s.anyExhaust)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Initial sequential-cursor state at the window freeze point `st₀`. -/
def initSeqRejState {n : ℕ} {L_idx CAct : Type*} {M_cap : ℕ}
    (st₀ : FullProcessState n L_idx) : SeqRejState n L_idx CAct M_cap where
  st := st₀
  ptr := fun _ => ⟨0, Nat.zero_lt_succ M_cap⟩
  anyExhaust := false

/-- Advance `ptr c` by `1` (clamped at `M_cap`). -/
def bumpPtr {CAct : Type*} [DecidableEq CAct] {M_cap : ℕ}
    (ptr : CAct → Fin (M_cap + 1)) (c : CAct) : CAct → Fin (M_cap + 1) :=
  Function.update ptr c ⟨min ((ptr c).1 + 1) M_cap, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

lemma bumpPtr_self_val {CAct : Type*} [DecidableEq CAct] {M_cap : ℕ}
    (ptr : CAct → Fin (M_cap + 1)) (c : CAct) (hLt : (ptr c).1 < M_cap) :
    (bumpPtr ptr c c).1 = (ptr c).1 + 1 := by
  unfold bumpPtr; simp only [Function.update_self]; exact Nat.min_eq_left hLt

lemma bumpPtr_ne {CAct : Type*} [DecidableEq CAct] {M_cap : ℕ}
    (ptr : CAct → Fin (M_cap + 1)) {c c' : CAct} (hne : c' ≠ c) :
    bumpPtr ptr c c' = ptr c' := by
  unfold bumpPtr; exact Function.update_of_ne hne _ _

/-- One-step coin transition from `st` given placed site `w` to `nextSt` (exact sum over `(vc, tc)`). -/
noncomputable def coinStepWeight {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (j : ℕ) (st : FullProcessState n L_idx)
    (w : Fin n × Fin n) (nextSt : FullProcessState n L_idx) : ℝ :=
  ∑ vc : L_idx → Bool, bernWeight (pVirtOfState spec j st) vc *
    ∑ tc : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec j st) tc *
      (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0)

lemma coinStepWeight_nonneg {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (j : ℕ) (st : FullProcessState n L_idx)
    (w : Fin n × Fin n) (nextSt : FullProcessState n L_idx) :
    0 ≤ coinStepWeight spec j st w nextSt := by
  unfold coinStepWeight
  refine Finset.sum_nonneg fun vc _ => mul_nonneg
    (bernWeight_nonneg (fun l => (pVirtOfState_bounds spec j st l).1)
      (fun l => (pVirtOfState_bounds spec j st l).2) vc) ?_
  refine Finset.sum_nonneg fun tc _ => mul_nonneg
    (bernWeight_nonneg (fun v => (pThinOfState_bounds spec j st v).1)
      (fun v => (pThinOfState_bounds spec j st v).2) tc) ?_
  split_ifs <;> norm_num

lemma sum_coinStepWeight {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (j : ℕ) (st : FullProcessState n L_idx)
    (w : Fin n × Fin n) :
    ∑ nextSt : FullProcessState n L_idx, coinStepWeight spec j st w nextSt = 1 := by
  unfold coinStepWeight
  rw [Finset.sum_comm]
  have h1 : ∀ vc : L_idx → Bool,
      (∑ nextSt : FullProcessState n L_idx,
        bernWeight (pVirtOfState spec j st) vc *
          ∑ tc : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec j st) tc *
            (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0)) =
      bernWeight (pVirtOfState spec j st) vc := fun vc => by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h2 : ∀ tc : (Fin n × Fin n) → Bool,
        (∑ nextSt : FullProcessState n L_idx,
          bernWeight (pThinOfState spec j st) tc *
            (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0)) =
        bernWeight (pThinOfState spec j st) tc := fun tc => by
      rw [← Finset.mul_sum, Finset.sum_eq_single (stepFromCoins spec.linePts st w vc tc)]
      · simp
      · intro s _ hne; exact ite_eq_right_iff.mpr fun h => (hne h).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl fun tc _ => h2 tc, sum_bernWeight, mul_one]
  rw [Finset.sum_congr rfl fun vc _ => h1 vc, sum_bernWeight]

/-- Exact relation between `fullThreeBandTrans` and `coinStepWeight`! -/
lemma fullThreeBandTrans_eq_sum_coinStepWeight {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (j : ℕ) (st nextSt : FullProcessState n L_idx)
    (hNotAb : st.aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0) :
    fullThreeBandTrans spec j st nextSt =
      ∑ c ∈ spec.A_cur j, spec.pCell j c *
        ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c, coinStepWeight spec j st w nextSt) := by
  unfold fullThreeBandTrans
  rw [hNotAb]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [ite_eq_right_iff.mpr fun h => absurd h (hNonempty c hc)]
  rfl

private lemma card_filter_add_not_local {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  trans (∑ _x ∈ s, (1 : ℕ))
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hp : p x <;> simp [hp]
  · simp

/-- **4-LINE RECURSIVE SINGLE-DRAW SEQUENTIAL REJECTION KERNEL (`seqRejDrawTrans`)**:
    Given cell `c`, `r` remaining frozen uniform draws from `F_c := st₀.openSet ∩ cellPts c`,
    current pointer `ptr`, and exhaustion flag `ex`:
    - `r = 0`: exhausts (sets `anyExhaust := true`), keeps `ptr`, picks uniform fallback `w ∈ V_c`;
    - `r + 1`: draws `x ~ Unif(F_c)` and advances `ptr c` by `1`:
      - if `x ∈ V_c`: accepts `w = x` immediately (consuming ONLY `1` draw, NOT `r + 1`!);
      - if `x ∉ V_c`: recurses with `r` remaining draws from `bumpPtr ptr c`! -/
noncomputable def seqRejDrawTrans {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (A_win : Finset C) (M_cap : ℕ)
    (j : ℕ) (c : {c : C // c ∈ A_win}) (st : FullProcessState n L_idx) :
    ℕ → ({c : C // c ∈ A_win} → Fin (M_cap + 1)) → Bool → SeqRejState n L_idx {c : C // c ∈ A_win} M_cap → ℝ
  | 0, ptr, _, next =>
      if next.ptr = ptr ∧ next.anyExhaust = true then
        (1 / ((st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
          ∑ fb ∈ st.openSet ∩ spec.cellPts c.1, coinStepWeight spec j st fb next.st
      else 0
  | r + 1, ptr, ex, next =>
      let F := st₀.openSet ∩ spec.cellPts c.1
      let V := st.openSet ∩ spec.cellPts c.1
      let ptr' := bumpPtr ptr c
      (1 / (F.card : ℝ)) *
        ((if next.ptr = ptr' ∧ next.anyExhaust = ex then
            ∑ w ∈ F.filter (fun x => x ∈ V), coinStepWeight spec j st w next.st
          else 0) +
         (((F.filter (fun x => x ∉ V)).card : ℝ) *
            seqRejDrawTrans spec st₀ A_win M_cap j c st r ptr' ex next))

lemma seqRejDrawTrans_nonneg {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (A_win : Finset C) (M_cap : ℕ)
    (j : ℕ) (c : {c : C // c ∈ A_win}) (st : FullProcessState n L_idx)
    (r : ℕ) (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1)) (ex : Bool)
    (next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap) :
    0 ≤ seqRejDrawTrans spec st₀ A_win M_cap j c st r ptr ex next := by
  induction r generalizing ptr with
  | zero =>
    unfold seqRejDrawTrans; split_ifs
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun fb _ => coinStepWeight_nonneg _ _ _ _ _)
    · exact le_rfl
  | succ r ih =>
    unfold seqRejDrawTrans; dsimp only
    refine mul_nonneg (by positivity) (add_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _) (ih _)))
    split_ifs
    · exact Finset.sum_nonneg fun w _ => coinStepWeight_nonneg _ _ _ _ _
    · exact le_rfl

/-- Helper: summing `if next.ptr = p ∧ next.anyExhaust = b then f next.st else 0` over all `next`
    collapses to `∑ st', f st'`! -/
private lemma sum_seqRejState_eq_fixed {n : ℕ} {L_idx CAct : Type*}
    [Fintype L_idx] [Fintype CAct] {M_cap : ℕ}
    (p : CAct → Fin (M_cap + 1)) (b : Bool) (f : FullProcessState n L_idx → ℝ) :
    (∑ next : SeqRejState n L_idx CAct M_cap,
      if next.ptr = p ∧ next.anyExhaust = b then f next.st else 0) =
    ∑ st' : FullProcessState n L_idx, f st' := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun next : SeqRejState n L_idx CAct M_cap => next.st) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun st' _ => ?_
  let target : SeqRejState n L_idx CAct M_cap := ⟨st', p, b⟩
  rw [Finset.sum_eq_single target]
  · simp [target]
  · intro next hMem hne
    have hst : next.st = st' := (Finset.mem_filter.mp hMem).2
    refine ite_eq_right_iff.mpr fun ⟨h1, h2⟩ => ?_
    exfalso; apply hne
    cases next; dsimp only [target] at hst h1 h2 ⊢; subst hst h1 h2; rfl
  · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim

/-- Exact `∑ next, seqRejDrawTrans = 1` by 10-line induction on `r`! -/
lemma sum_seqRejDrawTrans_eq_one {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (A_win : Finset C) (M_cap : ℕ)
    (j : ℕ) (c : {c : C // c ∈ A_win}) (st : FullProcessState n L_idx)
    (hSub : st.openSet ⊆ st₀.openSet) (hVNe : (st.openSet ∩ spec.cellPts c.1).card ≠ 0)
    (r : ℕ) (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1)) (ex : Bool) :
    ∑ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
      seqRejDrawTrans spec st₀ A_win M_cap j c st r ptr ex next = 1 := by
  have hVF : st.openSet ∩ spec.cellPts c.1 ⊆ st₀.openSet ∩ spec.cellPts c.1 :=
    Finset.inter_subset_inter_right hSub
  have hVPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c.1).card : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hVNe)
  have hFPos : (0 : ℝ) < ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) :=
    lt_of_lt_of_le hVPos (Nat.cast_le.mpr (Finset.card_le_card hVF))
  have hFiltEq : (st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∈ st.openSet ∩ spec.cellPts c.1) =
      st.openSet ∩ spec.cellPts c.1 := by
    ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx => hVF hx
  have hCardPart : ((st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∈ st.openSet ∩ spec.cellPts c.1)).card +
      ((st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∉ st.openSet ∩ spec.cellPts c.1)).card =
      (st₀.openSet ∩ spec.cellPts c.1).card :=
    card_filter_add_not_local _ _
  induction r generalizing ptr with
  | zero =>
    unfold seqRejDrawTrans
    rw [sum_seqRejState_eq_fixed ptr true (fun st' =>
      (1 / ((st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
        ∑ fb ∈ st.openSet ∩ spec.cellPts c.1, coinStepWeight spec j st fb st')]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∀ fb ∈ st.openSet ∩ spec.cellPts c.1,
        (∑ st' : FullProcessState n L_idx, coinStepWeight spec j st fb st') = 1 := fun fb _ =>
      sum_coinStepWeight spec j st fb
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    field_simp [hVPos.ne']
  | succ r ih =>
    unfold seqRejDrawTrans; dsimp only
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    rw [sum_seqRejState_eq_fixed (bumpPtr ptr c) ex (fun st' =>
      ∑ w ∈ (st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∈ st.openSet ∩ spec.cellPts c.1),
        coinStepWeight spec j st w st')]
    rw [Finset.sum_comm]
    have h1 : ∀ w ∈ (st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∈ st.openSet ∩ spec.cellPts c.1),
        (∑ st' : FullProcessState n L_idx, coinStepWeight spec j st w st') = 1 := fun w _ =>
      sum_coinStepWeight spec j st w
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, mul_one]
    have hSumR : (((st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∈ st.openSet ∩ spec.cellPts c.1)).card : ℝ) +
        (((st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∉ st.openSet ∩ spec.cellPts c.1)).card : ℝ) =
        ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) := by exact_mod_cast hCardPart
    rw [hSumR]; field_simp [hFPos.ne']

/-- **EXACT ONE-STEP `st`-MARGINAL OF `seqRejDrawTrans`**:
    For EVERY `r : ℕ`, summing `seqRejDrawTrans` over all `(next.ptr, next.anyExhaust)` with fixed
    `next.st = nextSt` recovers the exact uniform cell transition
    `(1 / |V_c|) * ∑ w ∈ V_c, coinStepWeight spec j st w nextSt` **IDENTICALLY**! -/
lemma seqRejDrawTrans_marginal_st {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (A_win : Finset C) (M_cap : ℕ)
    (j : ℕ) (c : {c : C // c ∈ A_win}) (st nextSt : FullProcessState n L_idx)
    (hSub : st.openSet ⊆ st₀.openSet) (hVNe : (st.openSet ∩ spec.cellPts c.1).card ≠ 0)
    (r : ℕ) (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1)) (ex : Bool) :
    (∑ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
      if next.st = nextSt then seqRejDrawTrans spec st₀ A_win M_cap j c st r ptr ex next else 0) =
    (1 / ((st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
      ∑ w ∈ st.openSet ∩ spec.cellPts c.1, coinStepWeight spec j st w nextSt := by
  have hVF : st.openSet ∩ spec.cellPts c.1 ⊆ st₀.openSet ∩ spec.cellPts c.1 :=
    Finset.inter_subset_inter_right hSub
  have hVPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c.1).card : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hVNe)
  have hFPos : (0 : ℝ) < ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) :=
    lt_of_lt_of_le hVPos (Nat.cast_le.mpr (Finset.card_le_card hVF))
  have hFiltEq : (st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∈ st.openSet ∩ spec.cellPts c.1) =
      st.openSet ∩ spec.cellPts c.1 := by
    ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx => hVF hx
  have hCardPart : ((st.openSet ∩ spec.cellPts c.1).card : ℝ) +
      (((st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∉ st.openSet ∩ spec.cellPts c.1)).card : ℝ) =
      ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) := by
    have hNat := card_filter_add_not_local (st₀.openSet ∩ spec.cellPts c.1)
      (fun x => x ∈ st.openSet ∩ spec.cellPts c.1)
    rw [hFiltEq] at hNat; exact_mod_cast hNat
  have hCollSt : ∀ (p : {c : C // c ∈ A_win} → Fin (M_cap + 1)) (b : Bool) (val : ℝ),
      (∑ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
        if next.st = nextSt then (if next.ptr = p ∧ next.anyExhaust = b then val else 0) else 0) = val := by
    intro p b val
    let target : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap := ⟨nextSt, p, b⟩
    rw [Finset.sum_eq_single target]
    · simp [target]
    · intro next _ hne
      by_cases hst : next.st = nextSt
      · rw [ite_eq_left_iff.mpr fun h => absurd hst h]
        refine ite_eq_right_iff.mpr fun ⟨h1, h2⟩ => ?_
        exfalso; apply hne
        cases next; dsimp only [target] at hst h1 h2 ⊢; subst hst h1 h2; rfl
      · exact ite_eq_right_iff.mpr fun h => absurd h hst
    · intro h; exact (h (Finset.mem_univ _)).elim
  induction r generalizing ptr with
  | zero =>
    unfold seqRejDrawTrans
    have hEq : ∀ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
        (if next.st = nextSt then
          if next.ptr = ptr ∧ next.anyExhaust = true then
            (1 / ((st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
              ∑ fb ∈ st.openSet ∩ spec.cellPts c.1, coinStepWeight spec j st fb next.st
          else 0
        else 0) =
        (if next.st = nextSt then
          if next.ptr = ptr ∧ next.anyExhaust = true then
            (1 / ((st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
              ∑ fb ∈ st.openSet ∩ spec.cellPts c.1, coinStepWeight spec j st fb nextSt
          else 0
        else 0) := fun next => by
      by_cases h : next.st = nextSt
      · rw [ite_eq_left_iff.mpr fun h' => absurd h h', ite_eq_left_iff.mpr fun h' => absurd h h', h]
      · rw [ite_eq_right_iff.mpr fun h' => absurd h' h, ite_eq_right_iff.mpr fun h' => absurd h' h]
    rw [Finset.sum_congr rfl fun next _ => hEq next]
    exact hCollSt ptr true _
  | succ r ih =>
    unfold seqRejDrawTrans; dsimp only
    have hSplit : ∀ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
        (if next.st = nextSt then
          (1 / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)) *
            ((if next.ptr = bumpPtr ptr c ∧ next.anyExhaust = ex then
                ∑ w ∈ (st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∈ st.openSet ∩ spec.cellPts c.1),
                  coinStepWeight spec j st w next.st
              else 0) +
             (((st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∉ st.openSet ∩ spec.cellPts c.1)).card : ℝ) *
                seqRejDrawTrans spec st₀ A_win M_cap j c st r (bumpPtr ptr c) ex next)
        else 0) =
        (1 / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)) *
          ((if next.st = nextSt then
              if next.ptr = bumpPtr ptr c ∧ next.anyExhaust = ex then
                ∑ w ∈ st.openSet ∩ spec.cellPts c.1, coinStepWeight spec j st w nextSt
              else 0
            else 0) +
           (((st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∉ st.openSet ∩ spec.cellPts c.1)).card : ℝ) *
              (if next.st = nextSt then
                seqRejDrawTrans spec st₀ A_win M_cap j c st r (bumpPtr ptr c) ex next else 0)) := fun next => by
      by_cases h : next.st = nextSt
      · rw [ite_eq_left_iff.mpr fun h' => absurd h h', ite_eq_left_iff.mpr fun h' => absurd h h',
            ite_eq_left_iff.mpr fun h' => absurd h h', h, hFiltEq]
      · rw [ite_eq_right_iff.mpr fun h' => absurd h' h, ite_eq_right_iff.mpr fun h' => absurd h' h,
            ite_eq_right_iff.mpr fun h' => absurd h' h, mul_zero, add_zero, mul_zero]
    rw [Finset.sum_congr rfl fun next _ => hSplit next, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, hCollSt, ih]
    set S := ∑ w ∈ st.openSet ∩ spec.cellPts c.1, coinStepWeight spec j st w nextSt
    have hVNeR : ((st.openSet ∩ spec.cellPts c.1).card : ℝ) ≠ 0 := hVPos.ne'
    have hFNeR : ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ≠ 0 := hFPos.ne'
    field_simp [hVNeR, hFNeR]
    rw [hCardPart]
    ring

/-- **EXACT GEOMETRIC MGF BOUND ON CURSOR ADVANCE (`seqRejDrawTrans_mgf_le`)**:
    For ANY target cell `c₀`, `ρ_min ∈ (0, 1]`, and `lam > 0` with `(1 - ρ_min) * exp lam < 1`:
    - If `c ≠ c₀`: `ptr c₀` never changes, so `E[exp(lam * (next.ptr c₀ - ptr c₀))] = 1`!
    - If `c = c₀` and `ρ_min * |F_{c₀}| ≤ |V_{c₀}|`:
      `E[exp(lam * (next.ptr c₀ - ptr c₀))] ≤ (ρ_min * exp lam) / (1 - (1 - ρ_min) * exp lam)`
      uniformly for ALL `r : ℕ` (exact 10-line induction on `r`!)! -/
lemma seqRejDrawTrans_mgf_le {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (A_win : Finset C) (M_cap : ℕ)
    (j : ℕ) (c c₀ : {c : C // c ∈ A_win}) (st : FullProcessState n L_idx)
    (hSub : st.openSet ⊆ st₀.openSet) (hVNe : (st.openSet ∩ spec.cellPts c.1).card ≠ 0)
    {ρ_min lam : ℝ} (hρ0 : 0 < ρ_min) (hρ1 : ρ_min ≤ 1) (hLam0 : 0 ≤ lam)
    (hDom : (1 - ρ_min) * Real.exp lam < 1)
    (hRatio : c = c₀ → ρ_min * ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ≤
      ((st.openSet ∩ spec.cellPts c.1).card : ℝ))
    (r : ℕ) (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1)) (ex : Bool) :
    (∑ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
      seqRejDrawTrans spec st₀ A_win M_cap j c st r ptr ex next *
        Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((ptr c₀).1 : ℝ)))) ≤
    if c = c₀ then
      (ρ_min * Real.exp lam) / (1 - (1 - ρ_min) * Real.exp lam)
    else 1 := by
  have hVF : st.openSet ∩ spec.cellPts c.1 ⊆ st₀.openSet ∩ spec.cellPts c.1 :=
    Finset.inter_subset_inter_right hSub
  have hVPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c.1).card : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hVNe)
  have hFPos : (0 : ℝ) < ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) :=
    lt_of_lt_of_le hVPos (Nat.cast_le.mpr (Finset.card_le_card hVF))
  have hFiltEq : (st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∈ st.openSet ∩ spec.cellPts c.1) =
      st.openSet ∩ spec.cellPts c.1 := by
    ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx => hVF hx
  have hCardPart : ((st.openSet ∩ spec.cellPts c.1).card : ℝ) +
      (((st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∉ st.openSet ∩ spec.cellPts c.1)).card : ℝ) =
      ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) := by
    have hNat := card_filter_add_not_local (st₀.openSet ∩ spec.cellPts c.1)
      (fun x => x ∈ st.openSet ∩ spec.cellPts c.1)
    rw [hFiltEq] at hNat; exact_mod_cast hNat
  have hExpGe1 : 1 ≤ Real.exp lam := Real.one_le_exp hLam0
  have hDenPos : 0 < 1 - (1 - ρ_min) * Real.exp lam := by linarith
  set M_geom : ℝ := (ρ_min * Real.exp lam) / (1 - (1 - ρ_min) * Real.exp lam)
  have hMGe1 : 1 ≤ M_geom := by
    dsimp only [M_geom]; rw [one_le_div hDenPos]; nlinarith
  have hMGeExp : Real.exp lam ≤ M_geom := by
    dsimp only [M_geom]; rw [le_div_iff₀ hDenPos]
    have hExpPos : 0 < Real.exp lam := Real.exp_pos lam
    have hSub : (1 - ρ_min) * (1 - Real.exp lam) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hρ1) (sub_nonpos.mpr hExpGe1)
    have hLe : 1 - (1 - ρ_min) * Real.exp lam ≤ ρ_min := by linarith
    exact mul_le_mul_of_nonneg_left hLe hExpPos.le |> fun h => by linarith
  -- Step inequality: `next.ptr c₀ - ptr c₀ ≤ 1` when `c = c₀`, and `= 0` when `c ≠ c₀`!
  have hBumpDiff : ∀ p : {c : C // c ∈ A_win} → Fin (M_cap + 1),
      ((bumpPtr p c c₀).1 : ℝ) - ((p c₀).1 : ℝ) ≤ if c = c₀ then 1 else 0 := fun p => by
    by_cases hEq : c = c₀
    · subst hEq; simp only [↓reduceIte]; unfold bumpPtr; simp only [Function.update_self]
      have hMin : min ((p c).1 + 1) M_cap ≤ (p c).1 + 1 := Nat.min_le_left _ _
      have hMinR : ((min ((p c).1 + 1) M_cap : ℕ) : ℝ) ≤ ((p c).1 : ℝ) + 1 := by exact_mod_cast hMin
      linarith
    · simp only [hEq, ↓reduceIte, bumpPtr_ne p (Ne.symm hEq), sub_self, le_rfl]
  induction r generalizing ptr with
  | zero =>
    unfold seqRejDrawTrans
    have hTerm : ∀ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
        (if next.ptr = ptr ∧ next.anyExhaust = true then
          (1 / ((st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
            ∑ fb ∈ st.openSet ∩ spec.cellPts c.1, coinStepWeight spec j st fb next.st
        else 0) * Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((ptr c₀).1 : ℝ))) =
        seqRejDrawTrans spec st₀ A_win M_cap j c st 0 ptr ex next := fun next => by
      unfold seqRejDrawTrans
      by_cases h : next.ptr = ptr ∧ next.anyExhaust = true
      · rw [ite_eq_left_iff.mpr fun h' => absurd h h', h.1, sub_self, mul_zero, Real.exp_zero, mul_one]
      · rw [ite_eq_right_iff.mpr fun h' => absurd h' h, zero_mul]
    rw [Finset.sum_congr rfl fun next _ => hTerm next,
        sum_seqRejDrawTrans_eq_one spec st₀ A_win M_cap j c st hSub hVNe 0 ptr ex]
    split_ifs
    · exact hMGe1
    · exact le_rfl
  | succ r ih =>
    set ptr' := bumpPtr ptr c
    have hExpStep : Real.exp (lam * (((ptr' c₀).1 : ℝ) - ((ptr c₀).1 : ℝ))) ≤
        if c = c₀ then Real.exp lam else 1 := by
      by_cases hEq : c = c₀
      · rw [ite_eq_left_iff.mpr fun h => absurd hEq h]
        apply Real.exp_le_exp.mpr
        have hD := hBumpDiff ptr
        rw [ite_eq_left_iff.mpr fun h => absurd hEq h] at hD
        dsimp only [ptr']
        nlinarith
      · rw [ite_eq_right_iff.mpr fun h => absurd h hEq]
        simp only [ptr', bumpPtr_ne ptr (Ne.symm hEq), sub_self, mul_zero, Real.exp_zero, le_rfl]
    have hTerm : ∀ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
        seqRejDrawTrans spec st₀ A_win M_cap j c st (r + 1) ptr ex next *
          Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((ptr c₀).1 : ℝ))) =
        (1 / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)) *
          ((if next.ptr = ptr' ∧ next.anyExhaust = ex then
              ∑ w ∈ st.openSet ∩ spec.cellPts c.1, coinStepWeight spec j st w next.st
            else 0) * Real.exp (lam * (((ptr' c₀).1 : ℝ) - ((ptr c₀).1 : ℝ))) +
           (((st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∉ st.openSet ∩ spec.cellPts c.1)).card : ℝ) *
             Real.exp (lam * (((ptr' c₀).1 : ℝ) - ((ptr c₀).1 : ℝ))) *
               (seqRejDrawTrans spec st₀ A_win M_cap j c st r ptr' ex next *
                 Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((ptr' c₀).1 : ℝ))))) := fun next => by
      conv_lhs => unfold seqRejDrawTrans
      dsimp only [ptr']
      rw [hFiltEq]
      have hAddExp : Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((ptr c₀).1 : ℝ))) =
          Real.exp (lam * (((ptr' c₀).1 : ℝ) - ((ptr c₀).1 : ℝ))) *
            Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((ptr' c₀).1 : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      by_cases h : next.ptr = ptr' ∧ next.anyExhaust = ex
      · rw [ite_eq_left_iff.mpr fun h' => absurd h h']
        have h1 : Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((ptr c₀).1 : ℝ))) =
            Real.exp (lam * (((ptr' c₀).1 : ℝ) - ((ptr c₀).1 : ℝ))) := by rw [h.1]
        have h2 : Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((ptr' c₀).1 : ℝ))) = 1 := by
          rw [h.1, sub_self, mul_zero, Real.exp_zero]
        dsimp only [ptr'] at h1 h2 ⊢
        rw [h1, h2]; ring
      · rw [ite_eq_right_iff.mpr fun h' => absurd h' h, zero_add, zero_mul, zero_add]
        dsimp only [ptr'] at hAddExp ⊢
        rw [hAddExp]; ring
    rw [Finset.sum_congr rfl fun next _ => hTerm next, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
    have hHitSum :
        (∑ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
          if next.ptr = ptr' ∧ next.anyExhaust = ex then
            ∑ w ∈ st.openSet ∩ spec.cellPts c.1, coinStepWeight spec j st w next.st
          else 0) = ((st.openSet ∩ spec.cellPts c.1).card : ℝ) := by
      rw [sum_seqRejState_eq_fixed ptr' ex (fun st' =>
        ∑ w ∈ st.openSet ∩ spec.cellPts c.1, coinStepWeight spec j st w st')]
      rw [Finset.sum_comm]
      have h1 : ∀ w ∈ st.openSet ∩ spec.cellPts c.1,
          (∑ st' : FullProcessState n L_idx, coinStepWeight spec j st w st') = 1 := fun w _ =>
        sum_coinStepWeight spec j st w
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hHitSum]
    set pAcc : ℝ := ((st.openSet ∩ spec.cellPts c.1).card : ℝ) / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)
    set pMiss : ℝ := (((st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∉ st.openSet ∩ spec.cellPts c.1)).card : ℝ) /
      ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)
    have hPMissEq : pMiss = 1 - pAcc := by
      dsimp only [pAcc, pMiss]; field_simp [hFPos.ne']; linarith
    have hpAcc0 : 0 ≤ pAcc := by positivity
    have hpMiss0 : 0 ≤ pMiss := by positivity
    by_cases hEq : c = c₀
    · rw [ite_eq_left_iff.mpr fun h => absurd hEq h] at hExpStep ⊢
      have hIH := ih ptr'
      rw [ite_eq_left_iff.mpr fun h => absurd hEq h] at hIH
      have hρLe : ρ_min ≤ pAcc := (le_div_iff₀ hFPos).mpr (hRatio hEq)
      have hStep1 :
          (1 / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)) *
            (((st.openSet ∩ spec.cellPts c.1).card : ℝ) * Real.exp (lam * (((ptr' c₀).1 : ℝ) - ((ptr c₀).1 : ℝ))) +
             (((st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∉ st.openSet ∩ spec.cellPts c.1)).card : ℝ) *
               Real.exp (lam * (((ptr' c₀).1 : ℝ) - ((ptr c₀).1 : ℝ))) *
                 (∑ next, seqRejDrawTrans spec st₀ A_win M_cap j c st r ptr' ex next *
                   Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((ptr' c₀).1 : ℝ))))) ≤
          pAcc * Real.exp lam + pMiss * Real.exp lam * M_geom := by
        have hLHS : (1 / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)) *
            (((st.openSet ∩ spec.cellPts c.1).card : ℝ) * Real.exp (lam * (((ptr' c₀).1 : ℝ) - ((ptr c₀).1 : ℝ))) +
             (((st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∉ st.openSet ∩ spec.cellPts c.1)).card : ℝ) *
               Real.exp (lam * (((ptr' c₀).1 : ℝ) - ((ptr c₀).1 : ℝ))) *
                 (∑ next, seqRejDrawTrans spec st₀ A_win M_cap j c st r ptr' ex next *
                   Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((ptr' c₀).1 : ℝ))))) =
            pAcc * Real.exp (lam * (((ptr' c₀).1 : ℝ) - ((ptr c₀).1 : ℝ))) +
            pMiss * Real.exp (lam * (((ptr' c₀).1 : ℝ) - ((ptr c₀).1 : ℝ))) *
              (∑ next, seqRejDrawTrans spec st₀ A_win M_cap j c st r ptr' ex next *
                Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((ptr' c₀).1 : ℝ)))) := by
          dsimp only [pAcc, pMiss]; ring
        rw [hLHS]
        have hSumNN : 0 ≤ ∑ next, seqRejDrawTrans spec st₀ A_win M_cap j c st r ptr' ex next *
            Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((ptr' c₀).1 : ℝ))) :=
          Finset.sum_nonneg fun next _ => mul_nonneg (seqRejDrawTrans_nonneg _ _ _ _ _ _ _ _ _ _ _) (Real.exp_pos _).le
        have h1 : pAcc * Real.exp (lam * (((ptr' c₀).1 : ℝ) - ((ptr c₀).1 : ℝ))) ≤ pAcc * Real.exp lam :=
          mul_le_mul_of_nonneg_left hExpStep hpAcc0
        have h2 : pMiss * Real.exp (lam * (((ptr' c₀).1 : ℝ) - ((ptr c₀).1 : ℝ))) *
            (∑ next, seqRejDrawTrans spec st₀ A_win M_cap j c st r ptr' ex next *
              Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((ptr' c₀).1 : ℝ)))) ≤
            pMiss * Real.exp lam * M_geom := by
          calc _ ≤ pMiss * Real.exp lam *
                (∑ next, seqRejDrawTrans spec st₀ A_win M_cap j c st r ptr' ex next *
                  Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((ptr' c₀).1 : ℝ)))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExpStep hpMiss0) hSumNN
            _ ≤ pMiss * Real.exp lam * M_geom :=
                mul_le_mul_of_nonneg_left hIH (mul_nonneg hpMiss0 (Real.exp_pos _).le)
        linarith
      -- Since `M_geom ≥ 1` and `pAcc ≥ ρ_min`, `pAcc * e^λ + (1 - pAcc) * e^λ * M_geom ≤ ρ_min * e^λ + (1 - ρ_min) * e^λ * M_geom = M_geom`!
      have hExact : ρ_min * Real.exp lam + (1 - ρ_min) * Real.exp lam * M_geom = M_geom := by
        dsimp only [M_geom]
        have hDNe : 1 - (1 - ρ_min) * Real.exp lam ≠ 0 := hDenPos.ne'
        rw [mul_div_assoc', add_div_eq_mul_add_div _ _ hDNe]
        congr 1; ring
      have hMono : pAcc * Real.exp lam + (1 - pAcc) * Real.exp lam * M_geom ≤
          ρ_min * Real.exp lam + (1 - ρ_min) * Real.exp lam * M_geom := by
        have hDiff : (ρ_min * Real.exp lam + (1 - ρ_min) * Real.exp lam * M_geom) -
            (pAcc * Real.exp lam + (1 - pAcc) * Real.exp lam * M_geom) =
            (pAcc - ρ_min) * Real.exp lam * (M_geom - 1) := by ring
        have hNN : 0 ≤ (pAcc - ρ_min) * Real.exp lam * (M_geom - 1) :=
          mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) (by linarith)
        linarith
      rw [hPMissEq] at hStep1
      linarith
    · rw [ite_eq_right_iff.mpr fun h => absurd h hEq] at hExpStep ⊢
      have hIH := ih ptr'
      rw [ite_eq_right_iff.mpr fun h => absurd h hEq] at hIH
      have hExp1 : Real.exp (lam * (((ptr' c₀).1 : ℝ) - ((ptr c₀).1 : ℝ))) = 1 := by
        simp only [ptr', bumpPtr_ne ptr (Ne.symm hEq), sub_self, mul_zero, Real.exp_zero]
      rw [hExp1, mul_one, mul_one]
      have hLe : (1 / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)) *
          (((st.openSet ∩ spec.cellPts c.1).card : ℝ) +
           (((st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∉ st.openSet ∩ spec.cellPts c.1)).card : ℝ) *
             (∑ next, seqRejDrawTrans spec st₀ A_win M_cap j c st r ptr' ex next *
               Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((ptr' c₀).1 : ℝ))))) ≤
          (1 / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)) *
          (((st.openSet ∩ spec.cellPts c.1).card : ℝ) +
           (((st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∉ st.openSet ∩ spec.cellPts c.1)).card : ℝ) * 1) := by
        refine mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hIH (Nat.cast_nonneg _)))
          (by positivity)
      refine le_trans hLe ?_
      rw [mul_one, hCardPart, one_div_mul_cancel hFPos.ne']

/-- Exact one-step exhaustion probability bound for `seqRejDrawTrans` (`ex = false → next.anyExhaust = true`):
    `≤ (1 - ρ_min) ^ r` by 8-line induction on `r`! -/
lemma seqRejDrawTrans_exhaust_prob_le {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (A_win : Finset C) (M_cap : ℕ)
    (j : ℕ) (c : {c : C // c ∈ A_win}) (st : FullProcessState n L_idx)
    (hSub : st.openSet ⊆ st₀.openSet) (hVNe : (st.openSet ∩ spec.cellPts c.1).card ≠ 0)
    {ρ_min : ℝ} (hρ0 : 0 ≤ ρ_min) (hρ1 : ρ_min ≤ 1)
    (hRatio : ρ_min * ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ≤
      ((st.openSet ∩ spec.cellPts c.1).card : ℝ))
    (r : ℕ) (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1)) :
    (∑ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
      if next.anyExhaust = true then seqRejDrawTrans spec st₀ A_win M_cap j c st r ptr false next else 0) ≤
    (1 - ρ_min) ^ r := by
  have hVF : st.openSet ∩ spec.cellPts c.1 ⊆ st₀.openSet ∩ spec.cellPts c.1 :=
    Finset.inter_subset_inter_right hSub
  have hVPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c.1).card : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hVNe)
  have hFPos : (0 : ℝ) < ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) :=
    lt_of_lt_of_le hVPos (Nat.cast_le.mpr (Finset.card_le_card hVF))
  have hFiltEq : (st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∈ st.openSet ∩ spec.cellPts c.1) =
      st.openSet ∩ spec.cellPts c.1 := by
    ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx => hVF hx
  have hCardPart : ((st.openSet ∩ spec.cellPts c.1).card : ℝ) +
      (((st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∉ st.openSet ∩ spec.cellPts c.1)).card : ℝ) =
      ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) := by
    have hNat := card_filter_add_not_local (st₀.openSet ∩ spec.cellPts c.1)
      (fun x => x ∈ st.openSet ∩ spec.cellPts c.1)
    rw [hFiltEq] at hNat; exact_mod_cast hNat
  have hMissLe : (((st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∉ st.openSet ∩ spec.cellPts c.1)).card : ℝ) /
      ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ≤ 1 - ρ_min := by
    rw [div_le_iff₀ hFPos]; linarith
  induction r generalizing ptr with
  | zero =>
    rw [pow_zero]
    calc _ ≤ ∑ next, seqRejDrawTrans spec st₀ A_win M_cap j c st 0 ptr false next :=
          Finset.sum_le_sum fun next _ => by
            split_ifs
            · exact le_rfl
            · exact seqRejDrawTrans_nonneg _ _ _ _ _ _ _ _ _ _ _
      _ = 1 := sum_seqRejDrawTrans_eq_one spec st₀ A_win M_cap j c st hSub hVNe 0 ptr false
  | succ r ih =>
    have hTerm : ∀ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
        (if next.anyExhaust = true then seqRejDrawTrans spec st₀ A_win M_cap j c st (r + 1) ptr false next else 0) =
        ((((st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∉ st.openSet ∩ spec.cellPts c.1)).card : ℝ) /
          ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)) *
          (if next.anyExhaust = true then
            seqRejDrawTrans spec st₀ A_win M_cap j c st r (bumpPtr ptr c) false next else 0) := fun next => by
      conv_lhs => unfold seqRejDrawTrans
      dsimp only
      by_cases hex : next.anyExhaust = true
      · rw [ite_eq_left_iff.mpr fun h => absurd hex h, ite_eq_left_iff.mpr fun h => absurd hex h]
        have hNotF : ¬ (next.ptr = bumpPtr ptr c ∧ next.anyExhaust = false) := fun h => by
          rw [hex] at h; cases h.2
        rw [ite_eq_right_iff.mpr fun h => absurd h hNotF, zero_add]; ring
      · rw [ite_eq_right_iff.mpr fun h => absurd h hex, ite_eq_right_iff.mpr fun h => absurd h hex, mul_zero]
    rw [Finset.sum_congr rfl fun next _ => hTerm next, ← Finset.mul_sum, pow_succ']
    refine mul_le_mul hMissLe (ih (bumpPtr ptr c)) ?_ (sub_nonneg.mpr hρ1)
    exact Finset.sum_nonneg fun next _ => by
      split_ifs
      · exact seqRejDrawTrans_nonneg _ _ _ _ _ _ _ _ _ _ _
      · exact le_rfl

/-- Full window sequential-cursor transition probability on `SeqRejState`.
    For `t < m₁` on good states (`aborted = false`, `openSet ⊆ st₀.openSet`, active cells nonempty),
    picks cell `c ∈ spec.A_cur (k₀ + t)` with probability `spec.pCell (k₀ + t) c` and transitions
    via `seqRejDrawTrans ... R_rej`. Otherwise freezes `(ptr, anyExhaust)` and evolves `st` via
    `fullThreeBandTrans`! -/
noncomputable def seqRejTrans {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R_rej k₀ m₁ : ℕ)
    (A_win : Finset C) (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win) (M_cap : ℕ)
    (t : ℕ) (aug next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap) : ℝ :=
  if hLt : t < m₁ then
    if aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
        (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0) then
      ∑ c : {c : C // c ∈ spec.A_cur (k₀ + t)},
        spec.pCell (k₀ + t) c.1 *
          seqRejDrawTrans spec st₀ A_win M_cap (k₀ + t) ⟨c.1, hAWin ⟨t, hLt⟩ c.2⟩
            aug.st R_rej aug.ptr aug.anyExhaust next
    else
      if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
        fullThreeBandTrans spec (k₀ + t) aug.st next.st
      else 0
  else
    if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
      fullThreeBandTrans spec (k₀ + t) aug.st next.st
    else 0

/-- Exact Markov kernel `seqRejKernel` on `SeqRejState`. -/
noncomputable def seqRejKernel {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R_rej k₀ m₁ : ℕ)
    (A_win : Finset C) (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win) (M_cap : ℕ) :
    MarkovKernel (SeqRejState n L_idx {c : C // c ∈ A_win} M_cap) where
  trans := seqRejTrans spec st₀ R_rej k₀ m₁ A_win hAWin M_cap
  nonneg t aug next := by
    unfold seqRejTrans
    split_ifs with hLt hG hEq hEq2
    · exact Finset.sum_nonneg fun c _ => mul_nonneg (spec.hp0 _ c.1 c.2)
        (seqRejDrawTrans_nonneg _ _ _ _ _ _ _ _ _ _ _)
    · exact (fullThreeBandKernel spec).nonneg (k₀ + t) aug.st next.st
    · exact le_rfl
    · exact (fullThreeBandKernel spec).nonneg (k₀ + t) aug.st next.st
    · exact le_rfl
  sum_one t aug := by
    unfold seqRejTrans
    by_cases hLt : t < m₁
    · simp only [hLt, ↓reduceDIte]
      by_cases hG : aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
          (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0)
      · have hUnf : ∀ next, (if aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
            (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0) then
            ∑ c : {c : C // c ∈ spec.A_cur (k₀ + t)},
              spec.pCell (k₀ + t) c.1 *
                seqRejDrawTrans spec st₀ A_win M_cap (k₀ + t) ⟨c.1, hAWin ⟨t, hLt⟩ c.2⟩
                  aug.st R_rej aug.ptr aug.anyExhaust next
          else
            if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
              fullThreeBandTrans spec (k₀ + t) aug.st next.st else 0) =
          ∑ c : {c : C // c ∈ spec.A_cur (k₀ + t)},
            spec.pCell (k₀ + t) c.1 *
              seqRejDrawTrans spec st₀ A_win M_cap (k₀ + t) ⟨c.1, hAWin ⟨t, hLt⟩ c.2⟩
                aug.st R_rej aug.ptr aug.anyExhaust next := fun _ => ite_eq_left_iff.mpr fun h => absurd hG h
        rw [Finset.sum_congr rfl fun next _ => hUnf next, Finset.sum_comm]
        have h1 : ∀ c : {c : C // c ∈ spec.A_cur (k₀ + t)},
            (∑ next, spec.pCell (k₀ + t) c.1 *
              seqRejDrawTrans spec st₀ A_win M_cap (k₀ + t) ⟨c.1, hAWin ⟨t, hLt⟩ c.2⟩
                aug.st R_rej aug.ptr aug.anyExhaust next) =
            spec.pCell (k₀ + t) c.1 := fun c => by
          rw [← Finset.mul_sum, sum_seqRejDrawTrans_eq_one spec st₀ A_win M_cap (k₀ + t)
            ⟨c.1, hAWin ⟨t, hLt⟩ c.2⟩ aug.st hG.2.1 (hG.2.2 c.1 c.2), mul_one]
        rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_coe_sort, spec.hpSum]
      · have hUnf : ∀ next, (if aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
            (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0) then
            ∑ c : {c : C // c ∈ spec.A_cur (k₀ + t)},
              spec.pCell (k₀ + t) c.1 *
                seqRejDrawTrans spec st₀ A_win M_cap (k₀ + t) ⟨c.1, hAWin ⟨t, hLt⟩ c.2⟩
                  aug.st R_rej aug.ptr aug.anyExhaust next
          else
            if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
              fullThreeBandTrans spec (k₀ + t) aug.st next.st else 0) =
          (if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
            fullThreeBandTrans spec (k₀ + t) aug.st next.st else 0) := fun _ => ite_eq_right_iff.mpr fun h => absurd h hG
        rw [Finset.sum_congr rfl fun next _ => hUnf next]
        rw [sum_seqRejState_eq_fixed aug.ptr aug.anyExhaust (fullThreeBandTrans spec (k₀ + t) aug.st)]
        exact (fullThreeBandKernel spec).sum_one (k₀ + t) aug.st
    · simp only [hLt, ↓reduceDIte]
      rw [sum_seqRejState_eq_fixed aug.ptr aug.anyExhaust (fullThreeBandTrans spec (k₀ + t) aug.st)]
      exact (fullThreeBandKernel spec).sum_one (k₀ + t) aug.st

/-- **EXACT ZERO-TV LUMPABILITY OF `seqRejKernel` TO `shiftedKernel (fullThreeBandKernel spec) k₀`**! -/
theorem seqRejPathSpace_marginal_eq_shifted {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R_rej k₀ m₁ mFull : ℕ)
    (A_win : Finset C) (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win) (M_cap : ℕ)
    (E : (Fin (mFull + 1) → FullProcessState n L_idx) → Prop) :
    (markovPathSpace (seqRejKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap)
        (initSeqRejState st₀) mFull).probOf (fun ω => E (fun i => (ω i).st)) =
    (markovPathSpace (shiftedKernel (fullThreeBandKernel spec) k₀) st₀ mFull).probOf E := by
  refine markovPathSpace_lumpable_marginal
    (seqRejKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap)
    (shiftedKernel (fullThreeBandKernel spec) k₀)
    (fun aug => aug.st) ?_ (initSeqRejState st₀) mFull E
  intro t aug nextSt
  dsimp only [seqRejKernel, shiftedKernel, fullThreeBandKernel, seqRejTrans]
  have hElse : (∑ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
      if next.st = nextSt then
        if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
          fullThreeBandTrans spec (k₀ + t) aug.st next.st
        else 0
      else 0) = fullThreeBandTrans spec (k₀ + t) aug.st nextSt := by
    let target : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap := ⟨nextSt, aug.ptr, aug.anyExhaust⟩
    rw [Finset.sum_eq_single target]
    · simp [target]
    · intro next _ hne
      by_cases hst : next.st = nextSt
      · rw [ite_eq_left_iff.mpr fun h => absurd hst h]
        refine ite_eq_right_iff.mpr fun ⟨h1, h2⟩ => ?_
        exfalso; apply hne
        cases next; dsimp only [target] at hst h1 h2 ⊢; subst hst h1 h2; rfl
      · exact ite_eq_right_iff.mpr fun h => absurd h hst
    · intro h; exact (h (Finset.mem_univ _)).elim
  by_cases hLt : t < m₁
  · simp only [hLt, ↓reduceDIte]
    by_cases hG : aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
        (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0)
    · have hUnf : ∀ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
          (if next.st = nextSt then
            if aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
                (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0) then
              ∑ c : {c : C // c ∈ spec.A_cur (k₀ + t)},
                spec.pCell (k₀ + t) c.1 *
                  seqRejDrawTrans spec st₀ A_win M_cap (k₀ + t) ⟨c.1, hAWin ⟨t, hLt⟩ c.2⟩
                    aug.st R_rej aug.ptr aug.anyExhaust next
            else
              if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
                fullThreeBandTrans spec (k₀ + t) aug.st next.st else 0
          else 0) =
          ∑ c : {c : C // c ∈ spec.A_cur (k₀ + t)},
            spec.pCell (k₀ + t) c.1 *
              (if next.st = nextSt then
                seqRejDrawTrans spec st₀ A_win M_cap (k₀ + t) ⟨c.1, hAWin ⟨t, hLt⟩ c.2⟩
                  aug.st R_rej aug.ptr aug.anyExhaust next else 0) := fun next => by
        rw [ite_eq_left_iff.mpr fun h => absurd hG h]
        by_cases h : next.st = nextSt
        · rw [ite_eq_left_iff.mpr fun h' => absurd h h']
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [ite_eq_left_iff.mpr fun h' => absurd h h']
        · rw [ite_eq_right_iff.mpr fun h' => absurd h' h]
          symm; exact Finset.sum_eq_zero fun c _ => by rw [ite_eq_right_iff.mpr fun h' => absurd h' h, mul_zero]
      rw [Finset.sum_congr rfl fun next _ => hUnf next, Finset.sum_comm]
      have hEach : ∀ c : {c : C // c ∈ spec.A_cur (k₀ + t)},
          (∑ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
            spec.pCell (k₀ + t) c.1 *
              (if next.st = nextSt then
                seqRejDrawTrans spec st₀ A_win M_cap (k₀ + t) ⟨c.1, hAWin ⟨t, hLt⟩ c.2⟩
                  aug.st R_rej aug.ptr aug.anyExhaust next else 0)) =
          spec.pCell (k₀ + t) c.1 *
            ((1 / ((aug.st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
              ∑ w ∈ aug.st.openSet ∩ spec.cellPts c.1, coinStepWeight spec (k₀ + t) aug.st w nextSt) := fun c => by
        rw [← Finset.mul_sum]
        congr 1
        exact seqRejDrawTrans_marginal_st spec st₀ A_win M_cap (k₀ + t) ⟨c.1, hAWin ⟨t, hLt⟩ c.2⟩
          aug.st nextSt hG.2.1 (hG.2.2 c.1 c.2) R_rej aug.ptr aug.anyExhaust
      rw [Finset.sum_congr rfl fun c _ => hEach c,
          Finset.sum_coe_sort (spec.A_cur (k₀ + t)) (fun c => spec.pCell (k₀ + t) c *
            ((1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ w ∈ aug.st.openSet ∩ spec.cellPts c, coinStepWeight spec (k₀ + t) aug.st w nextSt))]
      exact (fullThreeBandTrans_eq_sum_coinStepWeight spec (k₀ + t) aug.st nextSt hG.1 hG.2.2).symm
    · have hUnf : ∀ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
          (if next.st = nextSt then
            if aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
                (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0) then
              ∑ c : {c : C // c ∈ spec.A_cur (k₀ + t)},
                spec.pCell (k₀ + t) c.1 *
                  seqRejDrawTrans spec st₀ A_win M_cap (k₀ + t) ⟨c.1, hAWin ⟨t, hLt⟩ c.2⟩
                    aug.st R_rej aug.ptr aug.anyExhaust next
            else
              if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
                fullThreeBandTrans spec (k₀ + t) aug.st next.st else 0
          else 0) =
          (if next.st = nextSt then
            if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
              fullThreeBandTrans spec (k₀ + t) aug.st next.st else 0
          else 0) := fun _ => by rw [ite_eq_right_iff.mpr fun h => absurd h hG]
      rw [Finset.sum_congr rfl fun next _ => hUnf next]; exact hElse
  · simp only [hLt, ↓reduceDIte]; exact hElse

/-- **EXACT ZERO-TV `ℱ_{k₀}`-FIBER PUSHFORWARD OF `seqRejKernel`**:
    Gluing `pref₀` with `(ω i).st` reproduces `condPrefixProbSpace μ k₀ pref₀ hPos` **IDENTICALLY**! -/
theorem seqRejPathSpace_glue_marginal_eq_condPrefix {n N : ℕ} {C L_idx : Type*}
    [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (R_rej : ℕ) (k₀ : Fin (N + 1)) (m₁ : ℕ)
    (A_win : Finset C) (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀.1 + t.1) ⊆ A_win) (M_cap : ℕ)
    (pref₀ : Fin (k₀.1 + 1) → FullProcessState n L_idx)
    (hPos : 0 < prefixFiberProb
      (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N) k₀ pref₀)
    (E : (Fin (N + 1) → FullProcessState n L_idx) → Prop) :
    (markovPathSpace (seqRejKernel spec (pref₀ (Fin.last k₀.1)) R_rej k₀.1 m₁ A_win hAWin M_cap)
        (initSeqRejState (pref₀ (Fin.last k₀.1))) (N - k₀.1)).probOf
      (fun ω_seq => E (gluePrefixSuffix k₀ pref₀ (fun i => (ω_seq i).st))) =
    (condPrefixProbSpace
      (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N) k₀ pref₀ hPos).probOf E := by
  rw [seqRejPathSpace_marginal_eq_shifted spec (pref₀ (Fin.last k₀.1)) R_rej k₀.1 m₁ (N - k₀.1)
    A_win hAWin M_cap (fun suff => E (gluePrefixSuffix k₀ pref₀ suff))]
  exact markovPathSpace_condPrefix_glue_eq_shifted (fullThreeBandKernel spec)
    (initFullState n L_idx) k₀ pref₀ hPos E

/-- Helper: prefix marginal of `markovPathSpace K s₀ mFull` at `m₁ ≤ mFull` equals `markovPathSpace K s₀ m₁`! -/
private lemma markovPathSpace_probOf_prefix {S : Type*} [Fintype S] [DecidableEq S]
    (K : MarkovKernel S) (s₀ : S) {m₁ mFull : ℕ} (hmLe : m₁ ≤ mFull)
    (P : (Fin (m₁ + 1) → S) → Prop) :
    (markovPathSpace K s₀ mFull).probOf (fun ω => P (pathPrefix ω ⟨m₁, Nat.lt_succ_of_le hmLe⟩)) =
    (markovPathSpace K s₀ m₁).probOf P := by
  let kCut : Fin (mFull + 1) := ⟨m₁, Nat.lt_succ_of_le hmLe⟩
  unfold FinProbSpace.probOf
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun ω : Fin (mFull + 1) → S => pathPrefix ω kCut) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun pref _ => ?_
  have hFibEq : prefixFiberProb (markovPathSpace K s₀ mFull) kCut pref = pathWeight K s₀ m₁ pref :=
    prefixFiberProb_markovPathSpace_eq K s₀ kCut pref
  by_cases hP : P pref
  · rw [ite_eq_left_iff.mpr fun h => absurd hP h]
    have hSame : ∀ ω ∈ Finset.univ.filter (fun ω => pathPrefix ω kCut = pref),
        (if P (pathPrefix ω kCut) then (markovPathSpace K s₀ mFull).prob ω else 0) =
        (markovPathSpace K s₀ mFull).prob ω := fun ω hω => by
      have hPω : P (pathPrefix ω kCut) := by rw [(Finset.mem_filter.mp hω).2]; exact hP
      exact ite_eq_left_iff.mpr fun h => absurd hPω h
    rw [Finset.sum_congr rfl hSame]
    change (∑ ω ∈ Finset.univ.filter (fun ω => pathPrefix ω kCut = pref),
      (markovPathSpace K s₀ mFull).prob ω) = pathWeight K s₀ m₁ pref
    rw [← hFibEq]
    unfold prefixFiberProb prefixFiber
    refine Finset.sum_congr (by ext ω; simp) (fun _ _ => rfl)
  · rw [ite_eq_right_iff.mpr fun h => absurd h hP]
    exact Finset.sum_eq_zero fun ω hω => by
      have hNot : ¬ P (pathPrefix ω kCut) := by rw [(Finset.mem_filter.mp hω).2]; exact hP
      exact ite_eq_right_iff.mpr fun h => absurd h hNot

/-- **EXACT EXPONENTIAL SUPERMARTINGALE CURSOR TAIL BOUND (`seqRejPathSpace_ptr_upper_prob_le`)**:
    For any active cell `c₀ ∈ A_win`, `ρ_min ∈ (0, 1]`, `lam > 0` with `(1 - ρ_min) * exp lam < 1`,
    and `M_geom = (ρ_min * exp lam) / (1 - (1 - ρ_min) * exp lam)`, letting
    `μ_c₀ := ∑ t : Fin m₁, if c₀.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c₀.1 else 0`:
    `ℙ[GoodDens ∧ D_hi ≤ ptr_{m₁}(c₀)] ≤ exp(-lam * D_hi + (M_geom - 1) * μ_c₀)`!
    (Proved by exact `m₁`-step exponential supermartingale expectation `E[Z_{m₁}] ≤ 1` + Markov!) -/
theorem seqRejPathSpace_ptr_upper_prob_le {n : ℕ} {C L_idx : Type*}
    [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R_rej k₀ m₁ mFull : ℕ)
    (hmLe : m₁ ≤ mFull) (A_win : Finset C)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win) (M_cap : ℕ)
    (c₀ : {c : C // c ∈ A_win}) {ρ_min lam D_hi : ℝ}
    (hρ0 : 0 < ρ_min) (hρ1 : ρ_min ≤ 1) (hLam0 : 0 ≤ lam)
    (hDom : (1 - ρ_min) * Real.exp lam < 1) :
    let GoodDens : ℕ → FullProcessState n L_idx → Prop := fun t st =>
      st.aborted = false ∧ st.openSet ⊆ st₀.openSet ∧
      ∀ c ∈ spec.A_cur (k₀ + t),
        (st.openSet ∩ spec.cellPts c).card ≠ 0 ∧
        ρ_min * ((st₀.openSet ∩ spec.cellPts c).card : ℝ) ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)
    let M_geom : ℝ := (ρ_min * Real.exp lam) / (1 - (1 - ρ_min) * Real.exp lam)
    let μ_c0 : ℝ := ∑ t : Fin m₁, if c₀.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c₀.1 else 0
    (markovPathSpace (seqRejKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap)
        (initSeqRejState st₀) mFull).probOf
      (fun ω =>
        (∀ t : Fin m₁, GoodDens t.1 (ω ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st) ∧
        D_hi ≤ (((ω ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c₀).1 : ℝ)) ≤
    Real.exp (-lam * D_hi + (M_geom - 1) * μ_c0) := by
  intro GoodDens M_geom μ_c0
  let K := seqRejKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap
  let s₀ : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap := initSeqRejState st₀
  have hDenPos : 0 < 1 - (1 - ρ_min) * Real.exp lam := by linarith
  have hExpGe1 : 1 ≤ Real.exp lam := Real.one_le_exp hLam0
  have hMGe1 : 1 ≤ M_geom := by dsimp only [M_geom]; rw [one_le_div hDenPos]; nlinarith
  -- Step 1: One-step MGF bound for `K.trans t aug next` whenever `GoodDens t aug.st` holds!
  have hOneStep : ∀ (t : Fin m₁) (aug : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap),
      GoodDens t.1 aug.st →
      (∑ next, K.trans t.1 aug next * Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((aug.ptr c₀).1 : ℝ)))) ≤
      Real.exp ((M_geom - 1) *
        (if c₀.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c₀.1 else 0)) := by
    intro t aug hG
    have hG1 : aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
        (∀ c ∈ spec.A_cur (k₀ + t.1), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0) :=
      ⟨hG.1, hG.2.1, fun c hc => (hG.2.2 c hc).1⟩
    have hUnf : ∀ next, K.trans t.1 aug next =
        ∑ c : {c : C // c ∈ spec.A_cur (k₀ + t.1)},
          spec.pCell (k₀ + t.1) c.1 *
            seqRejDrawTrans spec st₀ A_win M_cap (k₀ + t.1) ⟨c.1, hAWin t c.2⟩
              aug.st R_rej aug.ptr aug.anyExhaust next := fun next => by
      dsimp only [K, seqRejKernel, seqRejTrans]
      simp only [t.2, ↓reduceDIte]
      exact ite_eq_left_iff.mpr fun h => absurd hG1 h
    simp_rw [hUnf, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hEach : ∀ c : {c : C // c ∈ spec.A_cur (k₀ + t.1)},
        (∑ next, spec.pCell (k₀ + t.1) c.1 *
          seqRejDrawTrans spec st₀ A_win M_cap (k₀ + t.1) ⟨c.1, hAWin t c.2⟩
            aug.st R_rej aug.ptr aug.anyExhaust next *
          Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((aug.ptr c₀).1 : ℝ)))) ≤
        spec.pCell (k₀ + t.1) c.1 * (if c.1 = c₀.1 then M_geom else 1) := fun c => by
      have hPull : ∀ next,
          spec.pCell (k₀ + t.1) c.1 *
            seqRejDrawTrans spec st₀ A_win M_cap (k₀ + t.1) ⟨c.1, hAWin t c.2⟩
              aug.st R_rej aug.ptr aug.anyExhaust next *
            Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((aug.ptr c₀).1 : ℝ))) =
          spec.pCell (k₀ + t.1) c.1 *
            (seqRejDrawTrans spec st₀ A_win M_cap (k₀ + t.1) ⟨c.1, hAWin t c.2⟩
              aug.st R_rej aug.ptr aug.anyExhaust next *
              Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((aug.ptr c₀).1 : ℝ)))) := fun _ => by ring
      rw [Finset.sum_congr rfl fun next _ => hPull next, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (spec.hp0 _ c.1 c.2)
      have hLe := seqRejDrawTrans_mgf_le spec st₀ A_win M_cap (k₀ + t.1)
        ⟨c.1, hAWin t c.2⟩ c₀ aug.st hG.2.1 (hG.2.2 c.1 c.2).1 hρ0 hρ1 hLam0 hDom
        (fun _ => (hG.2.2 c.1 c.2).2) R_rej aug.ptr aug.anyExhaust
      have hIff : ((⟨c.1, hAWin t c.2⟩ : {c : C // c ∈ A_win}) = c₀) ↔ c.1 = c₀.1 :=
        ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      by_cases hEq : c.1 = c₀.1
      · rw [ite_eq_left_iff.mpr fun h => absurd (hIff.mpr hEq) h] at hLe
        rw [ite_eq_left_iff.mpr fun h => absurd hEq h]; exact hLe
      · rw [ite_eq_right_iff.mpr fun h => absurd (hIff.mp h) hEq] at hLe
        rw [ite_eq_right_iff.mpr fun h => absurd h hEq]; exact hLe
    have hSumLe : (∑ c : {c : C // c ∈ spec.A_cur (k₀ + t.1)},
        spec.pCell (k₀ + t.1) c.1 * (if c.1 = c₀.1 then M_geom else 1)) =
        1 + (M_geom - 1) * (if c₀.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c₀.1 else 0) := by
      rw [Finset.sum_coe_sort (spec.A_cur (k₀ + t.1)) (fun c => spec.pCell (k₀ + t.1) c * (if c = c₀.1 then M_geom else 1))]
      have hSplit : ∀ c ∈ spec.A_cur (k₀ + t.1),
          spec.pCell (k₀ + t.1) c * (if c = c₀.1 then M_geom else 1) =
          spec.pCell (k₀ + t.1) c + (if c = c₀.1 then (M_geom - 1) * spec.pCell (k₀ + t.1) c else 0) := fun c _ => by
        by_cases hc : c = c₀.1
        · rw [ite_eq_left_iff.mpr fun h => absurd hc h, ite_eq_left_iff.mpr fun h => absurd hc h]; ring
        · rw [ite_eq_right_iff.mpr fun h => absurd h hc, ite_eq_right_iff.mpr fun h => absurd h hc]; ring
      rw [Finset.sum_congr rfl hSplit, Finset.sum_add_distrib, spec.hpSum]
      congr 1
      by_cases hMem : c₀.1 ∈ spec.A_cur (k₀ + t.1)
      · rw [ite_eq_left_iff.mpr fun h => absurd hMem h, Finset.sum_eq_single c₀.1]
        · simp
        · intro c _ hne; exact ite_eq_right_iff.mpr fun h => absurd h hne
        · intro h; exact (h hMem).elim
      · rw [ite_eq_right_iff.mpr fun h => absurd h hMem, mul_zero]
        exact Finset.sum_eq_zero fun c hc => ite_eq_right_iff.mpr fun h => (hMem (h ▸ hc)).elim
    calc _ ≤ ∑ c : {c : C // c ∈ spec.A_cur (k₀ + t.1)},
            spec.pCell (k₀ + t.1) c.1 * (if c.1 = c₀.1 then M_geom else 1) :=
          Finset.sum_le_sum fun c _ => hEach c
      _ = 1 + (M_geom - 1) * (if c₀.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c₀.1 else 0) := hSumLe
      _ ≤ Real.exp ((M_geom - 1) * (if c₀.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c₀.1 else 0)) := by
          linarith [Real.add_one_le_exp
            ((M_geom - 1) * (if c₀.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c₀.1 else 0))]
  -- Step 2: Induct over `j = 0, ..., m₁` to prove `E[1_{GoodDens < j} * exp(lam * ptr_j(c₀) - (M_geom - 1) ∑_{t<j} p(t, c₀))] ≤ 1`!
  let driftTerm : ℕ → ℝ := fun t =>
    (M_geom - 1) * (if c₀.1 ∈ spec.A_cur (k₀ + t) then spec.pCell (k₀ + t) c₀.1 else 0)
  have hInd : ∀ j : ℕ, (hj : j ≤ m₁) →
      (∑ ω : Fin (j + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
        pathWeight K s₀ j ω *
          (if ∀ t : Fin j, GoodDens t.1 (ω t.castSucc).st then
            Real.exp (lam * (((ω (Fin.last j)).ptr c₀).1 : ℝ) - ∑ t ∈ Finset.range j, driftTerm t)
          else 0)) ≤ 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
      have hBij : (∑ ω : Fin 1 → SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
            pathWeight K s₀ 0 ω *
              (if ∀ t : Fin 0, GoodDens t.1 (ω t.castSucc).st then
                Real.exp (lam * (((ω (Fin.last 0)).ptr c₀).1 : ℝ)) else 0)) =
          ∑ a : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
            (if a = s₀ then (1 : ℝ) else 0) * Real.exp (lam * (((a.ptr c₀).1 : ℝ))) := by
        apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) _)
        intro ω
        unfold pathWeight; simp only [Fin.prod_univ_zero, mul_one, Equiv.funUnique_apply]
        have h0 : (default : Fin 1) = 0 := rfl
        have hL : (Fin.last 0 : Fin 1) = 0 := rfl
        rw [h0, hL]; simp
      rw [hBij, Finset.sum_eq_single s₀]
      · simp [s₀, initSeqRejState]
      · intro a _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ j ih =>
      intro hjSucc
      have hjLt : j < m₁ := Nat.lt_of_succ_le hjSucc
      let eSnoc : (Fin (j + 2) → SeqRejState n L_idx {c : C // c ∈ A_win} M_cap) ≃
          (Fin (j + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} M_cap) ×
          SeqRejState n L_idx {c : C // c ∈ A_win} M_cap :=
        { toFun := fun ω => (fun i => ω i.castSucc, ω (Fin.last (j + 1)))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun ω => funext fun i => Fin.lastCases (by simp) (fun _ => by simp) i
          right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => by simp) (by simp) }
      rw [← Equiv.sum_comp eSnoc.symm, Fintype.sum_prod_type]
      have hStepFac : ∀ (f : Fin (j + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} M_cap)
          (next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap),
          pathWeight K s₀ (j + 1) (eSnoc.symm (f, next)) *
            (if ∀ t : Fin (j + 1), GoodDens t.1 (eSnoc.symm (f, next) t.castSucc).st then
              Real.exp (lam * (((eSnoc.symm (f, next) (Fin.last (j + 1))).ptr c₀).1 : ℝ) -
                ∑ t ∈ Finset.range (j + 1), driftTerm t)
            else 0) =
          (pathWeight K s₀ j f *
            (if (∀ t : Fin j, GoodDens t.1 (f t.castSucc).st) ∧ GoodDens j (f (Fin.last j)).st then
              Real.exp (lam * (((f (Fin.last j)).ptr c₀).1 : ℝ) - ∑ t ∈ Finset.range j, driftTerm t)
            else 0)) *
          (Real.exp (-driftTerm j) *
            (K.trans j (f (Fin.last j)) next *
              Real.exp (lam * (((next.ptr c₀).1 : ℝ) - (((f (Fin.last j)).ptr c₀).1 : ℝ))))) := by
        intro f next
        have hPW : pathWeight K s₀ (j + 1) (eSnoc.symm (f, next)) =
            pathWeight K s₀ j f * K.trans j (f (Fin.last j)) next := by
          unfold pathWeight
          have hSn : eSnoc.symm (f, next) = Fin.snoc (α := fun _ => _) f next := rfl
          rw [hSn, Fin.prod_univ_castSucc, ← mul_assoc]
          have h0 : Fin.snoc (α := fun _ => _) f next (0 : Fin (j + 2)) = f 0 := by
            have h0c : (0 : Fin (j + 2)) = (0 : Fin (j + 1)).castSucc := rfl
            rw [h0c]; simp only [Fin.snoc_castSucc]
          rw [h0]; congr 1
          · congr 1
            refine Finset.prod_congr rfl fun t _ => ?_
            have h1 : Fin.snoc (α := fun _ => _) f next t.castSucc.castSucc = f t.castSucc := by
              simp only [Fin.snoc_castSucc]
            have h2 : Fin.snoc (α := fun _ => _) f next t.castSucc.succ = f t.succ := by
              have hEq : t.castSucc.succ = t.succ.castSucc := Fin.ext (by simp)
              rw [hEq]; simp only [Fin.snoc_castSucc]
            rw [h1, h2]; rfl
          · have h1 : Fin.snoc (α := fun _ => _) f next (Fin.last j).castSucc = f (Fin.last j) := by
              simp only [Fin.snoc_castSucc]
            have h2 : Fin.snoc (α := fun _ => _) f next (Fin.last (j + 1)) = next := by
              simp only [Fin.snoc_last]
            have hL : (Fin.last j : Fin (j + 1)).succ = Fin.last (j + 1) := by ext; simp
            rw [hL, h1, h2]; rfl
        have hGoodIff : (∀ t : Fin (j + 1), GoodDens t.1 (eSnoc.symm (f, next) t.castSucc).st) ↔
            ((∀ t : Fin j, GoodDens t.1 (f t.castSucc).st) ∧ GoodDens j (f (Fin.last j)).st) := by
          have hSn : ∀ i : Fin (j + 1), eSnoc.symm (f, next) i.castSucc = f i := fun i => by
            change Fin.snoc (α := fun _ => _) f next i.castSucc = f i; simp
          simp_rw [hSn]
          constructor
          · intro h; exact ⟨fun t => h t.castSucc, h (Fin.last j)⟩
          · rintro ⟨h1, h2⟩ t
            exact Fin.lastCases h2 h1 t
        have hLast : eSnoc.symm (f, next) (Fin.last (j + 1)) = next := by
          change Fin.snoc (α := fun _ => _) f next (Fin.last (j + 1)) = next; simp
        rw [hPW, hLast]
        by_cases hG : (∀ t : Fin j, GoodDens t.1 (f t.castSucc).st) ∧ GoodDens j (f (Fin.last j)).st
        · rw [ite_eq_left_iff.mpr fun h => absurd (hGoodIff.mpr hG) h,
              ite_eq_left_iff.mpr fun h => absurd hG h, Finset.sum_range_succ]
          have hExpSplit :
              Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((f (Fin.last j)).ptr c₀).1)) *
                Real.exp (-driftTerm j) *
                Real.exp (lam * (((f (Fin.last j)).ptr c₀).1 : ℝ) - ∑ t ∈ Finset.range j, driftTerm t) =
              Real.exp (lam * (((next.ptr c₀).1 : ℝ)) - ((∑ t ∈ Finset.range j, driftTerm t) + driftTerm j)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc pathWeight K s₀ j f * K.trans j (f (Fin.last j)) next *
                Real.exp (lam * (((next.ptr c₀).1 : ℝ)) - ((∑ t ∈ Finset.range j, driftTerm t) + driftTerm j))
              = pathWeight K s₀ j f * K.trans j (f (Fin.last j)) next *
                (Real.exp (lam * (((next.ptr c₀).1 : ℝ) - ((f (Fin.last j)).ptr c₀).1)) *
                  Real.exp (-driftTerm j) *
                  Real.exp (lam * (((f (Fin.last j)).ptr c₀).1 : ℝ) - ∑ t ∈ Finset.range j, driftTerm t)) := by
                rw [hExpSplit]
            _ = _ := by ring
        · rw [ite_eq_right_iff.mpr fun h => absurd (hGoodIff.mp h) hG,
              ite_eq_right_iff.mpr fun h => absurd h hG]; ring
      simp_rw [hStepFac, ← Finset.mul_sum]
      refine le_trans ?_ (ih hjLt.le)
      refine Finset.sum_le_sum fun f _ => ?_
      by_cases hG : (∀ t : Fin j, GoodDens t.1 (f t.castSucc).st) ∧ GoodDens j (f (Fin.last j)).st
      · rw [ite_eq_left_iff.mpr fun h => absurd hG h, ite_eq_left_iff.mpr fun h => absurd hG.1 h]
        have h1Step := hOneStep ⟨j, hjLt⟩ (f (Fin.last j)) hG.2
        have hProdLe : Real.exp (-driftTerm j) *
            (∑ next, K.trans j (f (Fin.last j)) next *
              Real.exp (lam * (((next.ptr c₀).1 : ℝ) - (((f (Fin.last j)).ptr c₀).1 : ℝ)))) ≤ 1 := by
          calc _ ≤ Real.exp (-driftTerm j) * Real.exp (driftTerm j) :=
                mul_le_mul_of_nonneg_left h1Step (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hFacNN : 0 ≤ pathWeight K s₀ j f *
            Real.exp (lam * (((f (Fin.last j)).ptr c₀).1 : ℝ) - ∑ t ∈ Finset.range j, driftTerm t) :=
          mul_nonneg (pathWeight_nonneg _ _ _ _) (Real.exp_pos _).le
        calc _ ≤ (pathWeight K s₀ j f *
              Real.exp (lam * (((f (Fin.last j)).ptr c₀).1 : ℝ) - ∑ t ∈ Finset.range j, driftTerm t)) * 1 :=
              mul_le_mul_of_nonneg_left hProdLe hFacNN
          _ = _ := mul_one _
      · rw [ite_eq_right_iff.mpr fun h => absurd h hG, mul_zero, zero_mul]
        exact mul_nonneg (pathWeight_nonneg _ _ _ _) (by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl])
  -- Step 3: Project `mFull`-step path space to the `m₁`-prefix and apply Markov's inequality!
  have hProj :
      (markovPathSpace K s₀ mFull).probOf
        (fun ω =>
          (∀ t : Fin m₁, GoodDens t.1 (ω ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st) ∧
          D_hi ≤ (((ω ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c₀).1 : ℝ)) =
      (markovPathSpace K s₀ m₁).probOf
        (fun pref =>
          (∀ t : Fin m₁, GoodDens t.1 (pref t.castSucc).st) ∧
          D_hi ≤ (((pref (Fin.last m₁)).ptr c₀).1 : ℝ)) :=
    markovPathSpace_probOf_prefix K s₀ hmLe
      (fun pref => (∀ t : Fin m₁, GoodDens t.1 (pref t.castSucc).st) ∧
        D_hi ≤ (((pref (Fin.last m₁)).ptr c₀).1 : ℝ))
  rw [hProj]
  have hSumDrift : (∑ t ∈ Finset.range m₁, driftTerm t) = (M_geom - 1) * μ_c0 := by
    dsimp only [driftTerm, μ_c0]
    rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  have hMarkov :
      (markovPathSpace K s₀ m₁).probOf
        (fun pref =>
          (∀ t : Fin m₁, GoodDens t.1 (pref t.castSucc).st) ∧
          D_hi ≤ (((pref (Fin.last m₁)).ptr c₀).1 : ℝ)) ≤
      Real.exp (-lam * D_hi + (M_geom - 1) * μ_c0) *
        (∑ pref : Fin (m₁ + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
          pathWeight K s₀ m₁ pref *
            (if ∀ t : Fin m₁, GoodDens t.1 (pref t.castSucc).st then
              Real.exp (lam * (((pref (Fin.last m₁)).ptr c₀).1 : ℝ) - ∑ t ∈ Finset.range m₁, driftTerm t)
            else 0)) := by
    unfold FinProbSpace.probOf markovPathSpace; dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun pref _ => ?_
    split_ifs with hGD hG
    · rw [hSumDrift]
      have hExpGe : 1 ≤ Real.exp (-lam * D_hi + (M_geom - 1) * μ_c0) *
          Real.exp (lam * (((pref (Fin.last m₁)).ptr c₀).1 : ℝ) - (M_geom - 1) * μ_c0) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have : 0 ≤ lam * ((((pref (Fin.last m₁)).ptr c₀).1 : ℝ) - D_hi) :=
          mul_nonneg hLam0 (by linarith [hGD.2])
        linarith
      calc pathWeight K s₀ m₁ pref
          = pathWeight K s₀ m₁ pref * 1 := (mul_one _).symm
        _ ≤ pathWeight K s₀ m₁ pref *
            (Real.exp (-lam * D_hi + (M_geom - 1) * μ_c0) *
              Real.exp (lam * (((pref (Fin.last m₁)).ptr c₀).1 : ℝ) - (M_geom - 1) * μ_c0)) :=
            mul_le_mul_of_nonneg_left hExpGe (pathWeight_nonneg _ _ _ _)
        _ = _ := by ring
    · exact absurd hGD.1 hG
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (pathWeight_nonneg _ _ _ _) (Real.exp_pos _).le)
    · simp
  calc _ ≤ Real.exp (-lam * D_hi + (M_geom - 1) * μ_c0) *
          (∑ pref, pathWeight K s₀ m₁ pref *
            (if ∀ t : Fin m₁, GoodDens t.1 (pref t.castSucc).st then
              Real.exp (lam * (((pref (Fin.last m₁)).ptr c₀).1 : ℝ) - ∑ t ∈ Finset.range m₁, driftTerm t)
            else 0)) := hMarkov
    _ ≤ Real.exp (-lam * D_hi + (M_geom - 1) * μ_c0) * 1 :=
        mul_le_mul_of_nonneg_left (hInd m₁ le_rfl) (Real.exp_pos _).le
    _ = Real.exp (-lam * D_hi + (M_geom - 1) * μ_c0) := mul_one _

/-- **EXACT WINDOW EXHAUSTION BOUND ON `seqRejKernel`**:
    `ℙ[GoodDens ∧ anyExhaust_{m₁} = true] ≤ (m₁ : ℝ) * (1 - ρ_min) ^ R_rej`! -/
theorem seqRejPathSpace_exhaust_prob_le {n : ℕ} {C L_idx : Type*}
    [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R_rej k₀ m₁ mFull : ℕ)
    (hmLe : m₁ ≤ mFull) (A_win : Finset C)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win) (M_cap : ℕ)
    {ρ_min : ℝ} (hρ0 : 0 ≤ ρ_min) (hρ1 : ρ_min ≤ 1) :
    let GoodDens : ℕ → FullProcessState n L_idx → Prop := fun t st =>
      st.aborted = false ∧ st.openSet ⊆ st₀.openSet ∧
      ∀ c ∈ spec.A_cur (k₀ + t),
        (st.openSet ∩ spec.cellPts c).card ≠ 0 ∧
        ρ_min * ((st₀.openSet ∩ spec.cellPts c).card : ℝ) ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)
    (markovPathSpace (seqRejKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap)
        (initSeqRejState st₀) mFull).probOf
      (fun ω =>
        (ω ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = true ∧
        ∀ t : Fin m₁, GoodDens t.1 (ω ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st) ≤
    (m₁ : ℝ) * (1 - ρ_min) ^ R_rej := by
  intro GoodDens
  let K := seqRejKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap
  let s₀ : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap := initSeqRejState st₀
  -- Step 1: One-step exhaustion probability from any `aug` with `aug.anyExhaust = false` and `GoodDens t aug.st`!
  have hStepEx : ∀ (t : Fin m₁) (aug : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap),
      aug.anyExhaust = false → GoodDens t.1 aug.st →
      (∑ next, if next.anyExhaust = true then K.trans t.1 aug next else 0) ≤ (1 - ρ_min) ^ R_rej := by
    intro t aug hF hG
    have hG1 : aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
        (∀ c ∈ spec.A_cur (k₀ + t.1), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0) :=
      ⟨hG.1, hG.2.1, fun c hc => (hG.2.2 c hc).1⟩
    have hUnf : ∀ next, (if next.anyExhaust = true then K.trans t.1 aug next else 0) =
        ∑ c : {c : C // c ∈ spec.A_cur (k₀ + t.1)},
          spec.pCell (k₀ + t.1) c.1 *
            (if next.anyExhaust = true then
              seqRejDrawTrans spec st₀ A_win M_cap (k₀ + t.1) ⟨c.1, hAWin t c.2⟩
                aug.st R_rej aug.ptr false next else 0) := fun next => by
      dsimp only [K, seqRejKernel, seqRejTrans]
      simp only [t.2, ↓reduceDIte]
      rw [ite_eq_left_iff.mpr fun h => absurd hG1 h, hF]
      by_cases hex : next.anyExhaust = true
      · rw [ite_eq_left_iff.mpr fun h => absurd hex h]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [ite_eq_left_iff.mpr fun h => absurd hex h]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hex]
        symm; exact Finset.sum_eq_zero fun c _ => by rw [ite_eq_right_iff.mpr fun h => absurd h hex, mul_zero]
    rw [Finset.sum_congr rfl fun next _ => hUnf next, Finset.sum_comm]
    calc _ = ∑ c : {c : C // c ∈ spec.A_cur (k₀ + t.1)},
            spec.pCell (k₀ + t.1) c.1 *
              (∑ next, if next.anyExhaust = true then
                seqRejDrawTrans spec st₀ A_win M_cap (k₀ + t.1) ⟨c.1, hAWin t c.2⟩
                  aug.st R_rej aug.ptr false next else 0) :=
          Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ c : {c : C // c ∈ spec.A_cur (k₀ + t.1)}, spec.pCell (k₀ + t.1) c.1 * (1 - ρ_min) ^ R_rej :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
            (seqRejDrawTrans_exhaust_prob_le spec st₀ A_win M_cap (k₀ + t.1)
              ⟨c.1, hAWin t c.2⟩ aug.st hG.2.1 (hG.2.2 c.1 c.2).1 hρ0 hρ1 (hG.2.2 c.1 c.2).2 R_rej aug.ptr)
            (spec.hp0 _ c.1 c.2)
      _ = (∑ c : {c : C // c ∈ spec.A_cur (k₀ + t.1)}, spec.pCell (k₀ + t.1) c.1) * (1 - ρ_min) ^ R_rej :=
          (Finset.sum_mul _ _ _).symm
      _ = (1 - ρ_min) ^ R_rej := by rw [Finset.sum_coe_sort, spec.hpSum, one_mul]
  -- Step 2: Induct on `j ≤ m₁`!
  have hInd : ∀ j : ℕ, (hj : j ≤ m₁) →
      (markovPathSpace K s₀ j).probOf
        (fun pref => (pref (Fin.last j)).anyExhaust = true ∧
          ∀ t : Fin j, GoodDens t.1 (pref t.castSucc).st) ≤
      (j : ℝ) * (1 - ρ_min) ^ R_rej := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_mul]
      unfold FinProbSpace.probOf markovPathSpace; dsimp only
      apply le_of_eq
      refine Finset.sum_eq_zero fun pref _ => ?_
      split_ifs with h
      · unfold pathWeight; simp only [Fin.prod_univ_zero, mul_one]
        have hNe : pref 0 ≠ s₀ := fun hEq => by
          have h0 : pref (Fin.last 0) = s₀ := hEq
          have hF := h.1; rw [h0] at hF; cases hF
        exact ite_eq_right_iff.mpr fun hEq => absurd hEq hNe
      · rfl
    | succ j ih =>
      intro hjSucc
      have hjLt : j < m₁ := Nat.lt_of_succ_le hjSucc
      let eSnoc : (Fin (j + 2) → SeqRejState n L_idx {c : C // c ∈ A_win} M_cap) ≃
          (Fin (j + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} M_cap) ×
          SeqRejState n L_idx {c : C // c ∈ A_win} M_cap :=
        { toFun := fun ω => (fun i => ω i.castSucc, ω (Fin.last (j + 1)))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun ω => funext fun i => Fin.lastCases (by simp) (fun _ => by simp) i
          right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => by simp) (by simp) }
      unfold FinProbSpace.probOf markovPathSpace; dsimp only
      rw [← Equiv.sum_comp eSnoc.symm, Fintype.sum_prod_type]
      have hPW : ∀ (f : Fin (j + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} M_cap)
          (next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap),
          pathWeight K s₀ (j + 1) (eSnoc.symm (f, next)) =
            pathWeight K s₀ j f * K.trans j (f (Fin.last j)) next := by
        intro f next
        unfold pathWeight
        have hSn : eSnoc.symm (f, next) = Fin.snoc (α := fun _ => _) f next := rfl
        rw [hSn, Fin.prod_univ_castSucc, ← mul_assoc]
        have h0 : Fin.snoc (α := fun _ => _) f next (0 : Fin (j + 2)) = f 0 := by
          have h0c : (0 : Fin (j + 2)) = (0 : Fin (j + 1)).castSucc := rfl
          rw [h0c]; simp only [Fin.snoc_castSucc]
        rw [h0]; congr 1
        · congr 1
          refine Finset.prod_congr rfl fun t _ => ?_
          have h1 : Fin.snoc (α := fun _ => _) f next t.castSucc.castSucc = f t.castSucc := by
            simp only [Fin.snoc_castSucc]
          have h2 : Fin.snoc (α := fun _ => _) f next t.castSucc.succ = f t.succ := by
            have hEq : t.castSucc.succ = t.succ.castSucc := Fin.ext (by simp)
            rw [hEq]; simp only [Fin.snoc_castSucc]
          rw [h1, h2]; rfl
        · have h1 : Fin.snoc (α := fun _ => _) f next (Fin.last j).castSucc = f (Fin.last j) := by
            simp only [Fin.snoc_castSucc]
          have h2 : Fin.snoc (α := fun _ => _) f next (Fin.last (j + 1)) = next := by
            simp only [Fin.snoc_last]
          have hL : (Fin.last j : Fin (j + 1)).succ = Fin.last (j + 1) := by ext; simp
          rw [hL, h1, h2]; rfl
      have hGoodIff : ∀ (f : Fin (j + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} M_cap)
          (next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap),
          ((eSnoc.symm (f, next) (Fin.last (j + 1))).anyExhaust = true ∧
            ∀ t : Fin (j + 1), GoodDens t.1 (eSnoc.symm (f, next) t.castSucc).st) ↔
          (next.anyExhaust = true ∧ (∀ t : Fin j, GoodDens t.1 (f t.castSucc).st) ∧
            GoodDens j (f (Fin.last j)).st) := by
        intro f next
        have hSn : ∀ i : Fin (j + 1), eSnoc.symm (f, next) i.castSucc = f i := fun i => by
          change Fin.snoc (α := fun _ => _) f next i.castSucc = f i; simp
        have hLast : eSnoc.symm (f, next) (Fin.last (j + 1)) = next := by
          change Fin.snoc (α := fun _ => _) f next (Fin.last (j + 1)) = next; simp
        simp_rw [hSn, hLast]
        constructor
        · rintro ⟨hEx, hG⟩; exact ⟨hEx, fun t => hG t.castSucc, hG (Fin.last j)⟩
        · rintro ⟨hEx, h1, h2⟩; exact ⟨hEx, fun t => Fin.lastCases h2 h1 t⟩
      have hRowLe : ∀ f : Fin (j + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
          (∑ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
            if (eSnoc.symm (f, next) (Fin.last (j + 1))).anyExhaust = true ∧
                ∀ t : Fin (j + 1), GoodDens t.1 (eSnoc.symm (f, next) t.castSucc).st then
              pathWeight K s₀ (j + 1) (eSnoc.symm (f, next))
            else 0) ≤
          (if (f (Fin.last j)).anyExhaust = true ∧ ∀ t : Fin j, GoodDens t.1 (f t.castSucc).st then
            pathWeight K s₀ j f else 0) +
          pathWeight K s₀ j f * (1 - ρ_min) ^ R_rej := by
        intro f
        by_cases hG : (∀ t : Fin j, GoodDens t.1 (f t.castSucc).st) ∧ GoodDens j (f (Fin.last j)).st
        · have hEq : ∀ next, (if (eSnoc.symm (f, next) (Fin.last (j + 1))).anyExhaust = true ∧
                ∀ t : Fin (j + 1), GoodDens t.1 (eSnoc.symm (f, next) t.castSucc).st then
              pathWeight K s₀ (j + 1) (eSnoc.symm (f, next)) else 0) =
              pathWeight K s₀ j f *
                (if next.anyExhaust = true then K.trans j (f (Fin.last j)) next else 0) := fun next => by
            rw [hPW]
            by_cases h2 : next.anyExhaust = true
            · rw [ite_eq_left_iff.mpr fun h => absurd ((hGoodIff f next).mpr ⟨h2, hG⟩) h,
                  ite_eq_left_iff.mpr fun h => absurd h2 h]
            · rw [ite_eq_right_iff.mpr fun h => absurd ((hGoodIff f next).mp h).1 h2,
                  ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
          rw [Finset.sum_congr rfl fun next _ => hEq next, ← Finset.mul_sum]
          cases hEx : (f (Fin.last j)).anyExhaust
          · have hZ : (if false = true ∧ ∀ t : Fin j, GoodDens t.1 (f t.castSucc).st then
                pathWeight K s₀ j f else 0) = 0 :=
              ite_eq_right_iff.mpr fun h => by cases h.1
            rw [hZ, zero_add]
            exact mul_le_mul_of_nonneg_left (hStepEx ⟨j, hjLt⟩ (f (Fin.last j)) hEx hG.2)
              (pathWeight_nonneg _ _ _ _)
          · rw [ite_eq_left_iff.mpr fun h => absurd ⟨rfl, hG.1⟩ h]
            have hSumLe1 : (∑ next, if next.anyExhaust = true then K.trans j (f (Fin.last j)) next else 0) ≤ 1 := by
              calc _ ≤ ∑ next, K.trans j (f (Fin.last j)) next :=
                    Finset.sum_le_sum fun next _ => by split_ifs <;> [exact le_rfl; exact K.nonneg _ _ _]
                _ = 1 := K.sum_one j (f (Fin.last j))
            have hT2 : 0 ≤ pathWeight K s₀ j f * (1 - ρ_min) ^ R_rej :=
              mul_nonneg (pathWeight_nonneg _ _ _ _) (pow_nonneg (sub_nonneg.mpr hρ1) _)
            have hT1 : pathWeight K s₀ j f *
                (∑ next, if next.anyExhaust = true then K.trans j (f (Fin.last j)) next else 0) ≤
                pathWeight K s₀ j f := by
              calc _ ≤ pathWeight K s₀ j f * 1 :=
                    mul_le_mul_of_nonneg_left hSumLe1 (pathWeight_nonneg _ _ _ _)
                _ = _ := mul_one _
            linarith
        · have hZero : (∑ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
              if (eSnoc.symm (f, next) (Fin.last (j + 1))).anyExhaust = true ∧
                  ∀ t : Fin (j + 1), GoodDens t.1 (eSnoc.symm (f, next) t.castSucc).st then
                pathWeight K s₀ (j + 1) (eSnoc.symm (f, next)) else 0) = 0 :=
            Finset.sum_eq_zero fun next _ =>
              ite_eq_right_iff.mpr fun h => absurd ((hGoodIff f next).mp h).2 hG
          rw [hZero]
          refine add_nonneg (by split_ifs <;> [exact pathWeight_nonneg _ _ _ _; exact le_rfl])
            (mul_nonneg (pathWeight_nonneg _ _ _ _) (pow_nonneg (sub_nonneg.mpr hρ1) _))
      have hStepSum :
          (∑ f : Fin (j + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
            ∑ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
              if (eSnoc.symm (f, next) (Fin.last (j + 1))).anyExhaust = true ∧
                  ∀ t : Fin (j + 1), GoodDens t.1 (eSnoc.symm (f, next) t.castSucc).st then
                pathWeight K s₀ (j + 1) (eSnoc.symm (f, next)) else 0) ≤
          ∑ f : Fin (j + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
            ((if (f (Fin.last j)).anyExhaust = true ∧ ∀ t : Fin j, GoodDens t.1 (f t.castSucc).st then
                pathWeight K s₀ j f else 0) + pathWeight K s₀ j f * (1 - ρ_min) ^ R_rej) :=
        Finset.sum_le_sum fun f _ => hRowLe f
      have hRhsEq :
          (∑ f : Fin (j + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
            ((if (f (Fin.last j)).anyExhaust = true ∧ ∀ t : Fin j, GoodDens t.1 (f t.castSucc).st then
                pathWeight K s₀ j f else 0) + pathWeight K s₀ j f * (1 - ρ_min) ^ R_rej)) =
          (markovPathSpace K s₀ j).probOf
            (fun pref => (pref (Fin.last j)).anyExhaust = true ∧
              ∀ t : Fin j, GoodDens t.1 (pref t.castSucc).st) +
          (∑ f, (markovPathSpace K s₀ j).prob f) * (1 - ρ_min) ^ R_rej := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 1
        unfold FinProbSpace.probOf markovPathSpace; dsimp only
        exact Finset.sum_congr rfl fun f _ => by split_ifs <;> first | rfl | contradiction
      refine le_trans (le_of_eq ?_) (le_trans hStepSum ?_)
      · exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun next _ => by
          split_ifs <;> first | rfl | contradiction
      · rw [hRhsEq, (markovPathSpace K s₀ j).sum_prob]
        calc _ ≤ (j : ℝ) * (1 - ρ_min) ^ R_rej + 1 * (1 - ρ_min) ^ R_rej :=
              add_le_add (ih hjLt.le) le_rfl
          _ = ((j + 1 : ℕ) : ℝ) * (1 - ρ_min) ^ R_rej := by push_cast; ring
  -- Step 3: Project `mFull`-step path space to the `m₁`-prefix!
  have hProj :
      (markovPathSpace K s₀ mFull).probOf
        (fun ω =>
          (ω ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = true ∧
          ∀ t : Fin m₁, GoodDens t.1 (ω ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st) =
      (markovPathSpace K s₀ m₁).probOf
        (fun pref =>
          (pref (Fin.last m₁)).anyExhaust = true ∧
          ∀ t : Fin m₁, GoodDens t.1 (pref t.castSucc).st) :=
    markovPathSpace_probOf_prefix K s₀ hmLe
      (fun pref => (pref (Fin.last m₁)).anyExhaust = true ∧
        ∀ t : Fin m₁, GoodDens t.1 (pref t.castSucc).st)
  rw [hProj]
  exact hInd m₁ le_rfl

end NoThreeInLine.Closure
