import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import NoThreeInLine.Prob.Freedman
import NoThreeInLine.Process.ThreeBandProcess
import NoThreeInLine.Closure.StoppingTimes

/-!
# Prefix-Determined Stopping Rules, Canonical Path Filtration, and Markov One-Step Conditional Expectation

Integrates the finite-trajectory stopping-time framework with `NoThreeInLine.Prob.FinFiltration`
and `NoThreeInLine.Process.markovPathSpace`:
1. **`pathPrefix` & `pathFiltration`**: canonical discrete filtration `ℱ_k` on `Fin (N + 1) → S`
   recording the trajectory prefix `ω 0, …, ω (min k N)`;
2. **`FailureRule`, `prefixStop`, `firstFailure_le_iff`, `firstFailure_eq_iff`**: every failure rule
   depending only on the prefix up to step `k` produces an adapted stopping time
   (`prefixStop_le_isMeasurable`, `globalStop_gt_isMeasurable`), ruling out filtration circularity
   for `H_good(i) = {I > i - 1} ∈ ℱ_{i-1}` and Freedman supermartingale bounds;
3. **`prob_prefixStop_at_global_le_sum`**: per-step first-failure decomposition at the global
   minimum `I = globalStop I_ext I_glo I_con I_stk`;
4. **`markovPathSpace_condExp_oneStep`**: exact finite-horizon Markov property proving that under
   `markovPathSpace K s₀ N`, the fiber-average conditional expectation `condExp (pathFiltration S N) k`
   of any function `f (ω (k + 1))` equals `∑ next, K.trans k (ω k) next * f next`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Process

/-! ### 1. Trajectory Prefixes & Canonical Path Filtration -/

/-- Restricts an `N`-step trajectory `ω : Fin (N + 1) → S` to its prefix up to step `k : Fin (N + 1)`. -/
def pathPrefix {S : Type*} {N : ℕ} (ω : Fin (N + 1) → S) (k : Fin (N + 1)) :
    Fin (k.1 + 1) → S :=
  fun i => ω ⟨i.1, lt_of_lt_of_le i.2 (Nat.succ_le_succ (Nat.le_of_lt_succ k.2))⟩

/-- Canonical path filtration `ℱ_k` on `Fin (N + 1) → S`: history at step `k` is the prefix up to `min k N`. -/
def pathFiltration (S : Type*) (N : ℕ) : FinFiltration (Fin (N + 1) → S) where
  Hist k := Fin (min k N + 1) → S
  hist k ω := pathPrefix ω ⟨min k N, Nat.lt_succ_of_le (Nat.min_le_right k N)⟩
  refine k ω₁ ω₂ hEq := by
    funext i
    have hi0 : i.1 < min k N + 1 := i.2
    have hi : i.1 < min (k + 1) N + 1 := by omega
    have hAt := congrFun hEq ⟨i.1, hi⟩
    simpa [pathPrefix] using hAt

lemma pathPrefix_eq_of_agree {S : Type*} {N : ℕ}
    {ω₁ ω₂ : Fin (N + 1) → S} {j k : Fin (N + 1)}
    (hjk : j ≤ k) (hAgree : ∀ i ≤ k, ω₁ i = ω₂ i) :
    pathPrefix ω₁ j = pathPrefix ω₂ j := by
  funext i
  apply hAgree
  exact (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ i.2)).trans hjk

lemma agree_of_pathFiltration_eq {S : Type*} {N : ℕ} {k : ℕ} (hk : k ≤ N)
    {ω₁ ω₂ : Fin (N + 1) → S}
    (hEq : (pathFiltration S N).hist k ω₁ = (pathFiltration S N).hist k ω₂) :
    ∀ i : Fin (N + 1), i.1 ≤ k → ω₁ i = ω₂ i := by
  intro i hi
  have hMin : min k N = k := Nat.min_eq_left hk
  have hiLt : i.1 < min k N + 1 := by omega
  have hAt := congrFun hEq ⟨i.1, hiLt⟩
  simpa [pathFiltration, pathPrefix] using hAt

/-- Any state functional `g (ω k)` evaluated at step `k ≤ N` is `ℱ_k`-measurable. -/
theorem stateEval_isMeasurable {S α : Type*} {N k : ℕ} (hk : k ≤ N) (g : S → α) :
    FinProbSpace.IsMeasurable (pathFiltration S N) k
      (fun ω => g (ω ⟨k, Nat.lt_succ_of_le hk⟩)) := by
  intro ω₁ ω₂ hEq
  dsimp only
  have hAt := agree_of_pathFiltration_eq hk hEq ⟨k, Nat.lt_succ_of_le hk⟩ le_rfl
  rw [hAt]

/-! ### 2. Prefix-Determined Failure Rules & Adapted Stopping Times -/

/-- Earliest violation within `{0, …, N}`, returning `N + 1` if no violation occurs. -/
noncomputable def firstFailure {N : ℕ} (bad : Fin (N + 1) → Prop) : ℕ :=
  let hits := Finset.univ.filter bad
  if h : hits.Nonempty then (hits.min' h).1 else N + 1

theorem firstFailure_le_iff {N : ℕ} (bad : Fin (N + 1) → Prop) (k : Fin (N + 1)) :
    firstFailure bad ≤ k.1 ↔ ∃ j ≤ k, bad j := by
  unfold firstFailure
  dsimp only
  set hits := Finset.univ.filter bad
  by_cases h : hits.Nonempty
  · rw [dif_pos h]
    constructor
    · intro hMin
      exact ⟨hits.min' h, Fin.le_iff_val_le_val.mpr hMin,
        (Finset.mem_filter.mp (hits.min'_mem h)).2⟩
    · rintro ⟨j, hj, hjBad⟩
      have hjHits : j ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjBad⟩
      exact Fin.le_iff_val_le_val.mp ((hits.min'_le j hjHits).trans hj)
  · rw [dif_neg h]
    constructor
    · exact fun hLe => (Nat.not_le_of_lt k.2 hLe).elim
    · rintro ⟨j, _, hjBad⟩
      exact (h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjBad⟩⟩).elim

theorem firstFailure_eq_iff {N : ℕ} (bad : Fin (N + 1) → Prop) (k : Fin (N + 1)) :
    firstFailure bad = k.1 ↔ bad k ∧ ∀ j < k, ¬ bad j := by
  constructor
  · intro h
    obtain ⟨j, hj, hjBad⟩ := (firstFailure_le_iff bad k).mp h.le
    have hjMin : firstFailure bad ≤ j.1 := (firstFailure_le_iff bad j).mpr ⟨j, le_rfl, hjBad⟩
    have hkj : k ≤ j := Fin.le_iff_val_le_val.mpr (h ▸ hjMin)
    have hEq := le_antisymm hkj hj
    refine ⟨hEq ▸ hjBad, ?_⟩
    intro i hi hiBad
    have hMin : firstFailure bad ≤ i.1 := (firstFailure_le_iff bad i).mpr ⟨i, le_rfl, hiBad⟩
    exact Nat.not_le_of_lt (Fin.lt_iff_val_lt_val.mp hi) (h ▸ hMin)
  · rintro ⟨hBad, hEarlier⟩
    have hMax : firstFailure bad ≤ k.1 := (firstFailure_le_iff bad k).mpr ⟨k, le_rfl, hBad⟩
    refine le_antisymm hMax (Nat.le_of_not_gt ?_)
    intro hLt
    let j : Fin (N + 1) := ⟨firstFailure bad, lt_trans hLt k.2⟩
    obtain ⟨i, hij, hiBad⟩ := (firstFailure_le_iff bad j).mp le_rfl
    have hjk : j < k := Fin.lt_iff_val_lt_val.mpr hLt
    exact hEarlier i (lt_of_le_of_lt hij hjk) hiBad

/-- A prefix-adapted failure rule at horizon `N`: may inspect the entire trajectory up to step `k`. -/
abbrev FailureRule (S : Type*) (N : ℕ) :=
  (k : Fin (N + 1)) → (Fin (k.1 + 1) → S) → Prop

/-- Stopping time induced by a `FailureRule`. -/
noncomputable def prefixStop {S : Type*} {N : ℕ}
    (rule : FailureRule S N) (ω : Fin (N + 1) → S) : ℕ :=
  firstFailure (fun k => rule k (pathPrefix ω k))

theorem prefixStop_le_iff_of_agree {S : Type*} {N : ℕ}
    (rule : FailureRule S N) (ω₁ ω₂ : Fin (N + 1) → S) (k : Fin (N + 1))
    (hAgree : ∀ i ≤ k, ω₁ i = ω₂ i) :
    prefixStop rule ω₁ ≤ k.1 ↔ prefixStop rule ω₂ ≤ k.1 := by
  unfold prefixStop
  rw [firstFailure_le_iff, firstFailure_le_iff]
  constructor
  · rintro ⟨j, hjk, hBad⟩
    exact ⟨j, hjk, (pathPrefix_eq_of_agree hjk hAgree) ▸ hBad⟩
  · rintro ⟨j, hjk, hBad⟩
    exact ⟨j, hjk, (pathPrefix_eq_of_agree hjk hAgree).symm ▸ hBad⟩

/-- **Adaptedness of Every Prefix Stopping Time (`prefixStop_le_isMeasurable`)**:
    For every `FailureRule`, `{prefixStop rule ω ≤ k}` is `ℱ_k`-measurable under `pathFiltration`! -/
theorem prefixStop_le_isMeasurable {S : Type*} {N k : ℕ} (hk : k ≤ N)
    (rule : FailureRule S N) :
    FinProbSpace.IsMeasurable (pathFiltration S N) k
      (fun ω => decide (prefixStop rule ω ≤ k)) := by
  intro ω₁ ω₂ hEq
  have hAgree : ∀ i ≤ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (N + 1)), ω₁ i = ω₂ i := fun i hi =>
    agree_of_pathFiltration_eq hk hEq i (Fin.le_iff_val_le_val.mp hi)
  have hIff := prefixStop_le_iff_of_agree rule ω₁ ω₂ ⟨k, Nat.lt_succ_of_le hk⟩ hAgree
  dsimp only
  simp only [decide_eq_decide]
  exact hIff

/-- **Non-Circularity of Good-Event Indicator `H_good(k+1) = {I > k} ∈ ℱ_k` (`globalStop_gt_isMeasurable`)**:
    When `I_ext, I_glo, I_con, I_stk` are induced by `FailureRule`s, `{globalStop > k}` is strictly
    `ℱ_k`-measurable! -/
theorem globalStop_gt_isMeasurable {S : Type*} {N k : ℕ} (hk : k ≤ N)
    (rExt rGlo rCon rStk : FailureRule S N) :
    FinProbSpace.IsMeasurable (pathFiltration S N) k
      (fun ω => decide (k < globalStop (prefixStop rExt) (prefixStop rGlo)
        (prefixStop rCon) (prefixStop rStk) ω)) := by
  intro ω₁ ω₂ hEq
  have hAgree : ∀ i ≤ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (N + 1)), ω₁ i = ω₂ i := fun i hi =>
    agree_of_pathFiltration_eq hk hEq i (Fin.le_iff_val_le_val.mp hi)
  have h1 := prefixStop_le_iff_of_agree rExt ω₁ ω₂ ⟨k, Nat.lt_succ_of_le hk⟩ hAgree
  have h2 := prefixStop_le_iff_of_agree rGlo ω₁ ω₂ ⟨k, Nat.lt_succ_of_le hk⟩ hAgree
  have h3 := prefixStop_le_iff_of_agree rCon ω₁ ω₂ ⟨k, Nat.lt_succ_of_le hk⟩ hAgree
  have h4 := prefixStop_le_iff_of_agree rStk ω₁ ω₂ ⟨k, Nat.lt_succ_of_le hk⟩ hAgree
  dsimp only
  rw [decide_eq_decide]
  unfold globalStop
  simp only [lt_min_iff]
  have h1' : k < prefixStop rExt ω₁ ↔ k < prefixStop rExt ω₂ := by rw [← not_le, ← not_le]; exact not_congr h1
  have h2' : k < prefixStop rGlo ω₁ ↔ k < prefixStop rGlo ω₂ := by rw [← not_le, ← not_le]; exact not_congr h2
  have h3' : k < prefixStop rCon ω₁ ↔ k < prefixStop rCon ω₂ := by rw [← not_le, ← not_le]; exact not_congr h3
  have h4' : k < prefixStop rStk ω₁ ↔ k < prefixStop rStk ω₂ := by rw [← not_le, ← not_le]; exact not_congr h4
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨h1'.mp a, h2'.mp b, h3'.mp c, h4'.mp d⟩,
         fun ⟨a, b, c, d⟩ => ⟨h1'.mpr a, h2'.mpr b, h3'.mpr c, h4'.mpr d⟩⟩

/-- Per-step union bound for first failure at the global minimum stopping time `I`. -/
theorem prob_prefixStop_at_global_le_sum {S : Type*} {N : ℕ}
    [Fintype (Fin (N + 1) → S)] (μ : FinProbSpace (Fin (N + 1) → S))
    (rule : FailureRule S N) (I : (Fin (N + 1) → S) → ℕ) :
    μ.probOf (fun ω => prefixStop rule ω ≤ N ∧ prefixStop rule ω = I ω) ≤
      ∑ k : Fin (N + 1), μ.probOf (fun ω =>
        rule k (pathPrefix ω k) ∧ (∀ j < k, ¬ rule j (pathPrefix ω j)) ∧ I ω = k.1) := by
  let E := fun (k : Fin (N + 1)) ω =>
    rule k (pathPrefix ω k) ∧ (∀ j < k, ¬ rule j (pathPrefix ω j)) ∧ I ω = k.1
  refine (μ.probOf_mono (E₂ := fun ω => ∃ k ∈ Finset.univ, E k ω) ?_).trans
    (μ.probOf_exists_le Finset.univ E)
  rintro ω ⟨hBound, hAt⟩
  let k : Fin (N + 1) := ⟨prefixStop rule ω, Nat.lt_succ_of_le hBound⟩
  have hLocal := (firstFailure_eq_iff (fun j => rule j (pathPrefix ω j)) k).mp rfl
  exact ⟨k, Finset.mem_univ k, hLocal.1, hLocal.2, hAt.symm⟩

/-! ### 3. Exact Markov One-Step Conditional Expectation Identity on `markovPathSpace` -/

/-- Tail product weight from step `m` to step `N` along a trajectory `ω : Fin (N + 1) → S`. -/
private noncomputable def tailProd {S : Type*} [Fintype S]
    (K : MarkovKernel S) {N : ℕ} (m : ℕ) (ω : Fin (N + 1) → S) : ℝ :=
  ∏ j : Fin N, if m ≤ j.1 then K.trans j.1 (ω j.castSucc) (ω j.succ) else 1

/-- Prefix weight up to step `m ≤ N`: `1_{ω 0 = s₀} * ∏_{j < m} K.trans j (ω j) (ω (j+1))`. -/
private noncomputable def headWeight {S : Type*} [Fintype S] [DecidableEq S]
    (K : MarkovKernel S) (s₀ : S) {N : ℕ} (m : ℕ) (ω : Fin (N + 1) → S) : ℝ :=
  (if ω 0 = s₀ then 1 else 0) *
    ∏ j : Fin N, if j.1 < m then K.trans j.1 (ω j.castSucc) (ω j.succ) else 1

private lemma pathWeight_eq_head_mul_tail {S : Type*} [Fintype S] [DecidableEq S]
    (K : MarkovKernel S) (s₀ : S) {N : ℕ} (m : ℕ) (ω : Fin (N + 1) → S) :
    pathWeight K s₀ N ω = headWeight K s₀ m ω * tailProd K m ω := by
  unfold pathWeight headWeight tailProd
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j.1 < m
  · have hNot : ¬ (m ≤ j.1) := by omega
    simp [hj, hNot]
  · have hGe : m ≤ j.1 := by omega
    simp [hj, hGe]

/-- Suffix sum of a Markov kernel from step `m` to `N` over all extensions matching a fixed prefix `p` equals `1`! -/
private lemma sum_tailProd_fiber_eq_one {S : Type*} [Fintype S] [DecidableEq S]
    (K : MarkovKernel S) :
    ∀ (N m : ℕ) (hm : m ≤ N) (p : Fin (m + 1) → S),
      (∑ ω : Fin (N + 1) → S,
        if pathPrefix ω ⟨m, Nat.lt_succ_of_le hm⟩ = p then tailProd K m ω else 0) = 1
  | N, m, hm, p => by
    -- Induction on `d = N - m`
    have hGen : ∀ (d : ℕ) (N m : ℕ) (hd : N - m = d) (hm : m ≤ N) (p : Fin (m + 1) → S),
        (∑ ω : Fin (N + 1) → S,
          if pathPrefix ω ⟨m, Nat.lt_succ_of_le hm⟩ = p then tailProd K m ω else 0) = 1 := by
      intro d
      induction d with
      | zero =>
        intro N m hd hm p
        have hEq : m = N := by omega
        subst hEq
        have hUnique : ∀ ω : Fin (m + 1) → S,
            pathPrefix ω ⟨m, Nat.lt_succ_of_le le_rfl⟩ = p ↔ ω = p := by
          intro ω
          constructor
          · intro h; funext i; exact congrFun h i
          · intro h; subst h; funext i; rfl
        have hTail1 : ∀ ω : Fin (m + 1) → S, tailProd K m ω = 1 := by
          intro ω; unfold tailProd
          exact Finset.prod_eq_one fun j _ => if_neg (by omega)
        simp_rw [hUnique, hTail1]
        rw [Finset.sum_ite_eq' Finset.univ p]
        simp
      | succ d ih =>
        intro N m hd hm p
        have hNpos : 0 < N := by omega
        obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
        have hmLe : m ≤ N' := by omega
        -- Split Fin (N' + 2) → S ≃ (Fin (N' + 1) → S) × S via snoc
        let hEquiv : (Fin (N' + 2) → S) ≃ (Fin (N' + 1) → S) × S := {
          toFun := fun ω => (fun i => ω i.castSucc, ω (Fin.last (N' + 1)))
          invFun := fun q => Fin.snoc q.1 q.2
          left_inv := fun ω => by
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
          right_inv := fun ⟨f, s⟩ =>
            Prod.ext (by ext i; simp) (by simp)
        }
        rw [Fintype.sum_equiv hEquiv _ (fun q =>
            (if pathPrefix q.1 ⟨m, Nat.lt_succ_of_le hmLe⟩ = p then tailProd K m q.1 else 0) *
              K.trans N' (q.1 (Fin.last N')) q.2)]
        · rw [Fintype.sum_prod_type]
          have hInner : ∀ f : Fin (N' + 1) → S,
              ∑ s : S, (if pathPrefix f ⟨m, Nat.lt_succ_of_le hmLe⟩ = p then tailProd K m f else 0) *
                  K.trans N' (f (Fin.last N')) s =
                (if pathPrefix f ⟨m, Nat.lt_succ_of_le hmLe⟩ = p then tailProd K m f else 0) := by
            intro f
            rw [← Finset.mul_sum, K.sum_one N' (f (Fin.last N')), mul_one]
          simp_rw [hInner]
          exact ih N' m (by omega) hmLe p
        · intro ω
          have hPref : pathPrefix ω ⟨m, Nat.lt_succ_of_le hm⟩ =
              pathPrefix (fun i => ω i.castSucc) ⟨m, Nat.lt_succ_of_le hmLe⟩ := by
            funext i; rfl
          have hTail : tailProd K m ω =
              tailProd K m (fun i => ω i.castSucc) * K.trans N' (ω (Fin.last N').castSucc) (ω (Fin.last (N' + 1))) := by
            unfold tailProd
            rw [Fin.prod_univ_castSucc]
            have hLast : m ≤ (Fin.last N').1 := by simpa using hmLe
            simp only [hLast, ↓reduceIte]
            congr 1
          change (if pathPrefix ω ⟨m, Nat.lt_succ_of_le hm⟩ = p then tailProd K m ω else 0) =
            (if pathPrefix (fun i => ω i.castSucc) ⟨m, Nat.lt_succ_of_le hmLe⟩ = p then
              tailProd K m (fun i => ω i.castSucc) else 0) *
              K.trans N' (ω (Fin.last N').castSucc) (ω (Fin.last (N' + 1)))
          rw [hPref, hTail]
          split_ifs <;> ring
    exact hGen (N - m) N m rfl hm p

/-- **Exact Finite-Horizon Markov One-Step Conditional Expectation (`markovPathSpace_condExp_oneStep`)**:
    For ANY `MarkovKernel S`, horizon `N`, step `k < N`, and measurable state function `f : S → ℝ`,
    the fiber-average conditional expectation `condExp (pathFiltration S N) k (fun ω' => f (ω' (k+1))) ω`
    equals `∑ next : S, K.trans k (ω k) next * f next` on every positive-probability prefix fiber! -/
theorem markovPathSpace_condExp_oneStep {S : Type*} [Fintype S] [DecidableEq S]
    (K : MarkovKernel S) (s₀ : S) {N k : ℕ} (hk : k < N) (f : S → ℝ)
    (ω : Fin (N + 1) → S)
    (hFiber : (markovPathSpace K s₀ N).fiberProb (pathFiltration S N) k ω ≠ 0) :
    (markovPathSpace K s₀ N).condExp (pathFiltration S N) k
        (fun ω' => f (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) ω =
      ∑ next : S, K.trans k (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) next * f next := by
  let μ := markovPathSpace K s₀ N
  have hMin : min k N = k := Nat.min_eq_left hk.le
  let p : Fin (k + 1) → S := pathPrefix ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
  have hHistIff : ∀ ω' : Fin (N + 1) → S,
      (pathFiltration S N).hist k ω' = (pathFiltration S N).hist k ω ↔
        pathPrefix ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ = p := by
    intro ω'
    constructor
    · intro hEq
      funext i
      exact agree_of_pathFiltration_eq hk.le hEq ⟨i.1, lt_of_lt_of_le i.2 (Nat.succ_le_succ hk.le)⟩ (Nat.le_of_lt_succ i.2)
    · intro hEq
      funext i
      have hi : i.1 < k + 1 := by have := i.2; omega
      have hAt := congrFun hEq ⟨i.1, hi⟩
      simpa [pathFiltration, pathPrefix, p] using hAt
  have hHeadEq : ∀ ω' : Fin (N + 1) → S,
      pathPrefix ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ = p →
        headWeight K s₀ k ω' = headWeight K s₀ k ω := by
    intro ω' hEq
    have hAgree : ∀ i : ℕ, (hi : i ≤ k) → ω' ⟨i, by omega⟩ = ω ⟨i, by omega⟩ := fun i hi => by
      have := congrFun hEq ⟨i, Nat.lt_succ_of_le hi⟩
      simpa [pathPrefix, p] using this
    unfold headWeight
    have h0 : ω' 0 = ω 0 := hAgree 0 (Nat.zero_le k)
    rw [h0]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j.1 < k
    · simp only [hj, ↓reduceIte]
      have h1 : ω' j.castSucc = ω j.castSucc := hAgree j.1 hj.le
      have h2 : ω' j.succ = ω j.succ := hAgree (j.1 + 1) hj
      rw [h1, h2]
    · simp [hj]
  -- Evaluate fiberProb = headWeight K s₀ k ω!
  have hFiberEq : μ.fiberProb (pathFiltration S N) k ω = headWeight K s₀ k ω := by
    unfold FinProbSpace.fiberProb
    change (∑ ω', if (pathFiltration S N).hist k ω' = (pathFiltration S N).hist k ω then pathWeight K s₀ N ω' else 0) = _
    calc (∑ ω', if (pathFiltration S N).hist k ω' = (pathFiltration S N).hist k ω then pathWeight K s₀ N ω' else 0)
        = ∑ ω', headWeight K s₀ k ω * (if pathPrefix ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ = p then tailProd K k ω' else 0) := by
            apply Finset.sum_congr rfl; intro ω' _
            rw [hHistIff ω']
            split_ifs with hp
            · rw [pathWeight_eq_head_mul_tail K s₀ k ω', hHeadEq ω' hp]
            · simp
      _ = headWeight K s₀ k ω * ∑ ω', if pathPrefix ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ = p then tailProd K k ω' else 0 := by
            rw [← Finset.mul_sum]
      _ = headWeight K s₀ k ω * 1 := by rw [sum_tailProd_fiber_eq_one K N k hk.le p]
      _ = headWeight K s₀ k ω := mul_one _
  -- Evaluate numerator = headWeight K s₀ k ω * ∑ next, K.trans k (ω k) next * f next!
  have hNumEq : (∑ ω', if (pathFiltration S N).hist k ω' = (pathFiltration S N).hist k ω then
        μ.prob ω' * f (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) else 0) =
      headWeight K s₀ k ω * ∑ next : S, K.trans k (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) next * f next := by
    change (∑ ω', if (pathFiltration S N).hist k ω' = (pathFiltration S N).hist k ω then
        pathWeight K s₀ N ω' * f (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) else 0) = _
    -- Partition the fiber by `next = ω' (k + 1)` using `pSnoc next : Fin (k + 2) → S`
    let pSnoc : S → (Fin (k + 2) → S) := fun next => Fin.snoc p next
    have hSplit : ∀ ω' : Fin (N + 1) → S,
        (if (pathFiltration S N).hist k ω' = (pathFiltration S N).hist k ω then
          pathWeight K s₀ N ω' * f (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) else 0) =
        ∑ next : S,
          (if pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩ = pSnoc next then
            headWeight K s₀ k ω * (K.trans k (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) next * f next) *
              tailProd K (k + 1) ω'
          else 0) := by
      intro ω'
      by_cases hp : pathPrefix ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ = p
      · have hHist : (pathFiltration S N).hist k ω' = (pathFiltration S N).hist k ω := (hHistIff ω').mpr hp
        rw [if_pos hHist]
        let sNext := ω' ⟨k + 1, Nat.succ_lt_succ hk⟩
        have hEqSnoc : ∀ next : S,
            pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩ = pSnoc next ↔ next = sNext := by
          intro next
          constructor
          · intro hS
            have hAt := congrFun hS (Fin.last (k + 1))
            have hL : pSnoc next (Fin.last (k + 1)) = next := by simp [pSnoc]
            rw [hL] at hAt
            exact hAt.symm
          · intro hN; subst hN
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [pSnoc, pathPrefix, sNext]
            · simp only [pSnoc, Fin.snoc_castSucc]
              have hAt := congrFun hp j
              simpa [pathPrefix] using hAt
        have hSumSingle : (∑ next : S, if pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩ = pSnoc next then
            headWeight K s₀ k ω * (K.trans k (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) next * f next) *
              tailProd K (k + 1) ω' else 0) =
            headWeight K s₀ k ω * (K.trans k (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) sNext * f sNext) *
              tailProd K (k + 1) ω' := by
          simp_rw [hEqSnoc]
          rw [Finset.sum_ite_eq' Finset.univ sNext]
          simp
        rw [hSumSingle, pathWeight_eq_head_mul_tail K s₀ k ω', hHeadEq ω' hp]
        -- Peel off step k from tailProd K k ω' = K.trans k (ω' k) sNext * tailProd K (k + 1) ω'
        have hTailPeel : tailProd K k ω' =
            K.trans k (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) sNext * tailProd K (k + 1) ω' := by
          unfold tailProd
          let kf : Fin N := ⟨k, hk⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kf)]
          have hKf : (if k ≤ kf.1 then K.trans kf.1 (ω' kf.castSucc) (ω' kf.succ) else 1) =
              K.trans k (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) sNext := by
            have hW'k : ω' kf.castSucc = ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ := by
              have hAt := congrFun hp (Fin.last k)
              simpa [pathPrefix, p, kf] using hAt
            rw [hW'k]
            simp [kf, sNext]
          rw [hKf]
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin N => if k + 1 ≤ j.1 then K.trans j.1 (ω' j.castSucc) (ω' j.succ) else 1) (Finset.mem_univ kf)]
          have hKf1 : (if k + 1 ≤ kf.1 then K.trans kf.1 (ω' kf.castSucc) (ω' kf.succ) else 1) = 1 :=
            if_neg (by dsimp only [kf]; omega)
          rw [hKf1, one_mul]
          apply Finset.prod_congr rfl
          intro j hj
          have hne : j ≠ kf := (Finset.mem_erase.mp hj).1
          have hneV : j.1 ≠ k := fun h => hne (Fin.ext h)
          by_cases hkj : k ≤ j.1
          · have hkj1 : k + 1 ≤ j.1 := by omega
            simp [hkj, hkj1]
          · have hkj1 : ¬ (k + 1 ≤ j.1) := by omega
            simp [hkj, hkj1]
        rw [hTailPeel]; ring
      · have hNotHist : (pathFiltration S N).hist k ω' ≠ (pathFiltration S N).hist k ω :=
          fun h => hp ((hHistIff ω').mp h)
        rw [if_neg hNotHist]
        symm
        apply Finset.sum_eq_zero
        intro next _
        rw [if_neg]
        intro hS
        apply hp
        funext j
        have hAt := congrFun hS j.castSucc
        simpa [pSnoc, pathPrefix] using hAt
    simp_rw [hSplit]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro next _
    have hFactor : (∑ ω' : Fin (N + 1) → S,
        if pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩ = pSnoc next then
          headWeight K s₀ k ω * (K.trans k (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) next * f next) *
            tailProd K (k + 1) ω'
        else 0) =
      (headWeight K s₀ k ω * (K.trans k (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) next * f next)) *
        ∑ ω' : Fin (N + 1) → S,
          if pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩ = pSnoc next then tailProd K (k + 1) ω' else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω' _
      split_ifs <;> ring
    rw [hFactor, sum_tailProd_fiber_eq_one K N (k + 1) hk (pSnoc next), mul_one]
  unfold FinProbSpace.condExp
  change (if μ.fiberProb (pathFiltration S N) k ω = 0 then 0
    else (∑ ω', if (pathFiltration S N).hist k ω' = (pathFiltration S N).hist k ω then
      μ.prob ω' * f (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) else 0) / μ.fiberProb (pathFiltration S N) k ω) = _
  rw [if_neg hFiber, hNumEq, hFiberEq]
  have hHeadNe : headWeight K s₀ k ω ≠ 0 := by rwa [← hFiberEq]
  exact mul_div_cancel_left₀ _ hHeadNe

end NoThreeInLine.Closure
