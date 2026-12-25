import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteConDischarge

/-!
# Concrete `I_con` Full Conditional Markov Suffix & Multi-Step Rejection-Sampling Coupling (`ConcreteConFullWiring`)

Completes the exact multi-step trajectory-level frozen-window rejection-sampling bridge for
**Theorem 8.5 (`I_con`)** directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`
(ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Exact Conditional Markov Suffix Law (`markovPathSpace_condPrefix_glue_eq_shifted`)**:
   For ANY `MarkovKernel S`, horizon `N`, cutoff `k₀ : Fin (N + 1)` with `m = N - k₀.1`, and
   positive-probability prefix `pref₀ : Fin (k₀.1 + 1) → S`:
   - `gluePrefixSuffix`: glues `pref₀` with any `m`-step suffix `suff : Fin (m + 1) → S` agreeing at `k₀`;
   - `pathWeight_gluePrefixSuffix`: exact factorization
     `pathWeight K s₀ N (gluePrefixSuffix k₀ pref₀ suff) = pathWeight K s₀ k₀.1 pref₀ * pathWeight (shiftedKernel K k₀.1) (pref₀ (Fin.last k₀.1)) m suff`;
   - `prefixFiberProb_eq_pathWeight`: `prefixFiberProb (markovPathSpace K s₀ N) k₀ pref₀ = pathWeight K s₀ k₀.1 pref₀`;
   - `markovPathSpace_condPrefix_glue_eq_shifted`: pushing `markovPathSpace (shiftedKernel K k₀.1) st₀ m`
     forward along `gluePrefixSuffix k₀ pref₀` reproduces `condPrefixProbSpace (markovPathSpace K s₀ N) k₀ pref₀ hPos`
     **IDENTICALLY** (ZERO TV error)!
2. **Exact Multi-Step Rejection-Sampling Window Sandwich (`rejAugPathSpace_window_sandwich`)**:
   Inducts `ConcreteConDischarge.rejAugStep_deterministic_sandwich` across all `m` window steps to prove
   that along every positive-probability non-exhausted trajectory `ω_aug` of `rejAugKernel`:
   `(ω_aug (Fin.last m)).firstOpen ⊆ (ω_aug (Fin.last m)).st.placed \ st₀.placed ⊆ (ω_aug (Fin.last m)).allProps`!
3. **Exact `ℱ_{k₀}`-Fiber Rejection-Augmented Coupling Lift (`rejAugPathSpace_glue_marginal_eq_condPrefix`)**:
   Composes `rejAugPathSpace_marginal_eq_markov` + `markovPathSpace_condPrefix_glue_eq_shifted` so that
   `π_traj ω_aug := gluePrefixSuffix k₀ pref₀ (fun i => (ω_aug i).st)` pushes `rejAugKernel` forward
   to `condPrefixProbSpace μ k₀ pref₀ hPos` **IDENTICALLY**, with exhaustion probability
   `≤ (m : ℝ) * (1 - ρ_min)^R` via `rejAugPathSpace_exhaust_prob_le`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Process NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace
open NoThreeInLine.Continuum

/-! ### 1. Exact Conditional Markov Suffix Law (`markovPathSpace_condPrefix_glue_eq_shifted`) -/

/-- Glues a `k₀`-prefix `pref₀ : Fin (k₀.1 + 1) → S` with a suffix `suff : Fin (N - k₀.1 + 1) → S`
    into a full trajectory `Fin (N + 1) → S`, matching `pref₀` on `i ≤ k₀.1` and `suff (i - k₀.1)` on `i > k₀.1`. -/
def gluePrefixSuffix {S : Type*} {N : ℕ} (k₀ : Fin (N + 1))
    (pref₀ : Fin (k₀.1 + 1) → S) (suff : Fin (N - k₀.1 + 1) → S) : Fin (N + 1) → S :=
  fun i =>
    if h : i.1 ≤ k₀.1 then
      pref₀ ⟨i.1, Nat.lt_succ_of_le h⟩
    else
      suff ⟨i.1 - k₀.1, by omega⟩

/-- Extracts the `(N - k₀.1)`-step suffix starting at `k₀` from a full trajectory `ω : Fin (N + 1) → S`. -/
def pathSuffix {S : Type*} {N : ℕ} (k₀ : Fin (N + 1)) (ω : Fin (N + 1) → S) :
    Fin (N - k₀.1 + 1) → S :=
  fun i => ω ⟨k₀.1 + i.1, by omega⟩

lemma pathPrefix_gluePrefixSuffix {S : Type*} {N : ℕ} (k₀ : Fin (N + 1))
    (pref₀ : Fin (k₀.1 + 1) → S) (suff : Fin (N - k₀.1 + 1) → S) :
    pathPrefix (gluePrefixSuffix k₀ pref₀ suff) k₀ = pref₀ := by
  funext i
  unfold pathPrefix gluePrefixSuffix
  have hi : i.1 ≤ k₀.1 := Nat.le_of_lt_succ i.2
  simp only [hi, ↓reduceDIte]

lemma pathSuffix_gluePrefixSuffix {S : Type*} {N : ℕ} (k₀ : Fin (N + 1))
    (pref₀ : Fin (k₀.1 + 1) → S) (suff : Fin (N - k₀.1 + 1) → S)
    (hMatch : suff 0 = pref₀ (Fin.last k₀.1)) :
    pathSuffix k₀ (gluePrefixSuffix k₀ pref₀ suff) = suff := by
  funext i
  unfold pathSuffix gluePrefixSuffix
  dsimp only
  by_cases hi0 : i.1 = 0
  · have hle : k₀.1 + i.1 ≤ k₀.1 := by omega
    simp only [hle, ↓reduceDIte]
    have hLast : (⟨k₀.1 + i.1, Nat.lt_succ_of_le hle⟩ : Fin (k₀.1 + 1)) = Fin.last k₀.1 := by
      ext; simp [hi0]
    have hiZ : i = 0 := Fin.ext hi0
    rw [hLast, hiZ, hMatch]
  · have hNotLe : ¬ (k₀.1 + i.1 ≤ k₀.1) := by omega
    simp only [hNotLe, ↓reduceDIte]
    congr 1; ext; dsimp only; omega

lemma gluePrefixSuffix_pathSuffix {S : Type*} {N : ℕ} (k₀ : Fin (N + 1))
    (ω : Fin (N + 1) → S) :
    gluePrefixSuffix k₀ (pathPrefix ω k₀) (pathSuffix k₀ ω) = ω := by
  funext i
  unfold gluePrefixSuffix pathPrefix pathSuffix
  dsimp only
  split_ifs with h
  · rfl
  · congr 1; ext; dsimp only; omega

/-- Exact factorization of `pathWeight` at step `k₀` for any suffix matching `pref₀ (Fin.last k₀.1)`! -/
theorem pathWeight_gluePrefixSuffix {S : Type*} [Fintype S] [DecidableEq S]
    (K : MarkovKernel S) (s₀ : S) {N : ℕ} (k₀ : Fin (N + 1))
    (pref₀ : Fin (k₀.1 + 1) → S) (suff : Fin (N - k₀.1 + 1) → S) :
    pathWeight K s₀ N (gluePrefixSuffix k₀ pref₀ suff) *
      (if suff 0 = pref₀ (Fin.last k₀.1) then (1 : ℝ) else 0) =
    pathWeight K s₀ k₀.1 pref₀ *
      pathWeight (shiftedKernel K k₀.1) (pref₀ (Fin.last k₀.1)) (N - k₀.1) suff := by
  by_cases hM : suff 0 = pref₀ (Fin.last k₀.1)
  · rw [ite_eq_left_iff.mpr fun h => absurd hM h, mul_one]
    unfold pathWeight
    rw [ite_eq_left_iff.mpr fun h => absurd hM h, one_mul]
    have hAt0 : gluePrefixSuffix k₀ pref₀ suff 0 = pref₀ 0 := by
      unfold gluePrefixSuffix
      have h0 : (0 : ℕ) ≤ k₀.1 := Nat.zero_le _
      simp only [Fin.val_zero, h0, ↓reduceDIte]; rfl
    rw [hAt0, mul_assoc]
    congr 1
    -- Split `∏ j : Fin N` into `Fin k₀.1` and `Fin (N - k₀.1)`!
    let eFin : Fin k₀.1 ⊕ Fin (N - k₀.1) ≃ Fin N :=
      finSumFinEquiv.trans (finCongr (by have := k₀.2; omega))
    rw [← Equiv.prod_comp eFin, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hj1 : (eFin (Sum.inl j)).1 = j.1 := rfl
      have hLeft1 : gluePrefixSuffix k₀ pref₀ suff (eFin (Sum.inl j)).castSucc = pref₀ j.castSucc := by
        unfold gluePrefixSuffix
        have hle : (eFin (Sum.inl j)).castSucc.1 ≤ k₀.1 := by rw [Fin.val_castSucc, hj1]; exact j.2.le
        simp only [hle, ↓reduceDIte]
        congr 1
      have hLeft2 : gluePrefixSuffix k₀ pref₀ suff (eFin (Sum.inl j)).succ = pref₀ j.succ := by
        unfold gluePrefixSuffix
        have hle : (eFin (Sum.inl j)).succ.1 ≤ k₀.1 := by rw [Fin.val_succ, hj1]; exact j.2
        simp only [hle, ↓reduceDIte]
        congr 1
      rw [hj1, hLeft1, hLeft2]
    · refine Finset.prod_congr rfl fun t _ => ?_
      have ht1 : (eFin (Sum.inr t)).1 = k₀.1 + t.1 := rfl
      have hRight1 : gluePrefixSuffix k₀ pref₀ suff (eFin (Sum.inr t)).castSucc = suff t.castSucc := by
        have hEq : (eFin (Sum.inr t)).castSucc = ⟨k₀.1 + t.1, by omega⟩ := Fin.ext ht1
        rw [hEq]
        change pathSuffix k₀ (gluePrefixSuffix k₀ pref₀ suff) t.castSucc = suff t.castSucc
        rw [pathSuffix_gluePrefixSuffix k₀ pref₀ suff hM]
      have hRight2 : gluePrefixSuffix k₀ pref₀ suff (eFin (Sum.inr t)).succ = suff t.succ := by
        have hEq : (eFin (Sum.inr t)).succ = ⟨k₀.1 + (t.1 + 1), by omega⟩ := by
          ext; dsimp only [Fin.val_succ]; omega
        rw [hEq]
        change pathSuffix k₀ (gluePrefixSuffix k₀ pref₀ suff) t.succ = suff t.succ
        rw [pathSuffix_gluePrefixSuffix k₀ pref₀ suff hM]
      rw [ht1, hRight1, hRight2]
      rfl
  · rw [ite_eq_right_iff.mpr fun h => absurd h hM, mul_zero]
    unfold pathWeight
    rw [ite_eq_right_iff.mpr fun h => absurd h hM, zero_mul, mul_zero]

/-- **EXACT `prefixFiberProb` IDENTITY ON `markovPathSpace`**:
    `prefixFiberProb (markovPathSpace K s₀ N) k₀ pref₀ = pathWeight K s₀ k₀.1 pref₀`! -/
theorem prefixFiberProb_markovPathSpace_eq {S : Type*} [Fintype S] [DecidableEq S]
    (K : MarkovKernel S) (s₀ : S) {N : ℕ} (k₀ : Fin (N + 1))
    (pref₀ : Fin (k₀.1 + 1) → S) :
    prefixFiberProb (markovPathSpace K s₀ N) k₀ pref₀ = pathWeight K s₀ k₀.1 pref₀ := by
  unfold prefixFiberProb prefixFiber markovPathSpace
  dsimp only
  let st₀ : S := pref₀ (Fin.last k₀.1)
  have hBij :
      (∑ ω ∈ Finset.univ.filter (fun ω : Fin (N + 1) → S => pathPrefix ω k₀ = pref₀), pathWeight K s₀ N ω) =
      ∑ suff ∈ Finset.univ.filter (fun suff : Fin (N - k₀.1 + 1) → S => suff 0 = st₀),
        pathWeight K s₀ N (gluePrefixSuffix k₀ pref₀ suff) := by
    refine Finset.sum_bij (fun ω _ => pathSuffix k₀ ω) ?_ ?_ ?_ ?_
    · intro ω hω
      have hP : pathPrefix ω k₀ = pref₀ := (Finset.mem_filter.mp hω).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h0 : pathSuffix k₀ ω 0 = pathPrefix ω k₀ (Fin.last k₀.1) := rfl
      rw [h0, hP]
    · intro ω₁ hω₁ ω₂ hω₂ hEq
      have hP1 : pathPrefix ω₁ k₀ = pref₀ := (Finset.mem_filter.mp hω₁).2
      have hP2 : pathPrefix ω₂ k₀ = pref₀ := (Finset.mem_filter.mp hω₂).2
      rw [← gluePrefixSuffix_pathSuffix k₀ ω₁, ← gluePrefixSuffix_pathSuffix k₀ ω₂, hP1, hP2, hEq]
    · intro suff hsuff
      have hM : suff 0 = st₀ := (Finset.mem_filter.mp hsuff).2
      exact ⟨gluePrefixSuffix k₀ pref₀ suff,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, pathPrefix_gluePrefixSuffix k₀ pref₀ suff⟩,
        pathSuffix_gluePrefixSuffix k₀ pref₀ suff hM⟩
    · intro ω hω
      have hP : pathPrefix ω k₀ = pref₀ := (Finset.mem_filter.mp hω).2
      rw [← hP, gluePrefixSuffix_pathSuffix k₀ ω]
  have hFiltEq :
      (∑ ω ∈ (Finset.univ.filter (fun ω : Fin (N + 1) → S => pathPrefix ω k₀ = pref₀)), pathWeight K s₀ N ω) =
      ∑ suff ∈ Finset.univ.filter (fun suff : Fin (N - k₀.1 + 1) → S => suff 0 = st₀),
        pathWeight K s₀ N (gluePrefixSuffix k₀ pref₀ suff) := hBij
  trans (∑ suff ∈ Finset.univ.filter (fun suff : Fin (N - k₀.1 + 1) → S => suff 0 = st₀),
        pathWeight K s₀ N (gluePrefixSuffix k₀ pref₀ suff))
  · convert hFiltEq
  rw [Finset.sum_filter]
  have hEach : ∀ suff : Fin (N - k₀.1 + 1) → S,
      (if suff 0 = st₀ then pathWeight K s₀ N (gluePrefixSuffix k₀ pref₀ suff) else 0) =
      pathWeight K s₀ k₀.1 pref₀ * pathWeight (shiftedKernel K k₀.1) st₀ (N - k₀.1) suff := by
    intro suff
    have hFac := pathWeight_gluePrefixSuffix K s₀ k₀ pref₀ suff
    by_cases hM : suff 0 = st₀
    · rw [ite_eq_left_iff.mpr fun h => absurd hM h] at hFac ⊢
      linarith
    · rw [ite_eq_right_iff.mpr fun h => absurd h hM] at hFac ⊢
      linarith
  simp_rw [hEach, ← Finset.mul_sum]
  have hSum1 : (∑ suff : Fin (N - k₀.1 + 1) → S, pathWeight (shiftedKernel K k₀.1) st₀ (N - k₀.1) suff) = 1 :=
    (markovPathSpace (shiftedKernel K k₀.1) st₀ (N - k₀.1)).sum_prob
  rw [hSum1, mul_one]

/-- **EXACT CONDITIONAL MARKOV SUFFIX PUSHFORWARD IDENTITY (`markovPathSpace_condPrefix_glue_eq_shifted`)**:
    For ANY `MarkovKernel S`, horizon `N`, cutoff `k₀ : Fin (N + 1)`, and positive-probability prefix
    `pref₀`, gluing `pref₀` with a trajectory from `markovPathSpace (shiftedKernel K k₀.1) (pref₀ (Fin.last k₀.1)) (N - k₀.1)`
    produces `condPrefixProbSpace (markovPathSpace K s₀ N) k₀ pref₀ hPos` **IDENTICALLY**! -/
theorem markovPathSpace_condPrefix_glue_eq_shifted {S : Type*} [Fintype S] [DecidableEq S]
    (K : MarkovKernel S) (s₀ : S) {N : ℕ} (k₀ : Fin (N + 1))
    (pref₀ : Fin (k₀.1 + 1) → S)
    (hPos : 0 < prefixFiberProb (markovPathSpace K s₀ N) k₀ pref₀)
    (E : (Fin (N + 1) → S) → Prop) :
    (markovPathSpace (shiftedKernel K k₀.1) (pref₀ (Fin.last k₀.1)) (N - k₀.1)).probOf
      (fun suff => E (gluePrefixSuffix k₀ pref₀ suff)) =
    (condPrefixProbSpace (markovPathSpace K s₀ N) k₀ pref₀ hPos).probOf E := by
  let st₀ : S := pref₀ (Fin.last k₀.1)
  have hFibEq : prefixFiberProb (markovPathSpace K s₀ N) k₀ pref₀ = pathWeight K s₀ k₀.1 pref₀ :=
    prefixFiberProb_markovPathSpace_eq K s₀ k₀ pref₀
  have hWPos : 0 < pathWeight K s₀ k₀.1 pref₀ := hFibEq ▸ hPos
  unfold FinProbSpace.probOf condPrefixProbSpace
  dsimp only
  simp_rw [hFibEq]
  unfold markovPathSpace
  dsimp only
  have hLhsFilt :
      (∑ suff : Fin (N - k₀.1 + 1) → S,
        if E (gluePrefixSuffix k₀ pref₀ suff) then pathWeight (shiftedKernel K k₀.1) st₀ (N - k₀.1) suff else 0) =
      ∑ suff ∈ Finset.univ.filter (fun suff : Fin (N - k₀.1 + 1) → S => suff 0 = st₀),
        if E (gluePrefixSuffix k₀ pref₀ suff) then pathWeight (shiftedKernel K k₀.1) st₀ (N - k₀.1) suff else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun suff _ => ?_
    by_cases hM : suff 0 = st₀
    · rw [ite_eq_left_iff.mpr fun h => absurd hM h]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hM]
      have hZ : pathWeight (shiftedKernel K k₀.1) st₀ (N - k₀.1) suff = 0 := by
        unfold pathWeight; rw [ite_eq_right_iff.mpr fun h => absurd h hM, zero_mul]
      simp [hZ]
  have hRhsFilt :
      (∑ ω : Fin (N + 1) → S,
        if E ω then if pathPrefix ω k₀ = pref₀ then pathWeight K s₀ N ω / pathWeight K s₀ k₀.1 pref₀ else 0 else 0) =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin (N + 1) → S => pathPrefix ω k₀ = pref₀),
        if E ω then pathWeight K s₀ N ω / pathWeight K s₀ k₀.1 pref₀ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hP : pathPrefix ω k₀ = pref₀
    · rw [ite_eq_left_iff.mpr fun h => absurd hP h, ite_eq_left_iff.mpr fun h => absurd hP h]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hP, ite_eq_right_iff.mpr fun h => absurd h hP]
      split_ifs <;> rfl
  rw [hLhsFilt, hRhsFilt]
  refine Finset.sum_bij (fun suff _ => gluePrefixSuffix k₀ pref₀ suff) ?_ ?_ ?_ ?_
  · intro suff _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pathPrefix_gluePrefixSuffix k₀ pref₀ suff⟩
  · intro s₁ hs₁ s₂ hs₂ hEq
    have h1 := pathSuffix_gluePrefixSuffix k₀ pref₀ s₁ (Finset.mem_filter.mp hs₁).2
    have h2 := pathSuffix_gluePrefixSuffix k₀ pref₀ s₂ (Finset.mem_filter.mp hs₂).2
    rw [← h1, ← h2, hEq]
  · intro ω hω
    have hP : pathPrefix ω k₀ = pref₀ := (Finset.mem_filter.mp hω).2
    refine ⟨pathSuffix k₀ ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have h0 : pathSuffix k₀ ω 0 = pathPrefix ω k₀ (Fin.last k₀.1) := rfl
      rw [h0, hP]
    · rw [← hP, gluePrefixSuffix_pathSuffix k₀ ω]
  · intro suff hsuff
    have hM : suff 0 = st₀ := (Finset.mem_filter.mp hsuff).2
    have hFac := pathWeight_gluePrefixSuffix K s₀ k₀ pref₀ suff
    rw [ite_eq_left_iff.mpr fun h => absurd hM h, mul_one] at hFac
    by_cases hE : E (gluePrefixSuffix k₀ pref₀ suff)
    · rw [ite_eq_left_iff.mpr fun h => absurd hE h, ite_eq_left_iff.mpr fun h => absurd hE h, hFac]
      field_simp [hWPos.ne']; rfl
    · rw [ite_eq_right_iff.mpr fun h => absurd h hE, ite_eq_right_iff.mpr fun h => absurd h hE]

/-! ### 2. Exact Multi-Step Rejection-Sampling Window Sandwich & `ℱ_{k₀}`-Fiber Coupling Lift -/

private lemma exists_pos_of_sum_pos {α : Type*} (s : Finset α) (f : α → ℝ)
    (h : 0 < ∑ a ∈ s, f a) : ∃ a ∈ s, 0 < f a := by
  by_contra hAll; push Not at hAll
  have hLe : ∑ a ∈ s, f a ≤ 0 := (Finset.sum_le_sum hAll).trans_eq Finset.sum_const_zero
  exact not_lt_of_ge hLe h

private lemma rejAugTrans_pos_witness {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R k₀ t : ℕ)
    (aug next : RejAugState n L_idx)
    (hG : aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
      (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0))
    (hPos : 0 < rejAugTrans spec st₀ R k₀ t aug next) :
    ∃ c ∈ spec.A_cur (k₀ + t),
      ∃ (u : Fin R → {x // x ∈ st₀.openSet ∩ spec.cellPts c})
        (fb : Fin n × Fin n) (vc : L_idx → Bool) (tc : (Fin n × Fin n) → Bool),
        next = rejAugStepState spec.linePts aug (aug.st.openSet ∩ spec.cellPts c) R
          (fun r => (u r).1) fb vc tc := by
  unfold rejAugTrans at hPos; dsimp only at hPos
  rw [ite_eq_left_iff.mpr fun h => absurd hG h] at hPos
  rcases exists_pos_of_sum_pos _ _ hPos with ⟨c, hc, hcPos⟩
  have hF1 : 0 ≤ spec.pCell (k₀ + t) c := spec.hp0 _ c hc
  have hF2 : 0 ≤ 1 / (((st₀.openSet ∩ spec.cellPts c).card : ℝ) ^ R) := by positivity
  have hSumU : 0 < ∑ u : Fin R → {x // x ∈ st₀.openSet ∩ spec.cellPts c},
      (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
          ∑ vc : L_idx → Bool, bernWeight (pVirtOfState spec (k₀ + t) aug.st) vc *
            ∑ tc : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec (k₀ + t) aug.st) tc *
              (if next = rejAugStepState spec.linePts aug (aug.st.openSet ∩ spec.cellPts c) R
                  (fun r => (u r).1) fb vc tc then (1 : ℝ) else 0) := by
    by_contra hNP; push Not at hNP
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hF1 (mul_nonpos_of_nonneg_of_nonpos hF2 hNP)) hcPos
  rcases exists_pos_of_sum_pos _ _ hSumU with ⟨u, _, huPos⟩
  have hF3 : 0 ≤ 1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ) := by positivity
  have hSumFb : 0 < ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
      ∑ vc : L_idx → Bool, bernWeight (pVirtOfState spec (k₀ + t) aug.st) vc *
        ∑ tc : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec (k₀ + t) aug.st) tc *
          (if next = rejAugStepState spec.linePts aug (aug.st.openSet ∩ spec.cellPts c) R
              (fun r => (u r).1) fb vc tc then (1 : ℝ) else 0) := by
    by_contra hNP; push Not at hNP
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hF3 hNP) huPos
  rcases exists_pos_of_sum_pos _ _ hSumFb with ⟨fb, _, hfbPos⟩
  rcases exists_pos_of_sum_pos _ _ hfbPos with ⟨vc, _, hvcPos⟩
  have hVNN := bernWeight_nonneg (fun l => (pVirtOfState_bounds spec (k₀ + t) aug.st l).1)
    (fun l => (pVirtOfState_bounds spec (k₀ + t) aug.st l).2) vc
  have hSumTc : 0 < ∑ tc : (Fin n × Fin n) → Bool,
      bernWeight (pThinOfState spec (k₀ + t) aug.st) tc *
        (if next = rejAugStepState spec.linePts aug (aug.st.openSet ∩ spec.cellPts c) R
            (fun r => (u r).1) fb vc tc then (1 : ℝ) else 0) := by
    by_contra hNP; push Not at hNP
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hVNN hNP) hvcPos
  rcases exists_pos_of_sum_pos _ _ hSumTc with ⟨tc, _, htcPos⟩
  refine ⟨c, hc, u, fb, vc, tc, ?_⟩
  by_contra hne
  rw [ite_eq_right_iff.mpr fun h => absurd h hne, mul_zero] at htcPos
  exact lt_irrefl 0 htcPos

lemma rejAugTrans_anyExhaust_mono {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R k₀ t : ℕ)
    (aug next : RejAugState n L_idx)
    (hPos : 0 < rejAugTrans spec st₀ R k₀ t aug next)
    (hNextF : next.anyExhaust = false) :
    aug.anyExhaust = false := by
  by_cases hG : aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
      (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0)
  · rcases rejAugTrans_pos_witness spec st₀ R k₀ t aug next hG hPos with ⟨c, _, u, fb, vc, tc, hEq⟩
    rw [hEq] at hNextF
    unfold rejAugStepState at hNextF; dsimp only at hNextF
    exact (Bool.or_eq_false_iff.mp hNextF).1
  · unfold rejAugTrans at hPos; dsimp only at hPos
    rw [ite_eq_right_iff.mpr fun h => absurd h hG] at hPos
    split_ifs at hPos with hEq
    · exact hEq.2.2 ▸ hNextF
    · exact absurd hPos (lt_irrefl 0)

lemma rejAugTrans_allProps_subset {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R k₀ t : ℕ)
    (aug next : RejAugState n L_idx)
    (hPos : 0 < rejAugTrans spec st₀ R k₀ t aug next) :
    aug.allProps ⊆ next.allProps := by
  by_cases hG : aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
      (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0)
  · rcases rejAugTrans_pos_witness spec st₀ R k₀ t aug next hG hPos with ⟨c, _, u, fb, vc, tc, hEq⟩
    rw [hEq]; unfold rejAugStepState; exact Finset.subset_union_left
  · unfold rejAugTrans at hPos; dsimp only at hPos
    rw [ite_eq_right_iff.mpr fun h => absurd h hG] at hPos
    split_ifs at hPos with hEq
    · rw [hEq.1]
    · exact absurd hPos (lt_irrefl 0)

/-- **MULTI-STEP DETERMINISTIC WINDOW SANDWICH ON `rejAugKernel`**:
    Along every positive-probability trajectory `ω_aug : Fin (m + 1) → RejAugState n L_idx` of
    `markovPathSpace (rejAugKernel spec st₀ R k₀) (initRejAugState st₀) m`:
    whenever `Disjoint st₀.openSet st₀.placed`, every step `t < m` has `aborted = false` and
    nonempty active cells, and `(ω_aug (Fin.last m)).anyExhaust = false`:
    - `(ω_aug (Fin.last m)).st.openSet ⊆ st₀.openSet`,
    - `st₀.placed ⊆ (ω_aug (Fin.last m)).st.placed`,
    - **`(ω_aug (Fin.last m)).firstOpen ⊆ (ω_aug (Fin.last m)).st.placed \ st₀.placed ⊆ (ω_aug (Fin.last m)).allProps`**! -/
theorem rejAugPathSpace_window_sandwich {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R k₀ m : ℕ)
    (hDisj0 : Disjoint st₀.openSet st₀.placed)
    (ω_aug : Fin (m + 1) → RejAugState n L_idx)
    (hProb : 0 < (markovPathSpace (rejAugKernel spec st₀ R k₀) (initRejAugState st₀) m).prob ω_aug)
    (hGoodSteps : ∀ t : Fin m,
      (ω_aug t.castSucc).st.aborted = false ∧
      (∀ c ∈ spec.A_cur (k₀ + t.1), ((ω_aug t.castSucc).st.openSet ∩ spec.cellPts c).card ≠ 0))
    (hNoEx : (ω_aug (Fin.last m)).anyExhaust = false) :
    (ω_aug (Fin.last m)).st.openSet ⊆ st₀.openSet ∧
    st₀.placed ⊆ (ω_aug (Fin.last m)).st.placed ∧
    (ω_aug (Fin.last m)).firstOpen ⊆ (ω_aug (Fin.last m)).st.placed \ st₀.placed ∧
    (ω_aug (Fin.last m)).st.placed \ st₀.placed ⊆ (ω_aug (Fin.last m)).allProps := by
  have hInit : ω_aug 0 = initRejAugState st₀ := by
    by_contra hne
    have h0 : (markovPathSpace (rejAugKernel spec st₀ R k₀) (initRejAugState st₀) m).prob ω_aug = 0 := by
      change (if ω_aug 0 = initRejAugState st₀ then (1 : ℝ) else 0) * _ = 0
      rw [ite_eq_right_iff.mpr fun h => absurd h hne, zero_mul]
    rw [h0] at hProb; exact lt_irrefl 0 hProb
  have hStepPos : ∀ t : Fin m, 0 < rejAugTrans spec st₀ R k₀ t.1 (ω_aug t.castSucc) (ω_aug t.succ) := by
    intro t; by_contra hNP; push Not at hNP
    have h0 := le_antisymm hNP (rejAugTrans_nonneg spec st₀ R k₀ t.1 _ _)
    have hP0 : (markovPathSpace (rejAugKernel spec st₀ R k₀) (initRejAugState st₀) m).prob ω_aug = 0 := by
      change (if ω_aug 0 = initRejAugState st₀ then (1 : ℝ) else 0) * _ = 0
      rw [Finset.prod_eq_zero (Finset.mem_univ t) h0, mul_zero]
    rw [hP0] at hProb; exact lt_irrefl 0 hProb
  have hNoExAll : ∀ (i : ℕ) (hi : i ≤ m), (ω_aug ⟨i, Nat.lt_succ_of_le hi⟩).anyExhaust = false := by
    intro i hi
    -- Backward induction from `m` down to `i`!
    obtain ⟨d, hd⟩ : ∃ d, i + d = m := ⟨m - i, Nat.add_sub_of_le hi⟩
    induction d generalizing i with
    | zero =>
      have him : i = m := by omega
      subst him; exact hNoEx
    | succ d ih =>
      have hiLt : i < m := by omega
      have hNext := ih (i + 1) (by omega) (by omega)
      exact rejAugTrans_anyExhaust_mono spec st₀ R k₀ i _ _ (hStepPos ⟨i, hiLt⟩) hNext
  -- Forward induction on `i ≤ m` preserving all 4 sandwich invariants + `Disjoint openSet placed`!
  have hInd : ∀ (i : ℕ) (hi : i ≤ m),
      let a := ω_aug ⟨i, Nat.lt_succ_of_le hi⟩
      a.st.openSet ⊆ st₀.openSet ∧
      st₀.placed ⊆ a.st.placed ∧
      Disjoint a.st.openSet a.st.placed ∧
      a.firstOpen ⊆ a.st.placed \ st₀.placed ∧
      a.st.placed \ st₀.placed ⊆ a.allProps := by
    intro i
    induction i with
    | zero =>
      intro _
      have h0 : ω_aug ⟨0, Nat.zero_lt_succ m⟩ = initRejAugState st₀ := hInit
      rw [h0]; unfold initRejAugState; dsimp only
      exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, hDisj0, Finset.empty_subset _, by simp⟩
    | succ j ih =>
      intro hjS
      have hjLt : j < m := Nat.lt_of_succ_le hjS
      rcases ih hjLt.le with ⟨hSubO, hSubP, hDisjJ, hFirstJ, hPropsJ⟩
      have hGJ := hGoodSteps ⟨j, hjLt⟩
      have hCastJ : (⟨j, hjLt⟩ : Fin m).castSucc = ⟨j, Nat.lt_succ_of_le hjLt.le⟩ := rfl
      have hSuccJ : (⟨j, hjLt⟩ : Fin m).succ = ⟨j + 1, Nat.lt_succ_of_le hjS⟩ := rfl
      have hStepPosJ : 0 < rejAugTrans spec st₀ R k₀ j
          (ω_aug ⟨j, Nat.lt_succ_of_le hjLt.le⟩) (ω_aug ⟨j + 1, Nat.lt_succ_of_le hjS⟩) := by
        simpa only [hCastJ, hSuccJ] using hStepPos ⟨j, hjLt⟩
      have hAbF : (ω_aug ⟨j, Nat.lt_succ_of_le hjLt.le⟩).st.aborted = false := by
        simpa only [hCastJ] using hGJ.1
      have hNeJ : ∀ c ∈ spec.A_cur (k₀ + j),
          ((ω_aug ⟨j, Nat.lt_succ_of_le hjLt.le⟩).st.openSet ∩ spec.cellPts c).card ≠ 0 := by
        simpa only [hCastJ] using hGJ.2
      have hStep := rejAugStep_deterministic_sandwich spec st₀ R k₀ j
        (ω_aug ⟨j, Nat.lt_succ_of_le hjLt.le⟩) (ω_aug ⟨j + 1, Nat.lt_succ_of_le hjS⟩)
        ⟨hAbF, hSubO, hNeJ⟩ hDisjJ hStepPosJ (hNoExAll (j + 1) hjS)
      have hPropsMono : (ω_aug ⟨j, Nat.lt_succ_of_le hjLt.le⟩).allProps ⊆
          (ω_aug ⟨j + 1, Nat.lt_succ_of_le hjS⟩).allProps :=
        rejAugTrans_allProps_subset spec st₀ R k₀ j _ _ hStepPosJ
      -- Also `Disjoint next.st.openSet next.st.placed` follows from `ValidStep` (`rejAugTrans_marginal_eq` + `fullThreeBandTrans_validStep`)!
      have hBasePos : 0 < fullThreeBandTrans spec (k₀ + j)
          (ω_aug ⟨j, Nat.lt_succ_of_le hjLt.le⟩).st (ω_aug ⟨j + 1, Nat.lt_succ_of_le hjS⟩).st := by
        rw [← rejAugTrans_marginal_eq spec st₀ R k₀ j (ω_aug ⟨j, Nat.lt_succ_of_le hjLt.le⟩)
            (ω_aug ⟨j + 1, Nat.lt_succ_of_le hjS⟩).st]
        refine lt_of_lt_of_le hStepPosJ ?_
        have hTerm := Finset.single_le_sum
          (f := fun next : RejAugState n L_idx =>
            if next.st = (ω_aug ⟨j + 1, Nat.lt_succ_of_le hjS⟩).st then
              rejAugTrans spec st₀ R k₀ j (ω_aug ⟨j, Nat.lt_succ_of_le hjLt.le⟩) next
            else 0)
          (fun next _ => by split_ifs <;> [exact rejAugTrans_nonneg spec st₀ R k₀ j _ _; exact le_rfl])
          (Finset.mem_univ (ω_aug ⟨j + 1, Nat.lt_succ_of_le hjS⟩))
        simpa only [↓reduceIte] using hTerm
      have hDisjNext : Disjoint (ω_aug ⟨j + 1, Nat.lt_succ_of_le hjS⟩).st.openSet
          (ω_aug ⟨j + 1, Nat.lt_succ_of_le hjS⟩).st.placed := by
        have hVS := fullThreeBandTrans_validStep spec (k₀ + j) _ _ hBasePos
        unfold ValidStep FullProcessState.toProcessState at hVS; dsimp only at hVS
        rw [hAbF] at hVS; simp only [Bool.false_eq_true, ↓reduceIte] at hVS
        rcases hVS with ⟨_, hPl, hOp⟩ | ⟨w, _, _, hPl, hOpSub⟩
        · rw [hPl, hOp]; exact hDisjJ
        · rw [hPl, Finset.disjoint_left]
          intro x hxO hxP
          have hxDiff := hOpSub hxO
          rcases Finset.mem_insert.mp hxP with rfl | hxOld
          · exact (Finset.mem_sdiff.mp hxDiff).2
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
          · exact Finset.disjoint_left.mp hDisjJ (Finset.mem_sdiff.mp hxDiff).1 hxOld
      refine ⟨Finset.Subset.trans hStep.1 hSubO, Finset.Subset.trans hSubP hStep.2.1, hDisjNext, ?_, ?_⟩
      · intro x hx
        by_cases hxOld : x ∈ (ω_aug ⟨j, Nat.lt_succ_of_le hjLt.le⟩).firstOpen
        · have hxD := hFirstJ hxOld
          exact Finset.mem_sdiff.mpr ⟨hStep.2.1 (Finset.mem_sdiff.mp hxD).1, (Finset.mem_sdiff.mp hxD).2⟩
        · have hxNew := hStep.2.2.1 (Finset.mem_sdiff.mpr ⟨hx, hxOld⟩)
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxNew).1,
            fun hx0 => (Finset.mem_sdiff.mp hxNew).2 (hSubP hx0)⟩
      · intro x hx
        have hxPl := (Finset.mem_sdiff.mp hx).1
        have hxNot0 := (Finset.mem_sdiff.mp hx).2
        by_cases hxOld : x ∈ (ω_aug ⟨j, Nat.lt_succ_of_le hjLt.le⟩).st.placed
        · exact hPropsMono (hPropsJ (Finset.mem_sdiff.mpr ⟨hxOld, hxNot0⟩))
        · exact hStep.2.2.2 (Finset.mem_sdiff.mpr ⟨hxPl, hxOld⟩)
  rcases hInd m le_rfl with ⟨h1, h2, _, h3, h4⟩
  exact ⟨h1, h2, h3, h4⟩

/-- **EXACT `ℱ_{k₀}`-FIBER REJECTION-AUGMENTED COUPLING MARGINAL IDENTITY**:
    On EVERY positive-probability `ℱ_{k₀}`-fiber `condPrefixProbSpace μ k₀ pref₀ hPos` of
    `fullThreeBandKernel spec`, pushing `markovPathSpace (rejAugKernel spec st₀ R k₀.1) (initRejAugState st₀) (N - k₀.1)`
    forward along `ω_aug ↦ gluePrefixSuffix k₀ pref₀ (fun i => (ω_aug i).st)` reproduces
    `condPrefixProbSpace μ k₀ pref₀ hPos` **IDENTICALLY** (ZERO TV error)! -/
theorem rejAugPathSpace_glue_marginal_eq_condPrefix {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (R : ℕ) (k₀ : Fin (N + 1))
    (pref₀ : Fin (k₀.1 + 1) → FullProcessState n L_idx)
    (hPos : 0 < prefixFiberProb (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N) k₀ pref₀)
    (E : (Fin (N + 1) → FullProcessState n L_idx) → Prop) :
    let st₀ := pref₀ (Fin.last k₀.1)
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
    (markovPathSpace (rejAugKernel spec st₀ R k₀.1) (initRejAugState st₀) (N - k₀.1)).probOf
      (fun ω_aug => E (gluePrefixSuffix k₀ pref₀ (fun i => (ω_aug i).st))) =
    (condPrefixProbSpace μ k₀ pref₀ hPos).probOf E := by
  intro st₀ μ
  rw [rejAugPathSpace_marginal_eq_markov spec st₀ R k₀.1 (N - k₀.1)
    (fun suff => E (gluePrefixSuffix k₀ pref₀ suff))]
  exact markovPathSpace_condPrefix_glue_eq_shifted
    (fullThreeBandKernel spec) (initFullState n L_idx) k₀ pref₀ hPos E

/-! ### 3. Exact Prefix Marginal & Window-Endpoint Rejection-Sampling Tail (`concretePaperSpecFull_frozenWindow_tail_of_rejAug`) -/

/-- Exact prefix marginal of `markovPathSpace`: restricting an `m`-step Markov trajectory to its
    first `m₁ ≤ m` steps yields `markovPathSpace K s₀ m₁` **IDENTICALLY**! -/
theorem markovPathSpace_prefix_marginal {S : Type*} [Fintype S] [DecidableEq S]
    (K : MarkovKernel S) (s₀ : S) {m₁ m : ℕ} (hm : m₁ ≤ m)
    (E : (Fin (m₁ + 1) → S) → Prop) :
    (markovPathSpace K s₀ m).probOf (fun ω => E (pathPrefix ω ⟨m₁, Nat.lt_succ_of_le hm⟩)) =
    (markovPathSpace K s₀ m₁).probOf E := by
  let k₀ : Fin (m + 1) := ⟨m₁, Nat.lt_succ_of_le hm⟩
  unfold FinProbSpace.probOf
  dsimp only
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun ω : Fin (m + 1) → S => pathPrefix ω k₀) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun pref₀ _ => ?_
  by_cases hE : E pref₀
  · rw [ite_eq_left_iff.mpr fun h => absurd hE h]
    have hFib :
        (∑ ω ∈ Finset.univ.filter (fun ω : Fin (m + 1) → S => pathPrefix ω k₀ = pref₀),
          if E (pathPrefix ω k₀) then (markovPathSpace K s₀ m).prob ω else 0) =
        prefixFiberProb (markovPathSpace K s₀ m) k₀ pref₀ := by
      unfold prefixFiberProb prefixFiber
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hp : pathPrefix ω k₀ = pref₀
      · simp only [hp, hE, ↓reduceIte]
      · simp only [hp, ↓reduceIte]
    rw [hFib, prefixFiberProb_markovPathSpace_eq K s₀ k₀ pref₀]; rfl
  · rw [ite_eq_right_iff.mpr fun h => absurd h hE]
    exact Finset.sum_eq_zero fun ω hω => by
      have hp : pathPrefix ω k₀ = pref₀ := (Finset.mem_filter.mp hω).2
      have hNot : ¬ E (pathPrefix ω k₀) := hp.symm ▸ hE
      exact ite_eq_right_iff.mpr fun h => absurd h hNot

/-- **EXACT WINDOW-LENGTH REJECTION EXHAUSTION BOUND ON `rejAugKernel` AT ANY `m₁ ≤ m`**:
    Combines `markovPathSpace_prefix_marginal` + `rejAugPathSpace_exhaust_prob_le` so that
    even on a full suffix of length `m = N - k₀`, exhaustion within the window `[k₀, k₀ + m₁]`
    (while open densities stay `≥ ρ_min`) has probability `≤ m₁ * (1 - ρ_min)^R`! -/
theorem rejAugPathSpace_window_exhaust_at {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R k₀ : ℕ)
    {m₁ m : ℕ} (hm : m₁ ≤ m) {ρ_min : ℝ} (hρ0 : 0 ≤ ρ_min) (hρ1 : ρ_min ≤ 1) :
    let GoodDens : ℕ → FullProcessState n L_idx → Prop := fun t st =>
      st.aborted = false ∧ st.openSet ⊆ st₀.openSet ∧
      ∀ c ∈ spec.A_cur (k₀ + t),
        (st.openSet ∩ spec.cellPts c).card ≠ 0 ∧
        ρ_min * ((st₀.openSet ∩ spec.cellPts c).card : ℝ) ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)
    (markovPathSpace (rejAugKernel spec st₀ R k₀) (initRejAugState st₀) m).probOf (fun ω_aug =>
      (ω_aug ⟨m₁, Nat.lt_succ_of_le hm⟩).anyExhaust = true ∧
      ∀ t : Fin m₁, GoodDens t.1 (ω_aug ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hm)⟩).st) ≤
    (m₁ : ℝ) * (1 - ρ_min) ^ R := by
  intro GoodDens
  have hBase := rejAugPathSpace_exhaust_prob_le spec st₀ R k₀ m₁ hρ0 hρ1
  dsimp only at hBase
  rw [← markovPathSpace_prefix_marginal (rejAugKernel spec st₀ R k₀) (initRejAugState st₀) hm] at hBase
  refine le_trans (FinProbSpace.probOf_mono _ ?_) hBase
  rintro ω_aug ⟨hEx, hGood⟩
  exact ⟨hEx, hGood⟩

/-- **CONCRETE `I_con` FROZEN-WINDOW TAIL VIA MULTI-STEP REJECTION-SAMPLING AUGMENTATION**:
    Automatically discharges BOTH the exact trajectory marginal preservation (`hPresTraj`, ZERO TV error!)
    AND the window-length rejection-exhaustion probability bound (`((k₁ r).1 - (k₀ r).1) * (1 - ρ_min)^R`)
    for `concretePaperSpecFull_frozenWindow_tail_coupled`, given ANY auxiliary extension `(Ω_coup, μ_coup, π_aug)`
    whose marginal on `π_aug` is `markovPathSpace (rejAugKernel spec st₀ R (k₀ r).1) (initRejAugState st₀) (N - (k₀ r).1)`! -/
theorem concretePaperSpecFull_frozenWindow_tail_of_rejAug
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι_win : Type*} [Fintype ι_win]
    (k₀ k₁ : ι_win → Fin (N + 1))
    (hkLt : ∀ r : ι_win, k₀ r < k₁ r)
    (V_pref : (r : ι_win) → (Fin ((k₁ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (v_ref : ι_win → ℝ)
    (R : ℕ) {ρ_min : ℝ} (hρ0 : 0 ≤ ρ_min) (hρ1 : ρ_min ≤ 1)
    {W_max : ℕ} (hWinLen : ∀ r : ι_win, (k₁ r).1 - (k₀ r).1 ≤ W_max)
    {N_hi N_lo K_loss d : ℕ} {lam p_grid : ℝ}
    (hLam : 1 ≤ lam) (hpGrid0 : 0 ≤ p_grid)
    (ε_mean ε_exc ε_D dev : ι_win → ℝ)
    (hRejCoupling : ∀ (r : ι_win)
      (pref₀ : Fin ((k₀ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      (∀ j : Fin (N + 1), (hj : j ≤ k₀ r) →
        ¬ rStop j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st₀ := pref₀ (Fin.last (k₀ r).1)
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let m₁ := (k₁ r).1 - (k₀ r).1
      let mFull := N - (k₀ r).1
      let GoodDens : ℕ → FullProcessState n (PaperBand1LineIdx n R0) → Prop := fun t st =>
        st.aborted = false ∧ st.openSet ⊆ st₀.openSet ∧
        ∀ c ∈ spec.A_cur ((k₀ r).1 + t),
          (st.openSet ∩ spec.cellPts c).card ≠ 0 ∧
          ρ_min * ((st₀.openSet ∩ spec.cellPts c).card : ℝ) ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)
      ∀ (_hPos : 0 < prefixFiberProb μ (k₀ r) pref₀),
        ∃ (Ω_coup : Type) (_ : Fintype Ω_coup) (μ_coup : FinProbSpace Ω_coup)
          (π_aug : Ω_coup → (Fin (mFull + 1) → RejAugState n (PaperBand1LineIdx n R0)))
          (FailGrid : Ω_coup → Prop)
          (p_hi : Fin N_hi → ℝ) (hphi0 : ∀ i, 0 ≤ p_hi i) (hphi1 : ∀ i, p_hi i ≤ 1)
          (p_lo : Fin N_lo → ℝ) (hplo0 : ∀ i, 0 ≤ p_lo i) (hplo1 : ∀ i, p_lo i ≤ 1)
          (π_hi : Ω_coup → (Fin N_hi → Bool))
          (π_lo : Ω_coup → (Fin N_lo → Bool))
          (H_hi : Fin 3 → Finset (Finset (Fin N_hi))) (w_hi : Fin 3 → Finset (Fin N_hi) → ℝ)
          (H_lo : Fin (K_loss + 1) → Finset (Finset (Fin N_lo))) (w_lo : Fin (K_loss + 1) → Finset (Fin N_lo) → ℝ)
          (E_hi E'_hi : Fin 3 → ℝ) (E_lo E'_lo : Fin (K_loss + 1) → ℝ),
          let π_traj : Ω_coup → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :=
            fun ω_c => gluePrefixSuffix (k₀ r) pref₀ (fun i => (π_aug ω_c i).st)
          (∀ E, μ_coup.probOf (fun ω_c => E (π_aug ω_c)) =
            (markovPathSpace (rejAugKernel spec st₀ R (k₀ r).1) (initRejAugState st₀) mFull).probOf E) ∧
          μ_coup.probOf FailGrid ≤ p_grid ∧
          (∀ E, μ_coup.probOf (fun ω_c => E (π_hi ω_c)) = (bernProdSpace p_hi hphi0 hphi1).probOf E) ∧
          (∀ E, μ_coup.probOf (fun ω_c => E (π_lo ω_c)) = (bernProdSpace p_lo hplo0 hplo1).probOf E) ∧
          (∀ j, ∀ e ∈ H_hi j, 0 ≤ w_hi j e) ∧ (∀ j, ∀ e ∈ H_hi j, e.card ≤ d) ∧
          (∀ j, ∀ e ∈ H_lo j, 0 ≤ w_lo j e) ∧ (∀ j, ∀ e ∈ H_lo j, e.card ≤ d) ∧
          (∀ j, 0 ≤ E'_hi j) ∧ (∀ j, E'_hi j ≤ E_hi j) ∧
          (∀ j, 0 ≤ E'_lo j) ∧ (∀ j, E'_lo j ≤ E_lo j) ∧
          (∀ j, partialExpect p_hi (H_hi j) (w_hi j) ∅ ≤ E_hi j) ∧
          (∀ j, ∀ A : Finset (Fin N_hi), A.Nonempty → partialExpect p_hi (H_hi j) (w_hi j) A ≤ E'_hi j) ∧
          (∀ j, partialExpect p_lo (H_lo j) (w_lo j) ∅ ≤ E_lo j) ∧
          (∀ j, ∀ A : Finset (Fin N_lo), A.Nonempty → partialExpect p_lo (H_lo j) (w_lo j) A ≤ E'_lo j) ∧
          (∀ j, kvConst d * Real.sqrt (E_hi j * E'_hi j) * lam ^ d ≤ dev r) ∧
          (∀ j, kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam ^ d ≤ dev r) ∧
          (|((bernProdSpace p_hi hphi0 hphi1).expect (hypergraphPoly (H_hi 0) (w_hi 0))) - v_ref r| ≤ ε_mean r) ∧
          ((bernProdSpace p_hi hphi0 hphi1).expect (hypergraphPoly (H_hi 1) (w_hi 1)) +
           (bernProdSpace p_hi hphi0 hphi1).expect (hypergraphPoly (H_hi 2) (w_hi 2)) ≤ ε_exc r) ∧
          (|((bernProdSpace p_lo hplo0 hplo1).expect (hypergraphPoly (H_lo 0) (w_lo 0))) - v_ref r| ≤ ε_mean r) ∧
          ((∑ j : Fin K_loss,
            (bernProdSpace p_lo hplo0 hplo1).expect (hypergraphPoly (H_lo j.succ) (w_lo j.succ))) ≤ ε_D r) ∧
          (∀ ω_c, (k₁ r).1 ≤ prefixStop rStop (π_traj ω_c) →
            ∀ t : Fin m₁, GoodDens t.1 (π_aug ω_c ⟨t.1, by have := (k₁ r).2; omega⟩).st) ∧
          (∀ ω_c, (k₁ r).1 ≤ prefixStop rStop (π_traj ω_c) → ¬ FailGrid ω_c →
            (π_aug ω_c ⟨m₁, by have := (k₁ r).2; omega⟩).anyExhaust = false →
            V_pref r (pathPrefix (π_traj ω_c) (k₁ r)) ≤
              hypergraphPoly (H_hi 0) (w_hi 0) (π_hi ω_c) +
              hypergraphPoly (H_hi 1) (w_hi 1) (π_hi ω_c) +
              hypergraphPoly (H_hi 2) (w_hi 2) (π_hi ω_c)) ∧
          (∀ ω_c, (k₁ r).1 ≤ prefixStop rStop (π_traj ω_c) → ¬ FailGrid ω_c →
            (π_aug ω_c ⟨m₁, by have := (k₁ r).2; omega⟩).anyExhaust = false →
            hypergraphPoly (H_lo 0) (w_lo 0) (π_lo ω_c) -
              (∑ j : Fin K_loss, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (π_lo ω_c)) ≤
              V_pref r (pathPrefix (π_traj ω_c) (k₁ r)))) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let tol : ι_win → ℝ := fun r =>
      ε_mean r + max (ε_exc r) (ε_D r) + max 3 ((K_loss : ℝ) + 1) * dev r
    let rWin := ruleFrozenWindow k₁ V_pref v_ref tol
    let p_coup : ℝ := p_grid + (W_max : ℝ) * (1 - ρ_min) ^ R
    μ.probOf (fun ω => prefixStop rWin ω ≤ N ∧ prefixStop rWin ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι_win : ℝ) *
        (p_coup +
         6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) +
         2 * ((K_loss : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam)) := by
  intro spec μ tol rWin p_coup
  have hpCoup0 : 0 ≤ p_coup :=
    add_nonneg hpGrid0 (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hρ1) R))
  refine concretePaperSpecFull_frozenWindow_tail_coupled hn R0 M_dir RB2 C0 uMax eta1
    rStop k₀ k₁ hkLt V_pref v_ref (p_coup := p_coup) hLam hpCoup0 ε_mean ε_exc ε_D dev ?_
  intro r pref₀ hG
  dsimp only
  intro hPos
  rcases hRejCoupling r pref₀ hG hPos with
    ⟨Ω_coup, instFin, μ_coup, π_aug, FailGrid,
     p_hi, hphi0, hphi1, p_lo, hplo0, hplo1, π_hi, π_lo,
     H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo,
     hPresAug, hFailGridLe, hPresHi, hPresLo, hw_hi, hDeg_hi, hw_lo, hDeg_lo,
     hE'0_hi, hE'E_hi, hE'0_lo, hE'E_lo, hE0_hi, hE'_hi, hE0_lo, hE'_lo,
     hDev_hi, hDev_lo, hMeanHi, hExc, hMeanLo, hErrD, hGoodDens, hSandHi, hSandLo⟩
  let st₀ := pref₀ (Fin.last (k₀ r).1)
  let m₁ := (k₁ r).1 - (k₀ r).1
  let mFull := N - (k₀ r).1
  have hmLe : m₁ ≤ mFull := by have := (k₁ r).2; omega
  let GoodDens : ℕ → FullProcessState n (PaperBand1LineIdx n R0) → Prop := fun t st =>
    st.aborted = false ∧ st.openSet ⊆ st₀.openSet ∧
    ∀ c ∈ spec.A_cur ((k₀ r).1 + t),
      (st.openSet ∩ spec.cellPts c).card ≠ 0 ∧
      ρ_min * ((st₀.openSet ∩ spec.cellPts c).card : ℝ) ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)
  let FailEx : Ω_coup → Prop := fun ω_c =>
    (π_aug ω_c ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = true ∧
    ∀ t : Fin m₁, GoodDens t.1 (π_aug ω_c ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st
  refine ⟨Ω_coup, instFin, μ_coup,
    fun ω_c => gluePrefixSuffix (k₀ r) pref₀ (fun i => (π_aug ω_c i).st),
    fun ω_c => FailGrid ω_c ∨ FailEx ω_c,
    p_hi, hphi0, hphi1, p_lo, hplo0, hplo1, π_hi, π_lo,
    H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo,
    ?_, ?_, hPresHi, hPresLo, hw_hi, hDeg_hi, hw_lo, hDeg_lo,
    hE'0_hi, hE'E_hi, hE'0_lo, hE'E_lo, hE0_hi, hE'_hi, hE0_lo, hE'_lo,
    hDev_hi, hDev_lo, hMeanHi, hExc, hMeanLo, hErrD, ?_, ?_⟩
  · intro E
    rw [hPresAug (fun ω_aug => E (gluePrefixSuffix (k₀ r) pref₀ (fun i => (ω_aug i).st)))]
    exact rejAugPathSpace_glue_marginal_eq_condPrefix spec R (k₀ r) pref₀ hPos E
  · have hExLe : μ_coup.probOf FailEx ≤ (W_max : ℝ) * (1 - ρ_min) ^ R := by
      have h1 := hPresAug (fun ω_aug =>
        (ω_aug ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = true ∧
        ∀ t : Fin m₁, GoodDens t.1 (ω_aug ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st)
      have h2 := rejAugPathSpace_window_exhaust_at spec st₀ R (k₀ r).1 hmLe hρ0 hρ1
      have h3 : (m₁ : ℝ) * (1 - ρ_min) ^ R ≤ (W_max : ℝ) * (1 - ρ_min) ^ R :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hWinLen r) (pow_nonneg (sub_nonneg.mpr hρ1) R)
      exact le_trans (le_of_eq h1) (le_trans h2 h3)
    exact le_trans (μ_coup.probOf_or_le FailGrid FailEx) (add_le_add hFailGridLe hExLe)
  · intro ω_c hStop hNotFail
    have hNotG : ¬ FailGrid ω_c := fun h => hNotFail (Or.inl h)
    have hNotE : ¬ FailEx ω_c := fun h => hNotFail (Or.inr h)
    have hNoEx : (π_aug ω_c ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = false := by
      cases hB : (π_aug ω_c ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust
      · rfl
      · exfalso; exact hNotE ⟨hB, hGoodDens ω_c hStop⟩
    exact hSandHi ω_c hStop hNotG hNoEx
  · intro ω_c hStop hNotFail
    have hNotG : ¬ FailGrid ω_c := fun h => hNotFail (Or.inl h)
    have hNotE : ¬ FailEx ω_c := fun h => hNotFail (Or.inr h)
    have hNoEx : (π_aug ω_c ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = false := by
      cases hB : (π_aug ω_c ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust
      · rfl
      · exfalso; exact hNotE ⟨hB, hGoodDens ω_c hStop⟩
    exact hSandLo ω_c hStop hNotG hNoEx

end NoThreeInLine.Closure
