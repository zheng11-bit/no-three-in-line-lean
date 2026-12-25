import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import NoThreeInLine.Prob.Freedman

/-!
# Global Stopping Time `I = min(I_ext, I_glo, I_con, I_stk)` and First-Failure Union Bound (Section 8)

Formalizes the stopping-time architecture of Section 8:
1. Global stopping time `globalStop = min(I_ext, min(I_glo, min(I_con, I_stk)))`, with `I_ext(iii)`
   gated by `k < J_V` (`gatedExtStop`);
2. Exact four-way first-failure union-bound decomposition **`prob_globalStop_le_union`**:
   `ℙ(I ≤ N) ≤ ℙ(I_ext ≤ N ∧ I_ext = I) + ℙ(I_glo ≤ N ∧ I_glo = I) + ℙ(I_con ≤ N ∧ I_con = I) + ℙ(I_stk ≤ N ∧ I_stk = I)`;
3. Deterministic non-abort implication (`prob_abort_le_globalStop`) and strict `< 1` survival
   criterion (`prob_globalStop_lt_one_of_four_tails`)!
-/

namespace NoThreeInLine.Closure

open NoThreeInLine.Prob

/-- Global stopping time `I = min(I_ext, I_glo, I_con, I_stk)`. -/
def globalStop {Ω : Type*} (I_ext I_glo I_con I_stk : Ω → ℕ) (ω : Ω) : ℕ :=
  min (I_ext ω) (min (I_glo ω) (min (I_con ω) (I_stk ω)))

/-- Gating `I_ext(iii)` strictly to `k < J_V` (ensuring pre-activation bounds never fire after `J_V`). -/
def gatedExtStop {Ω : Type*} (I_ext_12 I_ext_3 J_V : Ω → ℕ) (N_top : ℕ) (ω : Ω) : ℕ :=
  min (I_ext_12 ω) (if I_ext_3 ω < J_V ω then I_ext_3 ω else N_top + 1)

lemma globalStop_le_ext {Ω : Type*} (I_ext I_glo I_con I_stk : Ω → ℕ) (ω : Ω) :
    globalStop I_ext I_glo I_con I_stk ω ≤ I_ext ω := min_le_left _ _

lemma globalStop_le_glo {Ω : Type*} (I_ext I_glo I_con I_stk : Ω → ℕ) (ω : Ω) :
    globalStop I_ext I_glo I_con I_stk ω ≤ I_glo ω :=
  le_trans (min_le_right _ _) (min_le_left _ _)

lemma globalStop_le_con {Ω : Type*} (I_ext I_glo I_con I_stk : Ω → ℕ) (ω : Ω) :
    globalStop I_ext I_glo I_con I_stk ω ≤ I_con ω :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))

lemma globalStop_le_stk {Ω : Type*} (I_ext I_glo I_con I_stk : Ω → ℕ) (ω : Ω) :
    globalStop I_ext I_glo I_con I_stk ω ≤ I_stk ω :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

/-- If `globalStop ω ≤ N`, then at least one of the four components achieves the minimum at `≤ N`. -/
lemma globalStop_eq_one_of_four {Ω : Type*} (I_ext I_glo I_con I_stk : Ω → ℕ) (ω : Ω) (N : ℕ)
    (h : globalStop I_ext I_glo I_con I_stk ω ≤ N) :
    (I_ext ω ≤ N ∧ I_ext ω = globalStop I_ext I_glo I_con I_stk ω) ∨
    (I_glo ω ≤ N ∧ I_glo ω = globalStop I_ext I_glo I_con I_stk ω) ∨
    (I_con ω ≤ N ∧ I_con ω = globalStop I_ext I_glo I_con I_stk ω) ∨
    (I_stk ω ≤ N ∧ I_stk ω = globalStop I_ext I_glo I_con I_stk ω) := by
  unfold globalStop at h ⊢
  rcases min_choice (I_ext ω) (min (I_glo ω) (min (I_con ω) (I_stk ω))) with h1 | h1
  · left; rw [h1] at h ⊢; exact ⟨h, rfl⟩
  · rcases min_choice (I_glo ω) (min (I_con ω) (I_stk ω)) with h2 | h2
    · right; left; rw [h1, h2] at h ⊢; exact ⟨h, rfl⟩
    · rcases min_choice (I_con ω) (I_stk ω) with h3 | h3
      · right; right; left; rw [h1, h2, h3] at h ⊢; exact ⟨h, rfl⟩
      · right; right; right; rw [h1, h2, h3] at h ⊢; exact ⟨h, rfl⟩

/-- **Four-Way First-Failure Union Bound (`prob_globalStop_le_union`)**:
    `ℙ(I ≤ N) ≤ ℙ(I_ext = I ≤ N) + ℙ(I_glo = I ≤ N) + ℙ(I_con = I ≤ N) + ℙ(I_stk = I ≤ N)`. -/
theorem prob_globalStop_le_union {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (I_ext I_glo I_con I_stk : Ω → ℕ) (N : ℕ) :
    let I := globalStop I_ext I_glo I_con I_stk
    μ.probOf (fun ω => I ω ≤ N) ≤
      μ.probOf (fun ω => I_ext ω ≤ N ∧ I_ext ω = I ω) +
      μ.probOf (fun ω => I_glo ω ≤ N ∧ I_glo ω = I ω) +
      μ.probOf (fun ω => I_con ω ≤ N ∧ I_con ω = I ω) +
      μ.probOf (fun ω => I_stk ω ≤ N ∧ I_stk ω = I ω) := by
  intro I
  have hSub : μ.probOf (fun ω => I ω ≤ N) ≤
      μ.probOf (fun ω =>
        (I_ext ω ≤ N ∧ I_ext ω = I ω) ∨
        ((I_glo ω ≤ N ∧ I_glo ω = I ω) ∨
         ((I_con ω ≤ N ∧ I_con ω = I ω) ∨
          (I_stk ω ≤ N ∧ I_stk ω = I ω)))) :=
    μ.probOf_mono fun ω h => globalStop_eq_one_of_four I_ext I_glo I_con I_stk ω N h
  have h1 := μ.probOf_or_le
    (fun ω => I_ext ω ≤ N ∧ I_ext ω = I ω)
    (fun ω => (I_glo ω ≤ N ∧ I_glo ω = I ω) ∨
      ((I_con ω ≤ N ∧ I_con ω = I ω) ∨ (I_stk ω ≤ N ∧ I_stk ω = I ω)))
  have h2 := μ.probOf_or_le
    (fun ω => I_glo ω ≤ N ∧ I_glo ω = I ω)
    (fun ω => (I_con ω ≤ N ∧ I_con ω = I ω) ∨ (I_stk ω ≤ N ∧ I_stk ω = I ω))
  have h3 := μ.probOf_or_le
    (fun ω => I_con ω ≤ N ∧ I_con ω = I ω)
    (fun ω => I_stk ω ≤ N ∧ I_stk ω = I ω)
  linarith

/-- If `I ω > N` deterministically prevents abort at step `N`, and the four first-failure
    probabilities sum strictly below `1`, then `ℙ(aborted N) < 1`! -/
theorem prob_abort_lt_one_of_four_tails {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (I_ext I_glo I_con I_stk : Ω → ℕ) (aborted : Ω → Bool) (N : ℕ)
    (hNoAbort : ∀ ω, N < globalStop I_ext I_glo I_con I_stk ω → aborted ω = false)
    {p_ext p_glo p_con p_stk : ℝ}
    (hExt : μ.probOf (fun ω => I_ext ω ≤ N ∧ I_ext ω = globalStop I_ext I_glo I_con I_stk ω) ≤ p_ext)
    (hGlo : μ.probOf (fun ω => I_glo ω ≤ N ∧ I_glo ω = globalStop I_ext I_glo I_con I_stk ω) ≤ p_glo)
    (hCon : μ.probOf (fun ω => I_con ω ≤ N ∧ I_con ω = globalStop I_ext I_glo I_con I_stk ω) ≤ p_con)
    (hStk : μ.probOf (fun ω => I_stk ω ≤ N ∧ I_stk ω = globalStop I_ext I_glo I_con I_stk ω) ≤ p_stk)
    (hSum : p_ext + p_glo + p_con + p_stk < 1) :
    μ.probOf (fun ω => aborted ω = true) < 1 := by
  have hLeI : μ.probOf (fun ω => aborted ω = true) ≤
      μ.probOf (fun ω => globalStop I_ext I_glo I_con I_stk ω ≤ N) := by
    apply μ.probOf_mono
    intro ω hAb
    by_contra hGt; push Not at hGt
    have hF := hNoAbort ω hGt
    rw [hF] at hAb; cases hAb
  have hUnion := prob_globalStop_le_union μ I_ext I_glo I_con I_stk N
  linarith

/-! ### Signed vs. Unsigned Pre-Activation Envelope `I_ext(iii)` (Section 8.1 & Theorem 8.5) -/

/-- **Pre-Activation Stopping Condition `I_ext(iii)` (`preActEnvelope`, Section 8.1)**:
    On `[k_0(V), k_act(V)]` (gated by `k < J_V`), imposes `|V(k)| ≤ 2 * vrefMax` on ALL tracked
    variables while restricting `0 ≤ V(k)` strictly to unsigned variables (`isUnsigned = true`).
    Signed Fourier character modes (`isUnsigned = false`, `χ ≠ 1`) can legitimately take negative
    values (e.g. at `k = 1` under `χ(x, y) = (-1)^y` when `w_1` lands on an odd row) without
    triggering premature stopping. -/
def preActEnvelope (isUnsigned : Bool) (Vk vrefMax : ℝ) : Prop :=
  |Vk| ≤ 2 * vrefMax ∧ (isUnsigned = true → 0 ≤ Vk)

/-- For unsigned counts (`isUnsigned = true`), `preActEnvelope` is equivalent to `0 ≤ Vk ≤ 2 * vrefMax`. -/
theorem preActEnvelope_unsigned_iff {Vk vrefMax : ℝ} :
    preActEnvelope true Vk vrefMax ↔ (0 ≤ Vk ∧ Vk ≤ 2 * vrefMax) := by
  unfold preActEnvelope
  rw [abs_le]
  constructor
  · rintro ⟨⟨_, hHi⟩, hNN⟩
    exact ⟨hNN rfl, hHi⟩
  · rintro ⟨h0, hHi⟩
    exact ⟨⟨by linarith, hHi⟩, fun _ => h0⟩

/-- **Signed Character Decomposition Satisfies `preActEnvelope false` (`preActEnvelope_signed_of_parts`)**:
    Whenever `V^χ = V_pos - V_neg` splits into nonnegative parts satisfying `0 ≤ V_pos ≤ 2 * vrefMax`
    and `0 ≤ V_neg ≤ 2 * vrefMax` (Theorem 8.5), `preActEnvelope false (V_pos - V_neg) vrefMax` holds
    unconditionally — including when `V_pos = 0` and `V_neg > 0` (`V^χ < 0`, such as an odd-row step `k = 1`
    under `χ(x, y) = (-1)^y`, where a naive `0 ≤ V(k)` condition would falsely stop!). -/
theorem preActEnvelope_signed_of_parts {V_pos V_neg vrefMax : ℝ}
    (hP0 : 0 ≤ V_pos) (hP : V_pos ≤ 2 * vrefMax)
    (hM0 : 0 ≤ V_neg) (hM : V_neg ≤ 2 * vrefMax) :
    preActEnvelope false (V_pos - V_neg) vrefMax := by
  unfold preActEnvelope
  refine ⟨?_, fun h => by cases h⟩
  rw [abs_le]
  constructor <;> linarith

end NoThreeInLine.Closure
