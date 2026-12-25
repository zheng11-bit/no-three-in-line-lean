import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteExtHighSlopeRes

/-!
# General `m`-Vertex Inductive Pre-Extension Engine (`ConcreteExtPreExtCore`)

Formalizes the complete `m`-vertex strong-induction proof of **Theorem 3.9** (`thm:pre-ext`,
`sec3_forest_extensions.tex:273-295`) directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`
with **ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Deterministic Mixed Placed+Open Family Potential (`preExtS`, `preExtPsiMax`, `preExtRealized`)**:
   - Exact reindexing invariants under any finite equivalence `Fin m' ≃ {i : Fin m // P i}`;
   - Exact fiber / dyadic-bucket Markov bounds (`preExtPsiMax_fiber_eq_one`,
     `preExtPsiMax_bucket_fiber_le`, `preExtPsiMax_bucket_proj_le`).
2. **Master Inductive Mixed-Packing Tail (`concretePaperSpecFull_preExt_mixed_inductive`)**:
   - Proves by strong induction on `m ≥ 1` (calling `concretePaperSpecFull_mixed_packing_tail_sharp`
     and `maximalDisjointPacking` at every node!) that
     ```
       ℙ(k ≤ prefixStop rStop ∧ preExtLambda s L_max m * preExtPsiMax 𝒢 wt < |preExtRealized 𝒢 isPl (ω k)|)
         ≤ C_pair_cap * (preExtCallCount n L_max m : ℝ) * (1 / 4)^s
     ```
     with explicit polynomial `preExtCallCount` and `O_m((ln n)^{2 * 2^m})` factor `preExtLambda`!
3. **Concrete `concretePaperSpecFull` Instantiation (`concretePaperSpecFull_preExt_single_tail`)**:
   - Discharges `hGoodStep` and `hWeight` ONCE from `ruleGloCore`, `ruleExtActual`, and pointwise
     depth-1 Band-3 tracking `hB3Pt` using `extPStep`, `sum_extPStep_mul_exp_neg_hlo_le`, and
     `concretePaperSpecFull_hCancel_live_of_pointwiseY`, ready for `ConcreteExtPreExt.lean`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Mixed Placed+Open Deterministic Family Potential & Reindexing Helpers -/

/-- Realized subset of a deterministic `m`-vertex family `𝒢` in state `st` under placement mask `isPl`. -/
noncomputable def preExtRealized {n m : ℕ}
    (𝒢 : Finset (Fin m → Fin n × Fin n)) (isPl : Fin m → Bool)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) :
    Finset (Fin m → Fin n × Fin n) :=
  𝒢.filter fun f =>
    (∀ i : Fin m, isPl i = true → f i ∈ st.placed) ∧
    (∀ i : Fin m, isPl i = false → f i ∈ st.openSet)

/-- Fiber weighted sum `S̃(𝒢, wt; B, ψ)` over maps `f ∈ 𝒢` agreeing with `ψ` on `B ⊆ Fin m`. -/
noncomputable def preExtS {n m : ℕ}
    (𝒢 : Finset (Fin m → Fin n × Fin n)) (wt : Fin m → (Fin n × Fin n) → ℝ)
    (B : Finset (Fin m)) (ψ : {i : Fin m // i ∈ B} → Fin n × Fin n) : ℝ :=
  ∑ f ∈ 𝒢.filter (fun f => ∀ i : {i : Fin m // i ∈ B}, f i.1 = ψ i),
    ∏ i ∈ (Finset.univ : Finset (Fin m)) \ B, wt i (f i)

lemma preExtS_nonneg {n m : ℕ}
    (𝒢 : Finset (Fin m → Fin n × Fin n)) (wt : Fin m → (Fin n × Fin n) → ℝ)
    (hwt0 : ∀ i z, 0 ≤ wt i z)
    (B : Finset (Fin m)) (ψ : {i : Fin m // i ∈ B} → Fin n × Fin n) :
    0 ≤ preExtS 𝒢 wt B ψ :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => hwt0 i _

lemma preExtS_mono {n m : ℕ}
    {𝒢₁ 𝒢₂ : Finset (Fin m → Fin n × Fin n)} (hSub : 𝒢₁ ⊆ 𝒢₂)
    (wt : Fin m → (Fin n × Fin n) → ℝ) (hwt0 : ∀ i z, 0 ≤ wt i z)
    (B : Finset (Fin m)) (ψ : {i : Fin m // i ∈ B} → Fin n × Fin n) :
    preExtS 𝒢₁ wt B ψ ≤ preExtS 𝒢₂ wt B ψ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hSub)
    fun _ _ _ => Finset.prod_nonneg fun i _ => hwt0 i _

/-- Balanced extension potential `Ψ(𝒢, wt) := max(1, max_{B ⊊ Fin m, ψ} S̃(𝒢, wt; B, ψ))` for `m > 0` (and `1` for `m = 0`). -/
noncomputable def preExtPsi {n m : ℕ}
    (𝒢 : Finset (Fin m → Fin n × Fin n)) (wt : Fin m → (Fin n × Fin n) → ℝ) : ℝ :=
  if hm : 0 < m then
    max (1 : ℝ)
      (((Finset.univ : Finset (Finset (Fin m))).filter fun B => B ≠ Finset.univ).sup'
        (⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => by
          have hCard := congrArg Finset.card h
          simp at hCard; omega⟩⟩ :
          ((Finset.univ : Finset (Finset (Fin m))).filter fun B => B ≠ Finset.univ).Nonempty)
        fun B =>
          if hNE : (Finset.univ : Finset ({i : Fin m // i ∈ B} → Fin n × Fin n)).Nonempty then
            Finset.univ.sup' hNE fun ψ => preExtS 𝒢 wt B ψ
          else 0)
  else 1

lemma one_le_preExtPsi {n m : ℕ}
    (𝒢 : Finset (Fin m → Fin n × Fin n)) (wt : Fin m → (Fin n × Fin n) → ℝ) :
    (1 : ℝ) ≤ preExtPsi 𝒢 wt := by
  unfold preExtPsi
  by_cases hm : 0 < m
  · rw [dif_pos hm]; exact le_max_left _ _
  · rw [dif_neg hm]

lemma preExtS_le_preExtPsi {n m : ℕ} (hm : 0 < m)
    (𝒢 : Finset (Fin m → Fin n × Fin n)) (wt : Fin m → (Fin n × Fin n) → ℝ)
    (B : Finset (Fin m)) (hB : B ≠ Finset.univ)
    (ψ : {i : Fin m // i ∈ B} → Fin n × Fin n) :
    preExtS 𝒢 wt B ψ ≤ preExtPsi 𝒢 wt := by
  unfold preExtPsi; rw [dif_pos hm]
  refine le_trans ?_ (le_max_right _ _)
  have hNE : (Finset.univ : Finset ({i : Fin m // i ∈ B} → Fin n × Fin n)).Nonempty :=
    ⟨ψ, Finset.mem_univ ψ⟩
  have h1 : preExtS 𝒢 wt B ψ ≤
      (if h : (Finset.univ : Finset ({i : Fin m // i ∈ B} → Fin n × Fin n)).Nonempty then
        Finset.univ.sup' h fun ψ' => preExtS 𝒢 wt B ψ'
      else 0) := by
    rw [dif_pos hNE]
    exact Finset.le_sup' (f := fun ψ' => preExtS 𝒢 wt B ψ') (Finset.mem_univ ψ)
  have h2 : (if h : (Finset.univ : Finset ({i : Fin m // i ∈ B} → Fin n × Fin n)).Nonempty then
        Finset.univ.sup' h fun ψ' => preExtS 𝒢 wt B ψ'
      else 0) ≤
      ((Finset.univ : Finset (Finset (Fin m))).filter fun B' => B' ≠ Finset.univ).sup' _
        (fun B' => if h : (Finset.univ : Finset ({i : Fin m // i ∈ B'} → Fin n × Fin n)).Nonempty then
          Finset.univ.sup' h fun ψ' => preExtS 𝒢 wt B' ψ' else 0) :=
    Finset.le_sup' (f := fun B' => if h : (Finset.univ : Finset ({i : Fin m // i ∈ B'} → Fin n × Fin n)).Nonempty then
        Finset.univ.sup' h fun ψ' => preExtS 𝒢 wt B' ψ' else 0)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB⟩)
  exact le_trans h1 h2

lemma preExtPsi_le_iff {n m : ℕ} (hm : 0 < m)
    (𝒢 : Finset (Fin m → Fin n × Fin n)) (wt : Fin m → (Fin n × Fin n) → ℝ)
    {M : ℝ} (hM1 : 1 ≤ M) :
    preExtPsi 𝒢 wt ≤ M ↔
      ∀ (B : Finset (Fin m)), B ≠ Finset.univ →
        ∀ ψ : {i : Fin m // i ∈ B} → Fin n × Fin n, preExtS 𝒢 wt B ψ ≤ M := by
  constructor
  · intro h B hB ψ; exact le_trans (preExtS_le_preExtPsi hm 𝒢 wt B hB ψ) h
  · intro h
    unfold preExtPsi; rw [dif_pos hm]
    refine max_le hM1 ?_
    refine Finset.sup'_le _ _ fun B hB => ?_
    by_cases hNE : (Finset.univ : Finset ({i : Fin m // i ∈ B} → Fin n × Fin n)).Nonempty
    · rw [dif_pos hNE]
      exact Finset.sup'_le _ _ fun ψ _ => h B (Finset.mem_filter.mp hB).2 ψ
    · rw [dif_neg hNE]; linarith

lemma preExtS_empty_eq_sum {n m : ℕ}
    (𝒢 : Finset (Fin m → Fin n × Fin n)) (wt : Fin m → (Fin n × Fin n) → ℝ) :
    preExtS 𝒢 wt ∅ (fun i => False.elim (Finset.notMem_empty i.1 i.2)) =
      ∑ f ∈ 𝒢, ∏ i : Fin m, wt i (f i) := by
  unfold preExtS
  have hFilt : 𝒢.filter (fun f => ∀ i : {i : Fin m // i ∈ (∅ : Finset (Fin m))},
      f i.1 = False.elim (Finset.notMem_empty i.1 i.2)) = 𝒢 :=
    Finset.filter_true_of_mem fun _ _ i => False.elim (Finset.notMem_empty i.1 i.2)
  rw [hFilt, Finset.sdiff_empty]

lemma preExtS_le_pow_bound {n m : ℕ}
    (𝒢 : Finset (Fin m → Fin n × Fin n)) (wt : Fin m → (Fin n × Fin n) → ℝ)
    {W_site : ℝ} (hW1 : 1 ≤ W_site)
    (hwt0 : ∀ i z, 0 ≤ wt i z) (hwtLe : ∀ i z, wt i z ≤ W_site)
    (B : Finset (Fin m)) (ψ : {i : Fin m // i ∈ B} → Fin n × Fin n) :
    preExtS 𝒢 wt B ψ ≤ (W_site * ((n : ℝ) ^ 2)) ^ (m - B.card) := by
  unfold preExtS
  set F := 𝒢.filter (fun f => ∀ i : {i : Fin m // i ∈ B}, f i.1 = ψ i)
  have hCardDiff : ((Finset.univ : Finset (Fin m)) \ B).card = m - B.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
  have hCardF : F.card ≤ (n ^ 2) ^ (m - B.card) := by
    let proj : (Fin m → Fin n × Fin n) → ({i : Fin m // i ∈ (Finset.univ : Finset (Fin m)) \ B} → Fin n × Fin n) :=
      fun f i => f i.1
    have hInj : Set.InjOn proj (F : Set (Fin m → Fin n × Fin n)) := by
      intro f₁ hf₁ f₂ hf₂ hEq
      have h1 := (Finset.mem_filter.mp hf₁).2
      have h2 := (Finset.mem_filter.mp hf₂).2
      funext i
      by_cases hi : i ∈ B
      · exact (h1 ⟨i, hi⟩).trans (h2 ⟨i, hi⟩).symm
      · exact congrFun hEq ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
    calc F.card = (F.image proj).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ Fintype.card ({i : Fin m // i ∈ (Finset.univ : Finset (Fin m)) \ B} → Fin n × Fin n) :=
            Finset.card_le_univ _
      _ = (n ^ 2) ^ (m - B.card) := by
            rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hCardDiff, sq]
  have hTerm : ∀ f ∈ F, (∏ i ∈ (Finset.univ : Finset (Fin m)) \ B, wt i (f i)) ≤ W_site ^ (m - B.card) := fun f _ => by
    calc ∏ i ∈ (Finset.univ : Finset (Fin m)) \ B, wt i (f i)
        ≤ ∏ _i ∈ (Finset.univ : Finset (Fin m)) \ B, W_site :=
            Finset.prod_le_prod₀ (fun i _ => hwt0 i _) (fun i _ => hwtLe i _)
      _ = W_site ^ ((Finset.univ : Finset (Fin m)) \ B).card := Finset.prod_const _
      _ = W_site ^ (m - B.card) := by rw [hCardDiff]
  calc ∑ f ∈ F, ∏ i ∈ (Finset.univ : Finset (Fin m)) \ B, wt i (f i)
      ≤ ∑ _f ∈ F, W_site ^ (m - B.card) := Finset.sum_le_sum hTerm
    _ = (F.card : ℝ) * W_site ^ (m - B.card) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((n ^ 2) ^ (m - B.card) : ℕ) : ℝ) * W_site ^ (m - B.card) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hCardF) (by positivity)
    _ = (W_site * ((n : ℝ) ^ 2)) ^ (m - B.card) := by push_cast; rw [mul_pow]; ring

/-! ### 2. Recursive `preExtLambda` and `preExtCallCount` Bounds -/

/-- Recursive `m`-level amplification factor `Λ(s, L_max, m) = O_m((s + L_max)^{2^m})`. -/
noncomputable def preExtLambda (s L_max : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 8 * (s : ℝ)
  | m + 2 =>
      let prev := preExtLambda s L_max (m + 1)
      (((m + 2 : ℕ) : ℝ) ^ 2 * (8 * (s : ℝ)) + (2 : ℝ) ^ (m + 2) * (L_max : ℝ) * 2 * prev) * prev

/-- Recursive union-bound call count `T_calls(n, L_max, m) ≤ O_m((L_max * n^{2m + 2})^m)`. -/
def preExtCallCount (n L_max : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | m + 2 =>
      let prev := preExtCallCount n L_max (m + 1)
      1 + (m + 2) * n ^ 2 * prev + 2 ^ (m + 2) * L_max * (prev + (n ^ 2) ^ (m + 2) * prev)

lemma preExtLambda_ge_one {s L_max : ℕ} (hs : 1 ≤ s) (hL : 1 ≤ L_max) :
    ∀ m : ℕ, 1 ≤ preExtLambda s L_max m
  | 0 => le_rfl
  | 1 => by
      change (1 : ℝ) ≤ 8 * (s : ℝ)
      have : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
      linarith
  | m + 2 => by
      unfold preExtLambda
      have ih := preExtLambda_ge_one hs hL (m + 1)
      have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hLR : (1 : ℝ) ≤ (L_max : ℝ) := by exact_mod_cast hL
      have h1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 * (8 * (s : ℝ)) := by
        have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
        nlinarith
      have h2 : 0 ≤ (2 : ℝ) ^ (m + 2) * (L_max : ℝ) * 2 * preExtLambda s L_max (m + 1) := by positivity
      nlinarith

lemma preExtLambda_mono {s L_max : ℕ} (hs : 1 ≤ s) (hL : 1 ≤ L_max) :
    ∀ {a b : ℕ}, a ≤ b → preExtLambda s L_max a ≤ preExtLambda s L_max b := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step b' hle ih =>
      refine le_trans ih ?_
      cases b' with
      | zero => exact preExtLambda_ge_one hs hL 1
      | succ k =>
          rw [show preExtLambda s L_max (k + 2) =
              (((k + 2 : ℕ) : ℝ) ^ 2 * (8 * (s : ℝ)) +
                (2 : ℝ) ^ (k + 2) * (L_max : ℝ) * 2 * preExtLambda s L_max (k + 1)) *
              preExtLambda s L_max (k + 1) from rfl]
          have hGe := preExtLambda_ge_one hs hL (k + 1)
          have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
          have hLR : (1 : ℝ) ≤ (L_max : ℝ) := by exact_mod_cast hL
          have hCoef : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 * (8 * (s : ℝ)) +
              (2 : ℝ) ^ (k + 2) * (L_max : ℝ) * 2 * preExtLambda s L_max (k + 1) := by
            have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
            have h2 : 0 ≤ (2 : ℝ) ^ (k + 2) * (L_max : ℝ) * 2 * preExtLambda s L_max (k + 1) := by positivity
            nlinarith
          nlinarith

lemma preExtCallCount_pos (n L_max : ℕ) : ∀ m : ℕ, 1 ≤ preExtCallCount n L_max m
  | 0 => le_rfl
  | 1 => le_rfl
  | _ + 2 => by change 1 ≤ 1 + _ + _; omega

lemma preExtCallCount_mono {n L_max : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L_max) :
    ∀ {a b : ℕ}, a ≤ b → preExtCallCount n L_max a ≤ preExtCallCount n L_max b := by
  intro a b hab
  have hnPos : 0 < n := by omega
  induction hab with
  | refl => exact le_rfl
  | @step b' _ ih =>
      refine le_trans ih ?_
      cases b' with
      | zero => exact le_rfl
      | succ k =>
          rw [show preExtCallCount n L_max (k + 2) =
              1 + (k + 2) * n ^ 2 * preExtCallCount n L_max (k + 1) +
                2 ^ (k + 2) * L_max * (preExtCallCount n L_max (k + 1) + (n ^ 2) ^ (k + 2) * preExtCallCount n L_max (k + 1)) from rfl]
          have h1 : 1 ≤ (k + 2) * n ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos hnPos)
          have h2 : preExtCallCount n L_max (k + 1) ≤ (k + 2) * n ^ 2 * preExtCallCount n L_max (k + 1) :=
            Nat.le_mul_of_pos_left _ h1
          omega

/-- Tighter inductive bound `preExtLambda s L_max m ≤ B ^ (2 ^ m - 1)`! -/
theorem preExtLambda_le_pow_sub_one {s L_max m_cap : ℕ} (hs : 1 ≤ s) (hL : 1 ≤ L_max)
    {m : ℕ} (hm : m ≤ m_cap) :
    let B : ℝ := max 2 (((m_cap + 2 : ℕ) : ℝ) ^ 2 * (8 * (s : ℝ)) + (2 : ℝ) ^ (m_cap + 2) * (L_max : ℝ) * 2)
    preExtLambda s L_max m ≤ B ^ (2 ^ m - 1) := by
  intro B
  have hB2 : (2 : ℝ) ≤ B := le_max_left _ _
  have hB1 : (1 : ℝ) ≤ B := by linarith
  induction m with
  | zero => unfold preExtLambda; simp
  | succ k ih =>
      cases k with
      | zero =>
          unfold preExtLambda
          have h1 : 8 * (s : ℝ) ≤ B := by
            refine le_trans ?_ (le_max_right _ _)
            have hM : (1 : ℝ) ≤ ((m_cap + 2 : ℕ) : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ ((m_cap + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m_cap + 2)
              nlinarith
            have h2 : 0 ≤ (2 : ℝ) ^ (m_cap + 2) * (L_max : ℝ) * 2 := by positivity
            nlinarith
          simpa using h1
      | succ k' =>
          have ih' := ih (by omega)
          have hPrevGe1 : 1 ≤ preExtLambda s L_max (k' + 1) := preExtLambda_ge_one hs hL (k' + 1)
          unfold preExtLambda
          have hC1 : ((k' + 2 : ℕ) : ℝ) ^ 2 * (8 * (s : ℝ)) ≤ ((m_cap + 2 : ℕ) : ℝ) ^ 2 * (8 * (s : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : k' + 2 ≤ m_cap + 2)) 2
          have hC2 : (2 : ℝ) ^ (k' + 2) * (L_max : ℝ) * 2 ≤ (2 : ℝ) ^ (m_cap + 2) * (L_max : ℝ) * 2 := by
            apply mul_le_mul_of_nonneg_right _ (by norm_num)
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          have hSumLe : ((k' + 2 : ℕ) : ℝ) ^ 2 * (8 * (s : ℝ)) +
                (2 : ℝ) ^ (k' + 2) * (L_max : ℝ) * 2 * preExtLambda s L_max (k' + 1) ≤
              B * preExtLambda s L_max (k' + 1) := by
            have hA : ((k' + 2 : ℕ) : ℝ) ^ 2 * (8 * (s : ℝ)) ≤
                ((m_cap + 2 : ℕ) : ℝ) ^ 2 * (8 * (s : ℝ)) * preExtLambda s L_max (k' + 1) :=
              le_trans hC1 (le_mul_of_one_le_right (by positivity) hPrevGe1)
            have hB' : (2 : ℝ) ^ (k' + 2) * (L_max : ℝ) * 2 * preExtLambda s L_max (k' + 1) ≤
                (2 : ℝ) ^ (m_cap + 2) * (L_max : ℝ) * 2 * preExtLambda s L_max (k' + 1) :=
              mul_le_mul_of_nonneg_right hC2 (by linarith)
            have hBR : ((m_cap + 2 : ℕ) : ℝ) ^ 2 * (8 * (s : ℝ)) + (2 : ℝ) ^ (m_cap + 2) * (L_max : ℝ) * 2 ≤ B :=
              le_max_right _ _
            nlinarith
          have hProd : (B * preExtLambda s L_max (k' + 1)) * preExtLambda s L_max (k' + 1) ≤
              B * (B ^ (2 ^ (k' + 1) - 1)) ^ 2 := by
            have hSq := pow_le_pow_left₀ (by linarith) ih' 2
            have hEq : (B * preExtLambda s L_max (k' + 1)) * preExtLambda s L_max (k' + 1) =
                B * (preExtLambda s L_max (k' + 1)) ^ 2 := by ring
            rw [hEq]; exact mul_le_mul_of_nonneg_left hSq (by linarith)
          have hExp : B * (B ^ (2 ^ (k' + 1) - 1)) ^ 2 = B ^ (2 ^ (k' + 2) - 1) := by
            rw [← pow_mul, ← pow_succ']
            congr 1
            have hGe : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_two_pow
            have hPow : 2 ^ (k' + 2) = 2 ^ (k' + 1) * 2 := by ring
            omega
          exact le_trans (mul_le_mul_of_nonneg_right hSumLe (by linarith)) (hExp ▸ hProd)

/-- Explicit polynomial bound `preExtCallCount n L_max m ≤ (8 * 2^m * (m + 2) * L_max * n^{2m + 2})^m`! -/
theorem preExtCallCount_le_pow {n L_max : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L_max) :
    ∀ m : ℕ, preExtCallCount n L_max m ≤ (8 * 2 ^ m * (m + 2) * L_max * n ^ (2 * m + 2)) ^ m := by
  intro m
  have hnPos : 0 < n := by omega
  induction m with
  | zero => simp [preExtCallCount]
  | succ k ih =>
      cases k with
      | zero =>
          unfold preExtCallCount
          have hBase : 1 ≤ 8 * 2 ^ 1 * (1 + 2) * L_max * n ^ (2 * 1 + 2) :=
            Nat.one_le_iff_ne_zero.mpr (by
              have hLp : 0 < L_max := by omega
              have hNp : 0 < n ^ (2 * 1 + 2) := Nat.pow_pos hnPos
              positivity)
          simpa using hBase
      | succ k' =>
          unfold preExtCallCount
          set P := preExtCallCount n L_max (k' + 1)
          have hP1 : 1 ≤ P := preExtCallCount_pos n L_max (k' + 1)
          have hN2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hnPos
          have hNm : n ^ 2 ≤ (n ^ 2) ^ (k' + 2) := by
            have : (n ^ 2) ^ 1 ≤ (n ^ 2) ^ (k' + 2) := Nat.pow_le_pow_right hN2 (by omega)
            simpa using this
          have hPowEq : (n ^ 2) ^ (k' + 2) = n ^ (2 * (k' + 2)) := by rw [← pow_mul]
          have hPowLe : n ^ (2 * (k' + 2)) ≤ n ^ (2 * (k' + 2) + 2) := Nat.pow_le_pow_right hn (by omega)
          have hT1 : 1 ≤ 2 ^ (k' + 2) * (k' + 2 + 2) * L_max * n ^ (2 * (k' + 2) + 2) * P := by
            have : 1 ≤ 2 ^ (k' + 2) * (k' + 2 + 2) * L_max * n ^ (2 * (k' + 2) + 2) :=
              Nat.one_le_iff_ne_zero.mpr (by
                have hLp : 0 < L_max := by omega
                have hNp : 0 < n ^ (2 * (k' + 2) + 2) := Nat.pow_pos hnPos
                positivity)
            exact le_trans this (Nat.le_mul_of_pos_right _ hP1)
          have hT2 : (k' + 2) * n ^ 2 * P ≤ 2 ^ (k' + 2) * (k' + 2 + 2) * L_max * n ^ (2 * (k' + 2) + 2) * P := by
            refine Nat.mul_le_mul_right P ?_
            have h1 : k' + 2 ≤ 2 ^ (k' + 2) * (k' + 2 + 2) * L_max := by
              have h2p : 1 ≤ 2 ^ (k' + 2) := Nat.one_le_two_pow
              have : (k' + 2) * 1 * 1 ≤ (k' + 2 + 2) * 2 ^ (k' + 2) * L_max :=
                Nat.mul_le_mul (Nat.mul_le_mul (by omega) h2p) hL
              nlinarith
            have h2 : n ^ 2 ≤ n ^ (2 * (k' + 2) + 2) := Nat.pow_le_pow_right hn (by omega)
            exact Nat.mul_le_mul h1 h2
          have hT3 : 2 ^ (k' + 2) * L_max * (P + (n ^ 2) ^ (k' + 2) * P) ≤
              2 * 2 ^ (k' + 2) * (k' + 2 + 2) * L_max * n ^ (2 * (k' + 2) + 2) * P := by
            have hIn : P + (n ^ 2) ^ (k' + 2) * P ≤ 2 * n ^ (2 * (k' + 2) + 2) * P := by
              have hA : P ≤ n ^ (2 * (k' + 2) + 2) * P := Nat.le_mul_of_pos_left P (Nat.pow_pos hnPos)
              have hB : (n ^ 2) ^ (k' + 2) * P ≤ n ^ (2 * (k' + 2) + 2) * P :=
                Nat.mul_le_mul_right P (hPowEq ▸ hPowLe)
              have h2Eq : 2 * n ^ (2 * (k' + 2) + 2) * P =
                  n ^ (2 * (k' + 2) + 2) * P + n ^ (2 * (k' + 2) + 2) * P := by ring
              omega
            calc 2 ^ (k' + 2) * L_max * (P + (n ^ 2) ^ (k' + 2) * P)
                ≤ 2 ^ (k' + 2) * L_max * (2 * n ^ (2 * (k' + 2) + 2) * P) := Nat.mul_le_mul_left _ hIn
              _ = 2 * 2 ^ (k' + 2) * 1 * L_max * n ^ (2 * (k' + 2) + 2) * P := by ring
              _ ≤ 2 * 2 ^ (k' + 2) * (k' + 2 + 2) * L_max * n ^ (2 * (k' + 2) + 2) * P := by
                    refine Nat.mul_le_mul_right P (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
                    exact Nat.mul_le_mul_left _ (by omega)
          have hStep : 1 + (k' + 2) * n ^ 2 * P + 2 ^ (k' + 2) * L_max * (P + (n ^ 2) ^ (k' + 2) * P) ≤
              (8 * 2 ^ (k' + 2) * (k' + 2 + 2) * L_max * n ^ (2 * (k' + 2) + 2)) * P := by
            set A := 2 ^ (k' + 2) * (k' + 2 + 2) * L_max * n ^ (2 * (k' + 2) + 2) * P
            have h3' : 2 ^ (k' + 2) * L_max * (P + (n ^ 2) ^ (k' + 2) * P) ≤ 2 * A := by
              have hEq3 : 2 * 2 ^ (k' + 2) * (k' + 2 + 2) * L_max * n ^ (2 * (k' + 2) + 2) * P = 2 * A := by
                dsimp only [A]; ring
              exact hEq3 ▸ hT3
            have h8 : (8 * 2 ^ (k' + 2) * (k' + 2 + 2) * L_max * n ^ (2 * (k' + 2) + 2)) * P = 8 * A := by
              dsimp only [A]; ring
            omega
          have hBaseMono : 8 * 2 ^ (k' + 1) * (k' + 1 + 2) * L_max * n ^ (2 * (k' + 1) + 2) ≤
              8 * 2 ^ (k' + 2) * (k' + 2 + 2) * L_max * n ^ (2 * (k' + 2) + 2) := by
            refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hn (by omega))
            refine Nat.mul_le_mul_right L_max ?_
            exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)
          have hPBound : P ≤ (8 * 2 ^ (k' + 2) * (k' + 2 + 2) * L_max * n ^ (2 * (k' + 2) + 2)) ^ (k' + 1) :=
            le_trans ih (Nat.pow_le_pow_left hBaseMono (k' + 1))
          calc _ ≤ (8 * 2 ^ (k' + 2) * (k' + 2 + 2) * L_max * n ^ (2 * (k' + 2) + 2)) *
                  (8 * 2 ^ (k' + 2) * (k' + 2 + 2) * L_max * n ^ (2 * (k' + 2) + 2)) ^ (k' + 1) :=
                le_trans hStep (Nat.mul_le_mul_left _ hPBound)
            _ = (8 * 2 ^ (k' + 2) * (k' + 2 + 2) * L_max * n ^ (2 * (k' + 2) + 2)) ^ (k' + 2) :=
                (pow_succ' _ _).symm

/-! ### 3. Master Strong-Induction Mixed-Packing Pre-Extension Engine (`concretePaperSpecFull_preExt_mixed_inductive`) -/

/-- Single-level maximal pairwise-disjoint packing tail for ANY `m`-vertex injective family `𝒢`:
    bounds `ℙ(k ≤ prefixStop rStop ∧ 4 * s + 4 * W_tot ≤ |K(ω)|) ≤ C_pair_cap * (1 / 4)^s`! -/
private theorem preExt_single_packing_tail
    {n N : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N)
    {k : ℕ} (hk : k ≤ N) {s m_cap : ℕ} (hs : 1 ≤ s)
    (p_step h_lo : ℕ → (Fin n × Fin n) → ℝ)
    {h_site_max Q_min p_col_max M_4cyc C_pair_cap : ℝ}
    (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max) (hM40 : 0 ≤ M_4cyc) (hSiteMaxNN : 0 ≤ h_site_max)
    (hp0 : ∀ j < k, ∀ z, 0 ≤ p_step j z)
    (hh0 : ∀ j < k, ∀ u, 0 ≤ h_lo j u)
    (hhMax : ∀ j < k, ∀ u, h_lo j u ≤ h_site_max)
    (hGoodStep : ∀ (j : ℕ) (hj : j < k), ∀ ω, j < prefixStop rStop ω →
      let p := certScheduleBaseActual
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
      (∀ u, spec.pSub j u ≤ 1) ∧
      (∀ z, (∑ c ∈ spec.A_cur j,
          if z ∈ st.openSet ∩ spec.cellPts c then
            spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
          else 0) ≤ p_step j z) ∧
      (∀ u ∈ st.openSet, h_lo j u ≤ band3DelProb spec j st u + pSubLive spec j u) ∧
      (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
        RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
          (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
      (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
        ((fourCycleMidpoints RB2 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc))
    (hCPair : Real.exp (((s * m_cap : ℕ) : ℝ) * (((s * m_cap : ℕ) : ℝ) * h_site_max) +
        (k : ℝ) * ((((s * m_cap : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ C_pair_cap)
    {m : ℕ} (hmPos : 0 < m) (hmCap : m ≤ m_cap)
    (𝒢 : Finset (Fin m → Fin n × Fin n))
    (isPl : Fin m → Bool)
    (hInj : ∀ f ∈ 𝒢, Function.Injective f)
    (wt : Fin m → (Fin n × Fin n) → ℝ)
    (hwt0 : ∀ i z, 0 ≤ wt i z)
    (hwtPl : ∀ f ∈ 𝒢, ∀ i : Fin m, isPl i = true →
      (∑ j ∈ Finset.range k, p_step j (f i) * Real.exp (-(∑ t ∈ Finset.range j, h_lo t (f i)))) ≤ wt i (f i))
    (hwtOp : ∀ f ∈ 𝒢, ∀ i : Fin m, isPl i = false →
      Real.exp (-(∑ j ∈ Finset.range k, h_lo j (f i))) ≤ wt i (f i))
    (K : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) →
      Finset (Fin m → Fin n × Fin n))
    (hKSub : ∀ ω, K ω ⊆ preExtRealized 𝒢 isPl (ω ⟨k, Nat.lt_succ_of_le hk⟩))
    (hKDisj : ∀ ω, (K ω : Set (Fin m → Fin n × Fin n)).PairwiseDisjoint (fun f => Finset.univ.image f))
    {W_tot : ℝ} (hW0 : 0 ≤ W_tot)
    (hSumLe : (∑ f ∈ 𝒢, ∏ i : Fin m, wt i (f i)) ≤ W_tot) :
    let p := certScheduleBaseActual
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧ 4 * (s : ℝ) + 4 * W_tot ≤ ((K ω).card : ℝ)) ≤
      C_pair_cap * (1 / 4 : ℝ) ^ s := by
  intro p spec μ
  let F := {f : Fin m → Fin n × Fin n // f ∈ 𝒢}
  let plSlots : Finset (Fin m) := Finset.univ.filter fun i => isPl i = true
  let opSlots : Finset (Fin m) := Finset.univ.filter fun i => isPl i = false
  let plOf : F → Finset (Fin n × Fin n) := fun f => plSlots.image f.1
  let opOf : F → Finset (Fin n × Fin n) := fun f => opSlots.image f.1
  have hUnionEq : ∀ f : F, plOf f ∪ opOf f = Finset.univ.image f.1 := fun f => by
    ext z; simp only [plOf, opOf, plSlots, opSlots, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; cases h : isPl i
      · exact Or.inr ⟨i, h, rfl⟩
      · exact Or.inl ⟨i, h, rfl⟩
  have hDisjPlOp : ∀ f : F, Disjoint (plOf f) (opOf f) := fun f => by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨i1, hi1, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨i2, hi2, hEq⟩
    have hiEq : i1 = i2 := hInj f.1 f.2 hEq.symm
    subst hiEq
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    rw [h1] at h2; cases h2
  have hCardPl : ∀ f : F, (plOf f).card ≤ m_cap := fun f =>
    le_trans Finset.card_image_le (le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact hmCap))
  have hCardTot : ∀ f : F, (plOf f ∪ opOf f).card ≤ m_cap := fun f => by
    rw [hUnionEq f]; exact le_trans Finset.card_image_le (by rw [Finset.card_univ, Fintype.card_fin]; exact hmCap)
  let K' : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → Finset F := fun ω =>
    (Finset.univ : Finset F).filter fun f => f.1 ∈ K ω
  have hK'Card : ∀ ω, (K' ω).card = (K ω).card := fun ω => by
    refine Finset.card_bij (fun f _ => f.1) (fun f hf => (Finset.mem_filter.mp hf).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun f hf => ⟨⟨f, (Finset.mem_filter.mp (hKSub ω hf)).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, rfl⟩)
  have hK'Real : ∀ ω, ∀ f ∈ K' ω,
      plOf f ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∧
      opOf f ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet := fun ω f hf => by
    have hMem := (Finset.mem_filter.mp (hKSub ω (Finset.mem_filter.mp hf).2)).2
    constructor
    · intro z hz; rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
      exact hMem.1 i (Finset.mem_filter.mp hi).2
    · intro z hz; rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
      exact hMem.2 i (Finset.mem_filter.mp hi).2
  have hK'Disj : ∀ ω, (K' ω : Set F).PairwiseDisjoint (fun f => plOf f ∪ opOf f) := fun ω f₁ hf₁ f₂ hf₂ hne => by
    dsimp only [Function.onFun]
    rw [hUnionEq f₁, hUnionEq f₂]
    exact hKDisj ω (Finset.mem_filter.mp hf₁).2 (Finset.mem_filter.mp hf₂).2 (fun h => hne (Subtype.ext h))
  have hWeightSum :
      (∑ f : F,
        (∏ u ∈ opOf f, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
        (∏ z ∈ plOf f, ∑ j ∈ Finset.range k,
          p_step j z * Real.exp (-(∑ t ∈ Finset.range j, h_lo t z)))) ≤ W_tot := by
    have hEach : ∀ f : F,
        (∏ u ∈ opOf f, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
        (∏ z ∈ plOf f, ∑ j ∈ Finset.range k,
          p_step j z * Real.exp (-(∑ t ∈ Finset.range j, h_lo t z))) ≤
        ∏ i : Fin m, wt i (f.1 i) := fun f => by
      have hfInj : Function.Injective f.1 := hInj f.1 f.2
      rw [Finset.prod_image (fun _ _ _ _ h => hfInj h), Finset.prod_image (fun _ _ _ _ h => hfInj h)]
      have hOp : (∏ i ∈ opSlots, Real.exp (-(∑ j ∈ Finset.range k, h_lo j (f.1 i)))) ≤
          ∏ i ∈ opSlots, wt i (f.1 i) :=
        Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
          (fun i hi => hwtOp f.1 f.2 i (Finset.mem_filter.mp hi).2)
      have hPl : (∏ i ∈ plSlots, ∑ j ∈ Finset.range k,
            p_step j (f.1 i) * Real.exp (-(∑ t ∈ Finset.range j, h_lo t (f.1 i)))) ≤
          ∏ i ∈ plSlots, wt i (f.1 i) :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun j hj =>
            mul_nonneg (hp0 j (Finset.mem_range.mp hj) _) (Real.exp_pos _).le)
          (fun i hi => hwtPl f.1 f.2 i (Finset.mem_filter.mp hi).2)
      have hSplit : (∏ i ∈ opSlots, wt i (f.1 i)) * (∏ i ∈ plSlots, wt i (f.1 i)) =
          ∏ i : Fin m, wt i (f.1 i) := by
        have hDisjS : Disjoint opSlots plSlots := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have ha := (Finset.mem_filter.mp h1).2; have hb := (Finset.mem_filter.mp h2).2
          rw [ha] at hb; cases hb
        have hUnS : opSlots ∪ plSlots = Finset.univ := by
          ext i; simp only [opSlots, plSlots, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases isPl i <;> simp
        rw [← Finset.prod_union hDisjS, hUnS]
      rw [← hSplit]
      exact mul_le_mul hOp hPl
        (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun j hj =>
          mul_nonneg (hp0 j (Finset.mem_range.mp hj) _) (Real.exp_pos _).le)
        (Finset.prod_nonneg fun i _ => hwt0 i _)
    calc _ ≤ ∑ f : F, ∏ i : Fin m, wt i (f.1 i) := Finset.sum_le_sum fun f _ => hEach f
      _ = ∑ f ∈ 𝒢, ∏ i : Fin m, wt i (f i) := Finset.sum_coe_sort 𝒢 (fun f => ∏ i : Fin m, wt i (f i))
      _ ≤ W_tot := hSumLe
  have hsPos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMgt : (s : ℝ) < 4 * (s : ℝ) + 4 * W_tot := by linarith
  have hPack := concretePaperSpecFull_mixed_packing_tail_sharp hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    rStop plOf opOf hDisjPlOp m_cap m_cap hCardPl hCardTot K' hk hK'Real hK'Disj
    p_step h_lo hMgt hQPos hColNN hM40 hSiteMaxNN hp0 hh0 hhMax hGoodStep hWeightSum
  have hEqProb : μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧ 4 * (s : ℝ) + 4 * W_tot ≤ ((K ω).card : ℝ)) =
      μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧ 4 * (s : ℝ) + 4 * W_tot ≤ ((K' ω).card : ℝ)) := by
    congr 1; funext ω; rw [hK'Card ω]
  rw [hEqProb]
  have hRatio : W_tot / (4 * (s : ℝ) + 4 * W_tot - (s : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]; linarith
  have hPow : (W_tot / (4 * (s : ℝ) + 4 * W_tot - (s : ℝ))) ^ s ≤ (1 / 4 : ℝ) ^ s :=
    pow_le_pow_left₀ (div_nonneg hW0 (by linarith)) hRatio s
  exact le_trans hPack (mul_le_mul hCPair hPow (pow_nonneg (div_nonneg hW0 (by linarith)) s)
    (le_trans (Real.exp_pos _).le hCPair))

set_option maxHeartbeats 800000 in
/-- **MASTER STRONG-INDUCTION MIXED-PACKING PRE-EXTENSION THEOREM (Theorem 3.9, `thm:pre-ext`)**:
    For ANY `1 ≤ m ≤ m_cap`, ANY injective deterministic family `𝒢 ⊆ Fin m → [0, n)²`, and ANY
    dominating site-weight `wt` (`≤ W_site`), proves:
    ```
      ℙ(k ≤ prefixStop rStop ∧ preExtLambda s L_max m * preExtPsi 𝒢 wt < |preExtRealized 𝒢 isPl (ω k)|)
        ≤ C_pair_cap * (preExtCallCount n L_max m : ℝ) * (1 / 4)^s!
    ``` -/
theorem concretePaperSpecFull_preExt_mixed_inductive
    {n N : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N)
    {k : ℕ} (hk : k ≤ N) {s m_cap L_max : ℕ} (hs : 1 ≤ s) (hL : 1 ≤ L_max)
    (p_step h_lo : ℕ → (Fin n × Fin n) → ℝ)
    {h_site_max Q_min p_col_max M_4cyc C_pair_cap W_site : ℝ}
    (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max) (hM40 : 0 ≤ M_4cyc) (hSiteMaxNN : 0 ≤ h_site_max)
    (hW1 : 1 ≤ W_site)
    (hLmax : (W_site * ((n : ℝ) ^ 2)) ^ m_cap < (2 : ℝ) ^ L_max)
    (hp0 : ∀ j < k, ∀ z, 0 ≤ p_step j z)
    (hh0 : ∀ j < k, ∀ u, 0 ≤ h_lo j u)
    (hhMax : ∀ j < k, ∀ u, h_lo j u ≤ h_site_max)
    (hGoodStep : ∀ (j : ℕ) (hj : j < k), ∀ ω, j < prefixStop rStop ω →
      let p := certScheduleBaseActual
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
      (∀ u, spec.pSub j u ≤ 1) ∧
      (∀ z, (∑ c ∈ spec.A_cur j,
          if z ∈ st.openSet ∩ spec.cellPts c then
            spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
          else 0) ≤ p_step j z) ∧
      (∀ u ∈ st.openSet, h_lo j u ≤ band3DelProb spec j st u + pSubLive spec j u) ∧
      (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
        RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
          (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
      (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
        ((fourCycleMidpoints RB2 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc))
    (hCPair : Real.exp (((s * m_cap : ℕ) : ℝ) * (((s * m_cap : ℕ) : ℝ) * h_site_max) +
        (k : ℝ) * ((((s * m_cap : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ C_pair_cap) :
    ∀ m : ℕ, 0 < m → m ≤ m_cap →
      ∀ (𝒢 : Finset (Fin m → Fin n × Fin n)) (isPl : Fin m → Bool)
        (wt : Fin m → (Fin n × Fin n) → ℝ),
        (∀ f ∈ 𝒢, Function.Injective f) →
        (∀ i z, 0 ≤ wt i z) → (∀ i z, wt i z ≤ W_site) →
        (∀ f ∈ 𝒢, ∀ i : Fin m, isPl i = true →
          (∑ j ∈ Finset.range k, p_step j (f i) * Real.exp (-(∑ t ∈ Finset.range j, h_lo t (f i)))) ≤ wt i (f i)) →
        (∀ f ∈ 𝒢, ∀ i : Fin m, isPl i = false →
          Real.exp (-(∑ j ∈ Finset.range k, h_lo j (f i))) ≤ wt i (f i)) →
        let p := certScheduleBaseActual
        let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
        let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
        μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
            preExtLambda s L_max m * preExtPsi 𝒢 wt <
              ((preExtRealized 𝒢 isPl (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)) ≤
          C_pair_cap * (preExtCallCount n L_max m : ℝ) * (1 / 4 : ℝ) ^ s := by
  let p := certScheduleBaseActual
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
  have hCPair0 : 0 ≤ C_pair_cap := le_trans (Real.exp_pos _).le hCPair
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · -- Base case `m = 1`: all maps `f ∈ 𝒢` are automatically pairwise disjoint (`Fin 1`)!
      subst hm1
      intro hmPos hmCap 𝒢 isPl wt hInj hwt0 hwtLe hwtPl hwtOp
      set Ψ : ℝ := preExtPsi 𝒢 wt
      have hPsiGe1 : 1 ≤ Ψ := one_le_preExtPsi 𝒢 wt
      have hEmptyNe : (∅ : Finset (Fin 1)) ≠ Finset.univ := fun h => by
        have hC := congrArg Finset.card h; simp at hC
      have hSumTot : (∑ f ∈ 𝒢, ∏ i : Fin 1, wt i (f i)) ≤ Ψ := by
        rw [← preExtS_empty_eq_sum]
        exact preExtS_le_preExtPsi hmPos 𝒢 wt ∅ hEmptyNe _
      have hDisj1 : ∀ ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0),
          ((preExtRealized 𝒢 isPl (ω ⟨k, Nat.lt_succ_of_le hk⟩) : Finset _) :
            Set (Fin 1 → Fin n × Fin n)).PairwiseDisjoint (fun f => Finset.univ.image f) := by
        intro ω f₁ _ f₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro z h1 h2
        rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨i2, _, hEq⟩
        apply hne; funext i
        rw [Subsingleton.elim i i1]; rw [Subsingleton.elim i2 i1] at hEq; exact hEq.symm
      have hPack := preExt_single_packing_tail hn M_dir RB2 rStop hk hs p_step h_lo
        hQPos hColNN hM40 hSiteMaxNN hp0 hh0 hhMax hGoodStep hCPair
        hmPos hmCap 𝒢 isPl hInj wt hwt0 hwtPl hwtOp
        (fun ω => preExtRealized 𝒢 isPl (ω ⟨k, Nat.lt_succ_of_le hk⟩))
        (fun _ => Finset.Subset.refl _) hDisj1 (by linarith) hSumTot
      have hThr : 4 * (s : ℝ) + 4 * Ψ ≤ preExtLambda s L_max 1 * Ψ := by
        unfold preExtLambda
        have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        nlinarith
      have hSub : μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
            preExtLambda s L_max 1 * Ψ < ((preExtRealized 𝒢 isPl (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)) ≤
          μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
            4 * (s : ℝ) + 4 * Ψ ≤ ((preExtRealized 𝒢 isPl (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)) :=
        μ.probOf_mono fun _ ⟨h1, h2⟩ => ⟨h1, le_trans hThr h2.le⟩
      have hCall1 : (preExtCallCount n L_max 1 : ℝ) = 1 := by simp [preExtCallCount]
      rw [hCall1, mul_one]; exact le_trans hSub hPack
    · -- Inductive step `m ≥ 2` (`m = m' + 2`)!
      intro hmPos
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      intro hmCap 𝒢 isPl wt hInj hwt0 hwtLe hwtPl hwtOp
      let m0 := m' + 2
      set Ψ : ℝ := preExtPsi 𝒢 wt
      have hPsiGe1 : 1 ≤ Ψ := one_le_preExtPsi 𝒢 wt
      have hEmptyNe : (∅ : Finset (Fin m0)) ≠ Finset.univ := fun h => by
        have hC := congrArg Finset.card h; simp [m0] at hC
      have hSumTot : (∑ f ∈ 𝒢, ∏ i : Fin m0, wt i (f i)) ≤ Ψ := by
        rw [← preExtS_empty_eq_sum]
        exact preExtS_le_preExtPsi hmPos 𝒢 wt ∅ hEmptyNe _
      -- Partition `𝒢` into `𝒢_A` (no proper nonempty `B` has `S̃ ≥ 1`) and `𝒢_B` (largest such `B`):
      let PropNE : Finset (Finset (Fin m0)) :=
        Finset.univ.filter fun B => B.Nonempty ∧ B ≠ Finset.univ
      let heavySets : (Fin m0 → Fin n × Fin n) → Finset (Finset (Fin m0)) := fun f =>
        PropNE.filter fun B => 1 ≤ preExtS 𝒢 wt B (fun i => f i.1)
      let 𝒢_A : Finset (Fin m0 → Fin n × Fin n) := 𝒢.filter fun f => heavySets f = ∅
      let Bmax : (Fin m0 → Fin n × Fin n) → Finset (Fin m0) := fun f =>
        if h : (heavySets f).Nonempty then
          Classical.choose (Finset.exists_max_image (heavySets f) Finset.card h)
        else ∅
      have hBmaxSpec : ∀ f, (h : (heavySets f).Nonempty) →
          Bmax f ∈ heavySets f ∧ ∀ B ∈ heavySets f, B.card ≤ (Bmax f).card := fun f h => by
        dsimp only [Bmax]; rw [dif_pos h]
        exact Classical.choose_spec (Finset.exists_max_image (heavySets f) Finset.card h)
      let 𝒢_B : Finset (Fin m0) → Finset (Fin m0 → Fin n × Fin n) := fun B =>
        𝒢.filter fun f => (heavySets f).Nonempty ∧ Bmax f = B
      -- Step 1: Packing bound on `𝒢_A` + `m0 * n²` fiber calls at `m0 - 1` (`= m' + 1`)!
      let K_A : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → Finset (Fin m0 → Fin n × Fin n) :=
        fun ω => maximalDisjointPacking (preExtRealized 𝒢_A isPl (ω ⟨k, Nat.lt_succ_of_le hk⟩))
          (fun f => Finset.univ.image f)
          (fun f _ => ⟨f ⟨0, by omega⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩)
      have hPackA : μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧ 4 * (s : ℝ) + 4 * Ψ ≤ ((K_A ω).card : ℝ)) ≤
          C_pair_cap * (1 / 4 : ℝ) ^ s :=
        preExt_single_packing_tail hn M_dir RB2 rStop hk hs p_step h_lo
          hQPos hColNN hM40 hSiteMaxNN hp0 hh0 hhMax hGoodStep hCPair
          hmPos hmCap 𝒢_A isPl (fun f hf => hInj f (Finset.mem_filter.mp hf).1)
          wt hwt0 (fun f hf => hwtPl f (Finset.mem_filter.mp hf).1)
          (fun f hf => hwtOp f (Finset.mem_filter.mp hf).1)
          K_A (fun ω => maximalDisjointPacking_subset _ _ _)
          (fun ω => maximalDisjointPacking_pairwiseDisjoint _ _ _)
          (by linarith) (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Finset.prod_nonneg fun i _ => hwt0 i _)) hSumTot)
      -- For each `(b₀, x₀) : Fin m0 × (Fin n × Fin n)`, define the `(m' + 1)`-vertex fiber `𝒢_fib`:
      let embDel (b₀ : Fin m0) : Fin (m' + 1) ↪ Fin m0 := Fin.succAboveEmb b₀
      let 𝒢_fib (b₀ : Fin m0) (x₀ : Fin n × Fin n) : Finset (Fin (m' + 1) → Fin n × Fin n) :=
        (𝒢_A.filter fun f => f b₀ = x₀).image (fun f => f ∘ embDel b₀)
      have hFibInjMap : ∀ (b₀ : Fin m0) (x₀ : Fin n × Fin n),
          Set.InjOn (fun f : Fin m0 → Fin n × Fin n => f ∘ embDel b₀)
            ((𝒢_A.filter fun f => f b₀ = x₀) : Set (Fin m0 → Fin n × Fin n)) := by
        intro b₀ x₀ f₁ hf₁ f₂ hf₂ hEq
        funext i
        by_cases hi : i = b₀
        · subst hi; exact (Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          exact congrFun hEq j
      have hFibRealCard : ∀ (b₀ : Fin m0) (x₀ : Fin n × Fin n) (st : FullProcessState n (PaperBand1LineIdx n p.R0)),
          ((preExtRealized 𝒢_A isPl st).filter fun f => f b₀ = x₀).card ≤
            (preExtRealized (𝒢_fib b₀ x₀) (isPl ∘ embDel b₀) st).card := by
        intro b₀ x₀ st
        have hSubImg : ((preExtRealized 𝒢_A isPl st).filter fun f => f b₀ = x₀).image (fun f => f ∘ embDel b₀) ⊆
            preExtRealized (𝒢_fib b₀ x₀) (isPl ∘ embDel b₀) st := by
          intro g hg
          rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
          rcases Finset.mem_filter.mp hf with ⟨hfR, hfb⟩
          rcases Finset.mem_filter.mp hfR with ⟨hfA, hPl, hOp⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hfA, hfb⟩),
            fun j hj => hPl _ hj, fun j hj => hOp _ hj⟩
        have hInjOn : Set.InjOn (fun f : Fin m0 → Fin n × Fin n => f ∘ embDel b₀)
            (((preExtRealized 𝒢_A isPl st).filter fun f => f b₀ = x₀) : Set _) :=
          (hFibInjMap b₀ x₀).mono (fun f hf =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1, (Finset.mem_filter.mp hf).2⟩)
        rw [← Finset.card_image_of_injOn hInjOn]
        exact Finset.card_le_card hSubImg
      have hFibPsiLe1 : ∀ (b₀ : Fin m0) (x₀ : Fin n × Fin n),
          preExtPsi (𝒢_fib b₀ x₀) (fun j => wt (embDel b₀ j)) ≤ 1 := by
        intro b₀ x₀
        rw [preExtPsi_le_iff (by omega : 0 < m' + 1) _ _ le_rfl]
        intro B' hB' ψ'
        set F' := (𝒢_fib b₀ x₀).filter fun g => ∀ i : {i : Fin (m' + 1) // i ∈ B'}, g i.1 = ψ' i
        by_cases hEmp : F' = ∅
        · unfold preExtS; change ∑ g ∈ F', _ ≤ 1; rw [hEmp, Finset.sum_empty]; norm_num
        · obtain ⟨g₀, hg₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hg₀).1 with ⟨f₀, hf₀, rfl⟩
          have hf₀A : f₀ ∈ 𝒢_A := (Finset.mem_filter.mp hf₀).1
          have hf₀b : f₀ b₀ = x₀ := (Finset.mem_filter.mp hf₀).2
          let B : Finset (Fin m0) := insert b₀ (B'.image (embDel b₀))
          have hBNE : B.Nonempty := ⟨b₀, Finset.mem_insert_self _ _⟩
          have hBNeU : B ≠ Finset.univ := by
            intro hU
            have hCardB : B.card = B'.card + 1 := by
              rw [Finset.card_insert_of_notMem (by
                intro hIn; rcases Finset.mem_image.mp hIn with ⟨j, _, hj⟩
                exact Fin.succAbove_ne b₀ j hj), Finset.card_image_of_injective _ (embDel b₀).injective]
            have hCardU := congrArg Finset.card hU
            rw [hCardB, Finset.card_univ, Fintype.card_fin] at hCardU
            apply hB'; apply Finset.eq_univ_of_card; rw [Fintype.card_fin]; omega
          have hNotHeavy : B ∉ heavySets f₀ := by
            have hE : heavySets f₀ = ∅ := (Finset.mem_filter.mp hf₀A).2
            rw [hE]; exact Finset.notMem_empty B
          have hSLt1 : preExtS 𝒢 wt B (fun i => f₀ i.1) < 1 := by
            by_contra hGe; push Not at hGe
            exact hNotHeavy (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ B, hBNE, hBNeU⟩, hGe⟩)
          have hFibLe : preExtS (𝒢_fib b₀ x₀) (fun j => wt (embDel b₀ j)) B' ψ' ≤
              preExtS 𝒢 wt B (fun i => f₀ i.1) := by
            unfold preExtS
            let Fsrc := (𝒢_A.filter fun f => f b₀ = x₀).filter fun f =>
              ∀ j : {j : Fin (m' + 1) // j ∈ B'}, f (embDel b₀ j.1) = ψ' j
            have hEqImg : F' = Fsrc.image (fun f => f ∘ embDel b₀) := by
              ext g; simp only [F', Fsrc, 𝒢_fib, Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨f, hf, rfl⟩, hg'⟩; exact ⟨f, ⟨hf, hg'⟩, rfl⟩
              · rintro ⟨f, ⟨hf, hg'⟩, rfl⟩; exact ⟨⟨f, hf, rfl⟩, hg'⟩
            change ∑ g ∈ F', _ ≤ _
            rw [hEqImg, Finset.sum_image ((hFibInjMap b₀ x₀).mono (Finset.filter_subset _ _))]
            have hSub : Fsrc ⊆ 𝒢.filter fun f => ∀ i : {i : Fin m0 // i ∈ B}, f i.1 = f₀ i.1 := by
              intro f hf
              rcases Finset.mem_filter.mp hf with ⟨hf1, hf2⟩
              rcases Finset.mem_filter.mp hf1 with ⟨hfA, hfb⟩
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfA).1, fun i => ?_⟩
              rcases Finset.mem_insert.mp i.2 with hEq0 | hInImg
              · rw [hEq0, hfb, hf₀b]
              · rcases Finset.mem_image.mp hInImg with ⟨j, hj, hjEq⟩
                rw [← hjEq, hf2 ⟨j, hj⟩, ((Finset.mem_filter.mp hg₀).2 ⟨j, hj⟩).symm]; rfl
            refine le_trans (le_of_eq (Finset.sum_congr rfl fun f _ => ?_))
              (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => Finset.prod_nonneg fun i _ => hwt0 i _)
            have hDiffImg : ((Finset.univ : Finset (Fin (m' + 1))) \ B').image (embDel b₀) =
                (Finset.univ : Finset (Fin m0)) \ B := by
              ext i; simp only [B, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
                Finset.mem_insert, not_or]
              constructor
              · rintro ⟨j, hjNot, rfl⟩
                refine ⟨Fin.succAbove_ne b₀ j, ?_⟩
                rintro ⟨j', hj', hEq⟩
                exact hjNot ((embDel b₀).injective hEq ▸ hj')
              · rintro ⟨hiNe, hiNot⟩
                obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hiNe
                exact ⟨j, fun hj => hiNot ⟨j, hj, rfl⟩, rfl⟩
            rw [← hDiffImg, Finset.prod_image (fun _ _ _ _ h => (embDel b₀).injective h)]; rfl
          linarith
      have hFibTail : ∀ (b₀ : Fin m0) (x₀ : Fin n × Fin n),
          μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
            preExtLambda s L_max (m' + 1) <
              ((preExtRealized (𝒢_fib b₀ x₀) (isPl ∘ embDel b₀) (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)) ≤
          C_pair_cap * (preExtCallCount n L_max (m' + 1) : ℝ) * (1 / 4 : ℝ) ^ s := by
        intro b₀ x₀
        have hIH := ih (m' + 1) (by omega) (by omega) (by omega)
          (𝒢_fib b₀ x₀) (isPl ∘ embDel b₀) (fun j => wt (embDel b₀ j))
          (fun g hg => by
            rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
            exact (hInj f (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1).comp (embDel b₀).injective)
          (fun j z => hwt0 _ z) (fun j z => hwtLe _ z)
          (fun g hg j hj => by
            rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
            exact hwtPl f (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1 (embDel b₀ j) hj)
          (fun g hg j hj => by
            rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
            exact hwtOp f (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1 (embDel b₀ j) hj)
        refine le_trans (μ.probOf_mono fun ω ⟨h1, h2⟩ => ⟨h1, ?_⟩) hIH
        have h1Le := one_le_preExtPsi (𝒢_fib b₀ x₀) (fun j => wt (embDel b₀ j))
        have hLe1 := hFibPsiLe1 b₀ x₀
        have hEq1 : preExtPsi (𝒢_fib b₀ x₀) (fun j => wt (embDel b₀ j)) = 1 := le_antisymm hLe1 h1Le
        rw [hEq1, mul_one]; exact h2
      -- Step 2: Dyadic buckets for every `B ∈ PropNE` (`1 ≤ B.card < m0`) and `ℓ : Fin L_max`!
      let eB (B : Finset (Fin m0)) : Fin B.card ≃ {i : Fin m0 // i ∈ B} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
      let eC (B : Finset (Fin m0)) : Fin (m0 - B.card) ≃ {i : Fin m0 // i ∈ (Finset.univ : Finset (Fin m0)) \ B} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ B),
          Finset.card_univ, Fintype.card_fin])).symm
      let projB (B : Finset (Fin m0)) (f : Fin m0 → Fin n × Fin n) : Fin B.card → Fin n × Fin n :=
        fun j => f (eB B j).1
      let projC (B : Finset (Fin m0)) (f : Fin m0 → Fin n × Fin n) : Fin (m0 - B.card) → Fin n × Fin n :=
        fun j => f (eC B j).1
      let P_buck (B : Finset (Fin m0)) (ℓ : Fin L_max) : Finset (Fin B.card → Fin n × Fin n) :=
        ((𝒢_B B).image (projB B)).filter fun ψ =>
          (2 : ℝ) ^ ℓ.1 ≤ preExtS 𝒢 wt B (fun i => ψ ((eB B).symm i)) ∧
          preExtS 𝒢 wt B (fun i => ψ ((eB B).symm i)) < (2 : ℝ) ^ (ℓ.1 + 1)
      let 𝒢_buckFib (B : Finset (Fin m0)) (ℓ : Fin L_max) (ψ : Fin B.card → Fin n × Fin n) :
          Finset (Fin (m0 - B.card) → Fin n × Fin n) :=
        if ψ ∈ P_buck B ℓ then
          ((𝒢_B B).filter fun f => projB B f = ψ).image (projC B)
        else ∅
      -- Bound `preExtPsi` on every bucket projection `P_buck B ℓ` (when nonempty) and bucket fiber `𝒢_buckFib B ℓ ψ`!
      have hProjPsiLe : ∀ (B : Finset (Fin m0)), B ∈ PropNE → ∀ ℓ : Fin L_max,
          (P_buck B ℓ).Nonempty →
          preExtPsi (P_buck B ℓ) (fun j => wt (eB B j).1) ≤ Ψ / (2 : ℝ) ^ ℓ.1 := by
        intro B hB ℓ ⟨ψ₀, hψ₀⟩
        have hBPos : 0 < B.card := Finset.card_pos.mpr (Finset.mem_filter.mp hB).2.1
        have hBNeU : B ≠ Finset.univ := (Finset.mem_filter.mp hB).2.2
        have h2lLePsi : (2 : ℝ) ^ ℓ.1 ≤ Ψ :=
          le_trans (Finset.mem_filter.mp hψ₀).2.1 (preExtS_le_preExtPsi hmPos 𝒢 wt B hBNeU _)
        have h2lPos : (0 : ℝ) < (2 : ℝ) ^ ℓ.1 := by positivity
        rw [preExtPsi_le_iff hBPos _ _ ((one_le_div h2lPos).mpr h2lLePsi)]
        intro A' hA' ψ'
        rw [le_div_iff₀ h2lPos]
        let A : Finset (Fin m0) := A'.image (fun j => (eB B j).1)
        have hASubB : A ⊆ B := fun i hi => by
          rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩; exact (eB B j).2
        have hANeU : A ≠ Finset.univ := fun hU => hBNeU (Finset.eq_univ_iff_forall.mpr fun i => hASubB (hU ▸ Finset.mem_univ i))
        let ψA : {i : Fin m0 // i ∈ A} → Fin n × Fin n := fun i =>
          ψ' ⟨(eB B).symm ⟨i.1, hASubB i.2⟩, by
            rcases Finset.mem_image.mp i.2 with ⟨j, hj, hjEq⟩
            have hSubEq : (⟨i.1, hASubB i.2⟩ : {x // x ∈ B}) = eB B j := Subtype.ext hjEq.symm
            rw [hSubEq, Equiv.symm_apply_apply]; exact hj⟩
        have hMulLe : preExtS (P_buck B ℓ) (fun j => wt (eB B j).1) A' ψ' * (2 : ℝ) ^ ℓ.1 ≤
            preExtS 𝒢 wt A ψA := by
          unfold preExtS
          rw [Finset.sum_mul]
          set P_sub := (P_buck B ℓ).filter fun ψ => ∀ j : {j : Fin B.card // j ∈ A'}, ψ j.1 = ψ' j
          have hStep1 : (∑ ψ ∈ P_sub, (∏ j ∈ Finset.univ \ A', wt (eB B j).1 (ψ j)) * (2 : ℝ) ^ ℓ.1) ≤
              ∑ ψ ∈ P_sub, (∏ j ∈ Finset.univ \ A', wt (eB B j).1 (ψ j)) *
                preExtS 𝒢 wt B (fun i => ψ ((eB B).symm i)) := by
            refine Finset.sum_le_sum fun ψ hψ => mul_le_mul_of_nonneg_left
              (Finset.mem_filter.mp (Finset.mem_filter.mp hψ).1).2.1
              (Finset.prod_nonneg fun j _ => hwt0 _ _)
          have hStep2 : (∑ ψ ∈ P_sub, (∏ j ∈ Finset.univ \ A', wt (eB B j).1 (ψ j)) *
                preExtS 𝒢 wt B (fun i => ψ ((eB B).symm i))) =
              ∑ ψ ∈ P_sub, ∑ f ∈ 𝒢.filter (fun f => projB B f = ψ),
                ∏ i ∈ Finset.univ \ A, wt i (f i) := by
            refine Finset.sum_congr rfl fun ψ _ => ?_
            unfold preExtS; rw [Finset.mul_sum]
            have hFiltEq : 𝒢.filter (fun f => ∀ i : {i : Fin m0 // i ∈ B}, f i.1 = ψ ((eB B).symm i)) =
                𝒢.filter (fun f => projB B f = ψ) := by
              ext f; simp only [Finset.mem_filter, projB]; refine and_congr_right fun _ => ?_
              constructor
              · intro h; funext j; simpa using h (eB B j)
              · intro h i; rw [← h]; simp
            rw [hFiltEq]
            refine Finset.sum_congr rfl fun f hf => ?_
            have hpf : projB B f = ψ := (Finset.mem_filter.mp hf).2
            have hBAEq : (Finset.univ \ A').image (fun j => (eB B j).1) = B \ A := by
              ext i; simp only [A, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨j, hjNot, rfl⟩
                refine ⟨(eB B j).2, ?_⟩
                rintro ⟨j', hj', hEq⟩
                have hSub : eB B j' = eB B j := Subtype.ext hEq
                exact hjNot ((eB B).injective hSub ▸ hj')
              · rintro ⟨hiB, hiNot⟩
                refine ⟨(eB B).symm ⟨i, hiB⟩, fun hIn => hiNot ⟨_, hIn, by simp⟩, by simp⟩
            have hProd1 : (∏ j ∈ Finset.univ \ A', wt (eB B j).1 (ψ j)) =
                ∏ i ∈ B \ A, wt i (f i) := by
              rw [← hBAEq, Finset.prod_image (fun j₁ _ j₂ _ h => (eB B).injective (Subtype.ext h))]
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [← hpf]
            have hDisjBA : Disjoint (B \ A) (Finset.univ \ B) := by
              rw [Finset.disjoint_left]; intro i h1 h2
              exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
            have hUnBA : (B \ A) ∪ (Finset.univ \ B) = Finset.univ \ A := by
              ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
              by_cases hiB : i ∈ B
              · simp [hiB]
              · have hiA : i ∉ A := fun h => hiB (hASubB h)
                simp [hiB, hiA]
            rw [hProd1, ← Finset.prod_union hDisjBA, hUnBA]
          have hDisjFib : (P_sub : Set _).PairwiseDisjoint (fun ψ => 𝒢.filter fun f => projB B f = ψ) := by
            intro ψ₁ _ ψ₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro f h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          have hSubG : P_sub.biUnion (fun ψ => 𝒢.filter fun f => projB B f = ψ) ⊆
              𝒢.filter fun f => ∀ i : {i : Fin m0 // i ∈ A}, f i.1 = ψA i := by
            intro f hf
            rcases Finset.mem_biUnion.mp hf with ⟨ψ, hψ, hfψ⟩
            refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfψ).1, fun i => ?_⟩
            have hpf : projB B f = ψ := (Finset.mem_filter.mp hfψ).2
            have hψA := (Finset.mem_filter.mp hψ).2
            dsimp only [ψA]
            rw [← hψA ⟨(eB B).symm ⟨i.1, hASubB i.2⟩, by
              rcases Finset.mem_image.mp i.2 with ⟨j, hj, hjEq⟩
              have hSubEq : (⟨i.1, hASubB i.2⟩ : {x // x ∈ B}) = eB B j := Subtype.ext hjEq.symm
              rw [hSubEq, Equiv.symm_apply_apply]; exact hj⟩]
            rw [← hpf]; simp [projB]
          calc _ ≤ _ := hStep1
            _ = ∑ f ∈ P_sub.biUnion (fun ψ => 𝒢.filter fun f => projB B f = ψ),
                  ∏ i ∈ Finset.univ \ A, wt i (f i) := by rw [hStep2, ← Finset.sum_biUnion hDisjFib]
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSubG fun _ _ _ => Finset.prod_nonneg fun i _ => hwt0 i _
        exact le_trans hMulLe (preExtS_le_preExtPsi hmPos 𝒢 wt A hANeU ψA)
      have hBuckFibPsiLe : ∀ (B : Finset (Fin m0)), B ∈ PropNE → ∀ ℓ : Fin L_max,
          ∀ ψ : Fin B.card → Fin n × Fin n,
          preExtPsi (𝒢_buckFib B ℓ ψ) (fun j => wt (eC B j).1) ≤ (2 : ℝ) ^ (ℓ.1 + 1) := by
        intro B hB ℓ ψ
        have hBCardLt : B.card < m0 := by
          have h1 : B.card ≤ m0 := le_trans (Finset.card_le_univ B) (by rw [Fintype.card_fin])
          have h2 : B.card ≠ m0 := fun h => (Finset.mem_filter.mp hB).2.2
            (Finset.eq_univ_of_card B (by rw [Fintype.card_fin]; exact h))
          omega
        have h2Ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ.1 + 1) := one_le_pow₀ (by norm_num)
        rw [preExtPsi_le_iff (by omega : 0 < m0 - B.card) _ _ h2Ge1]
        intro B' hB' ψ'
        by_cases hInP : ψ ∈ P_buck B ℓ
        · set F' := (𝒢_buckFib B ℓ ψ).filter fun g => ∀ j : {j : Fin (m0 - B.card) // j ∈ B'}, g j.1 = ψ' j
          by_cases hEmp : F' = ∅
          · unfold preExtS; change ∑ g ∈ F', _ ≤ _; rw [hEmp, Finset.sum_empty]; positivity
          · obtain ⟨g₀, hg₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
            have hg₀M : g₀ ∈ ((𝒢_B B).filter fun f => projB B f = ψ).image (projC B) := by
              have := (Finset.mem_filter.mp hg₀).1; dsimp only [𝒢_buckFib] at this; rwa [if_pos hInP] at this
            rcases Finset.mem_image.mp hg₀M with ⟨f₀, hf₀, rfl⟩
            have hInjC : Set.InjOn (projC B) (((𝒢_B B).filter fun f => projB B f = ψ) : Set _) := by
              intro f₁ hf₁ f₂ hf₂ hEq
              have hp1 := (Finset.mem_filter.mp hf₁).2
              have hp2 := (Finset.mem_filter.mp hf₂).2
              funext i
              by_cases hi : i ∈ B
              · have h1 := congrFun hp1 ((eB B).symm ⟨i, hi⟩)
                have h2 := congrFun hp2 ((eB B).symm ⟨i, hi⟩)
                simp only [projB, Equiv.apply_symm_apply] at h1 h2
                exact h1.trans h2.symm
              · have h1 := congrFun hEq ((eC B).symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
                simpa only [projC, Equiv.apply_symm_apply] using h1
            let B_big : Finset (Fin m0) := B ∪ B'.image (fun j => (eC B j).1)
            have hFibLeBig : preExtS (𝒢_buckFib B ℓ ψ) (fun j => wt (eC B j).1) B' ψ' ≤
                preExtS 𝒢 wt B_big (fun i => f₀ i.1) := by
              unfold preExtS
              let Fsrc := ((𝒢_B B).filter fun f => projB B f = ψ).filter fun f =>
                ∀ j : {j : Fin (m0 - B.card) // j ∈ B'}, f (eC B j.1).1 = ψ' j
              have hEqImg : F' = Fsrc.image (projC B) := by
                ext g; simp only [F', Fsrc, 𝒢_buckFib, if_pos hInP, Finset.mem_filter, Finset.mem_image]
                constructor
                · rintro ⟨⟨f, hf, rfl⟩, hg'⟩; exact ⟨f, ⟨hf, hg'⟩, rfl⟩
                · rintro ⟨f, ⟨hf, hg'⟩, rfl⟩; exact ⟨⟨f, hf, rfl⟩, hg'⟩
              change ∑ g ∈ F', _ ≤ _
              rw [hEqImg, Finset.sum_image (hInjC.mono (Finset.filter_subset _ _))]
              have hSub : Fsrc ⊆ 𝒢.filter fun f => ∀ i : {i : Fin m0 // i ∈ B_big}, f i.1 = f₀ i.1 := by
                intro f hf
                rcases Finset.mem_filter.mp hf with ⟨hf1, hf2⟩
                rcases Finset.mem_filter.mp hf1 with ⟨hfB, hfp⟩
                refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfB).1, fun i => ?_⟩
                rcases Finset.mem_union.mp i.2 with hiB | hiImg
                · have h1 := congrFun hfp ((eB B).symm ⟨i.1, hiB⟩)
                  have h2 := congrFun (Finset.mem_filter.mp hf₀).2 ((eB B).symm ⟨i.1, hiB⟩)
                  simp only [projB, Equiv.apply_symm_apply] at h1 h2; exact h1.trans h2.symm
                · rcases Finset.mem_image.mp hiImg with ⟨j, hj, hjEq⟩
                  rw [← hjEq, hf2 ⟨j, hj⟩, ((Finset.mem_filter.mp hg₀).2 ⟨j, hj⟩).symm]
              refine le_trans (le_of_eq (Finset.sum_congr rfl fun f _ => ?_))
                (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => Finset.prod_nonneg fun i _ => hwt0 i _)
              have hDiffEq : ((Finset.univ : Finset (Fin (m0 - B.card))) \ B').image (fun j => (eC B j).1) =
                  Finset.univ \ B_big := by
                ext i; simp only [B_big, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
                  Finset.mem_union, not_or]
                constructor
                · rintro ⟨j, hjNot, rfl⟩
                  refine ⟨(Finset.mem_sdiff.mp (eC B j).2).2, ?_⟩
                  rintro ⟨j', hj', hEq⟩
                  exact hjNot ((eC B).injective (Subtype.ext hEq) ▸ hj')
                · rintro ⟨hiNotB, hiNotImg⟩
                  refine ⟨(eC B).symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiNotB⟩⟩,
                    fun hIn => hiNotImg ⟨_, hIn, by simp⟩, by simp⟩
              rw [← hDiffEq, Finset.prod_image (fun j₁ _ j₂ _ h => (eC B).injective (Subtype.ext h))]
            by_cases hB'Emp : B' = ∅
            · have hBigEq : B_big = B := by dsimp only [B_big]; rw [hB'Emp]; simp
              have hEqPsi : preExtS 𝒢 wt B_big (fun i => f₀ i.1) =
                  preExtS 𝒢 wt B (fun i => ψ ((eB B).symm i)) := by
                have hGen : ∀ (S : Finset (Fin m0)), B = S →
                    preExtS 𝒢 wt S (fun i => f₀ i.1) = preExtS 𝒢 wt B (fun i => ψ ((eB B).symm i)) := by
                  rintro S rfl
                  unfold preExtS
                  congr 1; ext f; simp only [Finset.mem_filter]
                  refine and_congr_right fun _ => forall_congr' fun i => ?_
                  have h2 := congrFun (Finset.mem_filter.mp hf₀).2 ((eB B).symm i)
                  simp only [projB, Equiv.apply_symm_apply] at h2; rw [h2]
                exact hGen B_big hBigEq.symm
              exact le_trans hFibLeBig (hEqPsi ▸ (Finset.mem_filter.mp hInP).2.2.le)
            · -- `B'` nonempty proper -> `B.card < B_big.card < m0`, so maximality of `Bmax f₀ = B` gives `S̃ < 1`!
              have hB'NE : B'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB'Emp
              have hDisjBig : Disjoint B (B'.image fun j => (eC B j).1) := by
                rw [Finset.disjoint_left]; intro i hiB hiImg
                rcases Finset.mem_image.mp hiImg with ⟨j, _, rfl⟩
                exact (Finset.mem_sdiff.mp (eC B j).2).2 hiB
              have hCardBig : B_big.card = B.card + B'.card := by
                dsimp only [B_big]
                rw [Finset.card_union_of_disjoint hDisjBig,
                    Finset.card_image_of_injective _ (fun j₁ j₂ h => (eC B).injective (Subtype.ext h))]
              have hCardB'Lt : B'.card < m0 - B.card := by
                have h1 : B'.card ≤ m0 - B.card := le_trans (Finset.card_le_univ B') (by rw [Fintype.card_fin])
                have h2 : B'.card ≠ m0 - B.card := fun h => hB' (Finset.eq_univ_of_card B' (by rw [Fintype.card_fin]; exact h))
                omega
              have hBigNeU : B_big ≠ Finset.univ := fun h => by
                have hC := congrArg Finset.card h; rw [hCardBig, Finset.card_univ, Fintype.card_fin] at hC; omega
              have hBigNE : B_big.Nonempty := (Finset.mem_filter.mp hB).2.1.mono Finset.subset_union_left
              have hF0B := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
              have hNotHeavy : B_big ∉ heavySets f₀ := fun hH => by
                have hMax := (hBmaxSpec f₀ hF0B.1).2 B_big hH
                rw [hF0B.2, hCardBig] at hMax
                have := Finset.card_pos.mpr hB'NE; omega
              have hSLt1 : preExtS 𝒢 wt B_big (fun i => f₀ i.1) < 1 := by
                by_contra hGe; push Not at hGe
                exact hNotHeavy (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBigNE, hBigNeU⟩, hGe⟩)
              linarith
        · unfold preExtS 𝒢_buckFib; rw [if_neg hInP]; simp
      -- Combine ALL bad events (1 packing + `m0 * n²` fibers + `∑_{B ∈ PropNE} ∑_{ℓ} (1 proj + n^{2|B|} fibers)`)!
      let BadPack (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) : Prop :=
        k ≤ prefixStop rStop ω ∧ 4 * (s : ℝ) + 4 * Ψ ≤ ((K_A ω).card : ℝ)
      let BadFibA (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) : Prop :=
        ∃ bx : Fin m0 × (Fin n × Fin n),
          k ≤ prefixStop rStop ω ∧
          preExtLambda s L_max (m' + 1) <
            ((preExtRealized (𝒢_fib bx.1 bx.2) (isPl ∘ embDel bx.1) (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)
      let BadProj (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) : Prop :=
        ∃ B : {B : Finset (Fin m0) // B ∈ PropNE}, ∃ ℓ : Fin L_max,
          k ≤ prefixStop rStop ω ∧
          preExtLambda s L_max B.1.card * (Ψ / (2 : ℝ) ^ ℓ.1) <
            ((preExtRealized (P_buck B.1 ℓ) (fun j => isPl (eB B.1 j).1) (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)
      let BadBuckFib (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) : Prop :=
        ∃ B : {B : Finset (Fin m0) // B ∈ PropNE}, ∃ ℓ : Fin L_max, ∃ ψ : Fin B.1.card → Fin n × Fin n,
          k ≤ prefixStop rStop ω ∧
          preExtLambda s L_max (m0 - B.1.card) * (2 : ℝ) ^ (ℓ.1 + 1) <
            ((preExtRealized (𝒢_buckFib B.1 ℓ ψ) (fun j => isPl (eC B.1 j).1) (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)
      -- Deterministic cover: if NONE of the 4 bad events holds and `k ≤ prefixStop rStop ω`,
      -- then `|preExtRealized 𝒢 isPl st| ≤ preExtLambda s L_max m0 * Ψ`!
      have hDetCover : ∀ ω, k ≤ prefixStop rStop ω →
          ¬ BadPack ω → ¬ BadFibA ω → ¬ BadProj ω → ¬ BadBuckFib ω →
          ((preExtRealized 𝒢 isPl (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ) ≤
            preExtLambda s L_max m0 * Ψ := by
        intro ω hkI hNP hNFA hNPr hNBF
        set st := ω ⟨k, Nat.lt_succ_of_le hk⟩
        have hRealSub : preExtRealized 𝒢 isPl st ⊆
            preExtRealized 𝒢_A isPl st ∪ PropNE.biUnion (fun B => preExtRealized (𝒢_B B) isPl st) := by
          intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfG, hfP, hfO⟩
          by_cases hH : heavySets f = ∅
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hfG, hH⟩, hfP, hfO⟩)
          · have hHNE : (heavySets f).Nonempty := Finset.nonempty_iff_ne_empty.mpr hH
            have hBM := (hBmaxSpec f hHNE).1
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Bmax f, (Finset.mem_filter.mp hBM).1,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hfG, hHNE, rfl⟩, hfP, hfO⟩⟩)
        -- Part A: `|preExtRealized 𝒢_A isPl st| ≤ m0^2 * (8 * s) * Λ(m' + 1) * Ψ`!
        have hPartA : ((preExtRealized 𝒢_A isPl st).card : ℝ) ≤
            ((m0 : ℝ) ^ 2 * (8 * (s : ℝ)) * preExtLambda s L_max (m' + 1)) * Ψ := by
          let U_hit : Finset (Fin n × Fin n) := (K_A ω).biUnion (fun f => Finset.univ.image f)
          have hSubA : preExtRealized 𝒢_A isPl st ⊆
              ((Finset.univ : Finset (Fin m0)) ×ˢ U_hit).biUnion
                (fun bx => (preExtRealized 𝒢_A isPl st).filter fun f => f bx.1 = bx.2) := by
            intro f hf
            obtain ⟨z, hzU, hzF⟩ := maximalDisjointPacking_hits
              (preExtRealized 𝒢_A isPl st) (fun f => Finset.univ.image f)
              (fun f _ => ⟨f ⟨0, by omega⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩) hf
            rcases Finset.mem_image.mp hzF with ⟨b₀, _, rfl⟩
            exact Finset.mem_biUnion.mpr ⟨(b₀, f b₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hzU⟩,
              Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
          have hUCard : U_hit.card ≤ m0 * (K_A ω).card :=
            card_biUnion_supp_le (K_A ω) (fun f => Finset.univ.image f) m0
              (fun _ _ => le_trans Finset.card_image_le (by simp))
          have hKACard : ((K_A ω).card : ℝ) ≤ 8 * (s : ℝ) * Ψ := by
            have hLt : ((K_A ω).card : ℝ) < 4 * (s : ℝ) + 4 * Ψ := by
              by_contra hGe; push Not at hGe; exact hNP ⟨hkI, hGe⟩
            have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
            nlinarith
          have hCardLe : ((preExtRealized 𝒢_A isPl st).card : ℝ) ≤
              ∑ bx ∈ (Finset.univ : Finset (Fin m0)) ×ˢ U_hit,
                (((preExtRealized 𝒢_A isPl st).filter fun f => f bx.1 = bx.2).card : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card hSubA) Finset.card_biUnion_le
          have hEachLe : ∀ bx ∈ (Finset.univ : Finset (Fin m0)) ×ˢ U_hit,
              (((preExtRealized 𝒢_A isPl st).filter fun f => f bx.1 = bx.2).card : ℝ) ≤
              preExtLambda s L_max (m' + 1) := fun bx _ => by
            have h1 : (((preExtRealized 𝒢_A isPl st).filter fun f => f bx.1 = bx.2).card : ℝ) ≤
                ((preExtRealized (𝒢_fib bx.1 bx.2) (isPl ∘ embDel bx.1) st).card : ℝ) := by
              exact_mod_cast hFibRealCard bx.1 bx.2 st
            have h2 : ((preExtRealized (𝒢_fib bx.1 bx.2) (isPl ∘ embDel bx.1) st).card : ℝ) ≤
                preExtLambda s L_max (m' + 1) := by
              by_contra hGt; push Not at hGt; exact hNFA ⟨bx, hkI, hGt⟩
            exact le_trans h1 h2
          calc ((preExtRealized 𝒢_A isPl st).card : ℝ)
              ≤ ∑ _bx ∈ (Finset.univ : Finset (Fin m0)) ×ˢ U_hit, preExtLambda s L_max (m' + 1) :=
                le_trans hCardLe (Finset.sum_le_sum hEachLe)
            _ = ((m0 * U_hit.card : ℕ) : ℝ) * preExtLambda s L_max (m' + 1) := by
                rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ ((m0 : ℝ) * ((m0 : ℝ) * (8 * (s : ℝ) * Ψ))) * preExtLambda s L_max (m' + 1) := by
                apply mul_le_mul_of_nonneg_right _ (le_trans zero_le_one (preExtLambda_ge_one hs hL _))
                rw [Nat.cast_mul]
                have hUR : (U_hit.card : ℝ) ≤ (m0 : ℝ) * ((K_A ω).card : ℝ) := by exact_mod_cast hUCard
                have hm0NN : (0 : ℝ) ≤ (m0 : ℝ) := Nat.cast_nonneg _
                exact mul_le_mul_of_nonneg_left
                  (le_trans hUR (mul_le_mul_of_nonneg_left hKACard hm0NN)) hm0NN
            _ = ((m0 : ℝ) ^ 2 * (8 * (s : ℝ)) * preExtLambda s L_max (m' + 1)) * Ψ := by ring
        -- Part B: `∑_{B ∈ PropNE} |preExtRealized (𝒢_B B) isPl st| ≤ 2^m0 * L_max * 2 * Λ(m' + 1)^2 * Ψ`!
        have hPartB : (∑ B ∈ PropNE, ((preExtRealized (𝒢_B B) isPl st).card : ℝ)) ≤
            ((2 : ℝ) ^ m0 * (L_max : ℝ) * 2 * preExtLambda s L_max (m' + 1) * preExtLambda s L_max (m' + 1)) * Ψ := by
          have hPerB : ∀ B ∈ PropNE, ((preExtRealized (𝒢_B B) isPl st).card : ℝ) ≤
              (L_max : ℝ) * 2 * preExtLambda s L_max (m' + 1) * preExtLambda s L_max (m' + 1) * Ψ := by
            intro B hB
            have hBPos : 0 < B.card := Finset.card_pos.mpr (Finset.mem_filter.mp hB).2.1
            have hBLt : B.card < m0 := by
              have h1 : B.card ≤ m0 := le_trans (Finset.card_le_univ B) (by rw [Fintype.card_fin])
              have h2 : B.card ≠ m0 := fun h => (Finset.mem_filter.mp hB).2.2
                (Finset.eq_univ_of_card B (by rw [Fintype.card_fin]; exact h))
              omega
            have hSubBuck : preExtRealized (𝒢_B B) isPl st ⊆
                (Finset.univ : Finset (Fin L_max)).biUnion fun ℓ =>
                  (preExtRealized (P_buck B ℓ) (fun j => isPl (eB B j).1) st).biUnion fun ψ =>
                    (preExtRealized (𝒢_B B) isPl st).filter fun f => projB B f = ψ := by
              intro f hf
              rcases Finset.mem_filter.mp hf with ⟨hfGB, hfP, hfO⟩
              rcases Finset.mem_filter.mp hfGB with ⟨hfG, hHNE, hBM⟩
              have h1LeS : 1 ≤ preExtS 𝒢 wt B (fun i => f i.1) := by
                have := (hBmaxSpec f hHNE).1; rw [hBM] at this; exact (Finset.mem_filter.mp this).2
              have hSLt2L : preExtS 𝒢 wt B (fun i => f i.1) < (2 : ℝ) ^ L_max := by
                have hPow1 := preExtS_le_pow_bound 𝒢 wt hW1 hwt0 hwtLe B (fun i => f i.1)
                have hBase1 : (1 : ℝ) ≤ W_site * ((n : ℝ) ^ 2) := by
                  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
                  nlinarith
                have hPow2 : (W_site * ((n : ℝ) ^ 2)) ^ (m0 - B.card) ≤ (W_site * ((n : ℝ) ^ 2)) ^ m_cap :=
                  pow_le_pow_right₀ hBase1 (by omega)
                exact lt_of_le_of_lt (le_trans hPow1 hPow2) hLmax
              -- Pick `ℓ = Nat.log 2 ⌊S̃⌋` (`ℓ < L_max`)!
              set sFl := Nat.floor (preExtS 𝒢 wt B (fun i => f i.1))
              have hsFl1 : 1 ≤ sFl := Nat.le_floor h1LeS
              let ℓNat := Nat.log 2 sFl
              have h2lLe : (2 : ℝ) ^ ℓNat ≤ preExtS 𝒢 wt B (fun i => f i.1) :=
                le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (by omega)) (Nat.floor_le (by linarith))
              have hSLt2l1 : preExtS 𝒢 wt B (fun i => f i.1) < (2 : ℝ) ^ (ℓNat + 1) := by
                have h1 : sFl + 1 ≤ 2 ^ (ℓNat + 1) := Nat.lt_pow_succ_log_self (by norm_num) sFl
                have h2 : preExtS 𝒢 wt B (fun i => f i.1) < (sFl : ℝ) + 1 := Nat.lt_floor_add_one _
                have h3 : (sFl : ℝ) + 1 ≤ (2 : ℝ) ^ (ℓNat + 1) := by exact_mod_cast h1
                linarith
              have hℓLt : ℓNat < L_max := by
                by_contra hGe; push Not at hGe
                have h1 : (2 : ℝ) ^ L_max ≤ (2 : ℝ) ^ ℓNat := pow_le_pow_right₀ (by norm_num) hGe
                linarith
              let ℓ : Fin L_max := ⟨ℓNat, hℓLt⟩
              refine Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ ℓ, Finset.mem_biUnion.mpr ⟨projB B f, ?_,
                Finset.mem_filter.mpr ⟨hf, rfl⟩⟩⟩
              have hEqPsi : (fun i : {i : Fin m0 // i ∈ B} => projB B f ((eB B).symm i)) = fun i => f i.1 := by
                funext i; simp [projB]
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hfGB, ?_⟩,
                fun j hj => hfP _ hj, fun j hj => hfO _ hj⟩
              rw [hEqPsi]; exact ⟨h2lLe, hSLt2l1⟩
            have hCard1 : ((preExtRealized (𝒢_B B) isPl st).card : ℝ) ≤
                ∑ ℓ : Fin L_max, ∑ ψ ∈ preExtRealized (P_buck B ℓ) (fun j => isPl (eB B j).1) st,
                  (((preExtRealized (𝒢_B B) isPl st).filter fun f => projB B f = ψ).card : ℝ) := by
              have hNat : (preExtRealized (𝒢_B B) isPl st).card ≤
                  ∑ ℓ : Fin L_max, ∑ ψ ∈ preExtRealized (P_buck B ℓ) (fun j => isPl (eB B j).1) st,
                    ((preExtRealized (𝒢_B B) isPl st).filter fun f => projB B f = ψ).card :=
                le_trans (Finset.card_le_card hSubBuck)
                  (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
              exact_mod_cast hNat
            have hEachFib : ∀ (ℓ : Fin L_max) (ψ : Fin B.card → Fin n × Fin n),
                ψ ∈ preExtRealized (P_buck B ℓ) (fun j => isPl (eB B j).1) st →
                (((preExtRealized (𝒢_B B) isPl st).filter fun f => projB B f = ψ).card : ℝ) ≤
                  preExtLambda s L_max (m0 - B.card) * (2 : ℝ) ^ (ℓ.1 + 1) := by
              intro ℓ ψ hψR
              have hψP : ψ ∈ P_buck B ℓ := (Finset.mem_filter.mp hψR).1
              have hInjC : Set.InjOn (projC B) (((preExtRealized (𝒢_B B) isPl st).filter fun f => projB B f = ψ) : Set _) := by
                intro f₁ hf₁ f₂ hf₂ hEq
                have hp1 := (Finset.mem_filter.mp hf₁).2
                have hp2 := (Finset.mem_filter.mp hf₂).2
                funext i
                by_cases hi : i ∈ B
                · have h1 := congrFun hp1 ((eB B).symm ⟨i, hi⟩)
                  have h2 := congrFun hp2 ((eB B).symm ⟨i, hi⟩)
                  simp only [projB, Equiv.apply_symm_apply] at h1 h2; exact h1.trans h2.symm
                · have h1 := congrFun hEq ((eC B).symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
                  simpa only [projC, Equiv.apply_symm_apply] using h1
              have hSubImg : ((preExtRealized (𝒢_B B) isPl st).filter fun f => projB B f = ψ).image (projC B) ⊆
                  preExtRealized (𝒢_buckFib B ℓ ψ) (fun j => isPl (eC B j).1) st := by
                intro g hg
                rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
                rcases Finset.mem_filter.mp hf with ⟨hfR, hfp⟩
                rcases Finset.mem_filter.mp hfR with ⟨hfGB, hfP, hfO⟩
                refine Finset.mem_filter.mpr ⟨?_, fun j hj => hfP _ hj, fun j hj => hfO _ hj⟩
                dsimp only [𝒢_buckFib]; rw [if_pos hψP]
                exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hfGB, hfp⟩)
              have h1 : (((preExtRealized (𝒢_B B) isPl st).filter fun f => projB B f = ψ).card : ℝ) ≤
                  ((preExtRealized (𝒢_buckFib B ℓ ψ) (fun j => isPl (eC B j).1) st).card : ℝ) := by
                exact_mod_cast (Finset.card_image_of_injOn hInjC ▸ Finset.card_le_card hSubImg)
              have h2 : ((preExtRealized (𝒢_buckFib B ℓ ψ) (fun j => isPl (eC B j).1) st).card : ℝ) ≤
                  preExtLambda s L_max (m0 - B.card) * (2 : ℝ) ^ (ℓ.1 + 1) := by
                by_contra hGt; push Not at hGt; exact hNBF ⟨⟨B, hB⟩, ℓ, ψ, hkI, hGt⟩
              exact le_trans h1 h2
            have hPerL : ∀ ℓ : Fin L_max,
                (∑ ψ ∈ preExtRealized (P_buck B ℓ) (fun j => isPl (eB B j).1) st,
                  (((preExtRealized (𝒢_B B) isPl st).filter fun f => projB B f = ψ).card : ℝ)) ≤
                2 * preExtLambda s L_max (m' + 1) * preExtLambda s L_max (m' + 1) * Ψ := by
              intro ℓ
              have hPrLe : ((preExtRealized (P_buck B ℓ) (fun j => isPl (eB B j).1) st).card : ℝ) ≤
                  preExtLambda s L_max B.card * (Ψ / (2 : ℝ) ^ ℓ.1) := by
                by_contra hGt; push Not at hGt; exact hNPr ⟨⟨B, hB⟩, ℓ, hkI, hGt⟩
              have hL1 : preExtLambda s L_max B.card ≤ preExtLambda s L_max (m' + 1) :=
                preExtLambda_mono hs hL (by omega)
              have hL2 : preExtLambda s L_max (m0 - B.card) ≤ preExtLambda s L_max (m' + 1) :=
                preExtLambda_mono hs hL (by omega)
              have hLPos1 : 0 ≤ preExtLambda s L_max B.card := le_trans zero_le_one (preExtLambda_ge_one hs hL _)
              have hLPos2 : 0 ≤ preExtLambda s L_max (m0 - B.card) := le_trans zero_le_one (preExtLambda_ge_one hs hL _)
              have hLPosM : 0 ≤ preExtLambda s L_max (m' + 1) := le_trans zero_le_one (preExtLambda_ge_one hs hL _)
              have h2Pos : (0 : ℝ) < (2 : ℝ) ^ ℓ.1 := by positivity
              calc _ ≤ ∑ _ψ ∈ preExtRealized (P_buck B ℓ) (fun j => isPl (eB B j).1) st,
                      (preExtLambda s L_max (m0 - B.card) * (2 : ℝ) ^ (ℓ.1 + 1)) :=
                    Finset.sum_le_sum fun ψ hψ => hEachFib ℓ ψ hψ
                _ = ((preExtRealized (P_buck B ℓ) (fun j => isPl (eB B j).1) st).card : ℝ) *
                      (preExtLambda s L_max (m0 - B.card) * (2 : ℝ) ^ (ℓ.1 + 1)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (preExtLambda s L_max B.card * (Ψ / (2 : ℝ) ^ ℓ.1)) *
                      (preExtLambda s L_max (m0 - B.card) * (2 : ℝ) ^ (ℓ.1 + 1)) :=
                    mul_le_mul_of_nonneg_right hPrLe (by positivity)
                _ = 2 * preExtLambda s L_max B.card * preExtLambda s L_max (m0 - B.card) * Ψ := by
                    rw [pow_succ]; field_simp [h2Pos.ne'] <;> ring
                _ ≤ 2 * preExtLambda s L_max (m' + 1) * preExtLambda s L_max (m' + 1) * Ψ := by
                    have hM := mul_le_mul hL1 hL2 hLPos2 hLPosM
                    nlinarith
            calc ((preExtRealized (𝒢_B B) isPl st).card : ℝ)
                ≤ ∑ _ℓ : Fin L_max, (2 * preExtLambda s L_max (m' + 1) * preExtLambda s L_max (m' + 1) * Ψ) :=
                  le_trans hCard1 (Finset.sum_le_sum fun ℓ _ => hPerL ℓ)
              _ = (L_max : ℝ) * 2 * preExtLambda s L_max (m' + 1) * preExtLambda s L_max (m' + 1) * Ψ := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          have hPropCard : (PropNE.card : ℝ) ≤ (2 : ℝ) ^ m0 := by
            have h1 : PropNE.card ≤ Fintype.card (Finset (Fin m0)) := Finset.card_le_univ _
            rw [Fintype.card_finset, Fintype.card_fin] at h1; exact_mod_cast h1
          calc ∑ B ∈ PropNE, ((preExtRealized (𝒢_B B) isPl st).card : ℝ)
              ≤ ∑ _B ∈ PropNE, ((L_max : ℝ) * 2 * preExtLambda s L_max (m' + 1) * preExtLambda s L_max (m' + 1) * Ψ) :=
                Finset.sum_le_sum hPerB
            _ = (PropNE.card : ℝ) * ((L_max : ℝ) * 2 * preExtLambda s L_max (m' + 1) * preExtLambda s L_max (m' + 1) * Ψ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((2 : ℝ) ^ m0) * ((L_max : ℝ) * 2 * preExtLambda s L_max (m' + 1) * preExtLambda s L_max (m' + 1) * Ψ) :=
                mul_le_mul_of_nonneg_right hPropCard (by have := preExtLambda_ge_one hs hL (m' + 1); positivity)
            _ = ((2 : ℝ) ^ m0 * (L_max : ℝ) * 2 * preExtLambda s L_max (m' + 1) * preExtLambda s L_max (m' + 1)) * Ψ := by ring
        have hTotCard : ((preExtRealized 𝒢 isPl st).card : ℝ) ≤
            ((preExtRealized 𝒢_A isPl st).card : ℝ) +
            ∑ B ∈ PropNE, ((preExtRealized (𝒢_B B) isPl st).card : ℝ) := by
          have hNat : (preExtRealized 𝒢 isPl st).card ≤
              (preExtRealized 𝒢_A isPl st).card + ∑ B ∈ PropNE, (preExtRealized (𝒢_B B) isPl st).card :=
            le_trans (Finset.card_le_card hRealSub)
              (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
          exact_mod_cast hNat
        have hEqL : preExtLambda s L_max m0 * Ψ =
            ((m0 : ℝ) ^ 2 * (8 * (s : ℝ)) * preExtLambda s L_max (m' + 1)) * Ψ +
            ((2 : ℝ) ^ m0 * (L_max : ℝ) * 2 * preExtLambda s L_max (m' + 1) * preExtLambda s L_max (m' + 1)) * Ψ := by
          dsimp only [m0]
          rw [show preExtLambda s L_max (m' + 2) =
              (((m' + 2 : ℕ) : ℝ) ^ 2 * (8 * (s : ℝ)) +
                (2 : ℝ) ^ (m' + 2) * (L_max : ℝ) * 2 * preExtLambda s L_max (m' + 1)) *
              preExtLambda s L_max (m' + 1) from rfl]
          ring
        linarith
      -- Bound the 4 bad event probabilities via IH!
      have hProbFibA : μ.probOf BadFibA ≤
          C_pair_cap * (((m0 * n ^ 2 * preExtCallCount n L_max (m' + 1) : ℕ) : ℝ)) * (1 / 4 : ℝ) ^ s := by
        calc μ.probOf BadFibA
            ≤ ∑ bx : Fin m0 × (Fin n × Fin n),
                μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
                  preExtLambda s L_max (m' + 1) <
                    ((preExtRealized (𝒢_fib bx.1 bx.2) (isPl ∘ embDel bx.1) (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)) :=
              μ.probOf_exists_univ_le _
          _ ≤ ∑ _bx : Fin m0 × (Fin n × Fin n), C_pair_cap * (preExtCallCount n L_max (m' + 1) : ℝ) * (1 / 4 : ℝ) ^ s :=
              Finset.sum_le_sum fun bx _ => hFibTail bx.1 bx.2
          _ = C_pair_cap * (((m0 * n ^ 2 * preExtCallCount n L_max (m' + 1) : ℕ) : ℝ)) * (1 / 4 : ℝ) ^ s := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
                  Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      have hProbProj : μ.probOf BadProj ≤
          C_pair_cap * (((2 ^ m0 * L_max * preExtCallCount n L_max (m' + 1) : ℕ) : ℝ)) * (1 / 4 : ℝ) ^ s := by
        have hSubP : μ.probOf BadProj ≤
            μ.probOf (fun ω => ∃ pBL : {B : Finset (Fin m0) // B ∈ PropNE} × Fin L_max,
              k ≤ prefixStop rStop ω ∧
              preExtLambda s L_max pBL.1.1.card * (Ψ / (2 : ℝ) ^ pBL.2.1) <
                ((preExtRealized (P_buck pBL.1.1 pBL.2) (fun j => isPl (eB pBL.1.1 j).1)
                  (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)) :=
          μ.probOf_mono fun ω ⟨B, ℓ, h⟩ => ⟨(B, ℓ), h⟩
        have hEachP : ∀ (B : {B : Finset (Fin m0) // B ∈ PropNE}) (ℓ : Fin L_max),
            μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
              preExtLambda s L_max B.1.card * (Ψ / (2 : ℝ) ^ ℓ.1) <
                ((preExtRealized (P_buck B.1 ℓ) (fun j => isPl (eB B.1 j).1) (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)) ≤
            C_pair_cap * (preExtCallCount n L_max (m' + 1) : ℝ) * (1 / 4 : ℝ) ^ s := by
          intro ⟨B, hB⟩ ℓ
          have hBPos : 0 < B.card := Finset.card_pos.mpr (Finset.mem_filter.mp hB).2.1
          have hBLt : B.card < m0 := by
            have h1 : B.card ≤ m0 := le_trans (Finset.card_le_univ B) (by rw [Fintype.card_fin])
            have h2 : B.card ≠ m0 := fun h => (Finset.mem_filter.mp hB).2.2
              (Finset.eq_univ_of_card B (by rw [Fintype.card_fin]; exact h))
            omega
          by_cases hPNE : (P_buck B ℓ).Nonempty
          · have hIH := ih B.card hBLt hBPos (by omega)
              (P_buck B ℓ) (fun j => isPl (eB B j).1) (fun j => wt (eB B j).1)
              (fun ψ hψ => by
                rcases Finset.mem_image.mp (Finset.mem_filter.mp hψ).1 with ⟨f, hf, rfl⟩
                exact fun j₁ j₂ hEq => (eB B).injective (Subtype.ext (hInj f (Finset.mem_filter.mp hf).1 hEq)))
              (fun j z => hwt0 _ z) (fun j z => hwtLe _ z)
              (fun ψ hψ j hj => by
                rcases Finset.mem_image.mp (Finset.mem_filter.mp hψ).1 with ⟨f, hf, rfl⟩
                exact hwtPl f (Finset.mem_filter.mp hf).1 (eB B j).1 hj)
              (fun ψ hψ j hj => by
                rcases Finset.mem_image.mp (Finset.mem_filter.mp hψ).1 with ⟨f, hf, rfl⟩
                exact hwtOp f (Finset.mem_filter.mp hf).1 (eB B j).1 hj)
            have hPsiBd := hProjPsiLe B hB ℓ hPNE
            have hMono :
                μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
                  preExtLambda s L_max B.card * (Ψ / (2 : ℝ) ^ ℓ.1) <
                    ((preExtRealized (P_buck B ℓ) (fun j => isPl (eB B j).1) (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)) ≤
                μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
                  preExtLambda s L_max B.card * preExtPsi (P_buck B ℓ) (fun j => wt (eB B j).1) <
                    ((preExtRealized (P_buck B ℓ) (fun j => isPl (eB B j).1) (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)) :=
              μ.probOf_mono fun ω ⟨h1, h2⟩ => ⟨h1,
                lt_of_le_of_lt (mul_le_mul_of_nonneg_left hPsiBd
                  (le_trans zero_le_one (preExtLambda_ge_one hs hL _))) h2⟩
            have hCallLe : (preExtCallCount n L_max B.card : ℝ) ≤ (preExtCallCount n L_max (m' + 1) : ℝ) := by
              exact_mod_cast preExtCallCount_mono (by omega) hL (by omega : B.card ≤ m' + 1)
            exact le_trans (le_trans hMono hIH)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCallLe hCPair0) (by positivity))
          · rw [Finset.not_nonempty_iff_eq_empty] at hPNE
            have hZ : μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
                preExtLambda s L_max B.card * (Ψ / (2 : ℝ) ^ ℓ.1) <
                  ((preExtRealized (P_buck B ℓ) (fun j => isPl (eB B j).1) (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)) = 0 := by
              unfold FinProbSpace.probOf; refine Finset.sum_eq_zero fun ω _ => ?_
              have hEmp : preExtRealized (P_buck B ℓ) (fun j => isPl (eB B j).1) (ω ⟨k, Nat.lt_succ_of_le hk⟩) = ∅ := by
                unfold preExtRealized; rw [hPNE]; simp
              dsimp only
              refine if_neg fun h => ?_
              have hCard0 : ((preExtRealized (P_buck B ℓ) (fun j => isPl (eB B j).1) (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ) = 0 := by
                rw [hEmp, Finset.card_empty, Nat.cast_zero]
              have hPos : 0 < preExtLambda s L_max B.card * (Ψ / (2 : ℝ) ^ ℓ.1) := by
                have := preExtLambda_ge_one hs hL B.card; positivity
              linarith [h.2, hCard0]
            rw [hZ]; positivity
        have hPropCard : (PropNE.card : ℝ) ≤ (2 : ℝ) ^ m0 := by
          have h1 : PropNE.card ≤ Fintype.card (Finset (Fin m0)) := Finset.card_le_univ _
          rw [Fintype.card_finset, Fintype.card_fin] at h1; exact_mod_cast h1
        calc μ.probOf BadProj
            ≤ ∑ pBL : {B : Finset (Fin m0) // B ∈ PropNE} × Fin L_max,
                C_pair_cap * (preExtCallCount n L_max (m' + 1) : ℝ) * (1 / 4 : ℝ) ^ s :=
              le_trans (le_trans hSubP (μ.probOf_exists_univ_le _)) (Finset.sum_le_sum fun pBL _ => hEachP pBL.1 pBL.2)
          _ = ((PropNE.card : ℝ) * (L_max : ℝ)) * (C_pair_cap * (preExtCallCount n L_max (m' + 1) : ℝ) * (1 / 4 : ℝ) ^ s) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
                  nsmul_eq_mul]; push_cast; ring
          _ ≤ (((2 : ℝ) ^ m0) * (L_max : ℝ)) * (C_pair_cap * (preExtCallCount n L_max (m' + 1) : ℝ) * (1 / 4 : ℝ) ^ s) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPropCard (Nat.cast_nonneg _)) (by positivity)
          _ = C_pair_cap * (((2 ^ m0 * L_max * preExtCallCount n L_max (m' + 1) : ℕ) : ℝ)) * (1 / 4 : ℝ) ^ s := by
              push_cast; ring
      have hProbBuckFib : μ.probOf BadBuckFib ≤
          C_pair_cap * (((2 ^ m0 * L_max * ((n ^ 2) ^ m0 * preExtCallCount n L_max (m' + 1)) : ℕ) : ℝ)) *
            (1 / 4 : ℝ) ^ s := by
        let IdxBF := Σ B : {B : Finset (Fin m0) // B ∈ PropNE}, Fin L_max × (Fin B.1.card → Fin n × Fin n)
        have hSubBF : μ.probOf BadBuckFib ≤
            μ.probOf (fun ω => ∃ idx : IdxBF,
              k ≤ prefixStop rStop ω ∧
              preExtLambda s L_max (m0 - idx.1.1.card) * (2 : ℝ) ^ (idx.2.1.1 + 1) <
                ((preExtRealized (𝒢_buckFib idx.1.1 idx.2.1 idx.2.2) (fun j => isPl (eC idx.1.1 j).1)
                  (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)) :=
          μ.probOf_mono fun ω ⟨B, ℓ, ψ, h⟩ => ⟨⟨B, (ℓ, ψ)⟩, h⟩
        have hEachBF : ∀ idx : IdxBF,
            μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
              preExtLambda s L_max (m0 - idx.1.1.card) * (2 : ℝ) ^ (idx.2.1.1 + 1) <
                ((preExtRealized (𝒢_buckFib idx.1.1 idx.2.1 idx.2.2) (fun j => isPl (eC idx.1.1 j).1)
                  (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)) ≤
            C_pair_cap * (preExtCallCount n L_max (m' + 1) : ℝ) * (1 / 4 : ℝ) ^ s := by
          rintro ⟨⟨B, hB⟩, ℓ, ψ⟩
          have hBPos : 0 < B.card := Finset.card_pos.mpr (Finset.mem_filter.mp hB).2.1
          have hBLt : B.card < m0 := by
            have h1 : B.card ≤ m0 := le_trans (Finset.card_le_univ B) (by rw [Fintype.card_fin])
            have h2 : B.card ≠ m0 := fun h => (Finset.mem_filter.mp hB).2.2
              (Finset.eq_univ_of_card B (by rw [Fintype.card_fin]; exact h))
            omega
          have hIH := ih (m0 - B.card) (by omega) (by omega) (by omega)
            (𝒢_buckFib B ℓ ψ) (fun j => isPl (eC B j).1) (fun j => wt (eC B j).1)
            (fun g hg => by
              dsimp only [𝒢_buckFib] at hg
              split_ifs at hg with hIn
              · rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
                exact fun j₁ j₂ hEq => (eC B).injective (Subtype.ext
                  (hInj f (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1 hEq))
              · exact (Finset.notMem_empty _ hg).elim)
            (fun j z => hwt0 _ z) (fun j z => hwtLe _ z)
            (fun g hg j hj => by
              dsimp only [𝒢_buckFib] at hg
              split_ifs at hg with hIn
              · rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
                exact hwtPl f (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1 (eC B j).1 hj
              · exact (Finset.notMem_empty _ hg).elim)
            (fun g hg j hj => by
              dsimp only [𝒢_buckFib] at hg
              split_ifs at hg with hIn
              · rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
                exact hwtOp f (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1 (eC B j).1 hj
              · exact (Finset.notMem_empty _ hg).elim)
          have hPsiBd := hBuckFibPsiLe B hB ℓ ψ
          have hMono :
              μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
                preExtLambda s L_max (m0 - B.card) * (2 : ℝ) ^ (ℓ.1 + 1) <
                  ((preExtRealized (𝒢_buckFib B ℓ ψ) (fun j => isPl (eC B j).1) (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)) ≤
              μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
                preExtLambda s L_max (m0 - B.card) * preExtPsi (𝒢_buckFib B ℓ ψ) (fun j => wt (eC B j).1) <
                  ((preExtRealized (𝒢_buckFib B ℓ ψ) (fun j => isPl (eC B j).1) (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)) :=
            μ.probOf_mono fun ω ⟨h1, h2⟩ => ⟨h1,
              lt_of_le_of_lt (mul_le_mul_of_nonneg_left hPsiBd
                (le_trans zero_le_one (preExtLambda_ge_one hs hL _))) h2⟩
          have hCallLe : (preExtCallCount n L_max (m0 - B.card) : ℝ) ≤ (preExtCallCount n L_max (m' + 1) : ℝ) := by
            exact_mod_cast preExtCallCount_mono (by omega) hL (by omega : m0 - B.card ≤ m' + 1)
          exact le_trans (le_trans hMono hIH)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCallLe hCPair0) (by positivity))
        have hCardIdxBF : (Fintype.card IdxBF : ℝ) ≤ ((2 ^ m0 * L_max * (n ^ 2) ^ m0 : ℕ) : ℝ) := by
          have hNat : Fintype.card IdxBF ≤ 2 ^ m0 * L_max * (n ^ 2) ^ m0 := by
            dsimp only [IdxBF]
            rw [Fintype.card_sigma]
            calc ∑ B : {B : Finset (Fin m0) // B ∈ PropNE},
                    Fintype.card (Fin L_max × (Fin B.1.card → Fin n × Fin n))
                = ∑ B : {B : Finset (Fin m0) // B ∈ PropNE}, L_max * (n ^ 2) ^ B.1.card := by
                    refine Finset.sum_congr rfl fun B _ => ?_
                    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_prod,
                        Fintype.card_fin, Fintype.card_fin, sq]
              _ ≤ ∑ _B : {B : Finset (Fin m0) // B ∈ PropNE}, L_max * (n ^ 2) ^ m0 :=
                    Finset.sum_le_sum fun B _ => Nat.mul_le_mul_left L_max
                      (Nat.pow_le_pow_right (Nat.pow_pos hn) (le_trans (Finset.card_le_univ B.1) (by rw [Fintype.card_fin])))
              _ = PropNE.card * (L_max * (n ^ 2) ^ m0) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
              _ ≤ 2 ^ m0 * (L_max * (n ^ 2) ^ m0) :=
                    Nat.mul_le_mul_right _ (by
                      have h1 : PropNE.card ≤ Fintype.card (Finset (Fin m0)) := Finset.card_le_univ _
                      rwa [Fintype.card_finset, Fintype.card_fin] at h1)
              _ = 2 ^ m0 * L_max * (n ^ 2) ^ m0 := by ring
          exact_mod_cast hNat
        calc μ.probOf BadBuckFib
            ≤ ∑ _idx : IdxBF, C_pair_cap * (preExtCallCount n L_max (m' + 1) : ℝ) * (1 / 4 : ℝ) ^ s :=
              le_trans (le_trans hSubBF (μ.probOf_exists_univ_le _)) (Finset.sum_le_sum fun idx _ => hEachBF idx)
          _ = (Fintype.card IdxBF : ℝ) * (C_pair_cap * (preExtCallCount n L_max (m' + 1) : ℝ) * (1 / 4 : ℝ) ^ s) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ ((2 ^ m0 * L_max * (n ^ 2) ^ m0 : ℕ) : ℝ) *
                (C_pair_cap * (preExtCallCount n L_max (m' + 1) : ℝ) * (1 / 4 : ℝ) ^ s) :=
              mul_le_mul_of_nonneg_right hCardIdxBF (by positivity)
          _ = C_pair_cap * (((2 ^ m0 * L_max * ((n ^ 2) ^ m0 * preExtCallCount n L_max (m' + 1)) : ℕ) : ℝ)) *
                (1 / 4 : ℝ) ^ s := by push_cast; ring
      -- Final 4-way union bound:
      have hSub4 : μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
            preExtLambda s L_max m0 * Ψ < ((preExtRealized 𝒢 isPl (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)) ≤
          μ.probOf (fun ω => BadPack ω ∨ BadFibA ω ∨ BadProj ω ∨ BadBuckFib ω) :=
        μ.probOf_mono fun ω ⟨hkI, hGt⟩ => by
          by_contra hNot; push Not at hNot
          rcases hNot with ⟨h1, h2, h3, h4⟩
          linarith [hDetCover ω hkI h1 h2 h3 h4]
      have hU1 := μ.probOf_or_le BadPack (fun ω => BadFibA ω ∨ BadProj ω ∨ BadBuckFib ω)
      have hU2 := μ.probOf_or_le BadFibA (fun ω => BadProj ω ∨ BadBuckFib ω)
      have hU3 := μ.probOf_or_le BadProj BadBuckFib
      have hCallEq : (preExtCallCount n L_max m0 : ℝ) =
          1 + (((m0 * n ^ 2 * preExtCallCount n L_max (m' + 1) : ℕ) : ℝ)) +
          (((2 ^ m0 * L_max * preExtCallCount n L_max (m' + 1) : ℕ) : ℝ)) +
          (((2 ^ m0 * L_max * ((n ^ 2) ^ m0 * preExtCallCount n L_max (m' + 1)) : ℕ) : ℝ)) := by
        dsimp only [m0]
        rw [show preExtCallCount n L_max (m' + 2) =
            1 + (m' + 2) * n ^ 2 * preExtCallCount n L_max (m' + 1) +
            2 ^ (m' + 2) * L_max * (preExtCallCount n L_max (m' + 1) +
              (n ^ 2) ^ (m' + 2) * preExtCallCount n L_max (m' + 1)) from rfl]
        push_cast; ring
      have hDist : C_pair_cap *
            (1 + (((m0 * n ^ 2 * preExtCallCount n L_max (m' + 1) : ℕ) : ℝ)) +
             (((2 ^ m0 * L_max * preExtCallCount n L_max (m' + 1) : ℕ) : ℝ)) +
             (((2 ^ m0 * L_max * ((n ^ 2) ^ m0 * preExtCallCount n L_max (m' + 1)) : ℕ) : ℝ))) *
            (1 / 4 : ℝ) ^ s =
          C_pair_cap * (1 / 4 : ℝ) ^ s +
          C_pair_cap * (((m0 * n ^ 2 * preExtCallCount n L_max (m' + 1) : ℕ) : ℝ)) * (1 / 4 : ℝ) ^ s +
          C_pair_cap * (((2 ^ m0 * L_max * preExtCallCount n L_max (m' + 1) : ℕ) : ℝ)) * (1 / 4 : ℝ) ^ s +
          C_pair_cap * (((2 ^ m0 * L_max * ((n ^ 2) ^ m0 * preExtCallCount n L_max (m' + 1)) : ℕ) : ℝ)) *
            (1 / 4 : ℝ) ^ s := by ring
      rw [hCallEq]
      linarith only [hSub4, hU1, hU2, hU3, hPackA, hProbFibA, hProbProj, hProbBuckFib, hDist]

/-! ### 4. Concrete `concretePaperSpecFull` One-Call Wrapper Discharging `hGoodStep` & `hWeight` -/

/-- Exact sharp Band-2 per-vertex exponent `20 * C0 * uMax * eta1 * certMass`, obeying BOTH
    `concretePreExtB2Exp ≤ (1 / 100000) * certEps0` AND
    `(2 * certScheduleBaseActual.Mstk : ℝ) * concretePreExtB2Exp ≤ (1 / 1000) * certEps0`! -/
noncomputable def concretePreExtB2Exp : ℝ :=
  20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 * certMass

lemma concretePreExtB2Exp_nonneg : 0 ≤ concretePreExtB2Exp := by
  unfold concretePreExtB2Exp certMass
  have := certScheduleBaseActual.C0_pos.le
  have : (0 : ℝ) ≤ certScheduleBaseActual.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have := certScheduleBaseActual.eta1_pos.le
  positivity

lemma concretePreExtB2Exp_le_sharp : concretePreExtB2Exp ≤ (1 / 100000 : ℝ) * certEps0 :=
  certScheduleBaseActual_band2_budget_sharp

lemma two_Mstk_mul_concretePreExtB2Exp_le :
    (2 * (certScheduleBaseActual.Mstk : ℝ)) * concretePreExtB2Exp ≤ (1 / 1000 : ℝ) * certEps0 := by
  let p := certScheduleBaseActual
  have h1 := p.C3_mul_Vmax_sq_mul_eta1_le
  rw [certScheduleBaseActual_eps0] at h1
  have h2 : 20 * p.C0 * p.uMax * p.T ≤ p.C3 := p.C3_ge_prod
  rw [certScheduleBaseActual_T] at h2
  have hV : (86 : ℝ) ≤ (p.Vmax : ℝ) := by exact_mod_cast p.Vmax_ge_86
  have hMLeV : 2 * (p.Mstk : ℝ) ≤ (p.Vmax : ℝ) := by
    have : 2 * p.Mstk ≤ p.Vmax := by unfold ScheduleBase.Vmax; omega
    exact_mod_cast this
  have hVProd : (2 * (p.Mstk : ℝ)) * 86 ≤ (p.Vmax : ℝ) ^ 2 := by nlinarith
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hC3Pos : 0 < p.C3 := p.C3_pos
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hStep : (2 * (p.Mstk : ℝ)) * 86 * concretePreExtB2Exp ≤ 0.01 * certEps0 := by
    unfold concretePreExtB2Exp
    have hC0Pos : 0 ≤ p.C0 := p.C0_pos.le
    have huMaxPos : 0 ≤ p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
    have hMassPos : 0 ≤ certMass := by unfold certMass; norm_num
    have hA : (20 * p.C0 * p.uMax * certMass) * p.eta1 ≤ p.C3 * p.eta1 :=
      mul_le_mul_of_nonneg_right h2 hEtaPos.le
    have hB : ((2 * (p.Mstk : ℝ)) * 86) * ((20 * p.C0 * p.uMax * certMass) * p.eta1) ≤
        ((p.Vmax : ℝ) ^ 2) * (p.C3 * p.eta1) :=
      mul_le_mul hVProd hA (by positivity) (by positivity)
    linarith
  nlinarith

/-- Standard per-vertex site weight for `concretePaperSpecFull` pre-extension families:
    - placed slots (`isPl i = true`): `((8 / c_cell) * n^{concretePreExtB2Exp}) / n`,
    - open slots (`isPl i = false`): `3 * n^{concretePreExtB2Exp} * concreteQSlCell hn M_dir RB2 k (cell z)`! -/
noncomputable def concretePreExtSiteWt {n : ℕ} (hn : 0 < n) (M_dir RB2 k : ℕ) (c_cell : ℝ)
    {m : ℕ} (isPl : Fin m → Bool) (i : Fin m) (z : Fin n × Fin n) : ℝ :=
  if isPl i then
    ((8 / c_cell) * ((n : ℝ) ^ concretePreExtB2Exp)) / (n : ℝ)
  else
    3 * ((n : ℝ) ^ concretePreExtB2Exp) *
      concreteQSlCell hn M_dir RB2 k (paperRefinedCellOfPt hn certScheduleBaseActual.R0 M_dir z)

lemma concretePreExtSiteWt_nonneg {n : ℕ} (hn : 0 < n) (M_dir RB2 k : ℕ) {c_cell : ℝ}
    (hcCell : 0 < c_cell) {m : ℕ} (isPl : Fin m → Bool) (i : Fin m) (z : Fin n × Fin n) :
    0 ≤ concretePreExtSiteWt hn M_dir RB2 k c_cell isPl i z := by
  unfold concretePreExtSiteWt
  split_ifs
  · have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; positivity
  · have : 0 < concreteQSlCell hn M_dir RB2 k (paperRefinedCellOfPt hn certScheduleBaseActual.R0 M_dir z) :=
      Real.exp_pos _
    positivity

lemma concretePreExtSiteWt_le {n : ℕ} (hn : 0 < n) (M_dir RB2 k : ℕ) {c_cell : ℝ}
    (hcCell : 0 < c_cell) (hSmall : (8 / c_cell) / (n : ℝ) ≤ 3)
    {m : ℕ} (isPl : Fin m → Bool) (i : Fin m) (z : Fin n × Fin n) :
    concretePreExtSiteWt hn M_dir RB2 k c_cell isPl i z ≤
      3 * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hB2Le : (n : ℝ) ^ concretePreExtB2Exp ≤ (n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0) :=
    Real.rpow_le_rpow_of_exponent_le hn1 concretePreExtB2Exp_le_sharp
  unfold concretePreExtSiteWt
  split_ifs
  · have hEq : ((8 / c_cell) * ((n : ℝ) ^ concretePreExtB2Exp)) / (n : ℝ) =
        ((8 / c_cell) / (n : ℝ)) * ((n : ℝ) ^ concretePreExtB2Exp) := by ring
    rw [hEq]
    exact le_trans (mul_le_mul_of_nonneg_right hSmall (by positivity))
      (mul_le_mul_of_nonneg_left hB2Le (by norm_num))
  · have hQLe1 : concreteQSlCell hn M_dir RB2 k (paperRefinedCellOfPt hn certScheduleBaseActual.R0 M_dir z) ≤ 1 := by
      unfold concreteQSlCell concreteQSlHatGen
      apply Real.exp_le_one_iff.mpr
      have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      have hA0 : 0 ≤ concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn certScheduleBaseActual.R0 M_dir RB2
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k
          (paperRefinedCellOfPt hn certScheduleBaseActual.R0 M_dir z) :=
        concreteAlphaTotGen_nonneg _ _ _ _ hn _ _ _ certScheduleBaseActual.C0_pos.le
          (by rw [certScheduleBaseActual_uMax]; norm_num) certScheduleBaseActual.eta1_pos.le _ _
      nlinarith
    calc _ ≤ 3 * ((n : ℝ) ^ concretePreExtB2Exp) * 1 :=
          mul_le_mul_of_nonneg_left hQLe1 (by positivity)
      _ ≤ 3 * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) := by rw [mul_one]; linarith

set_option maxHeartbeats 1600000 in
/-- **CONCRETE `concretePaperSpecFull` PRE-EXTENSION ENGINE (`concretePaperSpecFull_preExt_engine`)**:
    Given ONLY `hQSlLive`, `ruleGloCore`, `ruleExtActual`, and pointwise depth-1 Band-3 tracking `hB3Pt`,
    produces ONE uniform threshold `N_pre` and `c_cell > 0` such that for EVERY `n ≥ N_pre`, EVERY
    `m ∈ [1, m_cap]`, EVERY `k ≤ N`, and EVERY injective live-open family `𝒢`:
    ```
      ℙ(k ≤ prefixStop rStop ∧ n^{0.001 * certEps0} * preExtPsi 𝒢 wt < |preExtRealized 𝒢 isPl (ω k)|)
        ≤ 3 * (preExtCallCount n L_max m : ℝ) * (1 / 4)^{extMomentOrder n}!
    ``` -/
theorem concretePaperSpecFull_preExt_engine
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    {N_qSl : ℕ} (hNqSl3 : 3 ≤ N_qSl)
    (hQSlLive : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)
      ∀ c : PaperRefinedCell certScheduleBaseActual.R0, paperRefinedCellIsLive certScheduleBaseActual.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn certScheduleBaseActual.R0 M_dir RB2
              certScheduleBaseActual.C0 165000 certScheduleBaseActual.eta1 k c)
    (m_cap : ℕ) (hmCapPos : 1 ≤ m_cap) :
    ∃ c_cell : ℝ, 0 < c_cell ∧ ∃ N_pre : ℕ, 8 ≤ N_pre ∧ ∀ n ≥ N_pre, ∀ (hn : 0 < n),
      let p := certScheduleBaseActual
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      let L_max : ℕ := 3 * m_cap * (Nat.clog 2 n + 2) + 10
      ∀ (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N) (δ_Y : ℝ),
        0 ≤ δ_Y → (n : ℝ) * δ_Y ≤ 1 / (Real.log (n : ℝ)) ^ 2 →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtActual hn p.R0 M_dir RB2 p.C0 p.eta1 rExtExtra k pref) →
        (∀ (j : ℕ) (hj : j < N) (ω), j < prefixStop rStop ω →
          let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
          ∀ u ∈ st.openSet,
            |band3DelProb spec j st u -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u *
                (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_Y) →
        ∀ (k : ℕ) (hk : k ≤ N) (m : ℕ), 0 < m → m ≤ m_cap →
          ∀ (𝒢 : Finset (Fin m → Fin n × Fin n)) (isPl : Fin m → Bool),
            (∀ f ∈ 𝒢, Function.Injective f) →
            (∀ f ∈ 𝒢, ∀ i : Fin m, isPl i = false →
              paperRefinedCellIsLive p.R0 (paperRefinedCellOfPt hn p.R0 M_dir (f i)) ∧
              k ≤ paperRefinedCellExitTick n p.R0 (paperRefinedCellOfPt hn p.R0 M_dir (f i))) →
            let wt := concretePreExtSiteWt hn M_dir RB2 k c_cell isPl
            μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
                ((n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)) * preExtPsi 𝒢 wt <
                  ((preExtRealized 𝒢 isPl (ω ⟨k, Nat.lt_succ_of_le hk⟩)).card : ℝ)) ≤
              3 * (preExtCallCount n L_max m : ℝ) * (1 / 4 : ℝ) ^ (extMomentOrder n) := by
  let p := certScheduleBaseActual
  have hC0Pos : 0 ≤ p.C0 := p.C0_pos.le
  have huMaxPos : 0 ≤ p.uMax := by rw [show p.uMax = 165000 from certScheduleBaseActual_uMax]; norm_num
  have hEtaPos : 0 ≤ p.eta1 := p.eta1_pos.le
  obtain ⟨c_cell, hcCellPos, N_q, hNq3, hQRefAll⟩ :=
    exists_N_concreteQRef_sharp_lower p.R0 M_dir p.C0 p.uMax p.eta1 p.R0_pos p.C0_pos.le p.eta1_pos.le certScheduleBaseActual_uMax hM hDiv80k hMSize hNqSl3
      (fun n hnGe hn c hcL k hkN hkEx => by simpa only [p, certScheduleBaseActual_uMax] using hQSlLive n hnGe hn c hcL k hkN hkEx)
  obtain ⟨N_pair, hNpair3, hPairAll⟩ :=
    exists_N_ext_pairPerStep_le_one p.eta1 p.eta1_pos c_cell ((3 / 4 : ℝ) * c_cell) hcCellPos (by positivity) m_cap
  obtain ⟨N_rb2, hNrb2⟩ := exists_N_rpow_ge (δ := p.eta1) p.eta1_pos ((p.R0 : ℝ) + 2)
  obtain ⟨N_lip, _, hNlip⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 2 * (certAlphaDiscStepLip + 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) + 1)
    (δ := (1 : ℝ)) zero_lt_one 1
  obtain ⟨N_self, _, hNself⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 80 * ((m_cap : ℝ) ^ 2) * (certAlphaDiscDerivMax + 1)) (δ := (1 : ℝ)) zero_lt_one 5
  -- Upper bound on `preExtLambda (extMomentOrder n) L_max m ≤ n^{0.001 * certEps0}`:
  -- Note `B ≤ C_B * (Real.log n)^2` so `B ^ (2^m_cap - 1) ≤ C_B^{2^m_cap} * (Real.log n)^{2 * 2^m_cap}`!
  let C_B : ℝ := 2 + ((m_cap + 2 : ℕ) : ℝ) ^ 2 * 32 + (2 : ℝ) ^ (m_cap + 2) * (20 * (m_cap : ℝ) + 20) * 2
  obtain ⟨N_lam, _, hNlam⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_B ^ (2 ^ m_cap)) (δ := (1 / 1000 : ℝ) * certEps0) (by unfold certEps0; positivity) (2 * 2 ^ m_cap)
  let N_w : ℕ := Nat.ceil (8 / (3 * c_cell)) + 8
  let N_pre : ℕ := max (max N_w (max N_q N_pair)) (max (max N_rb2 N_lip) (max N_self N_lam))
  refine ⟨c_cell, hcCellPos, N_pre, by
    have : 8 ≤ N_w := by dsimp only [N_w]; omega
    exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _)), fun n hnGe hn => ?_⟩
  have hnW : N_w ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe)
  have hnQ : N_q ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe))
  have hnPair : N_pair ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe))
  have hnRb2 : N_rb2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe))
  have hnLip : N_lip ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe))
  have hnSelf : N_self ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hnLam : N_lam ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hn8 : 8 ≤ n := le_trans (by dsimp only [N_w]; omega) hnW
  have hn3 : 3 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE2 : Real.exp 2 ≤ (n : ℝ) := by
      have hE1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hSq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hSq]; have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
      nlinarith [Real.exp_pos (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hE2
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith
  intro p' N RB2 spec μ L_max rExtExtra rStop δ_Y hδ0 hδCal hCovCore hCovExt hB3Pt
  have hR0RB2 : p.R0 ≤ RB2 := by
    have h1 := hNrb2 n hnRb2
    have hFl := Nat.sub_one_lt_floor ((n : ℝ) ^ p.eta1)
    have hR : (p.R0 : ℝ) ≤ (RB2 : ℝ) := by dsimp only [RB2]; linarith
    exact_mod_cast hR
  have hRB2Pos : 0 < RB2 := lt_of_lt_of_le p.R0_pos hR0RB2
  -- Switch `rStop` to `rStop' := orFailureRule rStop (orFailureRule ruleStateAborted ruleNotStInv)` (identical a.s. on `0 < μ.prob ω`)!
  let ruleNotStInv : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N :=
    fun j pref => ¬ StateInvariant j.1 (pref (Fin.last j.1)).toProcessState
  let rStop' : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N :=
    orFailureRule rStop (orFailureRule ruleStateAborted ruleNotStInv)
  have hCovEmpty : ∀ (k : Fin (N + 1)) pref, ¬ rStop k pref →
      ¬ ruleGloOpenLower spec concreteEmptyThresh k pref :=
    fun k pref hN hEmp => hCovCore k pref hN (by
      exfalso
      rcases hEmp with ⟨hkN, c, hcAct, hLtHalf⟩
      have hNotM : ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k pref :=
        fun h => hCovCore k pref hN (Or.inl h)
      have hMac : |((pref (Fin.last k.1)).openSet ∩ spec.cellPts c).card -
          concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c| ≤
          certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c := by
        by_contra hGt; push Not at hGt; exact hNotM ⟨hkN, c, hcAct, hGt⟩
      have hQ2 := (hQRefAll n hnQ hn k.1 hkN c hcAct).2.2
      have hTol := certGloCoreRelTol_le_quarter
      have hLo := (abs_le.mp hMac).1
      unfold concreteEmptyThresh at hLtHalf
      nlinarith)
  have hStopEqPos : ∀ ω, 0 < μ.prob ω → prefixStop rStop' ω = prefixStop rStop ω := fun ω hPos => by
    have hNoInv : ∀ j : Fin (N + 1), ¬ ruleNotStInv j (pathPrefix ω j) := fun j hFail => by
      apply hFail
      have hPt : pathPrefix ω j (Fin.last j.1) = ω j := by unfold pathPrefix; congr 1
      rw [hPt]
      exact (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hPos).2.2 j.1 (Nat.le_of_lt_succ j.2)
    have hEq1 : prefixStop rStop' ω = prefixStop (orFailureRule rStop ruleStateAborted) ω := by
      unfold prefixStop
      congr 1; ext j
      dsimp only [rStop', orFailureRule]
      exact ⟨fun h => by rcases h with h1 | h2 | h3; exact Or.inl h1; exact Or.inr h2; exact absurd h3 (hNoInv j),
        fun h => by rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)⟩
    rw [hEq1]
    exact prefixStop_or_ruleStateAborted_eq_of_prob_pos spec rStop hCovEmpty ω hPos
  have hStop'Le : ∀ ω, prefixStop rStop' ω ≤ prefixStop rStop ω := fun ω =>
    prefixStop_or_le_left rStop _ ω
  -- Parameters matching `exists_N_ext_pairPerStep_le_one`:
  set s := extMomentOrder n
  have hsGe1 : 1 ≤ s := by unfold s extMomentOrder; omega
  have hLmaxGe1 : 1 ≤ L_max := by dsimp only [L_max]; omega
  let Q_min : ℝ := (3 / 4 : ℝ) * c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
  have hQPos : 0 < Q_min := by dsimp only [Q_min]; positivity
  let p_col_max : ℝ :=
    (64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) +
    (64 / 3) * (s : ℝ) / Q_min
  have hColNN : 0 ≤ p_col_max := by dsimp only [p_col_max]; positivity
  let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
  have hM40 : 0 ≤ M_4cyc := by dsimp only [M_4cyc]; positivity
  let h_site_max : ℝ := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))
  have hSiteMaxNN : 0 ≤ h_site_max := by dsimp only [h_site_max, certAlphaDiscDerivMax]; positivity
  have hPair1 : (N : ℝ) * ((((s * m_cap : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min)) ≤ 1 := by
    have hP := (hPairAll n hnPair).2
    simpa only [Q_min, p_col_max, M_4cyc, s, RB2, N, p] using hP
  have hsLe : (s : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ 2 := by
    have h1 := extMomentOrder_le_sq_log_add_two hn3
    have hL4 : (4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe2]
    linarith only [h1, hL4]
  have hSelf20 : (((s * m_cap : ℕ) : ℝ) * (((s * m_cap : ℕ) : ℝ) * h_site_max)) ≤ 1 / 20 := by
    have h1 := hNself n hnSelf
    rw [Real.rpow_one] at h1
    have hLHS : 20 * ((((s * m_cap : ℕ) : ℝ) * (((s * m_cap : ℕ) : ℝ) * h_site_max)) * (n : ℝ)) ≤
        80 * ((m_cap : ℝ) ^ 2) * (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ)) ^ 5 := by
      dsimp only [h_site_max]; push_cast
      have hSq : (s : ℝ) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 4 := by
        have := sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) s]) hsLe; linarith
      have hP1 : (s : ℝ) ^ 2 * Real.log (n : ℝ) ≤ 4 * (Real.log (n : ℝ)) ^ 5 := by
        nlinarith only [hSq, hLogPos]
      have hP2 : (m_cap : ℝ) ^ 2 * certAlphaDiscDerivMax ≤ (m_cap : ℝ) ^ 2 * (certAlphaDiscDerivMax + 1) := by
        nlinarith only [sq_nonneg (m_cap : ℝ)]
      have hMul := mul_le_mul hP1 hP2
        (mul_nonneg (sq_nonneg _) (by unfold certAlphaDiscDerivMax; positivity))
        (by positivity)
      have hEqL : 20 * (((s : ℝ) * (m_cap : ℝ) * ((s : ℝ) * (m_cap : ℝ) *
            (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))))) * (n : ℝ)) =
          20 * (((s : ℝ) ^ 2 * Real.log (n : ℝ)) * ((m_cap : ℝ) ^ 2 * certAlphaDiscDerivMax)) := by
        field_simp [hnPos.ne'] <;> ring
      linarith only [hMul, hEqL]
    have hDiv : (((s * m_cap : ℕ) : ℝ) * (((s * m_cap : ℕ) : ℝ) * h_site_max)) * (20 * (n : ℝ)) ≤ (n : ℝ) := by
      linarith only [h1, hLHS]
    nlinarith only [hDiv, hnPos]
  have hExpPairLe3 : ∀ k ≤ N,
      Real.exp (((s * m_cap : ℕ) : ℝ) * (((s * m_cap : ℕ) : ℝ) * h_site_max) +
        (k : ℝ) * ((((s * m_cap : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ 3 := fun k hkN => by
    have hKPair : (k : ℝ) * ((((s * m_cap : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min)) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkN) (by positivity)) hPair1
    have hExp20 : Real.exp (1 / 20 : ℝ) ≤ 106 / 100 := by
      have hB := Real.exp_bound (x := (1 / 20 : ℝ)) (n := 2) (by norm_num) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hB
      have hU := (abs_le.mp hB).2
      norm_num at hU; linarith
    have hE1 : Real.exp 1 ≤ 272 / 100 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
    calc Real.exp _ ≤ Real.exp (1 / 20 + 1 : ℝ) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (1 / 20 : ℝ) * Real.exp 1 := Real.exp_add _ _
      _ ≤ (106 / 100 : ℝ) * (272 / 100 : ℝ) := mul_le_mul hExp20 hE1 (Real.exp_pos _).le (by norm_num)
      _ ≤ 3 := by norm_num
  -- Site-weight cap `W_site := 3 * n^{0.00001 * certEps0}` and `hLmax`:
  let W_site : ℝ := 3 * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0))
  have hWGe1 : 1 ≤ W_site := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0) :=
      Real.one_le_rpow hn1 (by unfold certEps0; positivity)
    dsimp only [W_site]; linarith
  have hSmallW : (8 / c_cell) / (n : ℝ) ≤ 3 := by
    rw [div_le_iff₀ hnPos]
    have hCeil : (8 / (3 * c_cell)) ≤ (n : ℝ) := by
      have h1 : Nat.ceil (8 / (3 * c_cell)) ≤ n := by dsimp only [N_w] at hnW; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h3 : (8 / (3 * c_cell)) * 3 = 8 / c_cell := by field_simp [hcCellPos.ne']
    nlinarith only [hCeil, h3]
  have hLmax : (W_site * ((n : ℝ) ^ 2)) ^ m_cap < (2 : ℝ) ^ L_max := by
    have hNpow : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
    have hWLe : W_site ≤ 3 * (n : ℝ) := by
      have hExpLe : (1 / 100000 : ℝ) * certEps0 ≤ 1 := by unfold certEps0; norm_num
      have hR : (n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0) ≤ (n : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hExpLe
      dsimp only [W_site]; linarith only [hR]
    have hStep : W_site * ((n : ℝ) ^ 2) ≤ (2 : ℝ) ^ (3 * (Nat.clog 2 n + 2)) := by
      have h1 : W_site * ((n : ℝ) ^ 2) ≤ 4 * ((n : ℝ) ^ 3) := by nlinarith only [hWLe, hnPos, sq_nonneg (n : ℝ)]
      have h2 : (n : ℝ) ^ 3 ≤ ((2 : ℝ) ^ (Nat.clog 2 n)) ^ 3 := pow_le_pow_left₀ hnPos.le hNpow 3
      have h3 : 4 * (((2 : ℝ) ^ (Nat.clog 2 n)) ^ 3) ≤ (2 : ℝ) ^ (3 * (Nat.clog 2 n + 2)) := by
        rw [← pow_mul]
        have hEq : (2 : ℝ) ^ (3 * (Nat.clog 2 n + 2)) = (2 : ℝ) ^ 6 * (2 : ℝ) ^ (Nat.clog 2 n * 3) := by
          rw [← pow_add]; congr 1; ring
        rw [hEq]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith only [h1, h2, h3]
    have hPow : (W_site * ((n : ℝ) ^ 2)) ^ m_cap ≤ (2 : ℝ) ^ (3 * m_cap * (Nat.clog 2 n + 2)) := by
      calc (W_site * ((n : ℝ) ^ 2)) ^ m_cap
          ≤ ((2 : ℝ) ^ (3 * (Nat.clog 2 n + 2))) ^ m_cap := pow_le_pow_left₀ (by positivity) hStep m_cap
        _ = (2 : ℝ) ^ (3 * m_cap * (Nat.clog 2 n + 2)) := by rw [← pow_mul]; congr 1; ring
    have hLt : (2 : ℝ) ^ (3 * m_cap * (Nat.clog 2 n + 2)) < (2 : ℝ) ^ L_max := by
      dsimp only [L_max]; exact pow_lt_pow_right₀ (by norm_num) (by omega)
    exact lt_of_le_of_lt hPow hLt
  -- Upper bound `preExtLambda s L_max m ≤ n^{0.001 * certEps0}` for all `m ≤ m_cap`:
  have hLamLe : ∀ m ≤ m_cap, preExtLambda s L_max m ≤ (n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) := by
    intro m hmCap
    set B : ℝ := max 2 (((m_cap + 2 : ℕ) : ℝ) ^ 2 * (8 * (s : ℝ)) + (2 : ℝ) ^ (m_cap + 2) * (L_max : ℝ) * 2)
    have hClogLe : (Nat.clog 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) + 1 := by
      have hClogPos : 1 ≤ Nat.clog 2 n := by
        have : 0 < Nat.clog 2 n := Nat.clog_pos (by decide : 1 < 2) (by omega)
        omega
      have hLtN : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by
        exact_mod_cast Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
      have hLogLt := Real.log_lt_log (by positivity) hLtN
      rw [Real.log_pow] at hLogLt
      have hL2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have hCast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
        rw [Nat.cast_sub hClogPos, Nat.cast_one]
      rw [hCast] at hLogLt
      have hC1 : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by exact_mod_cast hClogPos
      nlinarith only [hLogLt, hL2, hC1]
    have hLmaxLe : (L_max : ℝ) ≤ (20 * (m_cap : ℝ) + 20) * (Real.log (n : ℝ)) ^ 2 := by
      dsimp only [L_max]; push_cast
      have h1 : (Nat.clog 2 n : ℝ) + 2 ≤ 2 * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hClogLe, hLogGe2]
      have h2 : (10 : ℝ) ≤ 20 * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe2]
      have hmNN : (0 : ℝ) ≤ (m_cap : ℝ) := Nat.cast_nonneg _
      nlinarith only [h1, h2, hmNN, sq_nonneg (Real.log (n : ℝ))]
    have hBLe : B ≤ C_B * (Real.log (n : ℝ)) ^ 2 := by
      dsimp only [B, C_B]
      have hLsq4 : (4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe2]
      refine max_le (by
        have h1 : (0 : ℝ) ≤ ((m_cap + 2 : ℕ) : ℝ) ^ 2 * 32 := by positivity
        have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (m_cap + 2) * (20 * (m_cap : ℝ) + 20) * 2 := by positivity
        nlinarith only [hLsq4, h1, h2]) ?_
      have hA : ((m_cap + 2 : ℕ) : ℝ) ^ 2 * (8 * (s : ℝ)) ≤
          ((m_cap + 2 : ℕ) : ℝ) ^ 2 * 32 * (Real.log (n : ℝ)) ^ 2 := by
        have h8s : 8 * (s : ℝ) ≤ 32 * (Real.log (n : ℝ)) ^ 2 := by linarith only [hsLe]
        nlinarith only [h8s, sq_nonneg ((m_cap + 2 : ℕ) : ℝ)]
      have hC : (2 : ℝ) ^ (m_cap + 2) * (L_max : ℝ) * 2 ≤
          (2 : ℝ) ^ (m_cap + 2) * (20 * (m_cap : ℝ) + 20) * 2 * (Real.log (n : ℝ)) ^ 2 := by
        have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (m_cap + 2) * 2 := by positivity
        nlinarith only [hLmaxLe, h2p]
      nlinarith only [hA, hC, hLsq4]
    have h1 := preExtLambda_le_pow_sub_one hsGe1 hLmaxGe1 hmCap
    have hBGe1 : (1 : ℝ) ≤ B := le_trans (by norm_num) (le_max_left _ _)
    have hExpLe : 2 ^ m - 1 ≤ 2 ^ m_cap := le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) hmCap)
    have h2 : B ^ (2 ^ m - 1) ≤ (C_B * (Real.log (n : ℝ)) ^ 2) ^ (2 ^ m_cap) :=
      le_trans (pow_le_pow_right₀ hBGe1 hExpLe) (pow_le_pow_left₀ (by linarith only [hBGe1]) hBLe _)
    have h3 : (C_B * (Real.log (n : ℝ)) ^ 2) ^ (2 ^ m_cap) =
        C_B ^ (2 ^ m_cap) * (Real.log (n : ℝ)) ^ (2 * 2 ^ m_cap) := by
      rw [mul_pow, ← pow_mul]
    have h4 := hNlam n hnLam
    linarith only [h1, h2, h3, h4]
  -- Step-level analytic inequalities from `hNlip` and `hδCal`:
  have hLipBoth := hNlip n hnLip; rw [pow_one, Real.rpow_one] at hLipBoth
  have hLipSmall : certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hnPos]
    have hRestNN : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * Real.log (n : ℝ) := by
      unfold certAlphaDiscDerivMax; positivity
    linarith only [hLipBoth, hRestNN, hLogPos]
  have hLowSubLe1 : ∀ j < N, ∀ v : Fin n × Fin n, spec.hLowMax j + spec.pSub j v ≤ 1 := fun j hj v => by
    have hPSub := concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le v
    change concreteHLowMax p.C0 p.uMax p.eta1 n j + concretePSub hn p.R0 M_dir RB2 j v ≤ 1
    unfold concreteHLowMax
    have h1 : (20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ)) / (n : ℝ) +
        certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) =
        ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * Real.log (n : ℝ)) / (n : ℝ) := by ring
    have h2 : ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * Real.log (n : ℝ)) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hnPos]
      have hLip0 : 0 ≤ certAlphaDiscStepLip * Real.log (n : ℝ) := by unfold certAlphaDiscStepLip; positivity
      linarith only [hLipBoth, hLip0, hLogPos]
    linarith only [hPSub, h1, h2]
  have hδHalf : 2 * (n : ℝ) * δ_Y ≤ 1 / 2 := by
    have h1 : 1 / (Real.log (n : ℝ)) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hLogPos) (by norm_num : (0 : ℝ) < 4)]; nlinarith only [hLogGe2]
    linarith only [hδCal, h1]
  -- Concrete `p_step` and `h_lo`:
  let p_step : ℕ → (Fin n × Fin n) → ℝ := extPStep hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 c_cell
  let h_lo : ℕ → (Fin n × Fin n) → ℝ := extHLo hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 δ_Y
  have hp0 : ∀ j z, 0 ≤ p_step j z := fun j z => extPStep_nonneg hn p.R0 M_dir RB2 hcCellPos j z
  have hh0 : ∀ j z, 0 ≤ h_lo j z := fun j z => extHLo_nonneg hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 δ_Y j z
  have hhMax : ∀ j < N, ∀ z, h_lo j z ≤ h_site_max := fun j hj z =>
    extHLo_le_max hn3 p.R0 M_dir RB2 hδ0 hj z
  -- Good-step invariant for `concretePaperSpecFull_preExt_mixed_inductive` at `rStop'`:
  have hGoodStepAll : ∀ (j : ℕ) (hj : j < N) (ω), j < prefixStop rStop' ω →
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
      (∀ u, spec.pSub j u ≤ 1) ∧
      (∀ z, (∑ c ∈ spec.A_cur j,
          if z ∈ st.openSet ∩ spec.cellPts c then
            spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
          else 0) ≤ p_step j z) ∧
      (∀ u ∈ st.openSet, h_lo j u ≤ band3DelProb spec j st u + pSubLive spec j u) ∧
      (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
        RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
          (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
      (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
        ((fourCycleMidpoints RB2 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc) := by
    intro j hj ω hjI' st
    let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
    have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
    have hNotR' : ¬ rStop' jF (pathPrefix ω jF) := fun hF => by
      have hLe : prefixStop rStop' ω ≤ j :=
        (firstFailure_le_iff (fun t => rStop' t (pathPrefix ω t)) jF).mpr ⟨jF, le_rfl, hF⟩
      omega
    have hNotR : ¬ rStop jF (pathPrefix ω jF) := fun h => hNotR' (Or.inl h)
    have hNotAb : st.aborted = false := by
      have h1 : ¬ ((pathPrefix ω jF (Fin.last j)).aborted = true) := fun h => hNotR' (Or.inr (Or.inl h))
      rw [hPtJ] at h1
      exact Bool.eq_false_iff.mpr h1
    have hNotInv : ¬ ruleNotStInv jF (pathPrefix ω jF) := fun h => hNotR' (Or.inr (Or.inr h))
    have hStInvJ : StateInvariant j st.toProcessState := by
      dsimp only [ruleNotStInv] at hNotInv; rw [hPtJ] at hNotInv; exact not_not.mp hNotInv
    have hNotCore := hCovCore jF (pathPrefix ω jF) hNotR
    have hNotExt := hCovExt jF (pathPrefix ω jF) hNotR
    refine ⟨hNotAb, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      have hMac : |((st.openSet ∩ spec.cellPts c).card : ℝ) -
          concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c| ≤
          certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c := by
        by_contra hGt; push Not at hGt
        apply hNotCore; left
        refine ⟨hj, c, hc, ?_⟩
        rw [hPtJ]
        dsimp only [p', p, spec, concretePaperSpecFull, jF] at hGt ⊢
        exact hGt
      have hQ := (hQRefAll n hnQ hn j hj c hc).2.1
      have hTol := certGloCoreRelTol_le_quarter
      have hLo := (abs_le.mp hMac).1
      have hQNN : 0 ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c :=
        le_trans (by positivity) hQ
      have hTolMul : certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c ≤
          (1 / 4 : ℝ) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c :=
        mul_le_mul_of_nonneg_right hTol hQNN
      dsimp only [Q_min]; linarith only [hQ, hLo, hTolMul]
    · intro u
      have hH0 : 0 ≤ spec.hLowMax j := by
        change 0 ≤ concreteHLowMax p.C0 p.uMax p.eta1 n j; unfold concreteHLowMax; positivity
      linarith only [hH0, hLowSubLe1 j hj u]
    · intro z
      have hP := not_ruleGloCore_implies_sitePlaceProb_le_extPStep hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
        hcCellPos jF hj (pathPrefix ω jF) hNotCore (fun c hc => (hQRefAll n hnQ hn j hj c hc).1) z
      rw [hPtJ] at hP
      dsimp only [p', p, spec, jF] at hP ⊢
      exact hP
    · intro u huO
      exact extHLo_le_band3_add_pSubLive hn p.R0 M_dir RB2 j st u
        (hB3Pt j hj ω (lt_of_lt_of_le hjI' (hStop'Le ω)) u huO)
    · intro u _ v _ huv hHS
      have hNotLine : ¬ ruleExtHighSlopeLineOpen hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) :=
        fun h => hNotExt (Or.inl h)
      have hCol := not_ruleExtHighSlopeLineOpen_implies_colHit_le hn p.R0 M_dir RB2 hRB2Pos p.C0 p.uMax p.eta1
        hcCellPos hQPos jF hj (pathPrefix ω jF) hNotCore hNotLine
        (fun c hc => (hQRefAll n hnQ hn j hj c hc).1)
        (fun c hc => le_trans (by
          have hPow0 : 0 ≤ c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) :=
            mul_nonneg hcCellPos.le (Real.rpow_pos_of_pos hnPos _).le
          dsimp only [Q_min]; linarith only [hPow0])
          (hQRefAll n hnQ hn j hj c hc).2.1)
        huv hHS
      rw [hPtJ] at hCol
      dsimp only [p', p, spec, p_col_max, jF] at hCol ⊢
      exact hCol
    · intro u huO v hvO huv
      have hSub : fourCycleMidpoints RB2 st.placed st.openSet u v ⊆
          allFourCycleMidpoints p.R0 st.placed st.openSet u v :=
        fourCycleMidpoints_subset_all hR0RB2 hStInvJ.2.1.symm huO hvO
      have hCardLe : ((fourCycleMidpoints RB2 st.placed st.openSet u v).card : ℝ) ≤
          ((allFourCycleMidpoints p.R0 st.placed st.openSet u v).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hSub)
      have hAllLe : ((allFourCycleMidpoints p.R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc := by
        by_contra hGt; push Not at hGt
        have hPtJ' : pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = st := hPtJ
        exact hNotExt (Or.inr (Or.inl (Or.inl ⟨u, v, huv, by
          rw [hPtJ']
          dsimp only [p', p, M_4cyc] at hGt ⊢
          exact hGt⟩)))
      exact le_trans hCardLe hAllLe
  -- Finally, invoke `concretePaperSpecFull_preExt_mixed_inductive` for any `(k, m, 𝒢, isPl)`!
  intro k hkN m hmPos hmCap 𝒢 isPl hInj hLiveOpen wt
  have hProbEq : μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
        ((n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)) * preExtPsi 𝒢 wt <
          ((preExtRealized 𝒢 isPl (ω ⟨k, Nat.lt_succ_of_le hkN⟩)).card : ℝ)) =
      μ.probOf (fun ω => k ≤ prefixStop rStop' ω ∧
        ((n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)) * preExtPsi 𝒢 wt <
          ((preExtRealized 𝒢 isPl (ω ⟨k, Nat.lt_succ_of_le hkN⟩)).card : ℝ)) := by
    unfold FinProbSpace.probOf
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hP : μ.prob ω = 0
    · simp [hP]
    · have hEqS := hStopEqPos ω (lt_of_le_of_ne (μ.prob_nonneg ω) (Ne.symm hP))
      dsimp only
      by_cases hC : k ≤ prefixStop rStop ω ∧
          ((n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)) * preExtPsi 𝒢 wt <
            ((preExtRealized 𝒢 isPl (ω ⟨k, Nat.lt_succ_of_le hkN⟩)).card : ℝ)
      · rw [if_pos hC, if_pos (by rwa [hEqS])]
      · rw [if_neg hC, if_neg (by rwa [hEqS])]
  rw [hProbEq]
  have hMonoLam : μ.probOf (fun ω => k ≤ prefixStop rStop' ω ∧
        ((n : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)) * preExtPsi 𝒢 wt <
          ((preExtRealized 𝒢 isPl (ω ⟨k, Nat.lt_succ_of_le hkN⟩)).card : ℝ)) ≤
      μ.probOf (fun ω => k ≤ prefixStop rStop' ω ∧
        preExtLambda s L_max m * preExtPsi 𝒢 wt <
          ((preExtRealized 𝒢 isPl (ω ⟨k, Nat.lt_succ_of_le hkN⟩)).card : ℝ)) :=
    μ.probOf_mono fun ω ⟨h1, h2⟩ => ⟨h1,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hLamLe m hmCap) (le_trans zero_le_one (one_le_preExtPsi 𝒢 wt))) h2⟩
  refine le_trans hMonoLam ?_
  exact concretePaperSpecFull_preExt_mixed_inductive hn M_dir RB2 rStop' hkN hsGe1 hLmaxGe1
    p_step h_lo hQPos hColNN hM40 hSiteMaxNN hWGe1 hLmax
    (fun j _ => hp0 j) (fun j _ => hh0 j) (fun j hj => hhMax j (lt_of_lt_of_le hj hkN))
    (fun j hj ω hI => hGoodStepAll j (lt_of_lt_of_le hj hkN) ω hI)
    (hExpPairLe3 k hkN) m hmPos hmCap 𝒢 isPl wt hInj
    (fun i z => concretePreExtSiteWt_nonneg hn M_dir RB2 k hcCellPos isPl i z)
    (fun i z => concretePreExtSiteWt_le hn M_dir RB2 k hcCellPos hSmallW isPl i z)
    (fun f _ i hiPl => by
      dsimp only [wt]; unfold concretePreExtSiteWt concretePreExtB2Exp; rw [if_pos hiPl]
      exact sum_extPStep_mul_exp_neg_hlo_le hn p.R0 M_dir RB2
        p.C0_pos.le huMaxPos p.eta1_pos.le
        hcCellPos Real.exp_one_lt_three.le h_lo
        (fun j hj c hc z hz => concretePaperSpecFull_hCancel_of_pointwiseY hn3 p.R0 M_dir RB2
          hδHalf hLipSmall j hj c hc z hz)
        hkN (f i))
    (fun f hf i hiOp => by
      dsimp only [wt]; unfold concretePreExtSiteWt; rw [if_neg (by simp [hiOp])]
      rcases hLiveOpen f hf i hiOp with ⟨hcLive, hkEx⟩
      set c := paperRefinedCellOfPt hn p.R0 M_dir (f i)
      have hzC : f i ∈ paperRefinedCellPts hn p.R0 M_dir c :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hComb := concretePaperSpecFull_hCancel_live_of_pointwiseY_ext hn3 p.R0 M_dir RB2
        (C0 := p.C0) (uMax := p.uMax) (eta1 := p.eta1)
        hδHalf hLipSmall k hkN c hcLive hkEx (f i) hzC
      have hLowSum : (∑ j ∈ Finset.range k, hLowLive spec j (f i)) ≤
          concretePreExtB2Exp * Real.log (n : ℝ) := by
        have hEach : ∀ j ∈ Finset.range k,
            hLowLive spec j (f i) ≤ (20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ)) / (n : ℝ) := fun j _ => by
          unfold hLowLive; split_ifs
          · exact le_rfl
          · positivity
        have hKLe : (k : ℝ) ≤ certMass * (n : ℝ) :=
          le_trans (Nat.cast_le.mpr hkN) (Nat.floor_le (by unfold certMass; positivity))
        calc ∑ j ∈ Finset.range k, hLowLive spec j (f i)
            ≤ ∑ _j ∈ Finset.range k, (20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ)) / (n : ℝ) :=
              Finset.sum_le_sum hEach
          _ = (k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ)) / (n : ℝ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (certMass * (n : ℝ)) * ((20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ)) / (n : ℝ)) := by
              exact mul_le_mul_of_nonneg_right hKLe (by positivity)
          _ = concretePreExtB2Exp * Real.log (n : ℝ) := by
              unfold concretePreExtB2Exp; dsimp only [p]; field_simp [hnPos.ne'] <;> ring
      have hSplit : Real.exp (-(∑ j ∈ Finset.range k, h_lo j (f i))) =
          Real.exp (∑ j ∈ Finset.range k, hLowLive spec j (f i)) *
          Real.exp (-(∑ j ∈ Finset.range k, (hLowLive spec j (f i) + h_lo j (f i)))) := by
        rw [← Real.exp_add]; congr 1; rw [Finset.sum_add_distrib]; ring
      have hExpLow : Real.exp (∑ j ∈ Finset.range k, hLowLive spec j (f i)) ≤
          (n : ℝ) ^ concretePreExtB2Exp := by
        rw [Real.rpow_def_of_pos hnPos, mul_comm]
        exact Real.exp_le_exp.mpr hLowSum
      have hExp1Q : Real.exp (1 : ℝ) * concreteQSlCell hn M_dir RB2 k c ≤
          3 * concreteQSlCell hn M_dir RB2 k c :=
        mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le
      rw [hSplit]
      calc _ ≤ (n : ℝ) ^ concretePreExtB2Exp * (3 * concreteQSlCell hn M_dir RB2 k c) :=
            mul_le_mul hExpLow (le_trans hComb hExp1Q) (Real.exp_pos _).le (Real.rpow_nonneg hnPos.le _)
        _ = 3 * (n : ℝ) ^ concretePreExtB2Exp * concreteQSlCell hn M_dir RB2 k c := by ring)

end NoThreeInLine.Closure
