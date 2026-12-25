import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Prob.PoissonRejection
import NoThreeInLine.Closure.FrozenCoupling
import NoThreeInLine.Closure.ConcreteBadStepTruncation
import NoThreeInLine.Closure.ConcreteConStkTails

/-!
# Concrete `I_con` Exact Finite Rejection-Sampling Coupling & Theorem 8.5 Discharge (`ConcreteConDischarge`)

Constructs the genuine finite-space Theorem 8.5 frozen rejection-sampling coupling directly for
`fullThreeBandKernel (concretePaperSpecFull ...)` (ZERO `sorry`, ZERO `native_decide`, strictly
standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Exact Finite Rejection Sampler (`rejPick`, `finite_rejection_sampler_exact_unif`)**:
   - Scans `R` independent uniform draws `u : Fin R → F` on a frozen set `F` (`V ⊆ F`, `V.Nonempty`)
     with fallback `fb : V` upon exhaustion;
   - Proves **EXACT** uniform marginal equality `𝔼[g(rejPick V u fb)] = (1 / |V|) ∑_{x ∈ V} g x`
     (ZERO total-variation error!), exact miss probability `(1 - |V| / |F|)^R`, and deterministic
     upper/lower containment (`rejPick_mem_proposals_of_hit`, `rejPick_eq_first_of_open`)!
2. **Exact Finite Bernoulli-Grid Single-Firing Uniformity & Disjoint `(ξ^-, δ)` Split**:
   - Proves `bernProd_singleFire_prob_eq` (`p * (1 - p)^(|F| - 1)` independent of `x : F`, hence exact
     uniform conditional distribution `Unif(F)` on single-firing ticks!);
   - Proves `bernGrid_or_pushforward_eq_bernProd` (site-wise OR over `L` i.i.d. ticks pushes forward to
     exact `bernProdSpace (fun _ => 1 - (1 - p)^L)`) and `bernGrid_split_or_pushforward_eq_bernProd`
     (splitting `L_lo + L_del` ticks yields exact mutually independent `(ξ^-, δ)` with `ξ^+ = ξ^- || δ`,
     matching `FrozenCoupling`'s exact independent-split coordinates!);
   - Proves `bernGrid_singleFire_count_chernoff_upper` and `_lower` via `bernHitCount_chernoff`!
3. **Exact One-Step Rejection-Coupled `fullThreeBandTrans` Marginal Identity**:
   - `fullThreeBandTrans_rejection_coupled_exact`: proves that replacing `Unif(st.openSet ∩ cellPts c)`
     inside `fullThreeBandTrans spec j st next` by `rejPick` over the frozen set `F c := st₀.openSet ∩ cellPts c`
     preserves `fullThreeBandTrans spec j st next` **IDENTICALLY** whenever `st.openSet ⊆ st₀.openSet`!
   - `fullThreeBandTrans_rejection_exhaust_prob_le`: proves the one-step exhaustion probability is
     `≤ (1 - ρ_min)^R` whenever `ρ_min * |F c| ≤ |st.openSet ∩ cellPts c|`!
4. **Auxiliary Finite Coupling-Space Lift for Theorem 8.5 (`concretePaperSpecFull_frozenWindow_tail_coupled`)**:
   - Lifts `FrozenCoupling.frozen_coupling_independent_split_prob` and
     `ConcreteConStkTails.concretePaperSpecFull_frozenWindow_tail` to ANY auxiliary finite coupling space
     `(Ω_coup, μ_coup, π_traj, π_hi, π_lo, FailCoup)` on each good `ℱ_{k₀ r}`-fiber `condPrefixProbSpace`,
     eliminating the artificial requirement that `(π_hi, π_lo)` live directly on bare trajectories!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process NoThreeInLine.Prob
open NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Exact Finite Rejection Sampler & Exact Uniform Marginal Identity -/

/-- Exact finite `R`-attempt rejection sampler on a frozen set `F` targeting subset `V ⊆ F`,
    with fallback `fb` when all `R` proposals miss `V`. -/
noncomputable def rejPick {P : Type*} (V : Finset P) : ∀ (R : ℕ), (Fin R → P) → P → P
  | 0, _, fb => fb
  | R + 1, u, fb =>
    if u 0 ∈ V then u 0 else rejPick V R (fun r => u r.succ) fb

lemma rejPick_mem_of_mem {P : Type*} {V : Finset P} {fb : P} (hfb : fb ∈ V) :
    ∀ (R : ℕ) (u : Fin R → P), rejPick V R u fb ∈ V
  | 0, _ => hfb
  | R + 1, u => by
    unfold rejPick
    split_ifs with h0
    · exact h0
    · exact rejPick_mem_of_mem hfb R (fun r => u r.succ)

/-- Whenever AT LEAST ONE of the `R` proposals lands in `V`, `rejPick` returns one of those proposals! -/
theorem rejPick_mem_proposals_of_hit {P : Type*} {V : Finset P} {fb : P} :
    ∀ (R : ℕ) (u : Fin R → P),
      (∃ r : Fin R, u r ∈ V) → ∃ r : Fin R, rejPick V R u fb = u r
  | 0, _, ⟨r, _⟩ => Fin.elim0 r
  | R + 1, u, ⟨r, hr⟩ => by
    unfold rejPick
    by_cases h0 : u 0 ∈ V
    · rw [ite_eq_left_iff.mpr fun h => absurd h0 h]
      exact ⟨0, rfl⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h h0]
      have hrNe0 : r ≠ 0 := fun h => h0 (h ▸ hr)
      obtain ⟨r', hr'⟩ := Fin.exists_succ_eq.mpr hrNe0
      subst hr'
      rcases rejPick_mem_proposals_of_hit R (fun i => u i.succ) ⟨r', hr⟩ with ⟨i, hi⟩
      exact ⟨i.succ, hi⟩

/-- Whenever the very first proposal `u 0` is open (`u 0 ∈ V`), `rejPick` deterministically accepts `u 0`! -/
lemma rejPick_eq_first_of_open {P : Type*} {V : Finset P} {R : ℕ} (u : Fin (R + 1) → P) (fb : P)
    (h0 : u 0 ∈ V) :
    rejPick V (R + 1) u fb = u 0 := by
  unfold rejPick
  exact ite_eq_left_iff.mpr fun h => absurd h0 h

/-- **EXACT FINITE REJECTION-SAMPLER MARGINAL EQUALITY (`finite_rejection_sampler_exact_unif`)**:
    For ANY finite frozen set `F`, ANY nonempty subset `V ⊆ F`, ANY `R : ℕ`, and ANY function `g : P → ℝ`:
    drawing `u : Fin R → F` i.i.d. `Unif(F)` and independent fallback `fb ~ Unif(V)` yields
    `𝔼[g(rejPick V u fb)] = (1 / |V|) * ∑_{x ∈ V} g x` **IDENTICALLY (ZERO TV ERROR!)**! -/
theorem finite_rejection_sampler_exact_unif {P : Type*} [DecidableEq P]
    (F V : Finset P) (hVF : V ⊆ F) (hVNe : V.Nonempty) (g : P → ℝ) :
    ∀ R : ℕ,
      (1 / ((F.card : ℝ) ^ R)) *
        (∑ u : Fin R → {x // x ∈ F},
          (1 / (V.card : ℝ)) * ∑ fb ∈ V, g (rejPick V R (fun r => (u r).1) fb)) =
      (1 / (V.card : ℝ)) * ∑ x ∈ V, g x
  | 0 => by
    simp only [pow_zero, div_one, one_mul, rejPick]
    have hUniq : (Finset.univ : Finset (Fin 0 → {x // x ∈ F})).card = 1 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    rw [Finset.sum_const, hUniq, one_smul]
  | R + 1 => by
    have hVPos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hVNe.card_pos
    have hFNe : F.Nonempty := hVNe.mono hVF
    have hFPos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFNe.card_pos
    have hIH := finite_rejection_sampler_exact_unif F V hVF hVNe g R
    -- Split `u : Fin (R + 1) → F` into `(u 0, fun r => u r.succ)` via `Fin.consEquiv`!
    let eSplit : ({x // x ∈ F} × (Fin R → {x // x ∈ F})) ≃ (Fin (R + 1) → {x // x ∈ F}) :=
      Fin.consEquiv (fun _ => {x // x ∈ F})
    have hSumSplit :
        (∑ u : Fin (R + 1) → {x // x ∈ F},
          (1 / (V.card : ℝ)) * ∑ fb ∈ V, g (rejPick V (R + 1) (fun r => (u r).1) fb)) =
        ∑ u0 : {x // x ∈ F}, ∑ ut : Fin R → {x // x ∈ F},
          (1 / (V.card : ℝ)) * ∑ fb ∈ V,
            g (if u0.1 ∈ V then u0.1 else rejPick V R (fun r => (ut r).1) fb) := by
      rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u0 _ => Finset.sum_congr rfl fun ut _ => ?_
      congr 1; refine Finset.sum_congr rfl fun fb _ => ?_
      conv_lhs => unfold rejPick
      dsimp only
      have h0 : (eSplit (u0, ut) 0).1 = u0.1 := rfl
      have hTail : (fun r : Fin R => (eSplit (u0, ut) r.succ).1) = (fun r => (ut r).1) := by
        funext r; dsimp only [eSplit]; simp
      simp only [h0, hTail]
    rw [hSumSplit]
    have hInner : ∀ u0 : {x // x ∈ F},
        (1 / ((F.card : ℝ) ^ R)) *
          (∑ ut : Fin R → {x // x ∈ F},
            (1 / (V.card : ℝ)) * ∑ fb ∈ V,
              g (if u0.1 ∈ V then u0.1 else rejPick V R (fun r => (ut r).1) fb)) =
        if u0.1 ∈ V then g u0.1 else (1 / (V.card : ℝ)) * ∑ x ∈ V, g x := by
      intro u0
      by_cases hu0 : u0.1 ∈ V
      · simp only [hu0, ↓reduceIte]
        have hCardFun : (Fintype.card (Fin R → {x // x ∈ F}) : ℝ) = (F.card : ℝ) ^ R := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
        have hVSum : (1 / (V.card : ℝ)) * ∑ _fb ∈ V, g u0.1 = g u0.1 := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hVPos.ne']
        simp_rw [hVSum]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCardFun]
        field_simp [hFPos.ne']
      · simp only [hu0, ↓reduceIte]
        exact hIH
    have hPowSplit : (1 / ((F.card : ℝ) ^ (R + 1))) = (1 / (F.card : ℝ)) * (1 / ((F.card : ℝ) ^ R)) := by
      rw [pow_succ]; field_simp [hFPos.ne']
    rw [hPowSplit, mul_assoc, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun u0 _ => hInner u0]
    have hCoeSum :
        (∑ u0 : {x // x ∈ F}, if u0.1 ∈ V then g u0.1 else (1 / (V.card : ℝ)) * ∑ x ∈ V, g x) =
        ∑ u0 ∈ F, if u0 ∈ V then g u0 else (1 / (V.card : ℝ)) * ∑ x ∈ V, g x :=
      Finset.sum_coe_sort F (fun u0 => if u0 ∈ V then g u0 else (1 / (V.card : ℝ)) * ∑ x ∈ V, g x)
    rw [hCoeSum]
    have hSplitF := (Finset.sum_filter_add_sum_filter_not F (fun u0 => u0 ∈ V)
      (fun u0 => if u0 ∈ V then g u0 else (1 / (V.card : ℝ)) * ∑ x ∈ V, g x)).symm
    rw [hSplitF]
    have hInV : F.filter (fun u0 => u0 ∈ V) = V := by
      ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hVF h, h⟩⟩
    have hOutV : F.filter (fun u0 => u0 ∉ V) = F \ V := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]
    have hPart1 : (∑ u0 ∈ F.filter (fun u0 => u0 ∈ V),
          if u0 ∈ V then g u0 else (1 / (V.card : ℝ)) * ∑ x ∈ V, g x) = ∑ x ∈ V, g x := by
      rw [hInV]
      refine Finset.sum_congr rfl fun x hx => if_pos hx
    have hPart2 : (∑ u0 ∈ F.filter (fun u0 => u0 ∉ V),
          if u0 ∈ V then g u0 else (1 / (V.card : ℝ)) * ∑ x ∈ V, g x) =
        (((F.card : ℝ) - (V.card : ℝ)) / (V.card : ℝ)) * ∑ x ∈ V, g x := by
      rw [hOutV]
      have hSimp : (∑ u0 ∈ F \ V, if u0 ∈ V then g u0 else (1 / (V.card : ℝ)) * ∑ x ∈ V, g x) =
          ∑ _u0 ∈ F \ V, ((1 / (V.card : ℝ)) * ∑ x ∈ V, g x) :=
        Finset.sum_congr rfl fun u0 hu0 => if_neg (Finset.mem_sdiff.mp hu0).2
      rw [hSimp, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hVF,
          Nat.cast_sub (Finset.card_le_card hVF)]
      ring
    rw [hPart1, hPart2]
    field_simp [hFPos.ne', hVPos.ne']
    ring

/-- **EXACT FINITE REJECTION-SAMPLER EXHAUSTION PROBABILITY**:
    For `V ⊆ F` (`F.Nonempty`), the probability that all `R` independent `Unif(F)` proposals miss `V`
    is EXACTLY `(1 - |V| / |F|)^R`! -/
theorem finite_rejection_sampler_miss_prob {P : Type*} [DecidableEq P]
    (F V : Finset P) (hVF : V ⊆ F) (hFNe : F.Nonempty) (R : ℕ) :
    (1 / ((F.card : ℝ) ^ R)) *
      (∑ u : Fin R → {x // x ∈ F}, if ∀ r : Fin R, (u r).1 ∉ V then (1 : ℝ) else 0) =
    (1 - (V.card : ℝ) / (F.card : ℝ)) ^ R := by
  have hFPos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFNe.card_pos
  have hProd : ∀ u : Fin R → {x // x ∈ F},
      (if ∀ r : Fin R, (u r).1 ∉ V then (1 : ℝ) else 0) =
      ∏ r : Fin R, (if (u r).1 ∉ V then (1 : ℝ) else 0) := fun u => by
    by_cases h : ∀ r : Fin R, (u r).1 ∉ V
    · rw [if_pos h, Finset.prod_eq_one (fun r _ => if_pos (h r))]
    · rw [if_neg h]; push Not at h; rcases h with ⟨r, hr⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ r) (if_neg (not_not.mpr hr))).symm
  simp_rw [hProd]
  rw [← Fintype.prod_sum (fun _ : Fin R => fun x : {x // x ∈ F} => if x.1 ∉ V then (1 : ℝ) else 0)]
  have hOneStep : (∑ x : {x // x ∈ F}, if x.1 ∉ V then (1 : ℝ) else 0) = (F.card : ℝ) - (V.card : ℝ) := by
    rw [Finset.sum_coe_sort F (fun x => if x ∉ V then (1 : ℝ) else 0),
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hEq : F.filter (fun x => x ∉ V) = F \ V := by ext x; simp [Finset.mem_sdiff]
    rw [hEq, Finset.card_sdiff_of_subset hVF, Nat.cast_sub (Finset.card_le_card hVF)]
  simp_rw [hOneStep]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hSub : 1 - (V.card : ℝ) / (F.card : ℝ) = ((F.card : ℝ) - (V.card : ℝ)) / (F.card : ℝ) := by
    field_simp [hFPos.ne']
  rw [hSub, div_pow]; ring

/-! ### 2. Exact Finite Bernoulli-Grid Single-Firing Symmetry & Disjoint `(ξ^-, δ)` Split -/

/-- Exact probability that site `x : F` is the UNIQUE firing bit under i.i.d. `Bernoulli(p)` on `F`! -/
theorem bernProd_singleFire_prob_eq {F : Type*} [Fintype F] [DecidableEq F]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : F) :
    (bernProdSpace (fun _ : F => p) (fun _ => hp0) (fun _ => hp1)).probOf
      (fun bits => bits x = true ∧ ∀ y : F, y ≠ x → bits y = false) =
    p * (1 - p) ^ (Fintype.card F - 1) := by
  let b0 : F → Bool := fun y => decide (y = x)
  have hUnique : ∀ bits : F → Bool,
      (bits x = true ∧ ∀ y : F, y ≠ x → bits y = false) ↔ bits = b0 := by
    intro bits
    constructor
    · rintro ⟨hx, hRest⟩
      funext y
      dsimp only [b0]
      by_cases hy : y = x
      · subst hy; simp [hx]
      · simp [hy, hRest y hy]
    · rintro rfl
      refine ⟨by simp [b0], fun y hy => by simp [b0, hy]⟩
  unfold FinProbSpace.probOf
  simp_rw [hUnique]
  rw [Finset.sum_ite_eq' Finset.univ b0]
  simp only [Finset.mem_univ, ↓reduceIte]
  change bernWeight (fun _ : F => p) b0 = p * (1 - p) ^ (Fintype.card F - 1)
  unfold bernWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
  have hxT : (if b0 x then p else 1 - p) = p := by simp [b0]
  have hRest : (∏ y ∈ Finset.univ.erase x, if b0 y then p else 1 - p) =
      (1 - p) ^ (Fintype.card F - 1) := by
    have hEach : ∀ y ∈ Finset.univ.erase x, (if b0 y then p else 1 - p) = 1 - p := fun y hy => by
      have hne : y ≠ x := Finset.ne_of_mem_erase hy
      simp [b0, hne]
    rw [Finset.prod_congr rfl hEach, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  rw [hxT, hRest]

/-- Total single-firing probability on `F`: `|F| * p * (1 - p)^(|F| - 1)` (exact sum of `|F|` equal atoms!). -/
theorem bernProd_anySingleFire_prob_eq {F : Type*} [Fintype F] [DecidableEq F]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernProdSpace (fun _ : F => p) (fun _ => hp0) (fun _ => hp1)).probOf
      (fun bits => ∃ x : F, bits x = true ∧ ∀ y : F, y ≠ x → bits y = false) =
    (Fintype.card F : ℝ) * (p * (1 - p) ^ (Fintype.card F - 1)) := by
  let μ := bernProdSpace (fun _ : F => p) (fun _ => hp0) (fun _ => hp1)
  have hDisj : ∀ bits : F → Bool,
      (if ∃ x : F, bits x = true ∧ ∀ y : F, y ≠ x → bits y = false then μ.prob bits else 0) =
      ∑ x : F, if bits x = true ∧ ∀ y : F, y ≠ x → bits y = false then μ.prob bits else 0 := by
    intro bits
    by_cases hEx : ∃ x : F, bits x = true ∧ ∀ y : F, y ≠ x → bits y = false
    · rw [if_pos hEx]
      rcases hEx with ⟨x₀, hx₀⟩
      rw [Finset.sum_eq_single x₀]
      · rw [if_pos hx₀]
      · intro x _ hne
        rw [if_neg]
        intro hx
        have hF := hx₀.2 x hne
        rw [hx.1] at hF; cases hF
      · intro hAbs; exact (hAbs (Finset.mem_univ x₀)).elim
    · rw [if_neg hEx]
      symm
      exact Finset.sum_eq_zero fun x _ => if_neg fun hx => hEx ⟨x, hx⟩
  unfold FinProbSpace.probOf
  trans (∑ bits : F → Bool, ∑ x : F,
      if bits x = true ∧ ∀ y : F, y ≠ x → bits y = false then μ.prob bits else 0)
  · refine Finset.sum_congr rfl fun bits _ => ?_
    rw [← hDisj bits]
    dsimp only
    split_ifs <;> first | rfl | contradiction
  rw [Finset.sum_comm]
  have hEach : ∀ x : F,
      (∑ bits : F → Bool, if bits x = true ∧ ∀ y : F, y ≠ x → bits y = false then μ.prob bits else 0) =
      p * (1 - p) ^ (Fintype.card F - 1) := fun x => by
    rw [← bernProd_singleFire_prob_eq hp0 hp1 x]
    unfold FinProbSpace.probOf
    refine Finset.sum_congr rfl fun bits _ => ?_
    dsimp only
    split_ifs <;> first | rfl | contradiction
  simp_rw [hEach]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Helper: site-wise OR of `L` independent `Bernoulli(p)` bits has exact probability `1 - (1 - p)^L`! -/
lemma sum_bernWeight_or_eq {L : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (∑ col : Fin L → Bool,
      bernWeight (fun _ : Fin L => p) col *
        (if decide (∃ t : Fin L, col t = true) = b then (1 : ℝ) else 0)) =
    if b then 1 - (1 - p) ^ L else (1 - p) ^ L := by
  have hAllFalse :
      (∑ col : Fin L → Bool,
        bernWeight (fun _ : Fin L => p) col *
          (if decide (∃ t : Fin L, col t = true) = false then (1 : ℝ) else 0)) = (1 - p) ^ L := by
    have hIff : ∀ col : Fin L → Bool,
        (decide (∃ t : Fin L, col t = true) = false) ↔ col = (fun _ => false) := fun col => by
      simp only [decide_eq_false_iff_not, not_exists, Bool.not_eq_true]
      constructor
      · intro h; funext t; exact h t
      · rintro rfl t; rfl
    simp_rw [hIff]
    have hSimp : (∑ col : Fin L → Bool,
        bernWeight (fun _ : Fin L => p) col * (if col = (fun _ => false) then (1 : ℝ) else 0)) =
        bernWeight (fun _ : Fin L => p) (fun _ => false) := by
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp
      · intro col _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hSimp]; unfold bernWeight
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  cases b
  · simpa using hAllFalse
  · have hSum1 :
        (∑ col : Fin L → Bool,
          bernWeight (fun _ : Fin L => p) col *
            (if decide (∃ t : Fin L, col t = true) = true then (1 : ℝ) else 0)) +
        (∑ col : Fin L → Bool,
          bernWeight (fun _ : Fin L => p) col *
            (if decide (∃ t : Fin L, col t = true) = false then (1 : ℝ) else 0)) = 1 := by
      rw [← Finset.sum_add_distrib]
      trans (∑ col : Fin L → Bool, bernWeight (fun _ : Fin L => p) col)
      · refine Finset.sum_congr rfl fun col _ => ?_
        cases decide (∃ t : Fin L, col t = true) <;> simp
      · exact sum_bernWeight _
    simp only [↓reduceIte]; linarith

/-- **EXACT INDEPENDENT BERNOULLI PUSHFORWARD OF SITE-WISE OR ON A FINITE `L × F` BERNOULLI GRID**:
    On `bernProdSpace (fun _ : F × Fin L => p)`, projecting by the site-wise OR
    `π_or grid x := decide (∃ t : Fin L, grid (x, t) = true)` yields the **EXACT** independent
    product measure `bernProdSpace (fun _ : F => 1 - (1 - p)^L)`! -/
theorem bernGrid_or_pushforward_eq_bernProd {F : Type*} [Fintype F] [DecidableEq F]
    (L : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q : ℝ := 1 - (1 - p) ^ L
    have hq0 : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith))
    have hq1 : q ≤ 1 := sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hp1) L)
    let π_or : (F × Fin L → Bool) → (F → Bool) := fun grid x => decide (∃ t : Fin L, grid (x, t) = true)
    ∀ E : (F → Bool) → Prop,
      (bernProdSpace (fun _ : F × Fin L => p) (fun _ => hp0) (fun _ => hp1)).probOf (fun g => E (π_or g)) =
      (bernProdSpace (fun _ : F => q) (fun _ => hq0) (fun _ => hq1)).probOf E := by
  intro q hq0 hq1 π_or E
  -- Prove exact atom-by-atom pushforward equality for every `ξ : F → Bool`!
  have hAtom : ∀ ξ : F → Bool,
      (∑ g : F × Fin L → Bool, if π_or g = ξ then bernWeight (fun _ : F × Fin L => p) g else 0) =
      bernWeight (fun _ : F => q) ξ := by
    intro ξ
    -- Equiv `(F → Fin L → Bool) ≃ (F × Fin L → Bool)`!
    let eCur : (F → Fin L → Bool) ≃ (F × Fin L → Bool) := (Equiv.curry F (Fin L) Bool).symm
    rw [← Equiv.sum_comp eCur]
    have hFac : ∀ G : F → Fin L → Bool,
        (if π_or (eCur G) = ξ then bernWeight (fun _ : F × Fin L => p) (eCur G) else 0) =
        ∏ x : F, bernWeight (fun _ : Fin L => p) (G x) *
          (if decide (∃ t : Fin L, G x t = true) = ξ x then (1 : ℝ) else 0) := by
      intro G
      have hW : bernWeight (fun _ : F × Fin L => p) (eCur G) =
          ∏ x : F, bernWeight (fun _ : Fin L => p) (G x) := by
        unfold bernWeight
        rw [Fintype.prod_prod_type]
        rfl
      rw [Finset.prod_mul_distrib, ← hW]
      by_cases hEq : π_or (eCur G) = ξ
      · rw [if_pos hEq]
        have hP1 : (∏ x : F, if decide (∃ t : Fin L, G x t = true) = ξ x then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun x _ => if_pos (congrFun hEq x)
        rw [hP1, mul_one]
      · rw [if_neg hEq]
        have hEx : ∃ x : F, decide (∃ t : Fin L, G x t = true) ≠ ξ x := by
          by_contra hAll; push Not at hAll; exact hEq (funext hAll)
        rcases hEx with ⟨x₀, hx₀⟩
        have hP0 : (∏ x : F, if decide (∃ t : Fin L, G x t = true) = ξ x then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ x₀) (if_neg hx₀)
        rw [hP0, mul_zero]
    simp_rw [hFac]
    rw [← Fintype.prod_sum (fun x : F => fun col : Fin L → Bool =>
      bernWeight (fun _ : Fin L => p) col * (if decide (∃ t : Fin L, col t = true) = ξ x then (1 : ℝ) else 0))]
    change (∏ x : F, ∑ col : Fin L → Bool,
        bernWeight (fun _ : Fin L => p) col *
          (if decide (∃ t : Fin L, col t = true) = ξ x then (1 : ℝ) else 0)) =
      ∏ x : F, if ξ x = true then q else 1 - q
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [sum_bernWeight_or_eq hp0 hp1 (ξ x)]
    cases ξ x <;> simp [q]
  unfold FinProbSpace.probOf
  change (∑ g : F × Fin L → Bool, if E (π_or g) then bernWeight (fun _ : F × Fin L => p) g else 0) =
    ∑ ξ : F → Bool, if E ξ then bernWeight (fun _ : F => q) ξ else 0
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π_or)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  by_cases hE : E ξ
  · rw [if_pos hE]
    have hFibEq : (∑ g ∈ Finset.univ.filter (fun g => π_or g = ξ),
          if E (π_or g) then bernWeight (fun _ : F × Fin L => p) g else 0) =
        ∑ g : F × Fin L → Bool, if π_or g = ξ then bernWeight (fun _ : F × Fin L => p) g else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : π_or g = ξ
      · rw [if_pos hg, if_pos hg, hg, if_pos hE]
      · rw [if_neg hg, if_neg hg]
    rw [hFibEq, hAtom ξ]
  · rw [if_neg hE]
    exact Finset.sum_eq_zero fun g hg => by
      have hgEq : π_or g = ξ := (Finset.mem_filter.mp hg).2
      rw [hgEq, if_neg hE]

/-! ### 3. Exact One-Step Rejection-Coupled `fullThreeBandTrans` Identity -/

/-- **EXACT ONE-STEP REJECTION-COUPLED IDENTITY FOR `fullThreeBandTrans`**:
    On any non-aborted state `st` with `st.openSet ⊆ st₀.openSet` and all active cells nonempty,
    replacing `Unif(st.openSet ∩ cellPts c)` inside `fullThreeBandTrans` by `R` independent
    frozen `Unif(st₀.openSet ∩ cellPts c)` proposals + fallback `Unif(st.openSet ∩ cellPts c)`
    via `rejPick` reproduces `∑ next, fullThreeBandTrans spec k st next * f next` **IDENTICALLY**! -/
theorem fullThreeBandTrans_rejection_coupled_exact
    {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k R : ℕ)
    (st₀ st : FullProcessState n L_idx)
    (hNotAb : st.aborted = false)
    (hSubOpen : st.openSet ⊆ st₀.openSet)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (f : FullProcessState n L_idx → ℝ) :
    (∑ next : FullProcessState n L_idx, fullThreeBandTrans spec k st next * f next) =
      ∑ c ∈ spec.A_cur k,
        spec.pCell k c *
          ((1 / (((st₀.openSet ∩ spec.cellPts c).card : ℝ) ^ R)) *
            ∑ u : Fin R → {x // x ∈ st₀.openSet ∩ spec.cellPts c},
              (1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
                ∑ fb ∈ st.openSet ∩ spec.cellPts c,
                  ∑ virtCoins : L_idx → Bool,
                    bernWeight (pVirtOfState spec k st) virtCoins *
                      ∑ thinCoins : (Fin n × Fin n) → Bool,
                        bernWeight (pThinOfState spec k st) thinCoins *
                          f (stepFromCoins spec.linePts st
                              (rejPick (st.openSet ∩ spec.cellPts c) R (fun r => (u r).1) fb)
                              virtCoins thinCoins)) := by
  rw [sum_fullThreeBandTrans_mul spec k st hNotAb hNonempty f]
  refine Finset.sum_congr rfl fun c hc => ?_
  apply congrArg (spec.pCell k c * ·)
  have hVF : st.openSet ∩ spec.cellPts c ⊆ st₀.openSet ∩ spec.cellPts c :=
    Finset.inter_subset_inter_right hSubOpen
  have hVNe : (st.openSet ∩ spec.cellPts c).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero (hNonempty c hc))
  let g : (Fin n × Fin n) → ℝ := fun w =>
    ∑ virtCoins : L_idx → Bool,
      bernWeight (pVirtOfState spec k st) virtCoins *
        ∑ thinCoins : (Fin n × Fin n) → Bool,
          bernWeight (pThinOfState spec k st) thinCoins *
            f (stepFromCoins spec.linePts st w virtCoins thinCoins)
  exact (finite_rejection_sampler_exact_unif (st₀.openSet ∩ spec.cellPts c)
    (st.openSet ∩ spec.cellPts c) hVF hVNe g R).symm

/-- **ONE-STEP REJECTION-SAMPLER EXHAUSTION BOUND**:
    Whenever every active cell `c ∈ A_cur k` retains at least fraction `ρ_min ∈ [0, 1]` of its
    frozen open set `F c := st₀.openSet ∩ cellPts c`, the probability that all `R` frozen
    proposals miss `st.openSet ∩ cellPts c` is `≤ (1 - ρ_min)^R`! -/
theorem fullThreeBandTrans_rejection_exhaust_prob_le
    {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k R : ℕ)
    (st₀ st : FullProcessState n L_idx) {ρ_min : ℝ} (hρ0 : 0 ≤ ρ_min) (hρ1 : ρ_min ≤ 1)
    (hSubOpen : st.openSet ⊆ st₀.openSet)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (hRatio : ∀ c ∈ spec.A_cur k,
      ρ_min * ((st₀.openSet ∩ spec.cellPts c).card : ℝ) ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) :
    (∑ c ∈ spec.A_cur k,
      spec.pCell k c *
        ((1 / (((st₀.openSet ∩ spec.cellPts c).card : ℝ) ^ R)) *
          ∑ u : Fin R → {x // x ∈ st₀.openSet ∩ spec.cellPts c},
            if ∀ r : Fin R, (u r).1 ∉ st.openSet ∩ spec.cellPts c then (1 : ℝ) else 0)) ≤
    (1 - ρ_min) ^ R := by
  have hEach : ∀ c ∈ spec.A_cur k,
      spec.pCell k c *
        ((1 / (((st₀.openSet ∩ spec.cellPts c).card : ℝ) ^ R)) *
          ∑ u : Fin R → {x // x ∈ st₀.openSet ∩ spec.cellPts c},
            if ∀ r : Fin R, (u r).1 ∉ st.openSet ∩ spec.cellPts c then (1 : ℝ) else 0) ≤
      spec.pCell k c * (1 - ρ_min) ^ R := by
    intro c hc
    have hVF : st.openSet ∩ spec.cellPts c ⊆ st₀.openSet ∩ spec.cellPts c :=
      Finset.inter_subset_inter_right hSubOpen
    have hVNe : (st.openSet ∩ spec.cellPts c).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero (hNonempty c hc))
    have hFNe : (st₀.openSet ∩ spec.cellPts c).Nonempty := hVNe.mono hVF
    have hFPos : (0 : ℝ) < ((st₀.openSet ∩ spec.cellPts c).card : ℝ) := Nat.cast_pos.mpr hFNe.card_pos
    rw [finite_rejection_sampler_miss_prob _ _ hVF hFNe R]
    refine mul_le_mul_of_nonneg_left ?_ (spec.hp0 k c hc)
    have hFracGe : ρ_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ) /
        ((st₀.openSet ∩ spec.cellPts c).card : ℝ) := (le_div_iff₀ hFPos).mpr (hRatio c hc)
    have hFracLe1 : ((st.openSet ∩ spec.cellPts c).card : ℝ) /
        ((st₀.openSet ∩ spec.cellPts c).card : ℝ) ≤ 1 :=
      (div_le_one hFPos).mpr (Nat.cast_le.mpr (Finset.card_le_card hVF))
    exact pow_le_pow_left₀ (by linarith) (by linarith) R
  calc _ ≤ ∑ c ∈ spec.A_cur k, spec.pCell k c * (1 - ρ_min) ^ R := Finset.sum_le_sum hEach
    _ = (∑ c ∈ spec.A_cur k, spec.pCell k c) * (1 - ρ_min) ^ R := (Finset.sum_mul _ _ _).symm
    _ = (1 - ρ_min) ^ R := by rw [spec.hpSum k, one_mul]

/-! ### 4. Auxiliary Finite Coupling-Space Lift of Theorem 8.5 (`concretePaperSpecFull_frozenWindow_tail_coupled`) -/

/-- **Auxiliary-Space Kim–Vu Frozen Coupling with Explicit Exhaustion Event `FailCoup`**:
    Lifts `FrozenCoupling.frozen_coupling_independent_split_prob` to an arbitrary finite coupling
    space `(Ω_coup, μ_coup)` pushing forward to `μ_real` via `π_traj`, allowing an explicit
    coupling-exhaustion event `FailCoup` (`μ_coup.probOf FailCoup ≤ p_coup`)! -/
theorem frozen_coupling_independent_split_prob_coupled
    {Ω_real Ω_coup : Type*} [Fintype Ω_real] [Fintype Ω_coup]
    (μ_real : FinProbSpace Ω_real) (μ_coup : FinProbSpace Ω_coup)
    (π_traj : Ω_coup → Ω_real)
    (hPresTraj : ∀ E : Ω_real → Prop, μ_coup.probOf (fun ω_c => E (π_traj ω_c)) = μ_real.probOf E)
    (FailCoup : Ω_coup → Prop) {p_coup : ℝ}
    (hFailLe : μ_coup.probOf FailCoup ≤ p_coup)
    {N_hi N_lo K_loss : ℕ}
    (p_hi : Fin N_hi → ℝ) (hphi0 : ∀ i, 0 ≤ p_hi i) (hphi1 : ∀ i, p_hi i ≤ 1)
    (p_lo : Fin N_lo → ℝ) (hplo0 : ∀ i, 0 ≤ p_lo i) (hplo1 : ∀ i, p_lo i ≤ 1)
    (π_hi : Ω_coup → (Fin N_hi → Bool))
    (π_lo : Ω_coup → (Fin N_lo → Bool))
    (hPresHi : ∀ E : (Fin N_hi → Bool) → Prop,
      μ_coup.probOf (fun ω_c => E (π_hi ω_c)) = (bernProdSpace p_hi hphi0 hphi1).probOf E)
    (hPresLo : ∀ E : (Fin N_lo → Bool) → Prop,
      μ_coup.probOf (fun ω_c => E (π_lo ω_c)) = (bernProdSpace p_lo hplo0 hplo1).probOf E)
    (d : ℕ)
    (H_hi : Fin 3 → Finset (Finset (Fin N_hi))) (w_hi : Fin 3 → Finset (Fin N_hi) → ℝ)
    (H_lo : Fin (K_loss + 1) → Finset (Finset (Fin N_lo))) (w_lo : Fin (K_loss + 1) → Finset (Fin N_lo) → ℝ)
    (hw_hi : ∀ r, ∀ e ∈ H_hi r, 0 ≤ w_hi r e)
    (hDeg_hi : ∀ r, ∀ e ∈ H_hi r, e.card ≤ d)
    (hw_lo : ∀ r, ∀ e ∈ H_lo r, 0 ≤ w_lo r e)
    (hDeg_lo : ∀ r, ∀ e ∈ H_lo r, e.card ≤ d)
    (E_hi E'_hi : Fin 3 → ℝ) (E_lo E'_lo : Fin (K_loss + 1) → ℝ) {lam dev : ℝ}
    (hE'0_hi : ∀ r, 0 ≤ E'_hi r) (hE'E_hi : ∀ r, E'_hi r ≤ E_hi r)
    (hE'0_lo : ∀ r, 0 ≤ E'_lo r) (hE'E_lo : ∀ r, E'_lo r ≤ E_lo r)
    (hLam : 1 ≤ lam)
    (hE0_hi : ∀ r, partialExpect p_hi (H_hi r) (w_hi r) ∅ ≤ E_hi r)
    (hE'_hi : ∀ r, ∀ A : Finset (Fin N_hi), A.Nonempty → partialExpect p_hi (H_hi r) (w_hi r) A ≤ E'_hi r)
    (hE0_lo : ∀ r, partialExpect p_lo (H_lo r) (w_lo r) ∅ ≤ E_lo r)
    (hE'_lo : ∀ r, ∀ A : Finset (Fin N_lo), A.Nonempty → partialExpect p_lo (H_lo r) (w_lo r) A ≤ E'_lo r)
    (hDev_hi : ∀ r, kvConst d * Real.sqrt (E_hi r * E'_hi r) * lam ^ d ≤ dev)
    (hDev_lo : ∀ r, kvConst d * Real.sqrt (E_lo r * E'_lo r) * lam ^ d ≤ dev)
    (V_star : Ω_real → ℝ) (Good : Ω_real → Prop)
    {v ε_mean ε_exc ε_D : ℝ}
    (hMeanHi : |((bernProdSpace p_hi hphi0 hphi1).expect (hypergraphPoly (H_hi 0) (w_hi 0))) - v| ≤ ε_mean)
    (hExc : (bernProdSpace p_hi hphi0 hphi1).expect (hypergraphPoly (H_hi 1) (w_hi 1)) +
            (bernProdSpace p_hi hphi0 hphi1).expect (hypergraphPoly (H_hi 2) (w_hi 2)) ≤ ε_exc)
    (hMeanLo : |((bernProdSpace p_lo hplo0 hplo1).expect (hypergraphPoly (H_lo 0) (w_lo 0))) - v| ≤ ε_mean)
    (hErrD : (∑ j : Fin K_loss,
              (bernProdSpace p_lo hplo0 hplo1).expect (hypergraphPoly (H_lo j.succ) (w_lo j.succ))) ≤ ε_D)
    (hSandHi : ∀ ω_c, Good (π_traj ω_c) → ¬ FailCoup ω_c →
      V_star (π_traj ω_c) ≤ hypergraphPoly (H_hi 0) (w_hi 0) (π_hi ω_c) +
                            hypergraphPoly (H_hi 1) (w_hi 1) (π_hi ω_c) +
                            hypergraphPoly (H_hi 2) (w_hi 2) (π_hi ω_c))
    (hSandLo : ∀ ω_c, Good (π_traj ω_c) → ¬ FailCoup ω_c →
      hypergraphPoly (H_lo 0) (w_lo 0) (π_lo ω_c) -
        (∑ j : Fin K_loss, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (π_lo ω_c)) ≤
      V_star (π_traj ω_c)) :
    μ_real.probOf (fun ω => Good ω ∧
        ε_mean + max ε_exc ε_D + max 3 ((K_loss : ℝ) + 1) * dev < |V_star ω - v|) ≤
      p_coup +
      6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) +
      2 * ((K_loss : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam) := by
  set tol : ℝ := ε_mean + max ε_exc ε_D + max 3 ((K_loss : ℝ) + 1) * dev
  have hKV := frozen_coupling_independent_split_prob μ_coup
    p_hi hphi0 hphi1 p_lo hplo0 hplo1 π_hi π_lo hPresHi hPresLo d
    H_hi w_hi H_lo w_lo hw_hi hDeg_hi hw_lo hDeg_lo
    E_hi E'_hi E_lo E'_lo hE'0_hi hE'E_hi hE'0_lo hE'E_lo hLam
    hE0_hi hE'_hi hE0_lo hE'_lo hDev_hi hDev_lo
    (fun ω_c => V_star (π_traj ω_c)) (fun ω_c => Good (π_traj ω_c) ∧ ¬ FailCoup ω_c)
    hMeanHi hExc hMeanLo hErrD
    (fun ω_c ⟨hG, hNF⟩ => hSandHi ω_c hG hNF)
    (fun ω_c ⟨hG, hNF⟩ => hSandLo ω_c hG hNF)
  have hSplit :
      μ_coup.probOf (fun ω_c => Good (π_traj ω_c) ∧ tol < |V_star (π_traj ω_c) - v|) ≤
      μ_coup.probOf FailCoup +
      μ_coup.probOf (fun ω_c => (Good (π_traj ω_c) ∧ ¬ FailCoup ω_c) ∧ tol < |V_star (π_traj ω_c) - v|) := by
    refine le_trans (μ_coup.probOf_mono ?_) (μ_coup.probOf_or_le _ _)
    intro ω_c ⟨hG, hDev⟩
    by_cases hF : FailCoup ω_c
    · exact Or.inl hF
    · exact Or.inr ⟨⟨hG, hF⟩, hDev⟩
  rw [← hPresTraj (fun ω => Good ω ∧ tol < |V_star ω - v|)]
  linarith

/-- **UPGRADED CONCRETE FROZEN-WINDOW REJECTION-SAMPLING TAIL ON `concretePaperSpecFull` (Theorem 8.5)**:
    Uses an arbitrary auxiliary finite coupling space `(Ω_coup, μ_coup, π_traj, π_hi, π_lo, FailCoup)`
    on each good `ℱ_{k₀ r}`-fiber `condPrefixProbSpace μ (k₀ r) pref₀ hPos` (directly supporting our
    exact finite rejection sampler + Bernoulli-grid single-firing coupling with ZERO TV error)! -/
theorem concretePaperSpecFull_frozenWindow_tail_coupled
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι_win : Type*} [Fintype ι_win]
    (k₀ k₁ : ι_win → Fin (N + 1))
    (hkLt : ∀ r : ι_win, k₀ r < k₁ r)
    (V_pref : (r : ι_win) → (Fin ((k₁ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (v_ref : ι_win → ℝ)
    {N_hi N_lo K_loss d : ℕ} {lam p_coup : ℝ}
    (hLam : 1 ≤ lam) (hpCoup0 : 0 ≤ p_coup)
    (ε_mean ε_exc ε_D dev : ι_win → ℝ)
    (hCoupling : ∀ (r : ι_win)
      (pref₀ : Fin ((k₀ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      (∀ j : Fin (N + 1), (hj : j ≤ k₀ r) →
        ¬ rStop j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      ∀ (hPos : 0 < prefixFiberProb μ (k₀ r) pref₀),
        let μ_c := condPrefixProbSpace μ (k₀ r) pref₀ hPos
        ∃ (Ω_coup : Type) (_ : Fintype Ω_coup) (μ_coup : FinProbSpace Ω_coup)
          (π_traj : Ω_coup → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)))
          (FailCoup : Ω_coup → Prop)
          (p_hi : Fin N_hi → ℝ) (hphi0 : ∀ i, 0 ≤ p_hi i) (hphi1 : ∀ i, p_hi i ≤ 1)
          (p_lo : Fin N_lo → ℝ) (hplo0 : ∀ i, 0 ≤ p_lo i) (hplo1 : ∀ i, p_lo i ≤ 1)
          (π_hi : Ω_coup → (Fin N_hi → Bool))
          (π_lo : Ω_coup → (Fin N_lo → Bool))
          (H_hi : Fin 3 → Finset (Finset (Fin N_hi))) (w_hi : Fin 3 → Finset (Fin N_hi) → ℝ)
          (H_lo : Fin (K_loss + 1) → Finset (Finset (Fin N_lo))) (w_lo : Fin (K_loss + 1) → Finset (Fin N_lo) → ℝ)
          (E_hi E'_hi : Fin 3 → ℝ) (E_lo E'_lo : Fin (K_loss + 1) → ℝ),
          (∀ E, μ_coup.probOf (fun ω_c => E (π_traj ω_c)) = μ_c.probOf E) ∧
          μ_coup.probOf FailCoup ≤ p_coup ∧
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
          (∀ ω_c, (k₁ r).1 ≤ prefixStop rStop (π_traj ω_c) → ¬ FailCoup ω_c →
            V_pref r (pathPrefix (π_traj ω_c) (k₁ r)) ≤
              hypergraphPoly (H_hi 0) (w_hi 0) (π_hi ω_c) +
              hypergraphPoly (H_hi 1) (w_hi 1) (π_hi ω_c) +
              hypergraphPoly (H_hi 2) (w_hi 2) (π_hi ω_c)) ∧
          (∀ ω_c, (k₁ r).1 ≤ prefixStop rStop (π_traj ω_c) → ¬ FailCoup ω_c →
            hypergraphPoly (H_lo 0) (w_lo 0) (π_lo ω_c) -
              (∑ j : Fin K_loss, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (π_lo ω_c)) ≤
              V_pref r (pathPrefix (π_traj ω_c) (k₁ r)))) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let tol : ι_win → ℝ := fun r =>
      ε_mean r + max (ε_exc r) (ε_D r) + max 3 ((K_loss : ℝ) + 1) * dev r
    let rWin := ruleFrozenWindow k₁ V_pref v_ref tol
    μ.probOf (fun ω => prefixStop rWin ω ≤ N ∧ prefixStop rWin ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι_win : ℝ) *
        (p_coup +
         6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) +
         2 * ((K_loss : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam)) := by
  intro spec μ tol rWin
  set B_kv : ℝ :=
    p_coup +
    6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) +
    2 * ((K_loss : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam)
  have hB0 : 0 ≤ B_kv := by dsimp only [B_kv]; positivity
  let GoodPref : (r : ι_win) → (Fin ((k₀ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
    fun r pref₀ => ∀ j : Fin (N + 1), (hj : j ≤ k₀ r) →
      ¬ rStop j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)
  have hSub :
      μ.probOf (fun ω => prefixStop rWin ω ≤ N ∧ prefixStop rWin ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => ∃ r : ι_win,
        GoodPref r (pathPrefix ω (k₀ r)) ∧
        ((k₁ r).1 ≤ prefixStop rStop ω ∧ tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r|)) := by
    refine μ.probOf_mono ?_
    rintro ω ⟨hWinN, hWinLe⟩
    have hEx := (firstFailure_le_iff (fun j => rWin j (pathPrefix ω j))
      ⟨prefixStop rWin ω, Nat.lt_succ_of_le hWinN⟩).mp le_rfl
    rcases hEx with ⟨j, hjLe, r, hjk1, hTol⟩
    subst hjk1
    have hk1Le : (k₁ r).1 ≤ prefixStop rStop ω := le_trans (Fin.le_iff_val_le_val.mp hjLe) hWinLe
    refine ⟨r, ?_, hk1Le, hTol⟩
    intro j₀ hj₀ hBad
    have hStopLe : prefixStop rStop ω ≤ j₀.1 :=
      (firstFailure_le_iff (fun j => rStop j (pathPrefix ω j)) j₀).mpr ⟨j₀, le_rfl, by
        have hEqP : (fun i : Fin (j₀.1 + 1) => pathPrefix ω (k₀ r) ⟨i.1,
            Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj₀))⟩) =
            pathPrefix ω j₀ := by funext i; rfl
        rw [← hEqP]; exact hBad⟩
    have hj0Lt : j₀.1 < (k₁ r).1 :=
      lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hj₀) (Fin.lt_iff_val_lt_val.mp (hkLt r))
    omega
  calc μ.probOf (fun ω => prefixStop rWin ω ≤ N ∧ prefixStop rWin ω ≤ prefixStop rStop ω)
      ≤ μ.probOf (fun ω => ∃ r : ι_win,
          GoodPref r (pathPrefix ω (k₀ r)) ∧
          ((k₁ r).1 ≤ prefixStop rStop ω ∧ tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r|)) := hSub
    _ ≤ ∑ r : ι_win, μ.probOf (fun ω =>
          GoodPref r (pathPrefix ω (k₀ r)) ∧
          ((k₁ r).1 ≤ prefixStop rStop ω ∧ tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r|)) :=
        μ.probOf_exists_univ_le _
    _ ≤ ∑ _r : ι_win, B_kv := by
        refine Finset.sum_le_sum fun r _ => ?_
        refine probOf_prefGood_and_bad_le_of_cond μ (k₀ r) (GoodPref r)
          (fun ω => (k₁ r).1 ≤ prefixStop rStop ω ∧ tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r|)
          hB0 fun pref₀ hG hPos => ?_
        rcases hCoupling r pref₀ hG hPos with
          ⟨Ω_coup, _, μ_coup, π_traj, FailCoup,
           p_hi, hphi0, hphi1, p_lo, hplo0, hplo1, π_hi, π_lo,
           H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo,
           hPresTraj, hFailLe, hPresHi, hPresLo, hw_hi, hDeg_hi, hw_lo, hDeg_lo,
           hE'0_hi, hE'E_hi, hE'0_lo, hE'E_lo, hE0_hi, hE'_hi, hE0_lo, hE'_lo,
           hDev_hi, hDev_lo, hMeanHi, hExc, hMeanLo, hErrD, hSandHi, hSandLo⟩
        exact frozen_coupling_independent_split_prob_coupled
          (condPrefixProbSpace μ (k₀ r) pref₀ hPos) μ_coup π_traj hPresTraj FailCoup hFailLe
          p_hi hphi0 hphi1 p_lo hplo0 hplo1 π_hi π_lo hPresHi hPresLo d
          H_hi w_hi H_lo w_lo hw_hi hDeg_hi hw_lo hDeg_lo
          E_hi E'_hi E_lo E'_lo hE'0_hi hE'E_hi hE'0_lo hE'E_lo hLam
          hE0_hi hE'_hi hE0_lo hE'_lo hDev_hi hDev_lo
          (fun ω => V_pref r (pathPrefix ω (k₁ r)))
          (fun ω => (k₁ r).1 ≤ prefixStop rStop ω)
          hMeanHi hExc hMeanLo hErrD hSandHi hSandLo
    _ = (Fintype.card ι_win : ℝ) * B_kv := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### 5. Disjoint `(ξ^-, δ)` Split Bernoulli-Grid Pushforward & Single-Firing Tick Binomial Law -/

/-- **EXACT DISJOINT `(ξ^-, δ)` INDEPENDENT SPLIT ON A FINITE BERNOULLI GRID**:
    On `bernProdSpace (fun _ : F × Fin (L_lo + L_del) => p)`, splitting the `L_lo + L_del`
    independent ticks into the first `L_lo` ticks (`π_lo`) and last `L_del` ticks (`π_del`):
    1. `(π_lo, π_del)` packed on `F ⊕ F → Bool` pushes forward **IDENTICALLY** to the independent
       product `bernProdSpace p_split` with `p_split (inl _) = 1 - (1 - p)^L_lo` and
       `p_split (inr _) = 1 - (1 - p)^L_del`!
    2. Pointwise `π_lo g x || π_del g x = decide (∃ t : Fin (L_lo + L_del), g (x, t) = true)`,
       matching `FrozenCoupling`'s exact independent-split coordinates `ξ^+ = ξ^- || δ`! -/
theorem bernGrid_split_or_pushforward_eq_bernProd {F : Type*} [Fintype F] [DecidableEq F]
    (L_lo L_del : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q_lo : ℝ := 1 - (1 - p) ^ L_lo
    let q_del : ℝ := 1 - (1 - p) ^ L_del
    let p_split : F ⊕ F → ℝ := Sum.elim (fun _ => q_lo) (fun _ => q_del)
    have hps0 : ∀ s, 0 ≤ p_split s := fun s => by
      cases s <;> exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith))
    have hps1 : ∀ s, p_split s ≤ 1 := fun s => by
      cases s <;> exact sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hp1) _)
    let π_lo : (F × Fin (L_lo + L_del) → Bool) → (F → Bool) :=
      fun g x => decide (∃ t : Fin L_lo, g (x, Fin.castAdd L_del t) = true)
    let π_del : (F × Fin (L_lo + L_del) → Bool) → (F → Bool) :=
      fun g x => decide (∃ t : Fin L_del, g (x, Fin.natAdd L_lo t) = true)
    let π_split : (F × Fin (L_lo + L_del) → Bool) → (F ⊕ F → Bool) :=
      fun g => Sum.elim (π_lo g) (π_del g)
    (∀ g x, (π_lo g x || π_del g x) = decide (∃ t : Fin (L_lo + L_del), g (x, t) = true)) ∧
    ∀ E : (F ⊕ F → Bool) → Prop,
      (bernProdSpace (fun _ : F × Fin (L_lo + L_del) => p) (fun _ => hp0) (fun _ => hp1)).probOf
        (fun g => E (π_split g)) =
      (bernProdSpace p_split hps0 hps1).probOf E := by
  intro q_lo q_del p_split hps0 hps1 π_lo π_del π_split
  refine ⟨?_, ?_⟩
  · intro g x
    dsimp only [π_lo, π_del]
    cases h : decide (∃ t : Fin (L_lo + L_del), g (x, t) = true)
    · have hAllF : ∀ t : Fin (L_lo + L_del), g (x, t) ≠ true := by
        simpa [decide_eq_false_iff_not] using h
      have h1 : decide (∃ t : Fin L_lo, g (x, Fin.castAdd L_del t) = true) = false :=
        decide_eq_false (by rintro ⟨t, ht⟩; exact hAllF _ ht)
      have h2 : decide (∃ t : Fin L_del, g (x, Fin.natAdd L_lo t) = true) = false :=
        decide_eq_false (by rintro ⟨t, ht⟩; exact hAllF _ ht)
      rw [h1, h2]; rfl
    · have hEx : ∃ t : Fin (L_lo + L_del), g (x, t) = true := by
        simpa [decide_eq_true_iff] using h
      rcases hEx with ⟨t, ht⟩
      by_cases hlt : t.1 < L_lo
      · have htEq : Fin.castAdd L_del ⟨t.1, hlt⟩ = t := Fin.ext rfl
        have h1 : decide (∃ t' : Fin L_lo, g (x, Fin.castAdd L_del t') = true) = true :=
          decide_eq_true ⟨⟨t.1, hlt⟩, htEq.symm ▸ ht⟩
        rw [h1]; rfl
      · have hge : L_lo ≤ t.1 := Nat.le_of_not_lt hlt
        have hsub : t.1 - L_lo < L_del := by omega
        have htEq : Fin.natAdd L_lo ⟨t.1 - L_lo, hsub⟩ = t := Fin.ext (by dsimp; omega)
        have h2 : decide (∃ t' : Fin L_del, g (x, Fin.natAdd L_lo t') = true) = true :=
          decide_eq_true ⟨⟨t.1 - L_lo, hsub⟩, htEq.symm ▸ ht⟩
        rw [h2]; simp
  · intro E
    -- Bijection `(F × Fin L_lo → Bool) × (F × Fin L_del → Bool) ≃ (F × Fin (L_lo + L_del) → Bool)`
    let eIdx : (F × Fin L_lo) ⊕ (F × Fin L_del) ≃ F × Fin (L_lo + L_del) :=
      (Equiv.prodSumDistrib F (Fin L_lo) (Fin L_del)).symm.trans
        (Equiv.prodCongr (Equiv.refl F) finSumFinEquiv)
    let eFun : ((F × Fin L_lo → Bool) × (F × Fin L_del → Bool)) ≃ (F × Fin (L_lo + L_del) → Bool) :=
      (Equiv.sumArrowEquivProdArrow _ _ Bool).symm.trans (Equiv.arrowCongr eIdx (Equiv.refl Bool))
    have hAtom : ∀ ξ : F ⊕ F → Bool,
        (∑ g : F × Fin (L_lo + L_del) → Bool,
          if π_split g = ξ then bernWeight (fun _ : F × Fin (L_lo + L_del) => p) g else 0) =
        bernWeight p_split ξ := by
      intro ξ
      rw [← Equiv.sum_comp eFun, Fintype.sum_prod_type]
      have hEvalL : ∀ (g1 : F × Fin L_lo → Bool) (g2 : F × Fin L_del → Bool) (x : F) (t : Fin L_lo),
          eFun (g1, g2) (x, Fin.castAdd L_del t) = g1 (x, t) := by
        intro g1 g2 x t
        have hInv : eIdx.symm (x, Fin.castAdd L_del t) = Sum.inl (x, t) := by
          apply eIdx.injective
          simp [eIdx, finSumFinEquiv_apply_left]
        change (Equiv.sumArrowEquivProdArrow _ _ Bool).symm (g1, g2) (eIdx.symm (x, Fin.castAdd L_del t)) = g1 (x, t)
        rw [hInv]; rfl
      have hEvalR : ∀ (g1 : F × Fin L_lo → Bool) (g2 : F × Fin L_del → Bool) (x : F) (t : Fin L_del),
          eFun (g1, g2) (x, Fin.natAdd L_lo t) = g2 (x, t) := by
        intro g1 g2 x t
        have hInv : eIdx.symm (x, Fin.natAdd L_lo t) = Sum.inr (x, t) := by
          apply eIdx.injective
          simp [eIdx, finSumFinEquiv_apply_right]
        change (Equiv.sumArrowEquivProdArrow _ _ Bool).symm (g1, g2) (eIdx.symm (x, Fin.natAdd L_lo t)) = g2 (x, t)
        rw [hInv]; rfl
      have hW : ∀ (g1 : F × Fin L_lo → Bool) (g2 : F × Fin L_del → Bool),
          bernWeight (fun _ : F × Fin (L_lo + L_del) => p) (eFun (g1, g2)) =
          bernWeight (fun _ : F × Fin L_lo => p) g1 * bernWeight (fun _ : F × Fin L_del => p) g2 := by
        intro g1 g2
        unfold bernWeight
        rw [← Equiv.prod_comp eIdx, Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl fun xt _ => ?_
          have hE : eFun (g1, g2) (eIdx (Sum.inl xt)) = g1 xt := by
            change (Equiv.sumArrowEquivProdArrow _ _ Bool).symm (g1, g2) (eIdx.symm (eIdx (Sum.inl xt))) = g1 xt
            rw [Equiv.symm_apply_apply]; rfl
          rw [hE]
        · refine Finset.prod_congr rfl fun xt _ => ?_
          have hE : eFun (g1, g2) (eIdx (Sum.inr xt)) = g2 xt := by
            change (Equiv.sumArrowEquivProdArrow _ _ Bool).symm (g1, g2) (eIdx.symm (eIdx (Sum.inr xt))) = g2 xt
            rw [Equiv.symm_apply_apply]; rfl
          rw [hE]
      have hCond : ∀ (g1 : F × Fin L_lo → Bool) (g2 : F × Fin L_del → Bool),
          (π_split (eFun (g1, g2)) = ξ) ↔
            ((fun x => decide (∃ t : Fin L_lo, g1 (x, t) = true)) = (fun x => ξ (Sum.inl x)) ∧
             (fun x => decide (∃ t : Fin L_del, g2 (x, t) = true)) = (fun x => ξ (Sum.inr x))) := by
        intro g1 g2
        constructor
        · intro hEq
          constructor
          · funext x
            have h1 := congrFun hEq (Sum.inl x)
            dsimp only [π_split, π_lo, Sum.elim_inl] at h1
            simpa only [hEvalL] using h1
          · funext x
            have h2 := congrFun hEq (Sum.inr x)
            dsimp only [π_split, π_del, Sum.elim_inr] at h2
            simpa only [hEvalR] using h2
        · rintro ⟨h1, h2⟩
          funext s
          cases s with
          | inl x =>
            dsimp only [π_split, π_lo, Sum.elim_inl]
            simpa only [hEvalL] using congrFun h1 x
          | inr x =>
            dsimp only [π_split, π_del, Sum.elim_inr]
            simpa only [hEvalR] using congrFun h2 x
      have hTerm : ∀ (g1 : F × Fin L_lo → Bool) (g2 : F × Fin L_del → Bool),
          (if π_split (eFun (g1, g2)) = ξ then
            bernWeight (fun _ : F × Fin (L_lo + L_del) => p) (eFun (g1, g2)) else 0) =
          (if (fun x => decide (∃ t : Fin L_lo, g1 (x, t) = true)) = (fun x => ξ (Sum.inl x))
            then bernWeight (fun _ : F × Fin L_lo => p) g1 else 0) *
          (if (fun x => decide (∃ t : Fin L_del, g2 (x, t) = true)) = (fun x => ξ (Sum.inr x))
            then bernWeight (fun _ : F × Fin L_del => p) g2 else 0) := by
        intro g1 g2
        rw [hW]
        by_cases h1 : (fun x => decide (∃ t : Fin L_lo, g1 (x, t) = true)) = (fun x => ξ (Sum.inl x))
        · by_cases h2 : (fun x => decide (∃ t : Fin L_del, g2 (x, t) = true)) = (fun x => ξ (Sum.inr x))
          · have hBoth : π_split (eFun (g1, g2)) = ξ := (hCond g1 g2).mpr ⟨h1, h2⟩
            rw [if_pos hBoth, if_pos h1, if_pos h2]
          · have hNot : π_split (eFun (g1, g2)) ≠ ξ := fun h => h2 ((hCond g1 g2).mp h).2
            rw [if_neg hNot, if_neg h2, mul_zero]
        · have hNot : π_split (eFun (g1, g2)) ≠ ξ := fun h => h1 ((hCond g1 g2).mp h).1
          rw [if_neg hNot, if_neg h1, zero_mul]
      simp_rw [hTerm, ← Finset.mul_sum, ← Finset.sum_mul]
      have hLo := bernGrid_or_pushforward_eq_bernProd (F := F) L_lo hp0 hp1
        (fun bits => bits = fun x => ξ (Sum.inl x))
      have hDel := bernGrid_or_pushforward_eq_bernProd (F := F) L_del hp0 hp1
        (fun bits => bits = fun x => ξ (Sum.inr x))
      have hLoEq :
          (∑ g1 : F × Fin L_lo → Bool,
            if (fun x => decide (∃ t : Fin L_lo, g1 (x, t) = true)) = (fun x => ξ (Sum.inl x))
            then bernWeight (fun _ : F × Fin L_lo => p) g1 else 0) =
          bernWeight (fun _ : F => q_lo) (fun x => ξ (Sum.inl x)) := by
        trans (bernProdSpace (fun _ : F × Fin L_lo => p) (fun _ => hp0) (fun _ => hp1)).probOf
            (fun g1 => (fun x => decide (∃ t : Fin L_lo, g1 (x, t) = true)) = fun x => ξ (Sum.inl x))
        · unfold FinProbSpace.probOf; refine Finset.sum_congr rfl fun g1 _ => ?_
          dsimp only [bernProdSpace]; split_ifs <;> first | rfl | contradiction
        · rw [hLo]; unfold FinProbSpace.probOf; dsimp only [bernProdSpace]
          rw [Finset.sum_eq_single (fun x => ξ (Sum.inl x))]
          · simp [q_lo]
          · intro ω _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
      have hDelEq :
          (∑ g2 : F × Fin L_del → Bool,
            if (fun x => decide (∃ t : Fin L_del, g2 (x, t) = true)) = (fun x => ξ (Sum.inr x))
            then bernWeight (fun _ : F × Fin L_del => p) g2 else 0) =
          bernWeight (fun _ : F => q_del) (fun x => ξ (Sum.inr x)) := by
        trans (bernProdSpace (fun _ : F × Fin L_del => p) (fun _ => hp0) (fun _ => hp1)).probOf
            (fun g2 => (fun x => decide (∃ t : Fin L_del, g2 (x, t) = true)) = fun x => ξ (Sum.inr x))
        · unfold FinProbSpace.probOf; refine Finset.sum_congr rfl fun g2 _ => ?_
          dsimp only [bernProdSpace]; split_ifs <;> first | rfl | contradiction
        · rw [hDel]; unfold FinProbSpace.probOf; dsimp only [bernProdSpace]
          rw [Finset.sum_eq_single (fun x => ξ (Sum.inr x))]
          · simp [q_del]
          · intro ω _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hLoEq, hDelEq]
      unfold bernWeight
      rw [Fintype.prod_sum_type]
      rfl
    unfold FinProbSpace.probOf
    change (∑ g : F × Fin (L_lo + L_del) → Bool,
        if E (π_split g) then bernWeight (fun _ : F × Fin (L_lo + L_del) => p) g else 0) =
      ∑ ξ : F ⊕ F → Bool, if E ξ then bernWeight p_split ξ else 0
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π_split)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases hE : E ξ
    · rw [if_pos hE]
      have hFibEq : (∑ g ∈ Finset.univ.filter (fun g => π_split g = ξ),
            if E (π_split g) then bernWeight (fun _ : F × Fin (L_lo + L_del) => p) g else 0) =
          ∑ g : F × Fin (L_lo + L_del) → Bool,
            if π_split g = ξ then bernWeight (fun _ : F × Fin (L_lo + L_del) => p) g else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hg : π_split g = ξ
        · rw [if_pos hg, if_pos hg, hg, if_pos hE]
        · rw [if_neg hg, if_neg hg]
      rw [hFibEq, hAtom ξ]
    · rw [if_neg hE]
      exact Finset.sum_eq_zero fun g hg => by
        have hgEq : π_split g = ξ := (Finset.mem_filter.mp hg).2
        rw [hgEq, if_neg hE]

/-- **EXACT BINOMIAL PUSHFORWARD OF SINGLE-FIRING TICKS ON A FINITE BERNOULLI GRID**:
    On `bernProdSpace (fun _ : F × Fin L => p)`, let `π_sf g t` indicate whether tick `t : Fin L`
    has a UNIQUE firing site in `F`. Then `π_sf` pushes forward **IDENTICALLY** to
    `bernProdSpace (fun _ : Fin L => |F| * p * (1 - p)^(|F| - 1))`! -/
theorem bernGrid_singleFire_ticks_pushforward_eq_bernProd {F : Type*} [Fintype F] [DecidableEq F]
    (L : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q_sf : ℝ := (Fintype.card F : ℝ) * (p * (1 - p) ^ (Fintype.card F - 1))
    have hq0 : 0 ≤ q_sf := by
      dsimp only [q_sf]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hp0 (pow_nonneg (sub_nonneg.mpr hp1) _))
    have hq1 : q_sf ≤ 1 := by
      dsimp only [q_sf]
      rw [← bernProd_anySingleFire_prob_eq (F := F) hp0 hp1]
      exact (bernProdSpace (fun _ : F => p) (fun _ => hp0) (fun _ => hp1)).probOf_le_one _
    let π_sf : (F × Fin L → Bool) → (Fin L → Bool) :=
      fun g t => decide (∃ x : F, g (x, t) = true ∧ ∀ y : F, y ≠ x → g (y, t) = false)
    ∀ E : (Fin L → Bool) → Prop,
      (bernProdSpace (fun _ : F × Fin L => p) (fun _ => hp0) (fun _ => hp1)).probOf
        (fun g => E (π_sf g)) =
      (bernProdSpace (fun _ : Fin L => q_sf) (fun _ => hq0) (fun _ => hq1)).probOf E := by
  intro q_sf hq0 hq1 π_sf E
  have hColSum : ∀ b : Bool,
      (∑ col : F → Bool,
        bernWeight (fun _ : F => p) col *
          (if decide (∃ x : F, col x = true ∧ ∀ y : F, y ≠ x → col y = false) = b then (1 : ℝ) else 0)) =
      if b then q_sf else 1 - q_sf := by
    have hTrue :
        (∑ col : F → Bool,
          bernWeight (fun _ : F => p) col *
            (if decide (∃ x : F, col x = true ∧ ∀ y : F, y ≠ x → col y = false) = true then (1 : ℝ) else 0)) =
        q_sf := by
      dsimp only [q_sf]
      rw [← bernProd_anySingleFire_prob_eq (F := F) hp0 hp1]
      unfold FinProbSpace.probOf; dsimp only [bernProdSpace]
      refine Finset.sum_congr rfl fun col _ => ?_
      by_cases h : ∃ x : F, col x = true ∧ ∀ y : F, y ≠ x → col y = false
      · have hd : decide (∃ x : F, col x = true ∧ ∀ y : F, y ≠ x → col y = false) = true := decide_eq_true h
        rw [hd]; simp [h]
      · have hd : decide (∃ x : F, col x = true ∧ ∀ y : F, y ≠ x → col y = false) = false := decide_eq_false h
        rw [hd]; simp [h]
    intro b
    cases b
    · have hTot :
          (∑ col : F → Bool,
            bernWeight (fun _ : F => p) col *
              (if decide (∃ x : F, col x = true ∧ ∀ y : F, y ≠ x → col y = false) = true then (1 : ℝ) else 0)) +
          (∑ col : F → Bool,
            bernWeight (fun _ : F => p) col *
              (if decide (∃ x : F, col x = true ∧ ∀ y : F, y ≠ x → col y = false) = false then (1 : ℝ) else 0)) = 1 := by
        rw [← Finset.sum_add_distrib]
        trans (∑ col : F → Bool, bernWeight (fun _ : F => p) col)
        · refine Finset.sum_congr rfl fun col _ => ?_
          cases decide (∃ x : F, col x = true ∧ ∀ y : F, y ≠ x → col y = false) <;> simp
        · exact sum_bernWeight _
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simpa only [↓reduceIte] using hTrue
  have hAtom : ∀ ξ : Fin L → Bool,
      (∑ g : F × Fin L → Bool, if π_sf g = ξ then bernWeight (fun _ : F × Fin L => p) g else 0) =
      bernWeight (fun _ : Fin L => q_sf) ξ := by
    intro ξ
    let eCur : (Fin L → F → Bool) ≃ (F × Fin L → Bool) :=
      (Equiv.curry (Fin L) F Bool).symm.trans (Equiv.arrowCongr (Equiv.prodComm (Fin L) F) (Equiv.refl Bool))
    rw [← Equiv.sum_comp eCur]
    have hEval : ∀ (G : Fin L → F → Bool) (x : F) (t : Fin L), eCur G (x, t) = G t x := fun _ _ _ => rfl
    have hFac : ∀ G : Fin L → F → Bool,
        (if π_sf (eCur G) = ξ then bernWeight (fun _ : F × Fin L => p) (eCur G) else 0) =
        ∏ t : Fin L, bernWeight (fun _ : F => p) (G t) *
          (if decide (∃ x : F, G t x = true ∧ ∀ y : F, y ≠ x → G t y = false) = ξ t then (1 : ℝ) else 0) := by
      intro G
      have hW : bernWeight (fun _ : F × Fin L => p) (eCur G) =
          ∏ t : Fin L, bernWeight (fun _ : F => p) (G t) := by
        unfold bernWeight
        rw [Fintype.prod_prod_type, Finset.prod_comm]
        rfl
      rw [Finset.prod_mul_distrib, ← hW]
      by_cases hEq : π_sf (eCur G) = ξ
      · rw [if_pos hEq]
        have hP1 : (∏ t : Fin L,
              if decide (∃ x : F, G t x = true ∧ ∀ y : F, y ≠ x → G t y = false) = ξ t then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun t _ => if_pos (congrFun hEq t)
        rw [hP1, mul_one]
      · rw [if_neg hEq]
        have hEx : ∃ t : Fin L,
            decide (∃ x : F, G t x = true ∧ ∀ y : F, y ≠ x → G t y = false) ≠ ξ t := by
          by_contra hAll; push Not at hAll; exact hEq (funext hAll)
        rcases hEx with ⟨t₀, ht₀⟩
        have hP0 : (∏ t : Fin L,
              if decide (∃ x : F, G t x = true ∧ ∀ y : F, y ≠ x → G t y = false) = ξ t then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ t₀) (if_neg ht₀)
        rw [hP0, mul_zero]
    simp_rw [hFac]
    rw [← Fintype.prod_sum (fun t : Fin L => fun col : F → Bool =>
      bernWeight (fun _ : F => p) col *
        (if decide (∃ x : F, col x = true ∧ ∀ y : F, y ≠ x → col y = false) = ξ t then (1 : ℝ) else 0))]
    change (∏ t : Fin L, ∑ col : F → Bool,
        bernWeight (fun _ : F => p) col *
          (if decide (∃ x : F, col x = true ∧ ∀ y : F, y ≠ x → col y = false) = ξ t then (1 : ℝ) else 0)) =
      ∏ t : Fin L, if ξ t = true then q_sf else 1 - q_sf
    refine Finset.prod_congr rfl fun t _ => hColSum (ξ t)
  unfold FinProbSpace.probOf
  change (∑ g : F × Fin L → Bool, if E (π_sf g) then bernWeight (fun _ : F × Fin L => p) g else 0) =
    ∑ ξ : Fin L → Bool, if E ξ then bernWeight (fun _ : Fin L => q_sf) ξ else 0
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π_sf)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  by_cases hE : E ξ
  · rw [if_pos hE]
    have hFibEq : (∑ g ∈ Finset.univ.filter (fun g => π_sf g = ξ),
          if E (π_sf g) then bernWeight (fun _ : F × Fin L => p) g else 0) =
        ∑ g : F × Fin L → Bool, if π_sf g = ξ then bernWeight (fun _ : F × Fin L => p) g else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : π_sf g = ξ
      · rw [if_pos hg, if_pos hg, hg, if_pos hE]
      · rw [if_neg hg, if_neg hg]
    rw [hFibEq, hAtom ξ]
  · rw [if_neg hE]
    exact Finset.sum_eq_zero fun g hg => by
      have hgEq : π_sf g = ξ := (Finset.mem_filter.mp hg).2
      rw [hgEq, if_neg hE]

/-! ### 6. Exact Multi-Step Rejection-Coupled Augmented Markov Kernel & Lumpability -/

/-- Time-shifted Markov kernel starting at step `k₀`: `(shiftedKernel K k₀).trans t = K.trans (k₀ + t)`. -/
def shiftedKernel {S : Type*} [Fintype S] (K : MarkovKernel S) (k₀ : ℕ) : MarkovKernel S where
  trans t := K.trans (k₀ + t)
  nonneg t := K.nonneg (k₀ + t)
  sum_one t := K.sum_one (k₀ + t)

/-- **GENERAL MARKOV LUMPABILITY / EXACT COUPLED MARGINAL THEOREM**:
    If `proj : S_aug → S_base` satisfies exact one-step marginal preservation
    `∑ a', (if proj a' = b' then K_aug.trans t a a' else 0) = K_base.trans t (proj a) b'`
    at every step `t < m`, then pushing `markovPathSpace K_aug a₀ m` forward along
    `ω_aug ↦ (fun i => proj (ω_aug i))` equals `markovPathSpace K_base (proj a₀) m` **IDENTICALLY**! -/
theorem markovPathSpace_lumpable_marginal {S_aug S_base : Type*}
    [Fintype S_aug] [DecidableEq S_aug] [Fintype S_base] [DecidableEq S_base]
    (K_aug : MarkovKernel S_aug) (K_base : MarkovKernel S_base)
    (proj : S_aug → S_base)
    (hLump : ∀ (t : ℕ) (a : S_aug) (b' : S_base),
      (∑ a' : S_aug, if proj a' = b' then K_aug.trans t a a' else 0) =
        K_base.trans t (proj a) b')
    (a₀ : S_aug) :
    ∀ (m : ℕ) (E : (Fin (m + 1) → S_base) → Prop),
      (markovPathSpace K_aug a₀ m).probOf (fun ω => E (fun i => proj (ω i))) =
      (markovPathSpace K_base (proj a₀) m).probOf E := by
  -- Prove atom-by-atom equality for every base trajectory `β : Fin (m + 1) → S_base` by induction on `m`!
  have hAtom : ∀ (m : ℕ) (β : Fin (m + 1) → S_base),
      (∑ ω : Fin (m + 1) → S_aug,
        if (fun i => proj (ω i)) = β then pathWeight K_aug a₀ m ω else 0) =
      pathWeight K_base (proj a₀) m β := by
    intro m
    induction m with
    | zero =>
      intro β
      have hBij : (∑ ω : Fin 1 → S_aug,
            if (fun i => proj (ω i)) = β then pathWeight K_aug a₀ 0 ω else 0) =
          ∑ a : S_aug, if proj a = β 0 then (if a = a₀ then (1 : ℝ) else 0) else 0 := by
        apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) S_aug)
        intro ω
        have hIff : ((fun i : Fin 1 => proj (ω i)) = β) ↔ proj (ω 0) = β 0 := by
          constructor
          · intro h; exact congrFun h 0
          · intro h; funext i; rw [Fin.eq_zero i]; exact h
        unfold pathWeight; simp only [Fin.prod_univ_zero, mul_one, Equiv.funUnique_apply]
        have hDef : (default : Fin 1) = 0 := rfl
        rw [hDef]
        by_cases hp : proj (ω 0) = β 0
        · rw [if_pos (hIff.mpr hp), if_pos hp]
        · rw [if_neg (fun h => hp (hIff.mp h)), if_neg hp]
      rw [hBij]
      trans (if proj a₀ = β 0 then (1 : ℝ) else 0)
      · rw [Finset.sum_eq_single a₀]
        · simp
        · intro a _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ a₀)).elim
      · unfold pathWeight; simp [eq_comm]
    | succ m ih =>
      intro β
      let eAug : (Fin (m + 2) → S_aug) ≃ (Fin (m + 1) → S_aug) × S_aug := {
        toFun := fun ω => (fun i => ω i.castSucc, ω (Fin.last (m + 1)))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun ω => by
          ext i; refine Fin.lastCases (by simp) (fun j => by simp) i
        right_inv := fun ⟨f, s⟩ => Prod.ext (by ext i; simp) (by simp)
      }
      let β_pre : Fin (m + 1) → S_base := fun i => β i.castSucc
      let β_last : S_base := β (Fin.last (m + 1))
      rw [← Equiv.sum_comp eAug.symm, Fintype.sum_prod_type]
      have hTerm : ∀ (f : Fin (m + 1) → S_aug) (a' : S_aug),
          (if (fun i => proj (eAug.symm (f, a') i)) = β then
            pathWeight K_aug a₀ (m + 1) (eAug.symm (f, a')) else 0) =
          (if (fun i => proj (f i)) = β_pre then pathWeight K_aug a₀ m f else 0) *
          (if proj a' = β_last then K_aug.trans m (f (Fin.last m)) a' else 0) := by
        intro f a'
        have hPW : pathWeight K_aug a₀ (m + 1) (eAug.symm (f, a')) =
            pathWeight K_aug a₀ m f * K_aug.trans m (f (Fin.last m)) a' := by
          unfold pathWeight
          have hSnoc : eAug.symm (f, a') = Fin.snoc (α := fun _ => S_aug) f a' := rfl
          rw [hSnoc, Fin.prod_univ_castSucc, ← mul_assoc]
          have h0 : Fin.snoc (α := fun _ => S_aug) f a' (0 : Fin (m + 2)) = f 0 := by
            have h0c : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
            rw [h0c]; simp only [Fin.snoc_castSucc]
          rw [h0]
          congr 1
          · congr 1
            refine Finset.prod_congr rfl fun k _ => ?_
            have h1 : Fin.snoc (α := fun _ => S_aug) f a' k.castSucc.castSucc = f k.castSucc := by
              simp only [Fin.snoc_castSucc]
            have h2 : Fin.snoc (α := fun _ => S_aug) f a' k.castSucc.succ = f k.succ := by
              have hEq : k.castSucc.succ = k.succ.castSucc := Fin.ext (by simp)
              rw [hEq]; simp only [Fin.snoc_castSucc]
            rw [h1, h2]; rfl
          · have h1 : Fin.snoc (α := fun _ => S_aug) f a' (Fin.last m).castSucc = f (Fin.last m) := by
              simp only [Fin.snoc_castSucc]
            have h2 : Fin.snoc (α := fun _ => S_aug) f a' (Fin.last (m + 1)) = a' := by
              simp only [Fin.snoc_last]
            have hLastEq : (Fin.last m : Fin (m + 1)).succ = Fin.last (m + 1) := by ext; simp
            rw [hLastEq, h1, h2]
            rfl
        have hIff : ((fun i => proj (eAug.symm (f, a') i)) = β) ↔
            ((fun i => proj (f i)) = β_pre ∧ proj a' = β_last) := by
          have hSnoc : ∀ i, eAug.symm (f, a') i = Fin.snoc (α := fun _ => S_aug) f a' i := fun _ => rfl
          constructor
          · intro hEq
            refine ⟨funext fun i => ?_, ?_⟩
            · have h := congrFun hEq i.castSucc
              rw [hSnoc, Fin.snoc_castSucc] at h
              exact h
            · have h := congrFun hEq (Fin.last (m + 1))
              rw [hSnoc, Fin.snoc_last] at h
              exact h
          · rintro ⟨h1, h2⟩
            funext i
            rw [hSnoc]
            refine Fin.lastCases ?_ (fun j => ?_) i
            · rw [Fin.snoc_last]; exact h2
            · rw [Fin.snoc_castSucc]; exact congrFun h1 j
        rw [hPW]
        by_cases h1 : (fun i => proj (f i)) = β_pre
        · by_cases h2 : proj a' = β_last
          · rw [if_pos (hIff.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2]
          · rw [if_neg (fun h => h2 (hIff.mp h).2), if_neg h2, mul_zero]
        · rw [if_neg (fun h => h1 (hIff.mp h).1), if_neg h1, zero_mul]
      simp_rw [hTerm, ← Finset.mul_sum]
      have hStep : ∀ f : Fin (m + 1) → S_aug,
          (if (fun i => proj (f i)) = β_pre then pathWeight K_aug a₀ m f else 0) *
            (∑ a' : S_aug, if proj a' = β_last then K_aug.trans m (f (Fin.last m)) a' else 0) =
          (if (fun i => proj (f i)) = β_pre then pathWeight K_aug a₀ m f else 0) *
            K_base.trans m (β_pre (Fin.last m)) β_last := by
        intro f
        rw [hLump m (f (Fin.last m)) β_last]
        by_cases h1 : (fun i => proj (f i)) = β_pre
        · rw [if_pos h1, congrFun h1 (Fin.last m)]
        · rw [if_neg h1, zero_mul, zero_mul]
      simp_rw [hStep, ← Finset.sum_mul, ih β_pre]
      unfold pathWeight
      rw [Fin.prod_univ_castSucc, ← mul_assoc]
      rfl
  intro m E
  unfold FinProbSpace.probOf
  change (∑ ω : Fin (m + 1) → S_aug,
      if E (fun i => proj (ω i)) then pathWeight K_aug a₀ m ω else 0) =
    ∑ β : Fin (m + 1) → S_base, if E β then pathWeight K_base (proj a₀) m β else 0
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun ω i => proj (ω i)) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases hE : E β
  · rw [if_pos hE]
    have hFib : (∑ ω ∈ Finset.univ.filter (fun ω => (fun i => proj (ω i)) = β),
          if E (fun i => proj (ω i)) then pathWeight K_aug a₀ m ω else 0) =
        ∑ ω : Fin (m + 1) → S_aug,
          if (fun i => proj (ω i)) = β then pathWeight K_aug a₀ m ω else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : (fun i => proj (ω i)) = β
      · rw [if_pos h, if_pos h, h, if_pos hE]
      · rw [if_neg h, if_neg h]
    rw [hFib, hAtom m β]
  · rw [if_neg hE]
    exact Finset.sum_eq_zero fun ω hω => by
      have h : (fun i => proj (ω i)) = β := (Finset.mem_filter.mp hω).2
      rw [h, if_neg hE]

/-- Augmented state tracking the real `FullProcessState`, cumulative frozen rejection proposals
    `allProps`, cumulative first-attempt open hits `firstOpen`, and window exhaustion flag `anyExhaust`. -/
structure RejAugState (n : ℕ) (L_idx : Type*) where
  st : FullProcessState n L_idx
  allProps : Finset (Fin n × Fin n)
  firstOpen : Finset (Fin n × Fin n)
  anyExhaust : Bool

noncomputable instance instFintypeRejAugState (n : ℕ) (L_idx : Type*) [Fintype L_idx] :
    Fintype (RejAugState n L_idx) :=
  Fintype.ofEquiv
    (FullProcessState n L_idx × Finset (Fin n × Fin n) × Finset (Fin n × Fin n) × Bool)
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
      invFun := fun s => (s.st, s.allProps, s.firstOpen, s.anyExhaust)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- Initial augmented state at the window freeze point `st₀`. -/
def initRejAugState {n : ℕ} {L_idx : Type*} (st₀ : FullProcessState n L_idx) :
    RejAugState n L_idx where
  st := st₀
  allProps := ∅
  firstOpen := ∅
  anyExhaust := false

/-- Next augmented state produced by one frozen rejection-sampled transition step. -/
noncomputable def rejAugStepState {n : ℕ} {L_idx : Type*} [Fintype L_idx]
    (linePts : L_idx → Finset (Fin n × Fin n))
    (aug : RejAugState n L_idx) (V : Finset (Fin n × Fin n)) (R : ℕ)
    (u : Fin R → (Fin n × Fin n)) (fb : Fin n × Fin n)
    (virtCoins : L_idx → Bool) (thinCoins : (Fin n × Fin n) → Bool) :
    RejAugState n L_idx where
  st := stepFromCoins linePts aug.st (rejPick V R u fb) virtCoins thinCoins
  allProps := aug.allProps ∪ Finset.univ.image u
  firstOpen := aug.firstOpen ∪
    (if hR : 0 < R then (if u ⟨0, hR⟩ ∈ V then {u ⟨0, hR⟩} else ∅) else ∅)
  anyExhaust := aug.anyExhaust || decide (∀ r : Fin R, u r ∉ V)

/-- Exact one-step rejection-coupled transition probability on `RejAugState n L_idx`. -/
noncomputable def rejAugTrans {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R k₀ t : ℕ)
    (aug next : RejAugState n L_idx) : ℝ :=
  let j := k₀ + t
  if aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
      (∀ c ∈ spec.A_cur j, (aug.st.openSet ∩ spec.cellPts c).card ≠ 0) then
    ∑ c ∈ spec.A_cur j,
      spec.pCell j c *
        ((1 / (((st₀.openSet ∩ spec.cellPts c).card : ℝ) ^ R)) *
          ∑ u : Fin R → {x // x ∈ st₀.openSet ∩ spec.cellPts c},
            (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
                ∑ virtCoins : L_idx → Bool,
                  bernWeight (pVirtOfState spec j aug.st) virtCoins *
                    ∑ thinCoins : (Fin n × Fin n) → Bool,
                      bernWeight (pThinOfState spec j aug.st) thinCoins *
                        (if next = rejAugStepState spec.linePts aug
                            (aug.st.openSet ∩ spec.cellPts c) R (fun r => (u r).1) fb
                            virtCoins thinCoins
                          then (1 : ℝ) else 0))
  else
    if next.allProps = aug.allProps ∧ next.firstOpen = aug.firstOpen ∧
        next.anyExhaust = aug.anyExhaust then
      fullThreeBandTrans spec j aug.st next.st
    else 0

lemma rejAugTrans_nonneg {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R k₀ t : ℕ)
    (aug next : RejAugState n L_idx) :
    0 ≤ rejAugTrans spec st₀ R k₀ t aug next := by
  unfold rejAugTrans
  dsimp only
  split_ifs with hG hEq
  · refine Finset.sum_nonneg fun c hc => mul_nonneg (spec.hp0 _ c hc) ?_
    refine mul_nonneg (by positivity) ?_
    refine Finset.sum_nonneg fun u _ => mul_nonneg (by positivity) ?_
    refine Finset.sum_nonneg fun fb _ => Finset.sum_nonneg fun vc _ =>
      mul_nonneg (bernWeight_nonneg (fun l => (pVirtOfState_bounds spec _ aug.st l).1)
        (fun l => (pVirtOfState_bounds spec _ aug.st l).2) vc) ?_
    refine Finset.sum_nonneg fun tc _ =>
      mul_nonneg (bernWeight_nonneg (fun v => (pThinOfState_bounds spec _ aug.st v).1)
        (fun v => (pThinOfState_bounds spec _ aug.st v).2) tc) ?_
    split_ifs <;> norm_num
  · exact (fullThreeBandKernel spec).nonneg (k₀ + t) aug.st next.st
  · exact le_rfl

/-- Exact one-step marginal preservation of `rejAugTrans` over EVERY augmented state `aug`! -/
theorem rejAugTrans_marginal_eq {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R k₀ t : ℕ)
    (aug : RejAugState n L_idx) (nextSt : FullProcessState n L_idx) :
    (∑ next : RejAugState n L_idx,
      if next.st = nextSt then rejAugTrans spec st₀ R k₀ t aug next else 0) =
    fullThreeBandTrans spec (k₀ + t) aug.st nextSt := by
  set j := k₀ + t
  by_cases hG : aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
      (∀ c ∈ spec.A_cur j, (aug.st.openSet ∩ spec.cellPts c).card ≠ 0)
  · have hFull := fullThreeBandTrans_rejection_coupled_exact spec j R st₀ aug.st
      hG.1 hG.2.1 hG.2.2 (fun st' => if st' = nextSt then (1 : ℝ) else 0)
    have hLhsEq : (∑ st' : FullProcessState n L_idx,
        fullThreeBandTrans spec j aug.st st' * (if st' = nextSt then (1 : ℝ) else 0)) =
        fullThreeBandTrans spec j aug.st nextSt := by
      rw [Finset.sum_eq_single nextSt]
      · simp
      · intro st' _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ nextSt)).elim
    rw [← hLhsEq, hFull]
    have hUnf : ∀ next : RejAugState n L_idx,
        rejAugTrans spec st₀ R k₀ t aug next =
        ∑ c ∈ spec.A_cur j, spec.pCell j c *
          ((1 / (((st₀.openSet ∩ spec.cellPts c).card : ℝ) ^ R)) *
            ∑ u : Fin R → {x // x ∈ st₀.openSet ∩ spec.cellPts c},
              (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
                ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
                  ∑ virtCoins : L_idx → Bool,
                    bernWeight (pVirtOfState spec j aug.st) virtCoins *
                      ∑ thinCoins : (Fin n × Fin n) → Bool,
                        bernWeight (pThinOfState spec j aug.st) thinCoins *
                          (if next = rejAugStepState spec.linePts aug
                              (aug.st.openSet ∩ spec.cellPts c) R (fun r => (u r).1) fb
                              virtCoins thinCoins
                            then (1 : ℝ) else 0)) := fun next => by
      unfold rejAugTrans; dsimp only; exact if_pos hG
    simp_rw [hUnf]
    -- Push the `next.st = nextSt` indicator into the innermost sum and collapse `∑ next`!
    have hPull : ∀ next : RejAugState n L_idx,
        (if next.st = nextSt then
          ∑ c ∈ spec.A_cur j, spec.pCell j c *
            ((1 / (((st₀.openSet ∩ spec.cellPts c).card : ℝ) ^ R)) *
              ∑ u : Fin R → {x // x ∈ st₀.openSet ∩ spec.cellPts c},
                (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
                  ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
                    ∑ virtCoins : L_idx → Bool,
                      bernWeight (pVirtOfState spec j aug.st) virtCoins *
                        ∑ thinCoins : (Fin n × Fin n) → Bool,
                          bernWeight (pThinOfState spec j aug.st) thinCoins *
                            (if next = rejAugStepState spec.linePts aug
                                (aug.st.openSet ∩ spec.cellPts c) R (fun r => (u r).1) fb
                                virtCoins thinCoins
                              then (1 : ℝ) else 0))
        else 0) =
        ∑ c ∈ spec.A_cur j, spec.pCell j c *
          ((1 / (((st₀.openSet ∩ spec.cellPts c).card : ℝ) ^ R)) *
            ∑ u : Fin R → {x // x ∈ st₀.openSet ∩ spec.cellPts c},
              (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
                ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
                  ∑ virtCoins : L_idx → Bool,
                    bernWeight (pVirtOfState spec j aug.st) virtCoins *
                      ∑ thinCoins : (Fin n × Fin n) → Bool,
                        bernWeight (pThinOfState spec j aug.st) thinCoins *
                          (if next.st = nextSt ∧ next = rejAugStepState spec.linePts aug
                              (aug.st.openSet ∩ spec.cellPts c) R (fun r => (u r).1) fb
                              virtCoins thinCoins
                            then (1 : ℝ) else 0)) := by
      intro next
      by_cases hst : next.st = nextSt
      · rw [if_pos hst]
        refine Finset.sum_congr rfl fun c _ => congrArg _ (congrArg _ (Finset.sum_congr rfl fun u _ =>
          congrArg _ (Finset.sum_congr rfl fun fb _ => Finset.sum_congr rfl fun vc _ =>
            congrArg _ (Finset.sum_congr rfl fun tc _ => congrArg _ (by simp [hst])))))
      · rw [if_neg hst]; symm
        refine Finset.sum_eq_zero fun c _ => ?_
        have hIn : (∑ u : Fin R → {x // x ∈ st₀.openSet ∩ spec.cellPts c},
            (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
                ∑ virtCoins : L_idx → Bool,
                  bernWeight (pVirtOfState spec j aug.st) virtCoins *
                    ∑ thinCoins : (Fin n × Fin n) → Bool,
                      bernWeight (pThinOfState spec j aug.st) thinCoins *
                        (if next.st = nextSt ∧ next = rejAugStepState spec.linePts aug
                            (aug.st.openSet ∩ spec.cellPts c) R (fun r => (u r).1) fb
                            virtCoins thinCoins
                          then (1 : ℝ) else 0)) = 0 :=
          Finset.sum_eq_zero fun u _ => by
            rw [Finset.sum_eq_zero fun fb _ => Finset.sum_eq_zero fun vc _ => by
              rw [Finset.sum_eq_zero fun tc _ => by simp [hst], mul_zero], mul_zero]
        rw [hIn, mul_zero, mul_zero]
    simp_rw [hPull]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun fb _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun vc _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun tc _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    set target := rejAugStepState spec.linePts aug (aug.st.openSet ∩ spec.cellPts c) R
      (fun r => (u r).1) fb vc tc
    rw [Finset.sum_eq_single target]
    · simp [target, rejAugStepState]
    · intro next _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ target)).elim
  · have hUnf : ∀ next : RejAugState n L_idx,
        rejAugTrans spec st₀ R k₀ t aug next =
        if next.allProps = aug.allProps ∧ next.firstOpen = aug.firstOpen ∧
            next.anyExhaust = aug.anyExhaust then
          fullThreeBandTrans spec j aug.st next.st
        else 0 := fun next => by
      unfold rejAugTrans; dsimp only; exact if_neg hG
    simp_rw [hUnf]
    let target : RejAugState n L_idx := ⟨nextSt, aug.allProps, aug.firstOpen, aug.anyExhaust⟩
    rw [Finset.sum_eq_single target]
    · simp [target]
    · intro next _ hne
      by_cases hst : next.st = nextSt
      · rw [if_pos hst]
        have hNot : ¬ (next.allProps = aug.allProps ∧ next.firstOpen = aug.firstOpen ∧
            next.anyExhaust = aug.anyExhaust) := by
          rintro ⟨h1, h2, h3⟩
          apply hne
          cases next; dsimp only [target] at hst h1 h2 h3 ⊢; subst hst h1 h2 h3; rfl
        rw [if_neg hNot]
      · rw [if_neg hst]
    · intro h; exact (h (Finset.mem_univ target)).elim

lemma rejAugTrans_sum_one {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R k₀ t : ℕ)
    (aug : RejAugState n L_idx) :
    ∑ next : RejAugState n L_idx, rejAugTrans spec st₀ R k₀ t aug next = 1 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun next : RejAugState n L_idx => next.st) (fun _ _ => Finset.mem_univ _)]
  have hEach : ∀ nextSt : FullProcessState n L_idx,
      (∑ next ∈ Finset.univ.filter (fun next : RejAugState n L_idx => next.st = nextSt),
        rejAugTrans spec st₀ R k₀ t aug next) =
      fullThreeBandTrans spec (k₀ + t) aug.st nextSt := fun nextSt => by
    rw [Finset.sum_filter]
    exact rejAugTrans_marginal_eq spec st₀ R k₀ t aug nextSt
  simp_rw [hEach]
  exact (fullThreeBandKernel spec).sum_one (k₀ + t) aug.st

/-- **EXACT MULTI-STEP REJECTION-COUPLED AUGMENTED MARKOV KERNEL (`rejAugKernel`)**:
    Runs the exact `fullThreeBandKernel spec` from step `k₀` forward while simultaneously recording
    all `R` frozen proposals per step (`allProps`), all first-attempt open hits (`firstOpen`),
    and the exhaustion flag (`anyExhaust`), with ZERO total-variation error! -/
noncomputable def rejAugKernel {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R k₀ : ℕ) :
    MarkovKernel (RejAugState n L_idx) where
  trans := rejAugTrans spec st₀ R k₀
  nonneg := rejAugTrans_nonneg spec st₀ R k₀
  sum_one := rejAugTrans_sum_one spec st₀ R k₀

/-- **EXACT MULTI-STEP TRAJECTORY MARGINAL IDENTITY FOR `rejAugKernel`**:
    Projecting `markovPathSpace (rejAugKernel spec st₀ R k₀) (initRejAugState st₀) m`
    onto `.st` reproduces `markovPathSpace (shiftedKernel (fullThreeBandKernel spec) k₀) st₀ m`
    **IDENTICALLY** (ZERO TV error across all `m` window steps)! -/
theorem rejAugPathSpace_marginal_eq_markov {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R k₀ m : ℕ)
    (E : (Fin (m + 1) → FullProcessState n L_idx) → Prop) :
    (markovPathSpace (rejAugKernel spec st₀ R k₀) (initRejAugState st₀) m).probOf
      (fun ω_aug => E (fun i => (ω_aug i).st)) =
    (markovPathSpace (shiftedKernel (fullThreeBandKernel spec) k₀) st₀ m).probOf E :=
  markovPathSpace_lumpable_marginal
    (rejAugKernel spec st₀ R k₀)
    (shiftedKernel (fullThreeBandKernel spec) k₀)
    (fun aug => aug.st)
    (fun t aug nextSt => rejAugTrans_marginal_eq spec st₀ R k₀ t aug nextSt)
    (initRejAugState st₀) m E

/-- **DETERMINISTIC MULTI-STEP REJECTION-SAMPLING SANDWICH ON `rejAugKernel`**:
    For every step `t < m` of a positive-probability augmented step `aug → next` where
    `aug.st.aborted = false`, `aug.st.openSet ⊆ st₀.openSet`, active cells are nonempty,
    and `next.anyExhaust = false`:
    - `next.st.openSet ⊆ aug.st.openSet` (hence `⊆ st₀.openSet` inductively!),
    - `aug.st.placed ⊆ next.st.placed`,
    - `next.firstOpen ⊆ aug.firstOpen ∪ (next.st.placed \ aug.st.placed)`,
    - `next.st.placed \ aug.st.placed ⊆ next.allProps`!
    Therefore inductively across the ENTIRE `m`-step window, whenever `(ω_aug (Fin.last m)).anyExhaust = false`,
    `(ω_aug (Fin.last m)).firstOpen ⊆ (ω_aug (Fin.last m)).st.placed \ st₀.placed ⊆ (ω_aug (Fin.last m)).allProps`! -/
theorem rejAugStep_deterministic_sandwich {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R k₀ t : ℕ)
    (aug next : RejAugState n L_idx)
    (hG : aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
      (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0))
    (hDisj : Disjoint aug.st.openSet aug.st.placed)
    (hPos : 0 < rejAugTrans spec st₀ R k₀ t aug next)
    (hNoEx : next.anyExhaust = false) :
    next.st.openSet ⊆ aug.st.openSet ∧
    aug.st.placed ⊆ next.st.placed ∧
    (next.firstOpen \ aug.firstOpen) ⊆ (next.st.placed \ aug.st.placed) ∧
    (next.st.placed \ aug.st.placed) ⊆ next.allProps := by
  unfold rejAugTrans at hPos
  dsimp only at hPos
  rw [if_pos hG] at hPos
  -- Extract a witness `(c, u, fb, vc, tc)` with `next = rejAugStepState ...`!
  have hWit : ∃ c ∈ spec.A_cur (k₀ + t),
      ∃ (u : Fin R → {x // x ∈ st₀.openSet ∩ spec.cellPts c})
        (fb : Fin n × Fin n), fb ∈ aug.st.openSet ∩ spec.cellPts c ∧
      ∃ (vc : L_idx → Bool) (tc : (Fin n × Fin n) → Bool),
        next = rejAugStepState spec.linePts aug (aug.st.openSet ∩ spec.cellPts c) R
          (fun r => (u r).1) fb vc tc := by
    by_contra hNone
    push Not at hNone
    have hZ : (∑ c ∈ spec.A_cur (k₀ + t), spec.pCell (k₀ + t) c *
        ((1 / (((st₀.openSet ∩ spec.cellPts c).card : ℝ) ^ R)) *
          ∑ u : Fin R → {x // x ∈ st₀.openSet ∩ spec.cellPts c},
            (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
                ∑ virtCoins : L_idx → Bool,
                  bernWeight (pVirtOfState spec (k₀ + t) aug.st) virtCoins *
                    ∑ thinCoins : (Fin n × Fin n) → Bool,
                      bernWeight (pThinOfState spec (k₀ + t) aug.st) thinCoins *
                        (if next = rejAugStepState spec.linePts aug
                            (aug.st.openSet ∩ spec.cellPts c) R (fun r => (u r).1) fb
                            virtCoins thinCoins
                          then (1 : ℝ) else 0))) = 0 :=
      Finset.sum_eq_zero fun c hc => by
        have hU : (∑ u : Fin R → {x // x ∈ st₀.openSet ∩ spec.cellPts c},
            (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
                ∑ virtCoins : L_idx → Bool,
                  bernWeight (pVirtOfState spec (k₀ + t) aug.st) virtCoins *
                    ∑ thinCoins : (Fin n × Fin n) → Bool,
                      bernWeight (pThinOfState spec (k₀ + t) aug.st) thinCoins *
                        (if next = rejAugStepState spec.linePts aug
                            (aug.st.openSet ∩ spec.cellPts c) R (fun r => (u r).1) fb
                            virtCoins thinCoins
                          then (1 : ℝ) else 0)) = 0 :=
          Finset.sum_eq_zero fun u _ => by
            have hFb : (∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
                ∑ virtCoins : L_idx → Bool,
                  bernWeight (pVirtOfState spec (k₀ + t) aug.st) virtCoins *
                    ∑ thinCoins : (Fin n × Fin n) → Bool,
                      bernWeight (pThinOfState spec (k₀ + t) aug.st) thinCoins *
                        (if next = rejAugStepState spec.linePts aug
                            (aug.st.openSet ∩ spec.cellPts c) R (fun r => (u r).1) fb
                            virtCoins thinCoins
                          then (1 : ℝ) else 0)) = 0 :=
              Finset.sum_eq_zero fun fb hfb => Finset.sum_eq_zero fun vc _ => by
                rw [Finset.sum_eq_zero fun tc _ => by
                  rw [if_neg (hNone c hc u fb hfb vc tc), mul_zero], mul_zero]
            rw [hFb, mul_zero]
        rw [hU, mul_zero, mul_zero]
    linarith
  rcases hWit with ⟨c, hc, u, fb, hfb, vc, tc, hEqNext⟩
  subst hEqNext
  dsimp only [rejAugStepState] at hNoEx ⊢
  set w := rejPick (aug.st.openSet ∩ spec.cellPts c) R (fun r => (u r).1) fb
  have hHit : ∃ r : Fin R, (u r).1 ∈ aug.st.openSet ∩ spec.cellPts c := by
    have hOrF : aug.anyExhaust = false ∧
        decide (∀ r : Fin R, (u r).1 ∉ aug.st.openSet ∩ spec.cellPts c) = false :=
      Bool.or_eq_false_iff.mp hNoEx
    have hNotAll : ¬ ∀ r : Fin R, (u r).1 ∉ aug.st.openSet ∩ spec.cellPts c :=
      of_decide_eq_false hOrF.2
    push Not at hNotAll
    exact hNotAll
  have hwMemProps : ∃ r : Fin R, w = (u r).1 :=
    rejPick_mem_proposals_of_hit R (fun r => (u r).1) hHit
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `next.st.openSet ⊆ aug.st.openSet`
    intro x hx
    unfold stepFromCoins at hx
    dsimp only at hx
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
  · -- `aug.st.placed ⊆ next.st.placed`
    intro x hx
    unfold stepFromCoins
    exact Finset.mem_insert_of_mem hx
  · -- `(next.firstOpen \ aug.firstOpen) ⊆ (next.st.placed \ aug.st.placed)`
    intro x hx
    have hxU := (Finset.mem_sdiff.mp hx).1
    have hxNotA := (Finset.mem_sdiff.mp hx).2
    rcases Finset.mem_union.mp hxU with hxA | hxNew
    · exact absurd hxA hxNotA
    · split_ifs at hxNew with hR h0In
      · have hxEq : x = (u ⟨0, hR⟩).1 := Finset.mem_singleton.mp hxNew
        have hwEq : w = (u ⟨0, hR⟩).1 := by
          cases R with
          | zero => omega
          | succ R' =>
            exact rejPick_eq_first_of_open (fun r => (u r).1) fb h0In
        rw [Finset.mem_sdiff]
        refine ⟨?_, ?_⟩
        · unfold stepFromCoins; rw [hxEq, ← hwEq]; exact Finset.mem_insert_self _ _
        · intro hxPl
          rw [hxEq] at hxPl
          exact Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp h0In).1 hxPl
      · exact absurd hxNew (Finset.notMem_empty x)
      · exact absurd hxNew (Finset.notMem_empty x)
  · -- `(next.st.placed \ aug.st.placed) ⊆ next.allProps`
    intro x hx
    have hxPl := (Finset.mem_sdiff.mp hx).1
    have hxNot := (Finset.mem_sdiff.mp hx).2
    unfold stepFromCoins at hxPl
    rcases Finset.mem_insert.mp hxPl with rfl | hxOld
    · rcases hwMemProps with ⟨r, hr⟩
      rw [hr]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
    · exact absurd hxOld hxNot

/-- **ONE-STEP REJECTION EXHAUSTION PROBABILITY BOUND ON `rejAugTrans`**:
    If `aug.anyExhaust = false` and every active cell `c ∈ spec.A_cur (k₀ + t)` retains at least
    density ratio `ρ_min` of its frozen open set `st₀.openSet ∩ spec.cellPts c`, then the one-step
    probability that `next.anyExhaust = true` is at most `(1 - ρ_min)^R`! -/
theorem rejAugTrans_exhaust_prob_le {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R k₀ t : ℕ)
    (aug : RejAugState n L_idx) {ρ_min : ℝ} (hρ0 : 0 ≤ ρ_min) (hρ1 : ρ_min ≤ 1)
    (hNotEx : aug.anyExhaust = false)
    (hG : aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
      (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0))
    (hDens : ∀ c ∈ spec.A_cur (k₀ + t),
      ρ_min * ((st₀.openSet ∩ spec.cellPts c).card : ℝ) ≤
        ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) :
    (∑ next : RejAugState n L_idx,
      if next.anyExhaust = true then rejAugTrans spec st₀ R k₀ t aug next else 0) ≤
    (1 - ρ_min) ^ R := by
  set j := k₀ + t
  have hPull : ∀ next : RejAugState n L_idx,
      (if next.anyExhaust = true then rejAugTrans spec st₀ R k₀ t aug next else 0) =
      ∑ c ∈ spec.A_cur j,
        spec.pCell j c *
          ((1 / (((st₀.openSet ∩ spec.cellPts c).card : ℝ) ^ R)) *
            ∑ u : Fin R → {x // x ∈ st₀.openSet ∩ spec.cellPts c},
              (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
                ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
                  ∑ virtCoins : L_idx → Bool,
                    bernWeight (pVirtOfState spec j aug.st) virtCoins *
                      ∑ thinCoins : (Fin n × Fin n) → Bool,
                        bernWeight (pThinOfState spec j aug.st) thinCoins *
                          (if next.anyExhaust = true ∧
                              next = rejAugStepState spec.linePts aug
                                (aug.st.openSet ∩ spec.cellPts c) R (fun r => (u r).1) fb
                                virtCoins thinCoins
                            then (1 : ℝ) else 0)) := by
    intro next
    unfold rejAugTrans; dsimp only [j]; rw [if_pos hG]
    by_cases hEx : next.anyExhaust = true
    · simp only [hEx, true_and, ↓reduceIte]
    · rw [if_neg hEx]
      exact (Finset.sum_eq_zero fun c _ => by
        have hIn : (∑ u : Fin R → {x // x ∈ st₀.openSet ∩ spec.cellPts c},
            (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
                ∑ virtCoins : L_idx → Bool,
                  bernWeight (pVirtOfState spec (k₀ + t) aug.st) virtCoins *
                    ∑ thinCoins : (Fin n × Fin n) → Bool,
                      bernWeight (pThinOfState spec (k₀ + t) aug.st) thinCoins *
                        (if next.anyExhaust = true ∧
                            next = rejAugStepState spec.linePts aug
                              (aug.st.openSet ∩ spec.cellPts c) R (fun r => (u r).1) fb
                              virtCoins thinCoins
                          then (1 : ℝ) else 0)) = 0 :=
          Finset.sum_eq_zero fun u _ => by
            rw [Finset.sum_eq_zero fun fb _ => Finset.sum_eq_zero fun vc _ => by
              rw [Finset.sum_eq_zero fun tc _ => by simp [hEx], mul_zero], mul_zero]
        rw [hIn, mul_zero, mul_zero]).symm
  simp_rw [hPull]
  rw [Finset.sum_comm]
  have hEachCell : ∀ c ∈ spec.A_cur j,
      (∑ next : RejAugState n L_idx,
        spec.pCell j c *
          ((1 / (((st₀.openSet ∩ spec.cellPts c).card : ℝ) ^ R)) *
            ∑ u : Fin R → {x // x ∈ st₀.openSet ∩ spec.cellPts c},
              (1 / ((aug.st.openSet ∩ spec.cellPts c).card : ℝ)) *
                ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c,
                  ∑ virtCoins : L_idx → Bool,
                    bernWeight (pVirtOfState spec j aug.st) virtCoins *
                      ∑ thinCoins : (Fin n × Fin n) → Bool,
                        bernWeight (pThinOfState spec j aug.st) thinCoins *
                          (if next.anyExhaust = true ∧
                              next = rejAugStepState spec.linePts aug
                                (aug.st.openSet ∩ spec.cellPts c) R (fun r => (u r).1) fb
                                virtCoins thinCoins
                            then (1 : ℝ) else 0))) ≤
      spec.pCell j c * (1 - ρ_min) ^ R := by
    intro c hc
    set V := aug.st.openSet ∩ spec.cellPts c
    set F := st₀.openSet ∩ spec.cellPts c
    have hVF : V ⊆ F := Finset.inter_subset_inter_right hG.2.1
    have hVNe : V.card ≠ 0 := hG.2.2 c hc
    have hVPos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hVNe)
    have hFNe : F.Nonempty := (Finset.card_pos.mp (Nat.pos_of_ne_zero hVNe)).mono hVF
    have hFPos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFNe.card_pos
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have hSumU : (∑ u : Fin R → {x // x ∈ F},
        ∑ next : RejAugState n L_idx,
          (1 / (V.card : ℝ)) *
            ∑ fb ∈ V,
              ∑ virtCoins : L_idx → Bool,
                bernWeight (pVirtOfState spec j aug.st) virtCoins *
                  ∑ thinCoins : (Fin n × Fin n) → Bool,
                    bernWeight (pThinOfState spec j aug.st) thinCoins *
                      (if next.anyExhaust = true ∧
                          next = rejAugStepState spec.linePts aug V R (fun r => (u r).1) fb
                            virtCoins thinCoins
                        then (1 : ℝ) else 0)) =
        ∑ u : Fin R → {x // x ∈ F}, if ∀ r : Fin R, (u r).1 ∉ V then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hInnerFb : ∀ fb ∈ V,
          (∑ next : RejAugState n L_idx,
            ∑ virtCoins : L_idx → Bool,
              bernWeight (pVirtOfState spec j aug.st) virtCoins *
                ∑ thinCoins : (Fin n × Fin n) → Bool,
                  bernWeight (pThinOfState spec j aug.st) thinCoins *
                    (if next.anyExhaust = true ∧
                        next = rejAugStepState spec.linePts aug V R (fun r => (u r).1) fb
                          virtCoins thinCoins
                      then (1 : ℝ) else 0)) =
          if ∀ r : Fin R, (u r).1 ∉ V then (1 : ℝ) else 0 := by
        intro fb _
        rw [Finset.sum_comm]
        have hInnerVc : ∀ vc : L_idx → Bool,
            (∑ next : RejAugState n L_idx,
              bernWeight (pVirtOfState spec j aug.st) vc *
                ∑ thinCoins : (Fin n × Fin n) → Bool,
                  bernWeight (pThinOfState spec j aug.st) thinCoins *
                    (if next.anyExhaust = true ∧
                        next = rejAugStepState spec.linePts aug V R (fun r => (u r).1) fb vc thinCoins
                      then (1 : ℝ) else 0)) =
            bernWeight (pVirtOfState spec j aug.st) vc *
              (if ∀ r : Fin R, (u r).1 ∉ V then (1 : ℝ) else 0) := by
          intro vc
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          have hInnerTc : ∀ tc : (Fin n × Fin n) → Bool,
              (∑ next : RejAugState n L_idx,
                bernWeight (pThinOfState spec j aug.st) tc *
                  (if next.anyExhaust = true ∧
                      next = rejAugStepState spec.linePts aug V R (fun r => (u r).1) fb vc tc
                    then (1 : ℝ) else 0)) =
              bernWeight (pThinOfState spec j aug.st) tc *
                (if ∀ r : Fin R, (u r).1 ∉ V then (1 : ℝ) else 0) := by
            intro tc
            rw [← Finset.mul_sum]
            congr 1
            set target := rejAugStepState spec.linePts aug V R (fun r => (u r).1) fb vc tc
            rw [Finset.sum_eq_single target]
            · have hTEx : target.anyExhaust = decide (∀ r : Fin R, (u r).1 ∉ V) := by
                dsimp only [target, rejAugStepState]; rw [hNotEx]; rfl
              simp [hTEx]
            · intro next _ hne; simp [hne]
            · intro h; exact (h (Finset.mem_univ target)).elim
          simp_rw [hInnerTc, ← Finset.sum_mul, sum_bernWeight, one_mul]
        simp_rw [hInnerVc, ← Finset.sum_mul, sum_bernWeight, one_mul]
      rw [Finset.sum_congr rfl hInnerFb, Finset.sum_const, nsmul_eq_mul]
      field_simp [hVPos.ne']
    rw [hSumU, finite_rejection_sampler_miss_prob F V hVF hFNe R]
    refine mul_le_mul_of_nonneg_left ?_ (spec.hp0 j c hc)
    have hRatioLe1 : (V.card : ℝ) / (F.card : ℝ) ≤ 1 := by
      rw [div_le_one hFPos]; exact_mod_cast Finset.card_le_card hVF
    have hRatioGe : ρ_min ≤ (V.card : ℝ) / (F.card : ℝ) := by
      rw [le_div_iff₀ hFPos]; exact hDens c hc
    exact pow_le_pow_left₀ (by linarith) (by linarith) R
  calc _ ≤ ∑ c ∈ spec.A_cur j, spec.pCell j c * (1 - ρ_min) ^ R := Finset.sum_le_sum hEachCell
    _ = (∑ c ∈ spec.A_cur j, spec.pCell j c) * (1 - ρ_min) ^ R := by rw [← Finset.sum_mul]
    _ = (1 - ρ_min) ^ R := by rw [spec.hpSum j, one_mul]

/-- **MULTI-STEP REJECTION EXHAUSTION TAIL ON `rejAugKernel` (`≤ m * (1 - ρ_min)^R`)**:
    Across an `m`-step frozen window starting at `st₀`, the probability that the rejection sampler
    ever exhausts (`anyExhaust = true`) while every step stays in the good density band
    `|V_t(c)| ≥ ρ_min * |V_0(c)|` is AT MOST `m * (1 - ρ_min)^R`! -/
theorem rejAugPathSpace_exhaust_prob_le {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R k₀ m : ℕ)
    {ρ_min : ℝ} (hρ0 : 0 ≤ ρ_min) (hρ1 : ρ_min ≤ 1) :
    let GoodDens : ℕ → FullProcessState n L_idx → Prop := fun t st =>
      st.aborted = false ∧ st.openSet ⊆ st₀.openSet ∧
      (∀ c ∈ spec.A_cur (k₀ + t),
        (st.openSet ∩ spec.cellPts c).card ≠ 0 ∧
        ρ_min * ((st₀.openSet ∩ spec.cellPts c).card : ℝ) ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ))
    (markovPathSpace (rejAugKernel spec st₀ R k₀) (initRejAugState st₀) m).probOf
      (fun ω_aug => (ω_aug (Fin.last m)).anyExhaust = true ∧
        ∀ t : Fin m, GoodDens t.1 (ω_aug t.castSucc).st) ≤
    (m : ℝ) * (1 - ρ_min) ^ R := by
  intro GoodDens
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    unfold FinProbSpace.probOf markovPathSpace
    dsimp only
    exact le_of_eq (Finset.sum_eq_zero fun ω_aug _ => by
      split_ifs with h
      · unfold pathWeight; simp only [Fin.prod_univ_zero, mul_one]
        by_cases h0 : ω_aug 0 = initRejAugState st₀
        · have hEx := h.1
          have hLast0 : (Fin.last 0 : Fin 1) = 0 := rfl
          rw [hLast0, h0] at hEx
          simp [initRejAugState] at hEx
        · exact if_neg h0
      · rfl)
  | succ m ih =>
    unfold FinProbSpace.probOf markovPathSpace at ih ⊢
    dsimp only at ih ⊢
    let K := rejAugKernel spec st₀ R k₀
    let a₀ := initRejAugState st₀
    let eAug : (Fin (m + 2) → RejAugState n L_idx) ≃
        (Fin (m + 1) → RejAugState n L_idx) × RejAugState n L_idx := {
      toFun := fun ω => (fun i => ω i.castSucc, ω (Fin.last (m + 1)))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun ω => by ext i; refine Fin.lastCases (by simp) (fun j => by simp) i
      right_inv := fun ⟨f, s⟩ => Prod.ext (by ext i; simp) (by simp)
    }
    rw [← Equiv.sum_comp eAug.symm, Fintype.sum_prod_type]
    have hTermLe : ∀ (f : Fin (m + 1) → RejAugState n L_idx) (a' : RejAugState n L_idx),
        (if (eAug.symm (f, a') (Fin.last (m + 1))).anyExhaust = true ∧
            ∀ t : Fin (m + 1), GoodDens t.1 (eAug.symm (f, a') t.castSucc).st
          then pathWeight K a₀ (m + 1) (eAug.symm (f, a')) else 0) ≤
        (if (f (Fin.last m)).anyExhaust = true ∧ ∀ t : Fin m, GoodDens t.1 (f t.castSucc).st
          then pathWeight K a₀ m f * K.trans m (f (Fin.last m)) a' else 0) +
        (if (f (Fin.last m)).anyExhaust = false ∧ GoodDens m (f (Fin.last m)).st ∧ a'.anyExhaust = true
          then pathWeight K a₀ m f * K.trans m (f (Fin.last m)) a' else 0) := by
      intro f a'
      have hPW : pathWeight K a₀ (m + 1) (eAug.symm (f, a')) =
          pathWeight K a₀ m f * K.trans m (f (Fin.last m)) a' := by
        unfold pathWeight
        have hSnoc : eAug.symm (f, a') = Fin.snoc (α := fun _ => RejAugState n L_idx) f a' := rfl
        rw [hSnoc, Fin.prod_univ_castSucc, ← mul_assoc]
        have h0 : Fin.snoc (α := fun _ => RejAugState n L_idx) f a' (0 : Fin (m + 2)) = f 0 := by
          have h0c : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
          rw [h0c]; simp only [Fin.snoc_castSucc]
        rw [h0]
        congr 1
        · congr 1
          refine Finset.prod_congr rfl fun k _ => ?_
          have h1 : Fin.snoc (α := fun _ => RejAugState n L_idx) f a' k.castSucc.castSucc = f k.castSucc := by
            simp only [Fin.snoc_castSucc]
          have h2 : Fin.snoc (α := fun _ => RejAugState n L_idx) f a' k.castSucc.succ = f k.succ := by
            have hEq : k.castSucc.succ = k.succ.castSucc := Fin.ext (by simp)
            rw [hEq]; simp only [Fin.snoc_castSucc]
          rw [h1, h2]; rfl
        · have h1 : Fin.snoc (α := fun _ => RejAugState n L_idx) f a' (Fin.last m).castSucc = f (Fin.last m) := by
            simp only [Fin.snoc_castSucc]
          have h2 : Fin.snoc (α := fun _ => RejAugState n L_idx) f a' (Fin.last (m + 1)) = a' := by
            simp only [Fin.snoc_last]
          have hLastEq : (Fin.last m : Fin (m + 1)).succ = Fin.last (m + 1) := by ext; simp
          rw [hLastEq, h1, h2]; rfl
      have hPWNN : 0 ≤ pathWeight K a₀ m f * K.trans m (f (Fin.last m)) a' :=
        mul_nonneg (pathWeight_nonneg K a₀ m f) (K.nonneg m (f (Fin.last m)) a')
      have hLastVal : eAug.symm (f, a') (Fin.last (m + 1)) = a' := by
        change Fin.snoc (α := fun _ => RejAugState n L_idx) f a' (Fin.last (m + 1)) = a'
        simp only [Fin.snoc_last]
      have hCastVal : ∀ t : Fin (m + 1), eAug.symm (f, a') t.castSucc = f t := fun t => by
        change Fin.snoc (α := fun _ => RejAugState n L_idx) f a' t.castSucc = f t
        simp only [Fin.snoc_castSucc]
      rw [hPW, hLastVal]
      by_cases hCond : a'.anyExhaust = true ∧ ∀ t : Fin (m + 1), GoodDens t.1 (eAug.symm (f, a') t.castSucc).st
      · rw [if_pos hCond]
        have hGoodAll : ∀ t : Fin (m + 1), GoodDens t.1 (f t).st := fun t => by
          have := hCond.2 t; rw [hCastVal t] at this; exact this
        have hGoodPre : ∀ t : Fin m, GoodDens t.1 (f t.castSucc).st := fun t => hGoodAll t.castSucc
        have hGoodM : GoodDens m (f (Fin.last m)).st := hGoodAll (Fin.last m)
        cases hFEx : (f (Fin.last m)).anyExhaust
        · rw [if_neg (by simp), if_pos ⟨rfl, hGoodM, hCond.1⟩, zero_add]
        · rw [if_pos ⟨rfl, hGoodPre⟩, if_neg (by simp), add_zero]
      · rw [if_neg hCond]
        exact add_nonneg (by split_ifs <;> [exact hPWNN; exact le_rfl])
          (by split_ifs <;> [exact hPWNN; exact le_rfl])
    have hPart1 : (∑ f : Fin (m + 1) → RejAugState n L_idx, ∑ a' : RejAugState n L_idx,
          if (f (Fin.last m)).anyExhaust = true ∧ ∀ t : Fin m, GoodDens t.1 (f t.castSucc).st
          then pathWeight K a₀ m f * K.trans m (f (Fin.last m)) a' else 0) ≤
        (m : ℝ) * (1 - ρ_min) ^ R := by
      have hCollapse : ∀ f : Fin (m + 1) → RejAugState n L_idx,
          (∑ a' : RejAugState n L_idx,
            if (f (Fin.last m)).anyExhaust = true ∧ ∀ t : Fin m, GoodDens t.1 (f t.castSucc).st
            then pathWeight K a₀ m f * K.trans m (f (Fin.last m)) a' else 0) =
          if (f (Fin.last m)).anyExhaust = true ∧ ∀ t : Fin m, GoodDens t.1 (f t.castSucc).st
          then pathWeight K a₀ m f else 0 := fun f => by
        by_cases h : (f (Fin.last m)).anyExhaust = true ∧ ∀ t : Fin m, GoodDens t.1 (f t.castSucc).st
        · simp only [if_pos h, ← Finset.mul_sum, K.sum_one, mul_one]
        · simp only [if_neg h, Finset.sum_const_zero]
      simp_rw [hCollapse]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun f _ => ?_)) ih
      by_cases hC : (f (Fin.last m)).anyExhaust = true ∧ ∀ t : Fin m, GoodDens t.1 (f t.castSucc).st
      · simp only [if_pos hC]; rfl
      · simp only [if_neg hC]
    have hPart2 : (∑ f : Fin (m + 1) → RejAugState n L_idx, ∑ a' : RejAugState n L_idx,
          if (f (Fin.last m)).anyExhaust = false ∧ GoodDens m (f (Fin.last m)).st ∧ a'.anyExhaust = true
          then pathWeight K a₀ m f * K.trans m (f (Fin.last m)) a' else 0) ≤
        (1 - ρ_min) ^ R := by
      have hEachF : ∀ f : Fin (m + 1) → RejAugState n L_idx,
          (∑ a' : RejAugState n L_idx,
            if (f (Fin.last m)).anyExhaust = false ∧ GoodDens m (f (Fin.last m)).st ∧ a'.anyExhaust = true
            then pathWeight K a₀ m f * K.trans m (f (Fin.last m)) a' else 0) ≤
          pathWeight K a₀ m f * (1 - ρ_min) ^ R := by
        intro f
        by_cases hG : (f (Fin.last m)).anyExhaust = false ∧ GoodDens m (f (Fin.last m)).st
        · have hRew : (∑ a' : RejAugState n L_idx,
              if (f (Fin.last m)).anyExhaust = false ∧ GoodDens m (f (Fin.last m)).st ∧ a'.anyExhaust = true
              then pathWeight K a₀ m f * K.trans m (f (Fin.last m)) a' else 0) =
              pathWeight K a₀ m f * (∑ a' : RejAugState n L_idx,
                if a'.anyExhaust = true then K.trans m (f (Fin.last m)) a' else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a' _ => by
              by_cases ha : a'.anyExhaust = true <;> simp [hG.1, hG.2, ha]
          rw [hRew]
          refine mul_le_mul_of_nonneg_left ?_ (pathWeight_nonneg K a₀ m f)
          exact rejAugTrans_exhaust_prob_le spec st₀ R k₀ m (f (Fin.last m)) hρ0 hρ1 hG.1
            ⟨hG.2.1, hG.2.2.1, fun c hc => (hG.2.2.2 c hc).1⟩
            (fun c hc => (hG.2.2.2 c hc).2)
        · have hZ : (∑ a' : RejAugState n L_idx,
              if (f (Fin.last m)).anyExhaust = false ∧ GoodDens m (f (Fin.last m)).st ∧ a'.anyExhaust = true
              then pathWeight K a₀ m f * K.trans m (f (Fin.last m)) a' else 0) = 0 :=
            Finset.sum_eq_zero fun a' _ => if_neg (fun h => hG ⟨h.1, h.2.1⟩)
          rw [hZ]
          exact mul_nonneg (pathWeight_nonneg K a₀ m f) (pow_nonneg (by linarith) R)
      calc _ ≤ ∑ f : Fin (m + 1) → RejAugState n L_idx, pathWeight K a₀ m f * (1 - ρ_min) ^ R :=
            Finset.sum_le_sum fun f _ => hEachF f
        _ = (∑ f : Fin (m + 1) → RejAugState n L_idx, pathWeight K a₀ m f) * (1 - ρ_min) ^ R := by
            rw [← Finset.sum_mul]
        _ = (1 - ρ_min) ^ R := by
            have hSumOne : ∑ f : Fin (m + 1) → RejAugState n L_idx, pathWeight K a₀ m f = 1 :=
              (markovPathSpace K a₀ m).sum_prob
            rw [hSumOne, one_mul]
    refine le_trans (b := ∑ f : Fin (m + 1) → RejAugState n L_idx, ∑ a' : RejAugState n L_idx,
        if (eAug.symm (f, a') (Fin.last (m + 1))).anyExhaust = true ∧
            ∀ t : Fin (m + 1), GoodDens t.1 (eAug.symm (f, a') t.castSucc).st
        then pathWeight K a₀ (m + 1) (eAug.symm (f, a')) else 0)
      (le_of_eq (Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun a' _ => ?_)) ?_
    · by_cases hC : (eAug.symm (f, a') (Fin.last (m + 1))).anyExhaust = true ∧
          ∀ t : Fin (m + 1), GoodDens t.1 (eAug.symm (f, a') t.castSucc).st
      · simp only [if_pos hC]; rfl
      · simp only [if_neg hC]
    · calc (∑ f : Fin (m + 1) → RejAugState n L_idx, ∑ a' : RejAugState n L_idx,
              if (eAug.symm (f, a') (Fin.last (m + 1))).anyExhaust = true ∧
                  ∀ t : Fin (m + 1), GoodDens t.1 (eAug.symm (f, a') t.castSucc).st
              then pathWeight K a₀ (m + 1) (eAug.symm (f, a')) else 0)
        ≤ ∑ f : Fin (m + 1) → RejAugState n L_idx, ∑ a' : RejAugState n L_idx,
              ((if (f (Fin.last m)).anyExhaust = true ∧ ∀ t : Fin m, GoodDens t.1 (f t.castSucc).st
                then pathWeight K a₀ m f * K.trans m (f (Fin.last m)) a' else 0) +
               (if (f (Fin.last m)).anyExhaust = false ∧ GoodDens m (f (Fin.last m)).st ∧ a'.anyExhaust = true
                then pathWeight K a₀ m f * K.trans m (f (Fin.last m)) a' else 0)) :=
            Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun a' _ => hTermLe f a'
      _ = (∑ f : Fin (m + 1) → RejAugState n L_idx, ∑ a' : RejAugState n L_idx,
              if (f (Fin.last m)).anyExhaust = true ∧ ∀ t : Fin m, GoodDens t.1 (f t.castSucc).st
              then pathWeight K a₀ m f * K.trans m (f (Fin.last m)) a' else 0) +
          (∑ f : Fin (m + 1) → RejAugState n L_idx, ∑ a' : RejAugState n L_idx,
              if (f (Fin.last m)).anyExhaust = false ∧ GoodDens m (f (Fin.last m)).st ∧ a'.anyExhaust = true
              then pathWeight K a₀ m f * K.trans m (f (Fin.last m)) a' else 0) := by
            simp_rw [Finset.sum_add_distrib]
      _ ≤ (m : ℝ) * (1 - ρ_min) ^ R + (1 - ρ_min) ^ R := add_le_add hPart1 hPart2
      _ = ((m + 1 : ℕ) : ℝ) * (1 - ρ_min) ^ R := by push_cast; ring

/-! ### 7. Concrete `E_con^+` Three-Term Upper-Barrier Decomposition & Freedman Tail (Theorem 8.3) -/

/-- Weighted realization count `∑_{f ∈ F} w f * 1_{plOf f ⊆ st.placed ∧ opOf f ⊆ st.openSet}`
    for any finite family `F` of mixed placed/open configurations. -/
noncomputable def weightedRealizationCount {n : ℕ} {L_idx F : Type*}
    (U : Finset F) (w : F → ℝ) (plOf opOf : F → Finset (Fin n × Fin n))
    (st : FullProcessState n L_idx) : ℝ :=
  ∑ f ∈ U, if plOf f ⊆ st.placed ∧ opOf f ⊆ st.openSet then w f else 0

/-- Exact three-term decomposition `(X st' - B') - (X st - B) = Δin - Δcomp - Δout`
    where `Δin ≥ 0` (newly created realizations) and `Δout ≥ 0` (destroyed realizations)
    require ZERO worst-case downward jump cap on `Δout`! -/
theorem weightedRealizationCount_threeTerm_decomp {n : ℕ} {L_idx F : Type*}
    (U : Finset F) (w : F → ℝ) (hw : ∀ f ∈ U, 0 ≤ w f)
    (plOf opOf : F → Finset (Fin n × Fin n))
    (st st' : FullProcessState n L_idx) (B B' : ℝ) :
    let X := weightedRealizationCount U w plOf opOf
    let Δin := ∑ f ∈ U,
      if ¬ (plOf f ⊆ st.placed ∧ opOf f ⊆ st.openSet) ∧
          (plOf f ⊆ st'.placed ∧ opOf f ⊆ st'.openSet) then w f else 0
    let Δcomp := B' - B
    let Δout := ∑ f ∈ U,
      if (plOf f ⊆ st.placed ∧ opOf f ⊆ st.openSet) ∧
          ¬ (plOf f ⊆ st'.placed ∧ opOf f ⊆ st'.openSet) then w f else 0
    (X st' - B') - (X st - B) = Δin - Δcomp - Δout ∧ 0 ≤ Δin ∧ 0 ≤ Δout := by
  intro X Δin Δcomp Δout
  refine ⟨?_, ?_, ?_⟩
  · have hDiff : X st' - X st = Δin - Δout := by
      unfold X weightedRealizationCount
      dsimp only [Δin, Δout]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases h1 : plOf f ⊆ st.placed ∧ opOf f ⊆ st.openSet <;>
      by_cases h2 : plOf f ⊆ st'.placed ∧ opOf f ⊆ st'.openSet <;>
        simp [h1, h2]
    dsimp only [Δcomp]
    linarith
  · exact Finset.sum_nonneg fun f hf => by split_ifs; exact hw f hf; exact le_rfl
  · exact Finset.sum_nonneg fun f hf => by split_ifs; exact hw f hf; exact le_rfl

/-- **POLYMORPHIC `E_con^+` WEIGHTED REALIZATION UPPER-BARRIER TAIL ON `fullThreeBandKernel`**:
    Automatically discharges `hDecompGood` and `hOutNNGood` of `stopped_upperBarrier_freedman_family`
    for ANY finite family of nonnegative weighted mixed placed/open realization counts
    `Z_r(k) = X_r(st_k) - B_r(k)` (requiring ZERO worst-case downward jump cap on `Δout`!). -/
theorem fullThreeBandKernel_econ_upperBarrier_tail
    {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (rStop : FailureRule (FullProcessState n L_idx) N)
    {ι F : Type*} [Fintype ι]
    (U : ι → Finset F) (w : ι → F → ℝ) (hw : ∀ r, ∀ f ∈ U r, 0 ≤ w r f)
    (plOf opOf : ι → F → Finset (Fin n × Fin n))
    (B : ι → ℕ → ℝ)
    (hZ0 : ∀ r : ι, ∀ pref0 : Fin 1 → FullProcessState n L_idx,
      weightedRealizationCount (U r) (w r) (plOf r) (opOf r) (pref0 0) - B r 0 = 0)
    {B_in B_comp ν_in ν_comp ν_out lam R_F : ℝ}
    (hB_in0 : 0 ≤ B_in) (hB_comp0 : 0 ≤ B_comp)
    (hBpos : 0 < B_in + B_comp) (hνPos : 0 < 3 * (ν_in + ν_comp + ν_out)) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (3 * (ν_in + ν_comp + ν_out) + (B_in + B_comp) * lam / 3)) ≤ lam ^ 2)
    (hInCapGood : ∀ r : ι, ∀ (j : ℕ) (hj : j < N),
      ∀ ω : Fin (N + 1) → FullProcessState n L_idx,
      j < prefixStop rStop ω →
      (∑ f ∈ U r,
        if ¬ (plOf r f ⊆ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).placed ∧
              opOf r f ⊆ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet) ∧
            (plOf r f ⊆ (ω ⟨j + 1, Nat.succ_lt_succ hj⟩).placed ∧
              opOf r f ⊆ (ω ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet)
        then w r f else 0) ≤ B_in)
    (hCompCapGood : ∀ r : ι, ∀ j < N, |B r (j + 1) - B r j| ≤ B_comp)
    (hSuperGood : ∀ r : ι, ∀ (j : ℕ) (hj : j < N),
      ∀ ω : Fin (N + 1) → FullProcessState n L_idx,
      j < prefixStop rStop ω →
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
      μ.condExp (pathFiltration _ N) j
        (fun ω' =>
          (weightedRealizationCount (U r) (w r) (plOf r) (opOf r) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - B r (j + 1)) -
          (weightedRealizationCount (U r) (w r) (plOf r) (opOf r) (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) - B r j)) ω ≤ 0)
    (hQuadInGood : ∀ r : ι, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j (fun ω' =>
            (if hj : j < N then
              ∑ f ∈ U r,
                if ¬ (plOf r f ⊆ (ω' ⟨j, Nat.lt_succ_of_lt hj⟩).placed ∧
                      opOf r f ⊆ (ω' ⟨j, Nat.lt_succ_of_lt hj⟩).openSet) ∧
                    (plOf r f ⊆ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).placed ∧
                      opOf r f ⊆ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet)
                then w r f else 0
            else 0) ^ 2) ω else 0) ≤ ν_in)
    (hQuadCompGood : ∀ r : ι, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j (fun _ => (B r (j + 1) - B r j) ^ 2) ω else 0) ≤ ν_comp)
    (hQuadOutGood : ∀ r : ι, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j (fun ω' =>
            (if hj : j < N then
              ∑ f ∈ U r,
                if (plOf r f ⊆ (ω' ⟨j, Nat.lt_succ_of_lt hj⟩).placed ∧
                    opOf r f ⊆ (ω' ⟨j, Nat.lt_succ_of_lt hj⟩).openSet) ∧
                  ¬ (plOf r f ⊆ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).placed ∧
                    opOf r f ⊆ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet)
                then w r f else 0
            else 0) ^ 2) ω else 0) ≤ ν_out) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
    let Z_pref : ι → (k : Fin (N + 1)) →
        (Fin (k.1 + 1) → FullProcessState n L_idx) → ℝ :=
      fun r k pref =>
        weightedRealizationCount (U r) (w r) (plOf r) (opOf r) (pref (Fin.last k.1)) - B r k.1
    let rUp := ruleBarrierExceed Z_pref lam
    μ.probOf (fun ω => prefixStop rUp ω ≤ N ∧ prefixStop rUp ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι : ℝ) * Real.exp (-R_F) := by
  intro μ Z_pref rUp
  let Δin : ι → ℕ → (Fin (N + 1) → FullProcessState n L_idx) → ℝ :=
    fun r j ω =>
      if hj : j < N then
        ∑ f ∈ U r,
          if ¬ (plOf r f ⊆ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).placed ∧
                opOf r f ⊆ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet) ∧
              (plOf r f ⊆ (ω ⟨j + 1, Nat.succ_lt_succ hj⟩).placed ∧
                opOf r f ⊆ (ω ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet)
          then w r f else 0
      else 0
  let Δcomp : ι → ℕ → (Fin (N + 1) → FullProcessState n L_idx) → ℝ :=
    fun r j _ => B r (j + 1) - B r j
  let Δout : ι → ℕ → (Fin (N + 1) → FullProcessState n L_idx) → ℝ :=
    fun r j ω =>
      if hj : j < N then
        ∑ f ∈ U r,
          if (plOf r f ⊆ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).placed ∧
              opOf r f ⊆ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet) ∧
            ¬ (plOf r f ⊆ (ω ⟨j + 1, Nat.succ_lt_succ hj⟩).placed ∧
              opOf r f ⊆ (ω ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet)
          then w r f else 0
      else 0
  have hLiftEq : ∀ r (j : ℕ) (hj : j ≤ N) (ω : Fin (N + 1) → FullProcessState n L_idx),
      liftPrefixProc Z_pref r j ω =
        weightedRealizationCount (U r) (w r) (plOf r) (opOf r) (ω ⟨j, Nat.lt_succ_of_le hj⟩) - B r j := by
    intro r j hj ω
    unfold liftPrefixProc Z_pref
    rw [dif_pos hj]
    rfl
  have hTail := stopped_upperBarrier_freedman_family μ (pathFiltration _ N) N
    (prefixStop rStop) (fun j hj => prefixStop_gt_isMeasurable hj.le rStop)
    (liftPrefixProc Z_pref) Δin Δcomp Δout
    (fun r ω => by
      unfold liftPrefixProc
      rw [dif_pos (Nat.zero_le N)]
      exact hZ0 r _)
    (fun r k hk => liftPrefixProc_isMeasurable Z_pref r k hk)
    hB_in0 hB_comp0 hBpos hνPos hLamPos hRatio
    (fun r j hj ω _ => by
      rw [hLiftEq r (j + 1) hj ω, hLiftEq r j hj.le ω]
      dsimp only [Δin, Δcomp, Δout]
      rw [dif_pos hj, dif_pos hj]
      exact (weightedRealizationCount_threeTerm_decomp (U r) (w r) (hw r) (plOf r) (opOf r)
        (ω ⟨j, Nat.lt_succ_of_lt hj⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) (B r j) (B r (j + 1))).1)
    (fun r j hj ω _ => by
      dsimp only [Δout]; rw [dif_pos hj]
      exact (weightedRealizationCount_threeTerm_decomp (U r) (w r) (hw r) (plOf r) (opOf r)
        (ω ⟨j, Nat.lt_succ_of_lt hj⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) (B r j) (B r (j + 1))).2.2)
    (fun r j hj ω hI => by
      dsimp only [Δin]; rw [dif_pos hj]; exact hInCapGood r j hj ω hI)
    (fun r j hj _ _ => hCompCapGood r j hj)
    (fun r j hj ω hI => by
      have hFn : (fun ω' => liftPrefixProc Z_pref r (j + 1) ω' - liftPrefixProc Z_pref r j ω') =
          (fun ω' =>
            (weightedRealizationCount (U r) (w r) (plOf r) (opOf r) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - B r (j + 1)) -
            (weightedRealizationCount (U r) (w r) (plOf r) (opOf r) (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) - B r j)) := by
        funext ω'; rw [hLiftEq r (j + 1) hj ω', hLiftEq r j hj.le ω']
      rw [hFn]
      exact hSuperGood r j hj ω hI)
    hQuadInGood hQuadCompGood hQuadOutGood
  refine le_trans (μ.probOf_mono ?_) hTail
  rintro ω ⟨hUpN, hUpLe⟩
  have hEx := (firstFailure_le_iff (fun j => rUp j (pathPrefix ω j))
    ⟨prefixStop rUp ω, Nat.lt_succ_of_le hUpN⟩).mp le_rfl
  rcases hEx with ⟨j, hjLe, r, hLam⟩
  refine ⟨r, j.1, Nat.le_of_lt_succ j.2, le_trans (Fin.le_iff_val_le_val.mp hjLe) hUpLe, ?_⟩
  unfold liftPrefixProc
  rw [dif_pos (Nat.le_of_lt_succ j.2)]
  exact hLam

/-- Concrete specialization of `fullThreeBandKernel_econ_upperBarrier_tail` onto `concretePaperSpecFull`! -/
theorem concretePaperSpecFull_econ_upperBarrier_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι F : Type*} [Fintype ι]
    (U : ι → Finset F) (w : ι → F → ℝ) (hw : ∀ r, ∀ f ∈ U r, 0 ≤ w r f)
    (plOf opOf : ι → F → Finset (Fin n × Fin n))
    (B : ι → ℕ → ℝ)
    (hZ0 : ∀ r : ι, ∀ pref0 : Fin 1 → FullProcessState n (PaperBand1LineIdx n R0),
      weightedRealizationCount (U r) (w r) (plOf r) (opOf r) (pref0 0) - B r 0 = 0)
    {B_in B_comp ν_in ν_comp ν_out lam R_F : ℝ}
    (hB_in0 : 0 ≤ B_in) (hB_comp0 : 0 ≤ B_comp)
    (hBpos : 0 < B_in + B_comp) (hνPos : 0 < 3 * (ν_in + ν_comp + ν_out)) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (3 * (ν_in + ν_comp + ν_out) + (B_in + B_comp) * lam / 3)) ≤ lam ^ 2)
    (hInCapGood : ∀ r : ι, ∀ (j : ℕ) (hj : j < N),
      ∀ ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0),
      j < prefixStop rStop ω →
      (∑ f ∈ U r,
        if ¬ (plOf r f ⊆ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).placed ∧
              opOf r f ⊆ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet) ∧
            (plOf r f ⊆ (ω ⟨j + 1, Nat.succ_lt_succ hj⟩).placed ∧
              opOf r f ⊆ (ω ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet)
        then w r f else 0) ≤ B_in)
    (hCompCapGood : ∀ r : ι, ∀ j < N, |B r (j + 1) - B r j| ≤ B_comp)
    (hSuperGood : ∀ r : ι, ∀ (j : ℕ) (hj : j < N),
      ∀ ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0),
      j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.condExp (pathFiltration _ N) j
        (fun ω' =>
          (weightedRealizationCount (U r) (w r) (plOf r) (opOf r) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - B r (j + 1)) -
          (weightedRealizationCount (U r) (w r) (plOf r) (opOf r) (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) - B r j)) ω ≤ 0)
    (hQuadInGood : ∀ r : ι, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j (fun ω' =>
            (if hj : j < N then
              ∑ f ∈ U r,
                if ¬ (plOf r f ⊆ (ω' ⟨j, Nat.lt_succ_of_lt hj⟩).placed ∧
                      opOf r f ⊆ (ω' ⟨j, Nat.lt_succ_of_lt hj⟩).openSet) ∧
                    (plOf r f ⊆ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).placed ∧
                      opOf r f ⊆ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet)
                then w r f else 0
            else 0) ^ 2) ω else 0) ≤ ν_in)
    (hQuadCompGood : ∀ r : ι, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j (fun _ => (B r (j + 1) - B r j) ^ 2) ω else 0) ≤ ν_comp)
    (hQuadOutGood : ∀ r : ι, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j (fun ω' =>
            (if hj : j < N then
              ∑ f ∈ U r,
                if (plOf r f ⊆ (ω' ⟨j, Nat.lt_succ_of_lt hj⟩).placed ∧
                    opOf r f ⊆ (ω' ⟨j, Nat.lt_succ_of_lt hj⟩).openSet) ∧
                  ¬ (plOf r f ⊆ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).placed ∧
                    opOf r f ⊆ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet)
                then w r f else 0
            else 0) ^ 2) ω else 0) ≤ ν_out) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let Z_pref : ι → (k : Fin (N + 1)) →
        (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
      fun r k pref =>
        weightedRealizationCount (U r) (w r) (plOf r) (opOf r) (pref (Fin.last k.1)) - B r k.1
    let rUp := ruleBarrierExceed Z_pref lam
    μ.probOf (fun ω => prefixStop rUp ω ≤ N ∧ prefixStop rUp ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι : ℝ) * Real.exp (-R_F) :=
  fullThreeBandKernel_econ_upperBarrier_tail
    (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
    rStop U w hw plOf opOf B hZ0 hB_in0 hB_comp0 hBpos hνPos hLamPos hRatio
    hInCapGood hCompCapGood hSuperGood hQuadInGood hQuadCompGood hQuadOutGood

end NoThreeInLine.Closure
