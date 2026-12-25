import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteFourRulesDef
import NoThreeInLine.Closure.ConcreteExtFullWiring
import NoThreeInLine.Closure.ConcreteStkFullWiring
import NoThreeInLine.Closure.ConcreteExtTail

/-!
# Concrete `I_ext` Sharp Pairwise-Overlap Fix, Divisor Bound & Component Tails (`ConcreteExtFamilyInst`)

Closes the scale-critical overlap gap in `ConcreteExtFullWiring.concretePaperSpecFull_mixed_packing_tail_of_fourCycle`
(where bounding `|I_col|` by total lattice count `2n/RB2` before dividing by `Q_min ~ n^{1 + 0.96 ε₀}` gave
`k * (2n/RB2)/Q_min ~ n^{+0.999} → ∞`) AND eliminates the `\hat q_{Band2}(t_k)^{-1}` Band-2 loss on
high-slope lines (`rInf > RB2`) by retaining BOTH `band2KillerSet ∪ band3KillerSet` and the full
`pThinOfState` coin (with ZERO `band2DelProb ≤ hLowMax` assumption via `x + max 0 (H - x) ≥ H`)!

**ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`:**

1. **Elementary Pure-Kernel Divisor Bound (`exists_N_tauMax_le_rpow`) & Super-Polynomial Decay**:
   - `divisors_card_le_C_mul_rpow`: elementary multiplicative proof `d(m) ≤ A^B * m^δ` for all `m ≥ 1, δ > 0`;
   - `exists_N_tauMax_le_rpow`: `∀ δ > 0, ∃ N_tau, ∀ N ≥ N_tau, (tauMax N : ℝ) ≤ (N : ℝ) ^ δ`;
   - `exists_N_poly_mul_exp_neg_sqLog_lt`: `C * n^p * exp(-c * (ln n)^2) < ε` for all large `n`.
2. **All-Open Single-Coin-Faithful Band-2+3 Survival & Sharp High-Slope Pairwise Overlap**:
   - `band23KillerSet`, `hLowLive`, `band23_plus_pThin_ge_hLow_band3_pSub`:
     proves `band2DelProb + band3DelProb + pThinOfState ≥ hLowLive + band3DelProb + pSubLive`
     unconditionally whenever `0 ≤ hLowMax`, `0 ≤ pSub`, `hLowMax + pSub ≤ 1`;
   - `fullThreeBandKernel_oneStep_survive_le_exp_band23_allOpen`: ZERO `\hat q_{Band2}(t_k)^{-1}` loss;
   - `allFourCycleMidpoints`, `band2KillerSet_rInf_bounds_gen`, `card_band23KillerSet_inter_highSlopeLine_le`:
     for `u ≠ v` with `RB2 < rInfVec (primVec (v - u))`, NO collinear point on `L(u, v)` can lie in
     `band2KillerSet`, so `band23KillerSet u ∩ band23KillerSet v ⊆ {u, v} ∪ (openSet ∩ L(u, v)) ∪ allFourCycleMidpoints R0`;
   - `realHitProb_band3KillerSet_inter_sharp` & `realHitProb_band23KillerSet_inter_highSlopeLine_sharp`:
     replaces `(2n/RB2)/Q_min` with `p_col_max + (2 + M_4cyc)/Q_min`, where `p_col_max = O(n^{-1 - η₁})`!
3. **Sharp Retained Mixed Packing & Zero-Band2-Loss High-Slope Line Open-Count Packing**:
   - `fullThreeBandKernel_allOpen_band23_retained_prob_le` (`T_pl = ∅`, full Band-2+3 survival);
   - `concretePaperSpecFull_highSlopeLine_open_packing_tail_sharp` (`m = 1`, `C_pair = O(1)`, `(1/4)^s` tail);
   - `concretePaperSpecFull_mixed_packing_tail_sharp` (arbitrary mixed placed+open packing with `C_pair = O(1)`!).
4. **Concrete `I_ext` Component Rules (`ruleExtHighSlopeLineOpen`, `ruleExtFourCycle`, `ruleExtThreeStar`)
   & Deterministic Sharp-Overlap Discharge (`not_ruleExtHighSlopeLineOpen_implies_colHit_le`)**.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Elementary Pure-Kernel Divisor Bound `tauMax N ≤ N^δ` & Super-Polynomial Tail Helpers -/

private lemma divisors_mul_card_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hSub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro d hd
    have hdDvd : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    let g := Nat.gcd d a
    have hgDvdD : g ∣ d := Nat.gcd_dvd_left d a
    have hgDvdA : g ∣ a := Nat.gcd_dvd_right d a
    have hgPos : 0 < g := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
    have hCop : Nat.Coprime (d / g) (a / g) := Nat.coprime_div_gcd_div_gcd hgPos
    have hDvdMul : d / g ∣ (a / g) * b := by
      rcases hdDvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have h1 : g * ((a / g) * b) = g * ((d / g) * q) := by
        calc g * ((a / g) * b) = (g * (a / g)) * b := by ring
          _ = a * b := by rw [Nat.mul_div_cancel' hgDvdA]
          _ = d * q := hq
          _ = (g * (d / g)) * q := by rw [Nat.mul_div_cancel' hgDvdD]
          _ = g * ((d / g) * q) := by ring
      exact Nat.eq_of_mul_eq_mul_left hgPos h1
    have hDvdB : d / g ∣ b := hCop.dvd_of_dvd_mul_left hDvdMul
    refine Finset.mem_image.mpr ⟨(g, d / g), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hgDvdA, ha⟩, Nat.mem_divisors.mpr ⟨hDvdB, hb⟩⟩, ?_⟩
    exact Nat.mul_div_cancel' hgDvdD
  calc (a * b).divisors.card
      ≤ ((a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2)).card := Finset.card_le_card hSub
    _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _

private lemma divisors_prime_pow_card_le {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card ≤ e + 1 := by
  have hSub : (p ^ e).divisors ⊆ (Finset.range (e + 1)).image (fun k => p ^ k) := by
    intro d hd
    rcases (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hd).1 with ⟨k, hke, rfl⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hke), rfl⟩
  calc (p ^ e).divisors.card
      ≤ ((Finset.range (e + 1)).image (fun k => p ^ k)).card := Finset.card_le_card hSub
    _ ≤ (Finset.range (e + 1)).card := Finset.card_image_le
    _ = e + 1 := Finset.card_range _

private lemma exists_prime_pow_split {m : ℕ} (hm : 1 < m) :
    ∃ p e r : ℕ, p.Prime ∧ 1 ≤ e ∧ 1 ≤ r ∧ r < m ∧ ¬ p ∣ r ∧ m = p ^ e * r := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpDvd : p ∣ m := Nat.minFac_dvd m
  let e := m.factorization p
  have he1 : 1 ≤ e := by
    have hPos : 0 < m.factorization p :=
      hp.factorization_pos_of_dvd (by omega) hpDvd
    omega
  have hpeDvd : p ^ e ∣ m := Nat.ordProj_dvd m p
  let r := m / p ^ e
  have hEq : m = p ^ e * r := (Nat.mul_div_cancel' hpeDvd).symm
  have hrPos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd (by omega) hpeDvd) (pow_pos hp.pos e)
  have hpeGt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
  have hrLt : r < m := by nlinarith
  have hNotDvd : ¬ p ∣ r := by
    intro hpr
    have hDvd1 : p ^ (e + 1) ∣ m := by
      rcases hpr with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [hEq, hq, pow_succ]; ring
    have hLe : e + 1 ≤ m.factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hDvd1
    omega
  exact ⟨p, e, r, hp, he1, hrPos, hrLt, hNotDvd, hEq⟩

private lemma succ_le_two_pow (e : ℕ) : (e + 1 : ℝ) ≤ (2 : ℝ) ^ e := by
  induction e with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast at ih ⊢
    linarith

/-- Elementary multiplicative divisor bound: for EVERY `δ > 0`, there exists `C_δ ≥ 1` such that
    `(m.divisors.card : ℝ) ≤ C_δ * (m : ℝ) ^ δ` for ALL `m ≥ 1`! -/
theorem exists_const_divisors_card_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_δ : ℝ, 1 ≤ C_δ ∧ ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C_δ * (m : ℝ) ^ δ := by
  let B : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / δ)) + 2
  let c : ℝ := min 1 (δ * Real.log 2)
  have hcPos : 0 < c := lt_min zero_lt_one (mul_pos hδ (Real.log_pos (by norm_num)))
  have hcLe1 : c ≤ 1 := min_le_left _ _
  have hcLeLog : c ≤ δ * Real.log 2 := min_le_right _ _
  let A : ℝ := 1 / c
  have hA1 : 1 ≤ A := (one_le_div hcPos).mpr hcLe1
  have hSmallStep : ∀ (p e : ℕ), p.Prime → ((e + 1 : ℕ) : ℝ) ≤ A * ((p ^ e : ℕ) : ℝ) ^ δ := by
    intro p e hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hPowEq : ((p ^ e : ℕ) : ℝ) ^ δ = ((p : ℝ) ^ δ) ^ e := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (Nat.cast_nonneg p),
          mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
    rw [hPowEq]
    have h2Pow : Real.exp ((e : ℝ) * c) ≤ ((p : ℝ) ^ δ) ^ e := by
      have hBase : Real.exp c ≤ (p : ℝ) ^ δ := by
        calc Real.exp c ≤ Real.exp (δ * Real.log 2) := Real.exp_le_exp.mpr hcLeLog
          _ = (2 : ℝ) ^ δ := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
          _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by norm_num) hp2 hδ.le
      calc Real.exp ((e : ℝ) * c) = (Real.exp c) ^ e := by rw [← Real.exp_nat_mul]
        _ ≤ ((p : ℝ) ^ δ) ^ e := pow_le_pow_left₀ (Real.exp_pos _).le hBase e
    have hLin : c * ((e + 1 : ℕ) : ℝ) ≤ Real.exp ((e : ℝ) * c) := by
      have h1 : (e : ℝ) * c + 1 ≤ Real.exp ((e : ℝ) * c) := Real.add_one_le_exp _
      push_cast
      nlinarith
    have hDiv : ((e + 1 : ℕ) : ℝ) ≤ A * Real.exp ((e : ℝ) * c) := by
      dsimp only [A]; rw [one_div, inv_mul_eq_div, le_div_iff₀ hcPos]; linarith
    exact le_trans hDiv (mul_le_mul_of_nonneg_left h2Pow (by positivity))
  have hLargeStep : ∀ (p e : ℕ), p.Prime → B ≤ p → ((e + 1 : ℕ) : ℝ) ≤ ((p ^ e : ℕ) : ℝ) ^ δ := by
    intro p e hp hBp
    have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hPowEq : ((p ^ e : ℕ) : ℝ) ^ δ = ((p : ℝ) ^ δ) ^ e := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul hpPos.le,
          mul_comm, Real.rpow_mul hpPos.le, Real.rpow_natCast]
    rw [hPowEq]
    have h2Le : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
      have hBase : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have h1 : Nat.ceil ((2 : ℝ) ^ (1 / δ)) ≤ p := by dsimp only [B] at hBp; omega
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hδ.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hBase hδ.le
    calc ((e + 1 : ℕ) : ℝ) = (e : ℝ) + 1 := by push_cast; rfl
      _ ≤ (2 : ℝ) ^ e := succ_le_two_pow e
      _ ≤ ((p : ℝ) ^ δ) ^ e := pow_le_pow_left₀ (by norm_num) h2Le e
  have hStrong : ∀ m : ℕ, 1 ≤ m →
      (m.divisors.card : ℝ) ≤
        (∏ _q ∈ (Finset.range B).filter (fun q => q.Prime ∧ q ∣ m), A) * (m : ℝ) ^ δ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm1
      by_cases hmEq1 : m = 1
      · subst hmEq1; simp; exact one_le_pow₀ hA1
      · have hmGt1 : 1 < m := by omega
        obtain ⟨p, e, r, hp, he1, hr1, hrLt, hNotDvd, hEq⟩ := exists_prime_pow_split hmGt1
        have hIH := ih r hrLt hr1
        have hMulCard : (m.divisors.card : ℝ) ≤ ((e + 1 : ℕ) : ℝ) * (r.divisors.card : ℝ) := by
          rw [hEq]
          have h1 : (p ^ e * r).divisors.card ≤ (p ^ e).divisors.card * r.divisors.card :=
            divisors_mul_card_le (p ^ e) r
          have h2 : (p ^ e).divisors.card ≤ e + 1 := divisors_prime_pow_card_le hp e
          exact_mod_cast le_trans h1 (Nat.mul_le_mul_right _ h2)
        have hRpowMul : ((m : ℕ) : ℝ) ^ δ = ((p ^ e : ℕ) : ℝ) ^ δ * (r : ℝ) ^ δ := by
          rw [hEq, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        let S_r := (Finset.range B).filter (fun q => q.Prime ∧ q ∣ r)
        let S_m := (Finset.range B).filter (fun q => q.Prime ∧ q ∣ m)
        have hSubS : S_r ⊆ S_m := fun q hq => by
          rcases Finset.mem_filter.mp hq with ⟨hR, hqP, hqDvd⟩
          exact Finset.mem_filter.mpr ⟨hR, hqP, hEq ▸ dvd_mul_of_dvd_right hqDvd _⟩
        by_cases hpB : p < B
        · have hpInM : p ∈ S_m := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hpB, hp, hEq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _⟩
          have hpNotR : p ∉ S_r := fun h => hNotDvd (Finset.mem_filter.mp h).2.2
          have hInsSub : insert p S_r ⊆ S_m := Finset.insert_subset hpInM hSubS
          have hProdLe : A * (∏ _q ∈ S_r, A) ≤ ∏ _q ∈ S_m, A := by
            rw [Finset.prod_const, Finset.prod_const, ← pow_succ']
            have hCardLe : S_r.card + 1 ≤ S_m.card := by
              have h1 := Finset.card_le_card hInsSub
              rwa [Finset.card_insert_of_notMem hpNotR] at h1
            exact pow_le_pow_right₀ hA1 hCardLe
          have hStep := hSmallStep p e hp
          calc (m.divisors.card : ℝ) ≤ ((e + 1 : ℕ) : ℝ) * (r.divisors.card : ℝ) := hMulCard
            _ ≤ (A * ((p ^ e : ℕ) : ℝ) ^ δ) * ((∏ _q ∈ S_r, A) * (r : ℝ) ^ δ) :=
                mul_le_mul hStep hIH (Nat.cast_nonneg _) (by positivity)
            _ = (A * (∏ _q ∈ S_r, A)) * (((p ^ e : ℕ) : ℝ) ^ δ * (r : ℝ) ^ δ) := by ring
            _ ≤ (∏ _q ∈ S_m, A) * (((p ^ e : ℕ) : ℝ) ^ δ * (r : ℝ) ^ δ) :=
                mul_le_mul_of_nonneg_right hProdLe (by positivity)
            _ = (∏ _q ∈ S_m, A) * (m : ℝ) ^ δ := by rw [hRpowMul]
        · have hBp : B ≤ p := Nat.le_of_not_lt hpB
          have hProdLe : (∏ _q ∈ S_r, A) ≤ ∏ _q ∈ S_m, A := by
            rw [Finset.prod_const, Finset.prod_const]
            exact pow_le_pow_right₀ hA1 (Finset.card_le_card hSubS)
          have hStep := hLargeStep p e hp hBp
          calc (m.divisors.card : ℝ) ≤ ((e + 1 : ℕ) : ℝ) * (r.divisors.card : ℝ) := hMulCard
            _ ≤ (((p ^ e : ℕ) : ℝ) ^ δ) * ((∏ _q ∈ S_r, A) * (r : ℝ) ^ δ) :=
                mul_le_mul hStep hIH (Nat.cast_nonneg _) (by positivity)
            _ = (∏ _q ∈ S_r, A) * (((p ^ e : ℕ) : ℝ) ^ δ * (r : ℝ) ^ δ) := by ring
            _ ≤ (∏ _q ∈ S_m, A) * (((p ^ e : ℕ) : ℝ) ^ δ * (r : ℝ) ^ δ) :=
                mul_le_mul_of_nonneg_right hProdLe (by positivity)
            _ = (∏ _q ∈ S_m, A) * (m : ℝ) ^ δ := by rw [hRpowMul]
  refine ⟨A ^ B, one_le_pow₀ hA1, fun m hm1 => ?_⟩
  have h1 := hStrong m hm1
  have hProdBound : (∏ _q ∈ (Finset.range B).filter (fun q => q.Prime ∧ q ∣ m), A) ≤ A ^ B := by
    rw [Finset.prod_const]
    have hCardLe : ((Finset.range B).filter (fun q => q.Prime ∧ q ∣ m)).card ≤ B :=
      le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
    exact pow_le_pow_right₀ hA1 hCardLe
  exact le_trans h1 (mul_le_mul_of_nonneg_right hProdBound (by positivity))

/-- **Pure-Kernel `tauMax` Asymptotic Bound**: for EVERY `δ > 0`, there exists `N_tau ≥ 1` such that
    `(tauMax N : ℝ) ≤ (N : ℝ) ^ δ` for ALL `N ≥ N_tau`! -/
theorem exists_N_tauMax_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ N_tau : ℕ, 1 ≤ N_tau ∧ ∀ N ≥ N_tau, (tauMax N : ℝ) ≤ (N : ℝ) ^ δ := by
  have hHalf : 0 < δ / 2 := half_pos hδ
  obtain ⟨C, hC1, hC⟩ := exists_const_divisors_card_le_rpow hHalf
  let N_tau : ℕ := max 1 (Nat.ceil (C ^ (2 / δ)) + 1)
  refine ⟨N_tau, le_max_left _ _, fun N hNGe => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hNGe
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hCLe : C ≤ (N : ℝ) ^ (δ / 2) := by
    have hBase : C ^ (2 / δ) ≤ (N : ℝ) := by
      have h1 : Nat.ceil (C ^ (2 / δ)) ≤ N := by
        have := le_trans (le_max_right _ _) hNGe; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    calc C = (C ^ (2 / δ)) ^ (δ / 2) := by
          rw [← Real.rpow_mul (by linarith), show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'], Real.rpow_one]
      _ ≤ (N : ℝ) ^ (δ / 2) := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hBase hHalf.le
  have hTauNat : ∀ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ) ≤ (N : ℝ) ^ δ := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    have hmLe : (m : ℝ) ^ (δ / 2) ≤ (N : ℝ) ^ (δ / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmN) hHalf.le
    calc (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ (δ / 2) := hC m hm1
      _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2) :=
          mul_le_mul hCLe hmLe (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hNPos.le _)
      _ = (N : ℝ) ^ δ := by
          rw [← Real.rpow_add hNPos, add_halves]
  have hNE : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩⟩
  unfold tauMax
  obtain ⟨m, hmMem, hmEq⟩ : ∃ m ∈ Finset.Icc 1 N, (Finset.Icc 1 N).sup (fun k => k.divisors.card) = m.divisors.card := by
    have h1 := Finset.exists_mem_eq_sup (Finset.Icc 1 N) hNE (fun k => k.divisors.card)
    exact h1
  rw [hmEq]
  exact hTauNat m hmMem

/-- Super-polynomial decay helper: for any `C ≥ 0`, `p ≥ 0`, `c > 0`, and `ε > 0`,
    `C * (n : ℝ)^p * exp(-c * (Real.log n)^2) < ε` for all sufficiently large `n`! -/
theorem exists_N_poly_mul_exp_neg_sqLog_lt {C p c ε : ℝ}
    (hC : 0 ≤ C) (hp : 0 ≤ p) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N_0 : ℕ, 3 ≤ N_0 ∧ ∀ n ≥ N_0,
      C * ((n : ℝ) ^ p) * Real.exp (-(c * (Real.log (n : ℝ)) ^ 2)) < ε := by
  let L_ratio : ℝ := max 0 (Real.log ((C + 1) / ε))
  let L0 : ℝ := max 1 ((p + L_ratio + 1) / c + 1)
  let N_0 : ℕ := max 3 (Nat.ceil (Real.exp L0) + 1)
  refine ⟨N_0, le_max_left _ _, fun n hnGe => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hnGe
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hLogGe : L0 ≤ Real.log (n : ℝ) := by
    have hExpLe : Real.exp L0 ≤ (n : ℝ) := by
      have h1 : Nat.ceil (Real.exp L0) ≤ n := by
        have := le_trans (le_max_right _ _) hnGe; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    calc L0 = Real.log (Real.exp L0) := (Real.log_exp L0).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hExpLe
  have hLog1 : 1 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hLogGe
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith
  have hLratioNN : 0 ≤ L_ratio := le_max_left _ _
  have hLogRatioLe : Real.log ((C + 1) / ε) ≤ L_ratio := le_max_right _ _
  have hBoundL : (p + L_ratio + 1) / c ≤ Real.log (n : ℝ) := by
    have h2 : (p + L_ratio + 1) / c + 1 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hLogGe
    linarith
  have hMulC : p + L_ratio + 1 ≤ c * Real.log (n : ℝ) := by
    have := (div_le_iff₀ hc).mp hBoundL; linarith
  have hExpArg : Real.log ((C + 1) / ε) + p * Real.log (n : ℝ) - c * (Real.log (n : ℝ)) ^ 2 ≤ 0 := by
    have hSq : (p + L_ratio + 1) * Real.log (n : ℝ) ≤ c * (Real.log (n : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hMulC hLogPos.le
      linarith
    have hLratioMul : L_ratio ≤ L_ratio * Real.log (n : ℝ) := by nlinarith
    nlinarith
  have hRatioPos : 0 < (C + 1) / ε := by positivity
  calc C * ((n : ℝ) ^ p) * Real.exp (-(c * (Real.log (n : ℝ)) ^ 2))
      < (C + 1) * ((n : ℝ) ^ p) * Real.exp (-(c * (Real.log (n : ℝ)) ^ 2)) := by
        have hPos : 0 < ((n : ℝ) ^ p) * Real.exp (-(c * (Real.log (n : ℝ)) ^ 2)) :=
          mul_pos (Real.rpow_pos_of_pos hnPos p) (Real.exp_pos _)
        nlinarith
    _ = ε * (((C + 1) / ε) * ((n : ℝ) ^ p) * Real.exp (-(c * (Real.log (n : ℝ)) ^ 2))) := by
        field_simp [hε.ne']
    _ = ε * Real.exp (Real.log ((C + 1) / ε) + p * Real.log (n : ℝ) - c * (Real.log (n : ℝ)) ^ 2) := by
        congr 1
        have hExpRatio : (C + 1) / ε = Real.exp (Real.log ((C + 1) / ε)) := (Real.exp_log hRatioPos).symm
        calc ((C + 1) / ε) * ((n : ℝ) ^ p) * Real.exp (-(c * (Real.log (n : ℝ)) ^ 2))
            = Real.exp (Real.log ((C + 1) / ε)) * Real.exp (Real.log (n : ℝ) * p) *
                Real.exp (-(c * (Real.log (n : ℝ)) ^ 2)) := by
              rw [← hExpRatio, Real.rpow_def_of_pos hnPos]
          _ = Real.exp (Real.log ((C + 1) / ε) + p * Real.log (n : ℝ) - c * (Real.log (n : ℝ)) ^ 2) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ ε * Real.exp 0 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExpArg) hε.le
    _ = ε := by simp

/-! ### 2. All-Open Single-Coin-Faithful Band-2+3 Survival & Sharp High-Slope Pairwise Overlap -/

/-- Combined Band-2 + Band-3 geometric killer set for site `v`. -/
noncomputable def band23KillerSet {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx) (v : Fin n × Fin n) :
    Finset (Fin n × Fin n) :=
  band2KillerSet spec st v ∪ band3KillerSet spec st v

/-- Live-gated Band-2 ceiling `hLowLive`: equals `spec.hLowMax k` on `spec.livePts k`, `0` after retirement. -/
noncomputable def hLowLive {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (v : Fin n × Fin n) : ℝ :=
  if v ∈ spec.livePts k then spec.hLowMax k else 0

lemma band2KillerSet_disjoint_band3KillerSet {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx) (v : Fin n × Fin n) :
    Disjoint (band2KillerSet spec st v) (band3KillerSet spec st v) := by
  rw [Finset.disjoint_left]
  intro w hw2 hw3
  exact (Finset.mem_filter.mp hw3).2.2.1 hw2

/-- Exact additivity `realHitProb (band23KillerSet v) = band2DelProb v + band3DelProb v`. -/
theorem realHitProb_band23KillerSet_eq {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx) (v : Fin n × Fin n) :
    realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
        (band23KillerSet spec st v) =
      band2DelProb spec k st v + band3DelProb spec k st v := by
  unfold band23KillerSet band2DelProb band3DelProb band2KillerSet realHitProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h0 : (st.openSet ∩ spec.cellPts c).card = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hDisj : Disjoint
        ((st.openSet.filter fun w => ∃ p ∈ st.placed, spec.isBand2Triple p w v) ∩
          (st.openSet ∩ spec.cellPts c))
        (band3KillerSet spec st v ∩ (st.openSet ∩ spec.cellPts c)) := by
      have hD := band2KillerSet_disjoint_band3KillerSet spec st v
      unfold band2KillerSet at hD
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hD
    have hUnion :
        ((st.openSet.filter fun w => ∃ p ∈ st.placed, spec.isBand2Triple p w v) ∪
          band3KillerSet spec st v) ∩ (st.openSet ∩ spec.cellPts c) =
        ((st.openSet.filter fun w => ∃ p ∈ st.placed, spec.isBand2Triple p w v) ∩
          (st.openSet ∩ spec.cellPts c)) ∪
        (band3KillerSet spec st v ∩ (st.openSet ∩ spec.cellPts c)) :=
      Finset.union_inter_distrib_right _ _ _
    rw [hUnion, Finset.card_union_of_disjoint hDisj, Nat.cast_add, add_div, mul_add]

lemma band2DelProb_nonneg {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx) (v : Fin n × Fin n) :
    0 ≤ band2DelProb spec k st v := by
  unfold band2DelProb realHitProb
  refine Finset.sum_nonneg fun c hc => ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (spec.hp0 k c hc) (by positivity)

/-- **EXACT ZERO-ASSUMPTION BAND-2 CANCELLATION LOWER BOUND**:
    Because `x + max 0 (H - x) = max x H ≥ H` for ALL reals `x, H`, whenever `0 ≤ hLowMax k`,
    `0 ≤ pSub k v`, and `hLowMax k + pSub k v ≤ 1`, EVERY open site `v ∈ st.openSet` satisfies
    ```
      hLowLive spec k v + pSubLive spec k v ≤ band2DelProb spec k st v + pThinOfState spec k st v
    ```
    **WITHOUT ANY `band2DelProb ≤ hLowMax` HYPOTHESIS!** -/
theorem hLowLive_add_pSubLive_le_band2_add_pThin {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx) (v : Fin n × Fin n)
    (hv : v ∈ st.openSet)
    (hLow0 : 0 ≤ spec.hLowMax k) (hSub0 : 0 ≤ spec.pSub k v)
    (hSum1 : spec.hLowMax k + spec.pSub k v ≤ 1) :
    hLowLive spec k v + pSubLive spec k v ≤ band2DelProb spec k st v + pThinOfState spec k st v := by
  have hB2NN : 0 ≤ band2DelProb spec k st v := band2DelProb_nonneg spec k st v
  unfold hLowLive pSubLive pThinOfState
  by_cases hL : v ∈ spec.livePts k
  · have hMem : v ∈ st.openSet ∩ spec.livePts k := Finset.mem_inter.mpr ⟨hv, hL⟩
    simp only [hL, hMem, ↓reduceIte]
    have hInsideNN : 0 ≤ max 0 (spec.hLowMax k - band2DelProb spec k st v) + spec.pSub k v :=
      add_nonneg (le_max_left _ _) hSub0
    have hInsideLe1 : max 0 (spec.hLowMax k - band2DelProb spec k st v) + spec.pSub k v ≤ 1 := by
      have hMaxLe : max 0 (spec.hLowMax k - band2DelProb spec k st v) ≤ spec.hLowMax k :=
        max_le hLow0 (by linarith)
      linarith
    rw [max_eq_right hInsideNN, min_eq_right hInsideLe1]
    have hGe : spec.hLowMax k - band2DelProb spec k st v ≤
        max 0 (spec.hLowMax k - band2DelProb spec k st v) := le_max_right _ _
    linarith
  · simp only [hL, Finset.mem_inter, and_false, ↓reduceIte, add_zero]
    exact hB2NN

/-- **ALL-OPEN SINGLE-COIN-FAITHFUL BAND-2 + BAND-3 RETAINED SURVIVAL BOUND (`ZERO \hat q_{Band2}^{-1} LOSS!`)**:
    For ANY open subset `A ⊆ st.openSet` on a spec whose `isBand2Triple` implies `Collinear p w v`:
    ```
      ℙ(A ⊆ openSet_{k+1} | ℱ_k)
        ≤ exp( - ∑_{v ∈ A} (hLowLive k v + band3DelProb k st v + pSubLive k v)
               + ∑_{u ∈ A} ∑_{v ∈ A.erase u} realHitProb (band23KillerSet u ∩ band23KillerSet v) )!
    ```
    Retains the FULL `hLowMax + band3DelProb + pSub` hazard on every live site with ZERO coin splitting! -/
theorem fullThreeBandKernel_oneStep_survive_le_exp_band23_allOpen
    {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (hB2Col : ∀ p w v, spec.isBand2Triple p w v → Collinear (Process.toZ p) (Process.toZ w) (Process.toZ v))
    (hk : k < N) (A : Finset (Fin n × Fin n))
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (hOpen : A ⊆ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet)
    (hLow0 : 0 ≤ spec.hLowMax k)
    (hSub0 : ∀ v ∈ A, 0 ≤ spec.pSub k v)
    (hSum1 : ∀ v ∈ A, spec.hLowMax k + spec.pSub k v ≤ 1) :
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
      (pathFiltration (FullProcessState n L_idx) N) k
      (evInd (fun ω' => ∀ v ∈ A, v ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet)) ω ≤
      Real.exp (-(∑ v ∈ A, (hLowLive spec k v + band3DelProb spec k st v + pSubLive spec k v)) +
        ∑ u ∈ A, ∑ v ∈ A.erase u,
          realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
            (band23KillerSet spec st u ∩ band23KillerSet spec st v)) := by
  intro st
  let f : FullProcessState n L_idx → ℝ := evInd (fun next => ∀ v ∈ A, v ∈ next.openSet)
  let cl : (Fin n × Fin n) → ℝ := fun w => if ∀ v ∈ A, w ∉ band23KillerSet spec st v then 1 else 0
  let sep : ℝ := ∏ v ∈ A, (1 - pThinOfState spec k st v)
  let avg : ((Fin n × Fin n) → ℝ) → ℝ := fun F =>
    ∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
      ∑ w ∈ st.openSet ∩ spec.cellPts c, F w)
  have hSumAllFalse : ∀ (p : (Fin n × Fin n) → ℝ),
      (∑ bits : (Fin n × Fin n) → Bool,
        bernWeight p bits * (if ∀ v ∈ A, bits v = false then (1 : ℝ) else 0)) =
      ∏ v ∈ A, (1 - p v) := fun p => by
    have hProd (bits : (Fin n × Fin n) → Bool) :
        (if ∀ v ∈ A, bits v = false then (1 : ℝ) else 0) =
        ∏ v ∈ A, (if bits v = false then (1 : ℝ) else 0) := by
      by_cases h : ∀ v ∈ A, bits v = false
      · rw [ite_eq_left_iff.mpr fun hc => absurd h hc]
        symm
        exact Finset.prod_eq_one fun v hv => ite_eq_left_iff.mpr fun hc => absurd (h v hv) hc
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc h]
        push Not at h
        rcases h with ⟨v, hv, hne⟩
        symm
        exact Finset.prod_eq_zero hv (ite_eq_right_iff.mpr fun hc => absurd hc hne)
    simp_rw [hProd]
    simpa using sum_bernWeight_prod_subset p A (fun _ b => if b = false then (1 : ℝ) else 0)
  have hRet : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
      (pathFiltration (FullProcessState n L_idx) N) k
      (evInd (fun ω' => ∀ v ∈ A, v ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet)) ω ≤
      avg cl * sep := by
    change (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
      (pathFiltration (FullProcessState n L_idx) N) k
      (fun ω' => f (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) ω ≤ avg cl * sep
    rw [fullThreeBandKernel_oneStep_expect spec hk f ω hFiber hNotAb hNonempty]
    have hLocal : ∀ (w : Fin n × Fin n) (virt : L_idx → Bool),
        (∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
            f (stepFromCoins spec.linePts st w virt thin)) ≤ cl w * sep := by
      intro w virt
      have hPt : ∀ thin : (Fin n × Fin n) → Bool,
          f (stepFromCoins spec.linePts st w virt thin) ≤
          cl w * (if ∀ v ∈ A, thin v = false then (1 : ℝ) else 0) := by
        intro thin
        by_cases hh : ∀ v ∈ A, v ∈ (stepFromCoins spec.linePts st w virt thin).openSet
        · have hp : ∀ v ∈ A, w ∉ band23KillerSet spec st v := fun v hv hw23 => by
            have hFilter := Finset.mem_filter.mp (hh v hv)
            have hGeo : v ∈ geometricBlocked st.placed w := by
              rcases Finset.mem_union.mp hw23 with hw2 | hw3
              · rcases (Finset.mem_filter.mp hw2).2 with ⟨p, hpPl, hTrip⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr ⟨p, hpPl, ?_⟩⟩
                have hCol := hB2Col p w v hTrip
                rw [collinear_iff_det2_eq_zero] at hCol ⊢
                unfold det2 Process.toZ at hCol ⊢; dsimp only at hCol ⊢; linarith
              · exact (Finset.mem_filter.mp hw3).2.1
            exact (Finset.mem_sdiff.mp hFilter.1).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hGeo))
          have hT : ∀ v ∈ A, thin v = false := fun v hv => (Finset.mem_filter.mp (hh v hv)).2
          dsimp only [f, evInd, cl]
          split_ifs <;> first | norm_num | contradiction
        · dsimp only [f, evInd, cl]
          split_ifs <;> first | norm_num | contradiction
      calc _ ≤ ∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
                (cl w * (if ∀ v ∈ A, thin v = false then (1 : ℝ) else 0)) :=
              Finset.sum_le_sum fun thin _ => mul_le_mul_of_nonneg_left (hPt thin)
                (bernWeight_nonneg (fun v => (pThinOfState_bounds spec k st v).1)
                  (fun v => (pThinOfState_bounds spec k st v).2) thin)
        _ = cl w * sep := by
              simp_rw [mul_left_comm (bernWeight _ _) (cl w)]
              rw [← Finset.mul_sum, hSumAllFalse]
    calc _ ≤ ∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ w ∈ st.openSet ∩ spec.cellPts c, cl w * sep) := by
            refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ?_ (spec.hp0 k c hc)
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
            calc _ ≤ ∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt * (cl w * sep) :=
                  Finset.sum_le_sum fun virt _ => mul_le_mul_of_nonneg_left (hLocal w virt)
                    (bernWeight_nonneg (fun l => (pVirtOfState_bounds spec k st l).1)
                      (fun l => (pVirtOfState_bounds spec k st l).2) virt)
              _ = cl w * sep := by rw [← Finset.sum_mul, sum_bernWeight, one_mul]
      _ = avg cl * sep := by dsimp only [avg]; simp only [← Finset.sum_mul, ← mul_assoc]
  have hAvgConst : avg (fun _ => 1) = 1 := by
    dsimp only [avg]
    calc ∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
            ∑ _w ∈ st.openSet ∩ spec.cellPts c, (1 : ℝ))
        = ∑ c ∈ spec.A_cur k, spec.pCell k c := by
            refine Finset.sum_congr rfl fun c hc => ?_
            have hPos : ((st.openSet ∩ spec.cellPts c).card : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (hNonempty c hc)
            simp [hPos]
      _ = 1 := spec.hpSum k
  have hAvgInd : ∀ S : Finset (Fin n × Fin n),
      avg (fun w => if w ∈ S then (1 : ℝ) else 0) =
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) S := fun S => by
    dsimp only [avg]; unfold realHitProb
    refine Finset.sum_congr rfl fun c hc => ?_
    have hNe0 : (st.openSet ∩ spec.cellPts c).card ≠ 0 := hNonempty c hc
    rw [ite_eq_right_iff.mpr fun h => absurd h hNe0]
    have hFilter : (st.openSet ∩ spec.cellPts c).filter (fun w => w ∈ S) =
        S ∩ (st.openSet ∩ spec.cellPts c) := by
      ext w; simp [and_comm]
    rw [Finset.sum_boole, hFilter]; ring
  have hAvgAdd : ∀ F G, avg (fun w => F w + G w) = avg F + avg G := fun F G => by
    dsimp only [avg]; simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  have hAvgSub : ∀ F G, avg (fun w => F w - G w) = avg F - avg G := fun F G => by
    dsimp only [avg]; simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  have hAvgSum : ∀ {β : Type} (I : Finset β) (F : β → (Fin n × Fin n) → ℝ),
      avg (fun w => ∑ b ∈ I, F b w) = ∑ b ∈ I, avg (F b) := by
    intro β I F
    induction I using Finset.induction_on with
    | empty => dsimp only [avg]; simp
    | @insert x s hx ih =>
      have hEq : (fun w => ∑ b ∈ insert x s, F b w) = fun w => F x w + ∑ b ∈ s, F b w := by
        funext w; exact Finset.sum_insert hx
      rw [hEq, hAvgAdd, ih, Finset.sum_insert hx]
  have hBonf : ∀ (E : (Fin n × Fin n) → Prop),
      (if ∀ v ∈ A, ¬ E v then (1 : ℝ) else 0) ≤
        1 - (∑ v ∈ A, if E v then (1 : ℝ) else 0) +
        ∑ u ∈ A, ∑ v ∈ A.erase u, if E u ∧ E v then (1 : ℝ) else 0 := by
    intro E
    let m : ℕ := (A.filter E).card
    have hSum1 : (∑ v ∈ A, if E v then (1 : ℝ) else 0) = (m : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hSum2 : (∑ u ∈ A, ∑ v ∈ A.erase u, if E u ∧ E v then (1 : ℝ) else 0) =
        (m : ℝ) * ((m : ℝ) - 1) := by
      have hIn : ∀ u ∈ A, (∑ v ∈ A.erase u, if E u ∧ E v then (1 : ℝ) else 0) =
          if E u then ((m : ℝ) - 1) else 0 := by
        intro u hu
        by_cases hEu : E u
        · rw [ite_eq_left_iff.mpr fun h => absurd hEu h]
          have hSimp : (∑ v ∈ A.erase u, if E u ∧ E v then (1 : ℝ) else 0) =
              (((A.erase u).filter E).card : ℝ) := by
            trans (∑ v ∈ A.erase u, if E v then (1 : ℝ) else 0)
            · refine Finset.sum_congr rfl fun v _ => by simp [hEu]
            · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hSimp]
          have hF : (A.erase u).filter E = (A.filter E).erase u := by
            ext v; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          have huF : u ∈ A.filter E := Finset.mem_filter.mpr ⟨hu, hEu⟩
          have hmPos : 1 ≤ m := Finset.card_pos.mpr ⟨u, huF⟩
          rw [hF, Finset.card_erase_of_mem huF, Nat.cast_sub hmPos, Nat.cast_one]
        · rw [ite_eq_right_iff.mpr fun h => absurd h hEu]
          exact Finset.sum_eq_zero fun v _ => by simp [hEu]
      rw [Finset.sum_congr rfl hIn, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hSum1, hSum2]
    by_cases hAll : ∀ v ∈ A, ¬ E v
    · have hm0 : m = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hAll)
      rw [ite_eq_left_iff.mpr fun h => absurd hAll h, hm0]; norm_num
    · rw [ite_eq_right_iff.mpr fun h => absurd h hAll]
      have hm1 : 1 ≤ m := by
        push Not at hAll; rcases hAll with ⟨v, hv, hEv⟩
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hEv⟩⟩
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith
  have hAvgLe : avg cl ≤
      1 - (∑ v ∈ A, (band2DelProb spec k st v + band3DelProb spec k st v)) +
      ∑ u ∈ A, ∑ v ∈ A.erase u,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
          (band23KillerSet spec st u ∩ band23KillerSet spec st v) := by
    have hMono : avg cl ≤
        avg (fun w => 1 - (∑ v ∈ A, if w ∈ band23KillerSet spec st v then (1 : ℝ) else 0) +
          ∑ u ∈ A, ∑ v ∈ A.erase u,
            if w ∈ band23KillerSet spec st u ∧ w ∈ band23KillerSet spec st v then (1 : ℝ) else 0) := by
      dsimp only [avg, cl]
      refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => by
          convert hBonf (fun v => w ∈ band23KillerSet spec st v)) (by positivity))
        (spec.hp0 k c hc)
    rw [hAvgAdd, hAvgSub, hAvgConst, hAvgSum A, hAvgSum A] at hMono
    have h1 : (∑ v ∈ A, avg (fun w => if w ∈ band23KillerSet spec st v then (1 : ℝ) else 0)) =
        ∑ v ∈ A, (band2DelProb spec k st v + band3DelProb spec k st v) :=
      Finset.sum_congr rfl fun v _ => by rw [hAvgInd, realHitProb_band23KillerSet_eq]
    have h2 : (∑ u ∈ A, avg (fun w => ∑ v ∈ A.erase u,
          if w ∈ band23KillerSet spec st u ∧ w ∈ band23KillerSet spec st v then (1 : ℝ) else 0)) =
        ∑ u ∈ A, ∑ v ∈ A.erase u,
          realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
            (band23KillerSet spec st u ∩ band23KillerSet spec st v) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hAvgSum (A.erase u)]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hAnd : (fun w => if w ∈ band23KillerSet spec st u ∧ w ∈ band23KillerSet spec st v then (1 : ℝ) else 0) =
          fun w => if w ∈ band23KillerSet spec st u ∩ band23KillerSet spec st v then (1 : ℝ) else 0 := by
        funext w; simp [Finset.mem_inter]
      rw [hAnd, hAvgInd]
    rw [h1, h2] at hMono
    exact hMono
  have hExp1 : avg cl ≤
      Real.exp (-(∑ v ∈ A, (band2DelProb spec k st v + band3DelProb spec k st v)) +
        ∑ u ∈ A, ∑ v ∈ A.erase u,
          realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
            (band23KillerSet spec st u ∩ band23KillerSet spec st v)) := by
    have hExp := Real.add_one_le_exp (-(∑ v ∈ A, (band2DelProb spec k st v + band3DelProb spec k st v)) +
      ∑ u ∈ A, ∑ v ∈ A.erase u,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
          (band23KillerSet spec st u ∩ band23KillerSet spec st v))
    linarith
  have hProdThin : sep ≤ Real.exp (-(∑ v ∈ A, pThinOfState spec k st v)) := by
    dsimp only [sep]
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀
      (fun v _ => sub_nonneg.mpr (pThinOfState_bounds spec k st v).2)
      (fun v _ => by linarith [Real.add_one_le_exp (-pThinOfState spec k st v)])
  have hProdNN : 0 ≤ sep :=
    Finset.prod_nonneg fun v _ => sub_nonneg.mpr (pThinOfState_bounds spec k st v).2
  have hSumGe :
      (∑ v ∈ A, (hLowLive spec k v + band3DelProb spec k st v + pSubLive spec k v)) ≤
      (∑ v ∈ A, (band2DelProb spec k st v + band3DelProb spec k st v + pThinOfState spec k st v)) := by
    refine Finset.sum_le_sum fun v hv => ?_
    have hCancel := hLowLive_add_pSubLive_le_band2_add_pThin spec k st v (hOpen hv) hLow0 (hSub0 v hv) (hSum1 v hv)
    linarith
  calc _ ≤ avg cl * sep := hRet
    _ ≤ Real.exp (-(∑ v ∈ A, (band2DelProb spec k st v + band3DelProb spec k st v)) +
          ∑ u ∈ A, ∑ v ∈ A.erase u,
            realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
              (band23KillerSet spec st u ∩ band23KillerSet spec st v)) *
        Real.exp (-(∑ v ∈ A, pThinOfState spec k st v)) :=
        mul_le_mul hExp1 hProdThin hProdNN (Real.exp_pos _).le
    _ = Real.exp (-(∑ v ∈ A, (band2DelProb spec k st v + band3DelProb spec k st v + pThinOfState spec k st v)) +
          ∑ u ∈ A, ∑ v ∈ A.erase u,
            realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
              (band23KillerSet spec st u ∩ band23KillerSet spec st v)) := by
        rw [← Real.exp_add]; congr 1; simp only [Finset.sum_add_distrib]; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- **DETERMINISTIC LATTICE LINE THROUGH TWO GRID POINTS `u, v`** (`primLinePts u v`). -/
noncomputable def primLinePts {n : ℕ} (u v : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun w => Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w)

/-- **ALL OFF-LINE 4-CYCLE MIDPOINTS (`R0 < rInf`, BOTH BAND-2 AND BAND-3 COMBINED)**:
    Matches `concrete_fourCycle_weightSum_le` (requiring non-degenerate witnesses `p₁ ≠ u`, `p₂ ≠ v`)! -/
noncomputable def allFourCycleMidpoints {n : ℕ} (R0 : ℕ)
    (S V : Finset (Fin n × Fin n)) (u v : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  V.filter fun w =>
    ¬ Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w) ∧
    (∃ p₁ ∈ S, p₁ ≠ u ∧ Collinear (Process.toZ p₁) (Process.toZ w) (Process.toZ u)) ∧
    (∃ p₂ ∈ S, p₂ ≠ v ∧ Collinear (Process.toZ p₂) (Process.toZ w) (Process.toZ v)) ∧
    R0 < rInfVec (primVec ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ))) ∧
    R0 < rInfVec (primVec ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)))

lemma fourCycleMidpoints_subset_all {n : ℕ} {R0 RB2 : ℕ} (hR : R0 ≤ RB2)
    {S V : Finset (Fin n × Fin n)} (hDisj : Disjoint S V)
    {u v : Fin n × Fin n} (hu : u ∈ V) (hv : v ∈ V) :
    fourCycleMidpoints RB2 S V u v ⊆ allFourCycleMidpoints R0 S V u v := by
  intro w hw
  rcases Finset.mem_filter.mp hw with ⟨hwV, hNC, ⟨p₁, hp₁, hC1⟩, ⟨p₂, hp₂, hC2⟩, hR1, hR2⟩
  refine Finset.mem_filter.mpr ⟨hwV, hNC,
    ⟨p₁, hp₁, fun h => Finset.disjoint_left.mp hDisj hp₁ (h ▸ hu), hC1⟩,
    ⟨p₂, hp₂, fun h => Finset.disjoint_left.mp hDisj hp₂ (h ▸ hv), hC2⟩,
    lt_of_le_of_lt hR hR1, lt_of_le_of_lt hR hR2⟩

/-- Every `w ∈ band2KillerSet` on a lattice spec has `w ≠ v`, collinear placed `p ≠ v`, and `R0 < rInf(w - v) ≤ RB2`. -/
theorem band2KillerSet_rInf_bounds_gen {n R0 RB2 : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx)
    (hB2 : spec.isBand2Triple = isLatticeBand2Triple R0 RB2)
    (st : FullProcessState n L_idx) {v w : Fin n × Fin n}
    (hw : w ∈ band2KillerSet spec st v) :
    ∃ p ∈ st.placed,
      w ≠ v ∧ p ≠ v ∧ Collinear (Process.toZ p) (Process.toZ w) (Process.toZ v) ∧
      R0 < rInfVec (primVec ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ))) ∧
      rInfVec (primVec ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ))) ≤ RB2 := by
  rcases (Finset.mem_filter.mp hw).2 with ⟨p, hpPl, hTrip⟩
  rw [hB2] at hTrip
  rcases hTrip with ⟨hpw, hwv, hpv, hCol, hGtR0, hLeRB2⟩
  have hu1 : ((w.1 : ℤ) - (p.1 : ℤ), (w.2 : ℤ) - (p.2 : ℤ)) ≠ (0, 0) := by
    intro h0; apply hpw
    have h1 : (w.1 : ℤ) = (p.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
    have h2 : (w.2 : ℤ) = (p.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
    exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
  have hu2 : ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := by
    intro h0; apply hwv
    have h1 : (w.1 : ℤ) = (v.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
    have h2 : (w.2 : ℤ) = (v.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
    exact Prod.ext (Fin.ext (by exact_mod_cast h1)) (Fin.ext (by exact_mod_cast h2))
  have hDet : det2 ((w.1 : ℤ) - (p.1 : ℤ), (w.2 : ℤ) - (p.2 : ℤ))
      ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) = 0 := by
    have hc := (collinear_iff_det2_eq_zero _ _ _).mp hCol
    unfold Process.toZ at hc; unfold det2 at hc ⊢; dsimp only at hc ⊢; linarith
  have hEqR := primVec_rInf_eq_of_det2_zero hu1 hu2 hDet
  exact ⟨p, hpPl, hwv, hpv, hCol, hEqR ▸ hGtR0, hEqR ▸ hLeRB2⟩

private lemma mem_band3KillerSet_open {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx) {v w : Fin n × Fin n}
    (hw : w ∈ band3KillerSet spec st v) : w ∈ st.openSet := by
  unfold band3KillerSet at hw
  exact (Finset.mem_filter.mp hw).1

private lemma mem_band2KillerSet_open {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx) {v w : Fin n × Fin n}
    (hw : w ∈ band2KillerSet spec st v) : w ∈ st.openSet := by
  unfold band2KillerSet at hw
  exact (Finset.mem_filter.mp hw).1

/-- **SHARP SET-LEVEL DECOMPOSITION OF `band3KillerSet u ∩ band3KillerSet v`**:
    Separates `{u, v}`, `I_col ⊆ st.openSet ∩ primLinePts u v` (ONLY nonempty when `RB2 < rInf(v - u)`!),
    and `fourCycleMidpoints RB2 st.placed st.openSet u v`! -/
theorem band3KillerSet_inter_subset_decomp_gen
    {n k R0 RB2 : ℕ} {C : Type*}
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLine : ∀ l : PaperBand1LineIdx n R0, spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept)
    (hB2 : spec.isBand2Triple = isLatticeBand2Triple R0 RB2)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant spec st) (hInvSt : StateInvariant k st.toProcessState)
    {u v : Fin n × Fin n} (huv : u ≠ v) (hu : u ∈ st.openSet) (hv : v ∈ st.openSet) :
    band3KillerSet spec st u ∩ band3KillerSet spec st v ⊆
      ({u, v} : Finset (Fin n × Fin n)) ∪
      (if RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)))
       then st.openSet ∩ primLinePts u v else ∅) ∪
      fourCycleMidpoints RB2 st.placed st.openSet u v := by
  intro w hw
  by_cases hwu : w = u
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hwu]))
  · by_cases hwv : w = v
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hwv]))
    · have hwuK : w ∈ band3KillerSet spec st u := (Finset.mem_inter.mp hw).1
      have hwvK : w ∈ band3KillerSet spec st v := (Finset.mem_inter.mp hw).2
      have hwOpen : w ∈ st.openSet := mem_band3KillerSet_open spec st hwuK
      rcases band3KillerSet_rInf_gt_RB2_gen spec hLine hB2 st hInv1 hInvSt hu hwuK hwu with
        ⟨p₁, hp₁, _, _, hC1, hR1⟩
      rcases band3KillerSet_rInf_gt_RB2_gen spec hLine hB2 st hInv1 hInvSt hv hwvK hwv with
        ⟨p₂, hp₂, _, _, hC2, hR2⟩
      by_cases hCol : Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w)
      · have huvVec : ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)) ≠ (0, 0) := by
          intro h0; apply huv
          have h1 : (v.1 : ℤ) = (u.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
          have h2 : (v.2 : ℤ) = (u.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
          exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
        have hwuVec : ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ)) ≠ (0, 0) := by
          intro h0; apply hwu
          have h1 : (w.1 : ℤ) = (u.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
          have h2 : (w.2 : ℤ) = (u.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
          exact Prod.ext (Fin.ext (by exact_mod_cast h1)) (Fin.ext (by exact_mod_cast h2))
        have hDet : det2 ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))
            ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ)) = 0 :=
          (collinear_iff_det2_eq_zero _ _ _).mp hCol
        have hGtRB2 : RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) :=
          (primVec_rInf_eq_of_det2_zero huvVec hwuVec hDet) ▸ hR1
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [ite_eq_left_iff.mpr fun h => absurd hGtRB2 h]
        exact Finset.mem_inter.mpr ⟨hwOpen, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hCol⟩⟩
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hwOpen, hCol, ⟨p₁, hp₁, hC1⟩, ⟨p₂, hp₂, hC2⟩, hR1, hR2⟩)

/-- **SHARP SET-LEVEL DECOMPOSITION OF `band23KillerSet u ∩ band23KillerSet v` ON ANY HIGH-SLOPE LINE**:
    Whenever `RB2 < rInfVec (primVec (v - u))` and `R0 ≤ RB2`, EVERY common Band-2/3 killer of `u, v`
    lies in `{u, v} ∪ (st.openSet ∩ primLinePts u v) ∪ allFourCycleMidpoints R0 st.placed st.openSet u v`! -/
theorem band23KillerSet_inter_highSlopeLine_subset_gen
    {n k R0 RB2 : ℕ} {C : Type*} (hR0RB2 : R0 ≤ RB2)
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLine : ∀ l : PaperBand1LineIdx n R0, spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept)
    (hB2 : spec.isBand2Triple = isLatticeBand2Triple R0 RB2)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant spec st) (hInvSt : StateInvariant k st.toProcessState)
    {u v : Fin n × Fin n} (huv : u ≠ v) (hu : u ∈ st.openSet) (hv : v ∈ st.openSet)
    (hHighSlope : RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)))) :
    band23KillerSet spec st u ∩ band23KillerSet spec st v ⊆
      ({u, v} : Finset (Fin n × Fin n)) ∪
      (st.openSet ∩ primLinePts u v) ∪
      allFourCycleMidpoints R0 st.placed st.openSet u v := by
  intro w hw
  by_cases hwu : w = u
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hwu]))
  · by_cases hwv : w = v
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hwv]))
    · have hwU : w ∈ band23KillerSet spec st u := (Finset.mem_inter.mp hw).1
      have hwV : w ∈ band23KillerSet spec st v := (Finset.mem_inter.mp hw).2
      have hExtract : ∀ {x : Fin n × Fin n}, x ∈ st.openSet → w ∈ band23KillerSet spec st x → w ≠ x →
          w ∈ st.openSet ∧ ∃ p ∈ st.placed, p ≠ x ∧ Collinear (Process.toZ p) (Process.toZ w) (Process.toZ x) ∧
            R0 < rInfVec (primVec ((w.1 : ℤ) - (x.1 : ℤ), (w.2 : ℤ) - (x.2 : ℤ))) := by
        intro x hx hw23 hwx
        rcases Finset.mem_union.mp hw23 with hw2 | hw3
        · rcases band2KillerSet_rInf_bounds_gen spec hB2 st hw2 with ⟨p, hpPl, _, hpx, hCol, hR0, _⟩
          exact ⟨mem_band2KillerSet_open spec st hw2, p, hpPl, hpx, hCol, hR0⟩
        · rcases band3KillerSet_rInf_gt_RB2_gen spec hLine hB2 st hInv1 hInvSt hx hw3 hwx with
            ⟨p, hpPl, _, hpx, hCol, hRB2⟩
          exact ⟨mem_band3KillerSet_open spec st hw3, p, hpPl, hpx, hCol, lt_of_le_of_lt hR0RB2 hRB2⟩
      rcases hExtract hu hwU hwu with ⟨hwOpen, p₁, hp₁, hp1u, hC1, hR1⟩
      rcases hExtract hv hwV hwv with ⟨_, p₂, hp₂, hp2v, hC2, hR2⟩
      by_cases hCol : Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hwOpen, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hCol⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hwOpen, hCol, ⟨p₁, hp₁, hp1u, hC1⟩, ⟨p₂, hp₂, hp2v, hC2⟩, hR1, hR2⟩)

/-- Subadditivity + monotonicity of `realHitProb` under finite set cover `S ⊆ A ∪ B ∪ C`. -/
lemma realHitProb_le_of_subset_union3 {C Pt : Type*} [DecidableEq Pt]
    (A_cur : Finset C) (pCell : C → ℝ) (VCell : C → Finset Pt)
    (S S₁ S₂ S₃ : Finset Pt) (hp0 : ∀ c ∈ A_cur, 0 ≤ pCell c)
    (hSub : S ⊆ S₁ ∪ S₂ ∪ S₃) :
    realHitProb A_cur pCell VCell S ≤
      realHitProb A_cur pCell VCell S₁ + realHitProb A_cur pCell VCell S₂ +
      realHitProb A_cur pCell VCell S₃ := by
  unfold realHitProb
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c hc => ?_
  by_cases h0 : (VCell c).card = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hCard : ((S ∩ VCell c).card : ℝ) ≤
        ((S₁ ∩ VCell c).card : ℝ) + ((S₂ ∩ VCell c).card : ℝ) + ((S₃ ∩ VCell c).card : ℝ) := by
      have hSubI : S ∩ VCell c ⊆ (S₁ ∩ VCell c) ∪ (S₂ ∩ VCell c) ∪ (S₃ ∩ VCell c) := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxS, hxV⟩
        rcases Finset.mem_union.mp (hSub hxS) with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, hxV⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h2, hxV⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h3, hxV⟩)
      exact_mod_cast le_trans (Finset.card_le_card hSubI)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hDiv := div_le_div_of_nonneg_right hCard (Nat.cast_nonneg (VCell c).card)
    rw [add_div, add_div] at hDiv
    have hMul := mul_le_mul_of_nonneg_left hDiv (hp0 c hc)
    linarith

/-- **SHARP BAND-3 PAIRWISE OVERLAP PROBABILITY BOUND** (eliminating `(2n/RB2)/Q_min` blowup!):
    Whenever `realHitProb (st.openSet ∩ primLinePts u v) ≤ p_col_max` for every high-slope pair `u ≠ v`:
    ```
      realHitProb (band3KillerSet u ∩ band3KillerSet v)
        ≤ p_col_max + (2 + |fourCycleMidpoints RB2 st.placed st.openSet u v|) / Q_min!
    ``` -/
theorem realHitProb_band3KillerSet_inter_sharp
    {n k R0 RB2 : ℕ} {C : Type*}
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLine : ∀ l : PaperBand1LineIdx n R0, spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept)
    (hB2 : spec.isBand2Triple = isLatticeBand2Triple R0 RB2)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant spec st) (hInvSt : StateInvariant k st.toProcessState)
    {Q_min p_col_max : ℝ} (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max)
    (hQGe : ∀ c ∈ spec.A_cur k, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ))
    {u v : Fin n × Fin n} (huv : u ≠ v) (hu : u ∈ st.openSet) (hv : v ∈ st.openSet)
    (hColHit : RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
        (st.openSet ∩ primLinePts u v) ≤ p_col_max) :
    realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
        (band3KillerSet spec st u ∩ band3KillerSet spec st v) ≤
      p_col_max + (2 + ((fourCycleMidpoints RB2 st.placed st.openSet u v).card : ℝ)) / Q_min := by
  have hSub := band3KillerSet_inter_subset_decomp_gen spec hLine hB2 st hInv1 hInvSt huv hu hv
  have hSum := realHitProb_le_of_subset_union3 (spec.A_cur k) (spec.pCell k)
    (fun c => st.openSet ∩ spec.cellPts c) _ _ _ _ (spec.hp0 k) hSub
  have hEnd : realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) {u, v} ≤
      2 / Q_min :=
    le_trans (realHitProb_le_card_div _ _ _ _ hQPos (spec.hp0 k) (spec.hpSum k) hQGe)
      (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_two) hQPos.le)
  have hCol : realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
      (if RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)))
       then st.openSet ∩ primLinePts u v else ∅) ≤ p_col_max := by
    split_ifs with hH
    · exact hColHit hH
    · unfold realHitProb; simp [hColNN]
  have hOff : realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
      (fourCycleMidpoints RB2 st.placed st.openSet u v) ≤
      ((fourCycleMidpoints RB2 st.placed st.openSet u v).card : ℝ) / Q_min :=
    realHitProb_le_card_div _ _ _ _ hQPos (spec.hp0 k) (spec.hpSum k) hQGe
  rw [add_div]; linarith

/-- **SHARP BAND-2+3 PAIRWISE OVERLAP PROBABILITY BOUND ON ANY HIGH-SLOPE LINE**:
    For `u ≠ v` with `RB2 < rInfVec (primVec (v - u))`:
    ```
      realHitProb (band23KillerSet u ∩ band23KillerSet v)
        ≤ p_col_max + (2 + |allFourCycleMidpoints R0 st.placed st.openSet u v|) / Q_min!
    ``` -/
theorem realHitProb_band23KillerSet_inter_highSlopeLine_sharp
    {n k R0 RB2 : ℕ} {C : Type*} (hR0RB2 : R0 ≤ RB2)
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLine : ∀ l : PaperBand1LineIdx n R0, spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept)
    (hB2 : spec.isBand2Triple = isLatticeBand2Triple R0 RB2)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant spec st) (hInvSt : StateInvariant k st.toProcessState)
    {Q_min p_col_max : ℝ} (hQPos : 0 < Q_min)
    (hQGe : ∀ c ∈ spec.A_cur k, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ))
    {u v : Fin n × Fin n} (huv : u ≠ v) (hu : u ∈ st.openSet) (hv : v ∈ st.openSet)
    (hHighSlope : RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))))
    (hColHit : realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
        (st.openSet ∩ primLinePts u v) ≤ p_col_max) :
    realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
        (band23KillerSet spec st u ∩ band23KillerSet spec st v) ≤
      p_col_max + (2 + ((allFourCycleMidpoints R0 st.placed st.openSet u v).card : ℝ)) / Q_min := by
  have hSub := band23KillerSet_inter_highSlopeLine_subset_gen hR0RB2 spec hLine hB2 st hInv1 hInvSt huv hu hv hHighSlope
  have hSum := realHitProb_le_of_subset_union3 (spec.A_cur k) (spec.pCell k)
    (fun c => st.openSet ∩ spec.cellPts c) _ _ _ _ (spec.hp0 k) hSub
  have hEnd : realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) {u, v} ≤
      2 / Q_min :=
    le_trans (realHitProb_le_card_div _ _ _ _ hQPos (spec.hp0 k) (spec.hpSum k) hQGe)
      (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_two) hQPos.le)
  have hOff : realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
      (allFourCycleMidpoints R0 st.placed st.openSet u v) ≤
      ((allFourCycleMidpoints R0 st.placed st.openSet u v).card : ℝ) / Q_min :=
    realHitProb_le_card_div _ _ _ _ hQPos (spec.hp0 k) (spec.hpSum k) hQGe
  rw [add_div]; linarith

/-! ### 3. Sharp Retained Packing Tails (`C_pair = O(1)` & Zero-Band2-Loss High-Slope Open Lines) -/

/-- **ZERO-BAND2-LOSS ALL-OPEN MULTI-STEP SURVIVAL PROBABILITY BOUND** (`T_pl = ∅`, full Band-2+3):
    Inducts `fullThreeBandKernel_oneStep_survive_le_exp_band23_allOpen` directly from `m = 0` to `k`! -/
theorem fullThreeBandKernel_allOpen_band23_retained_prob_le
    {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (hB2Col : ∀ p w v, spec.isBand2Triple p w v → Collinear (Process.toZ p) (Process.toZ w) (Process.toZ v))
    (rStop : FailureRule (FullProcessState n L_idx) N)
    (A : Finset (Fin n × Fin n)) {k : ℕ} (hk : k ≤ N)
    (h_lo : ℕ → (Fin n × Fin n) → ℝ) (pair_err : ℕ → ℝ)
    (hGoodStep : ∀ (j : ℕ) (hj : j < k), ∀ ω, j < prefixStop rStop ω →
      let st := ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0) ∧
      0 ≤ spec.hLowMax j ∧
      (∀ v ∈ A, 0 ≤ spec.pSub j v ∧ spec.hLowMax j + spec.pSub j v ≤ 1))
    (hSingleLo : ∀ (j : ℕ) (hj : j < k), ∀ ω, j < prefixStop rStop ω →
      0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω →
      let st := ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩
      ∀ v ∈ A, v ∈ st.openSet →
        h_lo j v ≤ hLowLive spec j v + band3DelProb spec j st v + pSubLive spec j v)
    (hPairB23 : ∀ (j : ℕ) (hj : j < k), ∀ ω, j < prefixStop rStop ω →
      0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω →
      let st := ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩
      A ⊆ st.openSet →
        (∑ u ∈ A, ∑ v ∈ A.erase u,
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
            (band23KillerSet spec st u ∩ band23KillerSet spec st v)) ≤ pair_err j) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
    μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧ A ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet) ≤
      Real.exp (∑ j ∈ Finset.range k, pair_err j) *
        ∏ v ∈ A, Real.exp (-(∑ j ∈ Finset.range k, h_lo j v)) := by
  intro μ
  let ℱ := pathFiltration (FullProcessState n L_idx) N
  let I := prefixStop rStop
  let GoodEv : ∀ (m : ℕ), m ≤ N → (Fin (N + 1) → FullProcessState n L_idx) → Prop :=
    fun m hm ω => m ≤ I ω ∧ A ⊆ (ω ⟨m, Nat.lt_succ_of_le hm⟩).openSet
  let cap : ℕ → ℝ := fun j => Real.exp (pair_err j - ∑ v ∈ A, h_lo j v)
  have hTower : ∀ m (hm : m ≤ k),
      μ.probOf (GoodEv m (le_trans hm hk)) ≤ ∏ j ∈ Finset.range m, cap j := by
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
      let GoodJ : (Fin (N + 1) → FullProcessState n L_idx) → Prop :=
        fun ω => j < I ω ∧ A ⊆ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet
      let StepJ : (Fin (N + 1) → FullProcessState n L_idx) → Prop :=
        fun ω => ∀ v ∈ A, v ∈ (ω ⟨j + 1, Nat.succ_lt_succ hjN⟩).openSet
      have hGoodMeas : IsMeasurable ℱ j (evInd GoodJ) := fun ω₁ ω₂ hEq => by
        have hAgree := agree_of_pathFiltration_eq hjN.le hEq
        have hLeIff : I ω₁ ≤ j ↔ I ω₂ ≤ j :=
          decide_eq_decide.mp (prefixStop_le_isMeasurable hjN.le rStop ω₁ ω₂ hEq)
        have hLtIff : j < I ω₁ ↔ j < I ω₂ := by omega
        have hStEq : ω₁ ⟨j, Nat.lt_succ_of_le hjN.le⟩ = ω₂ ⟨j, Nat.lt_succ_of_le hjN.le⟩ :=
          hAgree ⟨j, Nat.lt_succ_of_le hjN.le⟩ le_rfl
        dsimp only [evInd, GoodJ]
        by_cases h1 : j < I ω₁ ∧ A ⊆ (ω₁ ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet
        · have h2 : j < I ω₂ ∧ A ⊆ (ω₂ ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet :=
            ⟨hLtIff.mp h1.1, hStEq ▸ h1.2⟩
          simp only [h1, h2, ↓reduceIte]
        · have h2 : ¬ (j < I ω₂ ∧ A ⊆ (ω₂ ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet) :=
            fun h => h1 ⟨hLtIff.mpr h.1, hStEq.symm ▸ h.2⟩
          simp only [h1, h2, ↓reduceIte]
      have hStepBound : ∀ ω, GoodJ ω → μ.condExp ℱ j (evInd StepJ) ω ≤ cap j := by
        intro ω hG
        by_cases hFib : μ.fiberProb ℱ j ω = 0
        · have h0 : μ.condExp ℱ j (evInd StepJ) ω = 0 := by
            unfold FinProbSpace.condExp; rw [ite_eq_left_iff.mpr fun h => absurd hFib h]
          rw [h0]; exact (Real.exp_pos _).le
        · have hPosFib : 0 < μ.fiberProb ℱ j ω :=
            lt_of_le_of_ne (Finset.sum_nonneg fun ω' _ => by
              split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Ne.symm hFib)
          obtain ⟨ω₀, hH0, hProb0⟩ : ∃ ω₀, ℱ.hist j ω₀ = ℱ.hist j ω ∧ 0 < μ.prob ω₀ := by
            by_contra hNo; push Not at hNo
            have hZ : μ.fiberProb ℱ j ω ≤ 0 := by
              unfold FinProbSpace.fiberProb
              refine (Finset.sum_le_sum fun ω' _ => ?_).trans_eq Finset.sum_const_zero
              by_cases hH : ℱ.hist j ω' = ℱ.hist j ω
              · rw [ite_eq_left_iff.mpr fun h => absurd hH h]; exact hNo ω' hH
              · rw [ite_eq_right_iff.mpr fun h => absurd h hH]
            exact not_lt_of_ge hZ hPosFib
          have hAtJ0 : ω₀ ⟨j, Nat.lt_succ_of_le hjN.le⟩ = ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ :=
            agree_of_pathFiltration_eq hjN.le hH0 ⟨j, Nat.lt_succ_of_le hjN.le⟩ le_rfl
          have hI0 : j < I ω₀ := by
            have hLeIff : I ω₀ ≤ j ↔ I ω ≤ j :=
              decide_eq_decide.mp (prefixStop_le_isMeasurable hjN.le rStop ω₀ ω hH0)
            have := hG.1; omega
          rcases hGoodStep j hjLt ω hG.1 with ⟨hNA, hNE, hLow0, hSubAll⟩
          refine le_trans (fullThreeBandKernel_oneStep_survive_le_exp_band23_allOpen
            spec hB2Col hjN A ω hFib hNA hNE hG.2 hLow0
            (fun v hv => (hSubAll v hv).1) (fun v hv => (hSubAll v hv).2)) ?_
          dsimp only [cap]
          apply Real.exp_le_exp.mpr
          have hS := Finset.sum_le_sum fun v hv => by
            have h1 := hSingleLo j hjLt ω₀ hI0 hProb0 v hv (hAtJ0 ▸ hG.2 hv)
            rwa [hAtJ0] at h1
          have hP := hPairB23 j hjLt ω₀ hI0 hProb0 (hAtJ0 ▸ hG.2)
          rw [hAtJ0] at hP
          linarith
      have hSub : μ.probOf (GoodEv (j + 1) (Nat.succ_le_of_lt hjN)) ≤
          μ.probOf (fun ω => GoodJ ω ∧ StepJ ω) := by
        unfold FinProbSpace.probOf
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases hP : 0 < μ.prob ω
        · by_cases h1 : GoodEv (j + 1) (Nat.succ_le_of_lt hjN) ω
          · have hStepPos : 0 < fullThreeBandTrans spec j (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩)
                (ω ⟨j + 1, Nat.succ_lt_succ hjN⟩) := by
              by_contra hNP; push Not at hNP
              have h0 := le_antisymm hNP ((fullThreeBandKernel spec).nonneg j _ _)
              have hP0 : μ.prob ω = 0 := by
                change (if ω 0 = initFullState n L_idx then (1 : ℝ) else 0) * _ = 0
                rw [Finset.prod_eq_zero (Finset.mem_univ (⟨j, hjN⟩ : Fin N)) h0, mul_zero]
              rw [hP0] at hP; exact lt_irrefl 0 hP
            have hOpenPrev : A ⊆ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet :=
              Finset.Subset.trans h1.2 (fullThreeBandTrans_openSet_subset spec j _ _ hStepPos)
            have h2 : GoodJ ω ∧ StepJ ω := ⟨⟨Nat.lt_of_succ_le h1.1, hOpenPrev⟩, fun v hv => h1.2 hv⟩
            simp only [h1, h2.1, h2.2, and_self, ↓reduceIte, le_rfl]
          · simp only [h1, ↓reduceIte]; split_ifs <;> [exact hP.le; exact le_rfl]
        · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω)
          simp [h0]
      calc μ.probOf (GoodEv (j + 1) (Nat.succ_le_of_lt hjN))
          ≤ μ.probOf (fun ω => GoodJ ω ∧ StepJ ω) := hSub
        _ ≤ μ.probOf GoodJ * cap j :=
            intersection_prob_le_of_prefix_hazard μ ℱ j GoodJ StepJ hGoodMeas hStepBound
        _ ≤ μ.probOf (GoodEv j hjN.le) * cap j :=
            mul_le_mul_of_nonneg_right (μ.probOf_mono fun _ h => ⟨h.1.le, h.2⟩) (Real.exp_pos _).le
        _ ≤ (∏ i ∈ Finset.range j, cap i) * cap j :=
            mul_le_mul_of_nonneg_right (ih hjLe) (Real.exp_pos _).le
        _ = ∏ i ∈ Finset.range (j + 1), cap i := (Finset.prod_range_succ _ j).symm
  have hProdEq : (∏ j ∈ Finset.range k, cap j) =
      Real.exp (∑ j ∈ Finset.range k, pair_err j) *
        ∏ v ∈ A, Real.exp (-(∑ j ∈ Finset.range k, h_lo j v)) := by
    dsimp only [cap]
    rw [← Real.exp_sum, Finset.sum_sub_distrib, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    congr 1
    rw [← Real.exp_sum, Finset.sum_neg_distrib, Finset.sum_comm]
  exact (hTower k le_rfl).trans_eq hProdEq

/-- **SHARP ZERO-BAND2-LOSS HIGH-SLOPE OPEN-LINE PACKING TAIL (`m = 1`, `C_pair = O(1)`)**:
    For ANY high-slope line subset `W ⊆ primLinePts u₀ v₀` (`RB2 < rInfVec (primVec (v₀ - u₀))`, `R0 ≤ RB2`),
    tracks `|W ∩ (ω k).openSet|` with ZERO `\hat q_{Band2}(t_k)^{-1}` loss and sharp pairwise overlap
    `pairPerStep = s² * (p_col_max + (2 + M_4cyc) / Q_min)`! -/
theorem concretePaperSpecFull_highSlopeLine_open_packing_tail_sharp
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (hR0RB2 : R0 ≤ RB2) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {u₀ v₀ : Fin n × Fin n} (huv₀ : u₀ ≠ v₀)
    (hHighSlope₀ : RB2 < rInfVec (primVec ((v₀.1 : ℤ) - (u₀.1 : ℤ), (v₀.2 : ℤ) - (u₀.2 : ℤ))))
    (W : Finset (Fin n × Fin n)) (hWSub : W ⊆ primLinePts u₀ v₀)
    {k : ℕ} (hk : k ≤ N) {s : ℕ}
    (h_lo : ℕ → (Fin n × Fin n) → ℝ)
    {Q_min p_col_max M_4cyc W_tot M : ℝ}
    (hMgt : (s : ℝ) < M) (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max) (hM40 : 0 ≤ M_4cyc)
    (hGoodStep : ∀ (j : ℕ) (hj : j < k), ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
      0 ≤ spec.hLowMax j ∧
      (∀ v ∈ W, 0 ≤ spec.pSub j v ∧ spec.hLowMax j + spec.pSub j v ≤ 1) ∧
      (∀ v ∈ W, v ∈ st.openSet → h_lo j v ≤ hLowLive spec j v + band3DelProb spec j st v + pSubLive spec j v) ∧
      (realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
        (st.openSet ∩ primLinePts u₀ v₀) ≤ p_col_max) ∧
      (∀ u ∈ W, ∀ v ∈ W, u ≠ v → u ∈ st.openSet → v ∈ st.openSet →
        ((allFourCycleMidpoints R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc))
    (hWeightSum : (∑ v ∈ W, Real.exp (-(∑ j ∈ Finset.range k, h_lo j v))) ≤ W_tot) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let pairPerStep : ℝ := ((s : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min)
    let C_pair : ℝ := Real.exp ((k : ℝ) * pairPerStep)
    μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
        M ≤ ((W ∩ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet).card : ℝ)) ≤
      C_pair * (W_tot / (M - (s : ℝ))) ^ s := by
  intro spec μ pairPerStep C_pair
  have hPairNN : 0 ≤ pairPerStep := by dsimp only [pairPerStep]; positivity
  have hC0 : 0 ≤ C_pair := (Real.exp_pos _).le
  have hB2Col : ∀ p w v, spec.isBand2Triple p w v → Collinear (Process.toZ p) (Process.toZ w) (Process.toZ v) :=
    fun _ _ _ h => h.2.2.2.1
  -- Any two distinct `u ≠ v ∈ W ⊆ primLinePts u₀ v₀` define the EXACT same line `primLinePts u₀ v₀`!
  have hSameLine : ∀ {u v : Fin n × Fin n}, u ∈ W → v ∈ W → u ≠ v →
      primLinePts u v = primLinePts u₀ v₀ ∧
      RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) := by
    intro u v huW hvW huv
    have huCol : Collinear (Process.toZ u₀) (Process.toZ v₀) (Process.toZ u) :=
      (Finset.mem_filter.mp (hWSub huW)).2
    have hvCol : Collinear (Process.toZ u₀) (Process.toZ v₀) (Process.toZ v) :=
      (Finset.mem_filter.mp (hWSub hvW)).2
    have huv0Vec : ((v₀.1 : ℤ) - (u₀.1 : ℤ), (v₀.2 : ℤ) - (u₀.2 : ℤ)) ≠ (0, 0) := by
      intro h0; apply huv₀
      have h1 : (v₀.1 : ℤ) = (u₀.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
      have h2 : (v₀.2 : ℤ) = (u₀.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
      exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
    have huvVec : ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)) ≠ (0, 0) := by
      intro h0; apply huv
      have h1 : (v.1 : ℤ) = (u.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
      have h2 : (v.2 : ℤ) = (u.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
      exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
    have hDet0 : det2 ((v₀.1 : ℤ) - (u₀.1 : ℤ), (v₀.2 : ℤ) - (u₀.2 : ℤ))
        ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)) = 0 := by
      have h1 := (collinear_iff_det2_eq_zero _ _ _).mp huCol
      have h2 := (collinear_iff_det2_eq_zero _ _ _).mp hvCol
      unfold Process.toZ at h1 h2; unfold det2 at h1 h2 ⊢; dsimp only at h1 h2 ⊢; linarith
    have hEqR : rInfVec (primVec ((v₀.1 : ℤ) - (u₀.1 : ℤ), (v₀.2 : ℤ) - (u₀.2 : ℤ))) =
        rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) :=
      primVec_rInf_eq_of_det2_zero huv0Vec huvVec hDet0
    refine ⟨?_, hEqR ▸ hHighSlope₀⟩
    ext w
    simp only [primLinePts, Finset.mem_filter, Finset.mem_univ, true_and, collinear_iff_det2_eq_zero]
    have h1 := (collinear_iff_det2_eq_zero _ _ _).mp huCol
    have h2 := (collinear_iff_det2_eq_zero _ _ _).mp hvCol
    unfold Process.toZ at h1 h2 ⊢; unfold det2 at h1 h2 hDet0 ⊢; dsimp only at h1 h2 hDet0 ⊢
    constructor
    · intro hwUV
      by_cases hx : (v.1 : ℤ) - (u.1 : ℤ) ≠ 0
      · have hMul : ((v.1 : ℤ) - (u.1 : ℤ)) *
            (((v₀.1 : ℤ) - (u₀.1 : ℤ)) * ((w.2 : ℤ) - (u₀.2 : ℤ)) -
             ((v₀.2 : ℤ) - (u₀.2 : ℤ)) * ((w.1 : ℤ) - (u₀.1 : ℤ))) = 0 := by
          linear_combination ((v₀.1 : ℤ) - (u₀.1 : ℤ)) * hwUV + ((w.1 : ℤ) - (u.1 : ℤ)) * hDet0 +
            ((v.1 : ℤ) - (u.1 : ℤ)) * h1
        exact (mul_eq_zero.mp hMul).resolve_left hx
      · push Not at hx
        have hy : (v.2 : ℤ) - (u.2 : ℤ) ≠ 0 := fun hy0 => huvVec (Prod.ext hx hy0)
        have hMul : ((v.2 : ℤ) - (u.2 : ℤ)) *
            (((v₀.1 : ℤ) - (u₀.1 : ℤ)) * ((w.2 : ℤ) - (u₀.2 : ℤ)) -
             ((v₀.2 : ℤ) - (u₀.2 : ℤ)) * ((w.1 : ℤ) - (u₀.1 : ℤ))) = 0 := by
          linear_combination ((v₀.2 : ℤ) - (u₀.2 : ℤ)) * hwUV + ((w.2 : ℤ) - (u.2 : ℤ)) * hDet0 +
            ((v.2 : ℤ) - (u.2 : ℤ)) * h1
        exact (mul_eq_zero.mp hMul).resolve_left hy
    · intro hw0
      by_cases hx0 : (v₀.1 : ℤ) - (u₀.1 : ℤ) ≠ 0
      · have hMul : ((v₀.1 : ℤ) - (u₀.1 : ℤ)) *
            (((v.1 : ℤ) - (u.1 : ℤ)) * ((w.2 : ℤ) - (u.2 : ℤ)) -
             ((v.2 : ℤ) - (u.2 : ℤ)) * ((w.1 : ℤ) - (u.1 : ℤ))) = 0 := by
          linear_combination ((v.1 : ℤ) - (u.1 : ℤ)) * (hw0 - h1) - ((w.1 : ℤ) - (u.1 : ℤ)) * hDet0
        exact (mul_eq_zero.mp hMul).resolve_left hx0
      · push Not at hx0
        have hy0 : (v₀.2 : ℤ) - (u₀.2 : ℤ) ≠ 0 := fun hy => huv0Vec (Prod.ext hx0 hy)
        have hMul : ((v₀.2 : ℤ) - (u₀.2 : ℤ)) *
            (((v.1 : ℤ) - (u.1 : ℤ)) * ((w.2 : ℤ) - (u.2 : ℤ)) -
             ((v.2 : ℤ) - (u.2 : ℤ)) * ((w.1 : ℤ) - (u.1 : ℤ))) = 0 := by
          linear_combination ((v.2 : ℤ) - (u.2 : ℤ)) * (hw0 - h1) - ((w.2 : ℤ) - (u.2 : ℤ)) * hDet0
        exact (mul_eq_zero.mp hMul).resolve_left hy0
  -- Packing-moment reduction on `F = {v // v ∈ W}`!
  let F := {v : Fin n × Fin n // v ∈ W}
  let R : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Finset F := fun ω =>
    Finset.univ.filter fun x => x.1 ∈ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet
  have hCardEq : ∀ ω, (R ω).card = (W ∩ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet).card := fun ω => by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx; exact Finset.mem_inter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ hEq; exact Subtype.ext hEq
    · intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvW, hvO⟩
      exact ⟨⟨v, hvW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvO⟩, rfl⟩
  let Good : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop := fun ω => k ≤ prefixStop rStop ω
  have hRDisj : ∀ ω, (R ω : Set F).PairwiseDisjoint (fun x => ({x.1} : Finset (Fin n × Fin n))) := by
    intro ω x _ y _ hxy
    exact Finset.disjoint_singleton.mpr (fun h => hxy (Subtype.ext h))
  have hMom := realized_packing_moment_le_sum_tuple_prob μ Good R R (fun x => ({x.1} : Finset _)) s
    (fun _ => Finset.Subset.refl _) hRDisj
  have hMsPos : 0 < M - (s : ℝ) := sub_pos.mpr hMgt
  have hMarkov : (M - (s : ℝ)) ^ s * μ.probOf (fun ω => Good ω ∧ M ≤ ((R ω).card : ℝ)) ≤
      μ.expect (fun ω => if Good ω ∧ (s : ℝ) ≤ ((R ω).card : ℝ) then
        (((R ω).card : ℝ) - (s : ℝ)) ^ s else 0) := by
    rw [probOf_eq_expect_evInd]
    have hMulE : (M - (s : ℝ)) ^ s * μ.expect (evInd (fun ω => Good ω ∧ M ≤ ((R ω).card : ℝ))) =
        μ.expect (fun ω => (M - (s : ℝ)) ^ s * evInd (fun ω' => Good ω' ∧ M ≤ ((R ω').card : ℝ)) ω) := by
      unfold FinProbSpace.expect; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [hMulE]
    refine μ.expect_mono fun ω => ?_
    unfold evInd; dsimp only
    split_ifs with h1 h2 h2
    · rw [mul_one]; exact pow_le_pow_left₀ hMsPos.le (by linarith [h1.2]) s
    · exact (h2 ⟨h1.1, le_trans hMgt.le h1.2⟩).elim
    · rw [mul_zero]; exact pow_nonneg (sub_nonneg.mpr h2.2) s
    · rw [mul_zero]
  let w : F → ℝ := fun x => Real.exp (-(∑ j ∈ Finset.range k, h_lo j x.1))
  have hw0 : ∀ x : F, 0 ≤ w x := fun _ => (Real.exp_pos _).le
  have hTupleBound : ∀ f : Fin s ↪ F,
      μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
        Pairwise (fun i j => Disjoint ({(f i).1} : Finset (Fin n × Fin n)) {(f j).1})) ≤
      C_pair * ∏ i : Fin s, w (f i) := by
    intro f
    let A : Finset (Fin n × Fin n) := Finset.univ.image (fun i : Fin s => (f i).1)
    have hAInj : Function.Injective (fun i : Fin s => (f i).1) := fun i j hEq =>
      f.injective (Subtype.ext hEq)
    have hACard : A.card = s := by
      rw [Finset.card_image_of_injective _ hAInj, Finset.card_univ, Fintype.card_fin]
    have hASubW : A ⊆ W := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (f i).2
    have hSubEv : μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
          Pairwise (fun i j => Disjoint ({(f i).1} : Finset (Fin n × Fin n)) {(f j).1})) ≤
        μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧ A ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet) := by
      refine μ.probOf_mono ?_
      rintro ω ⟨hG, hMem, _⟩
      refine ⟨hG, fun x hx => ?_⟩
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact (Finset.mem_filter.mp (hMem i)).2
    have hSurv := fullThreeBandKernel_allOpen_band23_retained_prob_le spec hB2Col rStop A hk
      h_lo (fun _ => pairPerStep)
      (fun j hj ω hI => by
        rcases hGoodStep j hj ω hI with ⟨hNA, hQGe, hLow0, hSubAll, _, _, _⟩
        refine ⟨hNA, fun c hc => ?_, hLow0, fun v hv => hSubAll v (hASubW hv)⟩
        have hGe := hQGe c hc
        intro h0; rw [h0, Nat.cast_zero] at hGe; exact not_lt_of_ge hGe hQPos)
      (fun j hj ω hI _ v hv hvO => (hGoodStep j hj ω hI).2.2.2.2.1 v (hASubW hv) hvO)
      (fun j hj ω hI hProb hAOpen => by
        have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb j (lt_of_lt_of_le hj hk).le
        have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j (lt_of_lt_of_le hj hk).le
        rcases hGoodStep j hj ω hI with ⟨_, hQGe, _, _, _, hColHit0, hM4All⟩
        have hEachPair : ∀ u ∈ A, ∀ v ∈ A.erase u,
            realHitProb (spec.A_cur j) (spec.pCell j)
              (fun c => (ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩).openSet ∩ spec.cellPts c)
              (band23KillerSet spec (ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩) u ∩
               band23KillerSet spec (ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩) v) ≤
            p_col_max + (2 + M_4cyc) / Q_min := by
          intro u hu v hv
          have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
          have hvA : v ∈ A := (Finset.mem_erase.mp hv).2
          have huW : u ∈ W := hASubW hu
          have hvW : v ∈ W := hASubW hvA
          rcases hSameLine huW hvW huv with ⟨hLineEq, hHS⟩
          have h1 := realHitProb_band23KillerSet_inter_highSlopeLine_sharp hR0RB2 spec
            (fun _ => rfl) rfl _ hInv1 hInvSt (p_col_max := p_col_max) hQPos hQGe huv
            (hAOpen hu) (hAOpen hvA) hHS (by rw [hLineEq]; exact hColHit0)
          have h4 := hM4All u huW v hvW huv (hAOpen hu) (hAOpen hvA)
          exact le_trans h1 (add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hQPos.le))
        have hUnitNN : 0 ≤ p_col_max + (2 + M_4cyc) / Q_min := by positivity
        calc _ ≤ ∑ u ∈ A, ∑ _v ∈ A.erase u, (p_col_max + (2 + M_4cyc) / Q_min) :=
                Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hEachPair u hu v hv
          _ ≤ ∑ _u ∈ A, ((A.card : ℝ) * (p_col_max + (2 + M_4cyc) / Q_min)) := by
                refine Finset.sum_le_sum fun u _ => ?_
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset u A))) hUnitNN
          _ = ((A.card : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ = pairPerStep := by dsimp only [pairPerStep]; rw [hACard])
    have hProdA : (∏ v ∈ A, Real.exp (-(∑ j ∈ Finset.range k, h_lo j v))) =
        ∏ i : Fin s, w (f i) := by
      dsimp only [A, w]
      rw [Finset.prod_image (fun a _ b _ h => hAInj h)]
    have hCapEq : Real.exp (∑ _j ∈ Finset.range k, pairPerStep) = C_pair := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact (le_trans hSubEv hSurv).trans_eq (by rw [hCapEq, hProdA])
  have hSumEmbLe : (∑ f : Fin s ↪ F, ∏ i : Fin s, w (f i)) ≤ (∑ x : F, w x) ^ s := by
    let emb : (Fin s ↪ F) ↪ (Fin s → F) := ⟨fun f => (f : Fin s → F), fun _ _ h => DFunLike.ext' h⟩
    calc (∑ f : Fin s ↪ F, ∏ i : Fin s, w (f i))
        = ∑ g ∈ (Finset.univ : Finset (Fin s ↪ F)).map emb, ∏ i : Fin s, w (g i) := by
            rw [Finset.sum_map]; rfl
      _ ≤ ∑ g : Fin s → F, ∏ i : Fin s, w (g i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun g _ _ => Finset.prod_nonneg fun i _ => hw0 (g i))
      _ = (∑ x : F, w x) ^ s := by
            rw [← Fintype.prod_sum (fun _ : Fin s => w), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hSumW : (∑ x : F, w x) = ∑ v ∈ W, Real.exp (-(∑ j ∈ Finset.range k, h_lo j v)) :=
    Finset.sum_coe_sort W (fun v => Real.exp (-(∑ j ∈ Finset.range k, h_lo j v)))
  have hMomConv : μ.expect (fun ω => if Good ω ∧ (s : ℝ) ≤ ((R ω).card : ℝ) then
        (((R ω).card : ℝ) - (s : ℝ)) ^ s else 0) ≤
      ∑ f : Fin s ↪ F, μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
        Pairwise (fun i j => Disjoint ({(f i).1} : Finset (Fin n × Fin n)) {(f j).1})) := by
    have hEqE : μ.expect (fun ω => if Good ω ∧ (s : ℝ) ≤ ((R ω).card : ℝ) then
          (((R ω).card : ℝ) - (s : ℝ)) ^ s else 0) =
        μ.expect (fun ω => @ite ℝ (Good ω ∧ (s : ℝ) ≤ ((R ω).card : ℝ))
          (@instDecidableAnd _ _ (Classical.propDecidable _) _)
          ((((R ω).card : ℝ) - (s : ℝ)) ^ s) 0) := by
      unfold FinProbSpace.expect
      refine Finset.sum_congr rfl fun ω _ => ?_
      apply congrArg (μ.prob ω * ·); dsimp only
      split_ifs <;> first | rfl | contradiction
    rw [hEqE]; exact hMom
  have hAll : (M - (s : ℝ)) ^ s * μ.probOf (fun ω => Good ω ∧ M ≤ ((R ω).card : ℝ)) ≤
      C_pair * W_tot ^ s := by
    calc _ ≤ ∑ f : Fin s ↪ F, C_pair * ∏ i : Fin s, w (f i) :=
              le_trans (le_trans hMarkov hMomConv) (Finset.sum_le_sum fun f _ => hTupleBound f)
      _ = C_pair * ∑ f : Fin s ↪ F, ∏ i : Fin s, w (f i) := (Finset.mul_sum _ _ _).symm
      _ ≤ C_pair * (∑ x : F, w x) ^ s := mul_le_mul_of_nonneg_left hSumEmbLe hC0
      _ ≤ C_pair * W_tot ^ s :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => hw0 x) (hSumW ▸ hWeightSum) s) hC0
  have hProbEq : μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
        M ≤ ((W ∩ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet).card : ℝ)) =
      μ.probOf (fun ω => Good ω ∧ M ≤ ((R ω).card : ℝ)) := by
    unfold FinProbSpace.probOf
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [Good, hCardEq ω]
    split_ifs <;> first | rfl | contradiction
  rw [hProbEq, div_pow, ← mul_div_assoc]
  exact (le_div_iff₀ (pow_pos hMsPos s)).mpr (by linarith)

/-- **SHARP MIXED PLACED+OPEN PACKING TAIL (`C_pair = O(1)`, FIXING `ConcreteExtFullWiring.lean:1264`!)**:
    Replaces the blowing-up `(2 + 2n/RB2 + M_4cyc)/Q_min` in `concretePaperSpecFull_mixed_packing_tail_of_fourCycle`
    with `p_col_max + (2 + M_4cyc)/Q_min`, where `p_col_max = O(n^{-1 - η₁})` comes from
    `ruleExtHighSlopeLineOpen` and `M_4cyc = n^{0.021 ε₀}` from `ruleExtFourCycle`!
    Thus `k * pairPerStep = O(n * ln⁴ n * (n^{-1 - η₁} + n^{-1 - 0.939 ε₀})) → 0` and `C_pair = O(1)`! -/
theorem concretePaperSpecFull_mixed_packing_tail_sharp
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {F : Type*} [Fintype F] [DecidableEq F]
    (plOf opOf : F → Finset (Fin n × Fin n))
    (hDisjPlOp : ∀ f : F, Disjoint (plOf f) (opOf f))
    (m_pl m_tot : ℕ)
    (hCardPl : ∀ f : F, (plOf f).card ≤ m_pl)
    (hCardTot : ∀ f : F, (plOf f ∪ opOf f).card ≤ m_tot)
    (K : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Finset F)
    {k : ℕ} (hk : k ≤ N)
    (hKReal : ∀ ω, ∀ f ∈ K ω,
      plOf f ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∧
      opOf f ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet)
    (hKDisj : ∀ ω, (K ω : Set F).PairwiseDisjoint (fun f => plOf f ∪ opOf f))
    {s : ℕ} (p_step h_lo : ℕ → (Fin n × Fin n) → ℝ)
    {h_site_max Q_min p_col_max M_4cyc W_tot M : ℝ}
    (hMgt : (s : ℝ) < M) (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max)
    (hM40 : 0 ≤ M_4cyc) (hSiteMaxNN : 0 ≤ h_site_max)
    (hp0 : ∀ j < k, ∀ z, 0 ≤ p_step j z)
    (hh0 : ∀ j < k, ∀ u, 0 ≤ h_lo j u)
    (hhMax : ∀ j < k, ∀ u, h_lo j u ≤ h_site_max)
    (hGoodStep : ∀ (j : ℕ) (hj : j < k), ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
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
    (hWeightSum :
      (∑ f : F,
        (∏ u ∈ opOf f, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
        (∏ z ∈ plOf f, ∑ j ∈ Finset.range k,
          p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)))) ≤ W_tot) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let pairPerStep : ℝ :=
      (((s * m_tot : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min)
    let C_pair : ℝ :=
      Real.exp (((s * m_pl : ℕ) : ℝ) * (((s * m_tot : ℕ) : ℝ) * h_site_max) + (k : ℝ) * pairPerStep)
    μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧ M ≤ ((K ω).card : ℝ)) ≤
      C_pair * (W_tot / (M - (s : ℝ))) ^ s := by
  intro spec μ pairPerStep C_pair
  have hPairStepNN : 0 ≤ pairPerStep := by dsimp only [pairPerStep]; positivity
  have hC0 : 0 ≤ C_pair := (Real.exp_pos _).le
  let R : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Finset F := fun ω =>
    Finset.univ.filter fun f =>
      plOf f ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∧
      opOf f ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet
  have hKSubR : ∀ ω, K ω ⊆ R ω := fun ω f hf =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ f, hKReal ω f hf⟩
  let Good : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop := fun ω => k ≤ prefixStop rStop ω
  have hMom := realized_packing_moment_le_sum_tuple_prob μ Good
    R K (fun f => plOf f ∪ opOf f) s hKSubR hKDisj
  have hMsPos : 0 < M - (s : ℝ) := sub_pos.mpr hMgt
  have hMarkov : (M - (s : ℝ)) ^ s * μ.probOf (fun ω => Good ω ∧ M ≤ ((K ω).card : ℝ)) ≤
      μ.expect (fun ω => if Good ω ∧ (s : ℝ) ≤ ((K ω).card : ℝ) then
        (((K ω).card : ℝ) - (s : ℝ)) ^ s else 0) := by
    rw [probOf_eq_expect_evInd]
    have hMulE : (M - (s : ℝ)) ^ s * μ.expect (evInd (fun ω => Good ω ∧ M ≤ ((K ω).card : ℝ))) =
        μ.expect (fun ω => (M - (s : ℝ)) ^ s * evInd (fun ω' => Good ω' ∧ M ≤ ((K ω').card : ℝ)) ω) := by
      unfold FinProbSpace.expect; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [hMulE]
    refine μ.expect_mono fun ω => ?_
    unfold evInd; dsimp only
    split_ifs with h1 h2 h2
    · rw [mul_one]; exact pow_le_pow_left₀ hMsPos.le (by linarith [h1.2]) s
    · exact (h2 ⟨h1.1, le_trans hMgt.le h1.2⟩).elim
    · rw [mul_zero]; exact pow_nonneg (sub_nonneg.mpr h2.2) s
    · rw [mul_zero]
  let w : F → ℝ := fun f =>
    (∏ u ∈ opOf f, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
    (∏ z ∈ plOf f, ∑ j ∈ Finset.range k,
      p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)))
  have hw0 : ∀ f : F, 0 ≤ w f := fun f =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      (Finset.prod_nonneg fun z _ => Finset.sum_nonneg fun j hj =>
        mul_nonneg (hp0 j (Finset.mem_range.mp hj) z) (Real.exp_pos _).le)
  have hTupleBound : ∀ f : Fin s ↪ F,
      μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
        Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j)))) ≤
      C_pair * ∏ i : Fin s, w (f i) := by
    intro f
    by_cases hDis : Pairwise (fun i j : Fin s => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j)))
    · let T_pl : Finset (Fin n × Fin n) := Finset.univ.biUnion (fun i : Fin s => plOf (f i))
      let U_op : Finset (Fin n × Fin n) := Finset.univ.biUnion (fun i : Fin s => opOf (f i))
      have hDisPl : (Set.univ : Set (Fin s)).PairwiseDisjoint (fun i => plOf (f i)) := fun i _ j _ hij =>
        Disjoint.mono Finset.subset_union_left Finset.subset_union_left (hDis hij)
      have hDisOp : (Set.univ : Set (Fin s)).PairwiseDisjoint (fun i => opOf (f i)) := fun i _ j _ hij =>
        Disjoint.mono Finset.subset_union_right Finset.subset_union_right (hDis hij)
      have hTCard : T_pl.card ≤ s * m_pl := by
        calc T_pl.card ≤ ∑ i : Fin s, (plOf (f i)).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin s, m_pl := Finset.sum_le_sum fun i _ => hCardPl (f i)
          _ = s * m_pl := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hUTCard : (U_op ∪ T_pl).card ≤ s * m_tot := by
        have hSub : U_op ∪ T_pl ⊆ Finset.univ.biUnion (fun i : Fin s => plOf (f i) ∪ opOf (f i)) := by
          intro x hx
          rcases Finset.mem_union.mp hx with hU | hT
          · rcases Finset.mem_biUnion.mp hU with ⟨i, _, hi⟩
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ hi⟩
          · rcases Finset.mem_biUnion.mp hT with ⟨i, _, hi⟩
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ hi⟩
        calc (U_op ∪ T_pl).card
            ≤ (Finset.univ.biUnion (fun i : Fin s => plOf (f i) ∪ opOf (f i))).card := Finset.card_le_card hSub
          _ ≤ ∑ i : Fin s, (plOf (f i) ∪ opOf (f i)).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin s, m_tot := Finset.sum_le_sum fun i _ => hCardTot (f i)
          _ = s * m_tot := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hSubEv :
          μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
            Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j)))) ≤
          μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
            T_pl ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∧ U_op ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet) := by
        refine μ.probOf_mono ?_
        rintro ω ⟨hG, hMem, _⟩
        refine ⟨hG, ?_, ?_⟩
        · intro z hz; rcases Finset.mem_biUnion.mp hz with ⟨i, _, hi⟩
          exact (Finset.mem_filter.mp (hMem i)).2.1 hi
        · intro u hu; rcases Finset.mem_biUnion.mp hu with ⟨i, _, hi⟩
          exact (Finset.mem_filter.mp (hMem i)).2.2 hi
      have hExpProb := fullThreeBandKernel_placed_and_open_retained_prob_le spec rStop T_pl U_op hk
        p_step h_lo (fun _ => pairPerStep) (h_max := ((s * m_tot : ℕ) : ℝ) * h_site_max)
        (fun j hj z _ => hp0 j hj z)
        (fun j hj A hA => by
          have hSumLe : ∑ u ∈ A, h_lo j u ≤ (A.card : ℝ) * h_site_max := by
            calc ∑ u ∈ A, h_lo j u ≤ ∑ _u ∈ A, h_site_max := Finset.sum_le_sum fun u _ => hhMax j hj u
              _ = (A.card : ℝ) * h_site_max := by rw [Finset.sum_const, nsmul_eq_mul]
          have hCardLe : (A.card : ℝ) ≤ ((s * m_tot : ℕ) : ℝ) :=
            Nat.cast_le.mpr (le_trans (Finset.card_le_card hA) hUTCard)
          have hProdLe : (A.card : ℝ) * h_site_max ≤ ((s * m_tot : ℕ) : ℝ) * h_site_max :=
            mul_le_mul_of_nonneg_right hCardLe hSiteMaxNN
          linarith)
        (fun j hj ω hI => by
          rcases hGoodStep j hj ω hI with ⟨hNA, hQGe, hSub1, hPStep, _, _, _⟩
          refine ⟨hNA, fun c hc => ?_, fun u _ => hSub1 u, fun z _ => hPStep z⟩
          have hGe := hQGe c hc
          intro h0; rw [h0, Nat.cast_zero] at hGe; exact not_lt_of_ge hGe hQPos)
        (fun j hj ω hI _ u _ huO => (hGoodStep j hj ω hI).2.2.2.2.1 u huO)
        (fun j hj ω hI hProb A hA hAOpen => by
          have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb j (lt_of_lt_of_le hj hk).le
          have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j (lt_of_lt_of_le hj hk).le
          rcases hGoodStep j hj ω hI with ⟨_, hQGe, _, _, _, hColHit, hM4All⟩
          have hEachPair : ∀ u ∈ A, ∀ v ∈ A.erase u,
              realHitProb (spec.A_cur j) (spec.pCell j)
                (fun c => (ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩).openSet ∩ spec.cellPts c)
                (band3KillerSet spec (ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩) u ∩
                 band3KillerSet spec (ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩) v) ≤
              p_col_max + (2 + M_4cyc) / Q_min := by
            intro u hu v hv
            have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
            have hvA : v ∈ A := (Finset.mem_erase.mp hv).2
            have h1 := realHitProb_band3KillerSet_inter_sharp spec (fun _ => rfl) rfl _ hInv1 hInvSt
              hQPos hColNN hQGe huv (hAOpen hu) (hAOpen hvA) (hColHit u (hAOpen hu) v (hAOpen hvA) huv)
            have h4 := hM4All u (hAOpen hu) v (hAOpen hvA) huv
            exact le_trans h1 (add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hQPos.le))
          have hAC : (A.card : ℝ) ≤ ((s * m_tot : ℕ) : ℝ) :=
            Nat.cast_le.mpr (le_trans (Finset.card_le_card hA) hUTCard)
          have hUnitNN : 0 ≤ p_col_max + (2 + M_4cyc) / Q_min := by positivity
          calc _ ≤ ∑ u ∈ A, ∑ _v ∈ A.erase u, (p_col_max + (2 + M_4cyc) / Q_min) :=
                  Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hEachPair u hu v hv
            _ ≤ ∑ _u ∈ A, ((A.card : ℝ) * (p_col_max + (2 + M_4cyc) / Q_min)) := by
                  refine Finset.sum_le_sum fun u _ => ?_
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right
                    (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset u A))) hUnitNN
            _ = ((A.card : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ pairPerStep := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hAC 2) hUnitNN)
      have hProdOp : (∏ u ∈ U_op, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) =
          ∏ i : Fin s, ∏ u ∈ opOf (f i), Real.exp (-(∑ j ∈ Finset.range k, h_lo j u)) :=
        Finset.prod_biUnion (fun i _ j _ hij => hDisOp (Set.mem_univ i) (Set.mem_univ j) hij)
      have hProdPl : (∏ z ∈ T_pl, ∑ j ∈ Finset.range k,
            p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z))) =
          ∏ i : Fin s, ∏ z ∈ plOf (f i), ∑ j ∈ Finset.range k,
            p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)) :=
        Finset.prod_biUnion (fun i _ j _ hij => hDisPl (Set.mem_univ i) (Set.mem_univ j) hij)
      have hProdEq :
          (∏ u ∈ U_op, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
          (∏ z ∈ T_pl, ∑ j ∈ Finset.range k, p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z))) =
          ∏ i : Fin s, w (f i) := by
        rw [hProdOp, hProdPl, ← Finset.prod_mul_distrib]
      have hCapLe : Real.exp ((T_pl.card : ℝ) * (((s * m_tot : ℕ) : ℝ) * h_site_max) +
            ∑ _j ∈ Finset.range k, pairPerStep) ≤ C_pair := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp only [C_pair]
        apply Real.exp_le_exp.mpr
        exact add_le_add
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hTCard) (mul_nonneg (Nat.cast_nonneg _) hSiteMaxNN))
          le_rfl
      calc _ ≤ _ := le_trans hSubEv hExpProb
        _ = Real.exp ((T_pl.card : ℝ) * (((s * m_tot : ℕ) : ℝ) * h_site_max) +
              ∑ _j ∈ Finset.range k, pairPerStep) * ∏ i : Fin s, w (f i) := by
            rw [mul_assoc, hProdEq]
        _ ≤ C_pair * ∏ i : Fin s, w (f i) :=
            mul_le_mul_of_nonneg_right hCapLe (Finset.prod_nonneg fun i _ => hw0 (f i))
    · have h0 : μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
            Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j)))) = 0 := by
        unfold FinProbSpace.probOf
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h
        · exact absurd h.2.2 hDis
        · rfl
      rw [h0]; exact mul_nonneg hC0 (Finset.prod_nonneg fun i _ => hw0 (f i))
  have hSumEmbLe : (∑ f : Fin s ↪ F, ∏ i : Fin s, w (f i)) ≤ (∑ f : F, w f) ^ s := by
    let emb : (Fin s ↪ F) ↪ (Fin s → F) := ⟨fun f => (f : Fin s → F), fun _ _ h => DFunLike.ext' h⟩
    calc (∑ f : Fin s ↪ F, ∏ i : Fin s, w (f i))
        = ∑ g ∈ (Finset.univ : Finset (Fin s ↪ F)).map emb, ∏ i : Fin s, w (g i) := by
            rw [Finset.sum_map]; rfl
      _ ≤ ∑ g : Fin s → F, ∏ i : Fin s, w (g i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun g _ _ => Finset.prod_nonneg fun i _ => hw0 (g i))
      _ = (∑ f : F, w f) ^ s := by
            rw [← Fintype.prod_sum (fun _ : Fin s => w), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hMomConv : μ.expect (fun ω => if Good ω ∧ (s : ℝ) ≤ ((K ω).card : ℝ) then
        (((K ω).card : ℝ) - (s : ℝ)) ^ s else 0) ≤
      ∑ f : Fin s ↪ F, μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
        Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j)))) := by
    have hEqE : μ.expect (fun ω => if Good ω ∧ (s : ℝ) ≤ ((K ω).card : ℝ) then
          (((K ω).card : ℝ) - (s : ℝ)) ^ s else 0) =
        μ.expect (fun ω => @ite ℝ (Good ω ∧ (s : ℝ) ≤ ((K ω).card : ℝ))
          (@instDecidableAnd _ _ (Classical.propDecidable _) _)
          ((((K ω).card : ℝ) - (s : ℝ)) ^ s) 0) := by
      unfold FinProbSpace.expect
      refine Finset.sum_congr rfl fun ω _ => ?_
      apply congrArg (μ.prob ω * ·); dsimp only
      split_ifs <;> first | rfl | contradiction
    rw [hEqE]; exact hMom
  have hAll : (M - (s : ℝ)) ^ s * μ.probOf (fun ω => Good ω ∧ M ≤ ((K ω).card : ℝ)) ≤
      C_pair * W_tot ^ s := by
    calc _ ≤ ∑ f : Fin s ↪ F, C_pair * ∏ i : Fin s, w (f i) :=
              le_trans (le_trans hMarkov hMomConv) (Finset.sum_le_sum fun f _ => hTupleBound f)
      _ = C_pair * ∑ f : Fin s ↪ F, ∏ i : Fin s, w (f i) := (Finset.mul_sum _ _ _).symm
      _ ≤ C_pair * (∑ f : F, w f) ^ s := mul_le_mul_of_nonneg_left hSumEmbLe hC0
      _ ≤ C_pair * W_tot ^ s :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg fun f _ => hw0 f) hWeightSum s) hC0
  rw [div_pow, ← mul_div_assoc]
  exact (le_div_iff₀ (pow_pos hMsPos s)).mpr (by linarith)

/-! ### 4. Concrete `I_ext` Component Rules & Deterministic Sharp-Overlap Implication -/

/-- Exact super-polynomial moment order `s_ext(n) := ⌈(ln n)²⌉ + 1`. -/
noncomputable def extMomentOrder (n : ℕ) : ℕ :=
  Nat.ceil ((Real.log (n : ℝ)) ^ 2) + 1

/-- **Concrete `I_ext` Component 1 (`ruleExtHighSlopeLineOpen`)**:
    Tracks `|openSet ∩ primLinePts u v ∩ cellPts c|` for EVERY high-slope pair `u ≠ v`
    (`RB2 < rInfVec(primVec(v - u))`) and EVERY active cell `c ∈ A_cur k`, with ZERO `\hat q_{Band2}^{-1}`
    slack: fails iff `|openSet ∩ primLinePts u v ∩ cellPts c| > 16 * ((primLinePts u v ∩ cellPts c).card * concreteQSlHat k c + extMomentOrder n)`! -/
noncomputable def ruleExtHighSlopeLineOpen {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))) :=
  fun k pref =>
    k.1 < Nat.floor (certMass * (n : ℝ)) ∧
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := pref (Fin.last k.1)
    ∃ u v : Fin n × Fin n, u ≠ v ∧
      RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) ∧
      ∃ c ∈ spec.A_cur k.1,
        16 * ((((primLinePts u v ∩ spec.cellPts c).card : ℝ) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c) +
          (extMomentOrder n : ℝ)) <
        ((st.openSet ∩ primLinePts u v ∩ spec.cellPts c).card : ℝ)

/-- **Concrete `I_ext` Component 2 (`ruleExtFourCycle`)**:
    Bounds ALL off-line 4-cycle midpoints (Band-2 AND Band-3 combined) for every pair `u ≠ v`:
    fails iff `n^{0.021 * certEps0} < |allFourCycleMidpoints R0 st.placed st.openSet u v|`! -/
noncomputable def ruleExtFourCycle {n : ℕ} (R0 : ℕ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))) :=
  fun k pref =>
    let st := pref (Fin.last k.1)
    ∃ u v : Fin n × Fin n, u ≠ v ∧
      ((n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)) <
        ((allFourCycleMidpoints R0 st.placed st.openSet u v).card : ℝ)

/-- Exact 3-star midpoint set for `(u, v, x)` at height cutoff `RB2` (with non-degenerate witnesses). -/
noncomputable def threeStarMidpoints {n : ℕ} (RB2 : ℕ)
    (S V : Finset (Fin n × Fin n)) (u v x : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  V.filter fun w =>
    ¬ Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w) ∧ w ≠ x ∧
    (RB2 : ℝ) < rPair (Process.toZ x) (Process.toZ w) ∧
    (∃ p₁ ∈ S, p₁ ≠ u ∧ Collinear (Process.toZ p₁) (Process.toZ w) (Process.toZ u)) ∧
    (∃ p₂ ∈ S, p₂ ≠ v ∧ Collinear (Process.toZ p₂) (Process.toZ w) (Process.toZ v)) ∧
    (∃ p₃ ∈ S, p₃ ≠ x ∧ Collinear (Process.toZ p₃) (Process.toZ w) (Process.toZ x))

/-- **Concrete `I_ext` Component 3 (`ruleExtThreeStar`)**:
    Bounds 3-star midpoints for every triple `(u, v, x)` (`|threeStarMidpoints| ≤ n^{0.021 * certEps0}`). -/
noncomputable def ruleExtThreeStar {n : ℕ} (R0 RB2 : ℕ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))) :=
  fun k pref =>
    let st := pref (Fin.last k.1)
    ∃ u v x : Fin n × Fin n,
      ((n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)) <
        ((threeStarMidpoints RB2 st.placed st.openSet u v x).card : ℝ)

/-- Elementary lattice bound on the total size of `primLinePts u v` whenever `RB2 < rInf(v - u)`:
    `|(primLinePts u v).card| ≤ 2 * n / RB2 + 1`! -/
theorem card_primLinePts_le_of_rInf_gt {n RB2 : ℕ} (hRB2 : 0 < RB2)
    {u v : Fin n × Fin n} (huv : u ≠ v)
    (hGt : RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)))) :
    ((primLinePts u v).card : ℝ) ≤ 2 * (n : ℝ) / (RB2 : ℝ) + 1 := by
  have huvVec : ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)) ≠ (0, 0) := by
    intro h0; apply huv
    have h1 : (v.1 : ℤ) = (u.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
    have h2 : (v.2 : ℤ) = (u.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
    exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
  let e := primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))
  have hePrim : IsPrimitiveVec e := isPrimitiveVec_primVec huvVec
  have hSub : primLinePts u v ⊆ insert u ((Finset.univ : Finset (Fin n × Fin n)).filter fun w =>
      w ≠ u ∧ det2 e ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ)) = 0) := by
    intro w hw
    by_cases hwu : w = u
    · exact hwu.symm ▸ Finset.mem_insert_self u _
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu, ?_⟩)
      have hDet := (collinear_iff_det2_eq_zero _ _ _).mp (Finset.mem_filter.mp hw).2
      unfold Process.toZ at hDet; dsimp only at hDet
      rw [← mul_primVec_eq ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)), det2_smul_left] at hDet
      have hg : ((gcdVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)) : ℕ) : ℤ) ≠ 0 := by
        exact_mod_cast (gcdVec_pos_of_ne_zero huvVec).ne'
      exact (mul_eq_zero.mp hDet).resolve_left hg
  have hCardNat : (primLinePts u v).card ≤
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun w =>
        w ≠ u ∧ det2 e ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ)) = 0).card + 1 :=
    le_trans (Finset.card_le_card hSub) (Finset.card_insert_le _ _)
  have hOff : (((Finset.univ : Finset (Fin n × Fin n)).filter fun w =>
      w ≠ u ∧ det2 e ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ)) = 0).card : ℝ) ≤
      2 * (n : ℝ) / (rInfVec e : ℝ) :=
    card_offcenter_primitive_line_le u e hePrim (lt_trans hRB2 hGt)
  have hDiv : (2 * (n : ℝ)) / (rInfVec e : ℝ) ≤ 2 * (n : ℝ) / (RB2 : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hRB2) (Nat.cast_le.mpr hGt.le)
  have hCast : ((primLinePts u v).card : ℝ) ≤
      (((Finset.univ : Finset (Fin n × Fin n)).filter fun w =>
        w ≠ u ∧ det2 e ((w.1 : ℤ) - (u.1 : ℤ), (w.2 : ℤ) - (u.2 : ℤ)) = 0).card : ℝ) + 1 := by
    exact_mod_cast hCardNat
  linarith

/-- **DETERMINISTIC SHARP COLLINEAR HIT-PROBABILITY BOUND (`not_ruleExtHighSlopeLineOpen_implies_colHit_le`)**:
    Whenever `¬ ruleGloCore` AND `¬ ruleExtHighSlopeLineOpen` hold at step `k < N`, and every active cell
    has `|cellPts c| * ∏ β_d ≥ c_cell * n²` and `concreteQRef k c ≥ Q_min > 0`, EVERY high-slope line
    `primLinePts u v` (`RB2 < rInfVec(primVec(v - u))`) obeys the sharp `O(1 / (n * RB2) + ln² n / Q_min)`
    bound — **ZERO `\hat q_{Band2}^{-1}` BLOWUP, ZERO `n^{0.999}` BLOWUP**! -/
theorem not_ruleExtHighSlopeLineOpen_implies_colHit_le
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (hRB2 : 0 < RB2) (C0 uMax eta1 : ℝ)
    {c_cell Q_min : ℝ} (hcCellPos : 0 < c_cell) (hQPos : 0 < Q_min)
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (hkN : k.1 < Nat.floor (certMass * (n : ℝ)))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hNotCore : ¬ ruleGloCore hn R0 M_dir RB2 C0 uMax eta1 k pref)
    (hNotLineExt : ¬ ruleExtHighSlopeLineOpen hn R0 M_dir RB2 C0 uMax eta1 k pref)
    (hCellBetaLo : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k.1,
      c_cell * ((n : ℝ) ^ 2) ≤
        ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) *
        ∏ d : PaperBand1DirIdx R0,
          band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            (certStageOfStep n) M_dir n k.1 d.1 (c.band1Band d))
    (hQRefLo : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k.1,
      Q_min ≤ concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c)
    {u v : Fin n × Fin n} (huv : u ≠ v)
    (hHighSlope : RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)))) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := pref (Fin.last k.1)
    realHitProb (spec.A_cur k.1) (spec.pCell k.1) (fun c => st.openSet ∩ spec.cellPts c)
        (st.openSet ∩ primLinePts u v) ≤
      (64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) +
      (64 / 3) * (extMomentOrder n : ℝ) / Q_min := by
  intro spec st
  have hNotMacro : ¬ ruleGloMacroOpenTrack hn R0 M_dir RB2 C0 uMax eta1 k pref :=
    fun h => hNotCore (Or.inl h)
  have hTolQ : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  unfold realHitProb
  have hTerm : ∀ c ∈ spec.A_cur k.1,
      (if (st.openSet ∩ spec.cellPts c).card = 0 then (0 : ℝ)
       else spec.pCell k.1 c *
         ((((st.openSet ∩ primLinePts u v) ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) /
          ((st.openSet ∩ spec.cellPts c).card : ℝ))) ≤
      spec.pCell k.1 c *
        ((64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) +
         (64 / 3) * (extMomentOrder n : ℝ) / Q_min) := by
    intro c hc
    have hQGe := hQRefLo c hc
    have hMacro : |((st.openSet ∩ spec.cellPts c).card : ℝ) -
        concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c| ≤
        certGloCoreRelTol * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c := by
      by_contra hGt; push Not at hGt; exact hNotMacro ⟨hkN, c, hc, hGt⟩
    have hLineLe : ((st.openSet ∩ primLinePts u v ∩ spec.cellPts c).card : ℝ) ≤
        16 * ((((primLinePts u v ∩ spec.cellPts c).card : ℝ) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c) +
          (extMomentOrder n : ℝ)) := by
      by_contra hGt; push Not at hGt
      exact hNotLineExt ⟨hkN, u, v, huv, hHighSlope, c, hc, hGt⟩
    have hQRefEq : concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c =
        (((paperRefinedCellPts hn R0 M_dir c).card : ℝ) *
          ∏ d : PaperBand1DirIdx R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k.1 d.1 (c.band1Band d)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c := by
      unfold concreteQRef concreteQRefGen concreteQHatGen; ring
    have hCB := hCellBetaLo c hc
    have hQSlPos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c := Real.exp_pos _
    have hCardLine : ((primLinePts u v ∩ spec.cellPts c).card : ℝ) ≤ 2 * (n : ℝ) / (RB2 : ℝ) + 1 :=
      le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left))
        (card_primLinePts_le_of_rInf_gt hRB2 huv hHighSlope)
    have hInterEq : (st.openSet ∩ primLinePts u v) ∩ (st.openSet ∩ spec.cellPts c) =
        st.openSet ∩ primLinePts u v ∩ spec.cellPts c := by
      ext w; simp only [Finset.mem_inter]; tauto
    rw [hInterEq]
    generalize concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c = qRef at hQGe hMacro hQRefEq
    generalize concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c = qSl at hLineLe hQRefEq hQSlPos
    generalize ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) *
        ∏ d : PaperBand1DirIdx R0,
          band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            (certStageOfStep n) M_dir n k.1 d.1 (c.band1Band d) = cb at hQRefEq hCB
    have hQRefPos : 0 < qRef := lt_of_lt_of_le hQPos hQGe
    have hOpenGe : (3 / 4 : ℝ) * qRef ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ) := by
      have h1 := (abs_le.mp hMacro).1
      nlinarith
    have hOpenPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c).card : ℝ) := by linarith
    have hOpenNE : (st.openSet ∩ spec.cellPts c).card ≠ 0 := by
      intro h0; rw [h0, Nat.cast_zero] at hOpenPos; linarith
    rw [ite_eq_right_iff.mpr fun h => absurd h hOpenNE]
    refine mul_le_mul_of_nonneg_left ?_ (spec.hp0 k.1 c hc)
    have hDiv1 : ((st.openSet ∩ primLinePts u v ∩ spec.cellPts c).card : ℝ) /
          ((st.openSet ∩ spec.cellPts c).card : ℝ) ≤
        (16 * ((2 * (n : ℝ) / (RB2 : ℝ) + 1) * qSl + (extMomentOrder n : ℝ))) / ((3 / 4 : ℝ) * qRef) := by
      have hNumLe : ((st.openSet ∩ primLinePts u v ∩ spec.cellPts c).card : ℝ) ≤
          16 * ((2 * (n : ℝ) / (RB2 : ℝ) + 1) * qSl + (extMomentOrder n : ℝ)) :=
        le_trans hLineLe (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hCardLine hQSlPos.le) le_rfl) (by norm_num))
      exact le_trans (div_le_div_of_nonneg_right hNumLe hOpenPos.le)
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hOpenGe)
    have hSplit :
        (16 * ((2 * (n : ℝ) / (RB2 : ℝ) + 1) * qSl + (extMomentOrder n : ℝ))) / ((3 / 4 : ℝ) * qRef) =
        (64 / 3 : ℝ) * ((2 * (n : ℝ) / (RB2 : ℝ) + 1) / cb) +
        (64 / 3 : ℝ) * (extMomentOrder n : ℝ) / qRef := by
      have hcbPos : 0 < cb := lt_of_lt_of_le (by positivity) hCB
      rw [hQRefEq]
      field_simp [hcbPos.ne', hQSlPos.ne']
      ring
    rw [hSplit] at hDiv1
    have hPart1 : (64 / 3 : ℝ) * ((2 * (n : ℝ) / (RB2 : ℝ) + 1) / cb) ≤
        (64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) := by
      have h1 : (2 * (n : ℝ) / (RB2 : ℝ) + 1) / cb ≤ (2 * (n : ℝ) / (RB2 : ℝ) + 1) / (c_cell * ((n : ℝ) ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hCB
      have h2 : (64 / 3 : ℝ) * ((2 * (n : ℝ) / (RB2 : ℝ) + 1) / (c_cell * ((n : ℝ) ^ 2))) =
          (64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) := by
        field_simp [hcCellPos.ne', hnPos.ne', hRB2Pos.ne']
      linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 64 / 3)]
    have hPart2 : (64 / 3 : ℝ) * (extMomentOrder n : ℝ) / qRef ≤
        (64 / 3 : ℝ) * (extMomentOrder n : ℝ) / Q_min :=
      div_le_div_of_nonneg_left (by positivity) hQPos hQGe
    linarith
  calc _ ≤ ∑ c ∈ spec.A_cur k.1, spec.pCell k.1 c *
            ((64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) +
             (64 / 3) * (extMomentOrder n : ℝ) / Q_min) := Finset.sum_le_sum hTerm
    _ = (∑ c ∈ spec.A_cur k.1, spec.pCell k.1 c) *
          ((64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) +
           (64 / 3) * (extMomentOrder n : ℝ) / Q_min) := (Finset.sum_mul _ _ _).symm
    _ = _ := by rw [spec.hpSum k.1, one_mul]

/-- **DETERMINISTIC SHARP PAIR-OVERLAP COST CONVERGES TO ZERO (`k * pairPerStep → 0`)**:
    For ANY `η₁ > 0` (`RB2 = ⌊n^{η₁}⌋`), `c_cell > 0`, `c_qRef > 0`, and constant `m_tot`,
    `k * (s_ext(n) * m_tot)² * (p_col_max(n) + (2 + n^{0.021 ε₀}) / Q_min(n)) ≤ 1` for all large `n`,
    proving **`C_pair ≤ Real.exp 2` = `O(1)`**! -/
theorem exists_N_sharp_pairOverlap_le_one {eta1 c_cell c_qRef : ℝ}
    (hEta : 0 < eta1) (hcCell : 0 < c_cell) (hcQ : 0 < c_qRef) (m_tot : ℕ) :
    ∃ N_pair : ℕ, 3 ≤ N_pair ∧ ∀ n ≥ N_pair,
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ eta1)
      let Q_min : ℝ := c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
      let p_col_max : ℝ :=
        (64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) +
        (64 / 3) * (extMomentOrder n : ℝ) / Q_min
      let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
      0 < RB2 ∧
      ((Nat.floor (certMass * (n : ℝ)) : ℝ) *
        ((((extMomentOrder n * m_tot : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ 1 := by
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  -- Dominant decaying exponent `δ := min eta1 ((93 / 100) * certEps0) > 0`;
  -- use `Real.log n ≤ (12 / δ) * n^{δ / 12}` so `s_ext(n) ≤ C_s * n^{δ / 6}` and `s^3 ≤ C_s^3 * n^{δ / 2}`,
  -- leaving a strict `n^{-δ / 2}` decay across every single term!
  let δ : ℝ := min eta1 ((93 / 100 : ℝ) * certEps0)
  have hδPos : 0 < δ := lt_min hEta (by positivity)
  have hδEta : δ ≤ eta1 := min_le_left _ _
  have hδEps : δ ≤ (93 / 100 : ℝ) * certEps0 := min_le_right _ _
  have hδLe1 : δ ≤ 1 := le_trans hδEps (by unfold certEps0; norm_num)
  let C_s : ℝ := (12 / δ) ^ 2 + 2
  have hCsPos : 0 < C_s := by dsimp only [C_s]; positivity
  let A_const : ℝ :=
    certMass * (((m_tot : ℝ) ^ 2) * (C_s ^ 2)) *
      ((64 / (3 * c_cell)) * 5 + (64 / 3) * (C_s / c_qRef) + 3 / c_qRef)
  have hA0 : 0 ≤ A_const := by dsimp only [A_const]; unfold certMass; positivity
  let N_rb : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / eta1)) + 1
  let N_pow : ℕ := Nat.ceil ((A_const + 1) ^ (2 / δ)) + 1
  refine ⟨max 3 (max N_rb N_pow), le_max_left _ _, fun n hnGe => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hnGe
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hEtaPow2 : (2 : ℝ) ≤ (n : ℝ) ^ eta1 := by
    have hBase : (2 : ℝ) ^ (1 / eta1) ≤ (n : ℝ) := by
      have h1 : Nat.ceil ((2 : ℝ) ^ (1 / eta1)) ≤ n := by
        have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)
        dsimp only [N_rb] at this; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / eta1)) ^ eta1 := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hEta.ne', Real.rpow_one]
      _ ≤ (n : ℝ) ^ eta1 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hBase hEta.le
  let RB2 : ℕ := Nat.floor ((n : ℝ) ^ eta1)
  have hRB2Pos : 0 < RB2 := Nat.floor_pos.mpr (by linarith)
  have hRB2GeHalf : (1 / 2 : ℝ) * ((n : ℝ) ^ eta1) ≤ (RB2 : ℝ) := by
    have hFl := (Nat.sub_one_lt_floor ((n : ℝ) ^ eta1)).le
    linarith
  have hRB2PosR : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2Pos
  refine ⟨hRB2Pos, ?_⟩
  have hLogPow : Real.log (n : ℝ) ≤ (12 / δ) * ((n : ℝ) ^ (δ / 12)) := by
    have h1 : Real.log ((n : ℝ) ^ (δ / 12)) ≤ (n : ℝ) ^ (δ / 12) :=
      le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnPos _)) (by linarith)
    rw [Real.log_rpow hnPos] at h1
    have hMul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 12 / δ)
    have hSimp : (12 / δ) * ((δ / 12) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
      field_simp [hδPos.ne']
    linarith
  have hSLe : (extMomentOrder n : ℝ) ≤ C_s * ((n : ℝ) ^ (δ / 6)) := by
    unfold extMomentOrder
    have hLogPos : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hSq : (Real.log (n : ℝ)) ^ 2 ≤ ((12 / δ) ^ 2) * ((n : ℝ) ^ (δ / 6)) := by
      have h1 : (Real.log (n : ℝ)) ^ 2 ≤ ((12 / δ) * ((n : ℝ) ^ (δ / 12))) ^ 2 :=
        pow_le_pow_left₀ hLogPos hLogPow 2
      have h2 : ((n : ℝ) ^ (δ / 12)) ^ 2 = (n : ℝ) ^ (δ / 6) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (δ / 12)) 2, ← Real.rpow_mul hnPos.le]; congr 1; ring
      rw [mul_pow, h2] at h1; exact h1
    have hCeil : (Nat.ceil ((Real.log (n : ℝ)) ^ 2) : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (sq_nonneg _)).le
    have hNGe1 : (1 : ℝ) ≤ (n : ℝ) ^ (δ / 6) := Real.one_le_rpow hn1 (by positivity)
    dsimp only [C_s]; push_cast; nlinarith
  -- Bound each piece of `n * (p_col_max + (2 + M_4cyc)/Q_min)` by `(... ) * n^{-5δ/6}`!
  have hTerm1 : (n : ℝ) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) ≤ 5 * ((n : ℝ) ^ (-δ)) := by
    have hInvRB2 : 2 / (RB2 : ℝ) ≤ 4 * ((n : ℝ) ^ (-eta1)) := by
      have h1 : 2 / (RB2 : ℝ) ≤ 2 / ((1 / 2 : ℝ) * ((n : ℝ) ^ eta1)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hRB2GeHalf
      have h2 : 2 / ((1 / 2 : ℝ) * ((n : ℝ) ^ eta1)) = 4 * ((n : ℝ) ^ (-eta1)) := by
        rw [Real.rpow_neg hnPos.le]; field_simp [(Real.rpow_pos_of_pos hnPos eta1).ne']; ring
      linarith
    have hEtaNeg : (n : ℝ) ^ (-eta1) ≤ (n : ℝ) ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hOneN : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-δ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hSimp : (n : ℝ) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) =
        2 / (RB2 : ℝ) + 1 / (n : ℝ) := by field_simp [hnPos.ne', hRB2PosR.ne']
    rw [hSimp]; linarith
  have hTerm2 : (n : ℝ) * ((extMomentOrder n : ℝ) / (c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) ≤
      (C_s / c_qRef) * ((n : ℝ) ^ (-(5 / 6 : ℝ) * δ)) := by
    have hQPos : 0 < c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSLe hQPos.le) hnPos.le
    have hSimp : (n : ℝ) * (C_s * ((n : ℝ) ^ (δ / 6)) / (c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) =
        (C_s / c_qRef) * ((n : ℝ) ^ (δ / 6 - (96 / 100 : ℝ) * certEps0)) := by
      have hExp : (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) = (n : ℝ) * ((n : ℝ) ^ ((96 / 100 : ℝ) * certEps0)) := by
        rw [Real.rpow_add hnPos, Real.rpow_one]
      rw [hExp, Real.rpow_sub hnPos]
      field_simp [hnPos.ne', hcQ.ne', (Real.rpow_pos_of_pos hnPos ((96 / 100 : ℝ) * certEps0)).ne']
    have hMono : (n : ℝ) ^ (δ / 6 - (96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) ^ (-(5 / 6 : ℝ) * δ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    rw [hSimp] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hMono (by positivity))
  have hTerm3 : (n : ℝ) * ((2 + (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)) /
        (c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) ≤
      (3 / c_qRef) * ((n : ℝ) ^ (-δ)) := by
    have hQPos : 0 < c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := by positivity
    have hM4Ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) := Real.one_le_rpow hn1 (by positivity)
    have hNum : 2 + (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) ≤ 3 * ((n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hNum hQPos.le) hnPos.le
    have hSimp : (n : ℝ) * (3 * ((n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)) /
          (c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) =
        (3 / c_qRef) * ((n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0 - (96 / 100 : ℝ) * certEps0)) := by
      have hExp : (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) = (n : ℝ) * ((n : ℝ) ^ ((96 / 100 : ℝ) * certEps0)) := by
        rw [Real.rpow_add hnPos, Real.rpow_one]
      rw [hExp, Real.rpow_sub hnPos]
      field_simp [hnPos.ne', hcQ.ne', (Real.rpow_pos_of_pos hnPos ((96 / 100 : ℝ) * certEps0)).ne']
    have hMono : (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0 - (96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    rw [hSimp] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hMono (by positivity))
  have hNegMono : (n : ℝ) ^ (-δ) ≤ (n : ℝ) ^ (-(5 / 6 : ℝ) * δ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hInner : (n : ℝ) * (((64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) +
        (64 / 3) * (extMomentOrder n : ℝ) / (c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) +
        (2 + (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)) / (c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) ≤
      ((64 / (3 * c_cell)) * 5 + (64 / 3) * (C_s / c_qRef) + 3 / c_qRef) * ((n : ℝ) ^ (-(5 / 6 : ℝ) * δ)) := by
    have hT1 : (n : ℝ) * ((64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2))) ≤
        (64 / (3 * c_cell)) * 5 * ((n : ℝ) ^ (-(5 / 6 : ℝ) * δ)) := by
      have h1 := mul_le_mul_of_nonneg_left (le_trans hTerm1 (mul_le_mul_of_nonneg_left hNegMono (by norm_num)))
        (by positivity : (0 : ℝ) ≤ 64 / (3 * c_cell))
      linarith
    have hT2 : (n : ℝ) * ((64 / 3) * (extMomentOrder n : ℝ) / (c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) ≤
        (64 / 3) * (C_s / c_qRef) * ((n : ℝ) ^ (-(5 / 6 : ℝ) * δ)) := by
      have h1 := mul_le_mul_of_nonneg_left hTerm2 (by norm_num : (0 : ℝ) ≤ 64 / 3)
      have hEq : (n : ℝ) * ((64 / 3) * (extMomentOrder n : ℝ) / (c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) =
          (64 / 3) * ((n : ℝ) * ((extMomentOrder n : ℝ) / (c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))))) := by ring
      linarith
    have hT3 : (n : ℝ) * ((2 + (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)) /
          (c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) ≤
        (3 / c_qRef) * ((n : ℝ) ^ (-(5 / 6 : ℝ) * δ)) :=
      le_trans hTerm3 (mul_le_mul_of_nonneg_left hNegMono (by positivity))
    linarith
  have hFlLe : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ certMass * (n : ℝ) :=
    Nat.floor_le (by unfold certMass; positivity)
  have hSM2 : (((extMomentOrder n * m_tot : ℕ) : ℝ) ^ 2) ≤ ((m_tot : ℝ) ^ 2 * C_s ^ 2) * ((n : ℝ) ^ (δ / 3)) := by
    rw [Nat.cast_mul, mul_pow]
    have hSqS : ((extMomentOrder n : ℝ) ^ 2) ≤ C_s ^ 2 * ((n : ℝ) ^ (δ / 3)) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hSLe 2
      have h2 : ((n : ℝ) ^ (δ / 6)) ^ 2 = (n : ℝ) ^ (δ / 3) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (δ / 6)) 2, ← Real.rpow_mul hnPos.le]; congr 1; ring
      rw [mul_pow, h2] at h1; exact h1
    have hMul := mul_le_mul_of_nonneg_right hSqS (sq_nonneg (m_tot : ℝ))
    linarith
  have hPowBig : A_const ≤ (n : ℝ) ^ (δ / 2) := by
    have hBase : (A_const + 1) ^ (2 / δ) ≤ (n : ℝ) := by
      have h1 : Nat.ceil ((A_const + 1) ^ (2 / δ)) ≤ n := by
        have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)
        dsimp only [N_pow] at this; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    calc A_const ≤ A_const + 1 := by linarith
      _ = ((A_const + 1) ^ (2 / δ)) ^ (δ / 2) := by
            rw [← Real.rpow_mul (by linarith), show (2 / δ) * (δ / 2) = 1 by field_simp [hδPos.ne'], Real.rpow_one]
      _ ≤ (n : ℝ) ^ (δ / 2) := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hBase (by positivity)
  have hMain : (Nat.floor (certMass * (n : ℝ)) : ℝ) *
        ((((extMomentOrder n * m_tot : ℕ) : ℝ) ^ 2) *
          (((64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) +
            (64 / 3) * (extMomentOrder n : ℝ) / (c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) +
           (2 + (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)) / (c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))))) ≤
      A_const * ((n : ℝ) ^ (-(δ / 2))) := by
    let tailE : ℝ :=
      ((64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) +
        (64 / 3) * (extMomentOrder n : ℝ) / (c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) +
       (2 + (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)) / (c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))
    have hNN : 0 ≤ tailE := by dsimp only [tailE]; positivity
    change (Nat.floor (certMass * (n : ℝ)) : ℝ) * ((((extMomentOrder n * m_tot : ℕ) : ℝ) ^ 2) * tailE) ≤ _
    calc (Nat.floor (certMass * (n : ℝ)) : ℝ) * ((((extMomentOrder n * m_tot : ℕ) : ℝ) ^ 2) * tailE)
        ≤ (certMass * (n : ℝ)) * ((((extMomentOrder n * m_tot : ℕ) : ℝ) ^ 2) * tailE) :=
            mul_le_mul_of_nonneg_right hFlLe (mul_nonneg (sq_nonneg _) hNN)
      _ = certMass * ((((extMomentOrder n * m_tot : ℕ) : ℝ) ^ 2) * ((n : ℝ) * tailE)) := by ring
      _ ≤ certMass * ((((m_tot : ℝ) ^ 2 * C_s ^ 2) * ((n : ℝ) ^ (δ / 3))) *
            (((64 / (3 * c_cell)) * 5 + (64 / 3) * (C_s / c_qRef) + 3 / c_qRef) * ((n : ℝ) ^ (-(5 / 6 : ℝ) * δ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by unfold certMass; positivity)
            exact mul_le_mul hSM2 hInner (mul_nonneg hnPos.le hNN) (by positivity)
      _ = A_const * (((n : ℝ) ^ (δ / 3)) * ((n : ℝ) ^ (-(5 / 6 : ℝ) * δ))) := by dsimp only [A_const]; ring
      _ = A_const * ((n : ℝ) ^ (-(δ / 2))) := by
            congr 1; rw [← Real.rpow_add hnPos]; congr 1; ring
  calc _ ≤ A_const * ((n : ℝ) ^ (-(δ / 2))) := hMain
    _ ≤ ((n : ℝ) ^ (δ / 2)) * ((n : ℝ) ^ (-(δ / 2))) :=
        mul_le_mul_of_nonneg_right hPowBig (Real.rpow_nonneg hnPos.le _)
    _ = 1 := by rw [← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero]

/-- **DISCHARGED FIRST-FAILURE TAIL FOR `ruleExtHighSlopeLineOpen` (`O(n⁶ * 4^{-⌈ln² n⌉})`)**:
    On `concretePaperSpecFull`, bounds `ℙ(ruleExtHighSlopeLineOpen fires first at ≤ I)` by
    `C_pair * (N + 1) * n⁴ * |paperRefinedCellFinset| * (1 / 4)^{extMomentOrder n}` (which decays
    super-polynomially faster than ANY power of `n`!), using ZERO `\hat q_{Band2}^{-1}` slack! -/
theorem concretePaperSpecFull_highSlopeLine_open_firstFailure_tail
    {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) (hR0RB2 : R0 ≤ RB2) (hRB2 : 0 < RB2)
    (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {Q_min p_col_max M_4cyc E_b3 : ℝ}
    (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max) (hM40 : 0 ≤ M_4cyc)
    (hEB3 : 0 ≤ E_b3) (hExpEB3 : Real.exp E_b3 ≤ 3)
    (hGoodAll : ∀ (k : ℕ) (hk : k < Nat.floor (certMass * (n : ℝ))),
      ∀ ω, k < prefixStop rStop ω →
        let hn : 0 < n := by omega
        let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
        let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
        st.aborted = false ∧
        (∀ c ∈ spec.A_cur k, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
        0 ≤ spec.hLowMax k ∧
        (∀ v, 0 ≤ spec.pSub k v ∧ spec.hLowMax k + spec.pSub k v ≤ 1) ∧
        (∀ u v : Fin n × Fin n, u ≠ v →
          RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
          realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
            (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
        (∀ u v : Fin n × Fin n, u ≠ v → u ∈ st.openSet → v ∈ st.openSet →
          ((allFourCycleMidpoints R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc))
    -- Cumulative lower tracking of `band3DelProb + pSubLive + hLowLive` against `concreteAlphaTotGen`:
    (hHazTrack : ∀ (k : ℕ) (hk : k < Nat.floor (certMass * (n : ℝ)))
        (c : PaperRefinedCell R0), c ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k →
      ∃ h_lo : ℕ → (Fin n × Fin n) → ℝ,
        (∀ (j : ℕ) (hj : j < k) (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
          j < prefixStop rStop ω →
          let hn : 0 < n := by omega
          let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
          let st := ω ⟨j, Nat.lt_succ_of_le (lt_trans hj hk).le⟩
          ∀ v ∈ paperRefinedCellPts hn R0 M_dir c, v ∈ st.openSet →
            h_lo j v ≤ hLowLive spec j v + band3DelProb spec j st v + pSubLive spec j v) ∧
        (∀ v ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c,
          Real.exp (-(∑ j ∈ Finset.range k, h_lo j v)) ≤
            Real.exp E_b3 *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c)) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let rL := ruleExtHighSlopeLineOpen hn R0 M_dir RB2 C0 uMax eta1
    let s := extMomentOrder n
    let pairPerStep : ℝ := ((s : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min)
    μ.probOf (fun ω => prefixStop rL ω ≤ N ∧ prefixStop rL ω ≤ prefixStop rStop ω) ≤
      ((N : ℝ) * ((n : ℝ) ^ 4) * ((paperRefinedCellFinset R0 M_dir).card : ℝ)) *
        (Real.exp ((N : ℝ) * pairPerStep) * ((1 / 4 : ℝ) ^ s)) := by
  intro hn N spec μ rL s pairPerStep
  have hPairNN : 0 ≤ pairPerStep := by dsimp only [pairPerStep]; positivity
  -- Union bound over `(k : Fin N, u : Fin n × Fin n, v : Fin n × Fin n, c : paperRefinedCellFinset R0 M_dir)`!
  let Idx := Fin N × (Fin n × Fin n) × (Fin n × Fin n) × {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir}
  have hCover : μ.probOf (fun ω => prefixStop rL ω ≤ N ∧ prefixStop rL ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => ∃ idx : Idx,
        let k := idx.1.1
        let u := idx.2.1
        let v := idx.2.2.1
        let c := idx.2.2.2.1
        u ≠ v ∧ RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) ∧
        c ∈ spec.A_cur k ∧
        k ≤ prefixStop rStop ω ∧
        16 * ((((primLinePts u v ∩ spec.cellPts c).card : ℝ) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) + (s : ℝ)) ≤
          (((primLinePts u v ∩ spec.cellPts c) ∩ (ω ⟨k, Nat.lt_succ_of_le idx.1.2.le⟩).openSet).card : ℝ)) := by
    refine μ.probOf_mono ?_
    rintro ω ⟨hLN, hLLe⟩
    have hEx := (firstFailure_le_iff (fun j => rL j (pathPrefix ω j))
      ⟨prefixStop rL ω, Nat.lt_succ_of_le hLN⟩).mp le_rfl
    rcases hEx with ⟨j, hjLeFin, hjN, u, v, huv, hHS, c, hcAct, hGt⟩
    have hjLe : j.1 ≤ prefixStop rL ω := Fin.le_iff_val_le_val.mp hjLeFin
    have hPt : pathPrefix ω j (Fin.last j.1) = ω j := by unfold pathPrefix; congr 1
    rw [hPt] at hGt
    have hcFin : c ∈ paperRefinedCellFinset R0 M_dir :=
      (paperRefinedCell_active_properties hjN hcAct).1
    have hFinEq : (⟨j.1, Nat.lt_succ_of_le hjN.le⟩ : Fin (N + 1)) = j := Fin.ext rfl
    have hInterEq : (primLinePts u v ∩ spec.cellPts c) ∩ (ω j).openSet =
        (ω j).openSet ∩ primLinePts u v ∩ spec.cellPts c := by
      ext w; simp only [Finset.mem_inter]; tauto
    refine ⟨(⟨j.1, hjN⟩, u, v, ⟨c, hcFin⟩), huv, hHS, hcAct, le_trans hjLe hLLe, ?_⟩
    rw [hFinEq, hInterEq]
    exact hGt.le
  have hEach : ∀ idx : Idx,
      μ.probOf (fun ω =>
        let k := idx.1.1
        let u := idx.2.1
        let v := idx.2.2.1
        let c := idx.2.2.2.1
        u ≠ v ∧ RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) ∧
        c ∈ spec.A_cur k ∧
        k ≤ prefixStop rStop ω ∧
        16 * ((((primLinePts u v ∩ spec.cellPts c).card : ℝ) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) + (s : ℝ)) ≤
          (((primLinePts u v ∩ spec.cellPts c) ∩ (ω ⟨k, Nat.lt_succ_of_le idx.1.2.le⟩).openSet).card : ℝ)) ≤
      Real.exp ((N : ℝ) * pairPerStep) * ((1 / 4 : ℝ) ^ s) := by
    intro ⟨⟨k, hkN⟩, u, v, ⟨c, hcFin⟩⟩
    by_cases hCond : u ≠ v ∧ RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) ∧
        c ∈ spec.A_cur k
    · rcases hCond with ⟨huv, hHS, hcAct⟩
      obtain ⟨h_lo, hLoGood, hLoExp⟩ := hHazTrack k hkN c hcAct
      let W : Finset (Fin n × Fin n) := primLinePts u v ∩ spec.cellPts c
      let qSl : ℝ := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
      let W_tot : ℝ := 3 * ((W.card : ℝ) * qSl)
      let M : ℝ := 16 * ((W.card : ℝ) * qSl + (s : ℝ))
      have hWSub : W ⊆ primLinePts u v := Finset.inter_subset_left
      have hWeightSum : (∑ w ∈ W, Real.exp (-(∑ j ∈ Finset.range k, h_lo j w))) ≤ W_tot := by
        calc ∑ w ∈ W, Real.exp (-(∑ j ∈ Finset.range k, h_lo j w))
            ≤ ∑ _w ∈ W, (Real.exp E_b3 * qSl) :=
              Finset.sum_le_sum fun w hw => hLoExp w (Finset.mem_inter.mp hw).2
          _ = (W.card : ℝ) * (Real.exp E_b3 * qSl) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (W.card : ℝ) * (3 * qSl) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hExpEB3 (Real.exp_pos _).le) (Nat.cast_nonneg _)
          _ = W_tot := by dsimp only [W_tot]; ring
      have hsPos : (0 : ℝ) < (s : ℝ) := by dsimp only [s, extMomentOrder]; positivity
      have hMgt : (s : ℝ) < M := by
        dsimp only [M]
        have hWQ : 0 ≤ (W.card : ℝ) * qSl := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
        linarith
      have hPack := concretePaperSpecFull_highSlopeLine_open_packing_tail_sharp hn R0 M_dir RB2 hR0RB2
        C0 uMax eta1 rStop huv hHS W hWSub hkN.le h_lo hMgt hQPos hColNN hM40
        (fun j hj ω hI => by
          rcases hGoodAll j (lt_trans hj hkN) ω hI with ⟨hNA, hQGe, hLow0, hSubAll, hColAll, hM4All⟩
          exact ⟨hNA, hQGe, hLow0, fun w _ => hSubAll w,
            fun w hw hwO => hLoGood j hj ω hI w (Finset.mem_inter.mp hw).2 hwO,
            hColAll u v huv hHS,
            fun x _ y _ hxy hxO hyO => hM4All x y hxy hxO hyO⟩)
        hWeightSum
      have hRatioLe : W_tot / (M - (s : ℝ)) ≤ 1 / 4 := by
        dsimp only [W_tot, M]
        have hDenPos : 0 < 16 * ((W.card : ℝ) * qSl + (s : ℝ)) - (s : ℝ) := by
          have hWQ : 0 ≤ (W.card : ℝ) * qSl := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
          linarith
        rw [div_le_div_iff₀ hDenPos (by norm_num : (0 : ℝ) < 4)]
        have hWQ : 0 ≤ (W.card : ℝ) * qSl := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
        linarith
      have hDropCond : μ.probOf (fun ω =>
            u ≠ v ∧ RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) ∧
            c ∈ spec.A_cur k ∧ k ≤ prefixStop rStop ω ∧
            M ≤ ((W ∩ (ω ⟨k, Nat.lt_succ_of_le hkN.le⟩).openSet).card : ℝ)) ≤
          μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
            M ≤ ((W ∩ (ω ⟨k, Nat.lt_succ_of_le hkN.le⟩).openSet).card : ℝ)) :=
        μ.probOf_mono fun _ h => ⟨h.2.2.2.1, h.2.2.2.2⟩
      have hExpMono : Real.exp ((k : ℝ) * pairPerStep) ≤ Real.exp ((N : ℝ) * pairPerStep) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hkN.le) hPairNN)
      have hWtotNN : 0 ≤ W_tot := by
        dsimp only [W_tot]; exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      have hPowMono : (W_tot / (M - (s : ℝ))) ^ s ≤ (1 / 4 : ℝ) ^ s :=
        pow_le_pow_left₀ (div_nonneg hWtotNN (sub_pos.mpr hMgt).le) hRatioLe s
      exact le_trans (le_trans hDropCond hPack)
        (mul_le_mul hExpMono hPowMono (pow_nonneg (div_nonneg hWtotNN
          (sub_pos.mpr hMgt).le) s) (Real.exp_pos _).le)
    · have h0 : μ.probOf (fun ω =>
          u ≠ v ∧ RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) ∧
          c ∈ spec.A_cur k ∧ k ≤ prefixStop rStop ω ∧
          16 * ((((primLinePts u v ∩ spec.cellPts c).card : ℝ) *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) + (s : ℝ)) ≤
            (((primLinePts u v ∩ spec.cellPts c) ∩ (ω ⟨k, Nat.lt_succ_of_le hkN.le⟩).openSet).card : ℝ)) = 0 := by
        unfold FinProbSpace.probOf
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h
        · exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hCond
        · rfl
      rw [h0]; positivity
  have hCardIdx : (Fintype.card Idx : ℝ) = (N : ℝ) * ((n : ℝ) ^ 4) * ((paperRefinedCellFinset R0 M_dir).card : ℝ) := by
    dsimp only [Idx]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]
    ring
  calc _ ≤ ∑ idx : Idx, μ.probOf _ := le_trans hCover (μ.probOf_exists_univ_le _)
    _ ≤ ∑ _idx : Idx, (Real.exp ((N : ℝ) * pairPerStep) * ((1 / 4 : ℝ) ^ s)) :=
          Finset.sum_le_sum fun idx _ => hEach idx
    _ = (Fintype.card Idx : ℝ) * (Real.exp ((N : ℝ) * pairPerStep) * ((1 / 4 : ℝ) ^ s)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by rw [hCardIdx]

end NoThreeInLine.Closure

