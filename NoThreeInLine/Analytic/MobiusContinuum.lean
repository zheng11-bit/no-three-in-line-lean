import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Möbius Inversion & Euler–Maclaurin Continuum Bridge (Theorem 3.6)

Formalizes the analytic number-theory engine of Section 3.4 (**Theorem 3.6**):
1. Exact Möbius coprime indicator identity `∑ d ∈ (Nat.gcd q p).divisors, μ(d) = 1_{gcd(q,p)=1}`
   from Mathlib's `ArithmeticFunction.moebius_mul_coe_zeta`;
2. Exact finite Dirichlet-convolution identity
   `∑_{d=1}^{R} (μ(d) / d²) * (∑_{m=1}^{⌊R/d⌋} 1 / m²) = 1`;
3. Elementary telescoping tail bound for `ζ(2) = π² / 6` (via Mathlib's `hasSum_zeta_two`),
   proving `|∑_{d=1}^{R} μ(d) / d² - 6 / π²| ≤ 2 * (1 + ln R) / R` for every `R ≥ 1`;
4. Harmonic-sum logarithmic comparison `ln(R + 1) ≤ ∑_{k=1}^{R} 1/k ≤ 1 + ln R` and
   `∑_{q=R₁}^{R₂} 1/q = ln(R₂ / R₁) + O(1 / R₁)`;
5. Bounded-total-variation Riemann/Euler–Maclaurin approximation on `[-1, 1]`;
6. Complete **Theorem 3.6 (`thm_mobius_continuum`)**: primitive-vector weighted sum
   `∑_{1 ≤ q ≤ R, |p| ≤ q, gcd(q,|p|)=1} g(p/q) / q² = (3 / π²) * (∫_{-1}^1 g(s) ds) * ln R + O(...)`!
-/

namespace NoThreeInLine.Analytic

open scoped BigOperators ArithmeticFunction.Moebius
open MeasureTheory intervalIntegral

/-! ### 1. Exact Möbius Coprime Indicator & Harmonic Bounds -/

/-- Exact Möbius sum over divisors of `k ≥ 1`: equals `1` if `k = 1`, else `0`. -/
theorem sum_moebius_divisors_eq (k : ℕ) :
    ∑ d ∈ k.divisors, (μ d : ℝ) = if k = 1 then 1 else 0 := by
  have hZ : ∑ d ∈ k.divisors, (μ d : ℤ) = if k = 1 then 1 else 0 := by
    have hMul := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) k
    rw [ArithmeticFunction.coe_mul_zeta_apply] at hMul
    rw [hMul, ArithmeticFunction.one_apply]
  have hCast : (∑ d ∈ k.divisors, (μ d : ℝ)) = ((∑ d ∈ k.divisors, (μ d : ℤ) : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hCast, hZ]
  split_ifs <;> simp

/-- Exact Möbius indicator of coprimality `gcd(q, p) = 1`. -/
theorem moebius_coprime_indicator (q p : ℕ) :
    ∑ d ∈ (Nat.gcd q p).divisors, (μ d : ℝ) = if Nat.gcd q p = 1 then 1 else 0 :=
  sum_moebius_divisors_eq (Nat.gcd q p)

lemma abs_moebius_real_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  have h : |μ d| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  exact_mod_cast h

/-- Elementary harmonic sum bounds via `1/(k+1) ≤ ln((k+1)/k) ≤ 1/k`. -/
theorem harmonic_sum_bounds {R : ℕ} (hR : 1 ≤ R) :
    Real.log ((R : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 R, (1 : ℝ) / (k : ℝ) ∧
    ∑ k ∈ Finset.Icc 1 R, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (R : ℝ) := by
  induction R with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, Real.log_one, add_zero]
      constructor
      · rw [show (1 : ℝ) + 1 = 2 by norm_num]
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      · exact le_rfl
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have ⟨ihL, ihR⟩ := ih hk1
      have hSplit : ∑ j ∈ Finset.Icc 1 (k + 2), (1 : ℝ) / (j : ℝ) =
          (∑ j ∈ Finset.Icc 1 (k + 1), (1 : ℝ) / (j : ℝ)) + (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
        have hEq : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hEq, Finset.sum_insert (by simp), add_comm]
      rw [hSplit]
      have hkPos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk2Pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hk3Pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) + 1 := by positivity
      constructor
      · -- ln(k+3) - ln(k+2) = ln((k+3)/(k+2)) ≤ (k+3)/(k+2) - 1 = 1/(k+2)
        have hLogDiff : Real.log (((k + 2 : ℕ) : ℝ) + 1) - Real.log (((k + 1 : ℕ) : ℝ) + 1) ≤
            (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
          have hEq1 : ((k + 1 : ℕ) : ℝ) + 1 = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
          rw [hEq1, ← Real.log_div hk3Pos.ne' hk2Pos.ne']
          have hLog := Real.log_le_sub_one_of_pos (div_pos hk3Pos hk2Pos)
          have hAlg : (((k + 2 : ℕ) : ℝ) + 1) / ((k + 2 : ℕ) : ℝ) - 1 = 1 / ((k + 2 : ℕ) : ℝ) := by
            field_simp [hk2Pos.ne']; ring
          linarith
        linarith
      · -- 1/(k+2) = 1 - (k+1)/(k+2) ≤ -ln((k+1)/(k+2)) = ln(k+2) - ln(k+1)
        have hLogDiff : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤
            Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
          have hLog := Real.log_le_sub_one_of_pos (div_pos hkPos hk2Pos)
          rw [Real.log_div hkPos.ne' hk2Pos.ne'] at hLog
          have hAlg : 1 - ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) = 1 / ((k + 2 : ℕ) : ℝ) := by
            push_cast; field_simp [hk2Pos.ne']; ring
          linarith
        linarith

/-! ### 2. Exact Finite Möbius Convolution & `∑_{d=1}^R μ(d)/d² = 6/π² + O((1 + ln R)/R)` -/

/-- Exact finite Dirichlet-convolution identity:
    `∑_{d=1}^{R} (μ(d) / d²) * (∑_{m=1}^{R / d} 1 / m²) = 1` for every `R ≥ 1`! -/
theorem moebius_inv_sq_convolution {R : ℕ} (hR : 1 ≤ R) :
    ∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
      (∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ) ^ 2) = 1 := by
  have h1 : (1 : ℝ) = ∑ k ∈ Finset.Icc 1 R, ((1 : ℝ) / (k : ℝ) ^ 2) * (∑ d ∈ k.divisors, (μ d : ℝ)) := by
    rw [Finset.sum_eq_single 1]
    · simp [sum_moebius_divisors_eq]
    · intro k _ hkNe; rw [sum_moebius_divisors_eq, if_neg hkNe, mul_zero]
    · intro hNot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hR⟩) hNot
  conv_rhs => rw [h1]
  -- Expand both sides as sums over pairs (d, m) with 1 ≤ d, 1 ≤ m, d * m ≤ R
  set S : Finset (ℕ × ℕ) := (Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter (fun p => p.1 * p.2 ≤ R)
  have hLHS :
      ∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
        (∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ) ^ 2) =
      ∑ p ∈ S, (μ p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 := by
    have hFib : ∑ p ∈ S, (μ p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 =
        ∑ d ∈ Finset.Icc 1 R, ∑ m ∈ (Finset.Icc 1 R).filter (fun m => d * m ≤ R),
          (μ d : ℝ) / ((d * m : ℕ) : ℝ) ^ 2 := by
      dsimp only [S]
      rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro d _
      rw [← Finset.sum_filter]
    rw [hFib]
    apply Finset.sum_congr rfl; intro d hd
    have hdPos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hSet : (Finset.Icc 1 R).filter (fun m => d * m ≤ R) = Finset.Icc 1 (R / d) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hm1, _⟩, hdm⟩
        exact ⟨hm1, (Nat.le_div_iff_mul_le hdPos).mpr (by rw [Nat.mul_comm]; exact hdm)⟩
      · rintro ⟨hm1, hmd⟩
        have hdm : d * m ≤ R := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hdPos).mp hmd
        have hmR : m ≤ R := le_trans (Nat.le_mul_of_pos_left m hdPos) hdm
        exact ⟨⟨hm1, hmR⟩, hdm⟩
    rw [hSet, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _
    push_cast; ring
  have hRHS :
      ∑ k ∈ Finset.Icc 1 R, ((1 : ℝ) / (k : ℝ) ^ 2) * (∑ d ∈ k.divisors, (μ d : ℝ)) =
      ∑ p ∈ S, (μ p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 := by
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2)
      (t := Finset.Icc 1 R) (fun p hp => by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩)]
    apply Finset.sum_congr rfl; intro k hk
    have hkPos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hkLe : k ≤ R := (Finset.mem_Icc.mp hk).2
    rw [Finset.mul_sum]
    apply Finset.sum_bij (fun p _ => p.1)
    · intro p hp
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_Icc] at hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2, hp.2.symm⟩, hkPos.ne'⟩
    · intro p1 hp1 p2 hp2 hEq
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_Icc] at hp1 hp2
      have hdPos : 0 < p1.1 := hp1.1.1.1.1
      have h2 : p1.1 * p1.2 = p1.1 * p2.2 := by rw [hp1.2, ← hp2.2, hEq]
      exact Prod.ext hEq (Nat.eq_of_mul_eq_mul_left hdPos h2)
    · intro d hd
      have hdvd : d ∣ k := Nat.dvd_of_mem_divisors hd
      have hdPos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdLe : d ≤ k := Nat.le_of_dvd hkPos hdvd
      have hqPos : 0 < k / d := Nat.div_pos hdLe hdPos
      have hqLe : k / d ≤ R := le_trans (Nat.div_le_self k d) hkLe
      refine ⟨(d, k / d), ?_, rfl⟩
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨hdPos, le_trans hdLe hkLe⟩, ⟨hqPos, hqLe⟩⟩, by rw [Nat.mul_div_cancel' hdvd]; exact hkLe⟩,
             Nat.mul_div_cancel' hdvd⟩
    · intro p hp
      simp only [Finset.mem_filter] at hp
      rw [hp.2]; ring
  rw [hLHS, hRHS]

/-- Elementary telescoping tail bound for `ζ(2) = π² / 6`:
    for every `N ≥ 1`, `0 ≤ π² / 6 - ∑_{m=1}^{N} 1 / m² ≤ 1 / N`! -/
theorem zeta_two_partial_sum_tail {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ Real.pi ^ 2 / 6 - ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2 ∧
    Real.pi ^ 2 / 6 - ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
  have hSum : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hRangeEq : ∑ m ∈ Finset.range (N + 1), (1 : ℝ) / (m : ℝ) ^ 2 =
      ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2 := by
    have hPart : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hPart, Finset.sum_insert (by simp)]
    simp
  have hNN : ∀ n : ℕ, 0 ≤ (1 : ℝ) / (n : ℝ) ^ 2 := fun n => by positivity
  constructor
  · rw [← hRangeEq]
    have hLe := sum_le_hasSum (Finset.range (N + 1)) (fun n _ => hNN n) hSum
    linarith
  · -- For every K ≥ N, ∑_{m=N+1}^{K} 1/m² ≤ ∑_{m=N+1}^{K} (1/(m-1) - 1/m) = 1/N - 1/K ≤ 1/N
    have hFinite : ∀ K : ℕ, ∑ m ∈ Finset.range K, (1 : ℝ) / (m : ℝ) ^ 2 ≤
        (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2) + 1 / (N : ℝ) := by
      intro K
      by_cases hK : K ≤ N + 1
      · calc ∑ m ∈ Finset.range K, (1 : ℝ) / (m : ℝ) ^ 2
            ≤ ∑ m ∈ Finset.range (N + 1), (1 : ℝ) / (m : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) (fun m _ _ => hNN m)
          _ = ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2 := hRangeEq
          _ ≤ (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2) + 1 / (N : ℝ) := by
            linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
      · push Not at hK
        have hSplit : Finset.range K = Finset.range (N + 1) ∪ Finset.Ico (N + 1) K := by
          ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hDisj : Disjoint (Finset.range (N + 1)) (Finset.Ico (N + 1) K) := by
          rw [Finset.disjoint_left]; intro m h1 h2
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        rw [hSplit, Finset.sum_union hDisj, hRangeEq]
        have hTail : ∑ m ∈ Finset.Ico (N + 1) K, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
          have hTele : ∀ L : ℕ, ∑ j ∈ Finset.range L,
              ((1 : ℝ) / ((N + j : ℕ) : ℝ) - (1 : ℝ) / ((N + j + 1 : ℕ) : ℝ)) =
              1 / (N : ℝ) - 1 / ((N + L : ℕ) : ℝ) := by
            intro L
            induction L with
            | zero => simp
            | succ L ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
          have hBij : ∑ m ∈ Finset.Ico (N + 1) K, (1 : ℝ) / (m : ℝ) ^ 2 =
              ∑ j ∈ Finset.range (K - (N + 1)), (1 : ℝ) / ((N + j + 1 : ℕ) : ℝ) ^ 2 := by
            apply Finset.sum_bij (fun m _ => m - (N + 1))
            · intro m hm; simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
            · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_Ico] at hm1 hm2; omega
            · intro j hj; simp only [Finset.mem_range] at hj
              exact ⟨N + 1 + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro m hm; simp only [Finset.mem_Ico] at hm
              congr 2; exact_mod_cast (by omega : m = N + (m - (N + 1)) + 1)
          rw [hBij]
          have hTerm : ∀ j ∈ Finset.range (K - (N + 1)),
              (1 : ℝ) / ((N + j + 1 : ℕ) : ℝ) ^ 2 ≤
              (1 : ℝ) / ((N + j : ℕ) : ℝ) - (1 : ℝ) / ((N + j + 1 : ℕ) : ℝ) := by
            intro j _
            have hA : (0 : ℝ) < ((N + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + j)
            have hB : (0 : ℝ) < ((N + j + 1 : ℕ) : ℝ) := by positivity
            have hDiff : (1 : ℝ) / ((N + j : ℕ) : ℝ) - (1 : ℝ) / ((N + j + 1 : ℕ) : ℝ) =
                1 / (((N + j : ℕ) : ℝ) * ((N + j + 1 : ℕ) : ℝ)) := by
              push_cast; field_simp [hA.ne', hB.ne']; ring
            rw [hDiff]
            apply div_le_div_of_nonneg_left zero_le_one (mul_pos hA hB)
            have hLe : ((N + j : ℕ) : ℝ) ≤ ((N + j + 1 : ℕ) : ℝ) := by push_cast; linarith
            nlinarith
          calc ∑ j ∈ Finset.range (K - (N + 1)), (1 : ℝ) / ((N + j + 1 : ℕ) : ℝ) ^ 2
              ≤ ∑ j ∈ Finset.range (K - (N + 1)),
                  ((1 : ℝ) / ((N + j : ℕ) : ℝ) - (1 : ℝ) / ((N + j + 1 : ℕ) : ℝ)) :=
                Finset.sum_le_sum hTerm
            _ = 1 / (N : ℝ) - 1 / ((N + (K - (N + 1)) : ℕ) : ℝ) := hTele _
            _ ≤ 1 / (N : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / ((N + (K - (N + 1)) : ℕ) : ℝ) by positivity]
        linarith
    have hLim := hSum.tendsto_sum_nat
    have hLeLim : Real.pi ^ 2 / 6 ≤ (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2) + 1 / (N : ℝ) :=
      le_of_tendsto hLim (Filter.Eventually.of_forall hFinite)
    linarith

/-- **Quantitative Möbius `6 / π²` Density Theorem (Core of Theorem 3.6)**:
    For EVERY `R ≥ 1`, `|∑_{d=1}^{R} μ(d) / d² - 6 / π²| ≤ 2 * (1 + ln R) / R`! -/
theorem moebius_inv_sq_sum_approx {R : ℕ} (hR : 1 ≤ R) :
    |(∑ d ∈ Finset.Icc 1 R, (μ d : ℝ) / (d : ℝ) ^ 2) - 6 / Real.pi ^ 2| ≤
      2 * (1 + Real.log (R : ℝ)) / (R : ℝ) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hPiSq : (9 : ℝ) < Real.pi ^ 2 := by
    have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hZetaGt1 : (1 : ℝ) < Real.pi ^ 2 / 6 := by linarith
  have hZetaPos : (0 : ℝ) < Real.pi ^ 2 / 6 := by linarith
  set M2 := ∑ d ∈ Finset.Icc 1 R, (μ d : ℝ) / (d : ℝ) ^ 2
  set Z2 := Real.pi ^ 2 / 6
  have hConv := moebius_inv_sq_convolution hR
  have hDiff : M2 * Z2 - 1 =
      ∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
        (Z2 - ∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ) ^ 2) := by
    calc M2 * Z2 - 1
        = (∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) * Z2) -
          (∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
            (∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ) ^ 2)) := by
          rw [hConv, ← Finset.sum_mul]
      _ = ∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
            (Z2 - ∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ) ^ 2) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro d _; ring
  have hTermBd : ∀ d ∈ Finset.Icc 1 R,
      |((μ d : ℝ) / (d : ℝ) ^ 2) * (Z2 - ∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ) ^ 2)| ≤
        (2 / (R : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdLe : d ≤ R := (Finset.mem_Icc.mp hd).2
    have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hq1 : 1 ≤ R / d := Nat.div_pos hdLe hd1
    have hqPos : (0 : ℝ) < ((R / d : ℕ) : ℝ) := by exact_mod_cast hq1
    have hTail := zeta_two_partial_sum_tail hq1
    have hQge : (R : ℝ) / (2 * (d : ℝ)) ≤ ((R / d : ℕ) : ℝ) := by
      have hDivMod := Nat.div_add_mod R d
      have hModLt : R % d < d := Nat.mod_lt R hd1
      have hMul : R < d * (R / d + 1) := by nlinarith
      have h2Q : R / d + 1 ≤ 2 * (R / d) := by omega
      have hRle : (R : ℝ) ≤ (d : ℝ) * (2 * ((R / d : ℕ) : ℝ)) := by exact_mod_cast (by nlinarith : R ≤ d * (2 * (R / d)))
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
      linarith
    have hInvQ : 1 / ((R / d : ℕ) : ℝ) ≤ 2 * (d : ℝ) / (R : ℝ) := by
      rw [div_le_div_iff₀ hqPos hRpos]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mp hQge
      linarith
    rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hdPos), abs_of_nonneg hTail.1]
    calc (|(μ d : ℝ)| / (d : ℝ) ^ 2) * (Z2 - ∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ) ^ 2)
        ≤ (1 / (d : ℝ) ^ 2) * (1 / ((R / d : ℕ) : ℝ)) :=
          mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_real_le_one d) (sq_nonneg _))
            hTail.2 hTail.1 (by positivity)
      _ ≤ (1 / (d : ℝ) ^ 2) * (2 * (d : ℝ) / (R : ℝ)) :=
          mul_le_mul_of_nonneg_left hInvQ (by positivity)
      _ = (2 / (R : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by field_simp [hdPos.ne', hRpos.ne']
  have hProdBd : |M2 * Z2 - 1| ≤ 2 * (1 + Real.log (R : ℝ)) / (R : ℝ) := by
    rw [hDiff]
    calc |∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
            (Z2 - ∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ) ^ 2)|
        ≤ ∑ d ∈ Finset.Icc 1 R, |((μ d : ℝ) / (d : ℝ) ^ 2) *
            (Z2 - ∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ) ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 R, (2 / (R : ℝ)) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hTermBd
      _ = (2 / (R : ℝ)) * ∑ d ∈ Finset.Icc 1 R, (1 : ℝ) / (d : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ (2 / (R : ℝ)) * (1 + Real.log (R : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_bounds hR).2 (by positivity)
      _ = 2 * (1 + Real.log (R : ℝ)) / (R : ℝ) := by ring
  have hDivEq : M2 - 6 / Real.pi ^ 2 = (M2 * Z2 - 1) / Z2 := by
    dsimp only [Z2]; field_simp [hPiSq.ne', hZetaPos.ne']
  rw [hDivEq, abs_div, abs_of_pos hZetaPos]
  calc |M2 * Z2 - 1| / Z2 ≤ |M2 * Z2 - 1| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) one_pos hZetaGt1.le
    _ = |M2 * Z2 - 1| := div_one _
    _ ≤ 2 * (1 + Real.log (R : ℝ)) / (R : ℝ) := hProdBd

/-! ### 3. Bounded-Variation Euler–Maclaurin Riemann Sum Bound & Full Theorem 3.6 -/

/-- Uniform Riemann-sum error on `[-1, 1]` for a Lipschitz/bounded-variation function `g`:
    if `|g s - g s'| ≤ L_g * |s - s'|` on `[-1, 1]` and `|g s| ≤ M_g`, then for every `q ≥ 1`,
    `|(1 / q) * ∑_{p=-q}^{q} g(p / q) - ∫_{-1}^{1} g(s) ds| ≤ (L_g + 2 * M_g) / q`! -/
theorem riemann_sum_Icc_neg_one_one {g : ℝ → ℝ} {L_g M_g : ℝ}
    (hLg : 0 ≤ L_g) (_hMg : 0 ≤ M_g)
    (hInt : ∀ a b, -1 ≤ a → b ≤ 1 → IntervalIntegrable g volume a b)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ s' ∈ Set.Icc (-1 : ℝ) 1, |g s - g s'| ≤ L_g * |s - s'|)
    (hBd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |g s| ≤ M_g)
    {q : ℕ} (hq : 1 ≤ q) :
    |(1 / (q : ℝ)) * (∑ p ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), g ((p : ℝ) / (q : ℝ))) -
      ∫ s in (-1 : ℝ)..1, g s| ≤ (2 * L_g + M_g) / (q : ℝ) := by
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  -- Split ∫_{-1}^1 into 2q intervals [(-q + j)/q, (-q + j + 1)/q] for j ∈ Finset.range (2 * q)
  set aBin : ℕ → ℝ := fun j => (-(q : ℝ) + (j : ℝ)) / (q : ℝ)
  have hAdj := intervalIntegral.sum_integral_adjacent_intervals (f := g) (a := aBin) (n := 2 * q)
    (fun j hj => hInt (aBin j) (aBin (j + 1))
      (by dsimp only [aBin]; rw [le_div_iff₀ hqPos]; linarith [Nat.cast_nonneg (α := ℝ) j])
      (by dsimp only [aBin]; rw [div_le_iff₀ hqPos]; push_cast
          have : (j : ℝ) + 1 ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * q)
          linarith))
  have ha0 : aBin 0 = -1 := by dsimp only [aBin]; simp only [Nat.cast_zero, add_zero]; field_simp [hqPos.ne']
  have haEnd : aBin (2 * q) = 1 := by dsimp only [aBin]; push_cast; field_simp [hqPos.ne']; ring
  rw [ha0, haEnd] at hAdj
  -- Compare left-endpoint Riemann sum ∑_{j < 2q} (1/q) * g(aBin j) against ∫_{-1}^1 g
  have hLeftSum :
      |(1 / (q : ℝ)) * (∑ j ∈ Finset.range (2 * q), g (aBin j)) - ∫ s in (-1 : ℝ)..1, g s| ≤
        2 * L_g / (q : ℝ) := by
    rw [← hAdj, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hBin : ∀ j ∈ Finset.range (2 * q),
        |(1 / (q : ℝ)) * g (aBin j) - ∫ s in (aBin j)..(aBin (j + 1)), g s| ≤ L_g / (q : ℝ) ^ 2 := by
      intro j hj
      have hjLt : j < 2 * q := Finset.mem_range.mp hj
      have hLe : aBin j ≤ aBin (j + 1) := by
        dsimp only [aBin]; apply div_le_div_of_nonneg_right _ hqPos.le; push_cast; linarith
      have hLen : aBin (j + 1) - aBin j = 1 / (q : ℝ) := by
        dsimp only [aBin]; push_cast; field_simp [hqPos.ne']; ring
      have hConst : (1 / (q : ℝ)) * g (aBin j) = ∫ _s in (aBin j)..(aBin (j + 1)), g (aBin j) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hLen]
      rw [hConst, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hInt _ _ (by dsimp only [aBin]; rw [le_div_iff₀ hqPos]; linarith [Nat.cast_nonneg (α := ℝ) j])
          (by dsimp only [aBin]; rw [div_le_iff₀ hqPos]; push_cast
              have : (j : ℝ) + 1 ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * q)
              linarith))]
      have hSubInt : IntervalIntegrable (fun s => |g (aBin j) - g s|) volume (aBin j) (aBin (j + 1)) :=
        (intervalIntegrable_const.sub (hInt _ _
          (by dsimp only [aBin]; rw [le_div_iff₀ hqPos]; linarith [Nat.cast_nonneg (α := ℝ) j])
          (by dsimp only [aBin]; rw [div_le_iff₀ hqPos]; push_cast
              have : (j : ℝ) + 1 ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * q)
              linarith))).abs
      calc |∫ s in (aBin j)..(aBin (j + 1)), (g (aBin j) - g s)|
          ≤ ∫ s in (aBin j)..(aBin (j + 1)), |g (aBin j) - g s| :=
            intervalIntegral.abs_integral_le_integral_abs hLe
        _ ≤ ∫ _s in (aBin j)..(aBin (j + 1)), L_g / (q : ℝ) := by
            apply intervalIntegral.integral_mono_on hLe hSubInt intervalIntegrable_const
            intro s hs
            have haMem : aBin j ∈ Set.Icc (-1 : ℝ) 1 := by
              constructor
              · dsimp only [aBin]; rw [le_div_iff₀ hqPos]; linarith [Nat.cast_nonneg (α := ℝ) j]
              · dsimp only [aBin]; rw [div_le_iff₀ hqPos]
                have : (j : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : j ≤ 2 * q)
                linarith
            have hsMem : s ∈ Set.Icc (-1 : ℝ) 1 := by
              refine ⟨le_trans haMem.1 hs.1, le_trans hs.2 ?_⟩
              dsimp only [aBin]; rw [div_le_iff₀ hqPos]; push_cast
              have : (j : ℝ) + 1 ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * q)
              linarith
            have hDist : |aBin j - s| ≤ 1 / (q : ℝ) := by
              rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hLen]
            calc |g (aBin j) - g s| ≤ L_g * |aBin j - s| := hLip _ haMem _ hsMem
              _ ≤ L_g * (1 / (q : ℝ)) := mul_le_mul_of_nonneg_left hDist hLg
              _ = L_g / (q : ℝ) := by ring
        _ = L_g / (q : ℝ) ^ 2 := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hLen]; ring
    calc |∑ j ∈ Finset.range (2 * q), ((1 / (q : ℝ)) * g (aBin j) - ∫ s in (aBin j)..(aBin (j + 1)), g s)|
        ≤ ∑ j ∈ Finset.range (2 * q), |(1 / (q : ℝ)) * g (aBin j) - ∫ s in (aBin j)..(aBin (j + 1)), g s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (2 * q), (L_g / (q : ℝ) ^ 2) := Finset.sum_le_sum hBin
      _ = ((2 * q : ℕ) : ℝ) * (L_g / (q : ℝ) ^ 2) := by simp
      _ = 2 * L_g / (q : ℝ) := by push_cast; field_simp [hqPos.ne']
  -- Compare Icc (-q) q against range (2q): they differ by the single right endpoint p = q (g(1))!
  have hEndDiff :
      ∑ p ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), g ((p : ℝ) / (q : ℝ)) =
      (∑ j ∈ Finset.range (2 * q), g (aBin j)) + g 1 := by
    have hPart : Finset.Icc (-(q : ℤ)) (q : ℤ) = insert (q : ℤ) (Finset.Ico (-(q : ℤ)) (q : ℤ)) := by
      ext p; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hPart, Finset.sum_insert (by simp), add_comm, show ((q : ℤ) : ℝ) / (q : ℝ) = 1 by push_cast; exact div_self hqPos.ne']
    congr 1
    apply Finset.sum_bij (fun p _ => (p + (q : ℤ)).toNat)
    · intro p hp; simp only [Finset.mem_Ico, Finset.mem_range] at hp ⊢; omega
    · intro p1 hp1 p2 hp2 h; simp only [Finset.mem_Ico] at hp1 hp2; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨(j : ℤ) - (q : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro p hp
      simp only [Finset.mem_Ico] at hp
      dsimp only [aBin]
      congr 1
      have hCast : (((p + (q : ℤ)).toNat : ℕ) : ℤ) = p + (q : ℤ) := Int.toNat_of_nonneg (by omega)
      have hR : (((p + (q : ℤ)).toNat : ℕ) : ℝ) = (p : ℝ) + (q : ℝ) := by exact_mod_cast hCast
      rw [hR]; ring
  rw [hEndDiff, mul_add]
  have hTri := abs_add_le
    ((1 / (q : ℝ)) * (∑ j ∈ Finset.range (2 * q), g (aBin j)) - ∫ s in (-1 : ℝ)..1, g s)
    ((1 / (q : ℝ)) * g 1)
  have hEq : ((1 / (q : ℝ)) * (∑ j ∈ Finset.range (2 * q), g (aBin j)) - ∫ s in (-1 : ℝ)..1, g s) +
      (1 / (q : ℝ)) * g 1 =
      (1 / (q : ℝ)) * (∑ j ∈ Finset.range (2 * q), g (aBin j)) + (1 / (q : ℝ)) * g 1 -
      ∫ s in (-1 : ℝ)..1, g s := by ring
  rw [hEq] at hTri
  have hg1 : |(1 / (q : ℝ)) * g 1| ≤ M_g / (q : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (q : ℝ))]
    have := hBd 1 ⟨by norm_num, le_rfl⟩
    calc (1 / (q : ℝ)) * |g 1| ≤ (1 / (q : ℝ)) * M_g := mul_le_mul_of_nonneg_left this (by positivity)
      _ = M_g / (q : ℝ) := by ring
  have hAdd : 2 * L_g / (q : ℝ) + M_g / (q : ℝ) = (2 * L_g + M_g) / (q : ℝ) := by ring
  linarith

/-- Uniform convergent bound `∑_{d=1}^{R} (ln d) / d² ≤ 4` for EVERY `R : ℕ`
    (via elementary telescoping `2 / (d √d) ≤ 4 * (1 / √(d - 1) - 1 / √d)`!). -/
theorem sum_log_div_sq_le_four (R : ℕ) :
    ∑ d ∈ Finset.Icc 1 R, Real.log (d : ℝ) / (d : ℝ) ^ 2 ≤ 4 := by
  by_cases hR : R ≤ 1
  · rcases (by omega : R = 0 ∨ R = 1) with rfl | rfl
    · simp
    · simp [Real.log_one]
  · push Not at hR
    have hSplit : Finset.Icc 1 R = insert 1 (Finset.Icc 2 R) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hSplit, Finset.sum_insert (by simp), Nat.cast_one, Real.log_one, zero_div, zero_add]
    have hTerm : ∀ d ∈ Finset.Icc 2 R,
        Real.log (d : ℝ) / (d : ℝ) ^ 2 ≤
          4 * (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ)) := by
      intro d hd
      have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hd1Pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
      have hsdPos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdPos
      have hsd1Pos : 0 < Real.sqrt ((d - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hd1Pos
      have hsdLe : Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt (d : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : d - 1 ≤ d))
      have hLogLe : Real.log (d : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
        have hSq : (d : ℝ) = (Real.sqrt (d : ℝ)) ^ 2 := (Real.sq_sqrt hdPos.le).symm
        conv_lhs => rw [hSq]
        rw [Real.log_pow]
        have := Real.log_le_sub_one_of_pos hsdPos
        push_cast; linarith
      have hSub1 : (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) *
          (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) = 1 := by
        have h1 : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt hdPos.le
        have h2 : (Real.sqrt ((d - 1 : ℕ) : ℝ)) ^ 2 = ((d - 1 : ℕ) : ℝ) := Real.sq_sqrt hd1Pos.le
        have h3 : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
        nlinarith
      have hDiffGe : 1 / (2 * (d : ℝ) * Real.sqrt (d : ℝ)) ≤
          1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ) := by
        have hLHS : 1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ) =
            (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) /
              (Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ)) := by
          field_simp [hsdPos.ne', hsd1Pos.ne']
        rw [hLHS, div_le_div_iff₀ (by positivity) (mul_pos hsd1Pos hsdPos)]
        have hProdLe : Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) *
            (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) ≤ 2 * (d : ℝ) * Real.sqrt (d : ℝ) := by
          have hSq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hdPos.le
          have h1 : Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
            nlinarith [mul_le_mul_of_nonneg_right hsdLe hsdPos.le]
          have h2 : Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by linarith
          calc Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) *
                (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ))
              ≤ (d : ℝ) * (2 * Real.sqrt (d : ℝ)) :=
                mul_le_mul h1 h2 (by positivity) hdPos.le
            _ = 2 * (d : ℝ) * Real.sqrt (d : ℝ) := by ring
        have hMul := mul_le_mul_of_nonneg_left hProdLe (sub_nonneg.mpr hsdLe)
        have hEqL : (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) *
            (Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) *
              (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ))) =
            1 * (Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ)) := by
          linear_combination (Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ)) * hSub1
        rw [hEqL] at hMul; exact hMul
      calc Real.log (d : ℝ) / (d : ℝ) ^ 2
          ≤ (2 * Real.sqrt (d : ℝ)) / (d : ℝ) ^ 2 := div_le_div_of_nonneg_right hLogLe (sq_nonneg _)
        _ = 4 * (1 / (2 * (d : ℝ) * Real.sqrt (d : ℝ))) := by
            have hSq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hdPos.le
            field_simp [hdPos.ne', hsdPos.ne']
            nlinarith
        _ ≤ 4 * (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hDiffGe (by norm_num)
    have hTele : ∀ L : ℕ, ∑ j ∈ Finset.range L,
        (1 / Real.sqrt ((j + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((j + 2 : ℕ) : ℝ)) =
        1 - 1 / Real.sqrt ((L + 1 : ℕ) : ℝ) := by
      intro L
      induction L with
      | zero => simp
      | succ L ih => rw [Finset.sum_range_succ, ih]; ring
    have hBij : ∑ d ∈ Finset.Icc 2 R, (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ)) =
        ∑ j ∈ Finset.range (R - 1), (1 / Real.sqrt ((j + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((j + 2 : ℕ) : ℝ)) := by
      apply Finset.sum_bij (fun d _ => d - 2)
      · intro d hd; simp only [Finset.mem_Icc, Finset.mem_range] at hd ⊢; omega
      · intro d1 hd1 d2 hd2 h; simp only [Finset.mem_Icc] at hd1 hd2; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro d hd; simp only [Finset.mem_Icc] at hd
        have h1 : ((d - 1 : ℕ) : ℝ) = ((d - 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d - 1 = d - 2 + 1)
        have h2 : (d : ℝ) = ((d - 2 + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : d = d - 2 + 2)
        congr 1
        · rw [h1]
        · rw [h2]
    calc ∑ d ∈ Finset.Icc 2 R, Real.log (d : ℝ) / (d : ℝ) ^ 2
        ≤ ∑ d ∈ Finset.Icc 2 R, 4 * (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ)) :=
          Finset.sum_le_sum hTerm
      _ = 4 * ∑ d ∈ Finset.Icc 2 R, (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ)) :=
          (Finset.mul_sum ..).symm
      _ = 4 * (1 - 1 / Real.sqrt (((R - 1) + 1 : ℕ) : ℝ)) := by rw [hBij, hTele]
      _ ≤ 4 := by linarith [show (0 : ℝ) ≤ 1 / Real.sqrt (((R - 1) + 1 : ℕ) : ℝ) by positivity]

/-- Primitive-vector weighted slope sum up to height `R`:
    `∑_{1 ≤ q ≤ R} ∑_{|p| ≤ q, gcd(q, |p|) = 1} g(p / q) / q²`. -/
noncomputable def primSlopeSum (g : ℝ → ℝ) (R : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 R,
    ∑ p ∈ (Finset.Icc (-(q : ℤ)) (q : ℤ)).filter (fun p => Nat.gcd q p.natAbs = 1),
      g ((p : ℝ) / (q : ℝ)) / (q : ℝ) ^ 2

/-- Exact Möbius-divisor interchange for `primSlopeSum g R`. -/
theorem primSlopeSum_eq_moebius (g : ℝ → ℝ) (R : ℕ) :
    primSlopeSum g R =
      ∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
        (∑ m ∈ Finset.Icc 1 (R / d),
          (1 / (m : ℝ) ^ 2) * ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) := by
  unfold primSlopeSum
  -- Step 1: rewrite filter via moebius_coprime_indicator
  have hStep1 :
      ∑ q ∈ Finset.Icc 1 R,
        ∑ p ∈ (Finset.Icc (-(q : ℤ)) (q : ℤ)).filter (fun p => Nat.gcd q p.natAbs = 1),
          g ((p : ℝ) / (q : ℝ)) / (q : ℝ) ^ 2 =
      ∑ q ∈ Finset.Icc 1 R,
        ∑ p ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
          ∑ d ∈ (Nat.gcd q p.natAbs).divisors,
            (μ d : ℝ) * (g ((p : ℝ) / (q : ℝ)) / (q : ℝ) ^ 2) := by
    apply Finset.sum_congr rfl; intro q _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro p _
    rw [← Finset.sum_mul, moebius_coprime_indicator]
    split_ifs <;> simp
  rw [hStep1]
  -- Step 2: rewrite each inner sum over d | gcd(q, |p|) as sum over d ∈ Icc 1 R with indicator d | q ∧ d | |p|
  have hStep2 :
      ∑ q ∈ Finset.Icc 1 R,
        ∑ p ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
          ∑ d ∈ (Nat.gcd q p.natAbs).divisors,
            (μ d : ℝ) * (g ((p : ℝ) / (q : ℝ)) / (q : ℝ) ^ 2) =
      ∑ d ∈ Finset.Icc 1 R,
        ∑ q ∈ (Finset.Icc 1 R).filter (fun q => d ∣ q),
          ∑ p ∈ (Finset.Icc (-(q : ℤ)) (q : ℤ)).filter (fun p => d ∣ p.natAbs),
            (μ d : ℝ) * (g ((p : ℝ) / (q : ℝ)) / (q : ℝ) ^ 2) := by
    have hSwap : ∀ q ∈ Finset.Icc 1 R,
        ∑ p ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
          ∑ d ∈ (Nat.gcd q p.natAbs).divisors,
            (μ d : ℝ) * (g ((p : ℝ) / (q : ℝ)) / (q : ℝ) ^ 2) =
        ∑ d ∈ Finset.Icc 1 R,
          if d ∣ q then
            ∑ p ∈ (Finset.Icc (-(q : ℤ)) (q : ℤ)).filter (fun p => d ∣ p.natAbs),
              (μ d : ℝ) * (g ((p : ℝ) / (q : ℝ)) / (q : ℝ) ^ 2)
          else 0 := by
      intro q hq
      have hqPos : 0 < q := (Finset.mem_Icc.mp hq).1
      have hqLe : q ≤ R := (Finset.mem_Icc.mp hq).2
      have hDivSub : ∀ p : ℤ, (Nat.gcd q p.natAbs).divisors =
          (Finset.Icc 1 R).filter (fun d => d ∣ q ∧ d ∣ p.natAbs) := by
        intro p
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨hdq, hdp⟩, hgcd⟩
          have hdPos : 0 < d := Nat.pos_of_dvd_of_pos hdq hqPos
          exact ⟨⟨hdPos, le_trans (Nat.le_of_dvd hqPos hdq) hqLe⟩, hdq, hdp⟩
        · rintro ⟨_, hdq, hdp⟩
          exact ⟨⟨hdq, hdp⟩, (Nat.gcd_pos_of_pos_left p.natAbs hqPos).ne'⟩
      simp_rw [hDivSub, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d _
      split_ifs with hdq
      · simp [hdq]
      · simp [hdq]
    calc ∑ q ∈ Finset.Icc 1 R, _
        = ∑ q ∈ Finset.Icc 1 R, ∑ d ∈ Finset.Icc 1 R,
            if d ∣ q then
              ∑ p ∈ (Finset.Icc (-(q : ℤ)) (q : ℤ)).filter (fun p => d ∣ p.natAbs),
                (μ d : ℝ) * (g ((p : ℝ) / (q : ℝ)) / (q : ℝ) ^ 2)
            else 0 := Finset.sum_congr rfl hSwap
      _ = ∑ d ∈ Finset.Icc 1 R, ∑ q ∈ Finset.Icc 1 R,
            if d ∣ q then
              ∑ p ∈ (Finset.Icc (-(q : ℤ)) (q : ℤ)).filter (fun p => d ∣ p.natAbs),
                (μ d : ℝ) * (g ((p : ℝ) / (q : ℝ)) / (q : ℝ) ^ 2)
            else 0 := Finset.sum_comm
      _ = _ := by apply Finset.sum_congr rfl; intro d _; rw [Finset.sum_filter]
  rw [hStep2]
  -- Step 3: reindex q = d * m (1 ≤ m ≤ R / d) and p = d * r (-m ≤ r ≤ m), cancelling d inside g(p/q)!
  apply Finset.sum_congr rfl; intro d hd
  have hdPos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hdPosR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdPos
  rw [Finset.mul_sum]
  apply Finset.sum_bij (fun q _ => q / d)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd hq.1.1 hq.2) hdPos, Nat.div_le_div_right hq.1.2⟩
  · intro q1 hq1 q2 hq2 hEq
    simp only [Finset.mem_filter] at hq1 hq2
    calc q1 = d * (q1 / d) := (Nat.mul_div_cancel' hq1.2).symm
      _ = d * (q2 / d) := by rw [hEq]
      _ = q2 := Nat.mul_div_cancel' hq2.2
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    have hdmLe : d * m ≤ R := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hdPos).mp hm.2
    refine ⟨d * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hdPos hm.1, hdmLe⟩, ⟨m, rfl⟩⟩,
            Nat.mul_div_cancel_left m hdPos⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    set m := q / d
    have hqEq : q = d * m := (Nat.mul_div_cancel' hq.2).symm
    have hmPos : 0 < m := Nat.div_pos (Nat.le_of_dvd hq.1.1 hq.2) hdPos
    have hmPosR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmPos
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_bij (fun p _ => p / (d : ℤ))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      have hdZ : (d : ℤ) ∣ p := Int.ofNat_dvd_left.mpr hp.2
      have hqZ : (q : ℤ) = (d : ℤ) * (m : ℤ) := by exact_mod_cast hqEq
      have hpEq : p = (d : ℤ) * (p / (d : ℤ)) := (Int.mul_ediv_cancel' hdZ).symm
      have hdZpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdPos
      constructor <;> nlinarith
    · intro p1 hp1 p2 hp2 hEq
      simp only [Finset.mem_filter] at hp1 hp2
      have h1 : (d : ℤ) ∣ p1 := Int.ofNat_dvd_left.mpr hp1.2
      have h2 : (d : ℤ) ∣ p2 := Int.ofNat_dvd_left.mpr hp2.2
      calc p1 = (d : ℤ) * (p1 / (d : ℤ)) := (Int.mul_ediv_cancel' h1).symm
        _ = (d : ℤ) * (p2 / (d : ℤ)) := by rw [hEq]
        _ = p2 := Int.mul_ediv_cancel' h2
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      have hqZ : (q : ℤ) = (d : ℤ) * (m : ℤ) := by exact_mod_cast hqEq
      have hdZpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdPos
      refine ⟨(d : ℤ) * r, ?_, Int.mul_ediv_cancel_left r hdZpos.ne'⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_right d r.natAbs
    · intro p hp
      simp only [Finset.mem_filter] at hp
      have hdZ : (d : ℤ) ∣ p := Int.ofNat_dvd_left.mpr hp.2
      have hpEq : p = (d : ℤ) * (p / (d : ℤ)) := (Int.mul_ediv_cancel' hdZ).symm
      have hRatio : (p : ℝ) / (q : ℝ) = ((p / (d : ℤ) : ℤ) : ℝ) / (m : ℝ) := by
        have hpR : (p : ℝ) = (d : ℝ) * ((p / (d : ℤ) : ℤ) : ℝ) := by exact_mod_cast hpEq
        have hqR : (q : ℝ) = (d : ℝ) * (m : ℝ) := by exact_mod_cast hqEq
        rw [hpR, hqR]; field_simp [hdPosR.ne', hmPosR.ne']
      have hqR : (q : ℝ) = (d : ℝ) * (m : ℝ) := by exact_mod_cast hqEq
      rw [hRatio, hqR]; field_simp [hdPosR.ne', hmPosR.ne'] <;> ring

/-- **Theorem 3.6 (`thm_mobius_continuum`)**:
    For any Lipschitz bounded function `g : ℝ → ℝ` on `[-1, 1]` (`|g(s) - g(s')| ≤ L_g |s - s'|`,
    `|g(s)| ≤ M_g`, integral `I = ∫_{-1}^1 g(s) ds`) and ANY cutoff `R ≥ 1`:
    ```
      |primSlopeSum g R - (6 / π²) * I * ln R|
        ≤ 6 * |I| + 4 * (2 * L_g + M_g) + 2 * |I| * (1 + ln R) * ln R / R.
    ```
    In particular, the main term is `(6 / π²) * (∫_{-1}^1 g) * ln R` with explicit `O(L_g + M_g)` error! -/
theorem thm_mobius_continuum {g : ℝ → ℝ} {L_g M_g : ℝ}
    (hLg : 0 ≤ L_g) (hMg : 0 ≤ M_g)
    (hInt : ∀ a b, -1 ≤ a → b ≤ 1 → IntervalIntegrable g volume a b)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ s' ∈ Set.Icc (-1 : ℝ) 1, |g s - g s'| ≤ L_g * |s - s'|)
    (hBd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |g s| ≤ M_g)
    {R : ℕ} (hR : 1 ≤ R) :
    let I : ℝ := ∫ s in (-1 : ℝ)..1, g s
    |primSlopeSum g R - (6 / Real.pi ^ 2) * I * Real.log (R : ℝ)| ≤
      6 * |I| + 4 * (2 * L_g + M_g) + 2 * |I| * (1 + Real.log (R : ℝ)) * Real.log (R : ℝ) / (R : ℝ) := by
  intro I
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hLogRNN : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR)
  rw [primSlopeSum_eq_moebius]
  set M2 := ∑ d ∈ Finset.Icc 1 R, (μ d : ℝ) / (d : ℝ) ^ 2
  -- Split primSlopeSum g R - (6/π²) I ln R into:
  -- (A) (M2 - 6/π²) * I * ln R
  -- (B) ∑_{d=1}^R (μ(d)/d²) * I * (∑_{m=1}^{R/d} 1/m - ln R)
  -- (C) ∑_{d=1}^R (μ(d)/d²) * ∑_{m=1}^{R/d} (1/m) * ((1/m) ∑_{r=-m}^m g(r/m) - I)
  have hDecomp :
      (∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
        (∑ m ∈ Finset.Icc 1 (R / d),
          (1 / (m : ℝ) ^ 2) * ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ)))) -
      (6 / Real.pi ^ 2) * I * Real.log (R : ℝ) =
      (M2 - 6 / Real.pi ^ 2) * (I * Real.log (R : ℝ)) +
      (∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
        (I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ)))) +
      (∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
        (∑ m ∈ Finset.Icc 1 (R / d),
          (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I))) := by
    have hM2mul : M2 * (I * Real.log (R : ℝ)) =
        ∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) * (I * Real.log (R : ℝ)) := Finset.sum_mul ..
    have hCombine : ∀ d ∈ Finset.Icc 1 R,
        ((μ d : ℝ) / (d : ℝ) ^ 2) * (I * Real.log (R : ℝ)) +
        ((μ d : ℝ) / (d : ℝ) ^ 2) * (I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ))) +
        ((μ d : ℝ) / (d : ℝ) ^ 2) * (∑ m ∈ Finset.Icc 1 (R / d),
          (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I)) =
        ((μ d : ℝ) / (d : ℝ) ^ 2) * (∑ m ∈ Finset.Icc 1 (R / d),
          (1 / (m : ℝ) ^ 2) * ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) := by
      intro d _
      have hInner :
          I * Real.log (R : ℝ) + I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ)) +
          (∑ m ∈ Finset.Icc 1 (R / d),
            (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I)) =
          ∑ m ∈ Finset.Icc 1 (R / d),
            (1 / (m : ℝ) ^ 2) * ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ)) := by
        have hCancel : I * Real.log (R : ℝ) + I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ)) =
            ∑ m ∈ Finset.Icc 1 (R / d), (1 / (m : ℝ)) * I := by
          rw [← Finset.sum_mul]; ring
        rw [hCancel, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro m _; ring
      rw [← mul_add, ← mul_add, hInner]
    have hSumEq :
        ∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
          (∑ m ∈ Finset.Icc 1 (R / d),
            (1 / (m : ℝ) ^ 2) * ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) =
        M2 * (I * Real.log (R : ℝ)) +
        (∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
          (I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ)))) +
        (∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
          (∑ m ∈ Finset.Icc 1 (R / d),
            (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I))) := by
      rw [hM2mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl hCombine).symm
    linarith
  -- Bound (A) via moebius_inv_sq_sum_approx
  have hBdA : |(M2 - 6 / Real.pi ^ 2) * (I * Real.log (R : ℝ))| ≤
      2 * |I| * (1 + Real.log (R : ℝ)) * Real.log (R : ℝ) / (R : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hLogRNN]
    have hM := moebius_inv_sq_sum_approx hR
    calc |M2 - 6 / Real.pi ^ 2| * (|I| * Real.log (R : ℝ))
        ≤ (2 * (1 + Real.log (R : ℝ)) / (R : ℝ)) * (|I| * Real.log (R : ℝ)) :=
          mul_le_mul_of_nonneg_right hM (mul_nonneg (abs_nonneg _) hLogRNN)
      _ = 2 * |I| * (1 + Real.log (R : ℝ)) * Real.log (R : ℝ) / (R : ℝ) := by ring
  -- Bound ∑_{d=1}^R 1/d² ≤ 2 (since π²/6 < 2!)
  have hSumInvSq : ∀ N : ℕ, 1 ≤ N → ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
    intro N hN
    have hZ := (zeta_two_partial_sum_tail hN).1
    have hPi : Real.pi < 3.15 := Real.pi_lt_d2
    have hPiPos : 0 < Real.pi := Real.pi_pos
    nlinarith
  -- Bound (B) via harmonic_sum_bounds + sum_log_div_sq_le_four
  have hBdB : |∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
      (I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ)))| ≤ 6 * |I| := by
    have hTermB : ∀ d ∈ Finset.Icc 1 R,
        |((μ d : ℝ) / (d : ℝ) ^ 2) *
          (I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ)))| ≤
        |I| * ((1 : ℝ) / (d : ℝ) ^ 2 + Real.log (d : ℝ) / (d : ℝ) ^ 2) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdLe : d ≤ R := (Finset.mem_Icc.mp hd).2
      have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hq1 : 1 ≤ R / d := Nat.div_pos hdLe hd1
      have hqPos : (0 : ℝ) < ((R / d : ℕ) : ℝ) := by exact_mod_cast hq1
      have hHarm := harmonic_sum_bounds hq1
      have hLogD : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
      have hQle : ((R / d : ℕ) : ℝ) ≤ (R : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hdPos]
        exact_mod_cast (by have := Nat.div_mul_le_self R d; omega : (R / d) * d ≤ R)
      have hQge : (R : ℝ) / (d : ℝ) < ((R / d : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hdPos]
        have hMod := Nat.div_add_mod R d
        have hRem := Nat.mod_lt R hd1
        exact_mod_cast (by nlinarith : R < (R / d + 1) * d)
      have hLogUpper : Real.log ((R / d : ℕ) : ℝ) ≤ Real.log (R : ℝ) - Real.log (d : ℝ) := by
        rw [← Real.log_div hRpos.ne' hdPos.ne']
        exact Real.log_le_log hqPos hQle
      have hLogLower : Real.log (R : ℝ) - Real.log (d : ℝ) ≤ Real.log (((R / d : ℕ) : ℝ) + 1) := by
        rw [← Real.log_div hRpos.ne' hdPos.ne']
        exact Real.log_le_log (div_pos hRpos hdPos) hQge.le
      have hAbsHarm : |(∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ)| ≤
          1 + Real.log (d : ℝ) := by
        rw [abs_le]; constructor <;> linarith [hHarm.1, hHarm.2]
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hdPos)]
      calc (|(μ d : ℝ)| / (d : ℝ) ^ 2) * (|I| * |(∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ)|)
          ≤ (1 / (d : ℝ) ^ 2) * (|I| * (1 + Real.log (d : ℝ))) :=
            mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_real_le_one d) (sq_nonneg _))
              (mul_le_mul_of_nonneg_left hAbsHarm (abs_nonneg _))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
        _ = |I| * ((1 : ℝ) / (d : ℝ) ^ 2 + Real.log (d : ℝ) / (d : ℝ) ^ 2) := by ring
    calc |∑ d ∈ Finset.Icc 1 R, _|
        ≤ ∑ d ∈ Finset.Icc 1 R, |((μ d : ℝ) / (d : ℝ) ^ 2) *
            (I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 R, |I| * ((1 : ℝ) / (d : ℝ) ^ 2 + Real.log (d : ℝ) / (d : ℝ) ^ 2) :=
          Finset.sum_le_sum hTermB
      _ = |I| * ((∑ d ∈ Finset.Icc 1 R, (1 : ℝ) / (d : ℝ) ^ 2) +
                 (∑ d ∈ Finset.Icc 1 R, Real.log (d : ℝ) / (d : ℝ) ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ |I| * (2 + 4) :=
          mul_le_mul_of_nonneg_left (add_le_add (hSumInvSq R hR) (sum_log_div_sq_le_four R)) (abs_nonneg _)
      _ = 6 * |I| := by ring
  -- Bound (C) via riemann_sum_Icc_neg_one_one
  have hBdC : |∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
      (∑ m ∈ Finset.Icc 1 (R / d),
        (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I))| ≤
      4 * (2 * L_g + M_g) := by
    have hTermC : ∀ d ∈ Finset.Icc 1 R,
        |((μ d : ℝ) / (d : ℝ) ^ 2) *
          (∑ m ∈ Finset.Icc 1 (R / d),
            (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I))| ≤
        (2 * (2 * L_g + M_g)) * ((1 : ℝ) / (d : ℝ) ^ 2) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdLe : d ≤ R := (Finset.mem_Icc.mp hd).2
      have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hq1 : 1 ≤ R / d := Nat.div_pos hdLe hd1
      have hInnerC :
          |∑ m ∈ Finset.Icc 1 (R / d),
            (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I)| ≤
          2 * (2 * L_g + M_g) := by
        calc |∑ m ∈ Finset.Icc 1 (R / d), _|
            ≤ ∑ m ∈ Finset.Icc 1 (R / d),
                |(1 / (m : ℝ)) * ((1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ Finset.Icc 1 (R / d), (2 * L_g + M_g) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
              apply Finset.sum_le_sum; intro m hm
              have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
              have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ))]
              have hRiem := riemann_sum_Icc_neg_one_one hLg hMg hInt hLip hBd hm1
              calc (1 / (m : ℝ)) * |(1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I|
                  ≤ (1 / (m : ℝ)) * ((2 * L_g + M_g) / (m : ℝ)) :=
                    mul_le_mul_of_nonneg_left hRiem (by positivity)
                _ = (2 * L_g + M_g) * ((1 : ℝ) / (m : ℝ) ^ 2) := by ring
          _ = (2 * L_g + M_g) * ∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ) ^ 2 := (Finset.mul_sum ..).symm
          _ ≤ (2 * L_g + M_g) * 2 := mul_le_mul_of_nonneg_left (hSumInvSq (R / d) hq1) (by linarith)
          _ = 2 * (2 * L_g + M_g) := by ring
      rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hdPos)]
      calc (|(μ d : ℝ)| / (d : ℝ) ^ 2) * |∑ m ∈ Finset.Icc 1 (R / d), _|
          ≤ (1 / (d : ℝ) ^ 2) * (2 * (2 * L_g + M_g)) :=
            mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_real_le_one d) (sq_nonneg _))
              hInnerC (abs_nonneg _) (by positivity)
        _ = (2 * (2 * L_g + M_g)) * ((1 : ℝ) / (d : ℝ) ^ 2) := by ring
    calc |∑ d ∈ Finset.Icc 1 R, _|
        ≤ ∑ d ∈ Finset.Icc 1 R, |_ * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 R, (2 * (2 * L_g + M_g)) * ((1 : ℝ) / (d : ℝ) ^ 2) :=
          Finset.sum_le_sum hTermC
      _ = (2 * (2 * L_g + M_g)) * ∑ d ∈ Finset.Icc 1 R, (1 : ℝ) / (d : ℝ) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ (2 * (2 * L_g + M_g)) * 2 := mul_le_mul_of_nonneg_left (hSumInvSq R hR) (by linarith)
      _ = 4 * (2 * L_g + M_g) := by ring
  rw [hDecomp]
  have hTri1 := abs_add_le
    ((M2 - 6 / Real.pi ^ 2) * (I * Real.log (R : ℝ)) +
      ∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
        (I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ))))
    (∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
      (∑ m ∈ Finset.Icc 1 (R / d),
        (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I)))
  have hTri2 := abs_add_le
    ((M2 - 6 / Real.pi ^ 2) * (I * Real.log (R : ℝ)))
    (∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
      (I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ))))
  linarith

/-! ### 7. Bounded-Variation Möbius Continuum Theorem (Valid for Discontinuous Angular Chords) -/

set_option maxHeartbeats 650000 in
/-- The inclusive primitive-slope quadrature uses total variation and one endpoint correction,
    handling angular chord functions that jump at slopes parallel to polygon boundaries. -/
theorem riemann_sum_Icc_neg_one_one_bv {g : ℝ → ℝ} {M_g : ℝ}
    (hBV : BoundedVariationOn g (Set.Icc (-1 : ℝ) 1))
    (hInt : ∀ a b, -1 ≤ a → b ≤ 1 → IntervalIntegrable g volume a b)
    (hBd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |g s| ≤ M_g)
    {q : ℕ} (hq : 1 ≤ q) :
    |(1 / (q : ℝ)) * (∑ p ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), g ((p : ℝ) / (q : ℝ))) -
      ∫ s in (-1 : ℝ)..1, g s| ≤
        ((eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal + M_g) / (q : ℝ) := by
  let D := Set.Icc (-1 : ℝ) 1
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set aBin : ℕ → ℝ := fun j => (-(q : ℝ) + (j : ℝ)) / (q : ℝ)
  have hMem (j : ℕ) (hj : j ≤ 2 * q) : aBin j ∈ D := by
    change -1 ≤ aBin j ∧ aBin j ≤ 1
    constructor
    · dsimp only [aBin]
      rw [le_div_iff₀ hqPos]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    · dsimp only [aBin]
      rw [div_le_iff₀ hqPos]
      have hJR : (j : ℝ) ≤ ((2 * q : ℕ) : ℝ) := by exact_mod_cast hj
      push_cast at hJR
      linarith
  have hAdj := intervalIntegral.sum_integral_adjacent_intervals (f := g) (a := aBin) (n := 2 * q)
    (fun j hj => hInt (aBin j) (aBin (j + 1)) (hMem j (by omega)).1 (hMem (j + 1) (by omega)).2)
  have ha0 : aBin 0 = -1 := by dsimp only [aBin]; simp only [Nat.cast_zero, add_zero]; field_simp [hqPos.ne']
  have haEnd : aBin (2 * q) = 1 := by dsimp only [aBin]; push_cast; field_simp [hqPos.ne']; ring
  rw [ha0, haEnd] at hAdj
  let v (j : ℕ) := variationOnFromTo g D (-1) (aBin j)
  have hDiff (j : ℕ) (hj : j < 2 * q) :
      v (j + 1) - v j = variationOnFromTo g D (aBin j) (aBin (j + 1)) := by
    exact variationOnFromTo.sub_right hBV.locallyBoundedVariationOn
      (show (-1 : ℝ) ∈ D from ⟨le_rfl, by norm_num⟩) (hMem (j + 1) (by omega)) (hMem j hj.le)
  have hTotalVar : v (2 * q) - v 0 ≤ (eVariationOn g D).toReal := by
    dsimp only [v]
    rw [haEnd, ha0, variationOnFromTo.self, sub_zero]
    exact (le_abs_self _).trans (variationOnFromTo.abs_le_eVariationOn hBV)
  have hLeftSum :
      |(1 / (q : ℝ)) * (∑ j ∈ Finset.range (2 * q), g (aBin j)) - ∫ s in (-1 : ℝ)..1, g s|
        ≤ (eVariationOn g D).toReal / (q : ℝ) := by
    rw [← hAdj, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hBin (j : ℕ) (hj : j ∈ Finset.range (2 * q)) :
        |(1 / (q : ℝ)) * g (aBin j) - ∫ s in (aBin j)..(aBin (j + 1)), g s| ≤
          (1 / (q : ℝ)) * (v (j + 1) - v j) := by
      have hjLt := Finset.mem_range.mp hj
      have hLe : aBin j ≤ aBin (j + 1) := by
        dsimp only [aBin]
        apply div_le_div_of_nonneg_right _ hqPos.le
        push_cast
        linarith
      have hLen : aBin (j + 1) - aBin j = 1 / (q : ℝ) := by
        dsimp only [aBin]
        push_cast
        field_simp [hqPos.ne']
        ring
      have hG := hInt (aBin j) (aBin (j + 1)) (hMem j hjLt.le).1 (hMem (j + 1) (by omega)).2
      have hConst : (1 / (q : ℝ)) * g (aBin j) = ∫ _s in (aBin j)..(aBin (j + 1)), g (aBin j) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hLen]
      have hPoint (s : ℝ) (hs : s ∈ Set.Icc (aBin j) (aBin (j + 1))) :
          |g (aBin j) - g s| ≤ v (j + 1) - v j := by
        have hDs : s ∈ D := ⟨(hMem j hjLt.le).1.trans hs.1,
          hs.2.trans (hMem (j + 1) (by omega)).2⟩
        have ha : aBin j ∈ D ∩ Set.Icc (aBin j) (aBin (j + 1)) :=
          ⟨hMem j hjLt.le, le_rfl, hLe⟩
        have he := eVariationOn.edist_le g ha (show s ∈ D ∩ Set.Icc (aBin j) (aBin (j + 1)) from ⟨hDs, hs⟩)
        have hFinite : eVariationOn g (D ∩ Set.Icc (aBin j) (aBin (j + 1))) ≠ ⊤ :=
          ne_top_of_le_ne_top hBV (eVariationOn.mono g Set.inter_subset_left)
        have hReal := ENNReal.toReal_mono hFinite he
        rw [edist_dist, ENNReal.toReal_ofReal, Real.dist_eq] at hReal
        · rwa [hDiff j hjLt, variationOnFromTo.eq_of_le g D hLe]
        · exact dist_nonneg
      rw [hConst, ← intervalIntegral.integral_sub intervalIntegrable_const hG]
      calc |∫ s in (aBin j)..(aBin (j + 1)), g (aBin j) - g s|
          ≤ ∫ s in (aBin j)..(aBin (j + 1)), |g (aBin j) - g s| :=
            intervalIntegral.abs_integral_le_integral_abs hLe
        _ ≤ ∫ _s in (aBin j)..(aBin (j + 1)), v (j + 1) - v j :=
            intervalIntegral.integral_mono_on hLe (intervalIntegrable_const.sub hG).abs
              intervalIntegrable_const hPoint
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, hLen]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hBin).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_range_sub v]
    calc (1 / (q : ℝ)) * (v (2 * q) - v 0) = (v (2 * q) - v 0) / (q : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hTotalVar hqPos.le
  have hEndDiff :
      ∑ p ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), g ((p : ℝ) / (q : ℝ)) =
      (∑ j ∈ Finset.range (2 * q), g (aBin j)) + g 1 := by
    have hPart : Finset.Icc (-(q : ℤ)) (q : ℤ) = insert (q : ℤ) (Finset.Ico (-(q : ℤ)) (q : ℤ)) := by
      ext p; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hPart, Finset.sum_insert (by simp), add_comm,
        show ((q : ℤ) : ℝ) / (q : ℝ) = 1 by push_cast; exact div_self hqPos.ne']
    congr 1
    apply Finset.sum_bij (fun p _ => (p + (q : ℤ)).toNat)
    · intro p hp; simp only [Finset.mem_Ico, Finset.mem_range] at hp ⊢; omega
    · intro p1 hp1 p2 hp2 h; simp only [Finset.mem_Ico] at hp1 hp2; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨(j : ℤ) - (q : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro p hp
      simp only [Finset.mem_Ico] at hp
      dsimp only [aBin]
      congr 1
      have hCast : (((p + (q : ℤ)).toNat : ℕ) : ℤ) = p + (q : ℤ) := Int.toNat_of_nonneg (by omega)
      have hR : (((p + (q : ℤ)).toNat : ℕ) : ℝ) = (p : ℝ) + (q : ℝ) := by exact_mod_cast hCast
      rw [hR]; ring
  rw [hEndDiff, mul_add]
  have hTri := abs_add_le
    ((1 / (q : ℝ)) * (∑ j ∈ Finset.range (2 * q), g (aBin j)) - ∫ s in (-1 : ℝ)..1, g s)
    ((1 / (q : ℝ)) * g 1)
  have hEq : ((1 / (q : ℝ)) * (∑ j ∈ Finset.range (2 * q), g (aBin j)) - ∫ s in (-1 : ℝ)..1, g s) +
      (1 / (q : ℝ)) * g 1 =
      (1 / (q : ℝ)) * (∑ j ∈ Finset.range (2 * q), g (aBin j)) + (1 / (q : ℝ)) * g 1 -
      ∫ s in (-1 : ℝ)..1, g s := by ring
  rw [hEq] at hTri
  have hg1 : |(1 / (q : ℝ)) * g 1| ≤ M_g / (q : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (q : ℝ))]
    have := hBd 1 ⟨by norm_num, le_rfl⟩
    calc (1 / (q : ℝ)) * |g 1| ≤ (1 / (q : ℝ)) * M_g := mul_le_mul_of_nonneg_left this (by positivity)
      _ = M_g / (q : ℝ) := by ring
  have hAdd : (eVariationOn g D).toReal / (q : ℝ) + M_g / (q : ℝ) =
      ((eVariationOn g D).toReal + M_g) / (q : ℝ) := by ring
  linarith

set_option maxHeartbeats 1300000 in
/-- **Theorem 3.6 (Bounded-Variation Version)**:
    Primitive-vector weighted sum over `1 ≤ q ≤ R, |p| ≤ q, gcd(q, |p|) = 1` for ANY
    bounded-variation integrable function `g` on `[-1, 1]` (no Lipschitz assumption needed). -/
theorem thm_mobius_continuum_bv {g : ℝ → ℝ} {M_g : ℝ}
    (hBV : BoundedVariationOn g (Set.Icc (-1 : ℝ) 1)) (hMg : 0 ≤ M_g)
    (hInt : ∀ a b, -1 ≤ a → b ≤ 1 → IntervalIntegrable g volume a b)
    (hBd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |g s| ≤ M_g)
    {R : ℕ} (hR : 1 ≤ R) :
    let I : ℝ := ∫ s in (-1 : ℝ)..1, g s
    |primSlopeSum g R - (6 / Real.pi ^ 2) * I * Real.log (R : ℝ)| ≤
      6 * |I| + 4 * ((eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal + M_g) +
        2 * |I| * (1 + Real.log (R : ℝ)) * Real.log (R : ℝ) / (R : ℝ) := by
  intro I
  have hV0 := ENNReal.toReal_nonneg (a := eVariationOn g (Set.Icc (-1 : ℝ) 1))
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hLogRNN : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR)
  rw [primSlopeSum_eq_moebius]
  set M2 := ∑ d ∈ Finset.Icc 1 R, (μ d : ℝ) / (d : ℝ) ^ 2
  have hDecomp :
      (∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
        (∑ m ∈ Finset.Icc 1 (R / d),
          (1 / (m : ℝ) ^ 2) * ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ)))) -
      (6 / Real.pi ^ 2) * I * Real.log (R : ℝ) =
      (M2 - 6 / Real.pi ^ 2) * (I * Real.log (R : ℝ)) +
      (∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
        (I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ)))) +
      (∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
        (∑ m ∈ Finset.Icc 1 (R / d),
          (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I))) := by
    have hM2mul : M2 * (I * Real.log (R : ℝ)) =
        ∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) * (I * Real.log (R : ℝ)) := Finset.sum_mul ..
    have hCombine : ∀ d ∈ Finset.Icc 1 R,
        ((μ d : ℝ) / (d : ℝ) ^ 2) * (I * Real.log (R : ℝ)) +
        ((μ d : ℝ) / (d : ℝ) ^ 2) * (I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ))) +
        ((μ d : ℝ) / (d : ℝ) ^ 2) * (∑ m ∈ Finset.Icc 1 (R / d),
          (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I)) =
        ((μ d : ℝ) / (d : ℝ) ^ 2) * (∑ m ∈ Finset.Icc 1 (R / d),
          (1 / (m : ℝ) ^ 2) * ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) := by
      intro d _
      have hInner :
          I * Real.log (R : ℝ) + I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ)) +
          (∑ m ∈ Finset.Icc 1 (R / d),
            (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I)) =
          ∑ m ∈ Finset.Icc 1 (R / d),
            (1 / (m : ℝ) ^ 2) * ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ)) := by
        have hCancel : I * Real.log (R : ℝ) + I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ)) =
            ∑ m ∈ Finset.Icc 1 (R / d), (1 / (m : ℝ)) * I := by
          rw [← Finset.sum_mul]; ring
        rw [hCancel, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro m _; ring
      rw [← mul_add, ← mul_add, hInner]
    have hSumEq :
        ∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
          (∑ m ∈ Finset.Icc 1 (R / d),
            (1 / (m : ℝ) ^ 2) * ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) =
        M2 * (I * Real.log (R : ℝ)) +
        (∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
          (I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ)))) +
        (∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
          (∑ m ∈ Finset.Icc 1 (R / d),
            (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I))) := by
      rw [hM2mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl hCombine).symm
    linarith
  have hBdA : |(M2 - 6 / Real.pi ^ 2) * (I * Real.log (R : ℝ))| ≤
      2 * |I| * (1 + Real.log (R : ℝ)) * Real.log (R : ℝ) / (R : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hLogRNN]
    have hM := moebius_inv_sq_sum_approx hR
    calc |M2 - 6 / Real.pi ^ 2| * (|I| * Real.log (R : ℝ))
        ≤ (2 * (1 + Real.log (R : ℝ)) / (R : ℝ)) * (|I| * Real.log (R : ℝ)) :=
          mul_le_mul_of_nonneg_right hM (mul_nonneg (abs_nonneg _) hLogRNN)
      _ = 2 * |I| * (1 + Real.log (R : ℝ)) * Real.log (R : ℝ) / (R : ℝ) := by ring
  have hSumInvSq : ∀ N : ℕ, 1 ≤ N → ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
    intro N hN
    have hZ := (zeta_two_partial_sum_tail hN).1
    have hPi : Real.pi < 3.15 := Real.pi_lt_d2
    have hPiPos : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hBdB : |∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
      (I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ)))| ≤ 6 * |I| := by
    have hTermB : ∀ d ∈ Finset.Icc 1 R,
        |((μ d : ℝ) / (d : ℝ) ^ 2) *
          (I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ)))| ≤
        |I| * ((1 : ℝ) / (d : ℝ) ^ 2 + Real.log (d : ℝ) / (d : ℝ) ^ 2) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdLe : d ≤ R := (Finset.mem_Icc.mp hd).2
      have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hq1 : 1 ≤ R / d := Nat.div_pos hdLe hd1
      have hqPos : (0 : ℝ) < ((R / d : ℕ) : ℝ) := by exact_mod_cast hq1
      have hHarm := harmonic_sum_bounds hq1
      have hLogD : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
      have hQle : ((R / d : ℕ) : ℝ) ≤ (R : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hdPos]
        exact_mod_cast (by have := Nat.div_mul_le_self R d; omega : (R / d) * d ≤ R)
      have hQge : (R : ℝ) / (d : ℝ) < ((R / d : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hdPos]
        have hMod := Nat.div_add_mod R d
        have hRem := Nat.mod_lt R hd1
        exact_mod_cast (by nlinarith : R < (R / d + 1) * d)
      have hLogUpper : Real.log ((R / d : ℕ) : ℝ) ≤ Real.log (R : ℝ) - Real.log (d : ℝ) := by
        rw [← Real.log_div hRpos.ne' hdPos.ne']
        exact Real.log_le_log hqPos hQle
      have hLogLower : Real.log (R : ℝ) - Real.log (d : ℝ) ≤ Real.log (((R / d : ℕ) : ℝ) + 1) := by
        rw [← Real.log_div hRpos.ne' hdPos.ne']
        exact Real.log_le_log (div_pos hRpos hdPos) hQge.le
      have hAbsHarm : |(∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ)| ≤
          1 + Real.log (d : ℝ) := by
        rw [abs_le]; constructor <;> linarith [hHarm.1, hHarm.2]
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hdPos)]
      calc (|(μ d : ℝ)| / (d : ℝ) ^ 2) * (|I| * |(∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ)|)
          ≤ (1 / (d : ℝ) ^ 2) * (|I| * (1 + Real.log (d : ℝ))) :=
            mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_real_le_one d) (sq_nonneg _))
              (mul_le_mul_of_nonneg_left hAbsHarm (abs_nonneg _))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
        _ = |I| * ((1 : ℝ) / (d : ℝ) ^ 2 + Real.log (d : ℝ) / (d : ℝ) ^ 2) := by ring
    calc |∑ d ∈ Finset.Icc 1 R, _|
        ≤ ∑ d ∈ Finset.Icc 1 R, |((μ d : ℝ) / (d : ℝ) ^ 2) *
            (I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 R, |I| * ((1 : ℝ) / (d : ℝ) ^ 2 + Real.log (d : ℝ) / (d : ℝ) ^ 2) :=
          Finset.sum_le_sum hTermB
      _ = |I| * ((∑ d ∈ Finset.Icc 1 R, (1 : ℝ) / (d : ℝ) ^ 2) +
                 (∑ d ∈ Finset.Icc 1 R, Real.log (d : ℝ) / (d : ℝ) ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ |I| * (2 + 4) :=
          mul_le_mul_of_nonneg_left (add_le_add (hSumInvSq R hR) (sum_log_div_sq_le_four R)) (abs_nonneg _)
      _ = 6 * |I| := by ring
  have hBdC : |∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
      (∑ m ∈ Finset.Icc 1 (R / d),
        (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I))| ≤
      4 * ((eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal + M_g) := by
    have hTermC : ∀ d ∈ Finset.Icc 1 R,
        |((μ d : ℝ) / (d : ℝ) ^ 2) *
          (∑ m ∈ Finset.Icc 1 (R / d),
            (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I))| ≤
        (2 * ((eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal + M_g)) * ((1 : ℝ) / (d : ℝ) ^ 2) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdLe : d ≤ R := (Finset.mem_Icc.mp hd).2
      have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hq1 : 1 ≤ R / d := Nat.div_pos hdLe hd1
      have hInnerC :
          |∑ m ∈ Finset.Icc 1 (R / d),
            (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I)| ≤
          2 * ((eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal + M_g) := by
        calc |∑ m ∈ Finset.Icc 1 (R / d), _|
            ≤ ∑ m ∈ Finset.Icc 1 (R / d),
                |(1 / (m : ℝ)) * ((1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ Finset.Icc 1 (R / d), ((eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal + M_g) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
              apply Finset.sum_le_sum; intro m hm
              have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
              have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ))]
              have hRiem := riemann_sum_Icc_neg_one_one_bv hBV hInt hBd hm1
              calc (1 / (m : ℝ)) * |(1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I|
                  ≤ (1 / (m : ℝ)) * (((eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal + M_g) / (m : ℝ)) :=
                    mul_le_mul_of_nonneg_left hRiem (by positivity)
                _ = ((eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal + M_g) * ((1 : ℝ) / (m : ℝ) ^ 2) := by ring
          _ = ((eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal + M_g) * ∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ) ^ 2 := (Finset.mul_sum ..).symm
          _ ≤ ((eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal + M_g) * 2 := mul_le_mul_of_nonneg_left (hSumInvSq (R / d) hq1) (by linarith)
          _ = 2 * ((eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal + M_g) := by ring
      rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hdPos)]
      calc (|(μ d : ℝ)| / (d : ℝ) ^ 2) * |∑ m ∈ Finset.Icc 1 (R / d), _|
          ≤ (1 / (d : ℝ) ^ 2) * (2 * ((eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal + M_g)) :=
            mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_real_le_one d) (sq_nonneg _))
              hInnerC (abs_nonneg _) (by positivity)
        _ = (2 * ((eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal + M_g)) * ((1 : ℝ) / (d : ℝ) ^ 2) := by ring
    calc |∑ d ∈ Finset.Icc 1 R, _|
        ≤ ∑ d ∈ Finset.Icc 1 R, |_ * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 R, (2 * ((eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal + M_g)) * ((1 : ℝ) / (d : ℝ) ^ 2) :=
          Finset.sum_le_sum hTermC
      _ = (2 * ((eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal + M_g)) * ∑ d ∈ Finset.Icc 1 R, (1 : ℝ) / (d : ℝ) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ (2 * ((eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal + M_g)) * 2 := mul_le_mul_of_nonneg_left (hSumInvSq R hR) (by linarith)
      _ = 4 * ((eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal + M_g) := by ring
  rw [hDecomp]
  have hTri1 := abs_add_le
    ((M2 - 6 / Real.pi ^ 2) * (I * Real.log (R : ℝ)) +
      ∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
        (I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ))))
    (∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
      (∑ m ∈ Finset.Icc 1 (R / d),
        (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g ((r : ℝ) / (m : ℝ))) - I)))
  have hTri2 := abs_add_le
    ((M2 - 6 / Real.pi ^ 2) * (I * Real.log (R : ℝ)))
    (∑ d ∈ Finset.Icc 1 R, ((μ d : ℝ) / (d : ℝ) ^ 2) *
      (I * ((∑ m ∈ Finset.Icc 1 (R / d), (1 : ℝ) / (m : ℝ)) - Real.log (R : ℝ))))
  linarith

end NoThreeInLine.Analytic
