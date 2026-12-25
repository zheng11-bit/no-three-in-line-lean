import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Prob.Freedman
import NoThreeInLine.Process.Band1ODE
import NoThreeInLine.Process.ThreeBandProcess
import NoThreeInLine.Closure.StoppingTimes
import NoThreeInLine.Closure.PrefixStopBridge
import NoThreeInLine.Closure.ConcreteM400Witness
import NoThreeInLine.Closure.ConcretePaperProcess
import NoThreeInLine.Closure.ConcreteStoppingRules
import NoThreeInLine.Closure.ConcreteFirstTail
import NoThreeInLine.Closure.ConcreteSecondTail

/-!
# Complete Concrete Band-1 ODE Block-Tracking First-Failure Tail (`I_ext(i)` / Lemma 4.4(i))

Combines:
1. The exact all-`θ ∈ ℝ` Poisson Chernoff MGF domination on `markovPathSpace (fullThreeBandKernel ...)`
   (`ConcreteFirstTail.fullThreeBandKernel_oneStep_parallelBlock_mgf_le`) applied to BOTH:
   - the full parallel intercept block `blk = paperBand1Block n R0 M_dir d b` (tracking total
     hits `T_k = ∑_{l ∈ blk} σ_k(l)`), AND
   - the adapted zero-state subset `S_0(st) = {l ∈ blk : σ_k(l) = 0}` (tracking unhit lines
     `Z_k = B_{d,k}^{(0)}(b)`),
   linked via the exact identity `B_{d,k}^{(≤ 1)}(b) = 2 m - T_k - Z_k`;
2. The verified discrete Gronwall comparison (`Band1TrackingProbe.block_tracking_from_hit_residuals`),
   exact step-rate identities (`Band1RateProbe`), and exact Cauchy-MVT Euler error bound
   (`Band1EulerProbe.beta0_euler_error_load`), plus the verified stage-snapping ceiling bounds
   (`BandCeilingProbe`);

to prove the **complete, genuine, assumption-free Section 4.4 / Section 8.1 (`I_ext(i)`) Band-1 ODE
tracking first-failure tail** directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`:
```
ℙ(∃ r : ι, ∃ k ≤ N, k ≤ I ∧
    (2 a + E_eul) * exp(2 N Q) < |B^{(0)}_k(r) - m_r β_0(t_k)| + |T_k(r) - m_r Λ_k|)
  ≤ 4 * |ι| * exp(-a^2 / (2 * (V + a / 3)))
```
with deterministic `V = N * mMax * Q` and `E_eul = mMax * N * (2 * (L / n)^2 / c)` (`= O(1)`),
simultaneously controlling `B^{(0)}`, `B^{(1)}`, and `B^{(≤ 1)}` against their exact closed-form
Section 4.3 ODE trajectories `m β_0, m β_1, m β`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace
open NoThreeInLine.Process NoThreeInLine.Continuum

/-! ### 1. Verified Deterministic Tools (Gronwall Comparison, Band-1 Euler Error, Stage Ceiling) -/

/-- Discrete Gronwall inequality (ported from verified `Band1TrackingProbe.lean`). -/
theorem band1_sum_error_bound (D c : ℝ) (hD : 0 ≤ D) (hc : 0 ≤ c)
    (E : ℕ → ℝ) (hE : ∀ k, E k ≤ D + c * ∑ j ∈ Finset.range k, E j)
    (k : ℕ) : E k ≤ D * Real.exp ((k : ℝ) * c) := by
  let B (k : ℕ) := D + c * ∑ j ∈ Finset.range k, E j
  have hB (i : ℕ) : B i ≤ D * (1 + c) ^ i := by
    induction i with
    | zero => simp [B]
    | succ i ih =>
      have hStep : B (i + 1) = B i + c * E i := by
        dsimp [B]; rw [Finset.sum_range_succ]; ring
      calc B (i + 1) = B i + c * E i := hStep
        _ ≤ B i + c * B i := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hE i) hc)
        _ = (1 + c) * B i := by ring
        _ ≤ (1 + c) * (D * (1 + c) ^ i) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = D * (1 + c) ^ (i + 1) := by rw [pow_succ]; ring
  calc E k ≤ B k := hE k
    _ ≤ D * (1 + c) ^ k := hB k
    _ ≤ D * Real.exp ((k : ℝ) * c) := by
      rw [Real.exp_nat_mul]
      have hb : 1 + c ≤ Real.exp c := by simpa [add_comm] using Real.add_one_le_exp c
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hb k) hD

/-- Joint Band-1 `(dZero, dHits)` discrete comparison (ported from verified `Band1TrackingProbe.lean`). -/
theorem block_tracking_from_hit_residuals (D Q : ℝ) (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (q dZero dHits eZero eHits : ℕ → ℝ)
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ Q)
    (hZero : ∀ k, dZero k = eZero k - ∑ j ∈ Finset.range k, q j * dZero j)
    (hHits : ∀ k, dHits k = eHits k - ∑ j ∈ Finset.range k, q j * (dZero j + dHits j))
    (hResidual : ∀ k, |eZero k| + |eHits k| ≤ D) (k : ℕ) :
    |dZero k| + |dHits k| ≤ D * Real.exp ((k : ℝ) * (2 * Q)) := by
  let E (j : ℕ) := |dZero j| + |dHits j|
  have hE (k : ℕ) : E k ≤ D + (2 * Q) * ∑ j ∈ Finset.range k, E j := by
    let Z := ∑ j ∈ Finset.range k, q j * dZero j
    let H := ∑ j ∈ Finset.range k, q j * (dZero j + dHits j)
    have hZ : |Z| ≤ ∑ j ∈ Finset.range k, q j * |dZero j| := by
      dsimp [Z]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun j _ => by rw [abs_mul, abs_of_nonneg (hq j).1]
    have hH : |H| ≤ ∑ j ∈ Finset.range k, q j * E j := by
      dsimp [H]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (hq j).1]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hq j).1
    have hZ' : (∑ j ∈ Finset.range k, q j * |dZero j|) ≤ Q * ∑ j ∈ Finset.range k, E j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hz : |dZero j| ≤ E j := by dsimp [E]; linarith [abs_nonneg (dHits j)]
      exact mul_le_mul (hq j).2 hz (abs_nonneg _) hQ
    have hH' : (∑ j ∈ Finset.range k, q j * E j) ≤ Q * ∑ j ∈ Finset.range k, E j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hq j).2 (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hdZ : |dZero k| ≤ |eZero k| + |Z| := by
      rw [hZero k]; simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (eZero k) (-Z)
    have hdH : |dHits k| ≤ |eHits k| + |H| := by
      rw [hHits k]; simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (eHits k) (-H)
    dsimp only [E] at hdZ hdH ⊢
    calc |dZero k| + |dHits k| ≤ (|eZero k| + |Z|) + (|eHits k| + |H|) := add_le_add hdZ hdH
      _ ≤ D + (2 * Q) * ∑ j ∈ Finset.range k, E j := by
        have h1 := hZ.trans hZ'
        have h2 := hH.trans hH'
        linarith [hResidual k]
  exact band1_sum_error_bound D (2 * Q) hD (by positivity) E hE k

/-- Exact one-step `β₀` Euler error bound via Cauchy MVT (ported from verified `Band1EulerProbe.lean`). -/
theorem beta0_euler_error_load {u v c : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hc : 0 < c) (hCap : c ≤ band1Cap v) :
    let Δ := band1Cap u - band1Cap v
    0 ≤ beta0Of v - beta0Of u + Δ / (1 + u) ∧
      beta0Of v - beta0Of u + Δ / (1 + u) ≤ 2 * Δ ^ 2 / c := by
  intro Δ
  rcases lt_or_eq_of_le huv with huv' | rfl
  · have hΔ : 0 ≤ Δ :=
      sub_nonneg.mpr (band1Cap_strictAntiOn hu (hu.trans huv) huv').le
    have hBetaCont : ContinuousOn beta0Of (Set.Icc u v) :=
      (show Continuous beta0Of by unfold beta0Of; fun_prop).continuousOn
    have hCapCont : ContinuousOn band1Cap (Set.Icc u v) :=
      (show Continuous band1Cap by unfold band1Cap; fun_prop).continuousOn
    obtain ⟨s, hs, hSec⟩ := exists_ratio_hasDerivAt_eq_ratio_slope beta0Of
      (fun x => -Real.exp (-x)) huv' hBetaCont (fun x _ => hasDerivAt_exp_neg x)
      band1Cap (fun x => -betaTotOf x) hCapCont (fun x _ => hasDerivAt_band1Cap x)
    have hUpos : 0 < 1 + u := by linarith
    have hSpos : 0 < 1 + s := by linarith [hs.1]
    have hSec' : (beta0Of v - beta0Of u) * (1 + s) = -Δ := by
      have he : Real.exp (-s) ≠ 0 := (Real.exp_pos _).ne'
      apply mul_right_cancel₀ he
      unfold betaTotOf at hSec
      dsimp [Δ]
      linear_combination hSec
    have hInv : beta0Of v - beta0Of u = -(Δ / (1 + s)) := by
      rw [← neg_div]
      exact (eq_div_iff hSpos.ne').mpr hSec'
    obtain ⟨w, hw, hSlope⟩ := exists_hasDerivAt_eq_slope band1Cap
      (fun x => -betaTotOf x) huv' hCapCont (fun x _ => hasDerivAt_band1Cap x)
    have hW0 : 0 ≤ w := hu.trans hw.1.le
    have hWcap : c ≤ band1Cap w :=
      hCap.trans (band1Cap_strictAntiOn hW0 (hu.trans huv) hw.2).le
    have hWβ : c / 2 ≤ betaTotOf w := by
      unfold band1Cap at hWcap
      unfold betaTotOf
      nlinarith [mul_nonneg hW0 (Real.exp_pos (-w)).le]
    have hSlope' : betaTotOf w * (v - u) = Δ := by
      have hh := (eq_div_iff (sub_ne_zero.mpr huv'.ne')).mp hSlope
      dsimp [Δ]
      linarith
    have hDist : v - u ≤ 2 * Δ / c := by
      apply (le_div_iff₀ hc).mpr
      have hMul := mul_le_mul_of_nonneg_right hWβ (sub_nonneg.mpr huv)
      linarith
    have hEq : beta0Of v - beta0Of u + Δ / (1 + u) =
        Δ * (s - u) / ((1 + u) * (1 + s)) := by
      rw [hInv]
      field_simp [hUpos.ne', hSpos.ne'] <;> ring
    have hNum : 0 ≤ Δ * (s - u) := mul_nonneg hΔ (sub_nonneg.mpr hs.1.le)
    have hDen : 1 ≤ (1 + u) * (1 + s) := by
      have hs0 : 0 ≤ s := hu.trans hs.1.le
      nlinarith [mul_nonneg hu hs0]
    rw [hEq]
    refine ⟨div_nonneg hNum (mul_nonneg hUpos.le hSpos.le), ?_⟩
    calc Δ * (s - u) / ((1 + u) * (1 + s)) ≤ Δ * (s - u) := div_le_self hNum hDen
      _ ≤ Δ * (v - u) := mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2.le u) hΔ
      _ ≤ Δ * (2 * Δ / c) := mul_le_mul_of_nonneg_left hDist hΔ
      _ = 2 * Δ ^ 2 / c := by ring
  · simp [Δ]

/-- Snapped stage duration rounding bound (ported from verified `BandCeilingProbe.lean`). -/
theorem snapped_stage_duration_error (n a b : ℝ) (hn : 0 < n) :
    |((⌈n * b⌉ : ℤ) - (⌈n * a⌉ : ℤ) : ℝ) / n - (b - a)| < 1 / n := by
  have ha0 : n * a ≤ (⌈n * a⌉ : ℝ) := Int.le_ceil _
  have hb0 : n * b ≤ (⌈n * b⌉ : ℝ) := Int.le_ceil _
  have ha1 : (⌈n * a⌉ : ℝ) < n * a + 1 := Int.ceil_lt_add_one _
  have hb1 : (⌈n * b⌉ : ℝ) < n * b + 1 := Int.ceil_lt_add_one _
  push_cast
  have hEq : ((⌈n * b⌉ : ℝ) - (⌈n * a⌉ : ℝ)) / n - (b - a) =
      ((⌈n * b⌉ : ℝ) - (⌈n * a⌉ : ℝ) - n * (b - a)) / n := by
    field_simp [hn.ne'] <;> ring
  rw [hEq, abs_div, abs_of_pos hn, div_lt_div_iff_of_pos_right hn, abs_lt]
  constructor <;> linarith

/-- Uniform intercept-band ceiling capacity bound from single-line capacity + oscillation budget
    (ported from verified `BandCeilingProbe.lean`). -/
theorem weighted_band_ceiling_cap {ι α : Type*} (stages : Finset ι) (band : Set α)
    (x₀ : α) (hx : x₀ ∈ band) (f : ι → α → ℝ) (duration osc : ι → ℝ)
    (hd : ∀ s ∈ stages, 0 ≤ duration s)
    (hOsc : ∀ s ∈ stages, ∀ x ∈ band, f s x ≤ f s x₀ + osc s)
    {ε : ℝ}
    (hPoint : ∑ s ∈ stages, duration s * f s x₀ ≤ 2 - ε)
    (hBudget : ∑ s ∈ stages, duration s * osc s ≤ ε / 2) :
    ∑ s ∈ stages, duration s * sSup (f s '' band) ≤ 2 - ε / 2 := by
  calc _ ≤ ∑ s ∈ stages, duration s * (f s x₀ + osc s) := by
        refine Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (hd s hs)
        refine csSup_le ⟨f s x₀, ⟨x₀, hx, rfl⟩⟩ ?_
        rintro y ⟨x, hxm, rfl⟩
        exact hOsc s hs x hxm
    _ = (∑ s ∈ stages, duration s * f s x₀) + (∑ s ∈ stages, duration s * osc s) := by
        simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ 2 - ε / 2 := by linarith

/-- Cumulative snapped-stage load comparison (ported from verified `BandCeilingProbe.lean`). -/
theorem snapped_total_load_le {ι : Type*} (stages : Finset ι) {n : ℝ} (hn : 0 < n)
    (duration snapped rate : ι → ℝ) {L : ℝ}
    (hRate : ∀ s ∈ stages, 0 ≤ rate s ∧ rate s ≤ L)
    (hStep : ∀ s ∈ stages, snapped s - duration s ≤ 1 / n) :
    (∑ s ∈ stages, snapped s * rate s) ≤
      (∑ s ∈ stages, duration s * rate s) + (stages.card : ℝ) * (L / n) := by
  calc _ ≤ ∑ s ∈ stages, (duration s * rate s + L / n) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have h1 := mul_le_mul_of_nonneg_right (hStep s hs) (hRate s hs).1
        have h2 := mul_le_mul_of_nonneg_left (hRate s hs).2 (by positivity : 0 ≤ 1 / n)
        have hEq : 1 / n * L = L / n := by ring
        rw [sub_mul] at h1; rw [hEq] at h2; linarith
    _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]

/-! ### 2. Band-1 Block Occupancy Counts & Exact `B_open = 2m - T - Z` Conservation -/

/-- Number of zero-state (`σ_k(l) = 0`) Band-1 lines in block `S` at step `k ≤ N`. -/
noncomputable def band1BlockZeroCount {n N : ℕ} {L_idx : Type*} [Fintype L_idx]
    (S : Finset L_idx) (k : ℕ) (ω : Fin (N + 1) → FullProcessState n L_idx) : ℝ :=
  if h : k ≤ N then
    ((S.filter fun l => (ω ⟨k, Nat.lt_succ_of_le h⟩).lineState l = 0).card : ℝ)
  else 0

/-- Number of state-1 (`σ_k(l) = 1`) Band-1 lines in block `S` at step `k ≤ N`. -/
noncomputable def band1BlockOneCount {n N : ℕ} {L_idx : Type*} [Fintype L_idx]
    (S : Finset L_idx) (k : ℕ) (ω : Fin (N + 1) → FullProcessState n L_idx) : ℝ :=
  if h : k ≤ N then
    ((S.filter fun l => (ω ⟨k, Nat.lt_succ_of_le h⟩).lineState l = 1).card : ℝ)
  else 0

/-- Number of open (`σ_k(l) < 2`) Band-1 lines in block `S` at step `k ≤ N`. -/
noncomputable def band1BlockOpenCount {n N : ℕ} {L_idx : Type*} [Fintype L_idx]
    (S : Finset L_idx) (k : ℕ) (ω : Fin (N + 1) → FullProcessState n L_idx) : ℝ :=
  if h : k ≤ N then
    ((S.filter fun l => ((ω ⟨k, Nat.lt_succ_of_le h⟩).lineState l).1 < 2).card : ℝ)
  else 0

/-- Exact open-line identity `B_open(k) = 2 * m - T_k - Z_k` (`00:29` addendum)! -/
theorem band1Block_open_eq {n N : ℕ} {L_idx : Type*} [Fintype L_idx]
    (S : Finset L_idx) {k : ℕ} (hk : k ≤ N)
    (ω : Fin (N + 1) → FullProcessState n L_idx) :
    band1BlockOpenCount S k ω =
      2 * (S.card : ℝ) - band1BlockCount S k ω - band1BlockZeroCount S k ω := by
  unfold band1BlockOpenCount band1BlockCount band1BlockZeroCount
  rw [dif_pos hk, dif_pos hk, dif_pos hk]
  set st := ω ⟨k, Nat.lt_succ_of_le hk⟩
  have h1 : ((S.filter fun l => (st.lineState l).1 < 2).card : ℝ) =
      ∑ l ∈ S, if (st.lineState l).1 < 2 then (1 : ℝ) else 0 := by rw [Finset.sum_boole]
  have h2 : ((S.filter fun l => st.lineState l = 0).card : ℝ) =
      ∑ l ∈ S, if st.lineState l = 0 then (1 : ℝ) else 0 := by rw [Finset.sum_boole]
  have h3 : (2 : ℝ) * (S.card : ℝ) = ∑ _l ∈ S, (2 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [h1, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases st.lineState l with ⟨val, hlt⟩
  change (if val < 2 then (1 : ℝ) else 0) =
    2 - (val : ℝ) - (if (⟨val, hlt⟩ : Fin 3) = 0 then (1 : ℝ) else 0)
  interval_cases val <;> simp [Fin.ext_iff] <;> norm_num

/-- Exact state-1 identity `B_1(k) = 2 * m - T_k - 2 * Z_k` (`= B_open(k) - Z_k`)! -/
theorem band1Block_one_eq {n N : ℕ} {L_idx : Type*} [Fintype L_idx]
    (S : Finset L_idx) {k : ℕ} (hk : k ≤ N)
    (ω : Fin (N + 1) → FullProcessState n L_idx) :
    band1BlockOneCount S k ω =
      2 * (S.card : ℝ) - band1BlockCount S k ω - 2 * band1BlockZeroCount S k ω := by
  unfold band1BlockOneCount band1BlockCount band1BlockZeroCount
  rw [dif_pos hk, dif_pos hk, dif_pos hk]
  set st := ω ⟨k, Nat.lt_succ_of_le hk⟩
  have h1 : ((S.filter fun l => st.lineState l = 1).card : ℝ) =
      ∑ l ∈ S, if st.lineState l = 1 then (1 : ℝ) else 0 := by rw [Finset.sum_boole]
  have h2 : ((S.filter fun l => st.lineState l = 0).card : ℝ) =
      ∑ l ∈ S, if st.lineState l = 0 then (1 : ℝ) else 0 := by rw [Finset.sum_boole]
  have h3 : (2 : ℝ) * (S.card : ℝ) = ∑ _l ∈ S, (2 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [h1, h2, h3, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases st.lineState l with ⟨val, hlt⟩
  change (if (⟨val, hlt⟩ : Fin 3) = 1 then (1 : ℝ) else 0) =
    2 - (val : ℝ) - 2 * (if (⟨val, hlt⟩ : Fin 3) = 0 then (1 : ℝ) else 0)
  interval_cases val <;> simp [Fin.ext_iff] <;> norm_num

/-- Cumulative predictable zero-state exit compensator `∑_{j < k} ∑_{l ∈ S, σ_j(l) = 0} targetRate j l`. -/
noncomputable def band1BlockZeroPred {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (S : Finset L_idx) (k : ℕ)
    (ω : Fin (N + 1) → FullProcessState n L_idx) : ℝ :=
  ∑ j ∈ Finset.range k,
    if hj : j < N then
      ∑ l ∈ S, if (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).lineState l = 0 then spec.targetRate j l else 0
    else 0

/-! ### 3. Exact Two-Sided Zero-State Count Tail via Adapted Subset `S_0(st)` -/

private lemma stepFromCoins_zeroCount_drop {n : ℕ} {L_idx : Type*} [Fintype L_idx]
    (linePts : L_idx → Finset (Fin n × Fin n))
    (S : Finset L_idx) (st : FullProcessState n L_idx) (w : Fin n × Fin n)
    (virtCoins : L_idx → Bool) (thinCoins : (Fin n × Fin n) → Bool) :
    let next := stepFromCoins linePts st w virtCoins thinCoins
    let S0 := S.filter fun l => st.lineState l = 0
    ((S.filter fun l => st.lineState l = 0).card : ℝ) -
      ((S.filter fun l => next.lineState l = 0).card : ℝ) =
      (∑ l ∈ S0, ((next.lineState l).1 : ℝ)) - (∑ l ∈ S0, ((st.lineState l).1 : ℝ)) := by
  intro next S0
  have hL1 : ((S.filter fun l => st.lineState l = 0).card : ℝ) =
      ∑ l ∈ S, if st.lineState l = 0 then (1 : ℝ) else 0 := by rw [Finset.sum_boole]
  have hL2 : ((S.filter fun l => next.lineState l = 0).card : ℝ) =
      ∑ l ∈ S, if next.lineState l = 0 then (1 : ℝ) else 0 := by rw [Finset.sum_boole]
  rw [hL1, hL2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  dsimp only [S0]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hNextDef : next.lineState l =
      if (st.lineState l).1 < 2 ∧ w ∉ linePts l ∧ virtCoins l = true then
        bumpLineState (if w ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l)
      else (if w ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l) := rfl
  rcases hSt : st.lineState l with ⟨val, hlt⟩
  interval_cases val
  · -- st.lineState l = 0
    have hEq0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have hBump0 : bumpLineState (0 : Fin 3) = 1 := by unfold bumpLineState; decide
    have hOpen0 : ((0 : Fin 3)).1 < 2 := by decide
    have hOpen0' : ¬ 1 < ((0 : Fin 3)).1 := by decide
    rw [hEq0] at hSt
    rw [hSt] at hNextDef
    by_cases hw : w ∈ linePts l
    · have hN1 : next.lineState l = 1 := by rw [hNextDef]; simp [hw, hBump0]
      rw [hN1]; simp [Fin.ext_iff]
    · by_cases hv : virtCoins l = true
      · have hN1 : next.lineState l = 1 := by rw [hNextDef]; simp [hw, hv, hOpen0', hBump0]
        rw [hN1]; simp [Fin.ext_iff]
      · have hN0 : next.lineState l = 0 := by rw [hNextDef]; simp [hw, hv]
        rw [hN0]; simp
  · -- st.lineState l = 1
    have hNe0 : (⟨1, by decide⟩ : Fin 3) ≠ 0 := by decide
    have hBump1 : bumpLineState (⟨1, by decide⟩ : Fin 3) = 2 := by unfold bumpLineState; decide
    have hOpen1' : ¬ 1 < (⟨1, by decide⟩ : Fin 3).1 := by decide
    rw [hSt] at hNextDef
    have hNextNe0 : next.lineState l ≠ 0 := by
      by_cases hw : w ∈ linePts l
      · rw [hNextDef]; simp [hw, hBump1]
      · by_cases hv : virtCoins l = true
        · rw [hNextDef]; simp [hw, hv, hOpen1', hBump1]
        · rw [hNextDef]; simp [hw, hv, hNe0]
    simp [hNe0, hNextNe0]
  · -- st.lineState l = 2
    have hNe0 : (⟨2, by decide⟩ : Fin 3) ≠ 0 := by decide
    have hBump2 : bumpLineState (⟨2, by decide⟩ : Fin 3) = 2 := by unfold bumpLineState; decide
    have hNotOpen2 : ¬ ((⟨2, by decide⟩ : Fin 3).1 < 2) := by decide
    rw [hSt] at hNextDef
    have hNextNe0 : next.lineState l ≠ 0 := by
      rw [hNextDef, if_neg (fun h => hNotOpen2 h.1)]
      by_cases hw : w ∈ linePts l <;> simp [hw, hBump2, hNe0]
    simp [hNextNe0]

private lemma fullThreeBandKernel_oneStep_expect_congr
    {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N)
    (f g : FullProcessState n L_idx → ℝ)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (hEq : ∀ w virt thin,
      f (stepFromCoins spec.linePts (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) w virt thin) =
      g (stepFromCoins spec.linePts (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) w virt thin)) :
    (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
        (pathFiltration (FullProcessState n L_idx) N) k
        (fun ω' => f (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) ω =
    (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
        (pathFiltration (FullProcessState n L_idx) N) k
        (fun ω' => g (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) ω := by
  rw [fullThreeBandKernel_oneStep_expect spec hk f ω hFiber hNotAb hNonempty,
      fullThreeBandKernel_oneStep_expect spec hk g ω hFiber hNotAb hNonempty]
  refine Finset.sum_congr rfl fun c _ => ?_
  apply congrArg (spec.pCell k c * ·)
  apply congrArg (HMul.hMul _)
  refine Finset.sum_congr rfl fun w _ => ?_
  refine Finset.sum_congr rfl fun virt _ => ?_
  apply congrArg (HMul.hMul _)
  refine Finset.sum_congr rfl fun thin _ => ?_
  apply congrArg (HMul.hMul _)
  exact hEq w virt thin

/-- **Two-Sided Adapted Zero-State Band-1 Block Concentration Tail (`concrete_band1_blocks_zero_twoSided_tail`)**:
    Applies `fullThreeBandKernel_oneStep_parallelBlock_mgf_le` to the adapted subset `S_0(st) ⊆ S_r`
    at every step `j < I`, proving the exact two-sided maximal exponential tail for `(m - Z_k) - Z_pred`! -/
theorem concrete_band1_blocks_zero_twoSided_tail {n N : ℕ} {C L_idx ι : Type*}
    [Fintype L_idx] [Fintype ι]
    (spec : ThreeBandSpec n C L_idx)
    (q_lo : ℕ → C → ℝ)
    (hQLoPos : ∀ k c, c ∈ spec.A_cur k → 0 < q_lo k c)
    (rExtra : FailureRule (FullProcessState n L_idx) N)
    (S : ι → Finset L_idx)
    (hDisj : ∀ r : ι, ∀ l₁ ∈ S r, ∀ l₂ ∈ S r, l₁ ≠ l₂ →
      Disjoint (spec.linePts l₁) (spec.linePts l₂))
    {a V : ℝ} (ha : 0 < a) (hV : 0 < V) :
    let rGlo := orFailureRule (ruleGloOpenLower spec q_lo)
                  (orFailureRule (ruleGloBand1Slack spec)
                    (orFailureRule (ruleGloTargetLeOne spec) rExtra))
    let I := prefixStop rGlo
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
    μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
        a ≤ |(((S r).card : ℝ) - band1BlockZeroCount (S r) k ω) -
              band1BlockZeroPred spec (S r) k ω| ∧
        band1BlockZeroPred spec (S r) k ω ≤ V) ≤
      2 * (Fintype.card ι : ℝ) * Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) := by
  intro rGlo I μ
  let ℱ := pathFiltration (FullProcessState n L_idx) N
  have hIAdapt : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (j < I ω)) := by
    intro j hj ω₁ ω₂ hEq
    have hLe : I ω₁ ≤ j ↔ I ω₂ ≤ j :=
      decide_eq_decide.mp (prefixStop_le_isMeasurable hj.le rGlo ω₁ ω₂ hEq)
    exact decide_eq_decide.mpr (by omega)
  have hILeEmp : ∀ ω, I ω ≤ I_emptyActive spec ω := fun ω => by
    have h1 : I ω ≤ I_glo_openLowerBound spec q_lo ω := by
      dsimp only [I, rGlo]
      rw [prefixStop_orFailureRule, prefixStop_ruleGloOpenLower_eq]
      exact min_le_left _ _
    exact le_trans h1 (I_glo_openLowerBound_le_I_emptyActive spec q_lo hQLoPos ω)
  have hSlackOfLtI : ∀ (j : ℕ) (hj : j < N), ∀ ω, j < I ω →
      ∀ l : L_idx, ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).lineState l).1 < 2 →
        realHitProb (spec.A_cur j) (spec.pCell j)
          (fun c => (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c)
          (spec.linePts l) ≤ spec.targetRate j l ∧
        spec.targetRate j l ≤ 1 ∧
        realHitProb (spec.A_cur j) (spec.pCell j)
          (fun c => (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c)
          (spec.linePts l) < 1 := by
    intro j hj ω hjI l hlOpen
    have hNotBad : ¬ rGlo ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩
        (pathPrefix ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) := by
      intro hBad
      have hLe : I ω ≤ j := (firstFailure_le_iff _ ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).mpr
        ⟨⟨j, lt_trans hj (Nat.lt_succ_self N)⟩, le_rfl, hBad⟩
      omega
    have hEqPt : pathPrefix ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ (Fin.last j) =
        ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ := by unfold pathPrefix; congr 1
    have hNotSlack : ¬ (spec.targetRate j l <
        realHitProb (spec.A_cur j) (spec.pCell j)
          (fun c => (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c) (spec.linePts l) ∨
        1 ≤ realHitProb (spec.A_cur j) (spec.pCell j)
          (fun c => (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c) (spec.linePts l)) := by
      intro hBad
      apply hNotBad; right; left
      refine ⟨hj, l, ?_, ?_⟩
      · simpa [hEqPt] using hlOpen
      · simpa [hEqPt] using hBad
    have hNotGt1 : ¬ (1 < spec.targetRate j l) := by
      intro hBad
      apply hNotBad; right; right; left
      exact ⟨hj, l, by simpa [hEqPt] using hlOpen, hBad⟩
    push Not at hNotSlack hNotGt1
    exact ⟨hNotSlack.1, hNotGt1, hNotSlack.2⟩
  have hSingleBlock : ∀ r : ι,
      μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧
          a ≤ |(((S r).card : ℝ) - band1BlockZeroCount (S r) k ω) -
                band1BlockZeroPred spec (S r) k ω| ∧
          band1BlockZeroPred spec (S r) k ω ≤ V) ≤
        2 * Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) := by
    intro r
    let X : ℕ → (Fin (N + 1) → FullProcessState n L_idx) → ℝ :=
      fun k ω => band1BlockZeroCount (S r) 0 ω - band1BlockZeroCount (S r) k ω
    let W : ℕ → (Fin (N + 1) → FullProcessState n L_idx) → ℝ :=
      fun j ω => if hj : j < N then
        ∑ l ∈ S r, if (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).lineState l = 0 then spec.targetRate j l else 0
      else 0
    have hX0 : ∀ ω, X 0 ω = 0 := fun ω => sub_self _
    have hXAdapt : ∀ k ≤ N, IsMeasurable ℱ k (X k) := by
      intro k hk ω₁ ω₂ hEq
      have hAtK := agree_of_pathFiltration_eq hk hEq ⟨k, Nat.lt_succ_of_le hk⟩ le_rfl
      have hAt0 := agree_of_pathFiltration_eq hk hEq ⟨0, Nat.zero_lt_succ N⟩ (Nat.zero_le k)
      dsimp only [X, band1BlockZeroCount]
      rw [dif_pos hk, dif_pos hk, dif_pos (Nat.zero_le N), dif_pos (Nat.zero_le N), hAtK, hAt0]
    have hWAdapt : ∀ j < N, IsMeasurable ℱ j (W j) := by
      intro j hj ω₁ ω₂ hEq
      have hAtJ := agree_of_pathFiltration_eq hj.le hEq ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ le_rfl
      dsimp only [W]; rw [dif_pos hj, dif_pos hj, hAtJ]
    have hPredEq : ∀ k ≤ N, ∀ ω, band1BlockZeroPred spec (S r) k ω = ∑ j ∈ Finset.range k, W j ω :=
      fun _ _ _ => rfl
    have hPredAdapt : ∀ k ≤ N, IsMeasurable ℱ k (fun ω => band1BlockZeroPred spec (S r) k ω) := by
      intro k hk ω₁ ω₂ hEq
      dsimp only
      rw [hPredEq k hk, hPredEq k hk]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjLt := Finset.mem_range.mp hj
      exact isMeasurable_mono hjLt.le (hWAdapt j (lt_of_lt_of_le hjLt hk)) ω₁ ω₂ hEq
    -- Key step: apply `fullThreeBandKernel_oneStep_parallelBlock_mgf_le` to adapted subset `S0 = (S r).filter (lineState = 0)`!
    have hMGFAll : ∀ θ : ℝ, ∀ j < N, ∀ ω, j < I ω →
        μ.condExp ℱ j (fun ω' => Real.exp (θ * (X (j + 1) ω' - X j ω'))) ω ≤
          Real.exp ((Real.exp θ - 1) * W j ω) := by
      intro θ j hj ω hjI
      by_cases hFib : μ.fiberProb ℱ j ω = 0
      · unfold FinProbSpace.condExp; rw [if_pos hFib]; exact (Real.exp_pos _).le
      · -- Extract positive-probability path in the same fiber to get `aborted = false` & nonempty active cells!
        obtain ⟨ω₀, hHist, hPos₀⟩ : ∃ ω₀, ℱ.hist j ω₀ = ℱ.hist j ω ∧ 0 < μ.prob ω₀ := by
          by_contra hNone; push Not at hNone; apply hFib
          unfold FinProbSpace.fiberProb
          refine Finset.sum_eq_zero fun ω₀ _ => ?_
          by_cases hH : ℱ.hist j ω₀ = ℱ.hist j ω
          · simp [hH, le_antisymm (hNone ω₀ hH) (μ.prob_nonneg ω₀)]
          · simp [hH]
        have hStInv₀ := fullThreeBandKernel_stateInvariant_of_prob_pos spec ω₀ hPos₀
        have hAgree : ∀ (m : ℕ) (hm : m ≤ j), ω₀ ⟨m, lt_trans (lt_of_le_of_lt hm hj) (Nat.lt_succ_self N)⟩ =
            ω ⟨m, lt_trans (lt_of_le_of_lt hm hj) (Nat.lt_succ_self N)⟩ := fun m hm =>
          agree_of_pathFiltration_eq hj.le hHist ⟨m, lt_trans (lt_of_le_of_lt hm hj) (Nat.lt_succ_self N)⟩ hm
        have hNonempAll : ∀ (m : ℕ) (hm : m ≤ j), ∀ c ∈ spec.A_cur m,
            ((ω ⟨m, lt_trans (lt_of_le_of_lt hm hj) (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0 := by
          intro m hm c hc h0
          have hmN : m < N := lt_of_le_of_lt hm hj
          have hEmpLe : I_emptyActive spec ω ≤ m := by
            unfold I_emptyActive
            have hEx : ∃ k' : Fin N, ∃ c' ∈ spec.A_cur k'.1, ((ω k'.castSucc).openSet ∩ spec.cellPts c').card = 0 :=
              ⟨⟨m, hmN⟩, c, hc, h0⟩
            rw [dif_pos hEx]
            exact Fin.le_iff_val_le_val.mp (Finset.min'_le _ (⟨m, hmN⟩ : Fin N)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc, h0⟩))
          have hILe : I ω ≤ I_emptyActive spec ω := hILeEmp ω; omega
        have hNotAbInd : ∀ (m : ℕ) (hm : m ≤ j),
            (ω₀ ⟨m, lt_trans (lt_of_le_of_lt hm hj) (Nat.lt_succ_self N)⟩).aborted = false := by
          intro m
          induction m with
          | zero =>
            intro _
            have h0 : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := rfl
            rw [h0, hStInv₀.1]; rfl
          | succ m' ih =>
            intro hm
            have hm'Lt : m' < j := Nat.lt_of_succ_le hm
            have hm'N : m' < N := lt_trans hm'Lt hj
            have hStepPos : 0 < fullThreeBandTrans spec m'
                (ω₀ ⟨m', lt_trans hm'N (Nat.lt_succ_self N)⟩)
                (ω₀ ⟨m' + 1, Nat.succ_lt_succ hm'N⟩) := by
              by_contra hle
              have h0 : (fullThreeBandKernel spec).trans m'
                  (ω₀ ⟨m', lt_trans hm'N (Nat.lt_succ_self N)⟩)
                  (ω₀ ⟨m' + 1, Nat.succ_lt_succ hm'N⟩) = 0 :=
                le_antisymm (not_lt.mp hle) ((fullThreeBandKernel spec).nonneg m' _ _)
              have hProd0 : ∏ i : Fin N, (fullThreeBandKernel spec).trans i.1 (ω₀ i.castSucc) (ω₀ i.succ) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ (⟨m', hm'N⟩ : Fin N)) h0
              have hw0 : μ.prob ω₀ = 0 := by
                change pathWeight (fullThreeBandKernel spec) (initFullState n L_idx) N ω₀ = 0
                unfold pathWeight; rw [hProd0, mul_zero]
              linarith
            exact fullThreeBandTrans_not_aborted_of_active_nonempty spec m' _ _
              (ih hm'Lt.le) (fun c hc => by rw [hAgree m' hm'Lt.le]; exact hNonempAll m' hm'Lt.le c hc) hStepPos
        have hNotAb : (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).aborted = false := by
          rw [← hAgree j le_rfl]; exact hNotAbInd j le_rfl
        have hNonemp := hNonempAll j le_rfl
        set st := ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩
        set S0 : Finset L_idx := (S r).filter fun l => st.lineState l = 0
        have hDisj0 : ∀ l₁ ∈ S0, ∀ l₂ ∈ S0, l₁ ≠ l₂ → Disjoint (spec.linePts l₁) (spec.linePts l₂) :=
          fun l₁ h1 l₂ h2 hne => hDisj r l₁ (Finset.mem_filter.mp h1).1 l₂ (Finset.mem_filter.mp h2).1 hne
        -- Show `condExp` of `exp(θ (X(j+1) - X j))` equals `condExp` of `exp(θ (∑_{S0} next - ∑_{S0} st))`!
        let fZ : FullProcessState n L_idx → ℝ := fun next =>
          Real.exp (θ * (((S r).filter fun l => st.lineState l = 0).card -
                         ((S r).filter fun l => next.lineState l = 0).card))
        let fT : FullProcessState n L_idx → ℝ := fun next =>
          Real.exp (θ * ((∑ l ∈ S0, ((next.lineState l).1 : ℝ)) -
                         (∑ l ∈ S0, ((st.lineState l).1 : ℝ))))
        have hCondZ : μ.condExp ℱ j (fun ω' => Real.exp (θ * (X (j + 1) ω' - X j ω'))) ω =
            μ.condExp ℱ j (fun ω' => fZ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)) ω := by
          unfold FinProbSpace.condExp
          rw [ite_eq_right_iff.mpr fun h => absurd h hFib, ite_eq_right_iff.mpr fun h => absurd h hFib]
          apply congrArg (· / μ.fiberProb ℱ j ω)
          refine Finset.sum_congr rfl fun ω' _ => ?_
          by_cases hH : ℱ.hist j ω' = ℱ.hist j ω
          · have hAtJ : ω' ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ = st :=
              agree_of_pathFiltration_eq hj.le hH ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ le_rfl
            rw [ite_eq_left_iff.mpr fun h => absurd hH h, ite_eq_left_iff.mpr fun h => absurd hH h]
            apply congrArg (μ.prob ω' * ·)
            apply congrArg Real.exp
            apply congrArg (θ * ·)
            dsimp only [X, band1BlockZeroCount]
            simp only [Nat.succ_le_of_lt hj, hj.le, Nat.zero_le, ↓reduceDIte, hAtJ]
            ring
          · rw [ite_eq_right_iff.mpr fun h => absurd h hH, ite_eq_right_iff.mpr fun h => absurd h hH]
        have hCondEqT : μ.condExp ℱ j (fun ω' => fZ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)) ω =
            μ.condExp ℱ j (fun ω' => fT (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)) ω :=
          fullThreeBandKernel_oneStep_expect_congr spec hj fZ fT ω hFib hNotAb hNonemp
            fun w virt thin => by
              dsimp only [fZ, fT]
              rw [stepFromCoins_zeroCount_drop spec.linePts (S r) st w virt thin]
        have hBlockTargetEq : blockOpenTargetSum spec S0 j st = W j ω := by
          unfold blockOpenTargetSum
          dsimp only [W, S0]
          rw [dif_pos hj, Finset.sum_filter]
          refine Finset.sum_congr rfl fun l _ => ?_
          change (if st.lineState l = 0 then if (st.lineState l).1 < 2 then spec.targetRate j l else 0 else 0) =
            if st.lineState l = 0 then spec.targetRate j l else 0
          by_cases h0 : st.lineState l = 0
          · have hOpen : (st.lineState l).1 < 2 := by rw [h0]; decide
            simp [h0, hOpen]
          · simp [h0]
        rw [hCondZ, hCondEqT, ← hBlockTargetEq]
        exact fullThreeBandKernel_oneStep_parallelBlock_mgf_le spec hj S0 hDisj0 θ ω
          hFib hNotAb hNonemp (fun l _ hlO => hSlackOfLtI j hj ω hjI l hlO)
    have hInitOnSupport : ∀ ω, 0 < μ.prob ω → band1BlockZeroCount (S r) 0 ω = ((S r).card : ℝ) := by
      intro ω hPos
      have hInit := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hPos).1
      unfold band1BlockZeroCount
      rw [dif_pos (Nat.zero_le N)]
      have h0 : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := rfl
      rw [h0, hInit]
      have hAll : (S r).filter (fun l => (initFullState n L_idx).lineState l = 0) = S r :=
        Finset.filter_true_of_mem fun _ _ => rfl
      rw [hAll]
    have hSplit : μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧
          a ≤ |(((S r).card : ℝ) - band1BlockZeroCount (S r) k ω) -
                band1BlockZeroPred spec (S r) k ω| ∧
          band1BlockZeroPred spec (S r) k ω ≤ V) ≤
        μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧
          a ≤ X k ω - band1BlockZeroPred spec (S r) k ω ∧ band1BlockZeroPred spec (S r) k ω ≤ V) +
        μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧
          a ≤ band1BlockZeroPred spec (S r) k ω - X k ω ∧ band1BlockZeroPred spec (S r) k ω ≤ V) := by
      have hSub : μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧
            a ≤ |(((S r).card : ℝ) - band1BlockZeroCount (S r) k ω) -
                  band1BlockZeroPred spec (S r) k ω| ∧
            band1BlockZeroPred spec (S r) k ω ≤ V) ≤
          μ.probOf (fun ω =>
            (∃ k ≤ N, k ≤ I ω ∧ a ≤ X k ω - band1BlockZeroPred spec (S r) k ω ∧
              band1BlockZeroPred spec (S r) k ω ≤ V) ∨
            (∃ k ≤ N, k ≤ I ω ∧ a ≤ band1BlockZeroPred spec (S r) k ω - X k ω ∧
              band1BlockZeroPred spec (S r) k ω ≤ V)) := by
        unfold FinProbSpace.probOf
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases hPos : 0 < μ.prob ω
        · have hXEq : ∀ k, X k ω = ((S r).card : ℝ) - band1BlockZeroCount (S r) k ω := fun k => by
            dsimp only [X]; rw [hInitOnSupport ω hPos]
          by_cases hL : ∃ k ≤ N, k ≤ I ω ∧
              a ≤ |(((S r).card : ℝ) - band1BlockZeroCount (S r) k ω) -
                    band1BlockZeroPred spec (S r) k ω| ∧
              band1BlockZeroPred spec (S r) k ω ≤ V
          · obtain ⟨k, hkN, hkI, hAbs, hPV⟩ := hL
            have hR : (∃ k ≤ N, k ≤ I ω ∧ a ≤ X k ω - band1BlockZeroPred spec (S r) k ω ∧
                  band1BlockZeroPred spec (S r) k ω ≤ V) ∨
                (∃ k ≤ N, k ≤ I ω ∧ a ≤ band1BlockZeroPred spec (S r) k ω - X k ω ∧
                  band1BlockZeroPred spec (S r) k ω ≤ V) := by
              rw [le_abs] at hAbs
              rcases hAbs with h1 | h2
              · left; exact ⟨k, hkN, hkI, by rw [hXEq k]; exact h1, hPV⟩
              · right; exact ⟨k, hkN, hkI, by rw [hXEq k]; linarith, hPV⟩
            have hL' : ∃ k ≤ N, k ≤ I ω ∧
                a ≤ |(((S r).card : ℝ) - band1BlockZeroCount (S r) k ω) -
                      band1BlockZeroPred spec (S r) k ω| ∧
                band1BlockZeroPred spec (S r) k ω ≤ V := ⟨k, hkN, hkI, hAbs, hPV⟩
            simp [hL', hR]
          · simp [hL]; split_ifs <;> linarith [μ.prob_nonneg ω]
        · simp [le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω)]
      exact le_trans hSub (μ.probOf_or_le _ _)
    have hUpper : μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧
          a ≤ X k ω - band1BlockZeroPred spec (S r) k ω ∧ band1BlockZeroPred spec (S r) k ω ≤ V) ≤
        Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) := by
      set t : ℝ := a / V
      have htPos : 0 < t := div_pos ha hV
      set θ : ℝ := Real.log (1 + t)
      have hExpSub : Real.exp θ - 1 = t := by
        have := Real.exp_log (by linarith : (0 : ℝ) < 1 + t); linarith
      have hθPos : 0 < θ := Real.log_pos (by linarith)
      have hRate := freedman_rate_func_ge htPos.le
      have hCLe : a ^ 2 / (2 * (V + a / 3)) ≤ V * ((1 + t) * Real.log (1 + t) - t) := by
        have h1 : V * (t ^ 2 / (2 * (1 + t / 3))) = a ^ 2 / (2 * (V + a / 3)) := by
          dsimp only [t]; field_simp [hV.ne']
        rw [← h1]; exact mul_le_mul_of_nonneg_left hRate hV.le
      refine exp_chernoff_supermartingale_max μ ℱ N I hIAdapt X W hX0 hXAdapt hWAdapt
        (fun k ω => a ≤ X k ω - band1BlockZeroPred spec (S r) k ω ∧ band1BlockZeroPred spec (S r) k ω ≤ V)
        (fun k hk ω₁ ω₂ hEq => by
          dsimp only
          have hP : band1BlockZeroPred spec (S r) k ω₁ = band1BlockZeroPred spec (S r) k ω₂ :=
            hPredAdapt k hk ω₁ ω₂ hEq
          rw [hXAdapt k hk ω₁ ω₂ hEq, hP])
        θ (Real.exp θ - 1) (a ^ 2 / (2 * (V + a / 3))) (hMGFAll θ) ?_
      intro k hkN ω _ ⟨hDiff, hPV⟩
      rw [← hPredEq k hkN ω, hExpSub]
      have hLin : θ - t ≤ 0 := by
        have hLog := Real.log_le_log (by linarith) (by linarith [Real.add_one_le_exp t] : 1 + t ≤ Real.exp t)
        rw [Real.log_exp] at hLog; exact sub_nonpos.mpr hLog
      have hId : θ * a + (θ - t) * V = V * ((1 + t) * Real.log (1 + t) - t) := by
        dsimp only [θ, t]; field_simp [hV.ne']; ring
      nlinarith [hDiff, hPV, hθPos, hLin, hId, hCLe]
    have hLower : μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧
          a ≤ band1BlockZeroPred spec (S r) k ω - X k ω ∧ band1BlockZeroPred spec (S r) k ω ≤ V) ≤
        Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) := by
      set u : ℝ := a / V
      have huPos : 0 < u := div_pos ha hV
      set θ : ℝ := -u
      have hQuad := exp_neg_sub_one_add_le_half_sq huPos.le
      have hCLe : a ^ 2 / (2 * (V + a / 3)) ≤ a ^ 2 / (2 * V) :=
        div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) (by linarith)
      have hTailV := exp_chernoff_supermartingale_max μ ℱ N I hIAdapt X W hX0 hXAdapt hWAdapt
        (fun k ω => a ≤ band1BlockZeroPred spec (S r) k ω - X k ω ∧ band1BlockZeroPred spec (S r) k ω ≤ V)
        (fun k hk ω₁ ω₂ hEq => by
          dsimp only
          have hP : band1BlockZeroPred spec (S r) k ω₁ = band1BlockZeroPred spec (S r) k ω₂ :=
            hPredAdapt k hk ω₁ ω₂ hEq
          rw [hXAdapt k hk ω₁ ω₂ hEq, hP])
        θ (Real.exp θ - 1) (a ^ 2 / (2 * V)) (hMGFAll θ) (by
          intro k hkN ω hkI ⟨hDiff, hPV⟩
          rw [← hPredEq k hkN ω]
          have hWNN : 0 ≤ band1BlockZeroPred spec (S r) k ω := by
            unfold band1BlockZeroPred
            refine Finset.sum_nonneg fun j hj => ?_
            have hjLt := Finset.mem_range.mp hj
            have hjN := lt_of_lt_of_le hjLt hkN
            rw [dif_pos hjN]
            refine Finset.sum_nonneg fun l _ => ?_
            by_cases hl0 : (ω ⟨j, lt_trans hjN (Nat.lt_succ_self N)⟩).lineState l = 0
            · rw [if_pos hl0]
              have hlO : ((ω ⟨j, lt_trans hjN (Nat.lt_succ_self N)⟩).lineState l).1 < 2 := by rw [hl0]; decide
              have hSl := hSlackOfLtI j hjN ω (lt_of_lt_of_le hjLt hkI) l hlO
              have hR0 := (realHitProb_bounds (spec.A_cur j) (spec.pCell j)
                (fun c => (ω ⟨j, lt_trans hjN (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c)
                (spec.linePts l) (spec.hp0 j) (spec.hpSum j).le).1
              linarith [hSl.1]
            · rw [if_neg hl0]
          have hTerm1 : u * a ≤ (-u) * (X k ω - band1BlockZeroPred spec (S r) k ω) := by nlinarith
          have hTerm2 : (Real.exp (-u) - 1 + u) * band1BlockZeroPred spec (S r) k ω ≤ (u ^ 2 / 2) * V :=
            mul_le_mul hQuad hPV hWNN (by positivity)
          have hAlg : θ * X k ω - (Real.exp θ - 1) * band1BlockZeroPred spec (S r) k ω =
              (-u) * (X k ω - band1BlockZeroPred spec (S r) k ω) -
              (Real.exp (-u) - 1 + u) * band1BlockZeroPred spec (S r) k ω := by dsimp only [θ]; ring
          have hId : u * a - (u ^ 2 / 2) * V = a ^ 2 / (2 * V) := by
            dsimp only [u]; field_simp [hV.ne']; ring
          linarith)
      exact le_trans hTailV (Real.exp_le_exp.mpr (by linarith))
    linarith
  calc μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
          a ≤ |(((S r).card : ℝ) - band1BlockZeroCount (S r) k ω) -
                band1BlockZeroPred spec (S r) k ω| ∧
          band1BlockZeroPred spec (S r) k ω ≤ V)
      ≤ ∑ r : ι, μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧
          a ≤ |(((S r).card : ℝ) - band1BlockZeroCount (S r) k ω) -
                band1BlockZeroPred spec (S r) k ω| ∧
          band1BlockZeroPred spec (S r) k ω ≤ V) := μ.probOf_exists_univ_le _
    _ ≤ ∑ _r : ι, (2 * Real.exp (-(a ^ 2 / (2 * (V + a / 3))))) :=
        Finset.sum_le_sum fun r _ => hSingleBlock r
    _ = 2 * (Fintype.card ι : ℝ) * Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ### 4. Complete Concrete `I_ext(i)` / Lemma 4.4(i) Band-1 ODE Block-Tracking First-Failure Tail -/

/-- Exact Section 4.2 block-uniform zero-state compensator identity on `concretePaperSpec`. -/
theorem band1BlockZeroPred_concretePaperSpec_eq
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (hLowMax : ℕ → ℝ) (pSub : ℕ → (Fin n × Fin n) → ℝ)
    (d : PaperBand1DirIdx R0) (b : ℤ) (k : ℕ)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpec hn R0 M_dir RB2 hLowMax pSub
    let blk := paperBand1Block n R0 M_dir d b
    band1BlockZeroPred spec blk k ω =
      ∑ j ∈ Finset.range k,
        if hj : j < N then
          band1BlockZeroCount blk j ω * band1BlockTargetRate M_dir n j d.1 b
        else 0 := by
  intro N spec blk
  unfold band1BlockZeroPred
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j < N
  · rw [dif_pos hj, dif_pos hj]
    unfold band1BlockZeroCount
    rw [dif_pos hj.le]
    have hCong : ∀ l ∈ blk,
        (if (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).lineState l = 0 then spec.targetRate j l else 0) =
        (if (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).lineState l = 0 then
          band1BlockTargetRate M_dir n j d.1 b else 0) := by
      intro l hl
      have hMem := (Finset.mem_filter.mp hl).2
      have hEq : spec.targetRate j l = band1BlockTargetRate M_dir n j d.1 b :=
        concreteTargetRateGen_eq_on_block (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          (certStageOfStep n) M_dir n R0 j hMem.1 hMem.2
      rw [hEq]
    rw [Finset.sum_congr rfl hCong, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  · rw [dif_neg hj, dif_neg hj]

/-- **Deterministic Band-1 Block ODE Comparison on `concretePaperSpec` (`concretePaperSpec_band1_ode_deterministic`)**:
    Whenever both martingale residuals `|T_j - B_pred|` and `|(m - Z_j) - Z_pred|` stay `< a`
    through step `k₀ ≤ N` on a positive-probability path, the closed-form Band-1 ODE deviations
    obey `|Z_k - m β₀(t_k)| + |T_k - m Λ_k| ≤ (2 a + E_eul) * exp(2 N Q)` for ALL `k ≤ k₀`! -/
theorem concretePaperSpec_band1_ode_deterministic
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (hLowMax : ℕ → ℝ) (pSub : ℕ → (Fin n × Fin n) → ℝ)
    (d : PaperBand1DirIdx R0) (b : ℤ)
    {c L a : ℝ} (hc : 0 < c) (hL : 0 < L) (ha : 0 ≤ a)
    (hCapN : band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d.1 b ≤ 2 - c)
    (hRateLe : ∀ j < Nat.floor (certMass * (n : ℝ)),
      band1TildeLambda M_dir (certStageOfStep n j) d.1 b ≤ L)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hInit : ω 0 = initFullState n (PaperBand1LineIdx n R0))
    {k₀ : ℕ} (hk₀ : k₀ ≤ Nat.floor (certMass * (n : ℝ)))
    (hMT : ∀ j ≤ k₀,
      |band1BlockCount (paperBand1Block n R0 M_dir d b) j ω -
        band1BlockPred (concretePaperSpec hn R0 M_dir RB2 hLowMax pSub)
          (paperBand1Block n R0 M_dir d b) j ω| ≤ a)
    (hMZ : ∀ j ≤ k₀,
      |(((paperBand1Block n R0 M_dir d b).card : ℝ) -
          band1BlockZeroCount (paperBand1Block n R0 M_dir d b) j ω) -
        band1BlockZeroPred (concretePaperSpec hn R0 M_dir RB2 hLowMax pSub)
          (paperBand1Block n R0 M_dir d b) j ω| ≤ a) :
    let N := Nat.floor (certMass * (n : ℝ))
    let blk := paperBand1Block n R0 M_dir d b
    let m : ℝ := (blk.card : ℝ)
    let Q : ℝ := (2 * L / c) / (n : ℝ)
    let E_eul : ℝ := m * (N : ℝ) * (2 * (L / (n : ℝ)) ^ 2 / c)
    ∀ k ≤ k₀,
      |band1BlockZeroCount blk k ω -
          m * beta0Of (band1ParamOfLoad (band1CumLoadStep M_dir n k d.1 b))| +
      |band1BlockCount blk k ω - m * band1CumLoadStep M_dir n k d.1 b| ≤
        (2 * a + E_eul) * Real.exp ((N : ℝ) * (2 * Q)) := by
  intro N blk m Q E_eul k hk
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmNN : 0 ≤ m := Nat.cast_nonneg _
  set Λ : ℕ → ℝ := fun j => band1CumLoadStep M_dir n j d.1 b
  set u : ℕ → ℝ := fun j => band1ParamOfLoad (Λ j)
  set q : ℕ → ℝ := fun j => band1BlockTargetRate M_dir n j d.1 b
  set tilde : ℕ → ℝ := fun j => band1TildeLambda M_dir (certStageOfStep n j) d.1 b
  have hΛStep : ∀ j : ℕ, Λ (j + 1) = Λ j + tilde j / (n : ℝ) := fun j => by
    dsimp only [Λ, tilde]
    unfold band1CumLoadStep band1CumLoadStepGen band1TildeLambda
    rw [Finset.sum_range_succ, mul_add]; ring
  have hΛMono : Monotone Λ := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step m' _ ih =>
      rw [hΛStep]
      have hP : 0 < tilde m' := band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        M_dir (certStageOfStep n m') d.1 b
      linarith [div_pos hP hnPos]
  have hΛBd : ∀ j ≤ N, 0 ≤ Λ j ∧ Λ j ≤ 2 - c := fun j hj =>
    ⟨band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _, le_trans (hΛMono hj) hCapN⟩
  have huSpec : ∀ j ≤ N, 0 ≤ u j ∧ band1Cap (u j) = 2 - Λ j := fun j hj =>
    band1ParamOfLoad_spec (hΛBd j hj).1 (by linarith [(hΛBd j hj).2])
  have hβLower : ∀ j ≤ N, c / 2 ≤ betaTotOf (u j) := fun j hj => by
    have hS := huSpec j hj
    have hProd : 0 ≤ u j * Real.exp (-(u j)) := mul_nonneg hS.1 (Real.exp_pos _).le
    have hCmp : band1Cap (u j) ≤ 2 * betaTotOf (u j) := by unfold band1Cap betaTotOf; nlinarith
    linarith [(hΛBd j hj).2]
  have hqMulβ : ∀ j < N, q j * betaTotOf (u j) = tilde j / (n : ℝ) := fun j hj => by
    have hβPos : 0 < betaTotOf (u j) := lt_of_lt_of_le (by positivity) (hβLower j hj.le)
    have hβNe : betaTotOf (band1ParamOfLoad (band1CumLoadStepGen (gridTreeGet certStageGrid)
        (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 b)) ≠ 0 := hβPos.ne'
    dsimp only [q, tilde, u, Λ]
    unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen band1TildeLambda
      band1CumLoadStep
    field_simp [hβNe, hnPos.ne']
  have hqBd : ∀ j < N, 0 ≤ q j ∧ q j ≤ Q := fun j hj => by
    have hβ := hβLower j hj.le
    have hc2 : 0 < c / 2 := by positivity
    have hβPos : 0 < betaTotOf (u j) := lt_of_lt_of_le hc2 hβ
    have hT0 : 0 < tilde j := band1TildeLambdaGen_pos _ _ _ _ _ _
    have hTL : tilde j ≤ L := hRateLe j hj
    have hDiv : tilde j / betaTotOf (u j) ≤ 2 * L / c := by
      have h1 := (div_le_div_of_nonneg_right hTL hβPos.le).trans (div_le_div_of_nonneg_left hL.le hc2 hβ)
      have hEq : L / (c / 2) = 2 * L / c := by ring
      linarith
    have hqEq : q j = (tilde j / betaTotOf (u j)) / (n : ℝ) := by
      dsimp only [q, tilde, u, Λ]
      unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen band1TildeLambda
        band1CumLoadStep
      field_simp [hβPos.ne', hnPos.ne']
    rw [hqEq]
    exact ⟨div_nonneg (div_nonneg hT0.le hβPos.le) hnPos.le,
           div_le_div_of_nonneg_right hDiv hnPos.le⟩
  -- Exact step Euler error for `β₀(u j)` via `beta0_euler_error_load`!
  let eulStep : ℕ → ℝ := fun j => beta0Of (u (j + 1)) - beta0Of (u j) + q j * beta0Of (u j)
  have hEulStepBd : ∀ j < N, 0 ≤ eulStep j ∧ eulStep j ≤ 2 * (L / (n : ℝ)) ^ 2 / c := by
    intro j hj
    have hSj := huSpec j hj.le
    have hSj1 := huSpec (j + 1) (Nat.succ_le_of_lt hj)
    have huLe : u j ≤ u (j + 1) := by
      by_contra hGt; push Not at hGt
      have hDec := band1Cap_strictAntiOn hSj1.1 hSj.1 hGt
      have hStepPos : 0 < tilde j / (n : ℝ) :=
        div_pos (band1TildeLambdaGen_pos _ _ _ _ _ _) hnPos
      rw [hSj.2, hSj1.2, hΛStep j] at hDec
      linarith
    have hCapJ1 : c ≤ band1Cap (u (j + 1)) := by
      rw [hSj1.2]; linarith [(hΛBd (j + 1) (Nat.succ_le_of_lt hj)).2]
    have hΔEq : band1Cap (u j) - band1Cap (u (j + 1)) = tilde j / (n : ℝ) := by
      rw [hSj.2, hSj1.2, hΛStep j]; ring
    have hDivEq : (band1Cap (u j) - band1Cap (u (j + 1))) / (1 + u j) = q j * beta0Of (u j) := by
      rw [hΔEq, ← hqMulβ j hj]
      unfold betaTotOf beta0Of
      have h1u : (1 + u j) ≠ 0 := by linarith [hSj.1]
      field_simp [h1u]
    have hEB := beta0_euler_error_load hSj.1 huLe hc hCapJ1
    dsimp only [eulStep]
    rw [← hDivEq]
    refine ⟨hEB.1, le_trans hEB.2 ?_⟩
    rw [hΔEq]
    apply div_le_div_of_nonneg_right _ hc.le
    have hT0 : 0 ≤ tilde j / (n : ℝ) :=
      div_nonneg (band1TildeLambdaGen_pos _ _ _ _ _ _).le hnPos.le
    have hTLe : tilde j / (n : ℝ) ≤ L / (n : ℝ) :=
      div_le_div_of_nonneg_right (hRateLe j hj) hnPos.le
    have hSq : (tilde j / (n : ℝ)) ^ 2 ≤ (L / (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hT0 hTLe 2
    linarith
  -- Truncated sequences for `block_tracking_from_hit_residuals` (frozen after `k₀`!)
  set spec := concretePaperSpec hn R0 M_dir RB2 hLowMax pSub
  let dZeroRaw : ℕ → ℝ := fun j => band1BlockZeroCount blk j ω - m * beta0Of (u j)
  let dHitsRaw : ℕ → ℝ := fun j => band1BlockCount blk j ω - m * Λ j
  let eZeroRaw : ℕ → ℝ := fun j =>
    -(((m - band1BlockZeroCount blk j ω) - band1BlockZeroPred spec blk j ω)) -
      m * ∑ i ∈ Finset.range j, eulStep i
  let eHitsRaw : ℕ → ℝ := fun j => band1BlockCount blk j ω - band1BlockPred spec blk j ω
  -- Verify exact identities for `j ≤ k₀`!
  have hZeroRec : ∀ j ≤ k₀, dZeroRaw j = eZeroRaw j - ∑ i ∈ Finset.range j, q i * dZeroRaw i := by
    intro j hj
    have hjN : j ≤ N := le_trans hj hk₀
    have hPredZ : band1BlockZeroPred spec blk j ω = ∑ i ∈ Finset.range j, q i * band1BlockZeroCount blk i ω := by
      rw [band1BlockZeroPred_concretePaperSpec_eq hn R0 M_dir RB2 hLowMax pSub d b j ω]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiN : i < N := lt_of_lt_of_le (Finset.mem_range.mp hi) hjN
      rw [dif_pos hiN]; dsimp only [q]; ring
    have hTel : ∑ i ∈ Finset.range j, (beta0Of (u (i + 1)) - beta0Of (u i)) =
        beta0Of (u j) - 1 := by
      rw [Finset.sum_range_sub (fun i => beta0Of (u i)) j]
      have hu0 : u 0 = 0 := by
        dsimp only [u, Λ]; unfold band1CumLoadStep; rw [band1CumLoadStepGen_zero]; exact band1ParamOfLoad_zero
      rw [hu0]; unfold beta0Of; simp
    have hEulExpand : m * ∑ i ∈ Finset.range j, eulStep i =
        m * beta0Of (u j) - m + ∑ i ∈ Finset.range j, q i * (m * beta0Of (u i)) := by
      dsimp only [eulStep]
      rw [Finset.sum_add_distrib, hTel, mul_add, Finset.mul_sum]
      have hMulSum : ∑ i ∈ Finset.range j, m * (q i * beta0Of (u i)) =
          ∑ i ∈ Finset.range j, q i * (m * beta0Of (u i)) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hMulSum]; ring
    have hSumSub : ∑ i ∈ Finset.range j, q i * dZeroRaw i =
        (∑ i ∈ Finset.range j, q i * band1BlockZeroCount blk i ω) -
        ∑ i ∈ Finset.range j, q i * (m * beta0Of (u i)) := by
      dsimp only [dZeroRaw]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    dsimp only [dZeroRaw, eZeroRaw]
    rw [hPredZ, hEulExpand, hSumSub]
    ring
  have hHitsRec : ∀ j ≤ k₀, dHitsRaw j = eHitsRaw j - ∑ i ∈ Finset.range j, q i * (dZeroRaw i + dHitsRaw i) := by
    intro j hj
    have hjN : j ≤ N := le_trans hj hk₀
    have hPredT : band1BlockPred spec blk j ω = ∑ i ∈ Finset.range j, q i * band1BlockOpenCount blk i ω := by
      rw [band1BlockPred_concretePaperSpec_eq hn R0 M_dir RB2 hLowMax pSub d b j ω]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiN : i < N := lt_of_lt_of_le (Finset.mem_range.mp hi) hjN
      rw [dif_pos hiN]; unfold band1BlockOpenCount; rw [dif_pos hiN.le]; dsimp only [q]; ring
    have hRefSum : m * Λ j = ∑ i ∈ Finset.range j, q i * (m * betaTotOf (u i)) := by
      have hTelΛ : ∀ r : ℕ, Λ r = ∑ i ∈ Finset.range r, tilde i / (n : ℝ) := fun r => by
        induction r with
        | zero => dsimp only [Λ]; unfold band1CumLoadStep; simp [band1CumLoadStepGen_zero]
        | succ r ih => rw [Finset.sum_range_succ, hΛStep r, ih]
      rw [hTelΛ j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiN : i < N := lt_of_lt_of_le (Finset.mem_range.mp hi) hjN
      rw [← hqMulβ i hiN]; ring
    have hOpenDiff : ∀ i < j, band1BlockOpenCount blk i ω - m * betaTotOf (u i) = -(dZeroRaw i + dHitsRaw i) := by
      intro i hi
      have hiN : i ≤ N := le_trans (Nat.le_of_lt hi) hjN
      rw [band1Block_open_eq blk hiN ω]
      have hCapEq : beta0Of (u i) + betaTotOf (u i) = 2 - Λ i := by
        have hS := (huSpec i hiN).2
        unfold band1Cap at hS; unfold beta0Of betaTotOf; linarith
      dsimp only [dZeroRaw, dHitsRaw]
      nlinarith
    have hSumDiff : ∑ i ∈ Finset.range j, q i * (dZeroRaw i + dHitsRaw i) =
        m * Λ j - band1BlockPred spec blk j ω := by
      rw [hRefSum, hPredT, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiLt := Finset.mem_range.mp hi
      have hD := hOpenDiff i hiLt
      linarith [show q i * (m * betaTotOf (u i)) - q i * band1BlockOpenCount blk i ω =
        -(q i * (band1BlockOpenCount blk i ω - m * betaTotOf (u i))) by ring,
        congrArg (q i * ·) hD]
    dsimp only [dHitsRaw, eHitsRaw]
    linarith
  -- Extend frozen beyond `k₀` for `block_tracking_from_hit_residuals`!
  let q' : ℕ → ℝ := fun j => if j < k₀ then q j else 0
  let dZero' : ℕ → ℝ := fun j => if j ≤ k₀ then dZeroRaw j else dZeroRaw k₀
  let dHits' : ℕ → ℝ := fun j => if j ≤ k₀ then dHitsRaw j else dHitsRaw k₀
  let eZero' : ℕ → ℝ := fun j => if j ≤ k₀ then eZeroRaw j else eZeroRaw k₀
  let eHits' : ℕ → ℝ := fun j => if j ≤ k₀ then eHitsRaw j else eHitsRaw k₀
  have hQNN : 0 ≤ Q := by positivity
  have hq'Bd : ∀ j, 0 ≤ q' j ∧ q' j ≤ Q := fun j => by
    dsimp only [q']
    by_cases hj : j < k₀
    · rw [if_pos hj]; exact hqBd j (lt_of_lt_of_le hj hk₀)
    · rw [if_neg hj]; exact ⟨le_rfl, hQNN⟩
  have hSumFreeze : ∀ (f : ℕ → ℝ) (j : ℕ),
      (∑ i ∈ Finset.range j, q' i * (if i ≤ k₀ then f i else f k₀)) =
      ∑ i ∈ Finset.range (min j k₀), q i * f i := by
    intro f j
    by_cases hjk : j ≤ k₀
    · rw [min_eq_left hjk]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k₀ := lt_of_lt_of_le (Finset.mem_range.mp hi) hjk
      dsimp only [q']; rw [if_pos hik, if_pos hik.le]
    · have hkj : k₀ ≤ j := Nat.le_of_not_ge hjk
      rw [min_eq_right hkj, ← Finset.sum_range_add_sum_Ico _ hkj]
      have hTail0 : ∑ i ∈ Finset.Ico k₀ j, q' i * (if i ≤ k₀ then f i else f k₀) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hNot : ¬ (i < k₀) := by have := (Finset.mem_Ico.mp hi).1; omega
          dsimp only [q']; rw [if_neg hNot, zero_mul]
      rw [hTail0, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k₀ := Finset.mem_range.mp hi
      dsimp only [q']; rw [if_pos hik, if_pos hik.le]
  have hZ' : ∀ j, dZero' j = eZero' j - ∑ i ∈ Finset.range j, q' i * dZero' i := fun j => by
    dsimp only [dZero', eZero']
    rw [hSumFreeze dZeroRaw j]
    by_cases hj : j ≤ k₀
    · rw [if_pos hj, if_pos hj, min_eq_left hj]; exact hZeroRec j hj
    · rw [if_neg hj, if_neg hj, min_eq_right (Nat.le_of_not_ge hj)]; exact hZeroRec k₀ le_rfl
  have hH' : ∀ j, dHits' j = eHits' j - ∑ i ∈ Finset.range j, q' i * (dZero' i + dHits' i) := fun j => by
    have hComb : ∀ i, dZero' i + dHits' i =
        if i ≤ k₀ then (dZeroRaw i + dHitsRaw i) else (dZeroRaw k₀ + dHitsRaw k₀) := fun i => by
      dsimp only [dZero', dHits']; split_ifs <;> rfl
    simp_rw [hComb, hSumFreeze (fun i => dZeroRaw i + dHitsRaw i) j]
    dsimp only [dHits', eHits']
    by_cases hj : j ≤ k₀
    · rw [if_pos hj, if_pos hj, min_eq_left hj]; exact hHitsRec j hj
    · rw [if_neg hj, if_neg hj, min_eq_right (Nat.le_of_not_ge hj)]; exact hHitsRec k₀ le_rfl
  have hRes' : ∀ j, |eZero' j| + |eHits' j| ≤ 2 * a + E_eul := by
    have hResRaw : ∀ j ≤ k₀, |eZeroRaw j| + |eHitsRaw j| ≤ 2 * a + E_eul := fun j hj => by
      have hEulLe : |m * ∑ i ∈ Finset.range j, eulStep i| ≤ E_eul := by
        have hSNN : 0 ≤ ∑ i ∈ Finset.range j, eulStep i :=
          Finset.sum_nonneg fun i hi => (hEulStepBd i (lt_of_lt_of_le (Finset.mem_range.mp hi) (le_trans hj hk₀))).1
        rw [abs_of_nonneg (mul_nonneg hmNN hSNN)]
        have hSLe : ∑ i ∈ Finset.range j, eulStep i ≤ (N : ℝ) * (2 * (L / (n : ℝ)) ^ 2 / c) := by
          calc ∑ i ∈ Finset.range j, eulStep i
              ≤ ∑ _i ∈ Finset.range j, (2 * (L / (n : ℝ)) ^ 2 / c) :=
                Finset.sum_le_sum fun i hi =>
                  (hEulStepBd i (lt_of_lt_of_le (Finset.mem_range.mp hi) (le_trans hj hk₀))).2
            _ = (j : ℝ) * (2 * (L / (n : ℝ)) ^ 2 / c) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ (N : ℝ) * (2 * (L / (n : ℝ)) ^ 2 / c) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast (le_trans hj hk₀)) (by positivity)
        dsimp only [E_eul]
        calc m * ∑ i ∈ Finset.range j, eulStep i
            ≤ m * ((N : ℝ) * (2 * (L / (n : ℝ)) ^ 2 / c)) := mul_le_mul_of_nonneg_left hSLe hmNN
          _ = m * (N : ℝ) * (2 * (L / (n : ℝ)) ^ 2 / c) := by ring
      have hEZ : |eZeroRaw j| ≤ a + E_eul := by
        dsimp only [eZeroRaw]
        have hTri := abs_sub
          (-(((m - band1BlockZeroCount blk j ω) - band1BlockZeroPred spec blk j ω)))
          (m * ∑ i ∈ Finset.range j, eulStep i)
        rw [abs_neg] at hTri
        linarith [hMZ j hj, hEulLe]
      linarith [hMT j hj]
    intro j
    dsimp only [eZero', eHits']
    by_cases hj : j ≤ k₀
    · rw [if_pos hj, if_pos hj]; exact hResRaw j hj
    · rw [if_neg hj, if_neg hj]; exact hResRaw k₀ le_rfl
  have hDNN : 0 ≤ 2 * a + E_eul := by dsimp only [E_eul]; positivity
  have hGron := block_tracking_from_hit_residuals (2 * a + E_eul) Q hDNN hQNN
    q' dZero' dHits' eZero' eHits' hq'Bd hZ' hH' hRes' k
  dsimp only [dZero', dHits'] at hGron
  rw [if_pos hk, if_pos hk] at hGron
  have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans hk hk₀)
  have hExpMono : Real.exp ((k : ℝ) * (2 * Q)) ≤ Real.exp ((N : ℝ) * (2 * Q)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hkN (by positivity))
  exact le_trans hGron (mul_le_mul_of_nonneg_left hExpMono hDNN)

/-- **COMPLETE CONCRETE SECTION 4.4 / `I_ext(i)` BAND-1 ODE BLOCK-TRACKING FIRST-FAILURE TAIL
    (`concretePaperSpecFull_band1_ode_tracking_tail`)**:
    Directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` with **ZERO `sorry`,
    ZERO `native_decide`, ZERO `hNoAbort`, and ZERO external probability assumptions**:
    For ANY finite family of Band-1 intercept blocks `(d_r, b_r)` (`r : ι`) with block size `≤ mMax`,
    uniform cumulative load cap `Λ_N(d_r, b_r) ≤ 2 - c`, and stage padded-rate cap `tildeLambda ≤ L`,
    setting `Q := (2 L / c) / n`, `V := N * mMax * Q`, `E_eul := mMax * N * (2 (L / n)^2 / c)`,
    proves that the probability that ANY block deviates from its exact closed-form Section 4.3 ODE
    trajectory `(m β_0, m β_1, m β, m Λ)` by more than `(2 a + E_eul) exp(2 N Q)` at or before `I`
    is at most **`4 * |ι| * exp(-a^2 / (2 * (V + a / 3)))`**! -/
theorem concretePaperSpecFull_band1_ode_tracking_tail
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {ι : Type*} [Fintype ι]
    (blockIdx : ι → PaperBand1DirIdx R0 × ℤ)
    {mMax c L a : ℝ} (hmMax : 0 < mMax) (hc : 0 < c) (hL : 0 < L) (ha : 0 < a)
    (hNPos : 0 < Nat.floor (certMass * (n : ℝ)))
    (hCardLe : ∀ r : ι, ((paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2).card : ℝ) ≤ mMax)
    (hCapN : ∀ r : ι,
      band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) (blockIdx r).1.1 (blockIdx r).2 ≤ 2 - c)
    (hRateLe : ∀ r : ι, ∀ j < Nat.floor (certMass * (n : ℝ)),
      band1TildeLambda M_dir (certStageOfStep n j) (blockIdx r).1.1 (blockIdx r).2 ≤ L) :
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let rGlo := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
                  (orFailureRule (ruleGloBand1Slack spec)
                    (orFailureRule (ruleGloTargetLeOne spec) rExtra))
    let I := prefixStop rGlo
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let Q : ℝ := (2 * L / c) / (n : ℝ)
    let V : ℝ := (N : ℝ) * mMax * Q
    let E_eul : ℝ := mMax * (N : ℝ) * (2 * (L / (n : ℝ)) ^ 2 / c)
    μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
        let blk := paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2
        let m : ℝ := (blk.card : ℝ)
        let Λk := band1CumLoadStep M_dir n k (blockIdx r).1.1 (blockIdx r).2
        let uk := band1ParamOfLoad Λk
        (2 * a + E_eul) * Real.exp ((N : ℝ) * (2 * Q)) <
          |band1BlockZeroCount blk k ω - m * beta0Of uk| +
          |band1BlockCount blk k ω - m * Λk|) ≤
      4 * (Fintype.card ι : ℝ) * Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) := by
  intro N spec rGlo I μ Q V E_eul
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hNPosR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNPos
  have hQPos : 0 < Q := by dsimp only [Q]; positivity
  have hVPos : 0 < V := by dsimp only [V]; positivity
  -- Deterministic upper bound `≤ V` on BOTH predictable compensators!
  have hTargetLeQ : ∀ r : ι, ∀ j < N,
      band1BlockTargetRate M_dir n j (blockIdx r).1.1 (blockIdx r).2 ≤ Q := by
    intro r j hj
    have hΛMono : band1CumLoadStep M_dir n j (blockIdx r).1.1 (blockIdx r).2 ≤ 2 - c := by
      have hSub : band1CumLoadStep M_dir n j (blockIdx r).1.1 (blockIdx r).2 ≤
          band1CumLoadStep M_dir n N (blockIdx r).1.1 (blockIdx r).2 := by
        unfold band1CumLoadStep band1CumLoadStepGen
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj.le)
          (fun i _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le)
      exact le_trans hSub (hCapN r)
    have hΛNN : 0 ≤ band1CumLoadStep M_dir n j (blockIdx r).1.1 (blockIdx r).2 :=
      band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
    have hS := band1ParamOfLoad_spec hΛNN (by linarith)
    have hβ : c / 2 ≤ band1BetaTotStep M_dir n j (blockIdx r).1.1 (blockIdx r).2 := by
      have hProd : 0 ≤ band1ParamOfLoad (band1CumLoadStep M_dir n j (blockIdx r).1.1 (blockIdx r).2) *
          Real.exp (-(band1ParamOfLoad (band1CumLoadStep M_dir n j (blockIdx r).1.1 (blockIdx r).2))) :=
        mul_nonneg hS.1 (Real.exp_pos _).le
      have hCmp : band1Cap (band1ParamOfLoad (band1CumLoadStep M_dir n j (blockIdx r).1.1 (blockIdx r).2)) ≤
          2 * betaTotOf (band1ParamOfLoad (band1CumLoadStep M_dir n j (blockIdx r).1.1 (blockIdx r).2)) := by
        unfold band1Cap betaTotOf; nlinarith
      unfold band1BetaTotStep band1BetaTotStepGen
      change c / 2 ≤ betaTotOf (band1ParamOfLoad (band1CumLoadStep M_dir n j (blockIdx r).1.1 (blockIdx r).2))
      linarith
    have hc2 : 0 < c / 2 := by positivity
    have hβPos : 0 < band1BetaTotStep M_dir n j (blockIdx r).1.1 (blockIdx r).2 := lt_of_lt_of_le hc2 hβ
    have hDiv : band1TildeLambda M_dir (certStageOfStep n j) (blockIdx r).1.1 (blockIdx r).2 /
        band1BetaTotStep M_dir n j (blockIdx r).1.1 (blockIdx r).2 ≤ 2 * L / c := by
      have h1 := (div_le_div_of_nonneg_right (hRateLe r j hj) hβPos.le).trans
        (div_le_div_of_nonneg_left hL.le hc2 hβ)
      have hEq : L / (c / 2) = 2 * L / c := by ring
      linarith
    unfold band1BlockTargetRate band1BlockTargetRateGen
    change band1TildeLambda M_dir (certStageOfStep n j) (blockIdx r).1.1 (blockIdx r).2 /
      (band1BetaTotStep M_dir n j (blockIdx r).1.1 (blockIdx r).2 * (n : ℝ)) ≤ (2 * L / c) / (n : ℝ)
    rw [← div_div]
    exact div_le_div_of_nonneg_right hDiv hnPos.le
  have hPredLeV : ∀ r : ι, ∀ k ≤ N,
      ∀ (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      band1BlockPred spec (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω ≤ V ∧
      band1BlockZeroPred spec (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω ≤ V := by
    intro r k hk ω
    set blk := paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2
    have hT : band1BlockPred spec blk k ω ≤ V := by
      dsimp only [spec, blk, concretePaperSpecFull]
      rw [band1BlockPred_concretePaperSpec_eq hn R0 M_dir RB2
        (concreteHLowMax C0 uMax eta1 n) (concretePSub hn R0 M_dir RB2)
        (blockIdx r).1 (blockIdx r).2 k ω]
      calc (∑ j ∈ Finset.range k,
              if hj : j < N then
                ((blk.filter fun l => ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).lineState l).1 < 2).card : ℝ) *
                  band1BlockTargetRate M_dir n j (blockIdx r).1.1 (blockIdx r).2
              else 0)
          ≤ ∑ _j ∈ Finset.range k, (mMax * Q) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
            rw [dif_pos hjN]
            have hCard : ((blk.filter fun l => ((ω ⟨j, lt_trans hjN (Nat.lt_succ_self N)⟩).lineState l).1 < 2).card : ℝ) ≤ mMax :=
              le_trans (by exact_mod_cast Finset.card_filter_le blk _) (hCardLe r)
            exact mul_le_mul hCard (hTargetLeQ r j hjN)
              (by unfold band1BlockTargetRate band1BlockTargetRateGen
                  exact div_nonneg (band1TildeLambdaGen_pos _ _ _ _ _ _).le
                    (mul_pos (betaTotOf_band1ParamOfLoad_pos _) hnPos).le)
              hmMax.le
        _ = (k : ℝ) * (mMax * Q) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (mMax * Q) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
        _ = V := by dsimp only [V]; ring
    have hZ : band1BlockZeroPred spec blk k ω ≤ V := by
      dsimp only [spec, blk, concretePaperSpecFull]
      rw [band1BlockZeroPred_concretePaperSpec_eq hn R0 M_dir RB2
        (concreteHLowMax C0 uMax eta1 n) (concretePSub hn R0 M_dir RB2)
        (blockIdx r).1 (blockIdx r).2 k ω]
      calc (∑ j ∈ Finset.range k,
              if hj : j < N then
                band1BlockZeroCount blk j ω *
                  band1BlockTargetRate M_dir n j (blockIdx r).1.1 (blockIdx r).2
              else 0)
          ≤ ∑ _j ∈ Finset.range k, (mMax * Q) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
            rw [dif_pos hjN]
            unfold band1BlockZeroCount; rw [dif_pos hjN.le]
            have hCard : ((blk.filter fun l => (ω ⟨j, lt_trans hjN (Nat.lt_succ_self N)⟩).lineState l = 0).card : ℝ) ≤ mMax :=
              le_trans (by exact_mod_cast Finset.card_filter_le blk _) (hCardLe r)
            exact mul_le_mul hCard (hTargetLeQ r j hjN)
              (by unfold band1BlockTargetRate band1BlockTargetRateGen
                  exact div_nonneg (band1TildeLambdaGen_pos _ _ _ _ _ _).le
                    (mul_pos (betaTotOf_band1ParamOfLoad_pos _) hnPos).le)
              hmMax.le
        _ = (k : ℝ) * (mMax * Q) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (mMax * Q) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
        _ = V := by dsimp only [V]; ring
    exact ⟨hT, hZ⟩
  -- Reduce the ODE deviation event to the union of the two martingale events on support!
  have hSub :
      μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
          let blk := paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2
          let m : ℝ := (blk.card : ℝ)
          let Λk := band1CumLoadStep M_dir n k (blockIdx r).1.1 (blockIdx r).2
          let uk := band1ParamOfLoad Λk
          (2 * a + E_eul) * Real.exp ((N : ℝ) * (2 * Q)) <
            |band1BlockZeroCount blk k ω - m * beta0Of uk| +
            |band1BlockCount blk k ω - m * Λk|) ≤
      μ.probOf (fun ω =>
        (∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
          a ≤ |band1BlockCount (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω -
               band1BlockPred spec (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω| ∧
          band1BlockPred spec (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω ≤ V) ∨
        (∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
          a ≤ |(((paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2).card : ℝ) -
                  band1BlockZeroCount (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω) -
               band1BlockZeroPred spec (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω| ∧
          band1BlockZeroPred spec (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω ≤ V)) := by
    unfold FinProbSpace.probOf
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hPos : 0 < μ.prob ω
    · by_cases hL : ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
          let blk := paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2
          let m : ℝ := (blk.card : ℝ)
          let Λk := band1CumLoadStep M_dir n k (blockIdx r).1.1 (blockIdx r).2
          let uk := band1ParamOfLoad Λk
          (2 * a + E_eul) * Real.exp ((N : ℝ) * (2 * Q)) <
            |band1BlockZeroCount blk k ω - m * beta0Of uk| +
            |band1BlockCount blk k ω - m * Λk|
      · obtain ⟨r, k, hkN, hkI, hDev⟩ := hL
        have hR : (∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
              a ≤ |band1BlockCount (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω -
                   band1BlockPred spec (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω| ∧
              band1BlockPred spec (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω ≤ V) ∨
            (∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
              a ≤ |(((paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2).card : ℝ) -
                      band1BlockZeroCount (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω) -
                   band1BlockZeroPred spec (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω| ∧
              band1BlockZeroPred spec (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω ≤ V) := by
          by_contra hNone
          push Not at hNone
          have hMT : ∀ j ≤ k,
              |band1BlockCount (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) j ω -
                band1BlockPred spec (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) j ω| ≤ a := by
            intro j hj
            have hNot := hNone.1 r j (le_trans hj hkN) (le_trans hj hkI)
            by_contra hGt; push Not at hGt
            exact absurd (hPredLeV r j (le_trans hj hkN) ω).1 (not_le.mpr (hNot hGt.le))
          have hMZ : ∀ j ≤ k,
              |(((paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2).card : ℝ) -
                  band1BlockZeroCount (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) j ω) -
                band1BlockZeroPred spec (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) j ω| ≤ a := by
            intro j hj
            have hNot := hNone.2 r j (le_trans hj hkN) (le_trans hj hkI)
            by_contra hGt; push Not at hGt
            exact absurd (hPredLeV r j (le_trans hj hkN) ω).2 (not_le.mpr (hNot hGt.le))
          have hInit := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hPos).1
          have hDet := concretePaperSpec_band1_ode_deterministic hn R0 M_dir RB2
            (concreteHLowMax C0 uMax eta1 n) (concretePSub hn R0 M_dir RB2)
            (blockIdx r).1 (blockIdx r).2 hc hL ha.le (hCapN r) (hRateLe r) ω hInit hkN hMT hMZ k le_rfl
          have hEulMono : ((paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2).card : ℝ) *
              (N : ℝ) * (2 * (L / (n : ℝ)) ^ 2 / c) ≤ E_eul := by
            dsimp only [E_eul]
            have h1 := mul_le_mul_of_nonneg_right (hCardLe r) hNPosR.le
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
          have hBoundLe :
              (2 * a + ((paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2).card : ℝ) *
                (N : ℝ) * (2 * (L / (n : ℝ)) ^ 2 / c)) * Real.exp ((N : ℝ) * (2 * Q)) ≤
              (2 * a + E_eul) * Real.exp ((N : ℝ) * (2 * Q)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          linarith
        have hL' : ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
            let blk := paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2
            let m : ℝ := (blk.card : ℝ)
            let Λk := band1CumLoadStep M_dir n k (blockIdx r).1.1 (blockIdx r).2
            let uk := band1ParamOfLoad Λk
            (2 * a + E_eul) * Real.exp ((N : ℝ) * (2 * Q)) <
              |band1BlockZeroCount blk k ω - m * beta0Of uk| +
              |band1BlockCount blk k ω - m * Λk| := ⟨r, k, hkN, hkI, hDev⟩
        simp [hL', hR]
      · simp [hL]; split_ifs <;> linarith [μ.prob_nonneg ω]
    · simp [le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω)]
  have hTailT := concretePaperSpecFull_band1_blocks_twoSided_tail hn R0 M_dir RB2 C0 uMax eta1
    rExtra blockIdx ha hVPos
  have hTailZ := concrete_band1_blocks_zero_twoSided_tail spec concreteEmptyThresh
    (fun k c _ => concreteEmptyThresh_pos k c) rExtra
    (fun r => paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2)
    (fun r => paperBand1Block_pairwise_disjoint n R0 M_dir (blockIdx r).1 (blockIdx r).2) ha hVPos
  have hOr := le_trans hSub (μ.probOf_or_le _ _)
  linarith

/-- **Simultaneous All-Occupancy Corollary (`I_ext(i)` / Lemma 4.4(i), `sec4_process_odes.tex:166`)**:
    On `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`, ALL THREE Band-1 block
    occupancies `B^{(0)}` (zero-state), `B^{(1)}` (state-1), and `B^{(≤ 1)}` (total open) simultaneously
    track their exact Section 4.3 closed-form ODE trajectories `m β₀(t_k)`, `m β₁(t_k)`, and `m β(t_k)`
    within `2 * (2 * a + E_eul) * exp(2 N Q)` up to stopping time `I`, with failure probability
    `≤ 4 * |ι| * exp(-a^2 / (2 * (V + a / 3)))`! -/
theorem concretePaperSpecFull_band1_ode_all_occupancies_tail
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {ι : Type*} [Fintype ι]
    (blockIdx : ι → PaperBand1DirIdx R0 × ℤ)
    {mMax c L a : ℝ} (hmMax : 0 < mMax) (hc : 0 < c) (hL : 0 < L) (ha : 0 < a)
    (hNPos : 0 < Nat.floor (certMass * (n : ℝ)))
    (hCardLe : ∀ r : ι, ((paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2).card : ℝ) ≤ mMax)
    (hCapN : ∀ r : ι,
      band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) (blockIdx r).1.1 (blockIdx r).2 ≤ 2 - c)
    (hRateLe : ∀ r : ι, ∀ j < Nat.floor (certMass * (n : ℝ)),
      band1TildeLambda M_dir (certStageOfStep n j) (blockIdx r).1.1 (blockIdx r).2 ≤ L) :
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let rGlo := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
                  (orFailureRule (ruleGloBand1Slack spec)
                    (orFailureRule (ruleGloTargetLeOne spec) rExtra))
    let I := prefixStop rGlo
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let Q : ℝ := (2 * L / c) / (n : ℝ)
    let V : ℝ := (N : ℝ) * mMax * Q
    let E_eul : ℝ := mMax * (N : ℝ) * (2 * (L / (n : ℝ)) ^ 2 / c)
    let err : ℝ := (2 * a + E_eul) * Real.exp ((N : ℝ) * (2 * Q))
    μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
        let blk := paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2
        let m : ℝ := (blk.card : ℝ)
        let Λk := band1CumLoadStep M_dir n k (blockIdx r).1.1 (blockIdx r).2
        let uk := band1ParamOfLoad Λk
        2 * err < |band1BlockZeroCount blk k ω - m * beta0Of uk| ∨
        2 * err < |band1BlockOpenCount blk k ω - m * betaTotOf uk| ∨
        2 * err < |band1BlockOneCount blk k ω - m * beta1Of uk|) ≤
      4 * (Fintype.card ι : ℝ) * Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) := by
  intro N spec rGlo I μ Q V E_eul err
  have hBase := concretePaperSpecFull_band1_ode_tracking_tail hn R0 M_dir RB2 C0 uMax eta1
    rExtra blockIdx hmMax hc hL ha hNPos hCardLe hCapN hRateLe
  refine le_trans (μ.probOf_mono ?_) hBase
  rintro ω ⟨r, k, hkN, hkI, hDisj⟩
  refine ⟨r, k, hkN, hkI, ?_⟩
  set blk := paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2
  set m : ℝ := (blk.card : ℝ)
  set Λk := band1CumLoadStep M_dir n k (blockIdx r).1.1 (blockIdx r).2
  set uk := band1ParamOfLoad Λk
  have hΛLe : Λk ≤ 2 - c := by
    have hSub : Λk ≤ band1CumLoadStep M_dir n N (blockIdx r).1.1 (blockIdx r).2 := by
      unfold Λk band1CumLoadStep band1CumLoadStepGen
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN)
        (fun i _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le)
    exact le_trans hSub (hCapN r)
  have hΛNN : 0 ≤ Λk := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
  have hCapEq : band1Cap uk = 2 - Λk := (band1ParamOfLoad_spec hΛNN (by linarith)).2
  have hBetaTot : beta0Of uk + betaTotOf uk = 2 - Λk := by
    unfold band1Cap at hCapEq; unfold beta0Of betaTotOf; linarith
  have hBeta1 : 2 * beta0Of uk + beta1Of uk = 2 - Λk := by
    rw [two_beta0_add_beta1, hCapEq]
  have hErrPos : 0 ≤ err := by dsimp only [err, E_eul]; positivity
  set dZ : ℝ := band1BlockZeroCount blk k ω - m * beta0Of uk
  set dT : ℝ := band1BlockCount blk k ω - m * Λk
  have hOpenId : band1BlockOpenCount blk k ω - m * betaTotOf uk = -(dZ + dT) := by
    rw [band1Block_open_eq blk hkN ω]; dsimp only [dZ, dT, m]; nlinarith
  have hOneId : band1BlockOneCount blk k ω - m * beta1Of uk = -(2 * dZ + dT) := by
    rw [band1Block_one_eq blk hkN ω]; dsimp only [dZ, dT, m]; nlinarith
  rcases hDisj with h0 | hOp | h1
  · linarith [abs_nonneg dT]
  · rw [hOpenId, abs_neg] at hOp
    have hTri := abs_add_le dZ dT
    linarith
  · rw [hOneId, abs_neg] at h1
    have hTri : |2 * dZ + dT| ≤ 2 * |dZ| + |dT| := by
      calc |2 * dZ + dT| ≤ |2 * dZ| + |dT| := abs_add_le _ _
        _ = 2 * |dZ| + |dT| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg dT]

/-! ### 6. Discharge of `hCardLe` (Ported from Verified `Band1BlockCardProbe.lean`) -/

/-- Exact linear cardinality bound for any common-direction set of Band-1 lines
    (ported from verified `Band1BlockCardProbe.lean`): `S.card ≤ 4 * R0 * n + 1`. -/
theorem band1_card_le_of_common_direction {n R0 : ℕ}
    (S : Finset (PaperBand1LineIdx n R0)) (d : ℤ × ℤ)
    (hDir : ∀ l ∈ S, l.dir = d) :
    S.card ≤ 4 * R0 * n + 1 := by
  let b : ℤ := 2 * (R0 : ℤ) * (n : ℤ)
  let T := Finset.Icc (-b) b
  have hCard : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn PaperBand1LineIdx.paperIntercept ?_ ?_
    · intro l _
      exact (Finset.mem_product.mp l.2).2
    · intro l₁ hl₁ l₂ hl₂ h
      have hd : l₁.dir = l₂.dir :=
        (hDir l₁ (Finset.mem_coe.mp hl₁)).trans (hDir l₂ (Finset.mem_coe.mp hl₂)).symm
      exact Subtype.ext (Prod.ext hd h)
  have hT : T.card = 4 * R0 * n + 1 := by
    change (Finset.Icc (-b) b).card = _
    rw [Int.card_Icc]
    have hEq : b + 1 - (-b) = ((4 * R0 * n + 1 : ℕ) : ℤ) := by
      dsimp [b]
      push_cast
      ring
    rw [hEq, Int.toNat_natCast]
  exact hCard.trans_eq hT

/-- Linear cardinality bound `S.card ≤ (4 * R0 + 1) * n` for `n > 0` (`Band1BlockCardProbe`). -/
theorem band1_card_le_linear_of_common_direction {n R0 : ℕ} (hn : 0 < n)
    (S : Finset (PaperBand1LineIdx n R0)) (d : ℤ × ℤ)
    (hDir : ∀ l ∈ S, l.dir = d) :
    S.card ≤ (4 * R0 + 1) * n := by
  refine (band1_card_le_of_common_direction S d hDir).trans ?_
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_left hn _

/-- **Discharges `hCardLe`**: every Band-1 intercept block has cardinality `≤ (4 * R0 + 1) * n`! -/
theorem paperBand1Block_card_le {n R0 M_dir : ℕ} (hn : 0 < n)
    (d : PaperBand1DirIdx R0) (b : ℤ) :
    ((paperBand1Block n R0 M_dir d b).card : ℝ) ≤ ((4 * R0 + 1 : ℕ) : ℝ) * (n : ℝ) := by
  have hNat : (paperBand1Block n R0 M_dir d b).card ≤ (4 * R0 + 1) * n :=
    band1_card_le_linear_of_common_direction hn _ d.1
      (fun l hl => (Finset.mem_filter.mp hl).2.1)
  exact_mod_cast hNat

/-! ### 7. Discharge of `hRateLe` (Uniform `n`-Independent Stage Rate Bound) -/

/-- Finite uniform pointwise upper bound on every stage density increment `unifiedStageDensityInc st`. -/
noncomputable def certValBound : ℝ :=
  max 2 (valGridMax (gridTreeGet certValGrid) : ℝ)

lemma certValBound_ge_two : (2 : ℝ) ≤ certValBound := le_max_left _ _

lemma certValBound_pos : 0 < certValBound := lt_of_lt_of_le (by norm_num) certValBound_ge_two

/-- Uniform `n`-independent upper bound `L` on `band1TildeLambda M_dir st d b` across all
    `10,594` unified stages, all `M_dir`, all directions `d`, and all intercept bands `b`! -/
noncomputable def certMaxStageRate : ℝ :=
  certValBound * (certMassDen : ℝ) + (1 / 100 : ℝ) * certEpsDir

lemma certMaxStageRate_pos : 0 < certMaxStageRate := by
  unfold certMaxStageRate
  have hDenPos : (0 : ℝ) < (certMassDen : ℝ) := by unfold certMassDen; norm_num
  have hProd : 0 < certValBound * (certMassDen : ℝ) := mul_pos certValBound_pos hDenPos
  have hSlack : (0 : ℝ) < (1 / 100 : ℝ) * certEpsDir := by unfold certEpsDir; norm_num
  linarith

lemma band1BarLambda_le_certValBound_div_mass (M_dir : ℕ) (st : Fin 10594) (d : ℤ × ℤ) (b : ℤ) :
    band1BarLambda M_dir st d b ≤ certValBound / unifiedStageMassReal st := by
  unfold band1BarLambda band1BarLambdaGen
  by_cases hM : M_dir = 0
  · rw [if_pos hM]
    exact div_nonneg certValBound_pos.le (unifiedStageMassReal_pos st).le
  · rw [if_neg hM]
    have hMR : (0 : ℝ) < (M_dir : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hMemI : (b : ℝ) / (M_dir : ℝ) ∈ band1BandInterval M_dir b :=
      ⟨le_rfl, div_lt_div_of_pos_right (by linarith) hMR⟩
    refine csSup_le ⟨_, ⟨(b : ℝ) / (M_dir : ℝ), hMemI, rfl⟩⟩ ?_
    rintro v ⟨ξ, _, rfl⟩
    exact div_le_div_of_nonneg_right
      (lambdaLine_le_of_le certValBound_pos.le (unifiedStageDensityIncGen_le _ _ st) d _ _)
      (unifiedStageMassReal_pos st).le

/-- **Discharges `hRateLe`**: for EVERY `M_dir`, `st`, `d`, `b`,
    `band1TildeLambda M_dir st d b ≤ certMaxStageRate` (`n`-independent constant)! -/
theorem band1TildeLambda_le_certMaxStageRate (M_dir : ℕ) (st : Fin 10594) (d : ℤ × ℤ) (b : ℤ) :
    band1TildeLambda M_dir st d b ≤ certMaxStageRate := by
  unfold band1TildeLambda band1TildeLambdaGen certMaxStageRate
  have h1 : band1BarLambda M_dir st d b ≤ certValBound / unifiedStageMassReal st :=
    band1BarLambda_le_certValBound_div_mass M_dir st d b
  have hDenPos : (0 : ℝ) < (certMassDen : ℝ) := by unfold certMassDen; norm_num
  have hNumGe1 : (1 : ℝ) ≤ (unifiedStageMassNum st : ℝ) := by
    exact_mod_cast unifiedStageMassNum_pos st
  have hMassGe : (1 : ℝ) / (certMassDen : ℝ) ≤ unifiedStageMassReal st :=
    div_le_div_of_nonneg_right hNumGe1 hDenPos.le
  have h2 : certValBound / unifiedStageMassReal st ≤ certValBound * (certMassDen : ℝ) := by
    have hD := div_le_div_of_nonneg_left certValBound_pos.le (one_div_pos.mpr hDenPos) hMassGe
    have hEq : certValBound / ((1 : ℝ) / (certMassDen : ℝ)) = certValBound * (certMassDen : ℝ) := by
      field_simp [hDenPos.ne']
    linarith
  change band1BarLambda M_dir st d b + (1 / 100 : ℝ) * certEpsDir ≤ _
  linarith

/-! ### 8. Discharge of `hCapN` (Chord Lipschitz, Axis Alignment, Swap Symmetry & Snapped Stage Load) -/

/-- Length of the intersection of a fixed interval and a translated interval (`Band1ChordProbe`). -/
noncomputable def clippedLength (a b c d t : ℝ) : ℝ :=
  max 0 (min b (d + t) - max a (c + t))

private theorem min_shift_le (b d t t' e : ℝ) (he : 0 ≤ e) (ht : t ≤ t' + e) :
    min b (d + t) ≤ min b (d + t') + e := by
  calc
    min b (d + t) ≤ min (b + e) ((d + t') + e) := by
      exact min_le_min (le_add_of_nonneg_right he) (by linarith)
    _ = min b (d + t') + e := min_add_add_right _ _ _

private theorem max_shift_le (a c t t' e : ℝ) (he : 0 ≤ e) (ht : t ≤ t' + e) :
    max a (c + t) ≤ max a (c + t') + e := by
  calc
    max a (c + t) ≤ max (a + e) ((c + t') + e) := by
      exact max_le_max (le_add_of_nonneg_right he) (by linarith)
    _ = max a (c + t') + e := max_add_add_right _ _ _

private theorem clip_shift_le (a b c d t t' e : ℝ) (he : 0 ≤ e)
    (ht : t ≤ t' + e) (ht' : t' ≤ t + e) :
    clippedLength a b c d t ≤ clippedLength a b c d t' + 2 * e := by
  have hmin := min_shift_le b d t t' e he ht
  have hmax := max_shift_le a c t' t e he ht'
  unfold clippedLength
  calc
    _ ≤ max (0 + 2 * e) ((min b (d + t') - max a (c + t')) + 2 * e) := by
      exact max_le_max (by linarith) (by linarith)
    _ = _ := max_add_add_right _ _ _

theorem clippedLength_lipschitz (a b c d t t' : ℝ) :
    |clippedLength a b c d t - clippedLength a b c d t'| ≤ 2 * |t - t'| := by
  have h : 0 ≤ |t - t'| := abs_nonneg _
  have ht : t ≤ t' + |t - t'| := by linarith [le_abs_self (t - t')]
  have ht' : t' ≤ t + |t - t'| := by linarith [neg_le_abs (t - t')]
  have h1 := clip_shift_le a b c d t t' _ h ht ht'
  have h2 := clip_shift_le a b c d t' t _ h ht' ht
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem clippedLength_intercept_lipschitz (a b c d q x y : ℝ) :
    |clippedLength a b c d (-x / q) - clippedLength a b c d (-y / q)| ≤
      2 * |x - y| / |q| := by
  have h := clippedLength_lipschitz a b c d (-x / q) (-y / q)
  rw [← sub_div, abs_div] at h
  have he : -x - -y = -(x - y) := by linarith
  rw [he, abs_neg, ← mul_div_assoc] at h
  exact h

/-- Indicator of a half-open axis-aligned rectangle `[x₀, x₁) × [y₀, y₁)`. -/
noncomputable def rectInd (x₀ x₁ y₀ y₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  if x₀ ≤ p.1 ∧ p.1 < x₁ ∧ y₀ ≤ p.2 ∧ p.2 < y₁ then 1 else 0

private lemma extendZero_rectInd_eq {x₀ x₁ y₀ y₁ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : x₁ ≤ 1) (hy₀ : 0 ≤ y₀) (hy₁ : y₁ ≤ 1) (p : ℝ × ℝ) :
    extendZero (rectInd x₀ x₁ y₀ y₁) p = rectInd x₀ x₁ y₀ y₁ p := by
  unfold extendZero rectInd
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · exfalso; exact h1 ⟨by linarith [h3.1], by linarith [h3.2.1], by linarith [h3.2.2.1], by linarith [h3.2.2.2]⟩
  · rfl

private lemma rectInd_pH_integrable {x₀ x₁ y₀ y₁ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : x₁ ≤ 1) (hy₀ : 0 ≤ y₀) (hy₁ : y₁ ≤ 1) (x y s : ℝ) :
    IntervalIntegrable (fun t => extendZero (rectInd x₀ x₁ y₀ y₁) (t, y + s * (t - x)))
      MeasureTheory.volume 0 1 := by
  simp_rw [extendZero_rectInd_eq hx₀ hx₁ hy₀ hy₁]
  rcases lt_trichotomy s 0 with hsNeg | rfl | hsPos
  · refine intervalIntegrable_step_interval (α := max x₀ (x + (y₁ - y) / s))
      (β := min x₁ (x + (y₀ - y) / s)) (c := 1) zero_le_one ?_ ?_ ?_
    · intro t h1 h2
      have hxL : x₀ < t := lt_of_le_of_lt (le_max_left _ _) h1
      have hxR : t < x₁ := lt_of_lt_of_le h2 (min_le_left _ _)
      have ht1 : x + (y₁ - y) / s < t := lt_of_le_of_lt (le_max_right _ _) h1
      have ht2 : t < x + (y₀ - y) / s := lt_of_lt_of_le h2 (min_le_right _ _)
      have hy1 : y + s * (t - x) < y₁ := by
        have h' : (y₁ - y) / s < t - x := by linarith
        have h'' := mul_lt_mul_of_neg_left h' hsNeg
        rw [mul_div_cancel₀ _ hsNeg.ne] at h''
        linarith
      have hy0 : y₀ < y + s * (t - x) := by
        have h' : t - x < (y₀ - y) / s := by linarith
        have h'' := mul_lt_mul_of_neg_left h' hsNeg
        rw [mul_div_cancel₀ _ hsNeg.ne] at h''
        linarith
      unfold rectInd; rw [if_pos ⟨hxL.le, hxR, hy0.le, hy1⟩]
    · intro t ht
      unfold rectInd; rw [if_neg]; rintro ⟨h1, _, _, h4⟩
      rcases lt_max_iff.mp ht with hlt | hlt
      · linarith
      · have h' : t - x < (y₁ - y) / s := by linarith
        have h'' := mul_lt_mul_of_neg_left h' hsNeg
        rw [mul_div_cancel₀ _ hsNeg.ne] at h''
        linarith
    · intro t ht
      unfold rectInd; rw [if_neg]; rintro ⟨_, h2, h3, _⟩
      rcases min_lt_iff.mp ht with hlt | hlt
      · linarith
      · have h' : (y₀ - y) / s < t - x := by linarith
        have h'' := mul_lt_mul_of_neg_left h' hsNeg
        rw [mul_div_cancel₀ _ hsNeg.ne] at h''
        linarith
  · refine intervalIntegrable_step_interval (α := x₀) (β := x₁)
      (c := if y₀ ≤ y ∧ y < y₁ then 1 else 0) zero_le_one ?_ ?_ ?_
    · intro t h1 h2; unfold rectInd; simp [h1.le, h2]
    · intro t ht; unfold rectInd; rw [if_neg]; rintro ⟨h1, _⟩; linarith
    · intro t ht; unfold rectInd; rw [if_neg]; rintro ⟨_, h2, _⟩; linarith
  · refine intervalIntegrable_step_interval (α := max x₀ (x + (y₀ - y) / s))
      (β := min x₁ (x + (y₁ - y) / s)) (c := 1) zero_le_one ?_ ?_ ?_
    · intro t h1 h2
      have hxL : x₀ < t := lt_of_le_of_lt (le_max_left _ _) h1
      have hxR : t < x₁ := lt_of_lt_of_le h2 (min_le_left _ _)
      have ht1 : x + (y₀ - y) / s < t := lt_of_le_of_lt (le_max_right _ _) h1
      have ht2 : t < x + (y₁ - y) / s := lt_of_lt_of_le h2 (min_le_right _ _)
      have hy0 : y₀ < y + s * (t - x) := by
        have h' : (y₀ - y) / s < t - x := by linarith
        have h'' := mul_lt_mul_of_pos_left h' hsPos
        rw [mul_div_cancel₀ _ hsPos.ne'] at h''
        linarith
      have hy1 : y + s * (t - x) < y₁ := by
        have h' : t - x < (y₁ - y) / s := by linarith
        have h'' := mul_lt_mul_of_pos_left h' hsPos
        rw [mul_div_cancel₀ _ hsPos.ne'] at h''
        linarith
      unfold rectInd; rw [if_pos ⟨hxL.le, hxR, hy0.le, hy1⟩]
    · intro t ht
      unfold rectInd; rw [if_neg]; rintro ⟨h1, _, h3, _⟩
      rcases lt_max_iff.mp ht with hlt | hlt
      · linarith
      · have h' : t - x < (y₀ - y) / s := by linarith
        have h'' := mul_lt_mul_of_pos_left h' hsPos
        rw [mul_div_cancel₀ _ hsPos.ne'] at h''
        linarith
    · intro t ht
      unfold rectInd; rw [if_neg]; rintro ⟨_, h2, _, h4⟩
      rcases min_lt_iff.mp ht with hlt | hlt
      · linarith
      · have h' : (y₁ - y) / s < t - x := by linarith
        have h'' := mul_lt_mul_of_pos_left h' hsPos
        rw [mul_div_cancel₀ _ hsPos.ne'] at h''
        linarith

private lemma rectInd_pV_integrable {x₀ x₁ y₀ y₁ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : x₁ ≤ 1) (hy₀ : 0 ≤ y₀) (hy₁ : y₁ ≤ 1) (x y s : ℝ) :
    IntervalIntegrable (fun t => extendZero (rectInd x₀ x₁ y₀ y₁) (x + s * (t - y), t))
      MeasureTheory.volume 0 1 := by
  have hSwap : (fun t => extendZero (rectInd x₀ x₁ y₀ y₁) (x + s * (t - y), t)) =
      fun t => extendZero (rectInd y₀ y₁ x₀ x₁) (t, x + s * (t - y)) := by
    ext t
    rw [extendZero_rectInd_eq hx₀ hx₁ hy₀ hy₁, extendZero_rectInd_eq hy₀ hy₁ hx₀ hx₁]
    unfold rectInd
    have hIff : (x₀ ≤ x + s * (t - y) ∧ x + s * (t - y) < x₁ ∧ y₀ ≤ t ∧ t < y₁) ↔
        (y₀ ≤ t ∧ t < y₁ ∧ x₀ ≤ x + s * (t - y) ∧ x + s * (t - y) < x₁) := by tauto
    simp only [hIff]
  rw [hSwap]
  exact rectInd_pH_integrable hy₀ hy₁ hx₀ hx₁ y x s

private lemma rectInd_pH_nonaxis_lipschitz {x₀ x₁ y₀ y₁ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : x₁ ≤ 1) (hy₀ : 0 ≤ y₀) (hy₁ : y₁ ≤ 1)
    {p q : ℝ} (hp : 1 ≤ p) (hq : q ≠ 0) (ξ ξ' : ℝ) :
    |pH (rectInd x₀ x₁ y₀ y₁) (ξ / p) 0 (p / q) -
     pH (rectInd x₀ x₁ y₀ y₁) (ξ' / p) 0 (p / q)| ≤ 2 * |ξ - ξ'| := by
  have hpPos : 0 < p := by linarith
  have hEvalPos : 0 < q → ∀ z : ℝ,
      pH (rectInd x₀ x₁ y₀ y₁) (z / p) 0 (p / q) =
        clippedLength x₀ x₁ ((q / p) * y₀) ((q / p) * y₁) (z / p) := by
    intro hqPos z
    unfold pH clippedLength
    simp_rw [extendZero_rectInd_eq hx₀ hx₁ hy₀ hy₁]
    have hInt := integral_step_interval_zero_one
      (f := fun t => rectInd x₀ x₁ y₀ y₁ (t, 0 + p / q * (t - z / p)))
      (α := max x₀ ((q / p) * y₀ + z / p)) (β := min x₁ ((q / p) * y₁ + z / p)) (c := 1)
      (le_trans hx₀ (le_max_left _ _)) (le_trans (min_le_left _ _) hx₁)
      (fun t h1 h2 => by
        have hxL : x₀ < t := lt_of_le_of_lt (le_max_left _ _) h1
        have hxR : t < x₁ := lt_of_lt_of_le h2 (min_le_left _ _)
        have ht1 : (q / p) * y₀ + z / p < t := lt_of_le_of_lt (le_max_right _ _) h1
        have ht2 : t < (q / p) * y₁ + z / p := lt_of_lt_of_le h2 (min_le_right _ _)
        have hpqPos : 0 < p / q := div_pos hpPos hqPos
        have hy0 : y₀ < 0 + p / q * (t - z / p) := by
          have h' : (q / p) * y₀ < t - z / p := by linarith
          have h'' := mul_lt_mul_of_pos_left h' hpqPos
          have hCanc : (p / q) * ((q / p) * y₀) = y₀ := by field_simp [hpPos.ne', hqPos.ne']
          linarith
        have hy1 : 0 + p / q * (t - z / p) < y₁ := by
          have h' : t - z / p < (q / p) * y₁ := by linarith
          have h'' := mul_lt_mul_of_pos_left h' hpqPos
          have hCanc : (p / q) * ((q / p) * y₁) = y₁ := by field_simp [hpPos.ne', hqPos.ne']
          linarith
        unfold rectInd; rw [if_pos ⟨hxL.le, hxR, hy0.le, hy1⟩])
      (fun t ht => by
        unfold rectInd; rw [if_neg]; rintro ⟨h1, _, h3, _⟩
        rcases lt_max_iff.mp ht with hlt | hlt
        · linarith
        · have hpqPos : 0 < p / q := div_pos hpPos hqPos
          have h' : t - z / p < (q / p) * y₀ := by linarith
          have h'' := mul_lt_mul_of_pos_left h' hpqPos
          have hCanc : (p / q) * ((q / p) * y₀) = y₀ := by field_simp [hpPos.ne', hqPos.ne']
          linarith)
      (fun t ht => by
        unfold rectInd; rw [if_neg]; rintro ⟨_, h2, _, h4⟩
        rcases min_lt_iff.mp ht with hlt | hlt
        · linarith
        · have hpqPos : 0 < p / q := div_pos hpPos hqPos
          have h' : (q / p) * y₁ < t - z / p := by linarith
          have h'' := mul_lt_mul_of_pos_left h' hpqPos
          have hCanc : (p / q) * ((q / p) * y₁) = y₁ := by field_simp [hpPos.ne', hqPos.ne']
          linarith)
    simpa [one_mul] using hInt
  have hEvalNeg : q < 0 → ∀ z : ℝ,
      pH (rectInd x₀ x₁ y₀ y₁) (z / p) 0 (p / q) =
        clippedLength x₀ x₁ ((q / p) * y₁) ((q / p) * y₀) (z / p) := by
    intro hqNeg z
    unfold pH clippedLength
    simp_rw [extendZero_rectInd_eq hx₀ hx₁ hy₀ hy₁]
    have hInt := integral_step_interval_zero_one
      (f := fun t => rectInd x₀ x₁ y₀ y₁ (t, 0 + p / q * (t - z / p)))
      (α := max x₀ ((q / p) * y₁ + z / p)) (β := min x₁ ((q / p) * y₀ + z / p)) (c := 1)
      (le_trans hx₀ (le_max_left _ _)) (le_trans (min_le_left _ _) hx₁)
      (fun t h1 h2 => by
        have hxL : x₀ < t := lt_of_le_of_lt (le_max_left _ _) h1
        have hxR : t < x₁ := lt_of_lt_of_le h2 (min_le_left _ _)
        have ht1 : (q / p) * y₁ + z / p < t := lt_of_le_of_lt (le_max_right _ _) h1
        have ht2 : t < (q / p) * y₀ + z / p := lt_of_lt_of_le h2 (min_le_right _ _)
        have hpqNeg : p / q < 0 := div_neg_of_pos_of_neg hpPos hqNeg
        have hy1 : 0 + p / q * (t - z / p) < y₁ := by
          have h' : (q / p) * y₁ < t - z / p := by linarith
          have h'' := mul_lt_mul_of_neg_left h' hpqNeg
          have hCanc : (p / q) * ((q / p) * y₁) = y₁ := by field_simp [hpPos.ne', hqNeg.ne]
          linarith
        have hy0 : y₀ < 0 + p / q * (t - z / p) := by
          have h' : t - z / p < (q / p) * y₀ := by linarith
          have h'' := mul_lt_mul_of_neg_left h' hpqNeg
          have hCanc : (p / q) * ((q / p) * y₀) = y₀ := by field_simp [hpPos.ne', hqNeg.ne]
          linarith
        unfold rectInd; rw [if_pos ⟨hxL.le, hxR, hy0.le, hy1⟩])
      (fun t ht => by
        unfold rectInd; rw [if_neg]; rintro ⟨h1, _, _, h4⟩
        rcases lt_max_iff.mp ht with hlt | hlt
        · linarith
        · have hpqNeg : p / q < 0 := div_neg_of_pos_of_neg hpPos hqNeg
          have h' : t - z / p < (q / p) * y₁ := by linarith
          have h'' := mul_lt_mul_of_neg_left h' hpqNeg
          have hCanc : (p / q) * ((q / p) * y₁) = y₁ := by field_simp [hpPos.ne', hqNeg.ne]
          linarith)
      (fun t ht => by
        unfold rectInd; rw [if_neg]; rintro ⟨_, h2, h3, _⟩
        rcases min_lt_iff.mp ht with hlt | hlt
        · linarith
        · have hpqNeg : p / q < 0 := div_neg_of_pos_of_neg hpPos hqNeg
          have h' : (q / p) * y₀ < t - z / p := by linarith
          have h'' := mul_lt_mul_of_neg_left h' hpqNeg
          have hCanc : (p / q) * ((q / p) * y₀) = y₀ := by field_simp [hpPos.ne', hqNeg.ne]
          linarith)
    simpa [one_mul] using hInt
  have hDivP : 2 * |ξ / p - ξ' / p| ≤ 2 * |ξ - ξ'| := by
    rw [← sub_div, abs_div, abs_of_pos hpPos]
    have hLe : |ξ - ξ'| / p ≤ |ξ - ξ'| := div_le_self (abs_nonneg _) hp
    linarith
  rcases lt_or_gt_of_ne hq with hqNeg | hqPos
  · rw [hEvalNeg hqNeg ξ, hEvalNeg hqNeg ξ']
    exact le_trans (clippedLength_lipschitz _ _ _ _ _ _) hDivP
  · rw [hEvalPos hqPos ξ, hEvalPos hqPos ξ']
    exact le_trans (clippedLength_lipschitz _ _ _ _ _ _) hDivP

private lemma rectInd_pV_nonaxis_lipschitz {x₀ x₁ y₀ y₁ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : x₁ ≤ 1) (hy₀ : 0 ≤ y₀) (hy₁ : y₁ ≤ 1)
    {p q : ℝ} (hp : 0 < p) (hq : 1 ≤ |q|) (ξ ξ' : ℝ) :
    |pV (rectInd x₀ x₁ y₀ y₁) (ξ / p) 0 (q / p) -
     pV (rectInd x₀ x₁ y₀ y₁) (ξ' / p) 0 (q / p)| ≤ 2 * |ξ - ξ'| := by
  have hqNe : q ≠ 0 := by intro h; rw [h, abs_zero] at hq; linarith
  have hEvalPos : 0 < q → ∀ z : ℝ,
      pV (rectInd x₀ x₁ y₀ y₁) (z / p) 0 (q / p) =
        clippedLength y₀ y₁ ((p / q) * x₀) ((p / q) * x₁) (-z / q) := by
    intro hqPos z
    unfold pV clippedLength
    simp_rw [extendZero_rectInd_eq hx₀ hx₁ hy₀ hy₁]
    have hInt := integral_step_interval_zero_one
      (f := fun t => rectInd x₀ x₁ y₀ y₁ (z / p + q / p * (t - 0), t))
      (α := max y₀ ((p / q) * x₀ + -z / q)) (β := min y₁ ((p / q) * x₁ + -z / q)) (c := 1)
      (le_trans hy₀ (le_max_left _ _)) (le_trans (min_le_left _ _) hy₁)
      (fun t h1 h2 => by
        have hyL : y₀ < t := lt_of_le_of_lt (le_max_left _ _) h1
        have hyR : t < y₁ := lt_of_lt_of_le h2 (min_le_left _ _)
        have ht1 : (p / q) * x₀ + -z / q < t := lt_of_le_of_lt (le_max_right _ _) h1
        have ht2 : t < (p / q) * x₁ + -z / q := lt_of_lt_of_le h2 (min_le_right _ _)
        have hqpPos : 0 < q / p := div_pos hqPos hp
        have hx0 : x₀ < z / p + q / p * (t - 0) := by
          have h'' := mul_lt_mul_of_pos_left ht1 hqpPos
          have hCanc : (q / p) * ((p / q) * x₀ + -z / q) = x₀ - z / p := by field_simp [hp.ne', hqPos.ne']; ring
          linarith
        have hx1 : z / p + q / p * (t - 0) < x₁ := by
          have h'' := mul_lt_mul_of_pos_left ht2 hqpPos
          have hCanc : (q / p) * ((p / q) * x₁ + -z / q) = x₁ - z / p := by field_simp [hp.ne', hqPos.ne']; ring
          linarith
        unfold rectInd; rw [if_pos ⟨hx0.le, hx1, hyL.le, hyR⟩])
      (fun t ht => by
        unfold rectInd; rw [if_neg]; rintro ⟨h1, _, h3, _⟩
        rcases lt_max_iff.mp ht with hlt | hlt
        · linarith
        · have hqpPos : 0 < q / p := div_pos hqPos hp
          have h'' := mul_lt_mul_of_pos_left hlt hqpPos
          have hCanc : (q / p) * ((p / q) * x₀ + -z / q) = x₀ - z / p := by field_simp [hp.ne', hqPos.ne']; ring
          linarith)
      (fun t ht => by
        unfold rectInd; rw [if_neg]; rintro ⟨_, h2, _, h4⟩
        rcases min_lt_iff.mp ht with hlt | hlt
        · linarith
        · have hqpPos : 0 < q / p := div_pos hqPos hp
          have h'' := mul_lt_mul_of_pos_left hlt hqpPos
          have hCanc : (q / p) * ((p / q) * x₁ + -z / q) = x₁ - z / p := by field_simp [hp.ne', hqPos.ne']; ring
          linarith)
    simpa [one_mul] using hInt
  have hEvalNeg : q < 0 → ∀ z : ℝ,
      pV (rectInd x₀ x₁ y₀ y₁) (z / p) 0 (q / p) =
        clippedLength y₀ y₁ ((p / q) * x₁) ((p / q) * x₀) (-z / q) := by
    intro hqNeg z
    unfold pV clippedLength
    simp_rw [extendZero_rectInd_eq hx₀ hx₁ hy₀ hy₁]
    have hInt := integral_step_interval_zero_one
      (f := fun t => rectInd x₀ x₁ y₀ y₁ (z / p + q / p * (t - 0), t))
      (α := max y₀ ((p / q) * x₁ + -z / q)) (β := min y₁ ((p / q) * x₀ + -z / q)) (c := 1)
      (le_trans hy₀ (le_max_left _ _)) (le_trans (min_le_left _ _) hy₁)
      (fun t h1 h2 => by
        have hyL : y₀ < t := lt_of_le_of_lt (le_max_left _ _) h1
        have hyR : t < y₁ := lt_of_lt_of_le h2 (min_le_left _ _)
        have ht1 : (p / q) * x₁ + -z / q < t := lt_of_le_of_lt (le_max_right _ _) h1
        have ht2 : t < (p / q) * x₀ + -z / q := lt_of_lt_of_le h2 (min_le_right _ _)
        have hqpNeg : q / p < 0 := div_neg_of_neg_of_pos hqNeg hp
        have hx1 : z / p + q / p * (t - 0) < x₁ := by
          have h'' := mul_lt_mul_of_neg_left ht1 hqpNeg
          have hCanc : (q / p) * ((p / q) * x₁ + -z / q) = x₁ - z / p := by field_simp [hp.ne', hqNeg.ne]; ring
          linarith
        have hx0 : x₀ < z / p + q / p * (t - 0) := by
          have h'' := mul_lt_mul_of_neg_left ht2 hqpNeg
          have hCanc : (q / p) * ((p / q) * x₀ + -z / q) = x₀ - z / p := by field_simp [hp.ne', hqNeg.ne]; ring
          linarith
        unfold rectInd; rw [if_pos ⟨hx0.le, hx1, hyL.le, hyR⟩])
      (fun t ht => by
        unfold rectInd; rw [if_neg]; rintro ⟨_, h2, h3, _⟩
        rcases lt_max_iff.mp ht with hlt | hlt
        · linarith
        · have hqpNeg : q / p < 0 := div_neg_of_neg_of_pos hqNeg hp
          have h'' := mul_lt_mul_of_neg_left hlt hqpNeg
          have hCanc : (q / p) * ((p / q) * x₁ + -z / q) = x₁ - z / p := by field_simp [hp.ne', hqNeg.ne]; ring
          linarith)
      (fun t ht => by
        unfold rectInd; rw [if_neg]; rintro ⟨h1, _, _, h4⟩
        rcases min_lt_iff.mp ht with hlt | hlt
        · linarith
        · have hqpNeg : q / p < 0 := div_neg_of_neg_of_pos hqNeg hp
          have h'' := mul_lt_mul_of_neg_left hlt hqpNeg
          have hCanc : (q / p) * ((p / q) * x₀ + -z / q) = x₀ - z / p := by field_simp [hp.ne', hqNeg.ne]; ring
          linarith)
    simpa [one_mul] using hInt
  have hDivQ : 2 * |ξ - ξ'| / |q| ≤ 2 * |ξ - ξ'| := div_le_self (by positivity) hq
  rcases lt_or_gt_of_ne hqNe with hqNeg | hqPos
  · rw [hEvalNeg hqNeg ξ, hEvalNeg hqNeg ξ']
    exact le_trans (clippedLength_intercept_lipschitz _ _ _ _ _ _ _) hDivQ
  · rw [hEvalPos hqPos ξ, hEvalPos hqPos ξ']
    exact le_trans (clippedLength_intercept_lipschitz _ _ _ _ _ _ _) hDivQ

/-- Exact rectangle chord Lipschitz bound for every non-axis Band-1 direction `d` (`0 < d.2 ∧ d.1 ≠ 0`). -/
private lemma rectInd_pChord_nonaxis_lipschitz {x₀ x₁ y₀ y₁ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : x₁ ≤ 1) (hy₀ : 0 ≤ y₀) (hy₁ : y₁ ≤ 1)
    {d : ℤ × ℤ} (hd2 : 0 < d.2) (hd1 : d.1 ≠ 0) (ξ ξ' : ℝ) :
    |pChord (rectInd x₀ x₁ y₀ y₁) d (paperLineBasePtOfIntercept d ξ).1 (paperLineBasePtOfIntercept d ξ).2 -
     pChord (rectInd x₀ x₁ y₀ y₁) d (paperLineBasePtOfIntercept d ξ').1 (paperLineBasePtOfIntercept d ξ').2| ≤
      2 * |ξ - ξ'| := by
  have hNe1 : d ≠ (1, 0) := by intro h; rw [h] at hd2; omega
  have hNe2 : d ≠ (0, 1) := by intro h; rw [h] at hd1; exact hd1 rfl
  have hBase : ∀ z : ℝ, paperLineBasePtOfIntercept d z = (z / (d.2 : ℝ), 0) := fun z => by
    unfold paperLineBasePtOfIntercept; rw [if_neg hNe1, if_neg hNe2]
  rw [hBase ξ, hBase ξ']
  have hp1 : (1 : ℝ) ≤ (d.2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ d.2)
  have hq1 : (1 : ℝ) ≤ |(d.1 : ℝ)| := by
    have hNat : 1 ≤ d.1.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hd1)
    have hEq : |(d.1 : ℝ)| = (d.1.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [hEq]; exact_mod_cast hNat
  have hqNe : (d.1 : ℝ) ≠ 0 := by exact_mod_cast hd1
  unfold pChord
  split_ifs
  · exact rectInd_pH_nonaxis_lipschitz hx₀ hx₁ hy₀ hy₁ hp1 hqNe ξ ξ'
  · exact rectInd_pV_nonaxis_lipschitz hx₀ hx₁ hy₀ hy₁ (by linarith) hq1 ξ ξ'

/-- Axis constancy helper: if `M_dir > 0`, `A, B : ℤ`, and `ξ ∈ [b/M_dir, (b+1)/M_dir)`,
    then `A/M_dir ≤ ξ < B/M_dir ↔ A/M_dir ≤ b/M_dir < B/M_dir`. -/
private lemma axis_mem_ico_iff_left {M_dir : ℕ} (hM : 0 < M_dir) (A B b : ℤ) {ξ : ℝ}
    (hξ : ξ ∈ band1BandInterval M_dir b) :
    ((A : ℝ) / (M_dir : ℝ) ≤ ξ ∧ ξ < (B : ℝ) / (M_dir : ℝ)) ↔
    ((A : ℝ) / (M_dir : ℝ) ≤ (b : ℝ) / (M_dir : ℝ) ∧ (b : ℝ) / (M_dir : ℝ) < (B : ℝ) / (M_dir : ℝ)) := by
  have hMR : (0 : ℝ) < (M_dir : ℝ) := Nat.cast_pos.mpr hM
  have hbLo : (b : ℝ) ≤ ξ * (M_dir : ℝ) := (div_le_iff₀ hMR).mp hξ.1
  have hbHi : ξ * (M_dir : ℝ) < (b : ℝ) + 1 := (lt_div_iff₀ hMR).mp hξ.2
  have hA : (A : ℝ) / (M_dir : ℝ) ≤ ξ ↔ A ≤ b := by
    rw [div_le_iff₀ hMR]
    constructor
    · intro h
      have hLt : (A : ℝ) < (b : ℝ) + 1 := by linarith
      have hZ : A < b + 1 := by exact_mod_cast hLt
      omega
    · intro h
      have hR : (A : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
      linarith
  have hB : ξ < (B : ℝ) / (M_dir : ℝ) ↔ b < B := by
    rw [lt_div_iff₀ hMR]
    constructor
    · intro h
      have hLt : (b : ℝ) < (B : ℝ) := by linarith
      exact_mod_cast hLt
    · intro h
      have hZ : b + 1 ≤ B := by omega
      have hR : (b : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hZ
      linarith
  have hA0 : (A : ℝ) / (M_dir : ℝ) ≤ (b : ℝ) / (M_dir : ℝ) ↔ A ≤ b := by
    rw [div_le_div_iff_of_pos_right hMR]; exact_mod_cast Iff.rfl
  have hB0 : (b : ℝ) / (M_dir : ℝ) < (B : ℝ) / (M_dir : ℝ) ↔ b < B := by
    rw [div_lt_div_iff_of_pos_right hMR]; exact_mod_cast Iff.rfl
  rw [hA, hB, hA0, hB0]

private lemma unifiedStageDensityInc_eq_rectSum (st : Fin 10594) (p : ℝ × ℝ) :
    unifiedStageDensityInc st p =
      if st.1 < 10000 then
        (((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((19960 : ℝ) / 10000)) *
          rectInd 0 1 ((3 : ℝ) * (st.1 : ℝ) / 80000) ((3 : ℝ) * ((st.1 : ℝ) + 1) / 80000) p
      else
        ∑ cx ∈ Finset.range 400, ∑ cy ∈ Finset.range 400,
          (if 150 ≤ cy ∧ gridTreeGet certStageGrid cy cx = (st.1 - 10000) + 1 then
            ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((gridTreeGet certValGrid cy cx : ℝ) / 10000)
          else 0) *
          rectInd ((cx : ℝ) / 400) (((cx : ℝ) + 1) / 400) ((cy : ℝ) / 400) (((cy : ℝ) + 1) / 400) p := by
  unfold unifiedStageDensityInc unifiedStageDensityIncGen
  by_cases hPh1 : st.1 < 10000
  · simp only [hPh1, ↓reduceIte]
    by_cases hBox : 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1
    · rw [ite_eq_left_iff.mpr fun h => absurd hBox h]
      by_cases hY : (3 : ℝ) * (st.1 : ℝ) / 80000 ≤ p.2 ∧ p.2 < (3 : ℝ) * ((st.1 : ℝ) + 1) / 80000
      · have hR : rectInd 0 1 ((3 : ℝ) * (st.1 : ℝ) / 80000) ((3 : ℝ) * ((st.1 : ℝ) + 1) / 80000) p = 1 :=
          ite_eq_left_iff.mpr fun h => absurd ⟨hBox.1, hBox.2.1, hY.1, hY.2⟩ h
        rw [ite_eq_left_iff.mpr fun h => absurd hY h, hR, mul_one]
      · have hR : rectInd 0 1 ((3 : ℝ) * (st.1 : ℝ) / 80000) ((3 : ℝ) * ((st.1 : ℝ) + 1) / 80000) p = 0 :=
          ite_eq_right_iff.mpr fun h => absurd ⟨h.2.2.1, h.2.2.2⟩ hY
        rw [ite_eq_right_iff.mpr fun h => absurd h hY, hR, mul_zero]
    · have hR : rectInd 0 1 ((3 : ℝ) * (st.1 : ℝ) / 80000) ((3 : ℝ) * ((st.1 : ℝ) + 1) / 80000) p = 0 :=
        ite_eq_right_iff.mpr (fun h => absurd ⟨h.1, h.2.1,
          le_trans (by positivity) h.2.2.1,
          lt_of_lt_of_le h.2.2.2 (by
            have hs : (st.1 : ℝ) + 1 ≤ 10000 := by exact_mod_cast (by omega : st.1 + 1 ≤ 10000)
            linarith)⟩ hBox)
      rw [ite_eq_right_iff.mpr fun h => absurd h hBox, hR, mul_zero]
  · simp only [hPh1, ↓reduceIte]
    by_cases hBox : 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1
    · rw [ite_eq_left_iff.mpr fun h => absurd hBox h]
      set cx0 := Nat.floor (400 * p.1)
      set cy0 := Nat.floor (400 * p.2)
      have hcx0 : cx0 < 400 := (Nat.floor_lt (by linarith [hBox.1])).mpr (by push_cast; linarith [hBox.2.1])
      have hcy0 : cy0 < 400 := (Nat.floor_lt (by linarith [hBox.2.2.1])).mpr (by push_cast; linarith [hBox.2.2.2])
      have hUniqueX : ∀ cx : ℕ, ((cx : ℝ) / 400 ≤ p.1 ∧ p.1 < ((cx : ℝ) + 1) / 400) ↔ cx = cx0 := fun cx => by
        constructor
        · rintro ⟨h1, h2⟩
          symm; rw [Nat.floor_eq_iff (by linarith [hBox.1])]
          exact ⟨by linarith, by linarith⟩
        · rintro rfl
          have hF1 : (cx0 : ℝ) ≤ 400 * p.1 := Nat.floor_le (by linarith [hBox.1])
          have hF2 : 400 * p.1 < (cx0 : ℝ) + 1 := Nat.lt_floor_add_one _
          exact ⟨by linarith, by linarith⟩
      have hUniqueY : ∀ cy : ℕ, ((cy : ℝ) / 400 ≤ p.2 ∧ p.2 < ((cy : ℝ) + 1) / 400) ↔ cy = cy0 := fun cy => by
        constructor
        · rintro ⟨h1, h2⟩
          symm; rw [Nat.floor_eq_iff (by linarith [hBox.2.2.1])]
          exact ⟨by linarith, by linarith⟩
        · rintro rfl
          have hF1 : (cy0 : ℝ) ≤ 400 * p.2 := Nat.floor_le (by linarith [hBox.2.2.1])
          have hF2 : 400 * p.2 < (cy0 : ℝ) + 1 := Nat.lt_floor_add_one _
          exact ⟨by linarith, by linarith⟩
      symm
      rw [Finset.sum_eq_single cx0]
      · rw [Finset.sum_eq_single cy0]
        · have hR : rectInd ((cx0 : ℝ) / 400) (((cx0 : ℝ) + 1) / 400)
              ((cy0 : ℝ) / 400) (((cy0 : ℝ) + 1) / 400) p = 1 :=
            if_pos ⟨((hUniqueX cx0).mpr rfl).1, ((hUniqueX cx0).mpr rfl).2,
              ((hUniqueY cy0).mpr rfl).1, ((hUniqueY cy0).mpr rfl).2⟩
          rw [hR, mul_one]
        · intro cy _ hne
          have hR : rectInd ((cx0 : ℝ) / 400) (((cx0 : ℝ) + 1) / 400)
              ((cy : ℝ) / 400) (((cy : ℝ) + 1) / 400) p = 0 :=
            if_neg (fun h => hne ((hUniqueY cy).mp ⟨h.2.2.1, h.2.2.2⟩))
          rw [hR, mul_zero]
        · intro hNot; exact absurd (Finset.mem_range.mpr hcy0) hNot
      · intro cx _ hne
        refine Finset.sum_eq_zero fun cy _ => ?_
        have hR : rectInd ((cx : ℝ) / 400) (((cx : ℝ) + 1) / 400)
            ((cy : ℝ) / 400) (((cy : ℝ) + 1) / 400) p = 0 :=
          if_neg (fun h => hne ((hUniqueX cx).mp ⟨h.1, h.2.1⟩))
        rw [hR, mul_zero]
      · intro hNot; exact absurd (Finset.mem_range.mpr hcx0) hNot
    · simp only [hBox, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun cx hcx => Finset.sum_eq_zero fun cy hcy => ?_
      have hcxLt : (cx : ℝ) + 1 ≤ 400 := by exact_mod_cast (by have := Finset.mem_range.mp hcx; omega : cx + 1 ≤ 400)
      have hcyLt : (cy : ℝ) + 1 ≤ 400 := by exact_mod_cast (by have := Finset.mem_range.mp hcy; omega : cy + 1 ≤ 400)
      have hR : rectInd ((cx : ℝ) / 400) (((cx : ℝ) + 1) / 400)
          ((cy : ℝ) / 400) (((cy : ℝ) + 1) / 400) p = 0 :=
        if_neg (fun h => hBox ⟨le_trans (by positivity) h.1, lt_of_lt_of_le h.2.1 (by linarith),
          le_trans (by positivity) h.2.2.1, lt_of_lt_of_le h.2.2.2 (by linarith)⟩)
      rw [hR, mul_zero]

private lemma extendZero_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    extendZero (fun q => c * f q) p = c * extendZero f p := by
  unfold extendZero; split_ifs <;> ring

private lemma extendZero_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    extendZero (fun q => ∑ i ∈ s, f i q) p = ∑ i ∈ s, extendZero (f i) p := by
  unfold extendZero; split_ifs <;> simp

private lemma unifiedStageDensityInc_intervalIntegrable_H (st : Fin 10594) (x y s : ℝ) :
    IntervalIntegrable (fun t => extendZero (unifiedStageDensityInc st) (t, y + s * (t - x)))
      MeasureTheory.volume 0 1 := by
  have hFun : (fun t => extendZero (unifiedStageDensityInc st) (t, y + s * (t - x))) =
      if st.1 < 10000 then
        fun t => (((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((19960 : ℝ) / 10000)) *
          extendZero (rectInd 0 1 ((3 : ℝ) * (st.1 : ℝ) / 80000) ((3 : ℝ) * ((st.1 : ℝ) + 1) / 80000))
            (t, y + s * (t - x))
      else
        fun t => ∑ cx ∈ Finset.range 400, ∑ cy ∈ Finset.range 400,
          (if 150 ≤ cy ∧ gridTreeGet certStageGrid cy cx = (st.1 - 10000) + 1 then
            ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((gridTreeGet certValGrid cy cx : ℝ) / 10000)
          else 0) *
          extendZero (rectInd ((cx : ℝ) / 400) (((cx : ℝ) + 1) / 400) ((cy : ℝ) / 400) (((cy : ℝ) + 1) / 400))
            (t, y + s * (t - x)) := by
    split_ifs with hPh1
    · ext t
      have hEq : unifiedStageDensityInc st = fun p =>
          (((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((19960 : ℝ) / 10000)) *
            rectInd 0 1 ((3 : ℝ) * (st.1 : ℝ) / 80000) ((3 : ℝ) * ((st.1 : ℝ) + 1) / 80000) p := by
        ext p; rw [unifiedStageDensityInc_eq_rectSum, if_pos hPh1]
      rw [hEq, extendZero_const_mul]
    · ext t
      have hEq : unifiedStageDensityInc st = fun p =>
          ∑ cx ∈ Finset.range 400, ∑ cy ∈ Finset.range 400,
            (if 150 ≤ cy ∧ gridTreeGet certStageGrid cy cx = (st.1 - 10000) + 1 then
              ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((gridTreeGet certValGrid cy cx : ℝ) / 10000)
            else 0) *
            rectInd ((cx : ℝ) / 400) (((cx : ℝ) + 1) / 400) ((cy : ℝ) / 400) (((cy : ℝ) + 1) / 400) p := by
        ext p; rw [unifiedStageDensityInc_eq_rectSum, if_neg hPh1]
      rw [hEq, extendZero_finset_sum]
      refine Finset.sum_congr rfl fun cx _ => ?_
      rw [extendZero_finset_sum]
      refine Finset.sum_congr rfl fun cy _ => ?_
      rw [extendZero_const_mul]
  rw [hFun]
  split_ifs with hPh1
  · have hy1 : (3 : ℝ) * ((st.1 : ℝ) + 1) / 80000 ≤ 1 := by
      have hs : (st.1 : ℝ) + 1 ≤ 10000 := by exact_mod_cast (by omega : st.1 + 1 ≤ 10000)
      linarith
    exact (rectInd_pH_integrable le_rfl le_rfl (by positivity) hy1 x y s).const_mul _
  · refine intervalIntegrable_finset_sum _ fun cx hcx => ?_
    refine intervalIntegrable_finset_sum _ fun cy hcy => ?_
    have hx1 : ((cx : ℝ) + 1) / 400 ≤ 1 := by
      have : (cx : ℝ) + 1 ≤ 400 := by exact_mod_cast (by have := Finset.mem_range.mp hcx; omega : cx + 1 ≤ 400)
      linarith
    have hy1 : ((cy : ℝ) + 1) / 400 ≤ 1 := by
      have : (cy : ℝ) + 1 ≤ 400 := by exact_mod_cast (by have := Finset.mem_range.mp hcy; omega : cy + 1 ≤ 400)
      linarith
    exact (rectInd_pH_integrable (by positivity) hx1 (by positivity) hy1 x y s).const_mul _

private lemma unifiedStageDensityInc_intervalIntegrable_V (st : Fin 10594) (x y s : ℝ) :
    IntervalIntegrable (fun t => extendZero (unifiedStageDensityInc st) (x + s * (t - y), t))
      MeasureTheory.volume 0 1 := by
  have hFun : (fun t => extendZero (unifiedStageDensityInc st) (x + s * (t - y), t)) =
      if st.1 < 10000 then
        fun t => (((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((19960 : ℝ) / 10000)) *
          extendZero (rectInd 0 1 ((3 : ℝ) * (st.1 : ℝ) / 80000) ((3 : ℝ) * ((st.1 : ℝ) + 1) / 80000))
            (x + s * (t - y), t)
      else
        fun t => ∑ cx ∈ Finset.range 400, ∑ cy ∈ Finset.range 400,
          (if 150 ≤ cy ∧ gridTreeGet certStageGrid cy cx = (st.1 - 10000) + 1 then
            ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((gridTreeGet certValGrid cy cx : ℝ) / 10000)
          else 0) *
          extendZero (rectInd ((cx : ℝ) / 400) (((cx : ℝ) + 1) / 400) ((cy : ℝ) / 400) (((cy : ℝ) + 1) / 400))
            (x + s * (t - y), t) := by
    split_ifs with hPh1
    · ext t
      have hEq : unifiedStageDensityInc st = fun p =>
          (((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((19960 : ℝ) / 10000)) *
            rectInd 0 1 ((3 : ℝ) * (st.1 : ℝ) / 80000) ((3 : ℝ) * ((st.1 : ℝ) + 1) / 80000) p := by
        ext p; rw [unifiedStageDensityInc_eq_rectSum, if_pos hPh1]
      rw [hEq, extendZero_const_mul]
    · ext t
      have hEq : unifiedStageDensityInc st = fun p =>
          ∑ cx ∈ Finset.range 400, ∑ cy ∈ Finset.range 400,
            (if 150 ≤ cy ∧ gridTreeGet certStageGrid cy cx = (st.1 - 10000) + 1 then
              ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((gridTreeGet certValGrid cy cx : ℝ) / 10000)
            else 0) *
            rectInd ((cx : ℝ) / 400) (((cx : ℝ) + 1) / 400) ((cy : ℝ) / 400) (((cy : ℝ) + 1) / 400) p := by
        ext p; rw [unifiedStageDensityInc_eq_rectSum, if_neg hPh1]
      rw [hEq, extendZero_finset_sum]
      refine Finset.sum_congr rfl fun cx _ => ?_
      rw [extendZero_finset_sum]
      refine Finset.sum_congr rfl fun cy _ => ?_
      rw [extendZero_const_mul]
  rw [hFun]
  split_ifs with hPh1
  · have hy1 : (3 : ℝ) * ((st.1 : ℝ) + 1) / 80000 ≤ 1 := by
      have hs : (st.1 : ℝ) + 1 ≤ 10000 := by exact_mod_cast (by omega : st.1 + 1 ≤ 10000)
      linarith
    exact (rectInd_pV_integrable le_rfl le_rfl (by positivity) hy1 x y s).const_mul _
  · refine intervalIntegrable_finset_sum _ fun cx hcx => ?_
    refine intervalIntegrable_finset_sum _ fun cy hcy => ?_
    have hx1 : ((cx : ℝ) + 1) / 400 ≤ 1 := by
      have : (cx : ℝ) + 1 ≤ 400 := by exact_mod_cast (by have := Finset.mem_range.mp hcx; omega : cx + 1 ≤ 400)
      linarith
    have hy1 : ((cy : ℝ) + 1) / 400 ≤ 1 := by
      have : (cy : ℝ) + 1 ≤ 400 := by exact_mod_cast (by have := Finset.mem_range.mp hcy; omega : cy + 1 ≤ 400)
      linarith
    exact (rectInd_pV_integrable (by positivity) hx1 (by positivity) hy1 x y s).const_mul _

private lemma unifiedStageDensityInc_pChord_expand (st : Fin 10594) (d : ℤ × ℤ) (x y : ℝ) :
    pChord (unifiedStageDensityInc st) d x y =
      if st.1 < 10000 then
        (((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((19960 : ℝ) / 10000)) *
          pChord (rectInd 0 1 ((3 : ℝ) * (st.1 : ℝ) / 80000) ((3 : ℝ) * ((st.1 : ℝ) + 1) / 80000)) d x y
      else
        ∑ cx ∈ Finset.range 400, ∑ cy ∈ Finset.range 400,
          (if 150 ≤ cy ∧ gridTreeGet certStageGrid cy cx = (st.1 - 10000) + 1 then
            ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((gridTreeGet certValGrid cy cx : ℝ) / 10000)
          else 0) *
          pChord (rectInd ((cx : ℝ) / 400) (((cx : ℝ) + 1) / 400) ((cy : ℝ) / 400) (((cy : ℝ) + 1) / 400))
            d x y := by
  unfold pChord pH pV
  split_ifs with hSlope hPh1 hPh1
  · have hEq : unifiedStageDensityInc st = fun p =>
        (((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((19960 : ℝ) / 10000)) *
          rectInd 0 1 ((3 : ℝ) * (st.1 : ℝ) / 80000) ((3 : ℝ) * ((st.1 : ℝ) + 1) / 80000) p := by
      ext p; rw [unifiedStageDensityInc_eq_rectSum, if_pos hPh1]
    simp_rw [hEq, extendZero_const_mul, intervalIntegral.integral_const_mul]
  · have hEq : unifiedStageDensityInc st = fun p =>
        ∑ cx ∈ Finset.range 400, ∑ cy ∈ Finset.range 400,
          (if 150 ≤ cy ∧ gridTreeGet certStageGrid cy cx = (st.1 - 10000) + 1 then
            ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((gridTreeGet certValGrid cy cx : ℝ) / 10000)
          else 0) *
          rectInd ((cx : ℝ) / 400) (((cx : ℝ) + 1) / 400) ((cy : ℝ) / 400) (((cy : ℝ) + 1) / 400) p := by
      ext p; rw [unifiedStageDensityInc_eq_rectSum, if_neg hPh1]
    simp_rw [hEq, extendZero_finset_sum]
    rw [intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun cx hcx => ?_
      have hx1 : ((cx : ℝ) + 1) / 400 ≤ 1 := by
        have : (cx : ℝ) + 1 ≤ 400 := by exact_mod_cast (by have := Finset.mem_range.mp hcx; omega : cx + 1 ≤ 400)
        linarith
      rw [intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun cy _ => ?_
        simp_rw [extendZero_const_mul, intervalIntegral.integral_const_mul]
      · intro cy hcy
        have hy1 : ((cy : ℝ) + 1) / 400 ≤ 1 := by
          have : (cy : ℝ) + 1 ≤ 400 := by exact_mod_cast (by have := Finset.mem_range.mp hcy; omega : cy + 1 ≤ 400)
          linarith
        simp_rw [extendZero_const_mul]
        exact (rectInd_pH_integrable (by positivity) hx1 (by positivity) hy1 _ _ _).const_mul _
    · intro cx hcx
      have hx1 : ((cx : ℝ) + 1) / 400 ≤ 1 := by
        have : (cx : ℝ) + 1 ≤ 400 := by exact_mod_cast (by have := Finset.mem_range.mp hcx; omega : cx + 1 ≤ 400)
        linarith
      refine intervalIntegrable_finset_sum _ fun cy hcy => ?_
      have hy1 : ((cy : ℝ) + 1) / 400 ≤ 1 := by
        have : (cy : ℝ) + 1 ≤ 400 := by exact_mod_cast (by have := Finset.mem_range.mp hcy; omega : cy + 1 ≤ 400)
        linarith
      simp_rw [extendZero_const_mul]
      exact (rectInd_pH_integrable (by positivity) hx1 (by positivity) hy1 _ _ _).const_mul _
  · have hEq : unifiedStageDensityInc st = fun p =>
        (((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((19960 : ℝ) / 10000)) *
          rectInd 0 1 ((3 : ℝ) * (st.1 : ℝ) / 80000) ((3 : ℝ) * ((st.1 : ℝ) + 1) / 80000) p := by
      ext p; rw [unifiedStageDensityInc_eq_rectSum, if_pos hPh1]
    simp_rw [hEq, extendZero_const_mul, intervalIntegral.integral_const_mul]
  · have hEq : unifiedStageDensityInc st = fun p =>
        ∑ cx ∈ Finset.range 400, ∑ cy ∈ Finset.range 400,
          (if 150 ≤ cy ∧ gridTreeGet certStageGrid cy cx = (st.1 - 10000) + 1 then
            ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((gridTreeGet certValGrid cy cx : ℝ) / 10000)
          else 0) *
          rectInd ((cx : ℝ) / 400) (((cx : ℝ) + 1) / 400) ((cy : ℝ) / 400) (((cy : ℝ) + 1) / 400) p := by
      ext p; rw [unifiedStageDensityInc_eq_rectSum, if_neg hPh1]
    simp_rw [hEq, extendZero_finset_sum]
    rw [intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun cx hcx => ?_
      have hx1 : ((cx : ℝ) + 1) / 400 ≤ 1 := by
        have : (cx : ℝ) + 1 ≤ 400 := by exact_mod_cast (by have := Finset.mem_range.mp hcx; omega : cx + 1 ≤ 400)
        linarith
      rw [intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun cy _ => ?_
        simp_rw [extendZero_const_mul, intervalIntegral.integral_const_mul]
      · intro cy hcy
        have hy1 : ((cy : ℝ) + 1) / 400 ≤ 1 := by
          have : (cy : ℝ) + 1 ≤ 400 := by exact_mod_cast (by have := Finset.mem_range.mp hcy; omega : cy + 1 ≤ 400)
          linarith
        simp_rw [extendZero_const_mul]
        exact (rectInd_pV_integrable (by positivity) hx1 (by positivity) hy1 _ _ _).const_mul _
    · intro cx hcx
      have hx1 : ((cx : ℝ) + 1) / 400 ≤ 1 := by
        have : (cx : ℝ) + 1 ≤ 400 := by exact_mod_cast (by have := Finset.mem_range.mp hcx; omega : cx + 1 ≤ 400)
        linarith
      refine intervalIntegrable_finset_sum _ fun cy hcy => ?_
      have hy1 : ((cy : ℝ) + 1) / 400 ≤ 1 := by
        have : (cy : ℝ) + 1 ≤ 400 := by exact_mod_cast (by have := Finset.mem_range.mp hcy; omega : cy + 1 ≤ 400)
        linarith
      simp_rw [extendZero_const_mul]
      exact (rectInd_pV_integrable (by positivity) hx1 (by positivity) hy1 _ _ _).const_mul _

private lemma unifiedStageDensityInc_pChord_const_H {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (st : Fin 10594) (b : ℤ) {ξ : ℝ} (hξ : ξ ∈ band1BandInterval M_dir b) :
    pChord (unifiedStageDensityInc st) (1, 0) 0 ξ =
      pChord (unifiedStageDensityInc st) (1, 0) 0 ((b : ℝ) / (M_dir : ℝ)) := by
  have hMR : (0 : ℝ) < (M_dir : ℝ) := Nat.cast_pos.mpr hM
  obtain ⟨K, hK⟩ := hDiv80k
  have hKPos : 0 < K := by omega
  have hMK : (M_dir : ℝ) = 80000 * (K : ℝ) := by exact_mod_cast hK
  rw [unifiedStageDensityInc_pChord_expand, unifiedStageDensityInc_pChord_expand]
  have hRectH : ∀ x₀ x₁ : ℝ, 0 ≤ x₀ → x₁ ≤ 1 → ∀ A B : ℤ, 0 ≤ A → B ≤ (M_dir : ℤ) →
      pChord (rectInd x₀ x₁ ((A : ℝ) / (M_dir : ℝ)) ((B : ℝ) / (M_dir : ℝ))) (1, 0) 0 ξ =
      pChord (rectInd x₀ x₁ ((A : ℝ) / (M_dir : ℝ)) ((B : ℝ) / (M_dir : ℝ))) (1, 0) 0 ((b : ℝ) / (M_dir : ℝ)) := by
    intro x₀ x₁ hx₀ hx₁ A B hA hB
    have hy₀ : 0 ≤ (A : ℝ) / (M_dir : ℝ) := div_nonneg (by exact_mod_cast hA) hMR.le
    have hy₁ : (B : ℝ) / (M_dir : ℝ) ≤ 1 := (div_le_one hMR).mpr (by exact_mod_cast hB)
    unfold pChord pH
    simp only [show ((0 : ℤ).natAbs ≤ (1 : ℤ).natAbs) by decide, ↓reduceIte,
      Int.cast_zero, Int.cast_one, zero_div, zero_mul, add_zero]
    simp_rw [extendZero_rectInd_eq hx₀ hx₁ hy₀ hy₁]
    apply intervalIntegral.integral_congr
    intro t _
    unfold rectInd
    have hIff := axis_mem_ico_iff_left hM A B b hξ
    simp only [← and_assoc, hIff]
  split_ifs with hPh1
  · apply congrArg (HMul.hMul _)
    have hA : (3 : ℝ) * (st.1 : ℝ) / 80000 = (((3 * st.1 * K : ℕ) : ℤ) : ℝ) / (M_dir : ℝ) := by
      rw [hMK]; push_cast; field_simp [(Nat.cast_pos.mpr hKPos).ne']
    have hB : (3 : ℝ) * ((st.1 : ℝ) + 1) / 80000 = (((3 * (st.1 + 1) * K : ℕ) : ℤ) : ℝ) / (M_dir : ℝ) := by
      rw [hMK]; push_cast; field_simp [(Nat.cast_pos.mpr hKPos).ne']
    rw [hA, hB]
    exact hRectH 0 1 le_rfl le_rfl _ _ (Int.natCast_nonneg _)
      (by exact_mod_cast (by nlinarith : 3 * (st.1 + 1) * K ≤ M_dir))
  · refine Finset.sum_congr rfl fun cx hcx => Finset.sum_congr rfl fun cy hcy => ?_
    apply congrArg (HMul.hMul _)
    have hx1 : ((cx : ℝ) + 1) / 400 ≤ 1 := by
      have : (cx : ℝ) + 1 ≤ 400 := by exact_mod_cast (by have := Finset.mem_range.mp hcx; omega : cx + 1 ≤ 400)
      linarith
    have hA : (cy : ℝ) / 400 = (((200 * cy * K : ℕ) : ℤ) : ℝ) / (M_dir : ℝ) := by
      rw [hMK]; push_cast; field_simp [(Nat.cast_pos.mpr hKPos).ne']; ring
    have hB : ((cy : ℝ) + 1) / 400 = (((200 * (cy + 1) * K : ℕ) : ℤ) : ℝ) / (M_dir : ℝ) := by
      rw [hMK]; push_cast; field_simp [(Nat.cast_pos.mpr hKPos).ne']; ring
    rw [hA, hB]
    exact hRectH _ _ (by positivity) hx1 _ _ (Int.natCast_nonneg _)
      (by exact_mod_cast (by have := Finset.mem_range.mp hcy; nlinarith : 200 * (cy + 1) * K ≤ M_dir))

private lemma unifiedStageDensityInc_pChord_const_V {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (st : Fin 10594) (b : ℤ) {ξ : ℝ} (hξ : ξ ∈ band1BandInterval M_dir b) :
    pChord (unifiedStageDensityInc st) (0, 1) ξ 0 =
      pChord (unifiedStageDensityInc st) (0, 1) ((b : ℝ) / (M_dir : ℝ)) 0 := by
  have hMR : (0 : ℝ) < (M_dir : ℝ) := Nat.cast_pos.mpr hM
  obtain ⟨K, hK⟩ := hDiv80k
  have hKPos : 0 < K := by omega
  have hMK : (M_dir : ℝ) = 80000 * (K : ℝ) := by exact_mod_cast hK
  rw [unifiedStageDensityInc_pChord_expand, unifiedStageDensityInc_pChord_expand]
  have hRectV : ∀ y₀ y₁ : ℝ, 0 ≤ y₀ → y₁ ≤ 1 → ∀ A B : ℤ, 0 ≤ A → B ≤ (M_dir : ℤ) →
      pChord (rectInd ((A : ℝ) / (M_dir : ℝ)) ((B : ℝ) / (M_dir : ℝ)) y₀ y₁) (0, 1) ξ 0 =
      pChord (rectInd ((A : ℝ) / (M_dir : ℝ)) ((B : ℝ) / (M_dir : ℝ)) y₀ y₁) (0, 1) ((b : ℝ) / (M_dir : ℝ)) 0 := by
    intro y₀ y₁ hy₀ hy₁ A B hA hB
    have hx₀ : 0 ≤ (A : ℝ) / (M_dir : ℝ) := div_nonneg (by exact_mod_cast hA) hMR.le
    have hx₁ : (B : ℝ) / (M_dir : ℝ) ≤ 1 := (div_le_one hMR).mpr (by exact_mod_cast hB)
    unfold pChord pV
    simp only [show ¬ ((1 : ℤ).natAbs ≤ (0 : ℤ).natAbs) by decide, ↓reduceIte,
      Int.cast_zero, Int.cast_one, zero_div, zero_mul, add_zero]
    simp_rw [extendZero_rectInd_eq hx₀ hx₁ hy₀ hy₁]
    apply intervalIntegral.integral_congr
    intro t _
    unfold rectInd
    have hIff := axis_mem_ico_iff_left hM A B b hξ
    simp only [← and_assoc, hIff]
  split_ifs with hPh1
  · apply congrArg (HMul.hMul _)
    have hy1 : (3 : ℝ) * ((st.1 : ℝ) + 1) / 80000 ≤ 1 := by
      have hs : (st.1 : ℝ) + 1 ≤ 10000 := by exact_mod_cast (by omega : st.1 + 1 ≤ 10000)
      linarith
    have hA : ((0 : ℤ) : ℝ) / (M_dir : ℝ) = 0 := by simp
    have hB : ((M_dir : ℤ) : ℝ) / (M_dir : ℝ) = 1 := by
      push_cast; exact div_self hMR.ne'
    have hV := hRectV ((3 : ℝ) * (st.1 : ℝ) / 80000) ((3 : ℝ) * ((st.1 : ℝ) + 1) / 80000)
      (by positivity) hy1 0 (M_dir : ℤ) le_rfl le_rfl
    simpa only [hA, hB] using hV
  · refine Finset.sum_congr rfl fun cx hcx => Finset.sum_congr rfl fun cy hcy => ?_
    apply congrArg (HMul.hMul _)
    have hy1 : ((cy : ℝ) + 1) / 400 ≤ 1 := by
      have : (cy : ℝ) + 1 ≤ 400 := by exact_mod_cast (by have := Finset.mem_range.mp hcy; omega : cy + 1 ≤ 400)
      linarith
    have hA : (cx : ℝ) / 400 = (((200 * cx * K : ℕ) : ℤ) : ℝ) / (M_dir : ℝ) := by
      rw [hMK]; push_cast; field_simp [(Nat.cast_pos.mpr hKPos).ne']; ring
    have hB : ((cx : ℝ) + 1) / 400 = (((200 * (cx + 1) * K : ℕ) : ℤ) : ℝ) / (M_dir : ℝ) := by
      rw [hMK]; push_cast; field_simp [(Nat.cast_pos.mpr hKPos).ne']; ring
    rw [hA, hB]
    exact hRectV _ _ (by positivity) hy1 _ _ (Int.natCast_nonneg _)
      (by exact_mod_cast (by have := Finset.mem_range.mp hcx; nlinarith : 200 * (cx + 1) * K ≤ M_dir))

private lemma le_product_range_sup_local (M a b : ℕ) (f : ℕ → ℕ → ℕ) (ha : a < M) (hb : b < M) :
    f a b ≤ (Finset.range M ×ˢ Finset.range M).sup (fun q => f q.1 q.2) := by
  have hMem : (a, b) ∈ Finset.range M ×ˢ Finset.range M :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩
  exact Finset.le_sup (f := fun q : ℕ × ℕ => f q.1 q.2) hMem

private lemma valGrid_le_valGridMax (valFn : ℕ → ℕ → ℕ) {a b : ℕ} (ha : a < 400) (hb : b < 400) :
    valFn a b ≤ valGridMax valFn :=
  le_product_range_sup_local 400 a b valFn ha hb

private lemma unifiedStageDensityInc_pChord_nonaxis_osc_le {M_dir : ℕ} (hM : 0 < M_dir)
    (st : Fin 10594) {d : ℤ × ℤ} (hd2 : 0 < d.2) (hd1 : d.1 ≠ 0)
    (b : ℤ) {ξ : ℝ} (hξ : ξ ∈ band1BandInterval M_dir b) :
    let pt := paperLineBasePtOfIntercept d ξ
    let pt0 := paperLineBasePtOfIntercept d ((b : ℝ) / (M_dir : ℝ))
    pChord (unifiedStageDensityInc st) d pt.1 pt.2 ≤
      pChord (unifiedStageDensityInc st) d pt0.1 pt0.2 + (320000 : ℝ) * certValBound / (M_dir : ℝ) := by
  intro pt pt0
  have hMR : (0 : ℝ) < (M_dir : ℝ) := Nat.cast_pos.mpr hM
  have hDist : |ξ - (b : ℝ) / (M_dir : ℝ)| ≤ 1 / (M_dir : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hξ.1)]
    have hSub : ((b : ℝ) + 1) / (M_dir : ℝ) - (b : ℝ) / (M_dir : ℝ) = 1 / (M_dir : ℝ) := by ring
    linarith [hξ.2]
  rw [unifiedStageDensityInc_pChord_expand st d pt.1 pt.2, unifiedStageDensityInc_pChord_expand st d pt0.1 pt0.2]
  split_ifs with hPh1
  · have hy0 : (0 : ℝ) ≤ (3 : ℝ) * (st.1 : ℝ) / 80000 := by positivity
    have hy1 : (3 : ℝ) * ((st.1 : ℝ) + 1) / 80000 ≤ 1 := by
      have hs : (st.1 : ℝ) + 1 ≤ 10000 := by exact_mod_cast (by omega : st.1 + 1 ≤ 10000)
      linarith
    have hLip := rectInd_pChord_nonaxis_lipschitz le_rfl le_rfl hy0 hy1 hd2 hd1
      ξ ((b : ℝ) / (M_dir : ℝ))
    have hStep : pChord (rectInd 0 1 ((3 : ℝ) * (st.1 : ℝ) / 80000) ((3 : ℝ) * ((st.1 : ℝ) + 1) / 80000))
        d pt.1 pt.2 ≤
        pChord (rectInd 0 1 ((3 : ℝ) * (st.1 : ℝ) / 80000) ((3 : ℝ) * ((st.1 : ℝ) + 1) / 80000))
        d pt0.1 pt0.2 + 2 / (M_dir : ℝ) := by
      have h2 : 2 * |ξ - (b : ℝ) / (M_dir : ℝ)| ≤ 2 / (M_dir : ℝ) := by
        have hM2 := mul_le_mul_of_nonneg_left hDist (by norm_num : (0 : ℝ) ≤ 2)
        have hEq2 : 2 * (1 / (M_dir : ℝ)) = 2 / (M_dir : ℝ) := by ring
        linarith
      have := (abs_le.mp hLip).2
      linarith
    have hCoefLe : ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((19960 : ℝ) / 10000) ≤ certValBound := by
      have h2 : ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((19960 : ℝ) / 10000) ≤ 2 := by
        unfold certScaleNum certScaleDen; norm_num
      exact le_trans h2 certValBound_ge_two
    have hCoefNN : (0 : ℝ) ≤ ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((19960 : ℝ) / 10000) := by
      unfold certScaleNum certScaleDen; norm_num
    have hMul := mul_le_mul_of_nonneg_left hStep hCoefNN
    have hErr : ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((19960 : ℝ) / 10000) * (2 / (M_dir : ℝ)) ≤
        (320000 : ℝ) * certValBound / (M_dir : ℝ) := by
      have h1 : ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((19960 : ℝ) / 10000) * (2 / (M_dir : ℝ)) ≤
          certValBound * (2 / (M_dir : ℝ)) :=
        mul_le_mul_of_nonneg_right hCoefLe (by positivity)
      have h2 : certValBound * (2 / (M_dir : ℝ)) = 2 * certValBound / (M_dir : ℝ) := by ring
      have h3 : 2 * certValBound / (M_dir : ℝ) ≤ (320000 : ℝ) * certValBound / (M_dir : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [certValBound_pos]) hMR.le
      linarith
    linarith
  · have hTerm : ∀ cx ∈ Finset.range 400, ∀ cy ∈ Finset.range 400,
        (if 150 ≤ cy ∧ gridTreeGet certStageGrid cy cx = (st.1 - 10000) + 1 then
          ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((gridTreeGet certValGrid cy cx : ℝ) / 10000)
        else 0) *
          pChord (rectInd ((cx : ℝ) / 400) (((cx : ℝ) + 1) / 400) ((cy : ℝ) / 400) (((cy : ℝ) + 1) / 400))
            d pt.1 pt.2 ≤
        (if 150 ≤ cy ∧ gridTreeGet certStageGrid cy cx = (st.1 - 10000) + 1 then
          ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((gridTreeGet certValGrid cy cx : ℝ) / 10000)
        else 0) *
          pChord (rectInd ((cx : ℝ) / 400) (((cx : ℝ) + 1) / 400) ((cy : ℝ) / 400) (((cy : ℝ) + 1) / 400))
            d pt0.1 pt0.2 +
        certValBound * (2 / (M_dir : ℝ)) := by
      intro cx hcx cy hcy
      have hcxLt : cx < 400 := Finset.mem_range.mp hcx
      have hcyLt : cy < 400 := Finset.mem_range.mp hcy
      have hx0 : (0 : ℝ) ≤ (cx : ℝ) / 400 := by positivity
      have hy0 : (0 : ℝ) ≤ (cy : ℝ) / 400 := by positivity
      have hx1 : ((cx : ℝ) + 1) / 400 ≤ 1 := by
        have : (cx : ℝ) + 1 ≤ 400 := by exact_mod_cast (by omega : cx + 1 ≤ 400)
        linarith
      have hy1 : ((cy : ℝ) + 1) / 400 ≤ 1 := by
        have : (cy : ℝ) + 1 ≤ 400 := by exact_mod_cast (by omega : cy + 1 ≤ 400)
        linarith
      have hLip := rectInd_pChord_nonaxis_lipschitz hx0 hx1 hy0 hy1 hd2 hd1
        ξ ((b : ℝ) / (M_dir : ℝ))
      have hStep : pChord (rectInd ((cx : ℝ) / 400) (((cx : ℝ) + 1) / 400) ((cy : ℝ) / 400) (((cy : ℝ) + 1) / 400))
          d pt.1 pt.2 ≤
          pChord (rectInd ((cx : ℝ) / 400) (((cx : ℝ) + 1) / 400) ((cy : ℝ) / 400) (((cy : ℝ) + 1) / 400))
          d pt0.1 pt0.2 + 2 / (M_dir : ℝ) := by
        have h2 : 2 * |ξ - (b : ℝ) / (M_dir : ℝ)| ≤ 2 / (M_dir : ℝ) := by
          have hM2 := mul_le_mul_of_nonneg_left hDist (by norm_num : (0 : ℝ) ≤ 2)
          have hEq2 : 2 * (1 / (M_dir : ℝ)) = 2 / (M_dir : ℝ) := by ring
          linarith
        have := (abs_le.mp hLip).2
        linarith
      set coef : ℝ := if 150 ≤ cy ∧ gridTreeGet certStageGrid cy cx = (st.1 - 10000) + 1 then
        ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((gridTreeGet certValGrid cy cx : ℝ) / 10000) else 0
      have hCoefNN : 0 ≤ coef := by dsimp only [coef]; split_ifs <;> positivity
      have hCoefLe : coef ≤ certValBound := by
        dsimp only [coef]
        split_ifs
        · have hLeN : gridTreeGet certValGrid cy cx ≤ valGridMax (gridTreeGet certValGrid) :=
            valGrid_le_valGridMax (gridTreeGet certValGrid) hcyLt hcxLt
          have hLeR : (gridTreeGet certValGrid cy cx : ℝ) ≤ (valGridMax (gridTreeGet certValGrid) : ℝ) :=
            Nat.cast_le.mpr hLeN
          have hFac : ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * (1 / 10000 : ℝ) ≤ 1 := by
            unfold certScaleNum certScaleDen; norm_num
          have hProd : ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
              ((gridTreeGet certValGrid cy cx : ℝ) / 10000) ≤
              (valGridMax (gridTreeGet certValGrid) : ℝ) := by
            have hM1 := mul_le_mul_of_nonneg_right hFac (Nat.cast_nonneg (gridTreeGet certValGrid cy cx))
            linarith
          exact le_trans hProd (le_max_right _ _)
        · exact certValBound_pos.le
      have hMul1 := mul_le_mul_of_nonneg_left hStep hCoefNN
      have hMul2 := mul_le_mul_of_nonneg_right hCoefLe (by positivity : (0 : ℝ) ≤ 2 / (M_dir : ℝ))
      linarith
    calc ∑ cx ∈ Finset.range 400, ∑ cy ∈ Finset.range 400,
          (if 150 ≤ cy ∧ gridTreeGet certStageGrid cy cx = (st.1 - 10000) + 1 then
            ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((gridTreeGet certValGrid cy cx : ℝ) / 10000)
          else 0) *
            pChord (rectInd ((cx : ℝ) / 400) (((cx : ℝ) + 1) / 400) ((cy : ℝ) / 400) (((cy : ℝ) + 1) / 400))
              d pt.1 pt.2
        ≤ ∑ cx ∈ Finset.range 400, ∑ cy ∈ Finset.range 400,
            ((if 150 ≤ cy ∧ gridTreeGet certStageGrid cy cx = (st.1 - 10000) + 1 then
              ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((gridTreeGet certValGrid cy cx : ℝ) / 10000)
            else 0) *
              pChord (rectInd ((cx : ℝ) / 400) (((cx : ℝ) + 1) / 400) ((cy : ℝ) / 400) (((cy : ℝ) + 1) / 400))
                d pt0.1 pt0.2 +
             certValBound * (2 / (M_dir : ℝ))) :=
          Finset.sum_le_sum fun cx hcx => Finset.sum_le_sum fun cy hcy => hTerm cx hcx cy hcy
      _ = (∑ cx ∈ Finset.range 400, ∑ cy ∈ Finset.range 400,
            (if 150 ≤ cy ∧ gridTreeGet certStageGrid cy cx = (st.1 - 10000) + 1 then
              ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((gridTreeGet certValGrid cy cx : ℝ) / 10000)
            else 0) *
              pChord (rectInd ((cx : ℝ) / 400) (((cx : ℝ) + 1) / 400) ((cy : ℝ) / 400) (((cy : ℝ) + 1) / 400))
                d pt0.1 pt0.2) +
          (320000 : ℝ) * certValBound / (M_dir : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

/-- Uniform stage-by-stage oscillation bound for BOTH axis directions (`osc = 0` when `80000 ∣ M_dir`)
    and non-axis Band-1 directions (`osc ≤ 320000 * certValBound / M_dir`)! -/
theorem unifiedStageDensityInc_band_osc_le {R0 M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (st : Fin 10594) (d : PaperBand1DirIdx R0) (b : ℤ) {ξ : ℝ}
    (hξ : ξ ∈ band1BandInterval M_dir b) :
    let pt := paperLineBasePtOfIntercept d.1 ξ
    let pt0 := paperLineBasePtOfIntercept d.1 ((b : ℝ) / (M_dir : ℝ))
    lambdaLine (unifiedStageDensityInc st) d.1 pt.1 pt.2 ≤
      lambdaLine (unifiedStageDensityInc st) d.1 pt0.1 pt0.2 +
        (320000 : ℝ) * certValBound / (M_dir : ℝ) := by
  intro pt pt0
  have hMR : (0 : ℝ) < (M_dir : ℝ) := Nat.cast_pos.mpr hM
  have hDir : isPaperBand1Dir R0 d.1 := (Finset.mem_filter.mp d.2).2
  have hrGe1 : (1 : ℝ) ≤ (rInfVec d.1 : ℝ) := by
    rcases hDir with ⟨_, hEq | hEq⟩ | ⟨_, h1, _⟩
    · rw [hEq]; unfold rInfVec; norm_num
    · rw [hEq]; unfold rInfVec; norm_num
    · exact_mod_cast h1
  have hErrNN : (0 : ℝ) ≤ (320000 : ℝ) * certValBound / (M_dir : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) certValBound_pos.le) hMR.le
  have hDiffBound : pChord (unifiedStageDensityInc st) d.1 pt.1 pt.2 ≤
      pChord (unifiedStageDensityInc st) d.1 pt0.1 pt0.2 + (320000 : ℝ) * certValBound / (M_dir : ℝ) := by
    rcases hDir with ⟨_, hdH | hdV⟩ | ⟨_, _, _, hd2, hd1⟩
    · have hPt : pt = (0, ξ) := by dsimp only [pt]; rw [hdH]; simp [paperLineBasePtOfIntercept]
      have hPt0 : pt0 = (0, (b : ℝ) / (M_dir : ℝ)) := by
        dsimp only [pt0]; rw [hdH]; simp [paperLineBasePtOfIntercept]
      rw [hPt, hPt0, hdH, unifiedStageDensityInc_pChord_const_H hM hDiv80k st b hξ]
      linarith
    · have hPt : pt = (ξ, 0) := by dsimp only [pt]; rw [hdV]; simp [paperLineBasePtOfIntercept]
      have hPt0 : pt0 = ((b : ℝ) / (M_dir : ℝ), 0) := by
        dsimp only [pt0]; rw [hdV]; simp [paperLineBasePtOfIntercept]
      rw [hPt, hPt0, hdV, unifiedStageDensityInc_pChord_const_V hM hDiv80k st b hξ]
      linarith
    · exact unifiedStageDensityInc_pChord_nonaxis_osc_le hM st hd2 hd1 b hξ
  -- Divide by `rInfVec d.1 ≥ 1`!
  unfold lambdaLine
  have hRPos : (0 : ℝ) < (rInfVec d.1 : ℝ) := by linarith
  calc pChord (unifiedStageDensityInc st) d.1 pt.1 pt.2 / (rInfVec d.1 : ℝ)
      ≤ (pChord (unifiedStageDensityInc st) d.1 pt0.1 pt0.2 +
          (320000 : ℝ) * certValBound / (M_dir : ℝ)) / (rInfVec d.1 : ℝ) :=
        div_le_div_of_nonneg_right hDiffBound hRPos.le
    _ = pChord (unifiedStageDensityInc st) d.1 pt0.1 pt0.2 / (rInfVec d.1 : ℝ) +
          ((320000 : ℝ) * certValBound / (M_dir : ℝ)) / (rInfVec d.1 : ℝ) := add_div _ _ _
    _ ≤ pChord (unifiedStageDensityInc st) d.1 pt0.1 pt0.2 / (rInfVec d.1 : ℝ) +
          (320000 : ℝ) * certValBound / (M_dir : ℝ) := by
        have hDiv : ((320000 : ℝ) * certValBound / (M_dir : ℝ)) / (rInfVec d.1 : ℝ) ≤
            (320000 : ℝ) * certValBound / (M_dir : ℝ) :=
          div_le_self (div_nonneg (mul_nonneg (by norm_num) certValBound_pos.le) hMR.le) hrGe1
        linarith

/-- **Exact Stage-Sum Identity (`sum_unifiedStageDensityInc_eq_rhoTildeM400Tree_swap`)**:
    Summing all `10,594` paper-coordinate stage density increments recovers the exact transposed
    pure-kernel final certificate density `rhoTildeM400Tree (p.2, p.1)` at EVERY point `p ∈ ℝ²`! -/
theorem sum_unifiedStageDensityInc_eq_rhoTildeM400Tree_swap (p : ℝ × ℝ) :
    (∑ st : Fin 10594, unifiedStageDensityInc st p) = rhoTildeM400Tree (p.2, p.1) := by
  unfold unifiedStageDensityInc unifiedStageDensityIncGen rhoTildeM400Tree gridDensity
  by_cases hBox : 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1
  · have hBoxSwap : 0 ≤ p.2 ∧ p.2 < 1 ∧ 0 ≤ p.1 ∧ p.1 < 1 := ⟨hBox.2.2.1, hBox.2.2.2, hBox.1, hBox.2.1⟩
    rw [if_pos hBoxSwap]
    set cx := Nat.floor (400 * p.1)
    set cy := Nat.floor (400 * p.2)
    have hcx : cx < 400 := (Nat.floor_lt (by linarith [hBox.1])).mpr (by push_cast; linarith [hBox.2.1])
    have hcy : cy < 400 := (Nat.floor_lt (by linarith [hBox.2.2.1])).mpr (by push_cast; linarith [hBox.2.2.2])
    have hMul1 : p.1 * ((400 : ℕ) : ℝ) = 400 * p.1 := by push_cast; ring
    have hMul2 : p.2 * ((400 : ℕ) : ℝ) = 400 * p.2 := by push_cast; ring
    rw [hMul1, hMul2]
    have hArr : certValArray[cy * 400 + cx]! = gridTreeGet certValGrid cy cx := by
      unfold certValArray; exact gridTreeToArray_get certValGrid hcy hcx
    rw [hArr]
    by_cases hPh1 : cy < 150
    · have hp2Lt : p.2 < 3 / 8 := by
        have hF : 400 * p.2 < (cy : ℝ) + 1 := Nat.lt_floor_add_one _
        have hLe : (cy : ℝ) + 1 ≤ 150 := by exact_mod_cast (by omega : cy + 1 ≤ 150)
        linarith
      set j0 := Nat.floor (80000 * p.2 / 3)
      have hj0Lt : j0 < 10000 := (Nat.floor_lt (by linarith [hBox.2.2.1])).mpr (by push_cast; linarith)
      let st0 : Fin 10594 := ⟨j0, by omega⟩
      rw [Finset.sum_eq_single st0]
      · have hLo : (3 : ℝ) * (j0 : ℝ) / 80000 ≤ p.2 := by
          have := Nat.floor_le (by linarith [hBox.2.2.1] : 0 ≤ 80000 * p.2 / 3); linarith
        have hHi : p.2 < (3 : ℝ) * ((j0 : ℝ) + 1) / 80000 := by
          have := Nat.lt_floor_add_one (80000 * p.2 / 3); linarith
        have hVal := (certGrid_phase1_exact cy hPh1 cx hcx).1
        rw [if_pos hBox, if_pos (show st0.1 < 10000 from hj0Lt), if_pos ⟨hLo, hHi⟩, hVal]
        norm_num
      · intro st _ hne
        rw [if_pos hBox]
        by_cases hSt1 : st.1 < 10000
        · rw [if_pos hSt1]
          have hNeVal : st.1 ≠ j0 := fun h => hne (Fin.ext h)
          have hNotSlice : ¬ ((3 : ℝ) * (st.1 : ℝ) / 80000 ≤ p.2 ∧
              p.2 < (3 : ℝ) * ((st.1 : ℝ) + 1) / 80000) := by
            rintro ⟨h1, h2⟩
            have hEq : j0 = st.1 := by
              rw [Nat.floor_eq_iff (by linarith [hBox.2.2.1])]; exact ⟨by linarith, by linarith⟩
            exact hNeVal hEq.symm
          rw [if_neg hNotSlice]
        · rw [if_neg hSt1, if_neg (by omega)]
      · intro hNot; exact absurd (Finset.mem_univ st0) hNot
    · have h150 : 150 ≤ cy := by omega
      have hp2Ge : (3 / 8 : ℝ) ≤ p.2 := by
        have hF : (cy : ℝ) ≤ 400 * p.2 := Nat.floor_le (by linarith [hBox.2.2.1])
        have hGe : (150 : ℝ) ≤ (cy : ℝ) := by exact_mod_cast h150
        linarith
      have hSupp := certGrid_phase2_support cy h150 hcy cx hcx
      set b := gridTreeGet certStageGrid cy cx
      by_cases hb0 : b = 0
      · have hVal0 : gridTreeGet certValGrid cy cx = 0 := hSupp.2 hb0
        rw [hVal0]; simp only [Nat.cast_zero, zero_div, mul_zero]
        refine Finset.sum_eq_zero fun st _ => ?_
        rw [if_pos hBox]
        by_cases hSt1 : st.1 < 10000
        · rw [if_pos hSt1]
          have hNotSlice : ¬ ((3 : ℝ) * (st.1 : ℝ) / 80000 ≤ p.2 ∧
              p.2 < (3 : ℝ) * ((st.1 : ℝ) + 1) / 80000) := by
            rintro ⟨_, h2⟩
            have hLe : (st.1 : ℝ) + 1 ≤ 10000 := by exact_mod_cast (by omega : st.1 + 1 ≤ 10000)
            linarith
          rw [if_neg hNotSlice]
        · rw [if_neg hSt1]
          have hNe : ¬ (150 ≤ cy ∧ b = (st.1 - 10000) + 1) := by omega
          exact if_neg hNe
      · let st0 : Fin 10594 := ⟨10000 + (b - 1), by omega⟩
        rw [Finset.sum_eq_single st0]
        · have hNotPh1 : ¬ (st0.1 < 10000) := by dsimp only [st0]; omega
          have hMatch : 150 ≤ cy ∧ b = (st0.1 - 10000) + 1 := by dsimp only [st0]; omega
          rw [if_pos hBox, if_neg hNotPh1, if_pos hMatch]
          norm_num
        · intro st _ hne
          rw [if_pos hBox]
          by_cases hSt1 : st.1 < 10000
          · rw [if_pos hSt1]
            have hNotSlice : ¬ ((3 : ℝ) * (st.1 : ℝ) / 80000 ≤ p.2 ∧
                p.2 < (3 : ℝ) * ((st.1 : ℝ) + 1) / 80000) := by
              rintro ⟨_, h2⟩
              have hLe : (st.1 : ℝ) + 1 ≤ 10000 := by exact_mod_cast (by omega : st.1 + 1 ≤ 10000)
              linarith
            rw [if_neg hNotSlice]
          · rw [if_neg hSt1]
            have hNe : ¬ (150 ≤ cy ∧ b = (st.1 - 10000) + 1) := by
              rintro ⟨_, hEq⟩
              apply hne; apply Fin.ext; dsimp only [st0]; omega
            exact if_neg hNe
        · intro hNot; exact absurd (Finset.mem_univ st0) hNot
  · have hNotSwap : ¬ (0 ≤ p.2 ∧ p.2 < 1 ∧ 0 ≤ p.1 ∧ p.1 < 1) := fun h => hBox ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
    rw [if_neg hNotSwap, mul_zero]
    exact Finset.sum_eq_zero fun st _ => if_neg hBox

/-- Exact stage-additivity of `lambdaLine`: summing `lambdaLine (unifiedStageDensityInc st)` over all
    `10,594` stages equals `lambdaLine (fun p => rhoTildeM400Tree (p.2, p.1))`! -/
theorem sum_lambdaLine_unifiedStageDensityInc_eq_swap (d : ℤ × ℤ) (x y : ℝ) :
    (∑ st : Fin 10594, lambdaLine (unifiedStageDensityInc st) d x y) =
      lambdaLine (fun p => rhoTildeM400Tree (p.2, p.1)) d x y := by
  unfold lambdaLine
  rw [← Finset.sum_div]
  apply congrArg (· / (rInfVec d : ℝ))
  unfold pChord pH pV
  have hSumFun : (fun q => ∑ st : Fin 10594, unifiedStageDensityInc st q) =
      fun p => rhoTildeM400Tree (p.2, p.1) :=
    funext sum_unifiedStageDensityInc_eq_rhoTildeM400Tree_swap
  split_ifs
  · rw [← intervalIntegral_finset_sum _ (fun st _ => unifiedStageDensityInc_intervalIntegrable_H st x y _)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← extendZero_finset_sum, hSumFun]
  · rw [← intervalIntegral_finset_sum _ (fun st _ => unifiedStageDensityInc_intervalIntegrable_V st x y _)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← extendZero_finset_sum, hSumFun]

private lemma intervalIntegrable_rhoTildeM400Tree_H (x y s p q : ℝ) :
    IntervalIntegrable (fun t => extendZero rhoTildeM400Tree (t, y + s * (t - x)))
      MeasureTheory.volume p q := by
  have hFun : (fun t => extendZero rhoTildeM400Tree (t, y + s * (t - x))) =
      fun t => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
        extendZero (gridDensity 400 10000 certValArray) (t, y + s * (t - x)) := by
    ext t; exact extendZero_const_mul _ _ _
  rw [hFun]
  exact (intervalIntegrable_gridDensity_lineH (by norm_num : 0 < 400) 10000 certValArray x y s p q).const_mul _

private lemma intervalIntegrable_rhoTildeM400Tree_V (x y s p q : ℝ) :
    IntervalIntegrable (fun t => extendZero rhoTildeM400Tree (x + s * (t - y), t))
      MeasureTheory.volume p q := by
  have hFun : (fun t => extendZero rhoTildeM400Tree (x + s * (t - y), t)) =
      fun t => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
        extendZero (gridDensity 400 10000 certValArray) (x + s * (t - y), t) := by
    ext t; exact extendZero_const_mul _ _ _
  rw [hFun]
  exact (intervalIntegrable_gridDensity_lineV (by norm_num : 0 < 400) 10000 certValArray x y s p q).const_mul _

private lemma pV_eq_pH_diag_pos (y x : ℝ) :
    pV rhoTildeM400Tree y x 1 = pH rhoTildeM400Tree y x 1 := by
  unfold pV pH
  set fV : ℝ → ℝ := fun t => extendZero rhoTildeM400Tree (y + 1 * (t - x), t)
  set fH : ℝ → ℝ := fun u => extendZero rhoTildeM400Tree (u, x + 1 * (u - y))
  set a := max (0 : ℝ) (x - y)
  set b := min (1 : ℝ) (1 + x - y)
  set a' := max (0 : ℝ) (y - x)
  set b' := min (1 : ℝ) (1 + y - x)
  by_cases hab : a ≤ b
  · have ha0 : 0 ≤ a := le_max_left _ _
    have hb1 : b ≤ 1 := min_le_left _ _
    have ha'0 : 0 ≤ a' := le_max_left _ _
    have hb'1 : b' ≤ 1 := min_le_left _ _
    have ha'b' : a' ≤ b' := by dsimp only [a, b, a', b'] at hab ⊢; grind
    have hV1 : ∫ t in (0 : ℝ)..a, fV t = 0 := by
      rw [integral_eq_const_of_Ioo ha0 (c := 0)]
      · ring
      · intro t ht
        have hlt : t < x - y := by
          have : t < a := ht.2
          dsimp only [a] at this
          rcases le_total 0 (x - y) with h | h
          · rwa [max_eq_right h] at this
          · rw [max_eq_left h] at this; linarith [ht.1]
        dsimp only [fV]; unfold extendZero; rw [if_neg]; rintro ⟨h1, _⟩; linarith
    have hV3 : ∫ t in b..1, fV t = 0 := by
      rw [integral_eq_const_of_Ioo hb1 (c := 0)]
      · ring
      · intro t ht
        have hgt : 1 + x - y < t := by
          have : b < t := ht.1
          dsimp only [b] at this
          rcases le_total 1 (1 + x - y) with h | h
          · rw [min_eq_left h] at this; linarith [ht.2]
          · rwa [min_eq_right h] at this
        dsimp only [fV]; unfold extendZero; rw [if_neg]; rintro ⟨_, h2, _⟩; linarith
    have hH1 : ∫ u in (0 : ℝ)..a', fH u = 0 := by
      rw [integral_eq_const_of_Ioo ha'0 (c := 0)]
      · ring
      · intro u hu
        have hlt : u < y - x := by
          have : u < a' := hu.2
          dsimp only [a'] at this
          rcases le_total 0 (y - x) with h | h
          · rwa [max_eq_right h] at this
          · rw [max_eq_left h] at this; linarith [hu.1]
        dsimp only [fH]; unfold extendZero; rw [if_neg]; rintro ⟨_, _, h3, _⟩; linarith
    have hH3 : ∫ u in b'..1, fH u = 0 := by
      rw [integral_eq_const_of_Ioo hb'1 (c := 0)]
      · ring
      · intro u hu
        have hgt : 1 + y - x < u := by
          have : b' < u := hu.1
          dsimp only [b'] at this
          rcases le_total 1 (1 + y - x) with h | h
          · rw [min_eq_left h] at this; linarith [hu.2]
          · rwa [min_eq_right h] at this
        dsimp only [fH]; unfold extendZero; rw [if_neg]; rintro ⟨_, _, _, h4⟩; linarith
    have hSplitV : ∫ t in (0 : ℝ)..1, fV t = ∫ t in a..b, fV t := by
      have i1 := intervalIntegrable_rhoTildeM400Tree_V y x 1 0 a
      have i2 := intervalIntegrable_rhoTildeM400Tree_V y x 1 a b
      have i3 := intervalIntegrable_rhoTildeM400Tree_V y x 1 b 1
      have s1 := intervalIntegral.integral_add_adjacent_intervals i1 i2
      have s2 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
      change ∫ t in (0 : ℝ)..1, fV t = _
      rw [← s2, ← s1, hV1, hV3, zero_add, add_zero]
    have hSplitH : ∫ u in (0 : ℝ)..1, fH u = ∫ u in a'..b', fH u := by
      have i1 := intervalIntegrable_rhoTildeM400Tree_H y x 1 0 a'
      have i2 := intervalIntegrable_rhoTildeM400Tree_H y x 1 a' b'
      have i3 := intervalIntegrable_rhoTildeM400Tree_H y x 1 b' 1
      have s1 := intervalIntegral.integral_add_adjacent_intervals i1 i2
      have s2 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
      change ∫ u in (0 : ℝ)..1, fH u = _
      rw [← s2, ← s1, hH1, hH3, zero_add, add_zero]
    rw [hSplitV, hSplitH]
    have hComp : (∫ t in a..b, fV t) = ∫ t in a..b, fH (t + (y - x)) := by
      congr 1; ext t; dsimp only [fV, fH]; congr 1; ext <;> ring
    rw [hComp, intervalIntegral.integral_comp_add_right fH (y - x)]
    have hAEq : a + (y - x) = a' := by dsimp only [a, a']; rw [← max_add_add_right]; ring_nf; rw [max_comm]
    have hBEq : b + (y - x) = b' := by dsimp only [b, b']; rw [← min_add_add_right]; ring_nf; rw [min_comm]
    rw [hAEq, hBEq]
  · have hV0 : ∫ t in (0 : ℝ)..1, fV t = 0 := by
      rw [integral_eq_const_of_Ioo zero_le_one (c := 0)]
      · ring
      · intro t ht
        dsimp only [fV]; unfold extendZero; rw [if_neg]; rintro ⟨h1, h2, _⟩
        dsimp only [a, b] at hab; grind
    have hH0 : ∫ u in (0 : ℝ)..1, fH u = 0 := by
      rw [integral_eq_const_of_Ioo zero_le_one (c := 0)]
      · ring
      · intro u hu
        dsimp only [fH]; unfold extendZero; rw [if_neg]; rintro ⟨_, _, h3, h4⟩
        dsimp only [a, b] at hab; grind
    exact hV0.trans hH0.symm

private lemma pV_eq_pH_diag_neg (y x : ℝ) :
    pV rhoTildeM400Tree y x (-1) = pH rhoTildeM400Tree y x (-1) := by
  unfold pV pH
  set fV : ℝ → ℝ := fun t => extendZero rhoTildeM400Tree (y + (-1) * (t - x), t)
  set fH : ℝ → ℝ := fun u => extendZero rhoTildeM400Tree (u, x + (-1) * (u - y))
  set a := max (0 : ℝ) (x + y - 1)
  set b := min (1 : ℝ) (x + y)
  by_cases hab : a ≤ b
  · have ha0 : 0 ≤ a := le_max_left _ _
    have hb1 : b ≤ 1 := min_le_left _ _
    have hV1 : ∫ t in (0 : ℝ)..a, fV t = 0 := by
      rw [integral_eq_const_of_Ioo ha0 (c := 0)]
      · ring
      · intro t ht
        have hlt : t < x + y - 1 := by
          have : t < a := ht.2
          dsimp only [a] at this
          rcases le_total 0 (x + y - 1) with h | h
          · rwa [max_eq_right h] at this
          · rw [max_eq_left h] at this; linarith [ht.1]
        dsimp only [fV]; unfold extendZero; rw [if_neg]; rintro ⟨_, h2, _⟩; linarith
    have hV3 : ∫ t in b..1, fV t = 0 := by
      rw [integral_eq_const_of_Ioo hb1 (c := 0)]
      · ring
      · intro t ht
        have hgt : x + y < t := by
          have : b < t := ht.1
          dsimp only [b] at this
          rcases le_total 1 (x + y) with h | h
          · rw [min_eq_left h] at this; linarith [ht.2]
          · rwa [min_eq_right h] at this
        dsimp only [fV]; unfold extendZero; rw [if_neg]; rintro ⟨h1, _⟩; linarith
    have hH1 : ∫ u in (0 : ℝ)..a, fH u = 0 := by
      rw [integral_eq_const_of_Ioo ha0 (c := 0)]
      · ring
      · intro u hu
        have hlt : u < x + y - 1 := by
          have : u < a := hu.2
          dsimp only [a] at this
          rcases le_total 0 (x + y - 1) with h | h
          · rwa [max_eq_right h] at this
          · rw [max_eq_left h] at this; linarith [hu.1]
        dsimp only [fH]; unfold extendZero; rw [if_neg]; rintro ⟨_, _, _, h4⟩; linarith
    have hH3 : ∫ u in b..1, fH u = 0 := by
      rw [integral_eq_const_of_Ioo hb1 (c := 0)]
      · ring
      · intro u hu
        have hgt : x + y < u := by
          have : b < u := hu.1
          dsimp only [b] at this
          rcases le_total 1 (x + y) with h | h
          · rw [min_eq_left h] at this; linarith [hu.2]
          · rwa [min_eq_right h] at this
        dsimp only [fH]; unfold extendZero; rw [if_neg]; rintro ⟨_, _, h3, _⟩; linarith
    have hSplitV : ∫ t in (0 : ℝ)..1, fV t = ∫ t in a..b, fV t := by
      have i1 := intervalIntegrable_rhoTildeM400Tree_V y x (-1) 0 a
      have i2 := intervalIntegrable_rhoTildeM400Tree_V y x (-1) a b
      have i3 := intervalIntegrable_rhoTildeM400Tree_V y x (-1) b 1
      have s1 := intervalIntegral.integral_add_adjacent_intervals i1 i2
      have s2 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
      change ∫ t in (0 : ℝ)..1, fV t = _
      rw [← s2, ← s1, hV1, hV3, zero_add, add_zero]
    have hSplitH : ∫ u in (0 : ℝ)..1, fH u = ∫ u in a..b, fH u := by
      have i1 := intervalIntegrable_rhoTildeM400Tree_H y x (-1) 0 a
      have i2 := intervalIntegrable_rhoTildeM400Tree_H y x (-1) a b
      have i3 := intervalIntegrable_rhoTildeM400Tree_H y x (-1) b 1
      have s1 := intervalIntegral.integral_add_adjacent_intervals i1 i2
      have s2 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
      change ∫ u in (0 : ℝ)..1, fH u = _
      rw [← s2, ← s1, hH1, hH3, zero_add, add_zero]
    rw [hSplitV, hSplitH]
    have hComp : (∫ t in a..b, fV t) = ∫ t in a..b, fH ((x + y) - t) := by
      congr 1; ext t; dsimp only [fV, fH]; congr 1; ext <;> ring
    rw [hComp, intervalIntegral.integral_comp_sub_left fH (x + y)]
    have hAEq : (x + y) - b = a := by dsimp only [a, b]; grind
    have hBEq : (x + y) - a = b := by dsimp only [a, b]; grind
    rw [hAEq, hBEq]
  · have hV0 : ∫ t in (0 : ℝ)..1, fV t = 0 := by
      rw [integral_eq_const_of_Ioo zero_le_one (c := 0)]
      · ring
      · intro t ht
        dsimp only [fV]; unfold extendZero; rw [if_neg]; rintro ⟨h1, h2, _⟩
        dsimp only [a, b] at hab; grind
    have hH0 : ∫ u in (0 : ℝ)..1, fH u = 0 := by
      rw [integral_eq_const_of_Ioo zero_le_one (c := 0)]
      · ring
      · intro u hu
        dsimp only [fH]; unfold extendZero; rw [if_neg]; rintro ⟨_, _, h3, h4⟩
        dsimp only [a, b] at hab; grind
    exact hV0.trans hH0.symm

/-- Exact coordinate-swap invariance of `lambdaLine` on `rhoTildeM400Tree` for EVERY primitive direction! -/
theorem lambdaLine_rhoTildeM400Tree_swap (d : ℤ × ℤ) (hPrim : IsPrimitiveVec d) (x y : ℝ) :
    lambdaLine (fun p => rhoTildeM400Tree (p.2, p.1)) d x y =
      lambdaLine rhoTildeM400Tree (d.2, d.1) y x := by
  unfold lambdaLine
  have hR : rInfVec (d.2, d.1) = rInfVec d := by unfold rInfVec; exact max_comm _ _
  rw [hR]
  congr 1
  unfold pChord
  rcases lt_trichotomy d.2.natAbs d.1.natAbs with hLt | hEq | hGt
  · have h1 : d.2.natAbs ≤ d.1.natAbs := hLt.le
    have h2 : ¬ (d.1.natAbs ≤ d.2.natAbs) := not_le.mpr hLt
    rw [if_pos h1, if_neg h2]
    exact pH_swap rhoTildeM400Tree x y ((d.2 : ℝ) / (d.1 : ℝ))
  · have h1 : d.2.natAbs ≤ d.1.natAbs := hEq.le
    have h2 : d.1.natAbs ≤ d.2.natAbs := hEq.ge
    rw [if_pos h1, if_pos h2]
    rw [pH_swap rhoTildeM400Tree x y ((d.2 : ℝ) / (d.1 : ℝ))]
    have hg : d.1.natAbs = 1 := by
      unfold IsPrimitiveVec at hPrim; rw [hEq, Nat.gcd_self] at hPrim; exact hPrim
    have hg2 : d.2.natAbs = 1 := by omega
    have hOr1 : d.1 = 1 ∨ d.1 = -1 := by omega
    have hOr2 : d.2 = 1 ∨ d.2 = -1 := by omega
    rcases hOr1 with hA | hA <;> rcases hOr2 with hB | hB <;> rw [hA, hB] <;> norm_num
    · exact pV_eq_pH_diag_pos y x
    · exact pV_eq_pH_diag_neg y x
    · exact pV_eq_pH_diag_neg y x
    · exact pV_eq_pH_diag_pos y x
  · have h1 : ¬ (d.2.natAbs ≤ d.1.natAbs) := not_le.mpr hGt
    have h2 : d.1.natAbs ≤ d.2.natAbs := hGt.le
    rw [if_neg h1, if_pos h2]
    exact pV_swap rhoTildeM400Tree x y ((d.1 : ℝ) / (d.2 : ℝ))

/-- Exact total mass sum over all `10,594` unified stages equals `certMass`. -/
theorem sum_unifiedStageMassReal_eq_certMass :
    (∑ st : Fin 10594, unifiedStageMassReal st) = certMass := by
  have hTelescope : ∀ m : ℕ, (hm : m ≤ 10594) →
      (∑ i ∈ Finset.range m, if h : i < 10594 then unifiedStageMassNum ⟨i, h⟩ else 0) =
        unifiedCumMassNum ⟨m, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty]
      exact unifiedCumMassNum_zero.symm
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (by omega), dif_pos (by omega)]
      exact (unifiedCumMassNum_succ ⟨k, by omega⟩).symm
  have hNatSum : (∑ st : Fin 10594, unifiedStageMassNum st) = unifiedCumMassNum ⟨10594, by omega⟩ := by
    have hFin : (∑ st : Fin 10594, unifiedStageMassNum st) =
        ∑ i ∈ Finset.range 10594, if h : i < 10594 then unifiedStageMassNum ⟨i, h⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < 10594 then unifiedStageMassNum ⟨i, h⟩ else 0) 10594]
      refine Finset.sum_congr rfl fun st _ => ?_
      rw [dif_pos st.2]
    rw [hFin, hTelescope 10594 le_rfl]
  unfold unifiedStageMassReal
  rw [← Finset.sum_div, ← Nat.cast_sum, hNatSum]
  exact unifiedCumMassNum_final_div_eq_certMass

/-- Exact discrete stage duration upper bound: the fraction of steps `j < N` assigned to stage `st`
    exceeds its continuum duration `unifiedStageMassReal st` by at most `1 / n`! -/
theorem snappedStageDuration_sub_le {n : ℕ} (hn : 0 < n) (st : Fin 10594) :
    let N := Nat.floor (certMass * (n : ℝ))
    let snapped := (((Finset.range N).filter fun j => certStageOfStep n j = st).card : ℝ) / (n : ℝ)
    snapped - unifiedStageMassReal st ≤ 1 / (n : ℝ) := by
  intro N snapped
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hDenPos : (0 : ℝ) < (certMassDen : ℝ) := by unfold certMassDen; norm_num
  set t0 := certTick (unifiedCumMassNum st.castSucc) n
  set t1 := certTick (unifiedCumMassNum st.succ) n
  have hSub : ((Finset.range N).filter fun j => certStageOfStep n j = st) ⊆ Finset.Ico t0 t1 := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hjSt : certStageOfStep n j = st := (Finset.mem_filter.mp hj).2
    have hWin := certStageOfStep_window hjN
    rw [hjSt] at hWin
    exact Finset.mem_Ico.mpr hWin
  have hCardLe : ((Finset.range N).filter fun j => certStageOfStep n j = st).card ≤ t1 - t0 := by
    calc ((Finset.range N).filter fun j => certStageOfStep n j = st).card
        ≤ (Finset.Ico t0 t1).card := Finset.card_le_card hSub
      _ = t1 - t0 := Nat.card_Ico t0 t1
  have ht0Ge : (unifiedCumMassNum st.castSucc : ℝ) / (certMassDen : ℝ) * (n : ℝ) ≤ (t0 : ℝ) := by
    have hNat : unifiedCumMassNum st.castSucc * n ≤ t0 * certMassDen := by
      by_contra hLt; push Not at hLt
      exact lt_irrefl t0 (lt_certTick_iff.mpr hLt)
    have hR : (unifiedCumMassNum st.castSucc : ℝ) * (n : ℝ) ≤ (t0 : ℝ) * (certMassDen : ℝ) := by
      exact_mod_cast hNat
    rw [div_mul_eq_mul_div, div_le_iff₀ hDenPos]; exact hR
  have ht1Le : (t1 : ℝ) ≤ (unifiedCumMassNum st.succ : ℝ) / (certMassDen : ℝ) * (n : ℝ) + 1 := by
    by_cases ht10 : t1 = 0
    · rw [ht10, Nat.cast_zero]; positivity
    · have hLt : (t1 - 1) * certMassDen < unifiedCumMassNum st.succ * n :=
        lt_certTick_iff.mp (by omega : t1 - 1 < t1)
      have hNat : t1 * certMassDen ≤ unifiedCumMassNum st.succ * n + certMassDen := by
        have : (t1 - 1) * certMassDen + certMassDen = t1 * certMassDen := by
          rw [← Nat.succ_mul]; congr 1; omega
        omega
      have hR : (t1 : ℝ) * (certMassDen : ℝ) ≤
          (unifiedCumMassNum st.succ : ℝ) * (n : ℝ) + (certMassDen : ℝ) := by
        exact_mod_cast hNat
      have hDiv := (le_div_iff₀ hDenPos).mpr hR
      have hEq : ((unifiedCumMassNum st.succ : ℝ) * (n : ℝ) + (certMassDen : ℝ)) / (certMassDen : ℝ) =
          (unifiedCumMassNum st.succ : ℝ) / (certMassDen : ℝ) * (n : ℝ) + 1 := by
        field_simp [hDenPos.ne']
      linarith
  have hDiffR : ((t1 - t0 : ℕ) : ℝ) ≤ unifiedStageMassReal st * (n : ℝ) + 1 := by
    by_cases hle : t0 ≤ t1
    · rw [Nat.cast_sub hle]
      have hSucc : (unifiedCumMassNum st.succ : ℝ) =
          (unifiedCumMassNum st.castSucc : ℝ) + (unifiedStageMassNum st : ℝ) := by
        exact_mod_cast unifiedCumMassNum_succ st
      unfold unifiedStageMassReal
      rw [hSucc, add_div, add_mul] at ht1Le
      linarith
    · have h0 : t1 - t0 = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
      rw [h0, Nat.cast_zero]
      have := (unifiedStageMassReal_pos st).le
      positivity
  have hSnappedLe : snapped ≤ unifiedStageMassReal st + 1 / (n : ℝ) := by
    dsimp only [snapped]
    have h1 : (((Finset.range N).filter fun j => certStageOfStep n j = st).card : ℝ) ≤
        ((t1 - t0 : ℕ) : ℝ) := by exact_mod_cast hCardLe
    have h2 : (((Finset.range N).filter fun j => certStageOfStep n j = st).card : ℝ) / (n : ℝ) ≤
        (unifiedStageMassReal st * (n : ℝ) + 1) / (n : ℝ) :=
      div_le_div_of_nonneg_right (le_trans h1 hDiffR) hnPos.le
    have hEq : (unifiedStageMassReal st * (n : ℝ) + 1) / (n : ℝ) =
        unifiedStageMassReal st + 1 / (n : ℝ) := by field_simp [hnPos.ne']
    linarith
  linarith

/-- Uniform `n`-independent intercept-band oscillation budget constant (`10594 * 320000 * certValBound`). -/
noncomputable def certBandOscConst : ℝ :=
  (10594 : ℝ) * (320000 : ℝ) * certValBound

/-- **COMPLETE DISCHARGE OF `hCapN` (`band1CumLoadStep_le_cap_of_dirCap`)**:
    Given `hDirCap` (`certM400_all_directions_pure`), for EVERY `M_dir` with `0 < M_dir`, `80000 ∣ M_dir`,
    and `2 * certBandOscConst ≤ certEpsDir * M_dir`, EVERY `n` with
    `10594 * certMaxStageRate ≤ (3 / 100) * certEpsDir * n`, EVERY canonical Band-1 direction
    `d : PaperBand1DirIdx R0`, and EVERY intercept band `b : ℤ`, proves unconditionally:
    ```
    band1CumLoadStep M_dir n (Nat.floor (certMass * n)) d.1 b ≤ 2 - (45 / 100) * certEpsDir!
    ``` -/
theorem band1CumLoadStep_le_cap_of_dirCap {R0 M_dir n : ℕ}
    (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (d : PaperBand1DirIdx R0) (b : ℤ) :
    band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d.1 b ≤
      2 - (45 / 100 : ℝ) * certEpsDir := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMR : (0 : ℝ) < (M_dir : ℝ) := Nat.cast_pos.mpr hM
  set N := Nat.floor (certMass * (n : ℝ))
  have hPrimD : IsPrimitiveVec d.1 := by
    rcases (Finset.mem_filter.mp d.2).2 with ⟨_, hEq | hEq⟩ | ⟨hP, _⟩
    · rw [hEq]; unfold IsPrimitiveVec; decide
    · rw [hEq]; unfold IsPrimitiveVec; decide
    · exact hP
  have hPrimSwap : IsPrimitiveVec (d.1.2, d.1.1) := by
    unfold IsPrimitiveVec at hPrimD ⊢; rw [Nat.gcd_comm]; exact hPrimD
  -- Step 1: Apply `weighted_band_ceiling_cap` to `band1BarLambda`!
  let x₀ : ℝ := (b : ℝ) / (M_dir : ℝ)
  have hx₀ : x₀ ∈ band1BandInterval M_dir b := ⟨le_rfl, div_lt_div_of_pos_right (by linarith) hMR⟩
  let f : Fin 10594 → ℝ → ℝ := fun st ξ =>
    let pt := paperLineBasePtOfIntercept d.1 ξ
    lambdaLine (unifiedStageDensityInc st) d.1 pt.1 pt.2 / unifiedStageMassReal st
  let osc : Fin 10594 → ℝ := fun st =>
    ((320000 : ℝ) * certValBound / (M_dir : ℝ)) / unifiedStageMassReal st
  have hPointCap : (∑ st : Fin 10594, unifiedStageMassReal st * f st x₀) ≤ 2 - certEpsDir := by
    have hCanc : ∀ st : Fin 10594, unifiedStageMassReal st * f st x₀ =
        lambdaLine (unifiedStageDensityInc st) d.1
          (paperLineBasePtOfIntercept d.1 x₀).1 (paperLineBasePtOfIntercept d.1 x₀).2 := fun st => by
      dsimp only [f]; exact mul_div_cancel₀ _ (unifiedStageMassReal_pos st).ne'
    simp_rw [hCanc]
    rw [sum_lambdaLine_unifiedStageDensityInc_eq_swap,
        lambdaLine_rhoTildeM400Tree_swap d.1 hPrimD]
    exact (hDirCap (d.1.2, d.1.1) hPrimSwap _ _).le
  have hOscBudget : (∑ st : Fin 10594, unifiedStageMassReal st * osc st) ≤ certEpsDir / 2 := by
    have hCanc : ∀ st : Fin 10594, unifiedStageMassReal st * osc st =
        (320000 : ℝ) * certValBound / (M_dir : ℝ) := fun st => by
      dsimp only [osc]; exact mul_div_cancel₀ _ (unifiedStageMassReal_pos st).ne'
    simp_rw [hCanc]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have hEq : (10594 : ℝ) * ((320000 : ℝ) * certValBound / (M_dir : ℝ)) =
        certBandOscConst / (M_dir : ℝ) := by unfold certBandOscConst; ring
    rw [hEq, div_le_iff₀ hMR]
    linarith
  have hBarCap : (∑ st : Fin 10594, unifiedStageMassReal st * band1BarLambda M_dir st d.1 b) ≤
      2 - certEpsDir / 2 := by
    have hSupEq : ∀ st : Fin 10594, band1BarLambda M_dir st d.1 b = sSup (f st '' band1BandInterval M_dir b) := by
      intro st
      unfold band1BarLambda band1BarLambdaGen
      rw [ite_eq_right_iff.mpr fun h => absurd h hM.ne']
      apply congrArg sSup
      ext v
      constructor
      · rintro ⟨ξ, hξ, rfl⟩; exact ⟨ξ, hξ, rfl⟩
      · rintro ⟨ξ, hξ, rfl⟩; exact ⟨ξ, hξ, rfl⟩
    simp_rw [hSupEq]
    refine weighted_band_ceiling_cap Finset.univ (band1BandInterval M_dir b) x₀ hx₀ f
      unifiedStageMassReal osc (fun st _ => (unifiedStageMassReal_pos st).le) ?_ hPointCap hOscBudget
    intro st _ ξ hξ
    dsimp only [f, osc]
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      (unifiedStageDensityInc_band_osc_le hM hDiv80k st d b hξ)
      (unifiedStageMassReal_pos st).le
  -- Step 2: Add the `+ 0.01 * certEpsDir` slack!
  have hTildeCap : (∑ st : Fin 10594, unifiedStageMassReal st * band1TildeLambda M_dir st d.1 b) ≤
      2 - (48 / 100 : ℝ) * certEpsDir := by
    have hMassLe2 : certMass ≤ 2 := by unfold certMass; norm_num
    have hEpsNN : (0 : ℝ) ≤ certEpsDir := by unfold certEpsDir; norm_num
    set S_bar := ∑ st : Fin 10594, unifiedStageMassReal st * band1BarLambda M_dir st d.1 b
    have hSplit : (∑ st : Fin 10594, unifiedStageMassReal st * band1TildeLambda M_dir st d.1 b) =
        S_bar + (∑ st : Fin 10594, unifiedStageMassReal st) * ((1 / 100 : ℝ) * certEpsDir) := by
      dsimp only [S_bar]
      unfold band1TildeLambda band1TildeLambdaGen
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      rfl
    rw [hSplit, sum_unifiedStageMassReal_eq_certMass]
    have hBarLe : S_bar ≤ 2 - certEpsDir / 2 := hBarCap
    have hProd : certMass * ((1 / 100 : ℝ) * certEpsDir) ≤ 2 * ((1 / 100 : ℝ) * certEpsDir) :=
      mul_le_mul_of_nonneg_right hMassLe2 (by linarith only [hEpsNN])
    linarith only [hBarLe, hProd]
  -- Step 3: Group discrete sum by stage and apply `snapped_total_load_le`!
  let snapped : Fin 10594 → ℝ := fun st =>
    (((Finset.range N).filter fun j => certStageOfStep n j = st).card : ℝ) / (n : ℝ)
  have hGroup : band1CumLoadStep M_dir n N d.1 b =
      ∑ st : Fin 10594, snapped st * band1TildeLambda M_dir st d.1 b := by
    unfold band1CumLoadStep band1CumLoadStepGen
    have hPart : (∑ j ∈ Finset.range N, band1TildeLambda M_dir (certStageOfStep n j) d.1 b) =
        ∑ st : Fin 10594,
          ∑ j ∈ (Finset.range N).filter (fun j => certStageOfStep n j = st),
            band1TildeLambda M_dir (certStageOfStep n j) d.1 b := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    change (1 / (n : ℝ)) * (∑ j ∈ Finset.range N, band1TildeLambda M_dir (certStageOfStep n j) d.1 b) = _
    rw [hPart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun st _ => ?_
    have hConst : (∑ j ∈ (Finset.range N).filter (fun j => certStageOfStep n j = st),
          band1TildeLambda M_dir (certStageOfStep n j) d.1 b) =
        (((Finset.range N).filter (fun j => certStageOfStep n j = st)).card : ℝ) *
          band1TildeLambda M_dir st d.1 b := by
      calc _ = ∑ _j ∈ (Finset.range N).filter (fun j => certStageOfStep n j = st),
                band1TildeLambda M_dir st d.1 b :=
            Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hConst]
    dsimp only [snapped]
    ring
  rw [hGroup]
  have hSnap := snapped_total_load_le (Finset.univ : Finset (Fin 10594)) hnPos
    unifiedStageMassReal snapped (fun st => band1TildeLambda M_dir st d.1 b)
    (fun st _ => ⟨(band1TildeLambdaGen_pos _ _ _ _ _ _).le, band1TildeLambda_le_certMaxStageRate M_dir st d.1 b⟩)
    (fun st _ => snappedStageDuration_sub_le hn st)
  have hCardFin : ((Finset.univ : Finset (Fin 10594)).card : ℝ) = 10594 := by simp
  rw [hCardFin] at hSnap
  have hSnapErr : (10594 : ℝ) * (certMaxStageRate / (n : ℝ)) ≤ (3 / 100 : ℝ) * certEpsDir := by
    rw [← mul_div_assoc, div_le_iff₀ hnPos]
    exact hnSize
  linarith

/-! ### 9. Discharged Band-1 ODE Tracking Tails (ZERO `hCardLe`, ZERO `hRateLe`, ZERO `hCapN`!) -/

/-- **DISCHARGED BAND-1 ODE BLOCK-TRACKING FIRST-FAILURE TAIL (`concretePaperSpecFull_band1_ode_tracking_tail_of_dirCap`)**:
    Eliminates ALL THREE hypotheses `hCardLe`, `hRateLe`, and `hCapN` from
    `concretePaperSpecFull_band1_ode_tracking_tail`, instantiating:
    - `mMax := ((4 * R0 + 1 : ℕ) : ℝ) * n` (via `paperBand1Block_card_le`),
    - `L := certMaxStageRate` (via `band1TildeLambda_le_certMaxStageRate`),
    - `c := (45 / 100 : ℝ) * certEpsDir` (via `band1CumLoadStep_le_cap_of_dirCap`),
    requiring ONLY the continuum directional capacity `hDirCap` (`certM400_all_directions_pure`)! -/
theorem concretePaperSpecFull_band1_ode_tracking_tail_of_dirCap
    {n R0 M_dir : ℕ} (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir) (RB2 : ℕ)
    (C0 uMax eta1 : ℝ)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hNPos : 0 < Nat.floor (certMass * (n : ℝ)))
    (rExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {ι : Type*} [Fintype ι]
    (blockIdx : ι → PaperBand1DirIdx R0 × ℤ)
    {a : ℝ} (ha : 0 < a) :
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let rGlo := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
                  (orFailureRule (ruleGloBand1Slack spec)
                    (orFailureRule (ruleGloTargetLeOne spec) rExtra))
    let I := prefixStop rGlo
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let mMax : ℝ := ((4 * R0 + 1 : ℕ) : ℝ) * (n : ℝ)
    let c : ℝ := (45 / 100 : ℝ) * certEpsDir
    let L : ℝ := certMaxStageRate
    let Q : ℝ := (2 * L / c) / (n : ℝ)
    let V : ℝ := (N : ℝ) * mMax * Q
    let E_eul : ℝ := mMax * (N : ℝ) * (2 * (L / (n : ℝ)) ^ 2 / c)
    μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
        let blk := paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2
        let m : ℝ := (blk.card : ℝ)
        let Λk := band1CumLoadStep M_dir n k (blockIdx r).1.1 (blockIdx r).2
        let uk := band1ParamOfLoad Λk
        (2 * a + E_eul) * Real.exp ((N : ℝ) * (2 * Q)) <
          |band1BlockZeroCount blk k ω - m * beta0Of uk| +
          |band1BlockCount blk k ω - m * Λk|) ≤
      4 * (Fintype.card ι : ℝ) * Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) := by
  have hmMaxPos : (0 : ℝ) < ((4 * R0 + 1 : ℕ) : ℝ) * (n : ℝ) := by
    have h1 : (0 : ℝ) < ((4 * R0 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have hcPos : (0 : ℝ) < (45 / 100 : ℝ) * certEpsDir := by unfold certEpsDir; norm_num
  exact concretePaperSpecFull_band1_ode_tracking_tail hn R0 M_dir RB2 C0 uMax eta1 rExtra blockIdx
    hmMaxPos hcPos certMaxStageRate_pos ha hNPos
    (fun r => paperBand1Block_card_le hn (blockIdx r).1 (blockIdx r).2)
    (fun r => band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize (blockIdx r).1 (blockIdx r).2)
    (fun r j _ => band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n j) (blockIdx r).1.1 (blockIdx r).2)

/-- **DISCHARGED SIMULTANEOUS ALL-OCCUPANCY BAND-1 ODE TAIL (`I_ext(i)`)**:
    Simultaneously controls `B^{(0)}`, `B^{(1)}`, and `B^{(≤ 1)}` against `m β_0, m β_1, m β`
    with ZERO `hCardLe`, ZERO `hRateLe`, and ZERO `hCapN`! -/
theorem concretePaperSpecFull_band1_ode_all_occupancies_tail_of_dirCap
    {n R0 M_dir : ℕ} (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir) (RB2 : ℕ)
    (C0 uMax eta1 : ℝ)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hNPos : 0 < Nat.floor (certMass * (n : ℝ)))
    (rExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {ι : Type*} [Fintype ι]
    (blockIdx : ι → PaperBand1DirIdx R0 × ℤ)
    {a : ℝ} (ha : 0 < a) :
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let rGlo := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
                  (orFailureRule (ruleGloBand1Slack spec)
                    (orFailureRule (ruleGloTargetLeOne spec) rExtra))
    let I := prefixStop rGlo
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let mMax : ℝ := ((4 * R0 + 1 : ℕ) : ℝ) * (n : ℝ)
    let c : ℝ := (45 / 100 : ℝ) * certEpsDir
    let L : ℝ := certMaxStageRate
    let Q : ℝ := (2 * L / c) / (n : ℝ)
    let V : ℝ := (N : ℝ) * mMax * Q
    let E_eul : ℝ := mMax * (N : ℝ) * (2 * (L / (n : ℝ)) ^ 2 / c)
    let err : ℝ := (2 * a + E_eul) * Real.exp ((N : ℝ) * (2 * Q))
    μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
        let blk := paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2
        let m : ℝ := (blk.card : ℝ)
        let Λk := band1CumLoadStep M_dir n k (blockIdx r).1.1 (blockIdx r).2
        let uk := band1ParamOfLoad Λk
        2 * err < |band1BlockZeroCount blk k ω - m * beta0Of uk| ∨
        2 * err < |band1BlockOpenCount blk k ω - m * betaTotOf uk| ∨
        2 * err < |band1BlockOneCount blk k ω - m * beta1Of uk|) ≤
      4 * (Fintype.card ι : ℝ) * Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) := by
  have hmMaxPos : (0 : ℝ) < ((4 * R0 + 1 : ℕ) : ℝ) * (n : ℝ) := by
    have h1 : (0 : ℝ) < ((4 * R0 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have hcPos : (0 : ℝ) < (45 / 100 : ℝ) * certEpsDir := by unfold certEpsDir; norm_num
  exact concretePaperSpecFull_band1_ode_all_occupancies_tail hn R0 M_dir RB2 C0 uMax eta1 rExtra blockIdx
    hmMaxPos hcPos certMaxStageRate_pos ha hNPos
    (fun r => paperBand1Block_card_le hn (blockIdx r).1 (blockIdx r).2)
    (fun r => band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize (blockIdx r).1 (blockIdx r).2)
    (fun r j _ => band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n j) (blockIdx r).1.1 (blockIdx r).2)

end NoThreeInLine.Closure
