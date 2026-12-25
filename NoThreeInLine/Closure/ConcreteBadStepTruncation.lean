import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteFirstTail
import NoThreeInLine.Closure.ConcreteExtTail

/-!
# Concrete Observable Bad-Step Truncation & Independent-Coin Chernoff on `fullThreeBandKernel`

Resolves the exact one-step jump truncation requirement for `I_glo` and subset `2^D`-state tracking
directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` (ZERO `sorry`,
ZERO `native_decide`, ZERO enlarged coin state in `FullProcessState`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`):

1. **Finite-Space Centered Bad-Step Truncation (`goodPart`, `badPart`, `badIndicator`, `centeredTruncation`)**:
   - Ported cleanly from the independently checked `FiniteBadStepTruncation` lemmas:
     `centeredTruncation_condExp_zero`, `centeredTruncation_cap` (`≤ 2 * B`),
     `centeredTruncation_variance_le`, and `centeredTruncation_bias_eq_on_good` (`≤ M * ℙ(bad | ℱ_j)`).
2. **Independent-Coin `bernWeight` Chernoff Bound (`bernHitCount_mgf`, `bernHitCount_chernoff`)**:
   - Ported cleanly from `BernoulliBadStepProbe` directly over `bernWeight` and `bernProdSpace`,
     giving `ℙ(a ≤ hitCount S bits) ≤ exp((exp θ - 1) * ∑_{i ∈ S} p i - θ * a)` for any `θ ≥ 0`.
3. **Exact Deterministic Four-Way One-Step Jump Decomposition on `stepFromCoins`**:
   - Proves `stepFromCoins_stateLabeledOpenSet_card_diff_le`: for ANY subset `A ⊆ [0, n)²` and ANY
     Band-1 signature `σ : Band1StateSig R0`, the raw jump `| |V_{next}^{(σ)} ∩ A| - |V_{st}^{(σ)} ∩ A| |`
     is deterministically bounded by:
     `geomDel(w) + D * maxLineA + maxLineA * hitCount(linesMeeting A, virtCoins) + hitCount(V_st ∩ A, thinCoins)`!
4. **Path-Observable One-Step Bad-Jump Probability Bound on `fullThreeBandKernel`**:
   - Proves `fullThreeBandKernel_oneStep_badJump_prob_le`: defining `badJump` purely from `(ω j, ω (j+1))`
     (NO extra coin fields in `FullProcessState`!), on any non-aborted state with nonempty active cells
     and `geomDel(w) ≤ B_geom`, the conditional probability `𝔼[1_{badJump} | ℱ_j]` is bounded by the
     sum of the `virtCoins` and `thinCoins` independent-coin Chernoff tails!
5. **Truncated Two-Sided `2^D`-State Doob Martingale Tail (`concretePaperSpecFull_truncated_stateDoob_twoSided_tail`)**:
   - **COMPLETELY ELIMINATES THE UNREALISTIC DETERMINISTIC `hCapGood` HYPOTHESIS** from
     `ConcreteGloTail.concretePaperSpecFull_stateDoob_twoSided_tail`!
   - Proves concentration of the TRUE, UNTRUNCATED `normStateDoobMartingale` directly from
     `stopped_freedman_firstFailure_bound` on `centeredTruncation` (whose cap `2 * B_raw / qSl_min`
     is PROVED deterministically!) plus the Tower-Property bad-step union bound `|ι| * 2^D * N * p_bad`
     and conditional bias compensation `N * M_abs * p_bad`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process NoThreeInLine.Prob
open NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Finite-Space Centered Bad-Step Truncation -/

/-- Good part `X * 1_{¬ bad}` of a random variable `X` under bad-step event `bad`. -/
noncomputable def goodPart {Ω : Type*} (bad : Ω → Prop) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  if bad ω then 0 else X ω

/-- Bad part `X * 1_{bad}` of a random variable `X` under bad-step event `bad`. -/
noncomputable def badPart {Ω : Type*} (bad : Ω → Prop) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  if bad ω then X ω else 0

/-- Real indicator `1_{bad}` of a bad-step event `bad`. -/
noncomputable def badIndicator {Ω : Type*} (bad : Ω → Prop) (ω : Ω) : ℝ :=
  if bad ω then 1 else 0

/-- Centered truncated increment `X * 1_{¬ bad} - 𝔼[X * 1_{¬ bad} | ℱ_j]`. -/
noncomputable def centeredTruncation {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (j : ℕ)
    (bad : Ω → Prop) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  goodPart bad X ω - μ.condExp ℱ j (goodPart bad X) ω

private lemma condExp_sub_trunc {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω)
    (j : ℕ) (X Y : Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ j (fun x => X x - Y x) ω = μ.condExp ℱ j X ω - μ.condExp ℱ j Y ω := by
  have h : (fun x => X x - Y x) = (fun x => X x + (-1 : ℝ) * Y x) := by funext x; ring
  rw [h, μ.condExp_add ℱ j X (fun x => (-1 : ℝ) * Y x) ω, μ.condExp_const_mul ℱ j (-1) Y ω]
  ring

private lemma condExp_measurable_trunc {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω)
    (j : ℕ) (Y : Ω → ℝ) (hY : IsMeasurable ℱ j Y) (ω : Ω) (hFiber : μ.fiberProb ℱ j ω ≠ 0) :
    μ.condExp ℱ j Y ω = Y ω := by
  calc μ.condExp ℱ j Y ω
      = μ.condExp ℱ j (fun x => Y x * (1 : ℝ)) ω := by simp
    _ = Y ω * μ.condExp ℱ j (fun _ => 1) ω := μ.condExp_mul_of_measurable ℱ j hY (fun _ => 1) ω
    _ = Y ω := by rw [μ.condExp_const ℱ j 1 ω hFiber, mul_one]

/-- Exact zero conditional expectation of `centeredTruncation`. -/
theorem centeredTruncation_condExp_zero {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (j : ℕ)
    (bad : Ω → Prop) (X : Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ j (centeredTruncation μ ℱ j bad X) ω = 0 := by
  by_cases hf : μ.fiberProb ℱ j ω = 0
  · simp [FinProbSpace.condExp, hf]
  · unfold centeredTruncation
    rw [condExp_sub_trunc, condExp_measurable_trunc μ ℱ j _ (μ.condExp_isMeasurable ℱ j _) ω hf,
      sub_self]

private lemma abs_condExp_le_trunc {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω)
    (j : ℕ) (Y : Ω → ℝ) (ω : Ω) {B : ℝ} (hB : 0 ≤ B) (h : ∀ x, |Y x| ≤ B) :
    |μ.condExp ℱ j Y ω| ≤ B := by
  by_cases hf : μ.fiberProb ℱ j ω = 0
  · simpa [FinProbSpace.condExp, hf] using hB
  · have hLo := μ.condExp_mono ℱ j (X := fun _ => -B) (fun x => (abs_le.mp (h x)).1) ω
    have hHi := μ.condExp_mono ℱ j (Y := fun _ => B) (fun x => (abs_le.mp (h x)).2) ω
    rw [μ.condExp_const ℱ j (-B) ω hf] at hLo
    rw [μ.condExp_const ℱ j B ω hf] at hHi
    exact abs_le.mpr ⟨hLo, hHi⟩

/-- Deterministic `2 * B` jump cap of `centeredTruncation` whenever `¬ bad x → |X x| ≤ B`. -/
theorem centeredTruncation_cap {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (j : ℕ)
    (bad : Ω → Prop) (X : Ω → ℝ) (ω : Ω) {B : ℝ} (hB : 0 ≤ B)
    (hGood : ∀ x, ¬ bad x → |X x| ≤ B) :
    |centeredTruncation μ ℱ j bad X ω| ≤ 2 * B := by
  have hP : ∀ x, |goodPart bad X x| ≤ B := fun x => by
    by_cases h : bad x
    · simpa [goodPart, h] using hB
    · simpa [goodPart, h] using hGood x h
  have hM := abs_condExp_le_trunc μ ℱ j _ ω hB hP
  unfold centeredTruncation
  calc |goodPart bad X ω - μ.condExp ℱ j (goodPart bad X) ω|
      ≤ |goodPart bad X ω| + |μ.condExp ℱ j (goodPart bad X) ω| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (goodPart bad X ω) (-(μ.condExp ℱ j (goodPart bad X) ω))
    _ ≤ B + B := add_le_add (hP ω) hM
    _ = 2 * B := by ring

/-- Exact identity for the discrepancy between `centeredTruncation` and the true centered increment
    `X - 𝔼[X | ℱ_j]` on any good step `¬ bad ω`. -/
theorem centeredTruncation_bias_eq_on_good {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (j : ℕ)
    (bad : Ω → Prop) (X : Ω → ℝ) (ω : Ω) (hGood : ¬ bad ω) :
    centeredTruncation μ ℱ j bad X ω - (X ω - μ.condExp ℱ j X ω) =
      μ.condExp ℱ j (badPart bad X) ω := by
  have hParts : X = (fun x => goodPart bad X x + badPart bad X x) := by
    funext x; by_cases h : bad x <;> simp [goodPart, badPart, h]
  have hMean := congrArg (fun Y => μ.condExp ℱ j Y ω) hParts
  rw [μ.condExp_add ℱ j (goodPart bad X) (badPart bad X) ω] at hMean
  simp only [centeredTruncation, goodPart, if_neg hGood]
  linarith

/-- Quantitative bias bound on a good step `¬ bad ω`:
    `|centeredTruncation - (X - 𝔼[X | ℱ_j])| ≤ M * 𝔼[1_{bad} | ℱ_j]` whenever `bad x → |X x| ≤ M`. -/
theorem centeredTruncation_raw_bias_le {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (j : ℕ)
    (bad : Ω → Prop) (X : Ω → ℝ) (ω : Ω) (hGood : ¬ bad ω)
    {M : ℝ} (hBad : ∀ x, bad x → |X x| ≤ M) :
    |centeredTruncation μ ℱ j bad X ω - (X ω - μ.condExp ℱ j X ω)| ≤
      M * μ.condExp ℱ j (badIndicator bad) ω := by
  rw [centeredTruncation_bias_eq_on_good μ ℱ j bad X ω hGood]
  have hLower : ∀ x, (-M) * badIndicator bad x ≤ badPart bad X x := fun x => by
    by_cases h : bad x
    · simpa [badIndicator, badPart, h] using (abs_le.mp (hBad x h)).1
    · simp [badIndicator, badPart, h]
  have hUpper : ∀ x, badPart bad X x ≤ M * badIndicator bad x := fun x => by
    by_cases h : bad x
    · simpa [badIndicator, badPart, h] using (abs_le.mp (hBad x h)).2
    · simp [badIndicator, badPart, h]
  have hlo := μ.condExp_mono ℱ j hLower ω
  have hhi := μ.condExp_mono ℱ j hUpper ω
  rw [μ.condExp_const_mul ℱ j (-M) (badIndicator bad) ω, neg_mul] at hlo
  rw [μ.condExp_const_mul ℱ j M (badIndicator bad) ω] at hhi
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Conditional second moment of `centeredTruncation` is bounded by that of `goodPart`. -/
theorem centeredTruncation_variance_le {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (j : ℕ)
    (bad : Ω → Prop) (X : Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ j (fun x => centeredTruncation μ ℱ j bad X x ^ 2) ω ≤
      μ.condExp ℱ j (fun x => goodPart bad X x ^ 2) ω := by
  by_cases hf : μ.fiberProb ℱ j ω = 0
  · simp [FinProbSpace.condExp, hf]
  · let Y := goodPart bad X
    let m := μ.condExp ℱ j Y
    have hm : IsMeasurable ℱ j m := μ.condExp_isMeasurable ℱ j Y
    have hm2 : IsMeasurable ℱ j (fun x => m x ^ 2) :=
      fun x y hxy => congrArg (fun z : ℝ => z ^ 2) (hm x y hxy)
    have hExpand :
        (fun x => centeredTruncation μ ℱ j bad X x ^ 2) =
          (fun x => Y x ^ 2 + (m x ^ 2 - (2 : ℝ) * (m x * Y x))) := by
      funext x; change (Y x - m x) ^ 2 = _; ring
    rw [hExpand, μ.condExp_add ℱ j (fun x => Y x ^ 2)
        (fun x => m x ^ 2 - (2 : ℝ) * (m x * Y x)) ω,
      condExp_sub_trunc μ ℱ j, condExp_measurable_trunc μ ℱ j _ hm2 ω hf,
      μ.condExp_const_mul ℱ j 2 (fun x => m x * Y x) ω,
      μ.condExp_mul_of_measurable ℱ j hm Y ω]
    change μ.condExp ℱ j (fun x => Y x ^ 2) ω + (m ω ^ 2 - 2 * (m ω * m ω)) ≤ _
    nlinarith [sq_nonneg (m ω)]

/-! ### 2. Independent-Coin `bernWeight` Chernoff Bound -/

/-- Number of `true` coins inside a finite subset `S` for a Boolean coin vector `bits`. -/
noncomputable def bernHitCount {ι : Type*} (S : Finset ι) (bits : ι → Bool) : ℝ :=
  ∑ i ∈ S, bitReal (bits i)

lemma bernHitCount_eq_card_filter {ι : Type*} (S : Finset ι) (bits : ι → Bool) :
    bernHitCount S bits = ((S.filter (fun i => bits i = true)).card : ℝ) := by
  unfold bernHitCount
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases bits i <;> simp [bitReal]

/-- Exact Poisson-type MGF bound for `bernHitCount` under `bernWeight p`. -/
theorem bernHitCount_mgf {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (S : Finset ι) (θ : ℝ) :
    (∑ bits : ι → Bool, bernWeight p bits * Real.exp (θ * bernHitCount S bits)) ≤
      Real.exp ((Real.exp θ - 1) * (∑ i ∈ S, p i)) := by
  let f : ι → Bool → ℝ := fun _ b => Real.exp (θ * bitReal b)
  have hProduct :
      (∑ bits : ι → Bool, bernWeight p bits * Real.exp (θ * bernHitCount S bits)) =
      ∏ i ∈ S, (p i * Real.exp θ + (1 - p i)) := by
    calc (∑ bits : ι → Bool, bernWeight p bits * Real.exp (θ * bernHitCount S bits))
        = ∑ bits : ι → Bool, bernWeight p bits * ∏ i ∈ S, f i (bits i) := by
          refine Finset.sum_congr rfl fun bits _ => ?_
          unfold bernHitCount
          rw [Finset.mul_sum, Real.exp_sum]
      _ = ∏ i ∈ S, (p i * f i true + (1 - p i) * f i false) :=
          sum_bernWeight_prod_subset p S f
      _ = ∏ i ∈ S, (p i * Real.exp θ + (1 - p i)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [f, bitReal]
  rw [hProduct]
  calc (∏ i ∈ S, (p i * Real.exp θ + (1 - p i)))
      ≤ ∏ i ∈ S, Real.exp ((Real.exp θ - 1) * p i) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact add_nonneg (mul_nonneg (hp0 i) (Real.exp_pos θ).le) (sub_nonneg.mpr (hp1 i))
        · intro i _
          have h := Real.add_one_le_exp ((Real.exp θ - 1) * p i)
          linarith
    _ = Real.exp ((Real.exp θ - 1) * (∑ i ∈ S, p i)) := by
        rw [← Real.exp_sum, ← Finset.mul_sum]

/-- Exact Chernoff upper tail for `bernHitCount S bits` under `bernWeight p`. -/
theorem bernHitCount_chernoff {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (S : Finset ι) {θ : ℝ} (hθ : 0 ≤ θ) (a : ℝ) :
    (∑ bits : ι → Bool, bernWeight p bits * (if a ≤ bernHitCount S bits then (1 : ℝ) else 0)) ≤
      Real.exp ((Real.exp θ - 1) * (∑ i ∈ S, p i) - θ * a) := by
  have hExpPos : 0 < Real.exp (θ * a) := Real.exp_pos _
  have hStep :
      (∑ bits : ι → Bool, bernWeight p bits * (if a ≤ bernHitCount S bits then (1 : ℝ) else 0)) *
        Real.exp (θ * a) ≤
      ∑ bits : ι → Bool, bernWeight p bits * Real.exp (θ * bernHitCount S bits) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun bits _ => ?_
    have hbw : 0 ≤ bernWeight p bits := bernWeight_nonneg hp0 hp1 bits
    by_cases h : a ≤ bernHitCount S bits
    · rw [if_pos h, mul_one]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hθ)) hbw
    · rw [if_neg h, mul_zero, zero_mul]
      exact mul_nonneg hbw (Real.exp_pos _).le
  have hDiv := (le_div_iff₀ hExpPos).mpr (le_trans hStep (bernHitCount_mgf p hp0 hp1 S θ))
  rwa [← Real.exp_sub] at hDiv

/-! ### 3. Deterministic Four-Way One-Step Jump Decomposition on `stepFromCoins` -/

/-- Set of Band-1 lines that intersect a subset `A ⊆ [0, n)²`. -/
noncomputable def band1LinesMeeting {n R0 : ℕ} (A : Finset (Fin n × Fin n)) :
    Finset (PaperBand1LineIdx n R0) :=
  Finset.univ.filter fun l => (latticeLinePts l.dir l.toLatticeIntercept ∩ A).Nonempty

/-- Maximum number of points of `A` on any Band-1 line `l`. -/
noncomputable def maxBand1LineInterCard {n R0 : ℕ} (A : Finset (Fin n × Fin n)) : ℕ :=
  (Finset.univ : Finset (PaperBand1LineIdx n R0)).sup fun l =>
    (latticeLinePts l.dir l.toLatticeIntercept ∩ A).card

lemma card_latticeLinePts_inter_le_max {n R0 : ℕ} (A : Finset (Fin n × Fin n))
    (l : PaperBand1LineIdx n R0) :
    (latticeLinePts l.dir l.toLatticeIntercept ∩ A).card ≤ maxBand1LineInterCard (R0 := R0) A :=
  Finset.le_sup (f := fun l : PaperBand1LineIdx n R0 =>
    (latticeLinePts l.dir l.toLatticeIntercept ∩ A).card) (Finset.mem_univ l)

/-- Cardinality of difference between two finsets is bounded by the size of their symmetric difference. -/
private lemma abs_card_sub_le_symmDiff {α : Type*} [DecidableEq α] (S T : Finset α) :
    |(S.card : ℝ) - (T.card : ℝ)| ≤ (((S \ T) ∪ (T \ S)).card : ℝ) := by
  have hS : S.card ≤ T.card + (S \ T).card := by
    have hSub : S ⊆ T ∪ (S \ T) := fun x hx => by
      by_cases ht : x ∈ T
      · exact Finset.mem_union_left _ ht
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, ht⟩)
    exact le_trans (Finset.card_le_card hSub) (Finset.card_union_le _ _)
  have hT : T.card ≤ S.card + (T \ S).card := by
    have hSub : T ⊆ S ∪ (T \ S) := fun x hx => by
      by_cases hs : x ∈ S
      · exact Finset.mem_union_left _ hs
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hs⟩)
    exact le_trans (Finset.card_le_card hSub) (Finset.card_union_le _ _)
  have hDisj : Disjoint (S \ T) (T \ S) := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hU : ((S \ T) ∪ (T \ S)).card = (S \ T).card + (T \ S).card :=
    Finset.card_union_of_disjoint hDisj
  have hSR : (S.card : ℝ) ≤ (T.card : ℝ) + ((S \ T).card : ℝ) := by exact_mod_cast hS
  have hTR : (T.card : ℝ) ≤ (S.card : ℝ) + ((T \ S).card : ℝ) := by exact_mod_cast hT
  have hUR : (((S \ T) ∪ (T \ S)).card : ℝ) = ((S \ T).card : ℝ) + ((T \ S).card : ℝ) := by
    exact_mod_cast hU
  rw [hUR, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (S \ T).card, Nat.cast_nonneg (α := ℝ) (T \ S).card]

/-- **EXACT DETERMINISTIC FOUR-WAY ONE-STEP JUMP BOUND ON `stepFromCoins`**:
    For ANY state `st`, ANY placement `w`, ANY `virtCoins` and `thinCoins`, ANY subset `A`, and
    ANY Band-1 signature `σ : Band1StateSig R0`:
    ```
      | |V_{next}^{(σ)} ∩ A| - |V_{st}^{(σ)} ∩ A| |
        ≤ |((st.openSet ∩ A) ∩ geometricBlocked st.placed w)|
          + D * maxLineA
          + maxLineA * bernHitCount (band1LinesMeeting A) virtCoins
          + bernHitCount (st.openSet ∩ A) thinCoins!
    ``` -/
theorem stepFromCoins_stateLabeledOpenSet_card_diff_le {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (w : Fin n × Fin n)
    (virtCoins : PaperBand1LineIdx n R0 → Bool)
    (thinCoins : (Fin n × Fin n) → Bool)
    (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0) :
    let linePts := fun l : PaperBand1LineIdx n R0 => latticeLinePts l.dir l.toLatticeIntercept
    let next := stepFromCoins linePts st w virtCoins thinCoins
    |((stateLabeledOpenSet next A σ).card : ℝ) - ((stateLabeledOpenSet st A σ).card : ℝ)| ≤
      (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) +
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) A : ℝ)) +
      (maxBand1LineInterCard (R0 := R0) A : ℝ) * bernHitCount (band1LinesMeeting (R0 := R0) A) virtCoins +
      bernHitCount (st.openSet ∩ A) thinCoins := by
  intro linePts next
  let E_geom : Finset (Fin n × Fin n) := (st.openSet ∩ A) ∩ geometricBlocked st.placed w
  let E_realB1 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (PaperBand1DirIdx R0)).biUnion fun d =>
      linePts (band1LineOfPtDir d w) ∩ A
  let E_virt : Finset (Fin n × Fin n) :=
    ((band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true)).biUnion fun l =>
      linePts l ∩ A
  let E_thin : Finset (Fin n × Fin n) :=
    (st.openSet ∩ A).filter (fun v => thinCoins v = true)
  -- Step 1: Every site in the symmetric difference belongs to `E_geom ∪ E_realB1 ∪ E_virt ∪ E_thin`!
  have hSub :
      (stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ) ∪
      (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ) ⊆
      E_geom ∪ E_realB1 ∪ E_virt ∪ E_thin := by
    intro v hv
    have hvOpenA : v ∈ st.openSet ∩ A := by
      rcases Finset.mem_union.mp hv with h1 | h2
      · have hMem := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
        rcases Finset.mem_inter.mp hMem with ⟨hvNextOpen, hvA⟩
        have hvStOpen : v ∈ st.openSet := by
          change v ∈ (stepFromCoins linePts st w virtCoins thinCoins).openSet at hvNextOpen
          unfold stepFromCoins at hvNextOpen
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvNextOpen).1).1
        exact Finset.mem_inter.mpr ⟨hvStOpen, hvA⟩
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1
    have hvA : v ∈ A := (Finset.mem_inter.mp hvOpenA).2
    by_contra hNotIn
    have hNotGeom : v ∉ geometricBlocked st.placed w := fun hG =>
      hNotIn (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨hvOpenA, hG⟩))))
    have hNotReal : ∀ l : PaperBand1LineIdx n R0, ¬ (w ∈ linePts l ∧ v ∈ linePts l) := by
      intro l ⟨hwl, hvl⟩
      apply hNotIn
      apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
      have hlEq : l = band1LineOfPtDir l.dirIdx w :=
        (mem_latticeLinePts_iff_eq_band1LineOfPtDir l w).mp hwl
      refine Finset.mem_biUnion.mpr ⟨l.dirIdx, Finset.mem_univ _, ?_⟩
      rw [← hlEq]
      exact Finset.mem_inter.mpr ⟨hvl, hvA⟩
    have hNotVirt : ∀ l : PaperBand1LineIdx n R0, ¬ (virtCoins l = true ∧ v ∈ linePts l) := by
      intro l ⟨hvC, hvl⟩
      apply hNotIn
      apply Finset.mem_union_left; apply Finset.mem_union_right
      have hlMeet : l ∈ band1LinesMeeting (R0 := R0) A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨v, Finset.mem_inter.mpr ⟨hvl, hvA⟩⟩⟩
      refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨hlMeet, hvC⟩,
        Finset.mem_inter.mpr ⟨hvl, hvA⟩⟩
    have hNotThin : thinCoins v = false := by
      cases ht : thinCoins v
      · rfl
      · exfalso
        exact hNotIn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvOpenA, ht⟩))
    -- Now prove `v ∈ next.openSet` AND `siteStateSig next v = siteStateSig st v`!
    have hvNextOpen : v ∈ next.openSet := by
      change v ∈ (stepFromCoins linePts st w virtCoins thinCoins).openSet
      unfold stepFromCoins
      dsimp only
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hvOpenA).1, ?_⟩, hNotThin⟩
      intro hDel
      rcases Finset.mem_union.mp hDel with hGR | hV
      · rcases Finset.mem_union.mp hGR with hG | hR
        · exact hNotGeom hG
        · rcases Finset.mem_biUnion.mp hR with ⟨l, _, hMem⟩
          by_cases hCond : w ∈ linePts l ∧ st.lineState l = 1
          · rw [if_pos hCond] at hMem
            exact hNotReal l ⟨hCond.1, hMem⟩
          · rw [if_neg hCond] at hMem
            exact Finset.notMem_empty v hMem
      · rcases Finset.mem_biUnion.mp hV with ⟨l, _, hMem⟩
        by_cases hCond : ((st.lineState l).1 < 2 ∧ w ∉ linePts l ∧ virtCoins l = true) ∧
            (if (st.lineState l).1 < 2 ∧ w ∉ linePts l ∧ virtCoins l = true then
              bumpLineState (if w ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l)
             else if w ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l) = 2
        · rw [if_pos hCond] at hMem
          exact hNotVirt l ⟨hCond.1.2.2, hMem⟩
        · rw [if_neg hCond] at hMem
          exact Finset.notMem_empty v hMem
    have hSigEq : siteStateSig next v = siteStateSig st v := by
      funext d
      unfold siteStateSig
      set l := band1LineOfPtDir d v
      have hvl : v ∈ linePts l := mem_latticeLinePts_band1LineOfPtDir d v
      have hwl : w ∉ linePts l := fun h => hNotReal l ⟨h, hvl⟩
      have hvc : virtCoins l ≠ true := fun h => hNotVirt l ⟨h, hvl⟩
      have hLineEq : next.lineState l = st.lineState l := by
        change (stepFromCoins linePts st w virtCoins thinCoins).lineState l = st.lineState l
        unfold stepFromCoins
        dsimp only
        have hNotVF : ¬ ((st.lineState l).1 < 2 ∧ w ∉ linePts l ∧ virtCoins l = true) :=
          fun h => hvc h.2.2
        rw [if_neg hNotVF, if_neg hwl]
      rw [hLineEq]
    have hIff : v ∈ stateLabeledOpenSet next A σ ↔ v ∈ stateLabeledOpenSet st A σ := by
      unfold stateLabeledOpenSet
      simp only [Finset.mem_filter, Finset.mem_inter]
      rw [hSigEq]
      exact ⟨fun ⟨⟨_, hA⟩, hS⟩ => ⟨⟨(Finset.mem_inter.mp hvOpenA).1, hA⟩, hS⟩,
             fun ⟨⟨_, hA⟩, hS⟩ => ⟨⟨hvNextOpen, hA⟩, hS⟩⟩
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).2 (hIff.mp (Finset.mem_sdiff.mp h1).1)
    · exact (Finset.mem_sdiff.mp h2).2 (hIff.mpr (Finset.mem_sdiff.mp h2).1)
  -- Step 2: Bound the cardinalities of `E_realB1`, `E_virt`, `E_thin`!
  have hCardReal : (E_realB1.card : ℝ) ≤
      (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) A : ℝ) := by
    have hNat : E_realB1.card ≤
        Fintype.card (PaperBand1DirIdx R0) * maxBand1LineInterCard (R0 := R0) A := by
      calc E_realB1.card
          ≤ ∑ d : PaperBand1DirIdx R0, (linePts (band1LineOfPtDir d w) ∩ A).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _d : PaperBand1DirIdx R0, maxBand1LineInterCard (R0 := R0) A :=
            Finset.sum_le_sum fun d _ => card_latticeLinePts_inter_le_max A (band1LineOfPtDir d w)
        _ = Fintype.card (PaperBand1DirIdx R0) * maxBand1LineInterCard (R0 := R0) A := by simp
    exact_mod_cast hNat
  have hCardVirt : (E_virt.card : ℝ) ≤
      (maxBand1LineInterCard (R0 := R0) A : ℝ) * bernHitCount (band1LinesMeeting (R0 := R0) A) virtCoins := by
    rw [bernHitCount_eq_card_filter]
    have hNat : E_virt.card ≤
        maxBand1LineInterCard (R0 := R0) A *
          ((band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true)).card := by
      calc E_virt.card
          ≤ ∑ l ∈ (band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true),
              (linePts l ∩ A).card := Finset.card_biUnion_le
        _ ≤ ∑ _l ∈ (band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true),
              maxBand1LineInterCard (R0 := R0) A :=
            Finset.sum_le_sum fun l _ => card_latticeLinePts_inter_le_max A l
        _ = ((band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true)).card *
              maxBand1LineInterCard (R0 := R0) A := by simp
        _ = maxBand1LineInterCard (R0 := R0) A *
              ((band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true)).card := Nat.mul_comm _ _
    exact_mod_cast hNat
  have hCardThin : (E_thin.card : ℝ) = bernHitCount (st.openSet ∩ A) thinCoins :=
    (bernHitCount_eq_card_filter (st.openSet ∩ A) thinCoins).symm
  have hCardU :
      (((stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ) ∪
        (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ)).card : ℝ) ≤
      (E_geom.card : ℝ) + (E_realB1.card : ℝ) + (E_virt.card : ℝ) + (E_thin.card : ℝ) := by
    have hNat :
        ((stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ) ∪
         (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ)).card ≤
        E_geom.card + E_realB1.card + E_virt.card + E_thin.card :=
      le_trans (Finset.card_le_card hSub)
        (le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add_right
            (le_trans (Finset.card_union_le _ _)
              (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    exact_mod_cast hNat
  have hAbs := abs_card_sub_le_symmDiff (stateLabeledOpenSet next A σ) (stateLabeledOpenSet st A σ)
  linarith

/-! ### 4. Path-Observable One-Step Bad-Jump Probability Bound on `fullThreeBandKernel` -/

/-- Raw one-step state-labeled open-count increment on trajectory `ω` at step `j`. -/
noncomputable def rawStateOpenDiff {n N R0 : ℕ}
    (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0) (j : ℕ)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  if h : j < N then
    ((stateLabeledOpenSet (ω ⟨j + 1, Nat.lt_succ_of_le h⟩) A σ).card : ℝ) -
    ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le h.le⟩) A σ).card : ℝ)
  else 0

/-- Deterministic coarse absolute cap on `rawStateOpenDiff`: `|ΔN_σ| ≤ |A|` unconditionally! -/
lemma abs_rawStateOpenDiff_le_card {n N R0 : ℕ}
    (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0) (j : ℕ)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :
    |rawStateOpenDiff A σ j ω| ≤ (A.card : ℝ) := by
  unfold rawStateOpenDiff
  by_cases h : j < N
  · rw [dif_pos h]
    have hLe1 : ((stateLabeledOpenSet (ω ⟨j + 1, Nat.lt_succ_of_le h⟩) A σ).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (fun v hv => (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2)
    have hLe2 : ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le h.le⟩) A σ).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (fun v hv => (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2)
    have hNN1 : (0 : ℝ) ≤ ((stateLabeledOpenSet (ω ⟨j + 1, Nat.lt_succ_of_le h⟩) A σ).card : ℝ) :=
      Nat.cast_nonneg _
    have hNN2 : (0 : ℝ) ≤ ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le h.le⟩) A σ).card : ℝ) :=
      Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  · rw [dif_neg h, abs_zero]; exact Nat.cast_nonneg _

/-- Observable bad-jump event at step `j` purely on the trajectory path space (NO extra coin fields!):
    fires iff `B_raw < |rawStateOpenDiff A σ j ω|`. -/
def observableBadJump {n N R0 : ℕ}
    (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0) (B_raw : ℝ) (j : ℕ)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : Prop :=
  B_raw < |rawStateOpenDiff A σ j ω|

/-- **GENERIC PATH-OBSERVABLE ONE-STEP BAD-STATE CHERNOFF ON `fullThreeBandKernel`**:
    Whenever an observable next-state predicate `bad : FullProcessState n L_idx → Prop` can only
    occur from `stepFromCoins spec.linePts st w v t` when either `aV ≤ bernHitCount virtualSet v`
    or `aT ≤ bernHitCount thinSet t`, its one-step conditional probability on `fullThreeBandKernel`
    is bounded by the sum of the two independent-coin `bernWeight` Chernoff tails! -/
theorem fullThreeBandKernel_oneStep_bad_of_large_coin_count
    {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (bad : FullProcessState n L_idx → Prop)
    (virtualSet : Finset L_idx) (thinSet : Finset (Fin n × Fin n))
    {θV θT : ℝ} (hθV : 0 ≤ θV) (hθT : 0 ≤ θT) (aV aT : ℝ)
    (hBad : ∀ c ∈ spec.A_cur k, ∀ w ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ spec.cellPts c, ∀ v t,
        bad (stepFromCoins spec.linePts (ω ⟨k, Nat.lt_succ_of_le hk.le⟩) w v t) →
          aV ≤ bernHitCount virtualSet v ∨ aT ≤ bernHitCount thinSet t) :
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
      (pathFiltration (FullProcessState n L_idx) N) k
      (fun ω' => if bad (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) then (1 : ℝ) else 0) ω ≤
      Real.exp ((Real.exp θV - 1) * (∑ l ∈ virtualSet, pVirtOfState spec k st l) - θV * aV) +
      Real.exp ((Real.exp θT - 1) * (∑ z ∈ thinSet, pThinOfState spec k st z) - θT * aT) := by
  intro st
  let pv := pVirtOfState spec k st
  let pt := pThinOfState spec k st
  let gv : (L_idx → Bool) → ℝ := fun v => if aV ≤ bernHitCount virtualSet v then 1 else 0
  let gt : (Fin n × Fin n → Bool) → ℝ := fun t => if aT ≤ bernHitCount thinSet t then 1 else 0
  let f : FullProcessState n L_idx → ℝ := fun s => if bad s then 1 else 0
  let bv := Real.exp ((Real.exp θV - 1) * (∑ l ∈ virtualSet, pv l) - θV * aV)
  let bt := Real.exp ((Real.exp θT - 1) * (∑ z ∈ thinSet, pt z) - θT * aT)
  have hv0 (l : L_idx) : 0 ≤ pv l := (pVirtOfState_bounds spec k st l).1
  have hv1 (l : L_idx) : pv l ≤ 1 := (pVirtOfState_bounds spec k st l).2
  have ht0 (z : Fin n × Fin n) : 0 ≤ pt z := (pThinOfState_bounds spec k st z).1
  have ht1 (z : Fin n × Fin n) : pt z ≤ 1 := (pThinOfState_bounds spec k st z).2
  have hVirt : (∑ v : L_idx → Bool, bernWeight pv v * gv v) ≤ bv :=
    bernHitCount_chernoff pv hv0 hv1 virtualSet hθV aV
  have hThin : (∑ t : Fin n × Fin n → Bool, bernWeight pt t * gt t) ≤ bt := by
    convert bernHitCount_chernoff pt ht0 ht1 thinSet hθT aT
  have hThinAvg (c : C) (hc : c ∈ spec.A_cur k) (w : Fin n × Fin n)
      (hw : w ∈ st.openSet ∩ spec.cellPts c) (v : L_idx → Bool) :
      (∑ t : Fin n × Fin n → Bool, bernWeight pt t *
        f (stepFromCoins spec.linePts st w v t)) ≤ gv v + bt := by
    have hFactor : (∑ t : Fin n × Fin n → Bool, bernWeight pt t * gv v) = gv v := by
      rw [← Finset.sum_mul, sum_bernWeight, one_mul]
    calc
      _ ≤ ∑ t : Fin n × Fin n → Bool, bernWeight pt t * (gv v + gt t) := by
        refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg ht0 ht1 t)
        dsimp only [f, gv, gt]
        by_cases hu : bad (stepFromCoins spec.linePts st w v t)
        · rw [if_pos hu]
          by_cases hv : aV ≤ bernHitCount virtualSet v
          · rw [if_pos hv]; split_ifs <;> linarith
          · rw [if_neg hv, zero_add]
            have ht : aT ≤ bernHitCount thinSet t := (hBad c hc w hw v t hu).resolve_left hv
            rw [if_pos ht]
        · rw [if_neg hu]
          split_ifs <;> linarith
      _ = gv v + ∑ t : Fin n × Fin n → Bool, bernWeight pt t * gt t := by
        simp_rw [mul_add, Finset.sum_add_distrib]; rw [hFactor]
      _ ≤ gv v + bt := add_le_add le_rfl hThin
  have hCoins (c : C) (hc : c ∈ spec.A_cur k) (w : Fin n × Fin n)
      (hw : w ∈ st.openSet ∩ spec.cellPts c) :
      (∑ v : L_idx → Bool, bernWeight pv v *
        ∑ t : Fin n × Fin n → Bool, bernWeight pt t * f (stepFromCoins spec.linePts st w v t)) ≤ bv + bt := by
    have hFactor : (∑ v : L_idx → Bool, bernWeight pv v * bt) = bt := by
      rw [← Finset.sum_mul, sum_bernWeight, one_mul]
    calc
      _ ≤ ∑ v : L_idx → Bool, bernWeight pv v * (gv v + bt) :=
        Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (hThinAvg c hc w hw v) (bernWeight_nonneg hv0 hv1 v)
      _ = (∑ v : L_idx → Bool, bernWeight pv v * gv v) + bt := by
        simp_rw [mul_add, Finset.sum_add_distrib]; rw [hFactor]
      _ ≤ bv + bt := add_le_add hVirt le_rfl
  change (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
      (pathFiltration (FullProcessState n L_idx) N) k
      (fun ω' => f (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) ω ≤ bv + bt
  rw [fullThreeBandKernel_oneStep_expect spec hk f ω hFiber hNotAb hNonempty]
  have hSumC : (∑ c ∈ spec.A_cur k, spec.pCell k c *
      ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ w ∈ st.openSet ∩ spec.cellPts c,
          ∑ v : L_idx → Bool, bernWeight pv v *
            ∑ t : Fin n × Fin n → Bool, bernWeight pt t * f (stepFromCoins spec.linePts st w v t))) ≤
      ∑ c ∈ spec.A_cur k, spec.pCell k c * (bv + bt) := by
    refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ?_ (spec.hp0 k c hc)
    have hSize : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hNonempty c hc))
    calc
      (1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c,
            ∑ v : L_idx → Bool, bernWeight pv v *
              ∑ t : Fin n × Fin n → Bool, bernWeight pt t * f (stepFromCoins spec.linePts st w v t)
        ≤ (1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
            ∑ _w ∈ st.openSet ∩ spec.cellPts c, (bv + bt) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (hCoins c hc)) (by positivity)
      _ = bv + bt := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hSize.ne', one_mul]
  exact le_trans hSumC (by rw [← Finset.sum_mul, spec.hpSum k, one_mul])

/-- **PATH-OBSERVABLE ONE-STEP BAD-JUMP PROBABILITY BOUND ON `fullThreeBandKernel`**:
    For ANY `ThreeBandSpec` whose `linePts` is `latticeLinePts`, on any trajectory `ω` with
    non-aborted state `st = ω j`, nonempty active cells, and geometric deletion bound
    `|(st.openSet ∩ A) ∩ geometricBlocked st.placed w| ≤ B_geom` for every
    `w ∈ st.openSet ∩ spec.cellPts c` (`c ∈ spec.A_cur j`), setting
    `B_raw := B_geom + D * maxLineA + maxLineA * a_virt + a_thin`:
    ```
      𝔼[1_{B_raw < |ΔN_σ|} | ℱ_j](ω)
        ≤ exp((exp θ_v - 1) * ∑_{l ∈ L_A} pVirt(l) - θ_v * a_virt)
        + exp((exp θ_t - 1) * ∑_{v ∈ V_j ∩ A} pThin(v) - θ_t * a_thin)!
    ``` -/
theorem fullThreeBandKernel_oneStep_badJump_prob_le
    {n N R0 : ℕ} {C : Type*}
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLinePts : spec.linePts = fun l => latticeLinePts l.dir l.toLatticeIntercept)
    (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (j : ℕ) (hj : j < N)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    {B_geom a_virt a_thin θ_v θ_t : ℝ}
    (hθv : 0 ≤ θ_v) (hθt : 0 ≤ θ_t)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur j, ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (hGeom : ∀ c ∈ spec.A_cur j, ∀ w ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ spec.cellPts c,
      ((((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A) ∩
        geometricBlocked (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed w).card : ℝ) ≤ B_geom) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let B_raw := B_geom +
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) A : ℝ)) +
      (maxBand1LineInterCard (R0 := R0) A : ℝ) * a_virt + a_thin
    μ.condExp ℱ j (badIndicator (observableBadJump A σ B_raw j)) ω ≤
      Real.exp ((Real.exp θ_v - 1) * (∑ l ∈ band1LinesMeeting (R0 := R0) A, pVirtOfState spec j st l) - θ_v * a_virt) +
      Real.exp ((Real.exp θ_t - 1) * (∑ v ∈ st.openSet ∩ A, pThinOfState spec j st v) - θ_t * a_thin) := by
  intro μ ℱ st B_raw
  by_cases hFib : μ.fiberProb ℱ j ω = 0
  · have h0 : μ.condExp ℱ j (badIndicator (observableBadJump A σ B_raw j)) ω = 0 := by
      unfold FinProbSpace.condExp; rw [if_pos hFib]
    rw [h0]
    exact add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  · let badSt : FullProcessState n (PaperBand1LineIdx n R0) → Prop := fun next =>
      B_raw < |((stateLabeledOpenSet next A σ).card : ℝ) - ((stateLabeledOpenSet st A σ).card : ℝ)|
    have hFibEq : μ.condExp ℱ j (badIndicator (observableBadJump A σ B_raw j)) ω =
        μ.condExp ℱ j (fun ω' => if badSt (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then (1 : ℝ) else 0) ω := by
      unfold FinProbSpace.condExp
      rw [if_neg hFib, if_neg hFib]
      congr 1
      refine Finset.sum_congr rfl fun ω' _ => ?_
      by_cases hH : ℱ.hist j ω' = ℱ.hist j ω
      · rw [if_pos hH, if_pos hH]
        have hStEq : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st :=
          agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
        apply congrArg (μ.prob ω' * ·)
        dsimp only [badSt]
        unfold badIndicator observableBadJump rawStateOpenDiff
        rw [dif_pos hj, hStEq]
      · rw [if_neg hH, if_neg hH]
    rw [hFibEq]
    refine fullThreeBandKernel_oneStep_bad_of_large_coin_count spec hj ω hFib hNotAb hNonempty
      badSt (band1LinesMeeting (R0 := R0) A) (st.openSet ∩ A) hθv hθt a_virt a_thin ?_
    intro c hc w hw virtCoins thinCoins hBad
    have hGw := hGeom c hc w hw
    have hDet := stepFromCoins_stateLabeledOpenSet_card_diff_le st w virtCoins thinCoins A σ
    rw [← hLinePts] at hDet
    by_cases hv : a_virt ≤ bernHitCount (band1LinesMeeting (R0 := R0) A) virtCoins
    · exact Or.inl hv
    · right
      have hvLt : bernHitCount (band1LinesMeeting (R0 := R0) A) virtCoins < a_virt := not_le.mp hv
      have hMNN : (0 : ℝ) ≤ (maxBand1LineInterCard (R0 := R0) A : ℝ) := Nat.cast_nonneg _
      have hMulLe : (maxBand1LineInterCard (R0 := R0) A : ℝ) *
          bernHitCount (band1LinesMeeting (R0 := R0) A) virtCoins ≤
          (maxBand1LineInterCard (R0 := R0) A : ℝ) * a_virt :=
        mul_le_mul_of_nonneg_left hvLt.le hMNN
      dsimp only [badSt, B_raw] at hBad
      linarith

/-! ### 5. Exact Truncated Two-Sided `2^D`-State Doob Martingale Tail (ZERO `hCapGood` Hypothesis!) -/

/-- Exact cancellation of the `ℱ_j`-measurable rescaling term in `normStateDoobMartingale`:
    for every `j < N` and `ω` with `μ.fiberProb ℱ j ω ≠ 0`,
    `ΔM_j(ω) = (1 / qSl(j+1, c)) * (ΔN_σ(j, ω) - 𝔼[ΔN_σ(j) | ℱ_j](ω))`! -/
lemma normStateDoobMartingale_step_eq_scaled_raw
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (j : ℕ) (hj : j < N)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hFib : (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
        (initFullState n (PaperBand1LineIdx n R0)) N).fiberProb
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) j ω ≠ 0) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
    normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω -
      normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω =
      (1 / q1) * (rawStateOpenDiff A σ j ω - μ.condExp ℱ j (rawStateOpenDiff A σ j) ω) := by
  intro spec μ ℱ q1
  set q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
  let X := normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ
  let Y_meas : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ := fun ω' =>
    ((stateLabeledOpenSet (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) A σ).card : ℝ) * (1 / q1 - 1 / q0)
  have hYMeas : IsMeasurable ℱ j Y_meas :=
    stateEval_isMeasurable hj.le (fun st => ((stateLabeledOpenSet st A σ).card : ℝ) * (1 / q1 - 1 / q0))
  have hStep : normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω -
      normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω =
      (X (j + 1) ω - X j ω) - μ.condExp ℱ j (fun ω' => X (j + 1) ω' - X j ω') ω := by
    unfold normStateDoobMartingale
    dsimp only
    rw [Finset.sum_range_succ]
    ring
  have hDecomp : (fun ω' => X (j + 1) ω' - X j ω') =
      (fun ω' => (1 / q1) * rawStateOpenDiff A σ j ω' + Y_meas ω') := by
    funext ω'
    dsimp only [X, Y_meas]
    unfold normStateOpenCount rawStateOpenDiff
    rw [dif_pos (Nat.succ_le_of_lt hj), dif_pos hj.le, dif_pos hj]
    change _ / q1 - _ / q0 = _
    ring
  have hAt : X (j + 1) ω - X j ω = (1 / q1) * rawStateOpenDiff A σ j ω + Y_meas ω :=
    congrFun hDecomp ω
  rw [hStep, hAt, hDecomp, μ.condExp_add ℱ j, μ.condExp_const_mul ℱ j (1 / q1),
      condExp_measurable_trunc μ ℱ j Y_meas hYMeas ω hFib]
  ring

/-- Tower-property probability bound for a stopped bad-step event:
    if `0 ≤ p_bad` and `μ.condExp ℱ j (badIndicator (bad j)) ω ≤ p_bad` whenever `j < I ω`,
    then `μ.probOf (fun ω => ∃ j < N, j < I ω ∧ bad j ω) ≤ N * p_bad`! -/
theorem probOf_exists_stopped_bad_le
    {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (N : ℕ)
    (I : Ω → ℕ) (hIAdapt : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (j < I ω)))
    (bad : ℕ → Ω → Prop) {p_bad : ℝ} (hp0 : 0 ≤ p_bad)
    (hCondBad : ∀ j < N, ∀ ω, j < I ω → μ.condExp ℱ j (badIndicator (bad j)) ω ≤ p_bad) :
    μ.probOf (fun ω => ∃ j < N, j < I ω ∧ bad j ω) ≤ (N : ℝ) * p_bad := by
  have hSub : μ.probOf (fun ω => ∃ j < N, j < I ω ∧ bad j ω) ≤
      μ.probOf (fun ω => ∃ j ∈ Finset.range N, j < I ω ∧ bad j ω) := by
    refine μ.probOf_mono ?_
    rintro ω ⟨j, hj, hI, hB⟩; exact ⟨j, Finset.mem_range.mpr hj, hI, hB⟩
  calc μ.probOf (fun ω => ∃ j < N, j < I ω ∧ bad j ω)
      ≤ ∑ j ∈ Finset.range N, μ.probOf (fun ω => j < I ω ∧ bad j ω) :=
        le_trans hSub (μ.probOf_exists_le (Finset.range N) _)
    _ ≤ ∑ _j ∈ Finset.range N, p_bad := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjN : j < N := Finset.mem_range.mp hj
        let indI : Ω → ℝ := fun ω => if j < I ω then 1 else 0
        have hIndMeas : IsMeasurable ℱ j indI := fun ω₁ ω₂ hEq => by
          have hIff : j < I ω₁ ↔ j < I ω₂ := decide_eq_decide.mp (hIAdapt j hjN ω₁ ω₂ hEq)
          dsimp only [indI]
          by_cases h1 : j < I ω₁
          · rw [if_pos h1, if_pos (hIff.mp h1)]
          · rw [if_neg h1, if_neg (fun h2 => h1 (hIff.mpr h2))]
        have hProbEq : μ.probOf (fun ω => j < I ω ∧ bad j ω) =
            μ.expect (fun ω => indI ω * badIndicator (bad j) ω) := by
          unfold FinProbSpace.probOf FinProbSpace.expect
          refine Finset.sum_congr rfl fun ω _ => ?_
          dsimp only [indI]; unfold badIndicator
          by_cases h1 : j < I ω <;> by_cases h2 : bad j ω <;> simp [h1, h2]
        rw [hProbEq, ← μ.expect_mul_condExp ℱ j hIndMeas (badIndicator (bad j))]
        have hPt : ∀ ω, indI ω * μ.condExp ℱ j (badIndicator (bad j)) ω ≤ p_bad := by
          intro ω
          dsimp only [indI]
          by_cases h1 : j < I ω
          · rw [if_pos h1, one_mul]; exact hCondBad j hjN ω h1
          · rw [if_neg h1, zero_mul]; exact hp0
        exact le_trans (μ.expect_mono hPt) (le_of_eq (μ.expect_const p_bad))
    _ = (N : ℝ) * p_bad := by simp

/-- Truncated centered normalized Doob martingale for `(c, A, σ)` at raw jump threshold `B_raw`. -/
noncomputable def truncNormStateDoob {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (σ : Band1StateSig R0) (B_raw : ℝ) (k : ℕ)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  ∑ j ∈ Finset.range k,
    (1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) *
    centeredTruncation μ ℱ j (observableBadJump A σ B_raw j) (rawStateOpenDiff A σ j) ω

lemma truncNormStateDoob_zero {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (σ : Band1StateSig R0) (B_raw : ℝ)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :
    truncNormStateDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ B_raw 0 ω = 0 := by
  simp [truncNormStateDoob]

lemma truncNormStateDoob_step {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (σ : Band1StateSig R0) (B_raw : ℝ) (j : ℕ)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    truncNormStateDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ B_raw (j + 1) ω -
      truncNormStateDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ B_raw j ω =
      (1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) *
      centeredTruncation μ ℱ j (observableBadJump A σ B_raw j) (rawStateOpenDiff A σ j) ω := by
  intro spec μ ℱ
  unfold truncNormStateDoob
  rw [Finset.sum_range_succ]
  ring

lemma truncNormStateDoob_isMeasurable {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (σ : Band1StateSig R0) (B_raw : ℝ) {k : ℕ} (hk : k ≤ N) :
    IsMeasurable (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) k
      (truncNormStateDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ B_raw k) := by
  intro ω₁ ω₂ hEq
  unfold truncNormStateDoob
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjLt : j < k := Finset.mem_range.mp hj
  have hjN : j < N := lt_of_lt_of_le hjLt hk
  have hj1k : j + 1 ≤ k := hjLt
  have hGoodEq :
      goodPart (observableBadJump A σ B_raw j) (rawStateOpenDiff A σ j) ω₁ =
      goodPart (observableBadJump A σ B_raw j) (rawStateOpenDiff A σ j) ω₂ := by
    have hDiffEq : rawStateOpenDiff A σ j ω₁ = rawStateOpenDiff A σ j ω₂ := by
      unfold rawStateOpenDiff
      rw [dif_pos hjN, dif_pos hjN]
      have h1 := agree_of_pathFiltration_eq hk hEq ⟨j + 1, Nat.lt_succ_of_le hjN⟩ hj1k
      have h0 := agree_of_pathFiltration_eq hk hEq ⟨j, Nat.lt_succ_of_le hjN.le⟩ hjLt.le
      rw [h1, h0]
    unfold goodPart observableBadJump
    rw [hDiffEq]
  have hCondEq :
      (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
        (initFullState n (PaperBand1LineIdx n R0)) N).condExp
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) j
        (goodPart (observableBadJump A σ B_raw j) (rawStateOpenDiff A σ j)) ω₁ =
      (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
        (initFullState n (PaperBand1LineIdx n R0)) N).condExp
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) j
        (goodPart (observableBadJump A σ B_raw j) (rawStateOpenDiff A σ j)) ω₂ :=
    isMeasurable_mono hjLt.le (FinProbSpace.condExp_isMeasurable _ _ j _) ω₁ ω₂ hEq
  unfold centeredTruncation
  rw [hGoodEq, hCondEq]

/-- **CONCRETE TRUNCATED TWO-SIDED `2^D`-STATE DOOB MARTINGALE TAIL ON `concretePaperSpecFull` (ZERO `hCapGood`!)**:
    Replaces the unrealistic deterministic jump cap `hCapGood` in `ConcreteGloTail` with the
    path-observable bad-step truncation `observableBadJump` + `bernWeight` Chernoff bound:
    - The truncated Freedman step cap `M_step := 2 * B_raw / qSl_min` is **PROVED DETERMINISTICALLY**
      from `centeredTruncation_cap`!
    - The one-step conditional bad-jump probability `p_bad` is **PROVED** directly on
      `fullThreeBandKernel` from `fullThreeBandKernel_oneStep_badJump_prob_le` (`bernWeight` Chernoff)!
    - The TRUE, UNTRUNCATED `normStateDoobMartingale` obeys:
      ```
        ℙ(∃ r, ∃ σ, ∃ k ≤ N, k ≤ I ω ∧ lam + N * (A_max / qSl_min) * p_bad < |M_true r σ k ω|)
          ≤ 2 * |ι| * 2^D * exp(-R_F) + |ι| * 2^D * N * p_bad!
      ``` -/
theorem concretePaperSpecFull_truncated_stateDoob_twoSided_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι : Type*} [Fintype ι]
    (cellOf : ι → PaperRefinedCell R0) (subOf : ι → Finset (Fin n × Fin n))
    {B_geom a_virt a_thin θ_v θ_t qSl_min A_max V_max lam R_F p_bad : ℝ}
    (hθv : 0 ≤ θ_v) (hθt : 0 ≤ θ_t)
    (hqSlPos : 0 < qSl_min) (hVpos : 0 < V_max) (hLamPos : 0 < lam) (hpBad0 : 0 ≤ p_bad)
    (hACard : ∀ r : ι, ((subOf r).card : ℝ) ≤ A_max)
    (hQSlLo : ∀ r : ι, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r))
    -- Pre-stopping structural invariants & geometric deletion bound on `{j < prefixStop rStop}`
    (hGoodState : ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0) ∧
      (∀ r : ι, ∀ c ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c,
        (((st.openSet ∩ subOf r) ∩ geometricBlocked st.placed w).card : ℝ) ≤ B_geom))
    -- Uniform upper bound `p_bad` on the concrete `bernWeight` Chernoff sum on `{j < prefixStop rStop}`
    (hChernoffLe : ∀ r : ι, ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      Real.exp ((Real.exp θ_v - 1) *
          (∑ l ∈ band1LinesMeeting (R0 := R0) (subOf r), pVirtOfState spec j st l) - θ_v * a_virt) +
      Real.exp ((Real.exp θ_t - 1) *
          (∑ v ∈ st.openSet ∩ subOf r, pThinOfState spec j st v) - θ_t * a_thin) ≤ p_bad)
    -- Uniform raw jump bound `B_raw` across `r`
    {B_raw : ℝ} (hBrawPos : 0 < B_raw)
    (hBrawGe : ∀ r : ι,
      B_geom +
        ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) (subOf r) : ℝ)) +
        (maxBand1LineInterCard (R0 := R0) (subOf r) : ℝ) * a_virt + a_thin ≤ B_raw)
    -- Freedman ratio for the PROVED step cap `M_step = 2 * B_raw / qSl_min`
    (hRatio : R_F * (2 * (V_max + (2 * B_raw / qSl_min) * lam / 3)) ≤ lam ^ 2)
    -- Stopped predictable quadratic variation of the truncated increments `≤ V_max`
    (hQuadTrunc : ∀ (r : ι) (σ : Band1StateSig R0), ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          (1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r)) ^ 2 *
          μ.condExp ℱ j (fun ω' =>
            goodPart (observableBadJump (subOf r) σ B_raw j) (rawStateOpenDiff (subOf r) σ j) ω' ^ 2) ω
        else 0) ≤ V_max) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let I := prefixStop rStop
    let bias := (N : ℝ) * (A_max / qSl_min) * p_bad
    μ.probOf (fun ω => ∃ r : ι, ∃ σ : Band1StateSig R0, ∃ k ≤ N, k ≤ I ω ∧
        lam + bias < |normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1
          (cellOf r) (subOf r) σ k ω|) ≤
      2 * (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
      (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) := by
  intro spec μ I bias
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  have hIAdapt : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (j < I ω)) := fun j hj ω₁ ω₂ hEq => by
    have hIff : I ω₁ ≤ j ↔ I ω₂ ≤ j := decide_eq_decide.mp (prefixStop_le_isMeasurable hj.le rStop ω₁ ω₂ hEq)
    exact decide_eq_decide.mpr (by omega)
  have hLinePts : spec.linePts = fun l => latticeLinePts l.dir l.toLatticeIntercept := rfl
  -- Step 1: Bound conditional bad-jump probability for EVERY `(r, σ)` and `j < N` on `{j < I}`!
  have hCondBad : ∀ (r : ι) (σ : Band1StateSig R0), ∀ j < N, ∀ ω, j < I ω →
      μ.condExp ℱ j (badIndicator (observableBadJump (subOf r) σ B_raw j)) ω ≤ p_bad := by
    intro r σ j hj ω hI
    rcases hGoodState j hj ω hI with ⟨hNotAb, hNonempty, hGeom⟩
    have hBase := fullThreeBandKernel_oneStep_badJump_prob_le spec hLinePts (subOf r) σ j hj ω
      hθv hθt (a_virt := a_virt) (a_thin := a_thin) hNotAb hNonempty (hGeom r)
    set B_r := B_geom +
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) (subOf r) : ℝ)) +
      (maxBand1LineInterCard (R0 := R0) (subOf r) : ℝ) * a_virt + a_thin
    have hIndMono : ∀ ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0),
        badIndicator (observableBadJump (N := N) (subOf r) σ B_raw j) ω' ≤
        badIndicator (observableBadJump (N := N) (subOf r) σ B_r j) ω' := by
      intro ω'
      unfold badIndicator observableBadJump
      by_cases h1 : B_raw < |rawStateOpenDiff (subOf r) σ j ω'|
      · have h2 : B_r < |rawStateOpenDiff (subOf r) σ j ω'| := lt_of_le_of_lt (hBrawGe r) h1
        rw [if_pos h1, if_pos h2]
      · rw [if_neg h1]; split_ifs <;> norm_num
    exact le_trans (μ.condExp_mono ℱ j hIndMono ω) (le_trans hBase (hChernoffLe r j hj ω hI))
  -- Step 2: Two-sided Freedman tail for the truncated martingale `Mt` (ZERO `hCapGood` hypothesis!)
  let Mt : (ι × Band1StateSig R0) → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun p k ω => truncNormStateDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf p.1) (subOf p.1) p.2 B_raw k ω
  let MtNeg : (ι × Band1StateSig R0) → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun p k ω => -Mt p k ω
  set M_step : ℝ := 2 * B_raw / qSl_min
  have hMpos : 0 < M_step := by dsimp only [M_step]; positivity
  have hStepCap : ∀ (p : ι × Band1StateSig R0), ∀ j < N, ∀ ω, j < I ω →
      |Mt p (j + 1) ω - Mt p j ω| ≤ M_step := by
    intro p j hj ω hjI
    dsimp only [Mt]
    rw [truncNormStateDoob_step]
    set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf p.1)
    have hq1Pos : 0 < q1 := Real.exp_pos _
    have hq1Ge : qSl_min ≤ q1 := hQSlLo p.1 j hj ω hjI
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hq1Pos)]
    have hC := centeredTruncation_cap μ ℱ j (observableBadJump (subOf p.1) p.2 B_raw j)
      (rawStateOpenDiff (subOf p.1) p.2 j) ω hBrawPos.le (fun x hx => not_lt.mp hx)
    calc (1 / q1) * |centeredTruncation μ ℱ j (observableBadJump (subOf p.1) p.2 B_raw j)
            (rawStateOpenDiff (subOf p.1) p.2 j) ω|
        ≤ (1 / q1) * (2 * B_raw) := mul_le_mul_of_nonneg_left hC (one_div_pos.mpr hq1Pos).le
      _ = 2 * B_raw / q1 := by ring
      _ ≤ 2 * B_raw / qSl_min := div_le_div_of_nonneg_left (by positivity) hqSlPos hq1Ge
  have hQuadMt : ∀ (p : ι × Band1StateSig R0), ∀ k ≤ N, ∀ ω, k ≤ I ω →
      (∑ j ∈ Finset.range k,
        if j < I ω then μ.condExp ℱ j (fun ω' => (Mt p (j + 1) ω' - Mt p j ω') ^ 2) ω else 0) ≤ V_max := by
    intro p k hk ω hkI
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) (hQuadTrunc p.1 p.2 k hk ω hkI)
    by_cases hG : j < I ω
    · rw [if_pos hG, if_pos hG]
      set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf p.1)
      have hSqFn : (fun ω' => (Mt p (j + 1) ω' - Mt p j ω') ^ 2) =
          (fun ω' => (1 / q1) ^ 2 *
            (centeredTruncation μ ℱ j (observableBadJump (subOf p.1) p.2 B_raw j)
              (rawStateOpenDiff (subOf p.1) p.2 j) ω') ^ 2) := by
        funext ω'; dsimp only [Mt]; rw [truncNormStateDoob_step]; ring
      rw [hSqFn, μ.condExp_const_mul ℱ j]
      exact mul_le_mul_of_nonneg_left
        (centeredTruncation_variance_le μ ℱ j _ _ ω) (sq_nonneg _)
    · rw [if_neg hG, if_neg hG]
  have hPosTail := stopped_freedman_firstFailure_bound μ ℱ N I hIAdapt Mt
    (fun p ω => truncNormStateDoob_zero hn R0 M_dir RB2 C0 uMax eta1 (cellOf p.1) (subOf p.1) p.2 B_raw ω)
    (fun p k hk => truncNormStateDoob_isMeasurable hn R0 M_dir RB2 C0 uMax eta1 (cellOf p.1) (subOf p.1) p.2 B_raw hk)
    hMpos hVpos hLamPos hRatio
    (fun p j _ ω _ => by
      have hFn : (fun ω' => Mt p (j + 1) ω' - Mt p j ω') =
          (fun ω' => (1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf p.1)) *
            centeredTruncation μ ℱ j (observableBadJump (subOf p.1) p.2 B_raw j)
              (rawStateOpenDiff (subOf p.1) p.2 j) ω') := by
        funext ω'; dsimp only [Mt]; rw [truncNormStateDoob_step]
      rw [hFn, μ.condExp_const_mul ℱ j, centeredTruncation_condExp_zero, mul_zero])
    (fun p j hj ω hjI => le_trans (le_abs_self _) (hStepCap p j hj ω hjI))
    hQuadMt
  have hNegTail := stopped_freedman_firstFailure_bound μ ℱ N I hIAdapt MtNeg
    (fun p ω => by dsimp only [MtNeg, Mt]; rw [truncNormStateDoob_zero]; ring)
    (fun p k hk ω₁ ω₂ hH => by
      dsimp only [MtNeg, Mt]
      rw [truncNormStateDoob_isMeasurable hn R0 M_dir RB2 C0 uMax eta1 (cellOf p.1) (subOf p.1) p.2 B_raw hk ω₁ ω₂ hH])
    hMpos hVpos hLamPos hRatio
    (fun p j _ ω _ => by
      have hFn : (fun ω' => MtNeg p (j + 1) ω' - MtNeg p j ω') =
          (fun ω' => (-(1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf p.1))) *
            centeredTruncation μ ℱ j (observableBadJump (subOf p.1) p.2 B_raw j)
              (rawStateOpenDiff (subOf p.1) p.2 j) ω') := by
        funext ω'
        have hSub : MtNeg p (j + 1) ω' - MtNeg p j ω' = -(Mt p (j + 1) ω' - Mt p j ω') := by
          dsimp only [MtNeg]; ring
        rw [hSub]
        dsimp only [Mt]
        rw [truncNormStateDoob_step]
        ring
      rw [hFn, μ.condExp_const_mul ℱ j, centeredTruncation_condExp_zero, mul_zero])
    (fun p j hj ω hjI => by
      have hEq : MtNeg p (j + 1) ω - MtNeg p j ω = -(Mt p (j + 1) ω - Mt p j ω) := by
        dsimp only [MtNeg]; ring
      rw [hEq]
      exact le_trans (neg_le_abs _) (hStepCap p j hj ω hjI))
    (fun p k hk ω hkI => by
      have hSq : ∀ j, (fun ω' => (MtNeg p (j + 1) ω' - MtNeg p j ω') ^ 2) =
          (fun ω' => (Mt p (j + 1) ω' - Mt p j ω') ^ 2) := fun j => by
        funext ω'; dsimp only [MtNeg]; ring
      simp_rw [hSq]
      exact hQuadMt p k hk ω hkI)
  -- Step 3: Union bound on the bad-step event across all `(r, σ)`!
  have hBadUnion :
      μ.probOf (fun ω => ∃ p : ι × Band1StateSig R0, ∃ j < N, j < I ω ∧
        observableBadJump (subOf p.1) p.2 B_raw j ω) ≤
      (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) := by
    calc _ ≤ ∑ p : ι × Band1StateSig R0,
              μ.probOf (fun ω => ∃ j < N, j < I ω ∧ observableBadJump (subOf p.1) p.2 B_raw j ω) :=
            μ.probOf_exists_univ_le _
      _ ≤ ∑ _p : ι × Band1StateSig R0, (N : ℝ) * p_bad :=
            Finset.sum_le_sum fun p _ =>
              probOf_exists_stopped_bad_le μ ℱ N I hIAdapt
                (observableBadJump (subOf p.1) p.2 B_raw) hpBad0 (hCondBad p.1 p.2)
      _ = (Fintype.card (ι × Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) := by simp
      _ = (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) := by
            rw [Fintype.card_prod, Nat.cast_mul]
  -- Step 4: On every positive-probability trajectory with no bad step, `|M_true - Mt| ≤ bias`!
  have hCombine :
      μ.probOf (fun ω => ∃ r : ι, ∃ σ : Band1StateSig R0, ∃ k ≤ N, k ≤ I ω ∧
          lam + bias < |normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1
            (cellOf r) (subOf r) σ k ω|) ≤
      μ.probOf (fun ω =>
        (∃ p : ι × Band1StateSig R0, ∃ k ≤ N, k ≤ I ω ∧ lam ≤ Mt p k ω) ∨
        (∃ p : ι × Band1StateSig R0, ∃ k ≤ N, k ≤ I ω ∧ lam ≤ MtNeg p k ω) ∨
        (∃ p : ι × Band1StateSig R0, ∃ j < N, j < I ω ∧ observableBadJump (subOf p.1) p.2 B_raw j ω)) := by
    unfold FinProbSpace.probOf
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hPos : 0 < μ.prob ω
    · by_cases hL : ∃ r : ι, ∃ σ : Band1StateSig R0, ∃ k ≤ N, k ≤ I ω ∧
          lam + bias < |normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1
            (cellOf r) (subOf r) σ k ω|
      · rcases hL with ⟨r, σ, k, hkN, hkI, hStrict⟩
        have hR :
            (∃ p : ι × Band1StateSig R0, ∃ k ≤ N, k ≤ I ω ∧ lam ≤ Mt p k ω) ∨
            (∃ p : ι × Band1StateSig R0, ∃ k ≤ N, k ≤ I ω ∧ lam ≤ MtNeg p k ω) ∨
            (∃ p : ι × Band1StateSig R0, ∃ j < N, j < I ω ∧ observableBadJump (subOf p.1) p.2 B_raw j ω) := by
          by_cases hBad : ∃ j < k, observableBadJump (subOf r) σ B_raw j ω
          · rcases hBad with ⟨j, hjk, hBj⟩
            exact Or.inr (Or.inr ⟨(r, σ), j, lt_of_lt_of_le hjk hkN, lt_of_lt_of_le hjk hkI, hBj⟩)
          · push Not at hBad
            -- Bound `|M_true - Mt| ≤ bias` step-by-step on `j < k`!
            have hDiffLe :
                |Mt (r, σ) k ω -
                  normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1
                    (cellOf r) (subOf r) σ k ω| ≤ bias := by
              have hTel :
                  Mt (r, σ) k ω -
                    normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1
                      (cellOf r) (subOf r) σ k ω =
                  ∑ j ∈ Finset.range k,
                    ((Mt (r, σ) (j + 1) ω - Mt (r, σ) j ω) -
                     (normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1
                       (cellOf r) (subOf r) σ (j + 1) ω -
                      normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1
                       (cellOf r) (subOf r) σ j ω)) := by
                rw [Finset.sum_sub_distrib,
                    Finset.sum_range_sub (fun j => Mt (r, σ) j ω) k,
                    Finset.sum_range_sub (fun j => normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1
                      (cellOf r) (subOf r) σ j ω) k,
                    show Mt (r, σ) 0 ω = 0 from truncNormStateDoob_zero hn R0 M_dir RB2 C0 uMax eta1 _ _ _ _ ω,
                    normStateDoobMartingale_zero]
                ring
              rw [hTel]
              have hPerJ : ∀ j ∈ Finset.range k,
                  |(Mt (r, σ) (j + 1) ω - Mt (r, σ) j ω) -
                   (normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1
                     (cellOf r) (subOf r) σ (j + 1) ω -
                    normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1
                     (cellOf r) (subOf r) σ j ω)| ≤ (A_max / qSl_min) * p_bad := by
                intro j hj
                have hjk : j < k := Finset.mem_range.mp hj
                have hjN : j < N := lt_of_lt_of_le hjk hkN
                have hjI : j < I ω := lt_of_lt_of_le hjk hkI
                have hFibNe : μ.fiberProb ℱ j ω ≠ 0 := by
                  have hLe : μ.prob ω ≤ μ.fiberProb ℱ j ω := by
                    unfold FinProbSpace.fiberProb
                    have hSelf : (if ℱ.hist j ω = ℱ.hist j ω then μ.prob ω else 0) = μ.prob ω := by simp
                    rw [← hSelf]
                    exact Finset.single_le_sum
                      (f := fun ω' => if ℱ.hist j ω' = ℱ.hist j ω then μ.prob ω' else 0)
                      (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
                  linarith
                dsimp only [Mt]
                rw [truncNormStateDoob_step,
                    normStateDoobMartingale_step_eq_scaled_raw hn R0 M_dir RB2 C0 uMax eta1
                      (cellOf r) (subOf r) σ j hjN ω hFibNe]
                set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r)
                have hq1Pos : 0 < q1 := Real.exp_pos _
                have hFactor :
                    (1 / q1) * centeredTruncation μ ℱ j (observableBadJump (subOf r) σ B_raw j)
                        (rawStateOpenDiff (subOf r) σ j) ω -
                    (1 / q1) * (rawStateOpenDiff (subOf r) σ j ω -
                        μ.condExp ℱ j (rawStateOpenDiff (subOf r) σ j) ω) =
                    (1 / q1) * (centeredTruncation μ ℱ j (observableBadJump (subOf r) σ B_raw j)
                        (rawStateOpenDiff (subOf r) σ j) ω -
                      (rawStateOpenDiff (subOf r) σ j ω -
                        μ.condExp ℱ j (rawStateOpenDiff (subOf r) σ j) ω)) := by ring
                rw [hFactor, abs_mul, abs_of_pos (one_div_pos.mpr hq1Pos)]
                have hBiasJ := centeredTruncation_raw_bias_le μ ℱ j
                  (observableBadJump (subOf r) σ B_raw j) (rawStateOpenDiff (subOf r) σ j) ω
                  (hBad j hjk) (M := A_max) (fun x _ => le_trans (abs_rawStateOpenDiff_le_card _ _ _ _) (hACard r))
                have hAmax0 : 0 ≤ A_max := le_trans (Nat.cast_nonneg _) (hACard r)
                have hCondLe := hCondBad r σ j hjN ω hjI
                have hC0 : 0 ≤ μ.condExp ℱ j (badIndicator (observableBadJump (subOf r) σ B_raw j)) ω :=
                  μ.condExp_nonneg ℱ j (fun ω' => by unfold badIndicator; split_ifs <;> norm_num) ω
                calc (1 / q1) * |centeredTruncation μ ℱ j (observableBadJump (subOf r) σ B_raw j)
                          (rawStateOpenDiff (subOf r) σ j) ω -
                        (rawStateOpenDiff (subOf r) σ j ω -
                          μ.condExp ℱ j (rawStateOpenDiff (subOf r) σ j) ω)|
                    ≤ (1 / q1) * (A_max * μ.condExp ℱ j (badIndicator (observableBadJump (subOf r) σ B_raw j)) ω) :=
                      mul_le_mul_of_nonneg_left hBiasJ (one_div_pos.mpr hq1Pos).le
                  _ ≤ (1 / q1) * (A_max * p_bad) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCondLe hAmax0) (one_div_pos.mpr hq1Pos).le
                  _ = (A_max / q1) * p_bad := by ring
                  _ ≤ (A_max / qSl_min) * p_bad :=
                      mul_le_mul_of_nonneg_right
                        (div_le_div_of_nonneg_left hAmax0 hqSlPos (hQSlLo r j hjN ω hjI)) hpBad0
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
              calc (∑ j ∈ Finset.range k,
                    |(Mt (r, σ) (j + 1) ω - Mt (r, σ) j ω) -
                     (normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1
                       (cellOf r) (subOf r) σ (j + 1) ω -
                      normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1
                       (cellOf r) (subOf r) σ j ω)|)
                  ≤ ∑ _j ∈ Finset.range k, (A_max / qSl_min) * p_bad := Finset.sum_le_sum hPerJ
                _ = (k : ℝ) * ((A_max / qSl_min) * p_bad) := by simp
                _ ≤ (N : ℝ) * ((A_max / qSl_min) * p_bad) :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hkN)
                      (mul_nonneg (div_nonneg (le_trans (Nat.cast_nonneg _) (hACard r)) hqSlPos.le) hpBad0)
                _ = bias := by dsimp only [bias]; ring
            have hMtAbs : lam ≤ |Mt (r, σ) k ω| := by
              have hTri := abs_sub_abs_le_abs_sub
                (normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf r) (subOf r) σ k ω)
                (Mt (r, σ) k ω)
              rw [abs_sub_comm] at hTri
              linarith
            rcases le_total 0 (Mt (r, σ) k ω) with hNN | hNP
            · rw [abs_of_nonneg hNN] at hMtAbs
              exact Or.inl ⟨(r, σ), k, hkN, hkI, hMtAbs⟩
            · rw [abs_of_nonpos hNP] at hMtAbs
              exact Or.inr (Or.inl ⟨(r, σ), k, hkN, hkI, hMtAbs⟩)
        rw [if_pos ⟨r, σ, k, hkN, hkI, hStrict⟩, if_pos hR]
      · rw [if_neg hL]; split_ifs <;> [exact μ.prob_nonneg ω; exact le_rfl]
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω)
      simp [h0]
  have hTot := le_trans hCombine (le_trans (μ.probOf_or_le _ _) (add_le_add le_rfl (μ.probOf_or_le _ _)))
  have hCardP : (Fintype.card (ι × Band1StateSig R0) : ℝ) =
      (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
  rw [hCardP] at hPosTail hNegTail
  linarith

/-- **TRUNCATED SUBSET OPEN-SITE & `2^D`-STATE TRACKING TAIL (ZERO `hCapGood` HYPOTHESIS!)**:
    Combines `concretePaperSpecFull_truncated_stateDoob_twoSided_tail` with `metzler_2D_doob_l1_bound`
    for ANY family of subsets `(cellOf r, subOf r)` directly on
    `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`! -/
theorem concretePaperSpecFull_truncated_subsetOpen_tracking_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι : Type*} [Fintype ι]
    (cellOf : ι → PaperRefinedCell R0)
    (subOf : ι → Finset (Fin n × Fin n))
    {B_geom a_virt a_thin θ_v θ_t B_raw qSl_min A_max p_bad V_max lam R_F R_tot E_drift : ℝ}
    (hθv : 0 ≤ θ_v) (hθt : 0 ≤ θ_t)
    (hBrawPos : 0 < B_raw) (hqSlPos : 0 < qSl_min) (hpBad0 : 0 ≤ p_bad)
    (hVpos : 0 < V_max) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (V_max + (2 * B_raw / qSl_min) * lam / 3)) ≤ lam ^ 2)
    (hBrawGe : ∀ r : ι, B_geom +
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) (subOf r) : ℝ)) +
      (maxBand1LineInterCard (R0 := R0) (subOf r) : ℝ) * a_virt + a_thin ≤ B_raw)
    (hQSlLo : ∀ (r : ι), ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r))
    (hACard : ∀ r : ι, ((subOf r).card : ℝ) ≤ A_max)
    (hRateSum : ∀ r : ι, ∀ j < N,
      ∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n j d.1 ((cellOf r).band1Band d) ≤ 1)
    (hRateTot : ∀ r : ι,
      ∑ j ∈ Finset.range N, ∑ d : PaperBand1DirIdx R0,
        band1BlockTargetRate M_dir n j d.1 ((cellOf r).band1Band d) ≤ R_tot)
    (hGoodState : ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0) ∧
      (∀ r : ι, ∀ c ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c,
        (((st.openSet ∩ subOf r) ∩ geometricBlocked st.placed w).card : ℝ) ≤ B_geom))
    (hChernoffLe : ∀ (r : ι), ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      Real.exp ((Real.exp θ_v - 1) *
          (∑ l ∈ band1LinesMeeting (R0 := R0) (subOf r), pVirtOfState spec j st l) - θ_v * a_virt) +
        Real.exp ((Real.exp θ_t - 1) *
          (∑ v ∈ st.openSet ∩ subOf r, pThinOfState spec j st v) - θ_t * a_thin) ≤ p_bad)
    (hQuadTrunc : ∀ (r : ι) (σ : Band1StateSig R0), ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          (1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r)) ^ 2 *
          μ.condExp ℱ j (fun ω' =>
            (goodPart (observableBadJump (subOf r) σ B_raw j) (rawStateOpenDiff (subOf r) σ j) ω') ^ 2) ω
        else 0) ≤ V_max)
    (hDriftGood : ∀ (r : ι), ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
            (initFullState n (PaperBand1LineIdx n R0)) N).prob ω →
      (∑ j ∈ Finset.range k, ∑ σ : Band1StateSig R0,
        let c := cellOf r
        let A := subOf r
        let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
        let e : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω -
          ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
        let M_m : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω
        |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) -
          (metzlerOp rC (e j) σ - e j σ)|) ≤ E_drift) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let I := prefixStop rStop
    let bias := (N : ℝ) * (A_max / qSl_min) * p_bad
    let M_max : ℝ := (Fintype.card (Band1StateSig R0) : ℝ) * (lam + bias)
    let B_tot : ℝ := (1 + 2 * R_tot) * M_max + E_drift
    μ.probOf (fun ω => ∃ r : ι, ∃ k : ℕ, ∃ hkN : k ≤ N, k ≤ I ω ∧
        let c := cellOf r
        let A := subOf r
        let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
        qSl * B_tot <
          ∑ σ : Band1StateSig R0,
            |((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩) A σ).card : ℝ) -
              ((A.card : ℝ) * band1SigProbStep M_dir n k c σ * qSl)| ∨
        qSl * B_tot <
          |(((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ A).card : ℝ) -
            ((A.card : ℝ) * concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c)|) ≤
      2 * (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
      (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) := by
  intro spec μ I bias M_max B_tot
  have hTail := concretePaperSpecFull_truncated_stateDoob_twoSided_tail hn R0 M_dir RB2 C0 uMax eta1
    rStop cellOf subOf hθv hθt hqSlPos hVpos hLamPos hpBad0 hACard hQSlLo
    hGoodState hChernoffLe hBrawPos hBrawGe hRatio hQuadTrunc
  have hMonoPos : ∀ (E₁ E₂ : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop),
      (∀ ω, 0 < μ.prob ω → E₁ ω → E₂ ω) → μ.probOf E₁ ≤ μ.probOf E₂ := by
    intro E₁ E₂ hImp
    unfold FinProbSpace.probOf
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hP : 0 < μ.prob ω
    · by_cases h1 : E₁ ω
      · rw [if_pos h1, if_pos (hImp ω hP h1)]
      · rw [if_neg h1]; split_ifs; exact hP.le; exact le_rfl
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω)
      simp [h0]
  refine le_trans (hMonoPos _ _ ?_) hTail
  intro ω hPos
  rintro ⟨r, k, hkN, hkI, hBad⟩
  by_contra hAllSmall
  push Not at hAllSmall
  set c := cellOf r
  set A := subOf r
  have hInit0 : ω 0 = initFullState n (PaperBand1LineIdx n R0) := by
    by_contra hne
    have hProd0 : μ.prob ω = 0 := by
      change (if ω 0 = initFullState n (PaperBand1LineIdx n R0) then (1 : ℝ) else 0) * _ = 0
      rw [if_neg hne, zero_mul]
    rw [hProd0] at hPos; exact lt_irrefl 0 hPos
  let e : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
    normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω -
    ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
  let M_m : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
    normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω
  have he0 : ∀ σ : Band1StateSig R0, e 0 σ = 0 := by
    intro σ
    dsimp only [e]
    unfold normStateOpenCount
    rw [dif_pos (Nat.zero_le N)]
    have hQSl0 : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 0 c = 1 := by
      unfold concreteQSlHatGen concreteAlphaTotGen; simp
    rw [hQSl0, div_one]
    have hSig0 : band1SigProbStep M_dir n 0 c σ = if σ = (fun _ => false) then (1 : ℝ) else 0 :=
      band1SigProbStepGen_zero _ _ _ M_dir n c σ
    rw [hSig0]
    have hIdx0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le N)⟩ : Fin (N + 1)) = 0 := rfl
    rw [hIdx0, hInit0]
    have hSiteInit : ∀ v, siteStateSig (initFullState n (PaperBand1LineIdx n R0)) v = (fun _ => false) := by
      intro v; funext d; unfold siteStateSig initFullState; simp
    have hOpenInit : (initFullState n (PaperBand1LineIdx n R0)).openSet ∩ A = A := by
      unfold initFullState; simp
    by_cases hAllF : σ = (fun _ => false)
    · rw [if_pos hAllF, mul_one]
      have hFilt : stateLabeledOpenSet (initFullState n (PaperBand1LineIdx n R0)) A σ = A := by
        unfold stateLabeledOpenSet; rw [hOpenInit]
        ext v; simp [hSiteInit v, hAllF]
      rw [hFilt, sub_self]
    · rw [if_neg hAllF, mul_zero]
      have hFilt : stateLabeledOpenSet (initFullState n (PaperBand1LineIdx n R0)) A σ = ∅ := by
        unfold stateLabeledOpenSet; rw [hOpenInit]
        ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hEq; exact hAllF (hEq.symm.trans (hSiteInit v))
      rw [hFilt, Finset.card_empty, Nat.cast_zero, sub_zero]
  have hM0 : ∀ σ : Band1StateSig R0, M_m 0 σ = 0 := fun σ =>
    normStateDoobMartingale_zero hn R0 M_dir RB2 C0 uMax eta1 c A σ ω
  have hBiasNN : 0 ≤ bias := by
    have hAmax0 : 0 ≤ A_max := le_trans (Nat.cast_nonneg _) (hACard r)
    dsimp only [bias]; positivity
  have hMmaxNN : 0 ≤ M_max := by dsimp only [M_max]; positivity
  have hMBd : ∀ j ≤ k, (∑ σ : Band1StateSig R0, |M_m j σ|) ≤ M_max := fun j hjk => by
    calc (∑ σ : Band1StateSig R0, |M_m j σ|)
        ≤ ∑ _σ : Band1StateSig R0, (lam + bias) :=
          Finset.sum_le_sum fun σ _ => hAllSmall r σ j (le_trans hjk hkN) (le_trans hjk hkI)
      _ = M_max := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let rFn : ℕ → PaperBand1DirIdx R0 → ℝ := fun j d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
  let δFn : ℕ → Band1StateSig R0 → ℝ := fun j σ =>
    |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rFn j) (e j) σ - e j σ)|
  have hr0 : ∀ j < k, ∀ d : PaperBand1DirIdx R0, 0 ≤ rFn j d := fun j _ d => by
    dsimp only [rFn]
    unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
    have hPos1 := band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      M_dir (certStageOfStep n j) d.1 (c.band1Band d)
    have hPos2 := betaTotOf_band1ParamOfLoad_pos
      (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        (certStageOfStep n) M_dir n j d.1 (c.band1Band d))
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have hL1 := metzler_2D_doob_l1_bound rFn e M_m δFn hMmaxNN he0 hM0 k
    hr0 (fun j hj => hRateSum r j (lt_of_lt_of_le hj hkN)) (fun _ _ _ => le_rfl) hMBd
  have hSumRLe : (∑ j ∈ Finset.range k, ∑ d : PaperBand1DirIdx R0, rFn j d) ≤ R_tot :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN)
      (fun j _ _ => Finset.sum_nonneg fun d _ => by
        dsimp only [rFn]
        unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
        have hPos1 := band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          M_dir (certStageOfStep n j) d.1 (c.band1Band d)
        have hPos2 := betaTotOf_band1ParamOfLoad_pos
          (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            (certStageOfStep n) M_dir n j d.1 (c.band1Band d))
        have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        positivity)) (hRateTot r)
  have hDriftLe : (∑ j ∈ Finset.range k, ∑ σ : Band1StateSig R0, δFn j σ) ≤ E_drift :=
    hDriftGood r k hkN ω hkI hPos
  have hE_le : (∑ σ : Band1StateSig R0, |e k σ|) ≤ B_tot := by
    dsimp only [B_tot]; nlinarith
  set qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
  have hQSlPos : 0 < qSl := Real.exp_pos _
  have hScaleEq : (∑ σ : Band1StateSig R0,
      |((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩) A σ).card : ℝ) -
        ((A.card : ℝ) * band1SigProbStep M_dir n k c σ * qSl)|) =
      qSl * (∑ σ : Band1StateSig R0, |e k σ|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only [e]
    unfold normStateOpenCount
    rw [dif_pos hkN]
    conv_rhs => rw [← abs_of_pos hQSlPos, ← abs_mul]
    apply congrArg abs
    have hQ : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c = qSl := rfl
    rw [hQ, mul_sub, mul_div_cancel₀ _ hQSlPos.ne']
    ring
  have hStateLe : (∑ σ : Band1StateSig R0,
      |((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩) A σ).card : ℝ) -
        ((A.card : ℝ) * band1SigProbStep M_dir n k c σ * qSl)|) ≤ qSl * B_tot := by
    rw [hScaleEq]
    exact mul_le_mul_of_nonneg_left hE_le hQSlPos.le
  have hSumRef : (∑ σ : Band1StateSig R0, (A.card : ℝ) * band1SigProbStep M_dir n k c σ * qSl) =
      (A.card : ℝ) * concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c := by
    have hFactor : (∑ σ : Band1StateSig R0, (A.card : ℝ) * band1SigProbStep M_dir n k c σ * qSl) =
        ((A.card : ℝ) * qSl) * (∑ σ : Band1StateSig R0, band1SigProbStep M_dir n k c σ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hFactor]
    unfold band1SigProbStep concreteQHatGen
    rw [sum_band1SigProbStepGen_eq_prod]
    dsimp only [qSl]
    ring
  have hTotalLe : |(((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ A).card : ℝ) -
        ((A.card : ℝ) * concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c)| ≤ qSl * B_tot := by
    rw [← sum_stateLabeledOpenSet_card, ← hSumRef, ← Finset.sum_sub_distrib]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) hStateLe
  rcases hBad with hBad1 | hBad2
  · exact not_lt_of_ge hStateLe hBad1
  · exact not_lt_of_ge hTotalLe hBad2

/-- **TRUNCATED GLOBAL REFINED-CELL OPEN-SITE & `2^D`-STATE TRACKING TAIL (`I_glo`, ZERO `hCapGood`!)**:
    Direct specialization of `concretePaperSpecFull_truncated_subsetOpen_tracking_tail` to the
    refined cell sets `paperRefinedCellPts hn R0 M_dir (cellOf r)`, bounding BOTH
    `∑_σ | |V_k^{(σ)}(c)| - concreteStateQRef k c σ |` AND `| |V_k(c)| - concreteQRef k c |`
    using observable bad-step truncation and independent-coin Chernoff! -/
theorem concretePaperSpecFull_truncated_globalOpen_tracking_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι : Type*} [Fintype ι]
    (cellOf : ι → PaperRefinedCell R0)
    {B_geom a_virt a_thin θ_v θ_t B_raw qSl_min A_max p_bad V_max lam R_F R_tot E_drift : ℝ}
    (hθv : 0 ≤ θ_v) (hθt : 0 ≤ θ_t)
    (hBrawPos : 0 < B_raw) (hqSlPos : 0 < qSl_min) (hpBad0 : 0 ≤ p_bad)
    (hVpos : 0 < V_max) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (V_max + (2 * B_raw / qSl_min) * lam / 3)) ≤ lam ^ 2)
    (hBrawGe : ∀ r : ι, B_geom +
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) *
        (maxBand1LineInterCard (R0 := R0) (paperRefinedCellPts hn R0 M_dir (cellOf r)) : ℝ)) +
      (maxBand1LineInterCard (R0 := R0) (paperRefinedCellPts hn R0 M_dir (cellOf r)) : ℝ) * a_virt + a_thin ≤ B_raw)
    (hQSlLo : ∀ (r : ι), ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r))
    (hACard : ∀ r : ι, ((paperRefinedCellPts hn R0 M_dir (cellOf r)).card : ℝ) ≤ A_max)
    (hRateSum : ∀ r : ι, ∀ j < N,
      ∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n j d.1 ((cellOf r).band1Band d) ≤ 1)
    (hRateTot : ∀ r : ι,
      ∑ j ∈ Finset.range N, ∑ d : PaperBand1DirIdx R0,
        band1BlockTargetRate M_dir n j d.1 ((cellOf r).band1Band d) ≤ R_tot)
    (hGoodState : ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0) ∧
      (∀ r : ι, ∀ c ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c,
        (((st.openSet ∩ paperRefinedCellPts hn R0 M_dir (cellOf r)) ∩
          geometricBlocked st.placed w).card : ℝ) ≤ B_geom))
    (hChernoffLe : ∀ (r : ι), ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      Real.exp ((Real.exp θ_v - 1) *
          (∑ l ∈ band1LinesMeeting (R0 := R0) (paperRefinedCellPts hn R0 M_dir (cellOf r)),
            pVirtOfState spec j st l) - θ_v * a_virt) +
        Real.exp ((Real.exp θ_t - 1) *
          (∑ v ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir (cellOf r),
            pThinOfState spec j st v) - θ_t * a_thin) ≤ p_bad)
    (hQuadTrunc : ∀ (r : ι) (σ : Band1StateSig R0), ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          (1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r)) ^ 2 *
          μ.condExp ℱ j (fun ω' =>
            (goodPart (observableBadJump (paperRefinedCellPts hn R0 M_dir (cellOf r)) σ B_raw j)
              (rawStateOpenDiff (paperRefinedCellPts hn R0 M_dir (cellOf r)) σ j) ω') ^ 2) ω
        else 0) ≤ V_max)
    (hDriftGood : ∀ (r : ι), ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
            (initFullState n (PaperBand1LineIdx n R0)) N).prob ω →
      (∑ j ∈ Finset.range k, ∑ σ : Band1StateSig R0,
        let c := cellOf r
        let A := paperRefinedCellPts hn R0 M_dir c
        let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
        let e : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω -
          ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
        let M_m : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω
        |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) -
          (metzlerOp rC (e j) σ - e j σ)|) ≤ E_drift) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let I := prefixStop rStop
    let bias := (N : ℝ) * (A_max / qSl_min) * p_bad
    let M_max : ℝ := (Fintype.card (Band1StateSig R0) : ℝ) * (lam + bias)
    let B_tot : ℝ := (1 + 2 * R_tot) * M_max + E_drift
    μ.probOf (fun ω => ∃ r : ι, ∃ k : ℕ, ∃ hkN : k ≤ N, k ≤ I ω ∧
        let c := cellOf r
        let A := paperRefinedCellPts hn R0 M_dir c
        let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
        qSl * B_tot <
          ∑ σ : Band1StateSig R0,
            |((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩) A σ).card : ℝ) -
              concreteStateQRef hn R0 M_dir RB2 C0 uMax eta1 k c σ| ∨
        qSl * B_tot <
          |(((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ A).card : ℝ) -
            concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c|) ≤
      2 * (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
      (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) :=
  concretePaperSpecFull_truncated_subsetOpen_tracking_tail hn R0 M_dir RB2 C0 uMax eta1
    rStop cellOf (fun r => paperRefinedCellPts hn R0 M_dir (cellOf r))
    hθv hθt hBrawPos hqSlPos hpBad0 hVpos hLamPos hRatio
    hBrawGe hQSlLo hACard hRateSum hRateTot hGoodState hChernoffLe hQuadTrunc hDriftGood

end NoThreeInLine.Closure
