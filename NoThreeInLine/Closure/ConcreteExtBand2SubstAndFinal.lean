import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteExtBand2AndCones

/-!
# Concrete `I_ext` Frozen Band-2 Substantial-Cell Tracking & Full `I_ext` Discharge (`ConcreteExtBand2SubstAndFinal`)

Finishes the actual `I_ext` first-failure tail on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`
(ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **One-Sided Monotone Metzler Super-Solution Contraction (`metzler_2D_upper_doob_bound`)**:
   - Proves `∑ σ, e k σ ≤ (1 + 2 * ∑_{j < k} ∑_d r j d) * M_max + ∑_{j < k} ∑_σ δ j σ` under ONLY a
     one-sided upper drift bound `Δ(e - M) - (metzlerOp r e - e) ≤ δ` (`δ ≥ 0`).
2. **Band-2 / Band-1 Transversality (`band2Line_maxBand1Inter_le_one`, `card_band1LinesMeeting_subset_le`)**:
   - Proves that every Band-2 line `lineThroughPt d v` (`R0 < rInfVec d`) meets every Band-1 line
     in AT MOST ONE point (`maxBand1LineInterCard (L ∩ C) ≤ 1`), keeping `B_raw = O(n^{0.014 * certEps0})`!
3. **Band-2 Substantial-Cell Rule (`ruleExtBand2SubstOpen`) & Deterministic `ruleExtBand2LineBound` Discharge**:
   - Proves `not_ruleExtBand2Parts_implies_not_ruleExtBand2LineBound`:
     `¬ ruleGloMacroOpenTrack ∧ ¬ ruleExtBand2CornerGrazing ∧ ¬ ruleExtBand2SubstOpen → ¬ ruleExtBand2LineBound`
     directly via `ConcreteExtTail.concretePaperSpecFull_band2_realHitProb_le_of_openBound` at `Λ_L = 0`!
4. **Frozen Exponentially-Damped Band-2 Substantial-Cell Tracking Tail (`concretePaperSpecFull_band2SubstOpen_firstFailure_tail`)**:
   - Freezes `Ỹ_k(σ) = normStateOpenCount(k, σ) / (1 + h_bar)^k` at line closure `τ_L = firstFailure (2 ≤ |S ∩ L|)`
     with `h_bar = 3 * uMax / (R0 * n)` (`(1 + h_bar)^N < 1.01 < 1.1 = band2Riccati 0`);
   - Cancels the closure-step drift shift `((1 + h_bar) * ℙ(j+1 = τ_L | ℱ_j) - h_bar) * Ỹ_j ≤ 0`
     using `2.1 * uMax / (R0 * n)` from `¬ ruleExtBand2LineBound`;
   - Applies `centeredTruncation` + `stopped_freedman_firstFailure_bound` + `metzler_2D_upper_doob_bound`
     to obtain the stretched-exponential Freedman + Chernoff tail!
5. **Final Combined Actual `I_ext` Rule (`ruleExtActual`) & Complete First-Failure Tail**:
   - Unifies `ruleExtHighSlopeLineOpen`, `ruleExtFourCycle`, `ruleExtThreeStar`, `ruleExtBand2Hazard`,
     `ruleExtBand2LineBound`, `ruleExtBand2CornerGrazing`, `ruleExtBand2SubstOpen`, `ruleExtConeJump`,
     and optional `rExtCones`, proving `concretePaperSpecFull_extActual_firstFailure_tail`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-! ### 1. One-Sided Monotone Metzler Super-Solution Contraction -/

lemma metzlerOp_mono {D : Type*} [Fintype D] [DecidableEq D]
    (r : D → ℝ) (u v : (D → Bool) → ℝ)
    (hr0 : ∀ d : D, 0 ≤ r d) (hrSum : ∑ d : D, r d ≤ 1)
    (huv : ∀ σ : D → Bool, u σ ≤ v σ) (σ : D → Bool) :
    metzlerOp r u σ ≤ metzlerOp r v σ := by
  unfold metzlerOp
  have h1m : 0 ≤ 1 - ∑ d : D, r d := sub_nonneg.mpr hrSum
  refine add_le_add (mul_le_mul_of_nonneg_left (huv σ) h1m) (Finset.sum_le_sum fun d _ => ?_)
  split_ifs
  · exact mul_le_mul_of_nonneg_left (huv _) (hr0 d)
  · exact le_rfl

lemma metzlerOp_nonneg {D : Type*} [Fintype D] [DecidableEq D]
    (r : D → ℝ) (u : (D → Bool) → ℝ)
    (hr0 : ∀ d : D, 0 ≤ r d) (hrSum : ∑ d : D, r d ≤ 1)
    (hu0 : ∀ σ : D → Bool, 0 ≤ u σ) (σ : D → Bool) :
    0 ≤ metzlerOp r u σ := by
  unfold metzlerOp
  have h1m : 0 ≤ 1 - ∑ d : D, r d := sub_nonneg.mpr hrSum
  refine add_nonneg (mul_nonneg h1m (hu0 σ)) (Finset.sum_nonneg fun d _ => ?_)
  split_ifs
  · exact mul_nonneg (hr0 d) (hu0 _)
  · exact le_rfl

/-- **ONE-SIDED MONOTONE METZLER SUPER-SOLUTION BOUND (`metzler_2D_upper_doob_bound`)**:
    Twin of `metzler_2D_doob_l1_bound` requiring ONLY a one-sided drift upper bound
    `((e (j+1) σ - M (j+1) σ) - (e j σ - M j σ)) - (metzlerOp (r j) (e j) σ - e j σ) ≤ δ j σ`! -/
theorem metzler_2D_upper_doob_bound {D : Type*} [Fintype D] [DecidableEq D]
    (r : ℕ → D → ℝ) (e M δ : ℕ → (D → Bool) → ℝ) {M_max : ℝ} (_hMNN : 0 ≤ M_max)
    (he0 : ∀ σ, e 0 σ = 0) (hM0 : ∀ σ, M 0 σ = 0) :
    ∀ k : ℕ,
      (∀ j < k, ∀ d, 0 ≤ r j d) →
      (∀ j < k, ∑ d : D, r j d ≤ 1) →
      (∀ j < k, ∀ σ, 0 ≤ δ j σ) →
      (∀ j < k, ∀ σ,
        ((e (j + 1) σ - M (j + 1) σ) - (e j σ - M j σ)) -
          (metzlerOp (r j) (e j) σ - e j σ) ≤ δ j σ) →
      (∀ j ≤ k, (∑ σ : D → Bool, |M j σ|) ≤ M_max) →
      (∑ σ : D → Bool, e k σ) ≤
        (1 + 2 * ∑ j ∈ Finset.range k, ∑ d : D, r j d) * M_max +
        ∑ j ∈ Finset.range k, ∑ σ : D → Bool, δ j σ := by
  let u : ℕ → (D → Bool) → ℝ := fun j σ => e j σ - M j σ
  have hPos : ∀ k : ℕ,
      (∀ j < k, ∀ d, 0 ≤ r j d) →
      (∀ j < k, ∑ d : D, r j d ≤ 1) →
      (∀ j < k, ∀ σ, 0 ≤ δ j σ) →
      (∀ j < k, ∀ σ,
        (u (j + 1) σ - u j σ) - (metzlerOp (r j) (e j) σ - e j σ) ≤ δ j σ) →
      (∀ j ≤ k, (∑ σ : D → Bool, |M j σ|) ≤ M_max) →
      (∑ σ : D → Bool, max (u k σ) 0) ≤
        (2 * ∑ j ∈ Finset.range k, ∑ d : D, r j d) * M_max +
        ∑ j ∈ Finset.range k, ∑ σ : D → Bool, δ j σ := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ _ _
      simp [u, he0, hM0]
    | succ k ih =>
      intro hr0 hrSum hδ0 hStep hMBd
      have hPrev := ih
        (fun j hj => hr0 j (Nat.lt_succ_of_lt hj))
        (fun j hj => hrSum j (Nat.lt_succ_of_lt hj))
        (fun j hj => hδ0 j (Nat.lt_succ_of_lt hj))
        (fun j hj => hStep j (Nat.lt_succ_of_lt hj))
        (fun j hj => hMBd j (Nat.le_succ_of_le hj))
      have hEj : e k = fun τ => u k τ + M k τ := funext fun τ => by dsimp only [u]; ring
      have hUpos : (fun τ => max (u k τ) 0) = fun τ => max (u k τ) 0 := rfl
      have hStepMax : ∀ σ : D → Bool,
          max (u (k + 1) σ) 0 ≤
            metzlerOp (r k) (fun τ => max (u k τ) 0) σ +
            |metzlerOp (r k) (M k) σ - M k σ| + δ k σ := by
        intro σ
        have hMetAdd : metzlerOp (r k) (e k) σ = metzlerOp (r k) (u k) σ + metzlerOp (r k) (M k) σ := by
          rw [hEj]; exact metzlerOp_add (r k) (u k) (M k) σ
        have hUle : u (k + 1) σ ≤
            metzlerOp (r k) (u k) σ + (metzlerOp (r k) (M k) σ - M k σ) + δ k σ := by
          have hS := hStep k (Nat.lt_succ_self k) σ
          rw [hMetAdd] at hS; dsimp only [u] at hS ⊢; linarith
        have hMon : metzlerOp (r k) (u k) σ ≤ metzlerOp (r k) (fun τ => max (u k τ) 0) σ :=
          metzlerOp_mono (r k) (u k) (fun τ => max (u k τ) 0)
            (hr0 k (Nat.lt_succ_self k)) (hrSum k (Nat.lt_succ_self k)) (fun τ => le_max_left _ _) σ
        have hNN1 : 0 ≤ metzlerOp (r k) (fun τ => max (u k τ) 0) σ :=
          metzlerOp_nonneg (r k) (fun τ => max (u k τ) 0)
            (hr0 k (Nat.lt_succ_self k)) (hrSum k (Nat.lt_succ_self k)) (fun τ => le_max_right _ _) σ
        have hNN2 : 0 ≤ |metzlerOp (r k) (M k) σ - M k σ| := abs_nonneg _
        have hNN3 : 0 ≤ δ k σ := hδ0 k (Nat.lt_succ_self k) σ
        exact max_le (by linarith [le_abs_self (metzlerOp (r k) (M k) σ - M k σ)]) (by linarith)
      have hContract : (∑ σ : D → Bool, metzlerOp (r k) (fun τ => max (u k τ) 0) σ) ≤
          ∑ σ : D → Bool, max (u k σ) 0 := by
        have hL := metzlerOp_l1_contraction (r k) (fun τ => max (u k τ) 0)
          (hr0 k (Nat.lt_succ_self k)) (hrSum k (Nat.lt_succ_self k))
        have hEqL : (∑ σ : D → Bool, |metzlerOp (r k) (fun τ => max (u k τ) 0) σ|) =
            ∑ σ : D → Bool, metzlerOp (r k) (fun τ => max (u k τ) 0) σ :=
          Finset.sum_congr rfl fun σ _ => abs_of_nonneg (metzlerOp_nonneg (r k) _
            (hr0 k (Nat.lt_succ_self k)) (hrSum k (Nat.lt_succ_self k)) (fun τ => le_max_right _ _) σ)
        have hEqR : (∑ σ : D → Bool, |max (u k σ) 0|) = ∑ σ : D → Bool, max (u k σ) 0 :=
          Finset.sum_congr rfl fun σ _ => abs_of_nonneg (le_max_right _ _)
        linarith
      have hSubM : (∑ σ : D → Bool, |metzlerOp (r k) (M k) σ - M k σ|) ≤
          2 * (∑ d : D, r k d) * M_max := by
        calc _ ≤ 2 * (∑ d : D, r k d) * (∑ σ : D → Bool, |M k σ|) :=
              metzlerOp_sub_id_l1_le (r k) (M k) (hr0 k (Nat.lt_succ_self k))
          _ ≤ 2 * (∑ d : D, r k d) * M_max :=
              mul_le_mul_of_nonneg_left (hMBd k (Nat.le_succ k))
                (mul_nonneg (by norm_num) (Finset.sum_nonneg fun d _ => hr0 k (Nat.lt_succ_self k) d))
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc (∑ σ : D → Bool, max (u (k + 1) σ) 0)
          ≤ ∑ σ : D → Bool, (metzlerOp (r k) (fun τ => max (u k τ) 0) σ +
              |metzlerOp (r k) (M k) σ - M k σ| + δ k σ) := Finset.sum_le_sum fun σ _ => hStepMax σ
        _ = (∑ σ : D → Bool, metzlerOp (r k) (fun τ => max (u k τ) 0) σ) +
            (∑ σ : D → Bool, |metzlerOp (r k) (M k) σ - M k σ|) +
            (∑ σ : D → Bool, δ k σ) := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ _ := by linarith
  intro k hr0 hrSum hδ0 hStep hMBd
  have h1 := hPos k hr0 hrSum hδ0 hStep hMBd
  have h2 := hMBd k le_rfl
  calc (∑ σ : D → Bool, e k σ)
      = (∑ σ : D → Bool, u k σ) + (∑ σ : D → Bool, M k σ) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun σ _ => by dsimp only [u]; ring
    _ ≤ (∑ σ : D → Bool, max (u k σ) 0) + (∑ σ : D → Bool, |M k σ|) :=
        add_le_add (Finset.sum_le_sum fun σ _ => le_max_left _ _)
          (Finset.sum_le_sum fun σ _ => le_abs_self _)
    _ ≤ _ := by linarith

/-! ### 2. Band-2 / Band-1 Line Transversality & `band1LinesMeeting` Bound -/

/-- Any Band-2 line (`R0 < rInfVec d`, primitive `d`) intersects EVERY Band-1 line in at most 1 point! -/
theorem band2Line_maxBand1Inter_le_one {n R0 : ℕ} {d : ℤ × ℤ}
    (hdPrim : IsPrimitiveVec d) (hdGt : R0 < rInfVec d)
    (v : Fin n × Fin n) {A : Finset (Fin n × Fin n)} (hAL : A ⊆ lineThroughPt d v) :
    maxBand1LineInterCard (R0 := R0) A ≤ 1 := by
  unfold maxBand1LineInterCard
  refine Finset.sup_le fun l _ => ?_
  by_contra hGt1
  have h2 : 1 < (latticeLinePts l.dir l.toLatticeIntercept ∩ A).card := by omega
  rcases Finset.one_lt_card.mp h2 with ⟨p₁, hp₁, p₂, hp₂, hne⟩
  have h1L : l.dir.1 * (p₁.2 : ℤ) - l.dir.2 * (p₁.1 : ℤ) = l.toLatticeIntercept :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hp₁).1).2
  have h2L : l.dir.1 * (p₂.2 : ℤ) - l.dir.2 * (p₂.1 : ℤ) = l.toLatticeIntercept :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hp₂).1).2
  have h1B : d.1 * (p₁.2 : ℤ) - d.2 * (p₁.1 : ℤ) = d.1 * (v.2 : ℤ) - d.2 * (v.1 : ℤ) :=
    (Finset.mem_filter.mp (hAL (Finset.mem_inter.mp hp₁).2)).2
  have h2B : d.1 * (p₂.2 : ℤ) - d.2 * (p₂.1 : ℤ) = d.1 * (v.2 : ℤ) - d.2 * (v.1 : ℤ) :=
    (Finset.mem_filter.mp (hAL (Finset.mem_inter.mp hp₂).2)).2
  have hDetL : det2 l.dir ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) = 0 := by
    unfold det2; dsimp only; linarith
  have hDetB : det2 d ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) = 0 := by
    unfold det2; dsimp only; linarith
  have hDiffNe : (p₂.1 : ℤ) - (p₁.1 : ℤ) ≠ 0 ∨ (p₂.2 : ℤ) - (p₁.2 : ℤ) ≠ 0 := by
    by_contra h; push Not at h
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hId1 : ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * det2 l.dir d =
      d.1 * det2 l.dir ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) -
      l.dir.1 * det2 d ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) := by unfold det2; ring
  have hId2 : ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * det2 l.dir d =
      d.2 * det2 l.dir ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) -
      l.dir.2 * det2 d ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) := by unfold det2; ring
  rw [hDetL, hDetB] at hId1 hId2
  have hDetLD : det2 l.dir d = 0 := by
    rcases hDiffNe with hx | hy
    · have h0 : ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * det2 l.dir d = 0 := by linarith [hId1]
      exact (mul_eq_zero.mp h0).resolve_left hx
    · have h0 : ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * det2 l.dir d = 0 := by linarith [hId2]
      exact (mul_eq_zero.mp h0).resolve_left hy
  let dl : PaperBand1DirIdx R0 := ⟨l.dir, paperBand1Line_dir_mem l⟩
  have hEqR := rInfVec_eq_of_isPrimitiveVec_det2_zero (paperBand1Dir_isPrimitiveVec dl) hdPrim hDetLD
  have hLeR0 := paperBand1Dir_rInfVec_le dl
  omega

/-- Every Band-1 line meeting `A` is determined by a pair `(d, p) ∈ D_{≤ R0} × A`, so
    `|(band1LinesMeeting A)| ≤ D * |A|`. -/
theorem card_band1LinesMeeting_subset_le {n R0 : ℕ} (A : Finset (Fin n × Fin n)) :
    (band1LinesMeeting (R0 := R0) A).card ≤ Fintype.card (PaperBand1DirIdx R0) * A.card := by
  let img : Finset (PaperBand1LineIdx n R0) :=
    ((Finset.univ : Finset (PaperBand1DirIdx R0)) ×ˢ A).image fun dp => band1LineOfPtDir dp.1 dp.2
  have hSub : band1LinesMeeting (R0 := R0) A ⊆ img := by
    intro l hl
    rcases (Finset.mem_filter.mp hl).2 with ⟨p, hp⟩
    rcases Finset.mem_inter.mp hp with ⟨hpL, hpA⟩
    let d : PaperBand1DirIdx R0 := ⟨l.dir, paperBand1Line_dir_mem l⟩
    refine Finset.mem_image.mpr ⟨(d, p), Finset.mem_product.mpr ⟨Finset.mem_univ d, hpA⟩, ?_⟩
    have hpL2 : p ∈ latticeLinePts (band1LineOfPtDir d p).dir (band1LineOfPtDir d p).toLatticeIntercept :=
      mem_latticeLinePts_band1LineOfPtDir d p
    have hEq1 : d.1.1 * (p.2 : ℤ) - d.1.2 * (p.1 : ℤ) = l.toLatticeIntercept :=
      (Finset.mem_filter.mp hpL).2
    have hEq2 : d.1.1 * (p.2 : ℤ) - d.1.2 * (p.1 : ℤ) = (band1LineOfPtDir d p).toLatticeIntercept :=
      (Finset.mem_filter.mp hpL2).2
    have hLatEq : (band1LineOfPtDir d p).toLatticeIntercept = l.toLatticeIntercept := hEq2.symm.trans hEq1
    have hDirEq : (band1LineOfPtDir d p).dir = l.dir := rfl
    apply Subtype.ext
    apply Prod.ext
    · exact hDirEq
    · change (band1LineOfPtDir d p).paperIntercept = l.paperIntercept
      unfold PaperBand1LineIdx.toLatticeIntercept at hLatEq
      rw [hDirEq] at hLatEq
      by_cases h10 : l.dir = (1, 0)
      · simpa [h10] using hLatEq
      · simp only [h10, ↓reduceIte] at hLatEq; omega
  calc (band1LinesMeeting (R0 := R0) A).card
      ≤ img.card := Finset.card_le_card hSub
    _ ≤ ((Finset.univ : Finset (PaperBand1DirIdx R0)) ×ˢ A).card := Finset.card_image_le
    _ = Fintype.card (PaperBand1DirIdx R0) * A.card := by rw [Finset.card_product, Finset.card_univ]

/-! ### 3. Band-2 Substantial-Cell Rule (`ruleExtBand2SubstOpen`) & `ruleExtBand2LineBound` Discharge -/

/-- **Band-2 Substantial-Cell Open-Count Failure Rule (`ruleExtBand2SubstOpen`)**:
    Tracks EVERY live refined cell `c` on its inclusive live window `k ≤ exitTick c` and every
    Band-2 line `lineThroughPt d v` (`R0 < r ≤ RB2`) that is substantial in `c`:
    `|L ∩ V_k ∩ C| ≤ 1.02 * band2Riccati 0 * subsetQRef k c (L ∩ C)` (`= 1.122 * |L ∩ C| * qHat k c`)! -/
noncomputable def ruleExtBand2SubstOpen {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))) :=
  fun k pref =>
    let st := pref (Fin.last k.1)
    ∃ v : Fin n × Fin n, ∃ r ∈ Finset.Ioc R0 RB2, ∃ d ∈ canonPrimDirsOfHeight r,
      ∃ c ∈ paperRefinedCellFinset R0 M_dir,
        paperRefinedCellIsLive R0 c ∧ k.1 ≤ paperRefinedCellExitTick n R0 c ∧
        isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c ∧
        (102 / 100 : ℝ) * band2Riccati 0 *
          subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c
            (lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c) <
          ((lineThroughPt d v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ)

/-- **DETERMINISTIC DISCHARGE OF `ruleExtBand2LineBound`**:
    Whenever `¬ ruleGloMacroOpenTrack`, `¬ ruleExtBand2CornerGrazing`, and `¬ ruleExtBand2SubstOpen`
    hold at step `k` (with `uMax = 165000 = certScheduleBaseActual.uMax` and standard `n`-calibration),
    `¬ ruleExtBand2LineBound spec R0 RB2 ((21 / 10) * uMax)` holds deterministically via
    `ConcreteExtTail.concretePaperSpecFull_band2_realHitProb_le_of_openBound` at `Λ_L = 0`! -/
theorem not_ruleExtBand2Parts_implies_not_ruleExtBand2LineBound
    {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) (hR0 : 0 < R0)
    {C0 eta1 c_qCell c_qRef : ℝ}
    (hcCell : 0 < c_qCell) (hcRef : 0 < c_qRef)
    (hCalGraz :
      48 / ((1 - certGloCoreRelTol) * c_qCell) ≤ (n : ℝ) ^ ((9 / 100000 : ℝ) * certEps0) ∧
      16 * (extMomentOrder n : ℝ) / ((1 - certGloCoreRelTol) * c_qRef) ≤
        (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) ∧
      (2 * ((paperRefinedCellFinset R0 M_dir).card : ℝ)) * (RB2 : ℝ) *
        ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) ≤ 0.40)
    (hGeomAll : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ {d : ℤ × ℤ}, IsPrimitiveVec d → d ≠ (0, 0) → ∀ v : Fin n × Fin n,
        let hn : 0 < n := by omega
        let lamC : PaperRefinedCell R0 → ℝ := fun c =>
          (165000 : ℝ) * lambdaLine (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
            d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
        (∀ c ∈ unifiedStageActiveCells R0 M_dir (certStageOfStep n k), 0 ≤ lamC c) ∧
        (∑ c ∈ unifiedStageActiveCells R0 M_dir (certStageOfStep n k), lamC c ≤
          (165000 : ℝ) / (rInfVec d : ℝ)) ∧
        (∀ c ∈ unifiedStageActiveCells R0 M_dir (certStageOfStep n k),
          isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c →
          unifiedStagePCell R0 M_dir (certStageOfStep n k) c *
            (((lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) /
              ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) ≤ lamC c / (n : ℝ)))
    (hQCellAll : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1).A_cur k,
        c_qCell * ((n : ℝ) ^ 2) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1 k c ≤
          concreteQRef (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1 k c ∧
        c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1 k c)
    {k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)}
    {pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)}
    (hNotMacro : ¬ ruleGloMacroOpenTrack (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1 k pref)
    (hNotGrz : ¬ ruleExtBand2CornerGrazing (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1 k pref)
    (hNotSub : ¬ ruleExtBand2SubstOpen (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1 k pref) :
    ¬ ruleExtBand2LineBound
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1)
        R0 RB2 ((21 / 10 : ℝ) * 165000) k pref := by
  have hn : 0 < n := by omega
  rintro ⟨hkN, v, r, hr, d, hd, hGt⟩
  have hrPosNat : 0 < r := lt_trans hR0 (Finset.mem_Ioc.mp hr).1
  have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrPosNat
  have hdMemF := (Finset.mem_filter.mp hd).2
  have hrEq : rInfVec d = r := hdMemF.1
  have hdPrim : IsPrimitiveVec d := hdMemF.2.2
  have hdNe : d ≠ (0, 0) := by
    intro h0; have : rInfVec d = 0 := by rw [h0]; rfl
    omega
  rcases hGeomAll k.1 hkN hdPrim hdNe v with ⟨hLamNN, hLamSum, hSubstGeom⟩
  rw [hrEq] at hLamSum
  have hQRefPos : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 165000 eta1).A_cur k.1,
      0 < concreteQRef hn R0 M_dir RB2 C0 165000 eta1 k.1 c := fun c hc =>
    lt_of_lt_of_le (by positivity) (hQCellAll k.1 hkN c hc).2
  have hGlo : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 165000 eta1).A_cur k.1,
      (1 - certGloCoreRelTol) * concreteQRef hn R0 M_dir RB2 C0 165000 eta1 k.1 c ≤
        (((pref (Fin.last k.1)).openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
    intro c hc
    have hAbs : |(((pref (Fin.last k.1)).openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) -
        concreteQRef hn R0 M_dir RB2 C0 165000 eta1 k.1 c| ≤
        certGloCoreRelTol * concreteQRef hn R0 M_dir RB2 C0 165000 eta1 k.1 c := by
      by_contra hBad; push Not at hBad
      exact hNotMacro ⟨hkN, c, hc, hBad⟩
    linarith [(abs_le.mp hAbs).1]
  have hSubstOpen : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 165000 eta1).A_cur k.1,
      isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c →
      ((lineThroughPt d v ∩ ((pref (Fin.last k.1)).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) ≤
        1.02 * band2Riccati 0 * subsetQRef hn R0 M_dir RB2 C0 165000 eta1 k.1 c
          (lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c) := by
    intro c hc hS
    have hcP := paperRefinedCell_active_properties hkN hc
    by_contra hBad; push Not at hBad
    exact hNotSub ⟨v, r, hr, d, hd, c, hcP.1, hcP.2.2.1, hcP.2.2.2, hS, by norm_num at hBad ⊢; exact hBad⟩
  have hGraz : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 165000 eta1).A_cur k.1,
      ¬ isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c →
      (concretePaperSpecFull hn R0 M_dir RB2 C0 165000 eta1).pCell k.1 c *
        (((lineThroughPt d v ∩ ((pref (Fin.last k.1)).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) /
          (((pref (Fin.last k.1)).openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ)) ≤
        2 * 165000 * ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) / (n : ℝ) := by
    intro c hc hNS
    exact not_ruleExtBand2CornerGrazing_implies_hGraz hn3 R0 M_dir RB2 (by norm_num) hcCell hcRef
      (by unfold certGloCoreRelTol; norm_num) ⟨hCalGraz.1, hCalGraz.2.1⟩ hkN hNotGrz v hr hd hc hNS
      (hGlo c hc) (hQCellAll k.1 hkN c hc).1 (hQCellAll k.1 hkN c hc).2
  have hEpsSmall : (2 * (((concretePaperSpecFull hn R0 M_dir RB2 C0 165000 eta1).A_cur k.1).card : ℝ)) *
      (r : ℝ) * ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) ≤ 0.40 := by
    have hACard : (((concretePaperSpecFull hn R0 M_dir RB2 C0 165000 eta1).A_cur k.1).card : ℝ) ≤
        ((paperRefinedCellFinset R0 M_dir).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (fun c hc => (paperRefinedCell_active_properties hkN hc).1)
    have hrLeRB2 : (r : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr).2
    have hEpsNN : 0 ≤ (n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0) :=
      Real.rpow_nonneg (Nat.cast_nonneg n) _
    have h1 : (2 * (((concretePaperSpecFull hn R0 M_dir RB2 C0 165000 eta1).A_cur k.1).card : ℝ)) * (r : ℝ) ≤
        (2 * ((paperRefinedCellFinset R0 M_dir).card : ℝ)) * (RB2 : ℝ) :=
      mul_le_mul (by linarith) hrLeRB2 hrPos.le (by positivity)
    exact le_trans (mul_le_mul_of_nonneg_right h1 hEpsNN) hCalGraz.2.2
  have hTolNN : 0 ≤ certGloCoreRelTol := by
    unfold certGloCoreRelTol certEpsDir
    have hM := certMaxStageRate_pos
    exact le_min (by norm_num) (by positivity)
  have hTolLeSmall : certGloCoreRelTol ≤ 1 / 100000 := by
    refine le_trans (min_le_right _ _) ?_
    unfold certEpsDir
    have hM := certMaxStageRate_pos
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hTolRatio : (1.02 : ℝ) / (1 - certGloCoreRelTol) ≤ 1.03 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hLe := concretePaperSpecFull_band2_realHitProb_le_of_openBound hn R0 M_dir RB2 C0 165000 eta1
    k.1 (pref (Fin.last k.1)) (lineThroughPt d v)
    (fun c => isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c)
    (fun c => (165000 : ℝ) * lambdaLine (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
      d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)))
    (Λ_L := 0) (r_dir := (r : ℝ)) (eps := (n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0))
    (ε_glo := certGloCoreRelTol)
    hrPos (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    le_rfl (by norm_num) hTolNN hTolRatio (by linarith)
    hQRefPos hGlo hSubstOpen hSubstGeom hGraz hLamNN hLamSum hEpsSmall
  dsimp only at hLe
  have hEq21 : (21 / 10 : ℝ) * 165000 / ((r : ℝ) * (n : ℝ)) = 2.1 * 165000 / ((r : ℝ) * (n : ℝ)) := by ring
  linarith

/-! ### 4. Frozen Exponentially-Damped Band-2 Substantial-Cell Tracking Tail -/

/-- Line-closure prefix-adapted failure rule: fires iff `2 ≤ |(st.placed ∩ L).card|`. -/
def lineClosedRule {n N : ℕ} {L_idx : Type*} (L : Finset (Fin n × Fin n)) :
    FailureRule (FullProcessState n L_idx) N :=
  fun k pref => 2 ≤ ((pref (Fin.last k.1)).placed ∩ L).card

/-- Along every positive-probability trajectory, `placed` is monotone increasing in `k`. -/
lemma fullThreeBandKernel_placed_mono_of_prob_pos {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ N) :
    (ω ⟨j, Nat.lt_succ_of_le (le_trans hjk hk)⟩).placed ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed := by
  have hValid := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hPos).2.1
  induction k, hjk using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ m hjm ih =>
    have hmN : m < N := Nat.lt_of_succ_le hk
    have hPrev := ih hmN.le
    let mf : Fin N := ⟨m, hmN⟩
    have hStep := hValid mf
    have hSubStep : (ω mf.castSucc).placed ⊆ (ω mf.succ).placed := by
      by_cases hAb : (ω mf.castSucc).toProcessState.aborted = true
      · have hEq : (ω mf.succ).toProcessState = (ω mf.castSucc).toProcessState := by
          simpa [ValidStep, hAb] using hStep
        change (ω mf.castSucc).toProcessState.placed ⊆ (ω mf.succ).toProcessState.placed
        rw [hEq]
      · have hStep' : ((ω mf.succ).toProcessState.aborted = true ∧
            (ω mf.succ).toProcessState.placed = (ω mf.castSucc).toProcessState.placed ∧
            (ω mf.succ).toProcessState.openSet = (ω mf.castSucc).toProcessState.openSet) ∨
            ∃ w ∈ (ω mf.castSucc).toProcessState.openSet,
              (ω mf.succ).toProcessState.aborted = false ∧
              (ω mf.succ).toProcessState.placed = insert w (ω mf.castSucc).toProcessState.placed ∧
              (ω mf.succ).toProcessState.openSet ⊆
                (ω mf.castSucc).toProcessState.openSet \
                  geometricBlocked (ω mf.castSucc).toProcessState.placed w := by
          simpa [ValidStep, hAb] using hStep
        rcases hStep' with ⟨_, hEqPl, _⟩ | ⟨w, _, _, hEqPl, _⟩
        · change (ω mf.castSucc).toProcessState.placed ⊆ (ω mf.succ).toProcessState.placed
          rw [hEqPl]
        · intro x hx
          change x ∈ (ω mf.succ).toProcessState.placed
          rw [hEqPl]; exact Finset.mem_insert_of_mem hx
    exact Finset.Subset.trans hPrev hSubStep

/-- **POST-CLOSURE ZERO OPEN SITES ON A LATTICE LINE**:
    On any positive-probability path `ω`, once `prefixStop (lineClosedRule L) ω ≤ k` (`k ≤ N`) for
    `L = latticeLinePts d ξ` (`d ≠ 0`), EVERY point of `L` is geometrically blocked, so
    `L ∩ (ω k).openSet = ∅`! -/
lemma closed_latticeLine_inter_openSet_empty {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    {d : ℤ × ℤ} (hd : d ≠ (0, 0)) (ξ : ℤ)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω)
    {k : ℕ} (hkN : k ≤ N)
    (hCl : prefixStop (lineClosedRule (L_idx := L_idx) (N := N) (latticeLinePts d ξ)) ω ≤ k) :
    latticeLinePts d ξ ∩ (ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet = ∅ := by
  set L := latticeLinePts d ξ
  rcases (firstFailure_le_iff (fun j => lineClosedRule (L_idx := L_idx) (N := N) L j (pathPrefix ω j))
    ⟨k, Nat.lt_succ_of_le hkN⟩).mp hCl with ⟨j, hjkFin, h2⟩
  have hjk : j.1 ≤ k := Fin.le_iff_val_le_val.mp hjkFin
  have hPt : pathPrefix ω j (Fin.last j.1) = ω j := by unfold pathPrefix; congr 1
  unfold lineClosedRule at h2
  rw [hPt] at h2
  have hMono := fullThreeBandKernel_placed_mono_of_prob_pos spec ω hPos hjk hkN
  have hFinJ : (⟨j.1, Nat.lt_succ_of_le (le_trans hjk hkN)⟩ : Fin (N + 1)) = j := Fin.ext rfl
  rw [hFinJ] at hMono
  have h2k : 2 ≤ ((ω ⟨k, Nat.lt_succ_of_le hkN⟩).placed ∩ L).card :=
    le_trans h2 (Finset.card_le_card (Finset.inter_subset_inter_right hMono))
  rcases Finset.one_lt_card.mp (by omega : 1 < ((ω ⟨k, Nat.lt_succ_of_le hkN⟩).placed ∩ L).card) with
    ⟨p₁, hp₁, p₂, hp₂, hpNe⟩
  have hInvK := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hPos).2.2 k hkN
  ext u
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro huL huO
  have h1L : d.1 * (p₁.2 : ℤ) - d.2 * (p₁.1 : ℤ) = ξ := (Finset.mem_filter.mp (Finset.mem_inter.mp hp₁).2).2
  have h2L : d.1 * (p₂.2 : ℤ) - d.2 * (p₂.1 : ℤ) = ξ := (Finset.mem_filter.mp (Finset.mem_inter.mp hp₂).2).2
  have huEq : d.1 * (u.2 : ℤ) - d.2 * (u.1 : ℤ) = ξ := (Finset.mem_filter.mp huL).2
  have hCol : Collinear (Process.toZ p₁) (Process.toZ p₂) (Process.toZ u) := by
    have hNe : d.1 ≠ 0 ∨ d.2 ≠ 0 := by by_contra h; push Not at h; exact hd (Prod.ext h.1 h.2)
    unfold Collinear Process.toZ; dsimp only
    have hId1 : d.1 * (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((u.2 : ℤ) - (p₁.2 : ℤ)) -
        ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * ((u.1 : ℤ) - (p₁.1 : ℤ))) =
        ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * (d.1 * (u.2 : ℤ) - d.2 * (u.1 : ℤ) - (d.1 * (p₁.2 : ℤ) - d.2 * (p₁.1 : ℤ))) -
        ((u.1 : ℤ) - (p₁.1 : ℤ)) * (d.1 * (p₂.2 : ℤ) - d.2 * (p₂.1 : ℤ) - (d.1 * (p₁.2 : ℤ) - d.2 * (p₁.1 : ℤ))) := by ring
    have hId2 : d.2 * (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((u.2 : ℤ) - (p₁.2 : ℤ)) -
        ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * ((u.1 : ℤ) - (p₁.1 : ℤ))) =
        ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * (d.1 * (u.2 : ℤ) - d.2 * (u.1 : ℤ) - (d.1 * (p₁.2 : ℤ) - d.2 * (p₁.1 : ℤ))) -
        ((u.2 : ℤ) - (p₁.2 : ℤ)) * (d.1 * (p₂.2 : ℤ) - d.2 * (p₂.1 : ℤ) - (d.1 * (p₁.2 : ℤ) - d.2 * (p₁.1 : ℤ))) := by ring
    rw [h1L, h2L, huEq] at hId1 hId2
    rcases hNe with hd1 | hd2
    · have h0 : d.1 * (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((u.2 : ℤ) - (p₁.2 : ℤ)) -
          ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * ((u.1 : ℤ) - (p₁.1 : ℤ))) = 0 := by linarith [hId1]
      have := (mul_eq_zero.mp h0).resolve_left hd1; linarith
    · have h0 : d.2 * (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((u.2 : ℤ) - (p₁.2 : ℤ)) -
          ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * ((u.1 : ℤ) - (p₁.1 : ℤ))) = 0 := by linarith [hId2]
      have := (mul_eq_zero.mp h0).resolve_left hd2; linarith
  exact hInvK.2.2.1 u huO p₁ (Finset.mem_inter.mp hp₁).1 p₂ (Finset.mem_inter.mp hp₂).1 hpNe hCol

/-- Frozen exponentially-damped normalized `2^D`-state open count on `A ⊆ L ∩ C`:
    `Ỹ_0 = X_0`, `Ỹ_{j+1} = X_{j+1} / (1 + h_bar)^{j+1}` while `j + 1 < τ_L`, else `Ỹ_j`. -/
noncomputable def frozenRescaledOpen {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 h_bar : ℝ) (L : Finset (Fin n × Fin n))
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0) :
    ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ
  | 0, ω => normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ 0 ω
  | j + 1, ω =>
      if j + 1 < prefixStop (lineClosedRule (N := N) L) ω then
        normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω / ((1 + h_bar) ^ (j + 1))
      else
        frozenRescaledOpen hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω

lemma frozenRescaledOpen_eq_of_lt {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 h_bar : ℝ) (L : Finset (Fin n × Fin n))
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :
    ∀ k : ℕ, k < prefixStop (lineClosedRule (N := N) L) ω →
      frozenRescaledOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ k ω =
        normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ k ω / ((1 + h_bar) ^ k)
  | 0, _ => by simp [frozenRescaledOpen]
  | j + 1, hj => by unfold frozenRescaledOpen; rw [if_pos hj]

lemma frozenRescaledOpen_eq_of_not_lt {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 h_bar : ℝ) (L : Finset (Fin n × Fin n))
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) (j : ℕ)
    (hGe : ¬ j + 1 < prefixStop (lineClosedRule (N := N) L) ω) :
    frozenRescaledOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ (j + 1) ω =
      frozenRescaledOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω := by
  conv_lhs => unfold frozenRescaledOpen
  exact ite_eq_right_iff.mpr fun hLt => absurd hLt hGe

lemma frozenRescaledOpen_isMeasurable {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 h_bar : ℝ) (L : Finset (Fin n × Fin n))
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0) :
    ∀ k ≤ N, IsMeasurable (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) k
      (frozenRescaledOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ k)
  | 0, _ => fun ω₁ ω₂ hEq => by
      have h0 : ω₁ 0 = ω₂ 0 := agree_of_pathFiltration_eq (Nat.zero_le N) hEq 0 le_rfl
      simp [frozenRescaledOpen, normStateOpenCount]
      rw [h0]
  | j + 1, hj => fun ω₁ ω₂ hEq => by
      unfold frozenRescaledOpen
      have hStopIff : j + 1 < prefixStop (lineClosedRule (N := N) L) ω₁ ↔
          j + 1 < prefixStop (lineClosedRule (N := N) L) ω₂ := by
        have hLeIff : prefixStop (lineClosedRule (N := N) L) ω₁ ≤ j + 1 ↔
            prefixStop (lineClosedRule (N := N) L) ω₂ ≤ j + 1 :=
          decide_eq_decide.mp (prefixStop_le_isMeasurable hj _ ω₁ ω₂ hEq)
        omega
      by_cases h1 : j + 1 < prefixStop (lineClosedRule (N := N) L) ω₁
      · rw [if_pos h1, if_pos (hStopIff.mp h1)]
        have hAt := agree_of_pathFiltration_eq hj hEq ⟨j + 1, Nat.lt_succ_of_le hj⟩ le_rfl
        simp [normStateOpenCount, hj, hAt]
      · rw [if_neg h1, if_neg (fun h2 => h1 (hStopIff.mpr h2))]
        exact isMeasurable_mono (Nat.le_succ j)
          (frozenRescaledOpen_isMeasurable hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j (Nat.le_of_succ_le hj))
          ω₁ ω₂ hEq

/-- One-step increment `ΔỸ_j = Ỹ_{j+1} - Ỹ_j`. -/
noncomputable def frozenRescaledDiff {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 h_bar : ℝ) (L : Finset (Fin n × Fin n))
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (j : ℕ) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  frozenRescaledOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ (j + 1) ω -
  frozenRescaledOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω

/-- Path-observable bad-step predicate `B_norm < |ΔỸ_j|`. -/
def observableFrozenBad {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 h_bar : ℝ) (L : Finset (Fin n × Fin n))
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (B_norm : ℝ) (j : ℕ) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : Prop :=
  B_norm < |frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω|

/-- True Doob martingale `M_L(k) = ∑_{j < k} (ΔỸ_j - 𝔼[ΔỸ_j | ℱ_j])`. -/
noncomputable def frozenRescaledDoob {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 h_bar : ℝ) (L : Finset (Fin n × Fin n))
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (k : ℕ) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  ∑ j ∈ Finset.range k,
    (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω -
     μ.condExp ℱ j (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j) ω)

/-- Truncated centered Doob martingale for `ΔỸ_j`. -/
noncomputable def truncFrozenRescaledDoob {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 h_bar : ℝ) (L : Finset (Fin n × Fin n))
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (B_norm : ℝ) (k : ℕ) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  ∑ j ∈ Finset.range k,
    centeredTruncation μ ℱ j
      (observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j)
      (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j) ω

/-- Exact step-`j` conditional probability of `j + 1 = τ_L` on `{j < τ_L}` is `≤ realHitProb(..., L)`! -/
lemma condExp_lineClosure_le_realHitProb {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (L : Finset (Fin n × Fin n)) {j : ℕ} (hj : j < N)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur j, ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (hLt : j < prefixStop (lineClosedRule (L_idx := L_idx) (N := N) L) ω) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
    let ℱ := pathFiltration (FullProcessState n L_idx) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    μ.condExp ℱ j (fun ω' => if prefixStop (lineClosedRule (L_idx := L_idx) (N := N) L) ω' = j + 1 then (1 : ℝ) else 0) ω ≤
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c) L := by
  intro μ ℱ st
  by_cases hFib : μ.fiberProb ℱ j ω = 0
  · unfold FinProbSpace.condExp; rw [if_pos hFib]
    unfold realHitProb
    exact Finset.sum_nonneg fun c hc => by split_ifs; exact le_rfl; exact mul_nonneg (spec.hp0 j c hc) (by positivity)
  have hStepInd : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
      (if prefixStop (lineClosedRule (L_idx := L_idx) (N := N) L) ω' = j + 1 then (1 : ℝ) else 0) ≤
      (if 2 ≤ ((ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).placed ∩ L).card then (1 : ℝ) else 0) := by
    intro ω' _ _
    by_cases hEq : prefixStop (lineClosedRule (L_idx := L_idx) (N := N) L) ω' = j + 1
    · rw [if_pos hEq]
      have hFail : lineClosedRule (L_idx := L_idx) (N := N) L ⟨j + 1, Nat.succ_lt_succ hj⟩
          (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) := by
        rcases (firstFailure_le_iff (fun m => lineClosedRule (L_idx := L_idx) (N := N) L m (pathPrefix ω' m))
          ⟨j + 1, Nat.succ_lt_succ hj⟩).mp hEq.le with ⟨m, hmLe, hmFail⟩
        have hmEq : m.1 = j + 1 := by
          have hmGe : j + 1 ≤ m.1 := by
            by_contra hLtM; push Not at hLtM
            have hLeM : prefixStop (lineClosedRule (L_idx := L_idx) (N := N) L) ω' ≤ m.1 :=
              (firstFailure_le_iff (fun r => lineClosedRule (L_idx := L_idx) (N := N) L r (pathPrefix ω' r)) m).mpr
                ⟨m, le_rfl, hmFail⟩
            omega
          exact le_antisymm (Fin.le_iff_val_le_val.mp hmLe) hmGe
        have hmFin : m = ⟨j + 1, Nat.succ_lt_succ hj⟩ := Fin.ext hmEq
        exact hmFin ▸ hmFail
      have hPt : pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) =
          ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ := by unfold pathPrefix; congr 1
      unfold lineClosedRule at hFail; rw [hPt] at hFail
      rw [if_pos hFail]
    · rw [if_neg hEq]; split_ifs <;> norm_num
  have hLe1 : μ.condExp ℱ j (fun ω' => if prefixStop (lineClosedRule (L_idx := L_idx) (N := N) L) ω' = j + 1 then (1 : ℝ) else 0) ω ≤
      μ.condExp ℱ j (fun ω' => if 2 ≤ ((ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).placed ∩ L).card then (1 : ℝ) else 0) ω := by
    unfold FinProbSpace.condExp; rw [if_neg hFib, if_neg hFib]
    apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun ω' _ => by split_ifs; exact μ.prob_nonneg ω'; exact le_rfl)
    refine Finset.sum_le_sum fun ω' _ => ?_
    split_ifs with hH
    · by_cases hP : 0 < μ.prob ω'
      · exact mul_le_mul_of_nonneg_left (hStepInd ω' hH hP) hP.le
      · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω')
        simp [h0]
    · exact le_rfl
  refine le_trans hLe1 ?_
  rw [fullThreeBandKernel_oneStep_expect spec hj
    (fun τ => if 2 ≤ (τ.placed ∩ L).card then (1 : ℝ) else 0) ω hFib hNotAb hNonempty]
  dsimp only
  have hCardLe1 : (st.placed ∩ L).card ≤ 1 := by
    by_contra hGe2; push Not at hGe2
    have hLe : prefixStop (lineClosedRule (L_idx := L_idx) (N := N) L) ω ≤ j :=
      (firstFailure_le_iff (fun m => lineClosedRule (L_idx := L_idx) (N := N) L m (pathPrefix ω m))
        ⟨j, Nat.lt_succ_of_le hj.le⟩).mpr ⟨⟨j, Nat.lt_succ_of_le hj.le⟩, le_rfl, by
          unfold lineClosedRule
          have hPt : pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = st := by unfold pathPrefix; congr 1
          rw [hPt]; omega⟩
    omega
  unfold realHitProb
  refine Finset.sum_le_sum fun c hc => ?_
  have hcNe := hNonempty c hc
  rw [if_neg hcNe]
  have hPerW : ∀ w ∈ st.openSet ∩ spec.cellPts c,
      (∑ virtCoins : L_idx → Bool,
        bernWeight (pVirtOfState spec j st) virtCoins *
          ∑ thinCoins : (Fin n × Fin n) → Bool,
            bernWeight (pThinOfState spec j st) thinCoins *
              (if 2 ≤ ((stepFromCoins spec.linePts st w virtCoins thinCoins).placed ∩ L).card then (1 : ℝ) else 0)) ≤
      if w ∈ L then (1 : ℝ) else 0 := by
    intro w _
    have hPlEq : ∀ v t, (stepFromCoins spec.linePts st w v t).placed = insert w st.placed := fun _ _ => rfl
    simp_rw [hPlEq]
    by_cases hwL : w ∈ L
    · rw [if_pos hwL]
      calc _ ≤ ∑ virtCoins : L_idx → Bool,
                bernWeight (pVirtOfState spec j st) virtCoins *
                  ∑ thinCoins : (Fin n × Fin n) → Bool,
                    bernWeight (pThinOfState spec j st) thinCoins * (1 : ℝ) := by
            refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
                (bernWeight_nonneg (fun u => (pThinOfState_bounds spec j st u).1)
                  (fun u => (pThinOfState_bounds spec j st u).2) t))
              (bernWeight_nonneg (fun l => (pVirtOfState_bounds spec j st l).1)
                (fun l => (pVirtOfState_bounds spec j st l).2) v)
        _ = 1 := by
            have hT : ∑ tc : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec j st) tc = 1 :=
              sum_bernWeight (pThinOfState spec j st)
            have hV : ∑ vc : L_idx → Bool, bernWeight (pVirtOfState spec j st) vc = 1 :=
              sum_bernWeight (pVirtOfState spec j st)
            simp_rw [mul_one, hT, mul_one]; exact hV
    · rw [if_neg hwL]
      have hSame : insert w st.placed ∩ L = st.placed ∩ L := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxL⟩; exact absurd hxL hwL; exact ⟨hx, hxL⟩
        · rintro ⟨hx, hxL⟩; exact ⟨Or.inr hx, hxL⟩
      have hNot2 : ¬ (2 ≤ (insert w st.placed ∩ L).card) := by rw [hSame]; omega
      simp [hNot2]
  have hSumW : (∑ w ∈ st.openSet ∩ spec.cellPts c,
        ∑ virtCoins : L_idx → Bool,
          bernWeight (pVirtOfState spec j st) virtCoins *
            ∑ thinCoins : (Fin n × Fin n) → Bool,
              bernWeight (pThinOfState spec j st) thinCoins *
                (if 2 ≤ ((stepFromCoins spec.linePts st w virtCoins thinCoins).placed ∩ L).card then (1 : ℝ) else 0)) ≤
      ((L ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := by
    calc _ ≤ ∑ w ∈ st.openSet ∩ spec.cellPts c, (if w ∈ L then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hPerW
      _ = ((L ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1; congr 1; ext w; simp [and_comm]
  have hCardPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c).card : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcNe)
  calc spec.pCell j c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) * _)
      ≤ spec.pCell j c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ((L ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSumW (by positivity)) (spec.hp0 j c hc)
    _ = spec.pCell j c * (((L ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) /
          ((st.openSet ∩ spec.cellPts c).card : ℝ)) := by ring

/-- **ONE-STEP CONDITIONAL BAD-JUMP PROBABILITY FOR `observableFrozenBad`**:
    Delegates the coin-sum Chernoff directly to polymorphic
    `ConcreteBadStepTruncation.fullThreeBandKernel_oneStep_bad_of_large_coin_count`! -/
lemma condExp_observableFrozenBad_le {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 h_bar B_raw B_scale qSl_min a_virt a_thin θ_v θ_t : ℝ}
    (hhBar0 : 0 ≤ h_bar) (hBraw0 : 0 ≤ B_raw) (hBsc0 : 0 ≤ B_scale)
    (hqSlPos : 0 < qSl_min) (hθv : 0 ≤ θ_v) (hθt : 0 ≤ θ_t)
    {d : ℤ × ℤ} (_hdNe : d ≠ (0, 0)) (v : Fin n × Fin n)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (_hAL : A ⊆ lineThroughPt d v) (σ : Band1StateSig R0)
    {j : ℕ} (hj : j < N)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hQSlLo : qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c)
    (hScaleBd :
      |1 / (((1 + h_bar) ^ (j + 1)) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) -
       1 / (((1 + h_bar) ^ j) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c)| *
      ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) A σ).card : ℝ) ≤ B_scale)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hLt : j < prefixStop (lineClosedRule (N := N) (lineThroughPt d v)) ω)
    (hGeomPre : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
      ∀ w ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c',
        (w ∉ lineThroughPt d v ∨ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed ∩ lineThroughPt d v = ∅) →
        ((((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A) ∩
          geometricBlocked (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed w).card : ℝ) +
        ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) A : ℝ)) +
        (maxBand1LineInterCard (R0 := R0) A : ℝ) * a_virt + a_thin ≤ B_raw) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let B_norm : ℝ := B_raw / qSl_min + B_scale
    μ.condExp ℱ j (badIndicator (observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar
        (lineThroughPt d v) c A σ B_norm j)) ω ≤
      Real.exp ((Real.exp θ_v - 1) *
          (∑ l ∈ band1LinesMeeting (R0 := R0) A, pVirtOfState spec j st l) - θ_v * a_virt) +
      Real.exp ((Real.exp θ_t - 1) *
          (∑ u ∈ st.openSet ∩ A, pThinOfState spec j st u) - θ_t * a_thin) := by
  intro spec μ ℱ st B_norm
  by_cases hFib : μ.fiberProb ℱ j ω = 0
  · unfold FinProbSpace.condExp; rw [if_pos hFib]; positivity
  set L := lineThroughPt d v
  set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
  set q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
  have hq1Pos : 0 < q1 := Real.exp_pos _
  have hr1Ge1 : (1 : ℝ) ≤ (1 + h_bar) ^ (j + 1) := one_le_pow₀ (by linarith)
  let badState : FullProcessState n (PaperBand1LineIdx n R0) → Prop := fun τ =>
    ¬ (2 ≤ (τ.placed ∩ L).card) ∧
    B_raw < |((stateLabeledOpenSet τ A σ).card : ℝ) - ((stateLabeledOpenSet st A σ).card : ℝ)|
  have hImpState : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
      badIndicator (observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j) ω' ≤
      if badState (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then (1 : ℝ) else 0 := by
    intro ω' hH _
    unfold badIndicator observableFrozenBad
    by_cases hBad : B_norm < |frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω'|
    · rw [if_pos hBad]
      have hLt' : j < prefixStop (lineClosedRule (N := N) L) ω' := by
        have hIff : prefixStop (lineClosedRule (N := N) L) ω' ≤ j ↔
            prefixStop (lineClosedRule (N := N) L) ω ≤ j :=
          decide_eq_decide.mp (prefixStop_le_isMeasurable hj.le _ ω' ω hH)
        omega
      have hLt1' : j + 1 < prefixStop (lineClosedRule (N := N) L) ω' := by
        by_contra hGe
        have hZero : frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω' = 0 := by
          unfold frozenRescaledDiff
          rw [frozenRescaledOpen_eq_of_not_lt _ _ _ _ _ _ _ _ _ _ _ _ ω' j hGe, sub_self]
        rw [hZero, abs_zero] at hBad
        have : 0 ≤ B_norm := by dsimp only [B_norm]; positivity
        linarith
      have hNot2 : ¬ (2 ≤ ((ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).placed ∩ L).card) := by
        intro h2
        have hLe : prefixStop (lineClosedRule (N := N) L) ω' ≤ j + 1 :=
          (firstFailure_le_iff (fun m => lineClosedRule (N := N) L m (pathPrefix ω' m))
            ⟨j + 1, Nat.succ_lt_succ hj⟩).mpr ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, le_rfl, by
              unfold lineClosedRule
              have hPt : pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) =
                  ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ := by unfold pathPrefix; congr 1
              rwa [hPt]⟩
        omega
      have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st :=
        agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
      have hDiffEq : frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω' =
          (1 / (((1 + h_bar) ^ (j + 1)) * q1)) *
            (((stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ).card : ℝ) -
             ((stateLabeledOpenSet st A σ).card : ℝ)) +
          (1 / (((1 + h_bar) ^ (j + 1)) * q1) - 1 / (((1 + h_bar) ^ j) * q0)) *
            ((stateLabeledOpenSet st A σ).card : ℝ) := by
        unfold frozenRescaledDiff
        rw [frozenRescaledOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ _ ω' (j + 1) hLt1',
            frozenRescaledOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ _ ω' j hLt']
        unfold normStateOpenCount
        simp only [Nat.succ_le_of_lt hj, hj.le, ↓reduceDIte, hAtJ]
        change ((stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ).card : ℝ) / q1 / ((1 + h_bar) ^ (j + 1)) -
          ((stateLabeledOpenSet st A σ).card : ℝ) / q0 / ((1 + h_bar) ^ j) = _
        have hq0Pos : 0 < q0 := Real.exp_pos _
        have h1pPos : 0 < 1 + h_bar := by linarith
        field_simp [hq1Pos.ne', hq0Pos.ne', h1pPos.ne']; ring
      have hRawGt : B_raw < |((stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ).card : ℝ) -
            ((stateLabeledOpenSet st A σ).card : ℝ)| := by
        by_contra hRawLe; push Not at hRawLe
        rw [hDiffEq] at hBad
        have hTri := abs_add_le
          ((1 / (((1 + h_bar) ^ (j + 1)) * q1)) *
            (((stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ).card : ℝ) -
             ((stateLabeledOpenSet st A σ).card : ℝ)))
          ((1 / (((1 + h_bar) ^ (j + 1)) * q1) - 1 / (((1 + h_bar) ^ j) * q0)) *
            ((stateLabeledOpenSet st A σ).card : ℝ))
        have hAbsCard : |((stateLabeledOpenSet st A σ).card : ℝ)| = ((stateLabeledOpenSet st A σ).card : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg _)
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (((1 + h_bar) ^ (j + 1)) * q1)), hAbsCard] at hTri
        have hTerm1 : (1 / (((1 + h_bar) ^ (j + 1)) * q1)) *
            |((stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ).card : ℝ) -
             ((stateLabeledOpenSet st A σ).card : ℝ)| ≤ B_raw / qSl_min := by
          have hDenGe : qSl_min ≤ ((1 + h_bar) ^ (j + 1)) * q1 := by nlinarith only [hqSlPos, hQSlLo, hr1Ge1]
          calc _ ≤ (1 / (((1 + h_bar) ^ (j + 1)) * q1)) * B_raw :=
                mul_le_mul_of_nonneg_left hRawLe (by positivity)
            _ = B_raw / (((1 + h_bar) ^ (j + 1)) * q1) := by ring
            _ ≤ B_raw / qSl_min := div_le_div_of_nonneg_left hBraw0 hqSlPos hDenGe
        linarith only [hBad, hTri, hTerm1, hScaleBd]
      rw [if_pos (show badState (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) from ⟨hNot2, hRawGt⟩)]
    · rw [if_neg hBad]; split_ifs <;> norm_num
  have hLe1 : μ.condExp ℱ j (badIndicator (observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j)) ω ≤
      μ.condExp ℱ j (fun ω' => if badState (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then (1 : ℝ) else 0) ω := by
    unfold FinProbSpace.condExp; rw [if_neg hFib, if_neg hFib]
    apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun ω' _ => by split_ifs; exact μ.prob_nonneg ω'; exact le_rfl)
    refine Finset.sum_le_sum fun ω' _ => ?_
    split_ifs with hH
    · by_cases hP : 0 < μ.prob ω'
      · exact mul_le_mul_of_nonneg_left (hImpState ω' hH hP) hP.le
      · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω')
        simp [h0]
    · exact le_rfl
  refine le_trans hLe1 ?_
  have hDisjSt : Disjoint st.placed st.openSet := by
    have hExPos : ∃ ω₀, ℱ.hist j ω₀ = ℱ.hist j ω ∧ 0 < μ.prob ω₀ := by
      by_contra hAll; push Not at hAll
      apply hFib; unfold FinProbSpace.fiberProb
      refine Finset.sum_eq_zero fun ω₀ _ => ?_
      split_ifs with hH
      · exact le_antisymm (hAll ω₀ hH) (μ.prob_nonneg ω₀)
      · rfl
    rcases hExPos with ⟨ω₀, hH0, hP0⟩
    have hAt := agree_of_pathFiltration_eq hj.le hH0 ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
    have hInv := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω₀ hP0).2.2 j hj.le
    rw [hAt] at hInv; exact hInv.2.1.symm
  have hRes := fullThreeBandKernel_oneStep_bad_of_large_coin_count spec hj ω hFib hNotAb hNonempty
    badState (band1LinesMeeting (R0 := R0) A) (st.openSet ∩ A) hθv hθt a_virt a_thin (fun c' hc' w hw vc tc hB => by
      by_cases hNoClose : w ∉ L ∨ st.placed ∩ L = ∅
      · have hG := hGeomPre c' hc' w hw hNoClose
        have h4 : |((stateLabeledOpenSet (stepFromCoins spec.linePts st w vc tc) A σ).card : ℝ) -
              ((stateLabeledOpenSet st A σ).card : ℝ)| ≤
            ((((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) +
              ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) A : ℝ)) +
              (maxBand1LineInterCard (R0 := R0) A : ℝ) * bernHitCount (band1LinesMeeting (R0 := R0) A) vc +
              bernHitCount (st.openSet ∩ A) tc) :=
          stepFromCoins_stateLabeledOpenSet_card_diff_le st w vc tc A σ
        by_contra hNeither; push Not at hNeither
        have hMulLe : (maxBand1LineInterCard (R0 := R0) A : ℝ) * bernHitCount (band1LinesMeeting (R0 := R0) A) vc ≤
            (maxBand1LineInterCard (R0 := R0) A : ℝ) * a_virt :=
          mul_le_mul_of_nonneg_left hNeither.1.le (Nat.cast_nonneg _)
        linarith only [h4, hG, hB.2, hNeither.2, hMulLe]
      · exfalso; push Not at hNoClose
        rcases hNoClose.2 with ⟨p₀, hp₀⟩
        have hwNotPl : w ∉ st.placed := Finset.disjoint_right.mp hDisjSt (Finset.mem_inter.mp hw).1
        have hwp0 : w ≠ p₀ := fun h => hwNotPl (h ▸ (Finset.mem_inter.mp hp₀).1)
        have hPair : ({w, p₀} : Finset (Fin n × Fin n)) ⊆ (stepFromCoins spec.linePts st w vc tc).placed ∩ L := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxP
          · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hNoClose.1⟩
          · rw [Finset.mem_singleton.mp hxP]
            exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hp₀).1,
              (Finset.mem_inter.mp hp₀).2⟩
        have hC := Finset.card_le_card hPair
        rw [Finset.card_pair hwp0] at hC
        exact hB.1 hC)
  refine le_trans (le_of_eq ?_) hRes
  congr 1
  funext ω'
  by_cases h : badState (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) <;> simp [h]

/-- **EXACT ONE-STEP FROZEN-RESCALED CONDITIONAL DRIFT INEQUALITY (`frozenRescaled_oneStep_condExp_le`)**:
    On `{j < τ_L ω}`, whenever `(1 + h_bar) * realHitProb(..., L) ≤ h_bar`, the closure-step drift shift
    `((1 + h_bar) * ℙ(j+1 = τ_L | ℱ_j) - h_bar) * Ỹ_j` is `≤ 0`, proving:
    `𝔼[ΔỸ_j σ | ℱ_j] ω ≤ (1 / (1 + h_bar)^{j+1}) * 𝔼[X_{j+1} σ - X_j σ | ℱ_j] ω`! -/
lemma frozenRescaled_oneStep_condExp_le {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 h_bar : ℝ} (hhBar0 : 0 ≤ h_bar)
    {d : ℤ × ℤ} (hdNe : d ≠ (0, 0)) (v : Fin n × Fin n)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (hAL : A ⊆ lineThroughPt d v) (σ : Band1StateSig R0)
    {j : ℕ} (hj : j < N)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hLt : j < prefixStop (lineClosedRule (N := N) (lineThroughPt d v)) ω)
    (hHitLe : (1 + h_bar) * realHitProb
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j)
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell j)
        (fun c' => (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c')
        (lineThroughPt d v) ≤ h_bar) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    μ.condExp ℱ j (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar (lineThroughPt d v) c A σ j) ω ≤
      (1 / ((1 + h_bar) ^ (j + 1))) *
        μ.condExp ℱ j (fun ω' =>
          normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' -
          normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω') ω := by
  intro spec μ ℱ
  set L := lineThroughPt d v
  set r1 : ℝ := (1 + h_bar) ^ (j + 1)
  set r0 : ℝ := (1 + h_bar) ^ j
  have hr0Pos : 0 < r0 := pow_pos (by linarith) j
  have hr1Pos : 0 < r1 := pow_pos (by linarith) (j + 1)
  have h1pPos : 0 < 1 + h_bar := by linarith
  have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
    have hLe : μ.prob ω ≤ μ.fiberProb ℱ j ω := by
      unfold FinProbSpace.fiberProb
      have hT : μ.prob ω = if ℱ.hist j ω = ℱ.hist j ω then μ.prob ω else 0 := by simp
      rw [hT]
      exact Finset.single_le_sum (f := fun ω' => if ℱ.hist j ω' = ℱ.hist j ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
    linarith
  set yj : ℝ := frozenRescaledOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω
  have hyjEq : yj = normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω / r0 :=
    frozenRescaledOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ _ ω j hLt
  have hyjNN : 0 ≤ yj := by
    rw [hyjEq]; apply div_nonneg _ hr0Pos.le
    unfold normStateOpenCount; rw [dif_pos hj.le]
    exact div_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  -- Pointwise exact identity on every positive-probability path `ω'` in the `ℱ_j`-fiber of `ω`!
  have hFiberId : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
      frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω' =
      (1 / r1) * (normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' -
                  normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω') +
      (((1 + h_bar) * (if prefixStop (lineClosedRule (N := N) L) ω' = j + 1 then (1 : ℝ) else 0) -
        h_bar) / (1 + h_bar)) * yj := by
    intro ω' hH hP'
    have hLt' : j < prefixStop (lineClosedRule (N := N) L) ω' := by
      have hIff : prefixStop (lineClosedRule (N := N) L) ω' ≤ j ↔
          prefixStop (lineClosedRule (N := N) L) ω ≤ j :=
        decide_eq_decide.mp (prefixStop_le_isMeasurable hj.le _ ω' ω hH)
      omega
    have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = ω ⟨j, Nat.lt_succ_of_le hj.le⟩ :=
      agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
    have hXjEq : normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω' = r0 * yj := by
      rw [hyjEq, mul_div_cancel₀ _ hr0Pos.ne']
      unfold normStateOpenCount; simp only [hj.le, ↓reduceDIte, hAtJ]
    have hYjEq' : frozenRescaledOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω' = yj :=
      frozenRescaledOpen_isMeasurable hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j hj.le ω' ω hH
    have hr1Eq : r1 = (1 + h_bar) * r0 := by dsimp only [r1, r0]; ring
    by_cases hCl : prefixStop (lineClosedRule (N := N) L) ω' = j + 1
    · rw [if_pos hCl]
      have hLhs : frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω' = 0 := by
        unfold frozenRescaledDiff
        rw [frozenRescaledOpen_eq_of_not_lt _ _ _ _ _ _ _ _ _ _ _ _ ω' j (by omega), sub_self]
      -- On `τ_L ω' = j + 1`, `L ∩ (ω' (j+1)).openSet = ∅`, so `X_{j+1}(ω') = 0`!
      have hEmpty := closed_latticeLine_inter_openSet_empty spec hdNe _ ω' hP' (Nat.succ_le_of_lt hj) hCl.le
      have hX1Zero : normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' = 0 := by
        unfold normStateOpenCount; rw [dif_pos (Nat.succ_le_of_lt hj)]
        have hCard0 : (stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro u hu
          have huOA := (Finset.mem_filter.mp hu).1
          have huL : u ∈ L ∩ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet :=
            Finset.mem_inter.mpr ⟨hAL (Finset.mem_inter.mp huOA).2, (Finset.mem_inter.mp huOA).1⟩
          change u ∈ latticeLinePts d (d.1 * (v.2 : ℤ) - d.2 * (v.1 : ℤ)) ∩
            (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet at huL
          rw [hEmpty] at huL; exact Finset.notMem_empty u huL
        rw [hCard0, Nat.cast_zero, zero_div]
      rw [hLhs, hX1Zero, hXjEq, hr1Eq]
      field_simp [h1pPos.ne', hr0Pos.ne']; ring
    · rw [if_neg hCl]
      have hLt1' : j + 1 < prefixStop (lineClosedRule (N := N) L) ω' := by omega
      unfold frozenRescaledDiff
      rw [frozenRescaledOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ _ ω' (j + 1) hLt1', hYjEq', hXjEq, hr1Eq]
      field_simp [h1pPos.ne', hr0Pos.ne']; ring
  -- Take `condExp ℱ j` of `hFiberId`!
  have hCEEq : μ.condExp ℱ j
        (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j) ω =
      (1 / r1) * μ.condExp ℱ j (fun ω' =>
        normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' -
        normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω') ω +
      (((1 + h_bar) * μ.condExp ℱ j (fun ω' =>
        if prefixStop (lineClosedRule (N := N) L) ω' = j + 1 then (1 : ℝ) else 0) ω -
        h_bar) / (1 + h_bar)) * yj := by
    have hCongr : μ.condExp ℱ j
          (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j) ω =
        μ.condExp ℱ j (fun ω' =>
          (1 / r1) * (normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' -
                      normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω') +
          (yj * (if prefixStop (lineClosedRule (N := N) L) ω' = j + 1 then (1 : ℝ) else 0) +
           (-(h_bar / (1 + h_bar) * yj)))) ω := by
      unfold FinProbSpace.condExp; rw [if_neg hFib, if_neg hFib]
      congr 1; refine Finset.sum_congr rfl fun ω' _ => ?_
      split_ifs with hH
      · by_cases hP' : 0 < μ.prob ω'
        · rw [hFiberId ω' hH hP']; congr 1; field_simp [h1pPos.ne']; ring
        · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hP') (μ.prob_nonneg ω')
          simp [h0]
      · rfl
    rw [hCongr, μ.condExp_add ℱ j, μ.condExp_const_mul ℱ j, μ.condExp_add ℱ j,
        μ.condExp_const_mul ℱ j, μ.condExp_const ℱ j _ ω hFib]
    field_simp [h1pPos.ne']; ring
  rw [hCEEq]
  have hProbLe := condExp_lineClosure_le_realHitProb spec L hj ω hNotAb hNonempty hLt
  have hShiftNP : ((1 + h_bar) * μ.condExp ℱ j (fun ω' =>
      if prefixStop (lineClosedRule (N := N) L) ω' = j + 1 then (1 : ℝ) else 0) ω - h_bar) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hProbLe h1pPos.le
    linarith
  have hTermNP : (((1 + h_bar) * μ.condExp ℱ j (fun ω' =>
      if prefixStop (lineClosedRule (N := N) L) ω' = j + 1 then (1 : ℝ) else 0) ω - h_bar) /
      (1 + h_bar)) * yj ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hShiftNP h1pPos.le) hyjNN
  linarith

/-- Fiber-local version of `centeredTruncation_raw_bias_le`: only requires `|X x| ≤ M` on the
    `ℱ_j`-fiber of `ω` (since `condExp ℱ j` averages strictly over `{x | ℱ.hist j x = ℱ.hist j ω}`). -/
private lemma centeredTruncation_raw_bias_le_fiber {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (j : ℕ)
    (bad : Ω → Prop) (X : Ω → ℝ) (ω : Ω) (hGood : ¬ bad ω)
    {M : ℝ} (hBad : ∀ x, ℱ.hist j x = ℱ.hist j ω → bad x → |X x| ≤ M) :
    |centeredTruncation μ ℱ j bad X ω - (X ω - μ.condExp ℱ j X ω)| ≤
      M * μ.condExp ℱ j (badIndicator bad) ω := by
  rw [centeredTruncation_bias_eq_on_good μ ℱ j bad X ω hGood]
  by_cases hFib : μ.fiberProb ℱ j ω = 0
  · simp [FinProbSpace.condExp, hFib]
  · have hDen0 : 0 ≤ μ.fiberProb ℱ j ω :=
      Finset.sum_nonneg fun x _ => by split_ifs; exact μ.prob_nonneg x; exact le_rfl
    have hlo : (-M) * μ.condExp ℱ j (badIndicator bad) ω ≤ μ.condExp ℱ j (badPart bad X) ω := by
      rw [← μ.condExp_const_mul ℱ j (-M) (badIndicator bad) ω]
      unfold FinProbSpace.condExp; rw [if_neg hFib, if_neg hFib]
      apply div_le_div_of_nonneg_right _ hDen0
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hH
      · apply mul_le_mul_of_nonneg_left _ (μ.prob_nonneg x)
        by_cases hb : bad x
        · simpa [badIndicator, badPart, hb] using (abs_le.mp (hBad x hH hb)).1
        · simp [badIndicator, badPart, hb]
      · exact le_rfl
    have hhi : μ.condExp ℱ j (badPart bad X) ω ≤ M * μ.condExp ℱ j (badIndicator bad) ω := by
      rw [← μ.condExp_const_mul ℱ j M (badIndicator bad) ω]
      unfold FinProbSpace.condExp; rw [if_neg hFib, if_neg hFib]
      apply div_le_div_of_nonneg_right _ hDen0
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hH
      · apply mul_le_mul_of_nonneg_left _ (μ.prob_nonneg x)
        by_cases hb : bad x
        · simpa [badIndicator, badPart, hb] using (abs_le.mp (hBad x hH hb)).2
        · simp [badIndicator, badPart, hb]
      · exact le_rfl
    rw [neg_mul] at hlo
    exact abs_le.mpr ⟨hlo, hhi⟩

/-- **SINGLE-PAIR FROZEN BAND-2 SUBSTANTIAL-CELL TRACKING TAIL**:
    For any fixed Band-2 line `L = lineThroughPt d v` (`R0 < r ≤ RB2`) and fixed live substantial
    cell `c` (`A = L ∩ paperRefinedCellPts c`), proves the stretched-exponential Freedman + Chernoff
    upper tail directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`! -/
theorem concretePaperSpecFull_band2SubstOpen_single_tail
    {n R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (hR0 : 0 < R0) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 < uMax) (heta1 : 0 ≤ eta1)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDir : (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {r : ℕ} (hr : r ∈ Finset.Ioc R0 RB2) {d : ℤ × ℤ} (hd : d ∈ canonPrimDirsOfHeight r)
    (v : Fin n × Fin n) (c : PaperRefinedCell R0) (hcLive : paperRefinedCellIsLive R0 c)
    {B_geom M_v M_t L_ch B_raw B_scale qSl_min A_max B3_rate U_open V_max lam R_F E_drift : ℝ}
    (hBrawPos : 0 < B_raw) (hBsc0 : 0 ≤ B_scale) (hqSlPos : 0 < qSl_min)
    (hB30 : 0 ≤ B3_rate) (hU0 : 0 ≤ U_open) (hVpos : 0 < V_max) (hLamPos : 0 < lam)
    (hHbarSmall : (3 * uMax) / ((R0 : ℝ) * (n : ℝ)) ≤ 1 / 10 ∧
      ((1 + (3 * uMax) / ((R0 : ℝ) * (n : ℝ))) ^ (Nat.floor (certMass * (n : ℝ)))) ≤ 101 / 100)
    (hRatio : R_F * (2 * (V_max + (2 * (B_raw / qSl_min + B_scale)) * lam / 3)) ≤ lam ^ 2)
    (hBrawGe :
      B_geom +
        ((Fintype.card (PaperBand1DirIdx R0) : ℝ) *
          (maxBand1LineInterCard (R0 := R0) (lineThroughPt d v ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c) : ℝ)) +
        (maxBand1LineInterCard (R0 := R0) (lineThroughPt d v ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c) : ℝ) *
          (2 * M_v + L_ch) + (2 * M_t + L_ch) ≤ B_raw)
    (hQSlLo : ∀ j < Nat.floor (certMass * (n : ℝ)), j + 1 ≤ paperRefinedCellExitTick n R0 c →
      qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (j + 1) c)
    (hACard : ((lineThroughPt d v ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c).card : ℝ) ≤ A_max)
    (hMv : ((band1LinesMeeting (R0 := R0) (lineThroughPt d v ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c)).card : ℝ) *
        (certBand1RateConst / (n : ℝ)) ≤ M_v)
    (hVarBudget :
      let N := Nat.floor (certMass * (n : ℝ))
      let stepRate : ℝ :=
        (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) +
        (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
      (N : ℝ) * ((B_raw / qSl_min + B_scale) * (U_open * stepRate + B_scale)) ≤ V_max)
    (hGoodState : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      j ≤ paperRefinedCellExitTick n R0 c →
      ∀ ω, j < prefixStop rStop ω →
        let hn : 0 < n := by omega
        let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
        let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
        let L := lineThroughPt d v
        let A := L ∩ paperRefinedCellPts hn R0 M_dir c
        let h_bar : ℝ := (3 * uMax) / ((R0 : ℝ) * (n : ℝ))
        st.aborted = false ∧
        (∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0) ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') L ≤
          ((21 / 10 : ℝ) * uMax) / ((r : ℝ) * (n : ℝ)) ∧
        (∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
          (w ∉ L ∨ st.placed ∩ L = ∅) →
          (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤ B_geom) ∧
        (((st.openSet ∩ A).card : ℝ) *
          ((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) ≤ M_t) ∧
        (((st.openSet ∩ A).card : ℝ) ≤
          U_open * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) ∧
        (∀ σ : Band1StateSig R0,
          |1 / (((1 + h_bar) ^ (j + 1)) *
                concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) -
           1 / (((1 + h_bar) ^ j) *
                concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c)| *
          ((stateLabeledOpenSet st A σ).card : ℝ) ≤ B_scale) ∧
        (∀ u ∈ st.openSet ∩ A,
          band2DelProb spec j st u ≤ spec.hLowMax j ∧
          (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
          band3DelProb spec j st u ≤ B3_rate) ∧
        (∀ l : PaperBand1LineIdx n R0, (st.lineState l).1 < 2 →
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
            spec.targetRate j l ∧
          spec.targetRate j l ≤ 1 ∧
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1))
    -- Cumulative one-sided drift bound on `{k ≤ min(I, exitTick c, τ_L - 1)}`:
    (hDriftUpper : ∀ (k : ℕ) (hkN : k ≤ Nat.floor (certMass * (n : ℝ))),
      k ≤ paperRefinedCellExitTick n R0 c →
      ∀ ω, k ≤ prefixStop rStop ω →
        k < prefixStop (lineClosedRule (N := Nat.floor (certMass * (n : ℝ))) (lineThroughPt d v)) ω →
        0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
              (initFullState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω →
        let hn : 0 < n := by omega
        let N := Nat.floor (certMass * (n : ℝ))
        let h_bar : ℝ := (3 * uMax) / ((R0 : ℝ) * (n : ℝ))
        let A := lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c
        let rC : ℕ → PaperBand1DirIdx R0 → ℝ := fun j d' => band1BlockTargetRate M_dir n j d'.1 (c.band1Band d')
        let e : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          frozenRescaledOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar (lineThroughPt d v) c A τ m ω -
          ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
        let M_m : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          frozenRescaledDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar (lineThroughPt d v) c A τ m ω
        (∑ j ∈ Finset.range k, ∑ σ : Band1StateSig R0,
          max (((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rC j) (e j) σ - e j σ)) 0) ≤ E_drift)
    -- Target barrier absorption: `1.01 * (|A| * qHat + qSl * B_tot) ≤ 1.02 * band2Riccati 0 * |A| * qHat`!
    (hBarrierAbsorb : ∀ (k : ℕ), k ≤ Nat.floor (certMass * (n : ℝ)) →
      k ≤ paperRefinedCellExitTick n R0 c →
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let p_bad : ℝ := 2 * Real.exp (-L_ch)
      let R_tot : ℝ := certMass * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst
      let bias : ℝ := (N : ℝ) * (A_max / qSl_min + B_scale) * p_bad
      let M_max : ℝ := (Fintype.card (Band1StateSig R0) : ℝ) * (lam + bias)
      let B_tot : ℝ := (1 + 2 * R_tot) * M_max + E_drift
      let A := lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c
      (101 / 100 : ℝ) * (subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c A +
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c * B_tot) ≤
      (102 / 100 : ℝ) * band2Riccati 0 * subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c A) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let p_bad : ℝ := 2 * Real.exp (-L_ch)
    μ.probOf (fun ω => ∃ k : ℕ, ∃ hkN : k ≤ N,
        k ≤ paperRefinedCellExitTick n R0 c ∧ k ≤ prefixStop rStop ω ∧
        (102 / 100 : ℝ) * band2Riccati 0 *
          subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c (lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c) <
          ((lineThroughPt d v ∩ ((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩
            paperRefinedCellPts hn R0 M_dir c)).card : ℝ)) ≤
      2 * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
      (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) := by
  intro hn N spec μ p_bad
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  set L := lineThroughPt d v
  set A := L ∩ paperRefinedCellPts hn R0 M_dir c
  set h_bar : ℝ := (3 * uMax) / ((R0 : ℝ) * (n : ℝ))
  have hhBar0 : 0 ≤ h_bar := by dsimp only [h_bar]; positivity
  set B_norm : ℝ := B_raw / qSl_min + B_scale
  have hBnormPos : 0 < B_norm := by dsimp only [B_norm]; positivity
  have hdNe : d ≠ (0, 0) := by
    have hdMemF := (Finset.mem_filter.mp hd).2
    have hrPos : 0 < r := lt_trans hR0 (Finset.mem_Ioc.mp hr).1
    intro h0; have : rInfVec d = 0 := by rw [h0]; rfl
    linarith [hdMemF.1]
  -- Combined stopping time `I_comb = prefixStop (orFailureRule (ruleOrCut rStop T_c) (lineClosedRule L))`!
  let T_c := paperRefinedCellExitTick n R0 c
  let rComb : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
    orFailureRule (ruleOrCut rStop T_c) (lineClosedRule (N := N) L)
  let I_comb := prefixStop rComb
  have hIAdapt : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (j < I_comb ω)) := fun j hj ω₁ ω₂ hEq => by
    have hIff : I_comb ω₁ ≤ j ↔ I_comb ω₂ ≤ j := decide_eq_decide.mp (prefixStop_le_isMeasurable hj.le rComb ω₁ ω₂ hEq)
    exact decide_eq_decide.mpr (by omega)
  have hIcomb_lt_iff : ∀ (j : ℕ) (hj : j ≤ N) ω,
      j < I_comb ω ↔ j < prefixStop rStop ω ∧ j < T_c ∧
        j < prefixStop (lineClosedRule (N := N) L) ω := fun j hj ω => by
    dsimp only [I_comb, rComb]
    rw [prefixStop_orFailureRule, lt_min_iff, lt_prefixStop_ruleOrCut_iff rStop T_c ω hj, and_assoc]
  -- Step 1: Conditional bad-step probability `≤ p_bad` on `j < I_comb ω`!
  have hCondBad : ∀ (σ : Band1StateSig R0), ∀ j < N, ∀ ω, j < I_comb ω →
      μ.condExp ℱ j (badIndicator (observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j)) ω ≤ p_bad := by
    intro σ j hj ω hjI
    have hBoth := (hIcomb_lt_iff j hj.le ω).mp hjI
    rcases hGoodState j hj hBoth.2.1.le ω hBoth.1 with ⟨hNA, hNE, _, hGeom, hMt, _, hSc, _, _⟩
    have hBase := condExp_observableFrozenBad_le hn R0 M_dir RB2 hhBar0 hBrawPos.le hBsc0 hqSlPos
      (a_virt := 2 * M_v + L_ch) (a_thin := 2 * M_t + L_ch)
      zero_le_one zero_le_one hdNe v c A Finset.inter_subset_left σ hj ω
      (hQSlLo j hj (Nat.succ_le_of_lt hBoth.2.1)) (hSc σ) hNA hNE hBoth.2.2
      (fun c' hc' w hw hNoC => le_trans (by
        have hG := hGeom c' hc' w hw hNoC; linarith only [hG]) hBrawGe)
    have hCh := concretePaperSpecFull_chernoff_le_of_dirCap (RB2 := RB2) (L := L_ch)
      hn3 hM hDiv80k hC0 huMax.le heta1
      hDirCap hMSize hnSize hj.le (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) A hMv hMt
    exact le_trans hBase hCh
  -- Step 2: Two-sided Freedman tail for `truncFrozenRescaledDoob`!
  let Mt : Band1StateSig R0 → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun σ k ω => truncFrozenRescaledDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm k ω
  let MtNeg : Band1StateSig R0 → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun σ k ω => -Mt σ k ω
  have hMtZero : ∀ σ ω, Mt σ 0 ω = 0 := fun _ _ => by simp [Mt, truncFrozenRescaledDoob]
  have hMtStep : ∀ σ j ω, Mt σ (j + 1) ω - Mt σ j ω =
      centeredTruncation μ ℱ j (observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j)
        (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j) ω := fun σ j ω => by
    dsimp only [Mt]; unfold truncFrozenRescaledDoob; rw [Finset.sum_range_succ]; ring
  have hMtMeas : ∀ σ k, k ≤ N → IsMeasurable ℱ k (Mt σ k) := by
    intro σ k hk ω₁ ω₂ hEq
    dsimp only [Mt]; unfold truncFrozenRescaledDoob
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjLt : j < k := Finset.mem_range.mp hj
    have hDiffEq : frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω₁ =
        frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω₂ := by
      unfold frozenRescaledDiff
      rw [isMeasurable_mono hjLt (frozenRescaledOpen_isMeasurable hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ (j + 1) (le_trans hjLt hk)) ω₁ ω₂ hEq,
          isMeasurable_mono hjLt.le (frozenRescaledOpen_isMeasurable hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j (le_trans hjLt.le hk)) ω₁ ω₂ hEq]
    have hCondEq := isMeasurable_mono hjLt.le (FinProbSpace.condExp_isMeasurable μ ℱ j
      (goodPart (observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j)
        (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j))) ω₁ ω₂ hEq
    unfold centeredTruncation
    rw [hCondEq]
    unfold goodPart observableFrozenBad
    rw [hDiffEq]
  have hCapMt : ∀ σ, ∀ j < N, ∀ ω, j < I_comb ω → |Mt σ (j + 1) ω - Mt σ j ω| ≤ 2 * B_norm := fun σ j _ ω _ => by
    rw [hMtStep σ j ω]
    exact centeredTruncation_cap μ ℱ j _ _ ω hBnormPos.le (fun x hx => not_lt.mp hx)
  -- Sharp variance bound via `goodPart(ΔỸ)² ≤ B_norm * |ΔỸ|` + `fullThreeBandKernel_oneStep_abs_stateOpenDiff_expect_le`!
  have hQuadMt : ∀ σ, ∀ k ≤ N, ∀ ω, k ≤ I_comb ω →
      (∑ j ∈ Finset.range k,
        if j < I_comb ω then μ.condExp ℱ j (fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2) ω else 0) ≤ V_max := by
    intro σ k hkN ω hkI
    let stepRate : ℝ :=
      (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) +
      (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
    have hStepRateNN : 0 ≤ stepRate := by
      dsimp only [stepRate]
      have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      have h1 := certBand1RateConst_pos.le
      unfold certAlphaDiscDerivMax; positivity
    have hPerJ : ∀ j ∈ Finset.range k,
        (if j < I_comb ω then μ.condExp ℱ j (fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2) ω else 0) ≤
        B_norm * (U_open * stepRate + B_scale) := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hjN : j < N := lt_of_lt_of_le hjk hkN
      have hjI : j < I_comb ω := lt_of_lt_of_le hjk hkI
      rw [if_pos hjI]
      have hBoth := (hIcomb_lt_iff j hjN.le ω).mp hjI
      rcases hGoodState j hjN hBoth.2.1.le ω hBoth.1 with ⟨hNA, hNE, _, _, _, hOpenU, hSc, hSite, hSl⟩
      have hVar1 : μ.condExp ℱ j (fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2) ω ≤
          μ.condExp ℱ j (fun ω' => goodPart
            (observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j)
            (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j) ω' ^ 2) ω := by
        have hEqFn : (fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2) =
            (fun ω' => centeredTruncation μ ℱ j _ _ ω' ^ 2) := funext fun ω' => by rw [hMtStep σ j ω']
        rw [hEqFn]; exact centeredTruncation_variance_le μ ℱ j _ _ ω
      let q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
      have hq1Pos : 0 < q1 := Real.exp_pos _
      -- On the fiber of `ω` at time `j`, `goodPart² ≤ B_norm * ((1 / q1) * |rawStateOpenDiff| + B_scale)`!
      have hPtSq : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
          goodPart (observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j)
            (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j) ω' ^ 2 ≤
          B_norm * ((1 / q1) * |rawStateOpenDiff A σ j ω'| + B_scale) := by
        intro ω' hH _
        have hGoodSq : goodPart (observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j)
            (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j) ω' ^ 2 ≤
            B_norm * |frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω'| := by
          unfold goodPart observableFrozenBad
          by_cases hB : B_norm < |frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω'|
          · rw [if_pos hB, zero_pow (by norm_num)]; exact mul_nonneg hBnormPos.le (abs_nonneg _)
          · rw [if_neg hB, ← sq_abs]
            push Not at hB
            have hAbsNN : 0 ≤ |frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω'| := abs_nonneg _
            nlinarith only [hB, hAbsNN]
        refine le_trans hGoodSq (mul_le_mul_of_nonneg_left ?_ hBnormPos.le)
        have hLt' : j < prefixStop (lineClosedRule (N := N) L) ω' := by
          have hIff : prefixStop (lineClosedRule (N := N) L) ω' ≤ j ↔
              prefixStop (lineClosedRule (N := N) L) ω ≤ j :=
            decide_eq_decide.mp (prefixStop_le_isMeasurable hjN.le _ ω' ω hH)
          omega
        by_cases hLt1' : j + 1 < prefixStop (lineClosedRule (N := N) L) ω'
        · have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hjN.le⟩ = ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ :=
            agree_of_pathFiltration_eq hjN.le hH ⟨j, Nat.lt_succ_of_le hjN.le⟩ le_rfl
          have hDiffEq : frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω' =
              (1 / (((1 + h_bar) ^ (j + 1)) * q1)) * rawStateOpenDiff A σ j ω' +
              (1 / (((1 + h_bar) ^ (j + 1)) * q1) -
               1 / (((1 + h_bar) ^ j) *
                 concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                   certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c)) *
              ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A σ).card : ℝ) := by
            unfold frozenRescaledDiff
            rw [frozenRescaledOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ _ ω' (j + 1) hLt1',
                frozenRescaledOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ _ ω' j hLt']
            unfold normStateOpenCount rawStateOpenDiff
            simp only [hjN, Nat.succ_le_of_lt hjN, hjN.le, ↓reduceDIte, hAtJ]
            change ((stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩) A σ).card : ℝ) / q1 / ((1 + h_bar) ^ (j + 1)) -
              ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A σ).card : ℝ) / _ / ((1 + h_bar) ^ j) = _
            have hq0Pos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c := Real.exp_pos _
            have h1pPos : 0 < 1 + h_bar := by linarith only [hhBar0]
            field_simp [hq1Pos.ne', hq0Pos.ne', h1pPos.ne']
            ring
          rw [hDiffEq]
          refine le_trans (abs_add_le _ _) ?_
          have hAbsCard : |((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A σ).card : ℝ)| =
              ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A σ).card : ℝ) :=
            abs_of_nonneg (Nat.cast_nonneg _)
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (((1 + h_bar) ^ (j + 1)) * q1)), hAbsCard]
          have hr1Ge1 : (1 : ℝ) ≤ (1 + h_bar) ^ (j + 1) := one_le_pow₀ (by linarith only [hhBar0])
          have hInvLe : 1 / (((1 + h_bar) ^ (j + 1)) * q1) ≤ 1 / q1 :=
            div_le_div_of_nonneg_left zero_le_one hq1Pos (by nlinarith only [hq1Pos, hr1Ge1])
          have hMul1 := mul_le_mul_of_nonneg_right hInvLe (abs_nonneg (rawStateOpenDiff A σ j ω'))
          have hSc' : |1 / (((1 + h_bar) ^ (j + 1)) * q1) -
              1 / (((1 + h_bar) ^ j) *
                concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c)| *
              ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A σ).card : ℝ) ≤ B_scale := hSc σ
          linarith only [hMul1, hSc']
        · have hZ : frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω' = 0 := by
            unfold frozenRescaledDiff
            rw [frozenRescaledOpen_eq_of_not_lt _ _ _ _ _ _ _ _ _ _ _ _ ω' j hLt1', sub_self]
          rw [hZ, abs_zero]; positivity
      by_cases hFib : μ.fiberProb ℱ j ω = 0
      · have h0 : μ.condExp ℱ j (fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2) ω = 0 := by
          unfold FinProbSpace.condExp; rw [if_pos hFib]
        rw [h0]; positivity
      have hCE1 : μ.condExp ℱ j (fun ω' => goodPart
            (observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j)
            (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j) ω' ^ 2) ω ≤
          B_norm * ((1 / q1) * μ.condExp ℱ j (fun ω' => |rawStateOpenDiff A σ j ω'|) ω + B_scale) := by
        have hMonoF : μ.condExp ℱ j (fun ω' => goodPart
              (observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j)
              (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j) ω' ^ 2) ω ≤
            μ.condExp ℱ j (fun ω' => B_norm * ((1 / q1) * |rawStateOpenDiff A σ j ω'| + B_scale)) ω := by
          unfold FinProbSpace.condExp; rw [if_neg hFib, if_neg hFib]
          apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun ω' _ => by split_ifs; exact μ.prob_nonneg ω'; exact le_rfl)
          refine Finset.sum_le_sum fun ω' _ => ?_
          split_ifs with hH
          · by_cases hP' : 0 < μ.prob ω'
            · exact mul_le_mul_of_nonneg_left (hPtSq ω' hH hP') hP'.le
            · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hP') (μ.prob_nonneg ω')
              simp [h0]
          · exact le_rfl
        rw [μ.condExp_const_mul ℱ j, μ.condExp_add ℱ j, μ.condExp_const_mul ℱ j,
            μ.condExp_const ℱ j B_scale ω hFib] at hMonoF
        exact hMonoF
      have hAbsExp := fullThreeBandKernel_oneStep_abs_stateOpenDiff_expect_le hn R0 M_dir RB2 C0 uMax eta1
        hjN c A Finset.inter_subset_right σ ω hNA hNE
        (fun u hu => mem_concreteLivePts_of_le_exitTick hn R0 M_dir hcLive hBoth.2.1.le
          (Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).2)
        (fun u hu => (hSite u hu).1) (fun u hu => (hSite u hu).2.1) hSl
      have hSiteSum : (∑ u ∈ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A,
            ((∑ d' : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n j d'.1 (c.band1Band d')) +
              spec.hLowMax j + band3DelProb spec j (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) u + spec.pSub j u)) ≤
          (((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A).card : ℝ) * stepRate := by
        calc _ ≤ ∑ _u ∈ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A, stepRate := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hSumD : (∑ d' : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n j d'.1 (c.band1Band d')) ≤
                  (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) := by
                calc _ ≤ ∑ _d' : PaperBand1DirIdx R0, certBand1RateConst / (n : ℝ) :=
                      Finset.sum_le_sum fun d' _ =>
                        band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hjN.le d' _
                  _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              have hPSubU : spec.pSub j u ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
                concretePSub_le_const hn3 R0 M_dir RB2 hjN.le u
              have hB3U := (hSite u hu).2.2
              have hLowEq : spec.hLowMax j + certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) =
                  (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) := by
                change concreteHLowMax C0 uMax eta1 n j + _ = _; unfold concreteHLowMax; ring
              dsimp only [stepRate]; linarith only [hSumD, hPSubU, hB3U, hLowEq]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hScaleAbs : (1 / q1) * μ.condExp ℱ j (fun ω' => |rawStateOpenDiff A σ j ω'|) ω ≤ U_open * stepRate := by
        calc _ ≤ (1 / q1) * ((((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A).card : ℝ) * stepRate) :=
              mul_le_mul_of_nonneg_left (le_trans hAbsExp hSiteSum) (by positivity)
          _ ≤ (1 / q1) * ((U_open * q1) * stepRate) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hOpenU hStepRateNN) (by positivity)
          _ = U_open * stepRate := by field_simp [hq1Pos.ne']
      exact le_trans hVar1 (le_trans hCE1 (mul_le_mul_of_nonneg_left (add_le_add hScaleAbs le_rfl) hBnormPos.le))
    calc _ ≤ ∑ _j ∈ Finset.range k, (B_norm * (U_open * stepRate + B_scale)) := Finset.sum_le_sum hPerJ
      _ = (k : ℝ) * (B_norm * (U_open * stepRate + B_scale)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (B_norm * (U_open * stepRate + B_scale)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) (by positivity)
      _ ≤ V_max := hVarBudget
  have hPosTail := stopped_freedman_firstFailure_bound μ ℱ N I_comb hIAdapt Mt hMtZero hMtMeas
    (by positivity) hVpos hLamPos hRatio
    (fun σ j _ ω _ => by
      have hFn : (fun ω' => Mt σ (j + 1) ω' - Mt σ j ω') =
          centeredTruncation μ ℱ j (observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j)
            (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j) := funext fun ω' => hMtStep σ j ω'
      rw [hFn, centeredTruncation_condExp_zero])
    (fun σ j hj ω hjI => le_trans (le_abs_self _) (hCapMt σ j hj ω hjI))
    hQuadMt
  have hNegTail := stopped_freedman_firstFailure_bound μ ℱ N I_comb hIAdapt MtNeg
    (fun σ ω => by dsimp only [MtNeg]; rw [hMtZero]; ring)
    (fun σ k hk ω₁ ω₂ hH => by dsimp only [MtNeg]; rw [hMtMeas σ k hk ω₁ ω₂ hH])
    (by positivity) hVpos hLamPos hRatio
    (fun σ j _ ω _ => by
      have hFn : (fun ω' => MtNeg σ (j + 1) ω' - MtNeg σ j ω') =
          fun ω' => (-1 : ℝ) * centeredTruncation μ ℱ j
            (observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j)
            (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j) ω' := funext fun ω' => by
        dsimp only [MtNeg]; linarith [hMtStep σ j ω']
      rw [hFn, μ.condExp_const_mul ℱ j, centeredTruncation_condExp_zero, mul_zero])
    (fun σ j hj ω hjI => by
      have hEq : MtNeg σ (j + 1) ω - MtNeg σ j ω = -(Mt σ (j + 1) ω - Mt σ j ω) := by dsimp only [MtNeg]; ring
      rw [hEq]; exact le_trans (neg_le_abs _) (hCapMt σ j hj ω hjI))
    (fun σ k hk ω hkI => by
      have hSq : ∀ j, (fun ω' => (MtNeg σ (j + 1) ω' - MtNeg σ j ω') ^ 2) =
          (fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2) := fun j => funext fun ω' => by dsimp only [MtNeg]; ring
      simp_rw [hSq]; exact hQuadMt σ k hk ω hkI)
  have hBadUnion : μ.probOf (fun ω => ∃ σ : Band1StateSig R0, ∃ j < N, j < I_comb ω ∧
        observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j ω) ≤
      (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) := by
    calc _ ≤ ∑ σ : Band1StateSig R0, μ.probOf (fun ω => ∃ j < N, j < I_comb ω ∧
              observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j ω) :=
            μ.probOf_exists_univ_le _
      _ ≤ ∑ _σ : Band1StateSig R0, (N : ℝ) * p_bad :=
            Finset.sum_le_sum fun σ _ => probOf_exists_stopped_bad_le μ ℱ N I_comb hIAdapt _
              (by dsimp only [p_bad]; positivity) (hCondBad σ)
      _ = (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) := by simp
  -- Step 3: On any positive-probability path where `Mt, MtNeg < lam` and no bad step occurs,
  -- `|M_true - Mt| ≤ bias`, so `metzler_2D_upper_doob_bound` + `hBarrierAbsorb` gives the upper bound!
  let bias : ℝ := (N : ℝ) * (A_max / qSl_min + B_scale) * p_bad
  have hBiasNN : 0 ≤ bias := by
    have hA0 : 0 ≤ A_max := le_trans (Nat.cast_nonneg _) hACard
    dsimp only [bias, p_bad]; positivity
  have hCombine : μ.probOf (fun ω => ∃ k : ℕ, ∃ hkN : k ≤ N,
        k ≤ T_c ∧ k ≤ prefixStop rStop ω ∧
        (102 / 100 : ℝ) * band2Riccati 0 * subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c A <
          ((L ∩ ((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ)) ≤
      μ.probOf (fun ω =>
        (∃ σ : Band1StateSig R0, ∃ k ≤ N, k ≤ I_comb ω ∧ lam ≤ Mt σ k ω) ∨
        (∃ σ : Band1StateSig R0, ∃ k ≤ N, k ≤ I_comb ω ∧ lam ≤ MtNeg σ k ω) ∨
        (∃ σ : Band1StateSig R0, ∃ j < N, j < I_comb ω ∧
          observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j ω)) := by
    unfold FinProbSpace.probOf
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hP : 0 < μ.prob ω
    · by_cases hL : ∃ k : ℕ, ∃ hkN : k ≤ N, k ≤ T_c ∧ k ≤ prefixStop rStop ω ∧
          (102 / 100 : ℝ) * band2Riccati 0 * subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c A <
            ((L ∩ ((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ)
      · rw [if_pos hL]
        have hR : (∃ σ : Band1StateSig R0, ∃ k ≤ N, k ≤ I_comb ω ∧ lam ≤ Mt σ k ω) ∨
            (∃ σ : Band1StateSig R0, ∃ k ≤ N, k ≤ I_comb ω ∧ lam ≤ MtNeg σ k ω) ∨
            (∃ σ : Band1StateSig R0, ∃ j < N, j < I_comb ω ∧
              observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j ω) := by
          by_contra hGood; push Not at hGood
          rcases hL with ⟨k, hkN, hkTc, hkI, hStrict⟩
          -- First: `k < τ_L ω`, because if `τ_L ω ≤ k` then `L ∩ (ω k).openSet = ∅`!
          have hkLtTau : k < prefixStop (lineClosedRule (N := N) L) ω := by
            by_contra hCl; push Not at hCl
            have hEmpty := closed_latticeLine_inter_openSet_empty spec hdNe _ ω hP hkN hCl
            have hCard0 : (L ∩ ((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro u hu
              have huL : u ∈ latticeLinePts d (d.1 * (v.2 : ℤ) - d.2 * (v.1 : ℤ)) ∩
                  (ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet :=
                Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).1⟩
              rw [hEmpty] at huL; exact Finset.notMem_empty u huL
            rw [hCard0, Nat.cast_zero] at hStrict
            have hQNN : 0 ≤ subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c A := by
              unfold subsetQRef concreteQHatGen concreteQSlHatGen
              exact mul_nonneg (Nat.cast_nonneg _)
                (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) (Real.exp_pos _).le)
            have hRic := (band2Riccati_bounds le_rfl (by norm_num)).1
            nlinarith only [hQNN, hRic, hStrict]
          have hkIcomb : k ≤ I_comb ω := by
            dsimp only [I_comb, rComb]; rw [prefixStop_orFailureRule]
            exact le_min (le_prefixStop_ruleOrCut_of_le rStop T_c ω hkN hkTc hkI) hkLtTau.le
          -- Bound `|M_L σ m ω| ≤ lam + bias` for all `σ` and `m ≤ k`!
          have hMLBd : ∀ σ : Band1StateSig R0, ∀ m ≤ k,
              |frozenRescaledDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ m ω| ≤ lam + bias := by
            intro σ m hmk
            have hmN : m ≤ N := le_trans hmk hkN
            have hmI : m ≤ I_comb ω := le_trans hmk hkIcomb
            have hMtAbs : |Mt σ m ω| ≤ lam := abs_le.mpr
              ⟨by linarith only [hGood.2.1 σ m hmN hmI], (hGood.1 σ m hmN hmI).le⟩
            have hDiffLe : |Mt σ m ω - frozenRescaledDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ m ω| ≤ bias := by
              have hEqSub : Mt σ m ω - frozenRescaledDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ m ω =
                  ∑ j ∈ Finset.range m,
                    (centeredTruncation μ ℱ j
                      (observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j)
                      (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j) ω -
                     (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω -
                      μ.condExp ℱ j (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j) ω)) := by
                dsimp only [Mt]; unfold truncFrozenRescaledDoob frozenRescaledDoob
                rw [← Finset.sum_sub_distrib]
              rw [hEqSub]
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
              have hPerJ : ∀ j ∈ Finset.range m,
                  |centeredTruncation μ ℱ j
                    (observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j)
                    (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j) ω -
                   (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j ω -
                    μ.condExp ℱ j (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j) ω)| ≤
                  (A_max / qSl_min + B_scale) * p_bad := by
                intro j hj
                have hjm : j < m := Finset.mem_range.mp hj
                have hjN : j < N := lt_of_lt_of_le hjm hmN
                have hjI : j < I_comb ω := lt_of_lt_of_le hjm hmI
                have hNotBadJ := hGood.2.2 σ j hjN hjI
                have hBoth := (hIcomb_lt_iff j hjN.le ω).mp hjI
                rcases hGoodState j hjN hBoth.2.1.le ω hBoth.1 with ⟨_, _, _, _, _, _, hSc, _, _⟩
                have hA0 : 0 ≤ A_max := le_trans (Nat.cast_nonneg _) hACard
                have hBiasJ := centeredTruncation_raw_bias_le_fiber μ ℱ j
                  (observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j)
                  (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j) ω
                  hNotBadJ (M := A_max / qSl_min + B_scale) (fun x hH _ => by
                    have hLtX : j < prefixStop (lineClosedRule (N := N) L) x := by
                      have hIff : prefixStop (lineClosedRule (N := N) L) x ≤ j ↔
                          prefixStop (lineClosedRule (N := N) L) ω ≤ j :=
                        decide_eq_decide.mp (prefixStop_le_isMeasurable hjN.le _ x ω hH)
                      omega
                    by_cases hLt1X : j + 1 < prefixStop (lineClosedRule (N := N) L) x
                    · have hAtJ : x ⟨j, Nat.lt_succ_of_le hjN.le⟩ = ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ :=
                        agree_of_pathFiltration_eq hjN.le hH ⟨j, Nat.lt_succ_of_le hjN.le⟩ le_rfl
                      set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
                      set q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
                      have hq1Pos : 0 < q1 := Real.exp_pos _
                      have hr1Ge1 : (1 : ℝ) ≤ (1 + h_bar) ^ (j + 1) := one_le_pow₀ (by linarith)
                      have hDiffEq : frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j x =
                          (1 / (((1 + h_bar) ^ (j + 1)) * q1)) *
                            (((stateLabeledOpenSet (x ⟨j + 1, Nat.succ_lt_succ hjN⟩) A σ).card : ℝ) -
                             ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A σ).card : ℝ)) +
                          (1 / (((1 + h_bar) ^ (j + 1)) * q1) - 1 / (((1 + h_bar) ^ j) * q0)) *
                            ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A σ).card : ℝ) := by
                        unfold frozenRescaledDiff
                        rw [frozenRescaledOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ _ x (j + 1) hLt1X,
                            frozenRescaledOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ _ x j hLtX]
                        unfold normStateOpenCount
                        simp only [Nat.succ_le_of_lt hjN, hjN.le, ↓reduceDIte, hAtJ]
                        change ((stateLabeledOpenSet (x ⟨j + 1, Nat.succ_lt_succ hjN⟩) A σ).card : ℝ) / q1 / ((1 + h_bar) ^ (j + 1)) -
                          ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A σ).card : ℝ) / q0 / ((1 + h_bar) ^ j) = _
                        have hq0Pos : 0 < q0 := Real.exp_pos _
                        have h1pPos : 0 < 1 + h_bar := by linarith only [hhBar0]
                        field_simp [hq1Pos.ne', hq0Pos.ne', h1pPos.ne']
                        ring
                      rw [hDiffEq]
                      refine le_trans (abs_add_le _ _) ?_
                      have hAbsCard0 : |((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A σ).card : ℝ)| =
                          ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A σ).card : ℝ) :=
                        abs_of_nonneg (Nat.cast_nonneg _)
                      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (((1 + h_bar) ^ (j + 1)) * q1)), hAbsCard0]
                      have hCardLeA1 : ((stateLabeledOpenSet (x ⟨j + 1, Nat.succ_lt_succ hjN⟩) A σ).card : ℝ) ≤ A_max := by
                        have hSub : stateLabeledOpenSet (x ⟨j + 1, Nat.succ_lt_succ hjN⟩) A σ ⊆ A :=
                          fun u hu => (Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).2
                        exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hACard
                      have hCardLeA0 : ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A σ).card : ℝ) ≤ A_max := by
                        have hSub : stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A σ ⊆ A :=
                          fun u hu => (Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).2
                        exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hACard
                      have hAbsDiff : |((stateLabeledOpenSet (x ⟨j + 1, Nat.succ_lt_succ hjN⟩) A σ).card : ℝ) -
                            ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A σ).card : ℝ)| ≤ A_max := by
                        have h01 : (0 : ℝ) ≤ ((stateLabeledOpenSet (x ⟨j + 1, Nat.succ_lt_succ hjN⟩) A σ).card : ℝ) := Nat.cast_nonneg _
                        have h00 : (0 : ℝ) ≤ ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A σ).card : ℝ) := Nat.cast_nonneg _
                        rw [abs_le]; constructor <;> linarith only [hCardLeA1, hCardLeA0, h01, h00]
                      have hQ1Ge : qSl_min ≤ ((1 + h_bar) ^ (j + 1)) * q1 := by
                        have hQ1 := hQSlLo j hjN (Nat.succ_le_of_lt hBoth.2.1)
                        nlinarith only [hqSlPos, hr1Ge1, hQ1]
                      have hT1 : (1 / (((1 + h_bar) ^ (j + 1)) * q1)) *
                          |((stateLabeledOpenSet (x ⟨j + 1, Nat.succ_lt_succ hjN⟩) A σ).card : ℝ) -
                           ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A σ).card : ℝ)| ≤ A_max / qSl_min := by
                        calc _ ≤ (1 / (((1 + h_bar) ^ (j + 1)) * q1)) * A_max :=
                              mul_le_mul_of_nonneg_left hAbsDiff (by positivity)
                          _ = A_max / (((1 + h_bar) ^ (j + 1)) * q1) := by ring
                          _ ≤ A_max / qSl_min := div_le_div_of_nonneg_left hA0 hqSlPos hQ1Ge
                      have hSc' : |1 / (((1 + h_bar) ^ (j + 1)) * q1) - 1 / (((1 + h_bar) ^ j) * q0)| *
                          ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A σ).card : ℝ) ≤ B_scale := hSc σ
                      linarith only [hT1, hSc']
                    · have hZ : frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j x = 0 := by
                        unfold frozenRescaledDiff
                        rw [frozenRescaledOpen_eq_of_not_lt _ _ _ _ _ _ _ _ _ _ _ _ x j hLt1X, sub_self]
                      rw [hZ, abs_zero]; positivity)
                exact le_trans hBiasJ (mul_le_mul_of_nonneg_left (hCondBad σ j hjN ω hjI) (by positivity))
              calc _ ≤ ∑ _j ∈ Finset.range m, ((A_max / qSl_min + B_scale) * p_bad) := Finset.sum_le_sum hPerJ
                _ = (m : ℝ) * ((A_max / qSl_min + B_scale) * p_bad) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                _ ≤ (N : ℝ) * ((A_max / qSl_min + B_scale) * p_bad) :=
                    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmN) (by
                      have hA0 : 0 ≤ A_max := le_trans (Nat.cast_nonneg _) hACard
                      dsimp only [p_bad]; positivity)
                _ = bias := by dsimp only [bias]; ring
            have hTriM : |frozenRescaledDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ m ω| ≤
                |Mt σ m ω| + |Mt σ m ω - frozenRescaledDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ m ω| := by
              have hEq : frozenRescaledDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ m ω =
                  Mt σ m ω - (Mt σ m ω - frozenRescaledDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ m ω) := by ring
              conv_lhs => rw [hEq]
              exact abs_sub _ _
            linarith only [hTriM, hMtAbs, hDiffLe]
          -- Apply `metzler_2D_upper_doob_bound` to `e` and `M_m`!
          have hInit0 : ω 0 = initFullState n (PaperBand1LineIdx n R0) := by
            by_contra hne
            have hProd0 : μ.prob ω = 0 := by
              change (if ω 0 = initFullState n (PaperBand1LineIdx n R0) then (1 : ℝ) else 0) * _ = 0
              rw [if_neg hne, zero_mul]
            rw [hProd0] at hP; exact lt_irrefl 0 hP
          let rFn : ℕ → PaperBand1DirIdx R0 → ℝ := fun j d' => band1BlockTargetRate M_dir n j d'.1 (c.band1Band d')
          let e : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
            frozenRescaledOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A τ m ω -
            ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
          let M_m : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
            frozenRescaledDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A τ m ω
          let δFn : ℕ → Band1StateSig R0 → ℝ := fun j σ =>
            max (((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rFn j) (e j) σ - e j σ)) 0
          have he0 : ∀ σ : Band1StateSig R0, e 0 σ = 0 := fun σ => by
            dsimp only [e]; unfold frozenRescaledOpen normStateOpenCount
            rw [dif_pos (Nat.zero_le N)]
            have hQSl0 : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 0 c = 1 := by
              unfold concreteQSlHatGen concreteAlphaTotGen; simp
            unfold band1SigProbStep
            rw [hQSl0, div_one, band1SigProbStepGen_zero]
            have hIdx0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le N)⟩ : Fin (N + 1)) = 0 := rfl
            rw [hIdx0, hInit0]
            have hSiteInit : ∀ u, siteStateSig (initFullState n (PaperBand1LineIdx n R0)) u = (fun _ => false) := fun u => by
              funext d'; unfold siteStateSig initFullState; simp
            have hOpenInit : (initFullState n (PaperBand1LineIdx n R0)).openSet ∩ A = A := by unfold initFullState; simp
            by_cases hAllF : σ = (fun _ => false)
            · rw [if_pos hAllF, mul_one]
              have hFilt : stateLabeledOpenSet (initFullState n (PaperBand1LineIdx n R0)) A σ = A := by
                unfold stateLabeledOpenSet; rw [hOpenInit]; ext u; simp [hSiteInit u, hAllF]
              rw [hFilt, sub_self]
            · rw [if_neg hAllF, mul_zero]
              have hFilt : stateLabeledOpenSet (initFullState n (PaperBand1LineIdx n R0)) A σ = ∅ := by
                unfold stateLabeledOpenSet; rw [hOpenInit]
                ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                intro _ hEq; exact hAllF (hEq.symm.trans (hSiteInit u))
              rw [hFilt, Finset.card_empty, Nat.cast_zero, sub_zero]
          have hM0 : ∀ σ : Band1StateSig R0, M_m 0 σ = 0 := fun _ => by
            dsimp only [M_m]; unfold frozenRescaledDoob; simp
          have hr0 : ∀ j < k, ∀ d' : PaperBand1DirIdx R0, 0 ≤ rFn j d' := fun j _ d' => by
            dsimp only [rFn]; unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
            have hPos1 := band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              M_dir (certStageOfStep n j) d'.1 (c.band1Band d')
            have hPos2 := betaTotOf_band1ParamOfLoad_pos
              (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                (certStageOfStep n) M_dir n j d'.1 (c.band1Band d'))
            have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
            positivity
          have hrSumJ : ∀ j < k, (∑ d' : PaperBand1DirIdx R0, rFn j d') ≤
              (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) := fun j hj => by
            calc _ ≤ ∑ _d' : PaperBand1DirIdx R0, certBand1RateConst / (n : ℝ) :=
                  Finset.sum_le_sum fun d' _ =>
                    band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize (le_trans hj.le hkN) d' _
              _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hrSum1 : ∀ j < k, (∑ d' : PaperBand1DirIdx R0, rFn j d') ≤ 1 := fun j hj => by
            have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
            calc _ ≤ (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) := hrSumJ j hj
              _ = ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst) / (n : ℝ) := by ring
              _ ≤ (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hnDir hnPos.le
              _ = 1 := div_self hnPos.ne'
          let R_tot : ℝ := certMass * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst
          let M_max : ℝ := (Fintype.card (Band1StateSig R0) : ℝ) * (lam + bias)
          let B_tot : ℝ := (1 + 2 * R_tot) * M_max + E_drift
          have hMmaxNN : 0 ≤ M_max := by dsimp only [M_max]; positivity
          have hMBd : ∀ m ≤ k, (∑ σ : Band1StateSig R0, |M_m m σ|) ≤ M_max := fun m hmk => by
            calc _ ≤ ∑ _σ : Band1StateSig R0, (lam + bias) := Finset.sum_le_sum fun σ _ => hMLBd σ m hmk
              _ = M_max := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hUp := metzler_2D_upper_doob_bound rFn e M_m δFn hMmaxNN he0 hM0 k
            hr0 hrSum1 (fun _ _ _ => le_max_right _ _) (fun _ _ _ => le_max_left _ _) hMBd
          have hSumRLe : (∑ j ∈ Finset.range k, ∑ d' : PaperBand1DirIdx R0, rFn j d') ≤ R_tot := by
            have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
            have hkMass : (k : ℝ) ≤ certMass * (n : ℝ) :=
              le_trans (Nat.cast_le.mpr hkN) (Nat.floor_le (by unfold certMass; positivity))
            have hD0 := certBand1RateConst_pos.le
            calc _ ≤ ∑ _j ∈ Finset.range k, ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ))) :=
                  Finset.sum_le_sum fun j hj => hrSumJ j (Finset.mem_range.mp hj)
              _ = (k : ℝ) * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ))) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              _ ≤ (certMass * (n : ℝ)) * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ))) :=
                  mul_le_mul_of_nonneg_right hkMass (by positivity)
              _ = R_tot := by dsimp only [R_tot]; field_simp [hnPos.ne']
          have hDriftLe : (∑ j ∈ Finset.range k, ∑ σ : Band1StateSig R0, δFn j σ) ≤ E_drift :=
            hDriftUpper k hkN hkTc ω hkI hkLtTau hP
          have hSumELe : (∑ σ : Band1StateSig R0, e k σ) ≤ B_tot := by
            dsimp only [B_tot]; nlinarith only [hUp, hSumRLe, hDriftLe, hMmaxNN]
          -- Unpack `∑ σ, e k σ` and multiply by `(1 + h_bar)^k * qSl k c`!
          let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
          have hQSlPos : 0 < qSl := Real.exp_pos _
          have hrkPos : 0 < (1 + h_bar) ^ k := pow_pos (by linarith only [hhBar0]) k
          have hrkLe : (1 + h_bar) ^ k ≤ 101 / 100 :=
            le_trans (pow_le_pow_right₀ (by linarith only [hhBar0]) hkN) hHbarSmall.2
          have hSumFr : (∑ σ : Band1StateSig R0,
              frozenRescaledOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ k ω) =
              ((L ∩ ((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) /
                (((1 + h_bar) ^ k) * qSl) := by
            have hEach : ∀ σ : Band1StateSig R0,
                frozenRescaledOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ k ω =
                  ((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩) A σ).card : ℝ) /
                    (((1 + h_bar) ^ k) * qSl) := fun σ => by
              rw [frozenRescaledOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ _ ω k hkLtTau]
              unfold normStateOpenCount; rw [dif_pos hkN]
              change ((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩) A σ).card : ℝ) / qSl / ((1 + h_bar) ^ k) = _
              field_simp [hQSlPos.ne', hrkPos.ne']
            simp_rw [hEach, ← Finset.sum_div, sum_stateLabeledOpenSet_card]
            have hSetEq : (ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ A =
                L ∩ ((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c) := by
              ext u; simp only [A, Finset.mem_inter]; tauto
            rw [hSetEq]
          have hSumRef : (∑ σ : Band1StateSig R0, (A.card : ℝ) * band1SigProbStep M_dir n k c σ) * qSl =
              subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c A := by
            rw [← Finset.mul_sum]
            unfold band1SigProbStep subsetQRef concreteQHatGen
            rw [sum_band1SigProbStepGen_eq_prod]
            dsimp only [qSl]; ring
          have hSumEExpand : (∑ σ : Band1StateSig R0, e k σ) =
              ((L ∩ ((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) /
                (((1 + h_bar) ^ k) * qSl) -
              (∑ σ : Band1StateSig R0, (A.card : ℝ) * band1SigProbStep M_dir n k c σ) := by
            dsimp only [e]; rw [Finset.sum_sub_distrib, hSumFr]
          rw [hSumEExpand] at hSumELe
          have hCardLe1 : ((L ∩ ((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) ≤
              ((1 + h_bar) ^ k) * (subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c A + qSl * B_tot) := by
            have hMul := mul_le_mul_of_nonneg_left hSumELe (mul_nonneg hrkPos.le hQSlPos.le)
            have hDenNe : (((1 + h_bar) ^ k) * qSl) ≠ 0 := (mul_pos hrkPos hQSlPos).ne'
            have hLhsEq : (((1 + h_bar) ^ k) * qSl) *
                (((L ∩ ((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) /
                  (((1 + h_bar) ^ k) * qSl) -
                (∑ σ : Band1StateSig R0, (A.card : ℝ) * band1SigProbStep M_dir n k c σ)) =
                ((L ∩ ((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) -
                ((1 + h_bar) ^ k) * subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c A := by
              rw [mul_sub, mul_div_cancel₀ _ hDenNe, ← hSumRef]; ring
            rw [hLhsEq] at hMul; linarith only [hMul]
          have hRhsNN : 0 ≤ subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c A + qSl * B_tot := by
            by_contra hNeg; push Not at hNeg
            have hNegMul : ((1 + h_bar) ^ k) * (subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c A + qSl * B_tot) < 0 :=
              mul_neg_of_pos_of_neg hrkPos hNeg
            have hCard0 : (0 : ℝ) ≤ ((L ∩ ((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) :=
              Nat.cast_nonneg _
            linarith only [hCardLe1, hNegMul, hCard0]
          have hCardLe2 : ((L ∩ ((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) ≤
              (101 / 100 : ℝ) * (subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c A + qSl * B_tot) :=
            le_trans hCardLe1 (mul_le_mul_of_nonneg_right hrkLe hRhsNN)
          have hAbsorb : (101 / 100 : ℝ) * (subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c A + qSl * B_tot) ≤
              (102 / 100 : ℝ) * band2Riccati 0 * subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c A :=
            hBarrierAbsorb k hkN hkTc
          linarith only [hCardLe2, hAbsorb, hStrict]
        rw [if_pos hR]
      · rw [if_neg hL]; split_ifs; exact hP.le; exact le_rfl
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω)
      simp [h0]
  have hU1 := μ.probOf_or_le
    (fun ω => ∃ σ : Band1StateSig R0, ∃ k ≤ N, k ≤ I_comb ω ∧ lam ≤ Mt σ k ω)
    (fun ω => (∃ σ : Band1StateSig R0, ∃ k ≤ N, k ≤ I_comb ω ∧ lam ≤ MtNeg σ k ω) ∨
      (∃ σ : Band1StateSig R0, ∃ j < N, j < I_comb ω ∧
        observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j ω))
  have hU2 := μ.probOf_or_le
    (fun ω => ∃ σ : Band1StateSig R0, ∃ k ≤ N, k ≤ I_comb ω ∧ lam ≤ MtNeg σ k ω)
    (fun ω => ∃ σ : Band1StateSig R0, ∃ j < N, j < I_comb ω ∧
      observableFrozenBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ B_norm j ω)
  linarith only [hCombine, hU1, hU2, hPosTail, hNegTail, hBadUnion]

/-- **ONE-STEP FROZEN DRIFT DISCREPANCY BRIDGE (`frozenRescaled_oneStep_driftUpper_le`)**:
    Reduces the one-step positive-part drift residual of `frozenRescaledOpen` directly to
    `ConcreteGloExtClosure.concretePaperSpecFull_oneStep_normDrift_err_le_signed` (plus
    an extra `O(|A| / n²)` term from `h_bar * |metzlerOp rC X_j - X_j|` and `D_β`)! -/
theorem frozenRescaled_oneStep_driftUpper_le
    {n N j : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 h_bar : ℝ) (hj : j < N)
    (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1) (hhBar0 : 0 ≤ h_bar)
    {d : ℤ × ℤ} (hdNe : d ≠ (0, 0)) (v : Fin n × Fin n)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (hAL : A ⊆ lineThroughPt d v)
    (hASub : A ⊆ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j,
      ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hLt : j < prefixStop (lineClosedRule (N := N) (lineThroughPt d v)) ω)
    (hHitLe : (1 + h_bar) * realHitProb
        ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j)
        ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).pCell j)
        (fun c' => (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩
          (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c')
        (lineThroughPt d v) ≤ h_bar)
    (hALive : ∀ u ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ A,
      u ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).livePts j)
    (hB2Le : ∀ u ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ A,
      band2DelProb (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) j
        (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) u ≤
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).hLowMax j)
    (hThinLe1 : ∀ u ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ A,
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).hLowMax j -
        band2DelProb (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) j
          (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) u +
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).pSub j u ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate j l ∧
      spec.targetRate j l ≤ 1 ∧
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {c_cap L_rate R1 Δ_max : ℝ}
    (hcPos : 0 < c_cap) (hLPos : 0 < L_rate) (hR1_0 : 0 ≤ R1) (hΔMaxLe1 : Δ_max ≤ 1)
    (hCapNext : ∀ d' : PaperBand1DirIdx R0,
      band1CumLoadStep M_dir n (j + 1) d'.1 (c.band1Band d') ≤ 2 - c_cap)
    (hRateLeL : ∀ d' : PaperBand1DirIdx R0,
      band1TildeLambda M_dir (certStageOfStep n j) d'.1 (c.band1Band d') ≤ L_rate)
    (hRateAll : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).targetRate j l ≤ R1)
    (hRateC : ∀ d' : PaperBand1DirIdx R0,
      band1BlockTargetRate M_dir n j d'.1 (c.band1Band d') ≤ R1)
    (hΔLe :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ) ≤ Δ_max) :
    let hn : 0 < n := by omega
    let st := ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩
    let qSl_next := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
    let qSl_cur := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
    let rC : PaperBand1DirIdx R0 → ℝ := fun d' => band1BlockTargetRate M_dir n j d'.1 (c.band1Band d')
    let e_fr : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
      frozenRescaledOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar (lineThroughPt d v) c A τ m ω -
      ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
    let M_fr : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
      frozenRescaledDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar (lineThroughPt d v) c A τ m ω
    let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    let e1 : ℝ := 4 * (L_rate / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L_rate / (c_cap * (n : ℝ)) + e1
    (∑ σ : Band1StateSig R0,
      max (((e_fr (j + 1) σ - M_fr (j + 1) σ) - (e_fr j σ - M_fr j σ)) -
        (metzlerOp rC (e_fr j) σ - e_fr j σ)) 0) ≤
      (1 / qSl_next) *
        (∑ σ : Band1StateSig R0, stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hj c A σ ω) +
      (((st.openSet ∩ A).card : ℝ) / qSl_next) *
        (Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
      ((4 * Δ_max + 2 * h_bar) * (D * R1)) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) +
      2 * (twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2)) := by
  intro hn st qSl_next qSl_cur rC e_fr M_fr D twoPowD e1 stepB
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  set L := lineThroughPt d v
  set r0 : ℝ := (1 + h_bar) ^ j
  set r1 : ℝ := (1 + h_bar) ^ (j + 1)
  have hr0Pos : 0 < r0 := pow_pos (by linarith) j
  have hr1Pos : 0 < r1 := pow_pos (by linarith) (j + 1)
  have hr1Ge1 : 1 ≤ r1 := one_le_pow₀ (by linarith)
  have hr1Eq : r1 = (1 + h_bar) * r0 := by dsimp only [r0, r1]; ring
  let X : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
    normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω
  let β : ℕ → Band1StateSig R0 → ℝ := fun m τ => (A.card : ℝ) * band1SigProbStep M_dir n m c τ
  let e_raw : ℕ → Band1StateSig R0 → ℝ := fun m τ => X m τ - β m τ
  let M_raw : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
    normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω
  have hMetScale : ∀ (c0 : ℝ) (u : Band1StateSig R0 → ℝ) (σ : Band1StateSig R0),
      metzlerOp rC (fun τ => c0 * u τ) σ = c0 * metzlerOp rC u σ := fun c0 u σ => by
    unfold metzlerOp
    have hS : (∑ d' : PaperBand1DirIdx R0, if σ d' = true then rC d' * (c0 * u (Function.update σ d' false)) else 0) =
        c0 * (∑ d' : PaperBand1DirIdx R0, if σ d' = true then rC d' * u (Function.update σ d' false) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d' _ => by split_ifs <;> ring
    rw [hS]; ring
  have hMetSub : ∀ (u v : Band1StateSig R0 → ℝ) (σ : Band1StateSig R0),
      metzlerOp rC (fun τ => u τ - v τ) σ = metzlerOp rC u σ - metzlerOp rC v σ := fun u v σ => by
    unfold metzlerOp
    have hS : (∑ d' : PaperBand1DirIdx R0, if σ d' = true then rC d' * (u (Function.update σ d' false) - v (Function.update σ d' false)) else 0) =
        (∑ d' : PaperBand1DirIdx R0, if σ d' = true then rC d' * u (Function.update σ d' false) else 0) -
        (∑ d' : PaperBand1DirIdx R0, if σ d' = true then rC d' * v (Function.update σ d' false) else 0) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun d' _ => by split_ifs <;> ring
    rw [hS]; ring
  have hPerSig : ∀ σ : Band1StateSig R0,
      max (((e_fr (j + 1) σ - M_fr (j + 1) σ) - (e_fr j σ - M_fr j σ)) -
        (metzlerOp rC (e_fr j) σ - e_fr j σ)) 0 ≤
      |((e_raw (j + 1) σ - M_raw (j + 1) σ) - (e_raw j σ - M_raw j σ)) -
        (metzlerOp rC (e_raw j) σ - e_raw j σ)| +
      (A.card : ℝ) * |band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ| +
      h_bar * |metzlerOp rC (X j) σ - X j σ| := by
    intro σ
    have hStepFr : (e_fr (j + 1) σ - M_fr (j + 1) σ) - (e_fr j σ - M_fr j σ) =
        μ.condExp ℱ j (frozenRescaledDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar L c A σ j) ω -
        (β (j + 1) σ - β j σ) := by
      dsimp only [e_fr, M_fr, β]; unfold frozenRescaledDoob
      rw [Finset.sum_range_succ]; unfold frozenRescaledDiff; ring
    have hStepRaw : (e_raw (j + 1) σ - M_raw (j + 1) σ) - (e_raw j σ - M_raw j σ) =
        μ.condExp ℱ j (fun ω' =>
          normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' -
          normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω') ω -
        (β (j + 1) σ - β j σ) := by
      have hM := normStateDoobMartingale_step (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω
      dsimp only [e_raw, M_raw, X, β]; linarith
    have hEfrEq : e_fr j = fun τ => (1 / r0) * X j τ - β j τ := funext fun τ => by
      dsimp only [e_fr, X, β]
      rw [frozenRescaledOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ _ ω j hLt]; ring
    have hMetFr : metzlerOp rC (e_fr j) σ - e_fr j σ =
        (1 / r0) * (metzlerOp rC (X j) σ - X j σ) - (metzlerOp rC (β j) σ - β j σ) := by
      rw [hEfrEq, hMetSub, hMetScale]; ring
    have hMetRaw : metzlerOp rC (e_raw j) σ - e_raw j σ =
        (metzlerOp rC (X j) σ - X j σ) - (metzlerOp rC (β j) σ - β j σ) := by
      dsimp only [e_raw]; rw [hMetSub]; ring
    have hCEle := frozenRescaled_oneStep_condExp_le hn R0 M_dir RB2 hhBar0 hdNe v c A hAL σ hj ω
      hPos hNotAb hNonempty hLt hHitLe
    have hExact :
        (1 / r1) * μ.condExp ℱ j (fun ω' =>
          normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' -
          normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω') ω -
        (β (j + 1) σ - β j σ) -
        ((1 / r0) * (metzlerOp rC (X j) σ - X j σ) - (metzlerOp rC (β j) σ - β j σ)) =
        (1 / r1) * (((e_raw (j + 1) σ - M_raw (j + 1) σ) - (e_raw j σ - M_raw j σ)) -
          (metzlerOp rC (e_raw j) σ - e_raw j σ)) +
        ((1 / r1) - 1) * (β (j + 1) σ - metzlerOp rC (β j) σ) +
        ((1 / r1) - (1 / r0)) * (metzlerOp rC (X j) σ - X j σ) := by
      rw [hStepRaw, hMetRaw]; ring
    have hLe3 : ((e_fr (j + 1) σ - M_fr (j + 1) σ) - (e_fr j σ - M_fr j σ)) -
        (metzlerOp rC (e_fr j) σ - e_fr j σ) ≤
        (1 / r1) * (((e_raw (j + 1) σ - M_raw (j + 1) σ) - (e_raw j σ - M_raw j σ)) -
          (metzlerOp rC (e_raw j) σ - e_raw j σ)) +
        ((1 / r1) - 1) * (β (j + 1) σ - metzlerOp rC (β j) σ) +
        ((1 / r1) - (1 / r0)) * (metzlerOp rC (X j) σ - X j σ) := by
      rw [hStepFr, hMetFr, ← hExact]; linarith
    have hT1 : (1 / r1) * (((e_raw (j + 1) σ - M_raw (j + 1) σ) - (e_raw j σ - M_raw j σ)) -
        (metzlerOp rC (e_raw j) σ - e_raw j σ)) ≤
        |((e_raw (j + 1) σ - M_raw (j + 1) σ) - (e_raw j σ - M_raw j σ)) -
          (metzlerOp rC (e_raw j) σ - e_raw j σ)| := by
      have hInvLe1 : 1 / r1 ≤ 1 := div_le_one_of_le₀ hr1Ge1 hr1Pos.le
      calc _ ≤ (1 / r1) * |_| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ 1 * |_| := mul_le_mul_of_nonneg_right hInvLe1 (abs_nonneg _)
        _ = _ := one_mul _
    have hT2 : ((1 / r1) - 1) * (β (j + 1) σ - metzlerOp rC (β j) σ) ≤
        (A.card : ℝ) * |band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ| := by
      have hAbsCoef : |(1 / r1) - 1| ≤ 1 := by
        have hInvPos : 0 < 1 / r1 := by positivity
        have hInvLe1 : 1 / r1 ≤ 1 := div_le_one_of_le₀ hr1Ge1 hr1Pos.le
        rw [abs_le]; constructor <;> linarith
      have hBetaEq : β (j + 1) σ - metzlerOp rC (β j) σ =
          (A.card : ℝ) * (band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ) := by
        dsimp only [β]; rw [hMetScale]; ring
      calc _ ≤ |((1 / r1) - 1) * (β (j + 1) σ - metzlerOp rC (β j) σ)| := le_abs_self _
        _ = |(1 / r1) - 1| * |β (j + 1) σ - metzlerOp rC (β j) σ| := abs_mul _ _
        _ ≤ 1 * |β (j + 1) σ - metzlerOp rC (β j) σ| := mul_le_mul_of_nonneg_right hAbsCoef (abs_nonneg _)
        _ = _ := by rw [one_mul, hBetaEq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hT3 : ((1 / r1) - (1 / r0)) * (metzlerOp rC (X j) σ - X j σ) ≤
        h_bar * |metzlerOp rC (X j) σ - X j σ| := by
      have hAbsCoef : |(1 / r1) - (1 / r0)| ≤ h_bar := by
        have hEq : (1 / r1) - (1 / r0) = -(h_bar / r1) := by rw [hr1Eq]; field_simp [hr0Pos.ne', (by linarith : 1 + h_bar ≠ 0)]; ring
        rw [hEq, abs_neg, abs_of_nonneg (div_nonneg hhBar0 hr1Pos.le)]
        exact div_le_self hhBar0 hr1Ge1
      calc _ ≤ |((1 / r1) - (1 / r0)) * (metzlerOp rC (X j) σ - X j σ)| := le_abs_self _
        _ = |(1 / r1) - (1 / r0)| * |metzlerOp rC (X j) σ - X j σ| := abs_mul _ _
        _ ≤ h_bar * |metzlerOp rC (X j) σ - X j σ| := mul_le_mul_of_nonneg_right hAbsCoef (abs_nonneg _)
    exact max_le (by linarith) (by positivity)
  have hSumRaw := concretePaperSpecFull_oneStep_normDrift_err_le_signed hn3 R0 M_dir RB2 C0 uMax eta1 hj
    hC0 huMax heta1 c A hASub ω hPos hNotAb hNonempty hALive hB2Le hThinLe1 hSlackAll
    hcPos hLPos hR1_0 hΔMaxLe1 hCapNext hRateLeL hRateAll hΔLe
  have hSumBeta : (∑ σ : Band1StateSig R0,
      (A.card : ℝ) * |band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ|) ≤
      twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := by
    calc _ ≤ ∑ _σ : Band1StateSig R0, ((A.card : ℝ) * (D * e1 + (D * stepB) ^ 2)) :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
            (band1SigProbStep_euler_err (R0 := R0) (M_dir := M_dir) hn c σ hcPos hLPos hCapNext hRateLeL)
            (Nat.cast_nonneg _)
      _ = twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [twoPowD]; ring
  have hSumMetX : (∑ σ : Band1StateSig R0, h_bar * |metzlerOp rC (X j) σ - X j σ|) ≤
      (2 * h_bar * (D * R1)) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) := by
    rw [← Finset.mul_sum]
    have hr0 : ∀ d' : PaperBand1DirIdx R0, 0 ≤ rC d' := fun d' => by
      dsimp only [rC]; unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
      have h1 := band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        M_dir (certStageOfStep n j) d'.1 (c.band1Band d')
      have h2 := betaTotOf_band1ParamOfLoad_pos
        (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          (certStageOfStep n) M_dir n j d'.1 (c.band1Band d'))
      have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      positivity
    have hL1 := metzlerOp_sub_id_l1_le rC (X j) hr0
    have hSumR : (∑ d' : PaperBand1DirIdx R0, rC d') ≤ D * R1 := by
      calc _ ≤ ∑ _d' : PaperBand1DirIdx R0, R1 := Finset.sum_le_sum fun d' _ => hRateC d'
        _ = D * R1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hSumX : (∑ σ : Band1StateSig R0, |X j σ|) = ((st.openSet ∩ A).card : ℝ) / qSl_cur := by
      have hEach : ∀ σ : Band1StateSig R0, |X j σ| = ((stateLabeledOpenSet st A σ).card : ℝ) / qSl_cur := fun σ => by
        dsimp only [X]; unfold normStateOpenCount; rw [dif_pos hj.le]
        exact abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      simp_rw [hEach, ← Finset.sum_div, sum_stateLabeledOpenSet_card]
    have hBound : (∑ σ : Band1StateSig R0, |metzlerOp rC (X j) σ - X j σ|) ≤
        2 * (D * R1) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) := by
      rw [hSumX] at hL1
      exact le_trans hL1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSumR (by norm_num))
        (div_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le))
    calc h_bar * _ ≤ h_bar * (2 * (D * R1) * (((st.openSet ∩ A).card : ℝ) / qSl_cur)) :=
          mul_le_mul_of_nonneg_left hBound hhBar0
      _ = _ := by ring
  calc _ ≤ ∑ σ : Band1StateSig R0,
          (|((e_raw (j + 1) σ - M_raw (j + 1) σ) - (e_raw j σ - M_raw j σ)) -
            (metzlerOp rC (e_raw j) σ - e_raw j σ)| +
           (A.card : ℝ) * |band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ| +
           h_bar * |metzlerOp rC (X j) σ - X j σ|) := Finset.sum_le_sum fun σ _ => hPerSig σ
    _ = (∑ σ : Band1StateSig R0, |((e_raw (j + 1) σ - M_raw (j + 1) σ) - (e_raw j σ - M_raw j σ)) -
          (metzlerOp rC (e_raw j) σ - e_raw j σ)|) +
        (∑ σ : Band1StateSig R0, (A.card : ℝ) *
          |band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ|) +
        (∑ σ : Band1StateSig R0, h_bar * |metzlerOp rC (X j) σ - X j σ|) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ _ := by dsimp only at hSumRaw; linarith

/-- Packaged per-pair Freedman/drift hypothesis for `ruleExtBand2SubstOpen` across all Band-2 lines
    `lineThroughPt d v` (`R0 < r ≤ RB2`) and live substantial refined cells `c`. -/
def Band2SubstParamsValid {n R0 M_dir RB2 : ℕ} (hn : 0 < n) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    (L_ch R_F : ℝ) : Prop :=
  ∀ (v : Fin n × Fin n) {r : ℕ}, r ∈ Finset.Ioc R0 RB2 →
    ∀ {d : ℤ × ℤ}, d ∈ canonPrimDirsOfHeight r →
    ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      paperRefinedCellIsLive R0 c →
      isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c →
      ∃ (B_geom M_v M_t B_raw B_scale qSl_min A_max B3_rate U_open V_max lam E_drift : ℝ),
        0 < B_raw ∧ 0 ≤ B_scale ∧ 0 < qSl_min ∧ 0 ≤ B3_rate ∧ 0 ≤ U_open ∧ 0 < V_max ∧ 0 < lam ∧
        R_F * (2 * (V_max + (2 * (B_raw / qSl_min + B_scale)) * lam / 3)) ≤ lam ^ 2 ∧
        (B_geom +
          ((Fintype.card (PaperBand1DirIdx R0) : ℝ) *
            (maxBand1LineInterCard (R0 := R0) (lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c) : ℝ)) +
          (maxBand1LineInterCard (R0 := R0) (lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c) : ℝ) *
            (2 * M_v + L_ch) + (2 * M_t + L_ch) ≤ B_raw) ∧
        (∀ j < Nat.floor (certMass * (n : ℝ)), j + 1 ≤ paperRefinedCellExitTick n R0 c →
          qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) ∧
        (((lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤ A_max) ∧
        (((band1LinesMeeting (R0 := R0) (lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) *
          (certBand1RateConst / (n : ℝ)) ≤ M_v) ∧
        ((Nat.floor (certMass * (n : ℝ)) : ℝ) * ((B_raw / qSl_min + B_scale) *
          (U_open * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) +
            (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate) + B_scale)) ≤ V_max) ∧
        (∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))), j ≤ paperRefinedCellExitTick n R0 c →
          ∀ ω, j < prefixStop rStop ω →
            let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
            let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
            let L := lineThroughPt d v
            let A := L ∩ paperRefinedCellPts hn R0 M_dir c
            let h_bar : ℝ := (3 * uMax) / ((R0 : ℝ) * (n : ℝ))
            st.aborted = false ∧
            (∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0) ∧
            realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') L ≤
              ((21 / 10 : ℝ) * uMax) / ((r : ℝ) * (n : ℝ)) ∧
            (∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
              (w ∉ L ∨ st.placed ∩ L = ∅) →
              (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤ B_geom) ∧
            (((st.openSet ∩ A).card : ℝ) *
              ((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) ≤ M_t) ∧
            (((st.openSet ∩ A).card : ℝ) ≤
              U_open * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) ∧
            (∀ σ : Band1StateSig R0,
              |1 / (((1 + h_bar) ^ (j + 1)) *
                    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) -
               1 / (((1 + h_bar) ^ j) *
                    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c)| *
              ((stateLabeledOpenSet st A σ).card : ℝ) ≤ B_scale) ∧
            (∀ u ∈ st.openSet ∩ A,
              band2DelProb spec j st u ≤ spec.hLowMax j ∧
              (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
              band3DelProb spec j st u ≤ B3_rate) ∧
            (∀ l : PaperBand1LineIdx n R0, (st.lineState l).1 < 2 →
              realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
                spec.targetRate j l ∧
              spec.targetRate j l ≤ 1 ∧
              realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)) ∧
        (∀ (k : ℕ) (hkN : k ≤ Nat.floor (certMass * (n : ℝ))),
          k ≤ paperRefinedCellExitTick n R0 c →
          ∀ ω, k ≤ prefixStop rStop ω →
            k < prefixStop (lineClosedRule (N := Nat.floor (certMass * (n : ℝ))) (lineThroughPt d v)) ω →
            0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
                  (initFullState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω →
            let N := Nat.floor (certMass * (n : ℝ))
            let h_bar : ℝ := (3 * uMax) / ((R0 : ℝ) * (n : ℝ))
            let A := lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c
            let rC : ℕ → PaperBand1DirIdx R0 → ℝ := fun j d' => band1BlockTargetRate M_dir n j d'.1 (c.band1Band d')
            let e : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
              frozenRescaledOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar (lineThroughPt d v) c A τ m ω -
              ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
            let M_m : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
              frozenRescaledDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 h_bar (lineThroughPt d v) c A τ m ω
            (∑ j ∈ Finset.range k, ∑ σ : Band1StateSig R0,
              max (((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rC j) (e j) σ - e j σ)) 0) ≤ E_drift) ∧
        (∀ (k : ℕ), k ≤ Nat.floor (certMass * (n : ℝ)) → k ≤ paperRefinedCellExitTick n R0 c →
          let N := Nat.floor (certMass * (n : ℝ))
          let p_bad : ℝ := 2 * Real.exp (-L_ch)
          let R_tot : ℝ := certMass * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst
          let bias : ℝ := (N : ℝ) * (A_max / qSl_min + B_scale) * p_bad
          let M_max : ℝ := (Fintype.card (Band1StateSig R0) : ℝ) * (lam + bias)
          let B_tot : ℝ := (1 + 2 * R_tot) * M_max + E_drift
          let A := lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c
          (101 / 100 : ℝ) * (subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c A +
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c * B_tot) ≤
          (102 / 100 : ℝ) * band2Riccati 0 * subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c A)

/-- **DISCHARGED FIRST-FAILURE TAIL FOR `ruleExtBand2SubstOpen`**:
    Union bound of `concretePaperSpecFull_band2SubstOpen_single_tail` over ALL Band-2 lines
    `L = lineThroughPt d v` (`R0 < r ≤ RB2`) and ALL live substantial refined cells `c`! -/
theorem concretePaperSpecFull_band2SubstOpen_firstFailure_tail
    {n R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (hR0 : 0 < R0) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 < uMax) (heta1 : 0 ≤ eta1)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDir : (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {L_ch R_F : ℝ}
    (hHbarSmall : (3 * uMax) / ((R0 : ℝ) * (n : ℝ)) ≤ 1 / 10 ∧
      ((1 + (3 * uMax) / ((R0 : ℝ) * (n : ℝ))) ^ (Nat.floor (certMass * (n : ℝ)))) ≤ 101 / 100)
    (hPairParams : Band2SubstParamsValid (by omega : 0 < n) (R0 := R0) (M_dir := M_dir) (RB2 := RB2)
      C0 uMax eta1 rStop L_ch R_F) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let rSub := ruleExtBand2SubstOpen hn R0 M_dir RB2 C0 uMax eta1
    let p_bad : ℝ := 2 * Real.exp (-L_ch)
    μ.probOf (fun ω => prefixStop rSub ω ≤ N ∧ prefixStop rSub ω ≤ prefixStop rStop ω) ≤
      ((n : ℝ) ^ 2 * (4 * ((RB2 : ℝ) ^ 2)) * ((paperRefinedCellFinset R0 M_dir).card : ℝ)) *
        (2 * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
         (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad)) := by
  intro hn N spec μ rSub p_bad
  let b2Dirs : Finset (ℕ × (ℤ × ℤ)) :=
    (Finset.Ioc R0 RB2).biUnion fun r => (canonPrimDirsOfHeight r).image (fun d => (r, d))
  have hb2DirsCard : (b2Dirs.card : ℝ) ≤ 4 * ((RB2 : ℝ) ^ 2) := by
    have hNat : b2Dirs.card ≤ 4 * RB2 ^ 2 := by
      calc b2Dirs.card
          ≤ ∑ r ∈ Finset.Ioc R0 RB2, ((canonPrimDirsOfHeight r).image (fun d => (r, d))).card := Finset.card_biUnion_le
        _ ≤ ∑ r ∈ Finset.Ioc R0 RB2, (canonPrimDirsOfHeight r).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ r ∈ Finset.Ioc R0 RB2, (4 * r) :=
            Finset.sum_le_sum fun r hr => card_canonPrimDirsOfHeight_le (lt_trans hR0 (Finset.mem_Ioc.mp hr).1)
        _ ≤ ∑ _r ∈ Finset.Ioc R0 RB2, (4 * RB2) :=
            Finset.sum_le_sum fun r hr => Nat.mul_le_mul_left 4 (Finset.mem_Ioc.mp hr).2
        _ = (Finset.Ioc R0 RB2).card * (4 * RB2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ RB2 * (4 * RB2) := Nat.mul_le_mul_right _ (by rw [Nat.card_Ioc]; omega)
        _ = 4 * RB2 ^ 2 := by ring
    exact_mod_cast hNat
  let Idx := (Fin n × Fin n) × {rd // rd ∈ b2Dirs} × {c // c ∈ paperRefinedCellFinset R0 M_dir}
  let EvIdx (p : Idx) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : Prop :=
    let v := p.1
    let d := p.2.1.1.2
    let c := p.2.2.1
    paperRefinedCellIsLive R0 c ∧ isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c ∧
    ∃ k : ℕ, ∃ hkN : k ≤ N, k ≤ paperRefinedCellExitTick n R0 c ∧ k ≤ prefixStop rStop ω ∧
      (102 / 100 : ℝ) * band2Riccati 0 *
        subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c (lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c) <
        ((lineThroughPt d v ∩ ((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ)
  have hSubEv : ∀ ω, (prefixStop rSub ω ≤ N ∧ prefixStop rSub ω ≤ prefixStop rStop ω) → ∃ p : Idx, EvIdx p ω := by
    intro ω ⟨hLeN, hLeStop⟩
    let k0 : Fin (N + 1) := ⟨prefixStop rSub ω, Nat.lt_succ_of_le hLeN⟩
    rcases (firstFailure_le_iff (fun m => rSub m (pathPrefix ω m)) k0).mp le_rfl with ⟨m, hmLe, hmFail⟩
    have hmLeStop : m.1 ≤ prefixStop rStop ω := le_trans (Fin.le_iff_val_le_val.mp hmLe) hLeStop
    have hPt : pathPrefix ω m (Fin.last m.1) = ω m := by unfold pathPrefix; congr 1
    rcases hmFail with ⟨v, r, hr, d, hd, c, hcMem, hcLive, hmExit, hSubst, hStrict⟩
    rw [hPt] at hStrict
    have hrdMem : (r, d) ∈ b2Dirs :=
      Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
    refine ⟨(v, ⟨(r, d), hrdMem⟩, ⟨c, hcMem⟩), hcLive, hSubst, m.1, Nat.le_of_lt_succ m.2, hmExit, hmLeStop, ?_⟩
    exact hStrict
  have hEach : ∀ p : Idx, μ.probOf (EvIdx p) ≤
      2 * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
      (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) := by
    intro ⟨v, ⟨⟨r, d⟩, hrd⟩, ⟨c, hc⟩⟩
    by_cases hCond : paperRefinedCellIsLive R0 c ∧ isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c
    · rcases Finset.mem_biUnion.mp hrd with ⟨r', hr', hd'⟩
      rcases Finset.mem_image.mp hd' with ⟨d', hdMem', hEq⟩
      have hrEq : r' = r := congrArg Prod.fst hEq
      have hdEq : d' = d := congrArg Prod.snd hEq
      subst hrEq; subst hdEq
      rcases hPairParams v hr' hdMem' c hc hCond.1 hCond.2 with
        ⟨B_geom, M_v, M_t, B_raw, B_scale, qSl_min, A_max, B3_rate, U_open, V_max, lam, E_drift,
         hBrawPos, hBsc0, hqSlPos, hB30, hU0, hVpos, hLamPos, hRat, hBrawGe, hQSlLo, hACard, hMv,
         hVarB, hGS, hDU, hBA⟩
      have hSingle := concretePaperSpecFull_band2SubstOpen_single_tail hn3 hR0 hM hDiv80k hC0 huMax heta1
        hDirCap hMSize hnSize hnDir rStop hr' hdMem' v c hCond.1
        hBrawPos hBsc0 hqSlPos hB30 hU0 hVpos hLamPos hHbarSmall hRat hBrawGe hQSlLo hACard hMv
        hVarB hGS hDU hBA
      exact le_trans (μ.probOf_mono (fun ω hE => hE.2.2)) hSingle
    · have h0 : μ.probOf (EvIdx (v, ⟨(r, d), hrd⟩, ⟨c, hc⟩)) = 0 := by
        unfold FinProbSpace.probOf
        refine Finset.sum_eq_zero fun ω _ => ?_
        have hNot : ¬ EvIdx (v, ⟨(r, d), hrd⟩, ⟨c, hc⟩) ω := fun hE => hCond ⟨hE.1, hE.2.1⟩
        rw [if_neg hNot]
      rw [h0]; dsimp only [p_bad]; positivity
  have hCardIdx : (Fintype.card Idx : ℝ) ≤ (n : ℝ) ^ 2 * (4 * ((RB2 : ℝ) ^ 2)) * ((paperRefinedCellFinset R0 M_dir).card : ℝ) := by
    have hEq : (Fintype.card Idx : ℝ) = ((n : ℝ) ^ 2) * (b2Dirs.card : ℝ) * ((paperRefinedCellFinset R0 M_dir).card : ℝ) := by
      dsimp only [Idx]
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]; ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb2DirsCard (by positivity)) (Nat.cast_nonneg _)
  calc μ.probOf (fun ω => prefixStop rSub ω ≤ N ∧ prefixStop rSub ω ≤ prefixStop rStop ω)
      ≤ μ.probOf (fun ω => ∃ p : Idx, EvIdx p ω) := μ.probOf_mono hSubEv
    _ ≤ ∑ p : Idx, μ.probOf (EvIdx p) := μ.probOf_exists_univ_le EvIdx
    _ ≤ ∑ _p : Idx, (2 * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
          (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad)) := Finset.sum_le_sum fun p _ => hEach p
    _ = (Fintype.card Idx : ℝ) * (2 * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
          (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCardIdx (by dsimp only [p_bad]; positivity)

/-! ### 5. Final Combined Actual `I_ext` Rule (`ruleExtActual`) & Complete First-Failure Tail -/

/-- **COMPLETE ACTUAL `I_ext` STOPPING RULE (`ruleExtActual`)**:
    Combines every paper `I_ext` event at `uMax = 165000 = certScheduleBaseActual.uMax`:
    - `ruleExtHighSlopeLineOpen` (all high-slope lines `r > RB2`),
    - `ruleExtFourCycle` and `ruleExtThreeStar` (all off-line 4-cycles and 3-stars),
    - `ruleExtBand2Hazard` (Band-2 deletion hazard `H_{k,2}(v) ≤ C0 * uMax * eta1 * (ln n / n)`),
    - `ruleExtConeJump` (unified off-line cone geometric-blocking cap `≤ n^{0.014 * certEps0}`),
    - `ruleExtBand2CornerGrazing` and `ruleExtBand2SubstOpen` (which together with `ruleGloMacroOpenTrack`
      deterministically enforce `¬ ruleExtBand2LineBound` via `not_ruleExtBand2Parts_implies_not_ruleExtBand2LineBound`!),
    - Plus any finite additional `rExtExtra` (e.g. finite-depth forest pre-extensions if needed by `I_con`/`I_stk`). -/
noncomputable def ruleExtActual {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 eta1 : ℝ)
    (rExtExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ)))) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))) :=
  orFailureRule (ruleExtHighSlopeLineOpen hn R0 M_dir RB2 C0 165000 eta1)
    (orFailureRule (orFailureRule (ruleExtFourCycle R0) (ruleExtThreeStar R0 RB2))
      (orFailureRule (ruleExtBand2Hazard R0 RB2 C0 eta1)
        (orFailureRule (ruleExtConeJump R0)
          (orFailureRule (ruleExtBand2CornerGrazing hn R0 M_dir RB2 C0 165000 eta1)
            (orFailureRule (ruleExtBand2SubstOpen hn R0 M_dir RB2 C0 165000 eta1) rExtExtra)))))

/-- **COMPLETE ACTUAL `I_ext` FIRST-FAILURE TAIL (`concretePaperSpecFull_extActual_firstFailure_tail`)**:
    Discharges EVERY component of `ruleExtActual` directly on
    `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`:
    - `ruleExtHighSlopeLineOpen`, `ruleExtFourCycle`, `ruleExtThreeStar`, `ruleExtConeJump`,
      and `ruleExtBand2CornerGrazing` all decay super-polynomially as `poly(n) * (1/4)^{extMomentOrder n}`!
    - `ruleExtBand2Hazard` decays as `n^{-1000}` (using the deterministic `not_ruleExtBand2Parts_implies_not_ruleExtBand2LineBound`
      discharge of `ruleExtBand2LineBound`!)!
    - `ruleExtBand2SubstOpen` decays as `poly(n) * (2^{D+1} * exp(-R_F) + 2^D * N * 2 * exp(-L_ch))`! -/
theorem concretePaperSpecFull_extActual_firstFailure_tail
    {n R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (hR0 : 0 < R0) (hR0RB2 : R0 ≤ RB2) (hRB2 : 0 < RB2)
    (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    {C0 eta1 : ℝ}
    (hC0_20 : 20 ≤ C0) (hUMaxC0 : 17 * (165000 : ℝ) ≤ C0)
    (hEta : 0 < eta1) (hR0Eta : 200 ≤ (R0 : ℝ) * eta1)
    (hRB2Log : Real.log (RB2 : ℝ) ≤ eta1 * Real.log (n : ℝ))
    (hBand2Sharp : 20 * C0 * 165000 * eta1 * certMass ≤ (1 / 100000 : ℝ) * certEps0)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDir : (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    -- `rStop` covers the standard global & Band-2 sub-rules:
    (hCoversEmpty : ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (pref),
      ¬ rStop k pref →
        ¬ ruleGloOpenLower (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1)
            concreteEmptyThresh k pref)
    (hCoversMacro : ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (pref),
      ¬ rStop k pref → ¬ ruleGloMacroOpenTrack (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1 k pref)
    (hCoversGraz : ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (pref),
      ¬ rStop k pref → ¬ ruleExtBand2CornerGrazing (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1 k pref)
    (hCoversSubst : ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (pref),
      ¬ rStop k pref → ¬ ruleExtBand2SubstOpen (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1 k pref)
    {c_cell c_qRef Q_min p_col_max M_4cyc E_b3 L_ch R_F p_extra : ℝ}
    (hcCell : 0 < c_cell) (hcRef : 0 < c_qRef) (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max)
    (hM40 : 0 ≤ M_4cyc) (hEB3 : 0 ≤ E_b3) (hExpEB3 : Real.exp E_b3 ≤ 3)
    -- Deterministic Band-2 calibration & geometry:
    (hCalGraz :
      48 / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((9 / 100000 : ℝ) * certEps0) ∧
      16 * (extMomentOrder n : ℝ) / ((1 - certGloCoreRelTol) * c_qRef) ≤
        (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) ∧
      (2 * ((paperRefinedCellFinset R0 M_dir).card : ℝ)) * (RB2 : ℝ) *
        ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) ≤ 0.40)
    (hGeomAll : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ {d : ℤ × ℤ}, IsPrimitiveVec d → d ≠ (0, 0) → ∀ v : Fin n × Fin n,
        let hn : 0 < n := by omega
        let lamC : PaperRefinedCell R0 → ℝ := fun c =>
          (165000 : ℝ) * lambdaLine (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
            d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
        (∀ c ∈ unifiedStageActiveCells R0 M_dir (certStageOfStep n k), 0 ≤ lamC c) ∧
        (∑ c ∈ unifiedStageActiveCells R0 M_dir (certStageOfStep n k), lamC c ≤
          (165000 : ℝ) / (rInfVec d : ℝ)) ∧
        (∀ c ∈ unifiedStageActiveCells R0 M_dir (certStageOfStep n k),
          isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c →
          unifiedStagePCell R0 M_dir (certStageOfStep n k) c *
            (((lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) /
              ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) ≤ lamC c / (n : ℝ)))
    (hQCellAll : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1).A_cur k,
        c_cell * ((n : ℝ) ^ 2) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1 k c ≤
          concreteQRef (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1 k c ∧
        c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1 k c)
    (hCal :
      let s := extMomentOrder n
      let M_lv : ℝ := (n : ℝ) ^ ((7 / 1000 : ℝ) * certEps0)
      let K : ℕ := Nat.log 2 (2 * n) + 1
      let C_pl : ℝ := (8 / c_cell) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0))
      let W₁ : ℝ := 1000 * C_pl ^ 2 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ)
      let W₂ : ℝ := 2 * Real.sqrt 2 * C_pl * (tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 8)
      let h_site_max : ℝ := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))
      2 * n ≤ 2 ^ K ∧
      (s : ℝ) < M_lv ∧
      W₁ / (M_lv - (s : ℝ)) ≤ 1 / 4 ∧
      W₂ / (M_lv - (s : ℝ)) ≤ 1 / 4 ∧
      3 * M_lv * (1 + 8 * M_lv) ≤ (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) ∧
      (((s * 2 : ℕ) : ℝ) * (((s * 3 : ℕ) : ℝ) * h_site_max)) ≤ 1 ∧
      ((Nat.floor (certMass * (n : ℝ)) : ℝ) *
        ((((s * 3 : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ 1 ∧
      1 + 4 * M_lv ≤ (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))
    (hHbarSmall : (3 * (165000 : ℝ)) / ((R0 : ℝ) * (n : ℝ)) ≤ 1 / 10 ∧
      ((1 + (3 * (165000 : ℝ)) / ((R0 : ℝ) * (n : ℝ))) ^ (Nat.floor (certMass * (n : ℝ)))) ≤ 101 / 100)
    -- Unified stopping-event guarantees on `j < prefixStop rStop ω`:
    (hGoodAll : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      ∀ ω, j < prefixStop rStop ω →
        let hn : 0 < n := by omega
        let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 165000 eta1
        let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
        st.aborted = false ∧
        (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
        0 ≤ spec.hLowMax j ∧
        (∀ v, 0 ≤ spec.pSub j v ∧ spec.hLowMax j + spec.pSub j v ≤ 1) ∧
        (∀ z, (∑ c ∈ spec.A_cur j,
            if z ∈ st.openSet ∩ spec.cellPts c then
              spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
            else 0) ≤ extPStep hn R0 M_dir RB2 C0 165000 eta1 c_cell j z) ∧
        (∀ u v : Fin n × Fin n, u ≠ v →
          RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
            (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
        (∀ u v : Fin n × Fin n, u ≠ v → u ∈ st.openSet → v ∈ st.openSet →
          ((allFourCycleMidpoints R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc))
    -- Unified Band-3 + `pSub` site-hazard lower tracking `h_lo`:
    (h_lo : ℕ → (Fin n × Fin n) → ℝ)
    (hh0 : ∀ j < Nat.floor (certMass * (n : ℝ)), ∀ u, 0 ≤ h_lo j u)
    (hhMax : ∀ j < Nat.floor (certMass * (n : ℝ)), ∀ u,
      h_lo j u ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))
    (hHazB3 : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
      (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      j < prefixStop rStop ω →
      let hn : 0 < n := by omega
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 165000 eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      ∀ u ∈ st.openSet, h_lo j u ≤ band3DelProb spec j st u + pSubLive spec j u)
    (hCancel : ∀ (j : ℕ) (_hj : j < Nat.floor (certMass * (n : ℝ)))
      (c : PaperRefinedCell R0),
      c ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1).A_cur j →
      ∀ z ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c,
        Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)) ≤
          Real.exp E_b3 *
            Real.exp (20 * C0 * 165000 * eta1 * ((j : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1 j c)
    (hLiveBeforeActive : ∀ (k : ℕ) (hk : k < Nat.floor (certMass * (n : ℝ)))
      (c : PaperRefinedCell R0),
      c ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1).A_cur k →
      ∀ j < k, ∀ v ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c,
        v ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 165000 eta1).livePts j)
    -- Band-2 substantial-cell Freedman / drift parameters:
    (hSubstParams : Band2SubstParamsValid (by omega : 0 < n) (R0 := R0) (M_dir := M_dir) (RB2 := RB2)
      C0 165000 eta1 rStop L_ch R_F)
    -- Optional additional `rExtExtra` tail (set `rExtExtra := fun _ _ => False`, `p_extra := 0` if none):
    (hExtraTail :
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 165000 eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.probOf (fun ω => prefixStop rExtExtra ω ≤ N ∧ prefixStop rExtExtra ω ≤ prefixStop rStop ω) ≤ p_extra) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 165000 eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let rExt := ruleExtActual hn R0 M_dir RB2 C0 eta1 rExtExtra
    let s := extMomentOrder n
    let p_bad : ℝ := 2 * Real.exp (-L_ch)
    μ.probOf (fun ω => prefixStop rExt ω ≤ N ∧ prefixStop rExt ω ≤ prefixStop rStop ω) ≤
      ((N : ℝ) * ((n : ℝ) ^ 4) * ((paperRefinedCellFinset R0 M_dir).card : ℝ) * Real.exp 1 +
       ((N + 1 : ℕ) : ℝ) * (((n : ℝ) ^ 4) + ((n : ℝ) ^ 6)) * Real.exp 2 +
       ((N + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 6) * Real.exp 2 +
       (N : ℝ) * ((n : ℝ) ^ 2) * (4 * ((RB2 : ℝ) ^ 2)) * ((paperRefinedCellFinset R0 M_dir).card : ℝ) * Real.exp 1) *
        ((1 / 4 : ℝ) ^ s) +
      Real.exp (-1000 * Real.log (n : ℝ)) +
      ((n : ℝ) ^ 2 * (4 * ((RB2 : ℝ) ^ 2)) * ((paperRefinedCellFinset R0 M_dir).card : ℝ)) *
        (2 * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
         (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad)) + p_extra := by
  intro hn N spec μ rExt s p_bad
  have hPair1 : ((N : ℝ) * (((s : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ 1 := by
    have h1 := hCal.2.2.2.2.2.2.1
    have hs13 : (s : ℝ) ≤ ((s * 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ s * 3)
    have hSq := pow_le_pow_left₀ (Nat.cast_nonneg _) hs13 2
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSq (by positivity))
      (Nat.cast_nonneg _)) h1
  -- Piece 1: `ruleExtHighSlopeLineOpen`
  have hTail1 :
      μ.probOf (fun ω => prefixStop (ruleExtHighSlopeLineOpen hn R0 M_dir RB2 C0 165000 eta1) ω ≤ N ∧
        prefixStop (ruleExtHighSlopeLineOpen hn R0 M_dir RB2 C0 165000 eta1) ω ≤ prefixStop rStop ω) ≤
      ((N : ℝ) * ((n : ℝ) ^ 4) * ((paperRefinedCellFinset R0 M_dir).card : ℝ) * Real.exp 1) * ((1 / 4 : ℝ) ^ s) := by
    have hH := concretePaperSpecFull_highSlopeLine_open_firstFailure_tail hn3 R0 M_dir RB2 hR0RB2 hRB2
      C0 165000 eta1 rStop hQPos hColNN hM40 hEB3 hExpEB3
      (fun j hj ω hI => by
        rcases hGoodAll j hj ω hI with ⟨hNA, hQGe, hLow0, hSubAll, _, hColAll, hM4All⟩
        exact ⟨hNA, hQGe, hLow0, hSubAll, hColAll, hM4All⟩)
      (fun k hk c hc => by
        refine ⟨fun j v => hLowLive spec j v + h_lo j v, ?_, ?_⟩
        · intro j hj ω hI; dsimp only; intro v _ hvO
          linarith only [hHazB3 j (lt_trans hj hk) ω hI v hvO]
        · intro v hvC
          have hSumLow : (∑ j ∈ Finset.range k, hLowLive spec j v) =
              20 * C0 * 165000 * eta1 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ) := by
            have hEach : ∀ j ∈ Finset.range k,
                hLowLive spec j v = (20 * C0 * 165000 * eta1 * Real.log (n : ℝ)) / (n : ℝ) := fun j hj => by
              unfold hLowLive; rw [if_pos (hLiveBeforeActive k hk c hc j (Finset.mem_range.mp hj) v hvC)]; rfl
            rw [Finset.sum_congr rfl hEach, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          rw [Finset.sum_add_distrib, neg_add, Real.exp_add, hSumLow]
          have hCanc := hCancel k hk c hc v hvC
          have hMul := mul_le_mul_of_nonneg_left hCanc
            (Real.exp_pos (-(20 * C0 * 165000 * eta1 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ)))).le
          have hCancel1 :
              Real.exp (-(20 * C0 * 165000 * eta1 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ))) *
                Real.exp (20 * C0 * 165000 * eta1 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          have hInv : Real.exp (-(20 * C0 * 165000 * eta1 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ))) *
              (Real.exp E_b3 *
                Real.exp (20 * C0 * 165000 * eta1 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) *
                concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 165000 eta1 k c) =
              Real.exp E_b3 *
                concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 165000 eta1 k c := by
            linear_combination
              (Real.exp E_b3 * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 165000 eta1 k c) * hCancel1
          linarith only [hMul, hInv])
    have hExp1 : Real.exp ((N : ℝ) * (((s : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr hPair1
    calc _ ≤ ((N : ℝ) * ((n : ℝ) ^ 4) * ((paperRefinedCellFinset R0 M_dir).card : ℝ)) *
              (Real.exp ((N : ℝ) * (((s : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) * ((1 / 4 : ℝ) ^ s)) := hH
      _ ≤ ((N : ℝ) * ((n : ℝ) ^ 4) * ((paperRefinedCellFinset R0 M_dir).card : ℝ)) *
            (Real.exp 1 * ((1 / 4 : ℝ) ^ s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hExp1 (by positivity)) (by positivity)
      _ = _ := by ring
  -- Piece 2: `ruleExtFourCycle ∨ ruleExtThreeStar`
  have hTail2 := concretePaperSpecFull_fourCycle_and_threeStar_firstFailure_tail hn3 R0 M_dir RB2 hR0RB2
    C0 165000 eta1 (by linarith) (by norm_num) hEta.le hBand2Sharp rStop hcCell hQPos hColNN hM40 hExpEB3
    ⟨hCal.1, hCal.2.1, hCal.2.2.1, hCal.2.2.2.1, hCal.2.2.2.2.1, hCal.2.2.2.2.2.1, hCal.2.2.2.2.2.2.1⟩
    (fun j hj ω hI => by
      rcases hGoodAll j hj ω hI with ⟨hNA, hQGe, hLow0, hSubAll, hPStep, hColAll, hM4All⟩
      exact ⟨hNA, hQGe, fun u => by linarith [(hSubAll u).2], hPStep,
        fun u _ v _ huv hHS => hColAll u v huv hHS,
        fun u hu v hv huv => hM4All u v huv hu hv⟩)
    h_lo hh0 hhMax hHazB3 hCancel
  -- Piece 3: `ruleExtBand2Hazard` (using deterministic discharge of `ruleExtBand2LineBound`!)
  have hCoversB2Line : ∀ (k : Fin (N + 1)) (pref), ¬ rStop k pref →
      ¬ ruleExtBand2LineBound spec R0 RB2 ((21 / 10 : ℝ) * 165000) k pref := fun k pref hNR =>
    not_ruleExtBand2Parts_implies_not_ruleExtBand2LineBound hn3 R0 M_dir RB2 hR0 hcCell hcRef
      hCalGraz hGeomAll hQCellAll (hCoversMacro k pref hNR) (hCoversGraz k pref hNR) (hCoversSubst k pref hNR)
  have hTail3 := concretePaperSpecFull_band2Hazard_firstFailure_tail (by omega : 1 < n) hR0 hRB2 M_dir
    hC0_20 (by norm_num) hUMaxC0 hEta hR0Eta hRB2Log rStop hCoversEmpty hCoversB2Line
  -- Piece 4: `ruleExtConeJump`
  have hTail4 := concretePaperSpecFull_coneJump_firstFailure_tail hn3 R0 M_dir RB2 hR0RB2
    C0 165000 eta1 (by linarith) (by norm_num) hEta.le hBand2Sharp rStop hcCell hQPos hColNN hM40 hExpEB3
    ⟨hCal.2.1, hCal.2.2.2.1, hCal.2.2.2.2.2.2.2, hCal.2.2.2.2.2.1, hCal.2.2.2.2.2.2.1⟩
    (fun j hj ω hI => by
      rcases hGoodAll j hj ω hI with ⟨hNA, hQGe, hLow0, hSubAll, hPStep, hColAll, hM4All⟩
      exact ⟨hNA, hQGe, fun u => by linarith [(hSubAll u).2], hPStep,
        fun u _ v _ huv hHS => hColAll u v huv hHS,
        fun u hu v hv huv => hM4All u v huv hu hv⟩)
    h_lo hh0 hhMax hHazB3 hCancel
  -- Piece 5: `ruleExtBand2CornerGrazing`
  have hTail5 := concretePaperSpecFull_band2CornerGrazing_firstFailure_tail hn3 R0 M_dir RB2 hR0 hR0RB2
    C0 165000 eta1 (by linarith) (by norm_num) hEta.le hBand2Sharp rStop hQPos hColNN hM40 hExpEB3 hPair1
    (fun j hj ω hI => by
      rcases hGoodAll j hj ω hI with ⟨hNA, hQGe, hLow0, hSubAll, _, hColAll, hM4All⟩
      exact ⟨hNA, hQGe, fun u => by linarith [(hSubAll u).2],
        fun u _ v _ huv hHS => hColAll u v huv hHS,
        fun u hu v hv huv => hM4All u v huv hu hv⟩)
    h_lo hh0 hhMax hHazB3 hCancel
  -- Piece 6: `ruleExtBand2SubstOpen`
  have hTail6 := concretePaperSpecFull_band2SubstOpen_firstFailure_tail hn3 hR0 hM hDiv80k
    (by linarith) (by norm_num) hEta.le hDirCap hMSize hnSize hnDir rStop hHbarSmall hSubstParams
  -- Combine all 7 pieces via `probOf_prefixStop_or_firstFailure_le`!
  let r67 := orFailureRule (ruleExtBand2SubstOpen hn R0 M_dir RB2 C0 165000 eta1) rExtExtra
  let r567 := orFailureRule (ruleExtBand2CornerGrazing hn R0 M_dir RB2 C0 165000 eta1) r67
  let r4567 := orFailureRule (ruleExtConeJump R0) r567
  let r34567 := orFailureRule (ruleExtBand2Hazard R0 RB2 C0 eta1) r4567
  let r234567 := orFailureRule (orFailureRule (ruleExtFourCycle R0) (ruleExtThreeStar R0 RB2)) r34567
  have hS1 := probOf_prefixStop_or_firstFailure_le μ (ruleExtHighSlopeLineOpen hn R0 M_dir RB2 C0 165000 eta1) r234567 rStop
  have hS2 := probOf_prefixStop_or_firstFailure_le μ (orFailureRule (ruleExtFourCycle R0) (ruleExtThreeStar R0 RB2)) r34567 rStop
  have hS3 := probOf_prefixStop_or_firstFailure_le μ (ruleExtBand2Hazard R0 RB2 C0 eta1) r4567 rStop
  have hS4 := probOf_prefixStop_or_firstFailure_le μ (ruleExtConeJump R0) r567 rStop
  have hS5 := probOf_prefixStop_or_firstFailure_le μ (ruleExtBand2CornerGrazing hn R0 M_dir RB2 C0 165000 eta1) r67 rStop
  have hS6 := probOf_prefixStop_or_firstFailure_le μ (ruleExtBand2SubstOpen hn R0 M_dir RB2 C0 165000 eta1) rExtExtra rStop
  dsimp only [rExt, ruleExtActual]
  dsimp only [r234567, r34567, r4567, r567, r67] at hS1 hS2 hS3 hS4 hS5 hS6
  dsimp only at hTail1 hTail2 hTail3 hTail4 hTail5 hTail6 hExtraTail
  linarith only [hS1, hS2, hS3, hS4, hS5, hS6, hTail1, hTail2, hTail3, hTail4, hTail5, hTail6, hExtraTail]

end NoThreeInLine.Closure
