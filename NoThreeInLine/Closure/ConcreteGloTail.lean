import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteSiteSurvival

/-!
# Concrete Section 4.3 `2^D`-State Metzler Drift, `ℓ₁`-Contraction, and Global Open-Site Tracking Tail (`I_glo`)

Directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` (ZERO `sorry`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Canonical Band-1 Line Map & `2^D`-State Partition (`band1LineOfPtDir`, `siteStateSig`,
   `stateLabeledOpenSet`, `concreteStateQRef`)**:
   - Maps every `(d : PaperBand1DirIdx R0, v : Fin n × Fin n)` to the unique Band-1 line passing
     through `v` in direction `d`, proving `band1CloseSet` is its exact image on `1`-state bits;
   - Proves site-independence of `spec.targetRate k` inside every `PaperRefinedCell R0`;
   - Defines `band1SigProbStep` and `concreteStateQRef` and proves `∑ σ, concreteStateQRef = concreteQRef`.
2. **Exact One-Step `2^D`-State Conditional Transition & Metzler Drift Bounds
   (`fullThreeBandKernel_oneStep_stateLabeled_drift_bounds`)**:
   - Proves exact two-sided conditional expectation bounds for `|V_{k+1}^{(σ)} ∩ A| - |V_k^{(σ)} ∩ A|`
     directly from `ConcreteSiteSurvival.fullThreeBandKernel_oneStep_siteDel_upper_exact`,
     `_lower_exact`, and `ConcreteStoppingRules.fullThreeBandKernel_oneStep_lineBump_eq_target`,
     where BOTH `band2DelProb` AND site-dependent `α'_disc(t_k, v)` cancel identically against
     `pThinOfState` and `pSub`, yielding the exact Section 4.3 `2^D`-state Metzler operator plus
     `-(H_k^{low,max} + barAlpha'_disc(t_k, c) * (ln n / n))`!
3. **Exact `ℓ₁`-Contraction of the `2^D`-State Metzler Operator (`metzlerOp_l1_contraction`) &
   Multivariate Product-Rule Euler Error (`band1SigProbStep_euler_err`)**:
   - Proves `∑_σ |metzlerOp r u σ| ≤ ∑_σ |u σ|` (ZERO exponential Gronwall blowup!) and deduces the
     linear-in-`|D|` Doob comparison `metzler_2D_doob_l1_bound`;
   - Proves the exact one-step Euler discretization error of `band1SigProbStep` vs `metzlerOp`
     via `beta0_euler_error_load` and a clean induction-based product-rule Taylor lemma.
4. **Concrete Doob-Martingale Freedman Concentration (`concretePaperSpecFull_stateLabeled_tracking_tail`,
   `concretePaperSpecFull_globalOpen_tracking_tail`) & Deterministic Elimination of `ruleGloOpenLower`
   and `ruleGloBand1Slack` (`prefixStop_glo_core_rules_redundant_of_tracking`)**:
   - Wires the normalized `2^D`-state Doob martingale through `stopped_freedman_firstFailure_bound`
     and `metzler_2D_doob_l1_bound` to control BOTH `∑_σ |V_k^{(σ)}(c) - q_k^{(σ)}(c)|` and
     `| |V_k(c)| - concreteQRef k c |` directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process NoThreeInLine.Prob
open NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Canonical Band-1 Line Map, `2^D`-State Signature Partition, and Closed-Form `2^D`-State Reference -/

/-- Exact intercept range bound for any `d : PaperBand1DirIdx R0` and lattice site `v : Fin n × Fin n`. -/
lemma paperBand1InterceptInt_mem_Icc {n R0 : ℕ} (d : PaperBand1DirIdx R0) (v : Fin n × Fin n) :
    paperBand1InterceptInt d.1 (v.1.1 : ℤ) (v.2.1 : ℤ) ∈
      Finset.Icc (-(2 * (R0 : ℤ) * (n : ℤ))) (2 * (R0 : ℤ) * (n : ℤ)) := by
  have hdMem : d.1 ∈ paperBand1DirFinset R0 := d.2
  have hdBox := (Finset.mem_filter.mp hdMem).1
  have hdDir : isPaperBand1Dir R0 d.1 := (Finset.mem_filter.mp hdMem).2
  rcases Finset.mem_product.mp hdBox with ⟨h1, h2⟩
  rw [Finset.mem_Icc] at h1 h2
  have hR1 : 1 ≤ R0 := by
    rcases hdDir with ⟨h1R, _⟩ | ⟨_, h1r, hrR, _, _⟩
    · exact h1R
    · exact le_trans h1r hrR
  have hx0 : (0 : ℤ) ≤ (v.1.1 : ℤ) := Nat.cast_nonneg _
  have hxN : (v.1.1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast le_of_lt v.1.2
  have hy0 : (0 : ℤ) ≤ (v.2.1 : ℤ) := Nat.cast_nonneg _
  have hyN : (v.2.1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast le_of_lt v.2.2
  have hR1Z : (1 : ℤ) ≤ (R0 : ℤ) := by exact_mod_cast hR1
  have hn0 : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg _
  rw [Finset.mem_Icc]
  unfold paperBand1InterceptInt
  split_ifs
  · constructor <;> nlinarith
  · constructor <;> nlinarith
  · have hP1 : -((R0 : ℤ) * (n : ℤ)) ≤ d.1.2 * (v.1.1 : ℤ) ∧ d.1.2 * (v.1.1 : ℤ) ≤ (R0 : ℤ) * (n : ℤ) := by
      constructor <;> nlinarith [h2.1, h2.2, hx0, hxN]
    have hP2 : -((R0 : ℤ) * (n : ℤ)) ≤ d.1.1 * (v.2.1 : ℤ) ∧ d.1.1 * (v.2.1 : ℤ) ≤ (R0 : ℤ) * (n : ℤ) := by
      constructor <;> nlinarith [h1.1, h1.2, hy0, hyN]
    constructor <;> linarith

/-- Unique canonical Band-1 line `L_d(v)` passing through lattice point `v` in direction `d`. -/
noncomputable def band1LineOfPtDir {n R0 : ℕ} (d : PaperBand1DirIdx R0) (v : Fin n × Fin n) :
    PaperBand1LineIdx n R0 :=
  ⟨(d.1, paperBand1InterceptInt d.1 (v.1.1 : ℤ) (v.2.1 : ℤ)),
    Finset.mem_product.mpr ⟨d.2, paperBand1InterceptInt_mem_Icc d v⟩⟩

lemma band1LineOfPtDir_dir {n R0 : ℕ} (d : PaperBand1DirIdx R0) (v : Fin n × Fin n) :
    (band1LineOfPtDir d v).dir = d.1 := rfl

lemma band1LineOfPtDir_dirIdx {n R0 : ℕ} (d : PaperBand1DirIdx R0) (v : Fin n × Fin n) :
    (band1LineOfPtDir d v).dirIdx = d := Subtype.ext rfl

lemma mem_latticeLinePts_band1LineOfPtDir {n R0 : ℕ} (d : PaperBand1DirIdx R0) (v : Fin n × Fin n) :
    v ∈ latticeLinePts (band1LineOfPtDir d v).dir (band1LineOfPtDir d v).toLatticeIntercept := by
  rw [paperBand1Line_mem_iff]
  rfl

lemma mem_latticeLinePts_iff_eq_band1LineOfPtDir {n R0 : ℕ}
    (l : PaperBand1LineIdx n R0) (v : Fin n × Fin n) :
    v ∈ latticeLinePts l.dir l.toLatticeIntercept ↔ l = band1LineOfPtDir l.dirIdx v := by
  constructor
  · intro hv
    have hInt := (paperBand1Line_mem_iff l v).mp hv
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact hInt.symm
  · intro hEq
    rw [hEq]
    exact mem_latticeLinePts_band1LineOfPtDir l.dirIdx v

lemma band1LineOfPtDir_injective {n R0 : ℕ} (v : Fin n × Fin n) :
    Function.Injective (fun d : PaperBand1DirIdx R0 => band1LineOfPtDir d v) := by
  intro d₁ d₂ h
  have hDir := congrArg PaperBand1LineIdx.dirIdx h
  simpa [band1LineOfPtDir_dirIdx] using hDir

/-- `2^D`-state Band-1 occupancy signature of an open site `v`: `σ d = true` iff line `L_d(v)` has state `1`. -/
abbrev Band1StateSig (R0 : ℕ) := PaperBand1DirIdx R0 → Bool

/-- Current `2^D`-state Band-1 signature of site `v` in state `st`. -/
noncomputable def siteStateSig {n R0 : ℕ} (st : FullProcessState n (PaperBand1LineIdx n R0))
    (v : Fin n × Fin n) : Band1StateSig R0 :=
  fun d => decide (st.lineState (band1LineOfPtDir d v) = 1)

/-- State-labeled open subset `V_k^{(σ)} ∩ A` of sites in `st.openSet ∩ A` with Band-1 signature `σ`. -/
noncomputable def stateLabeledOpenSet {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0) : Finset (Fin n × Fin n) :=
  (st.openSet ∩ A).filter (fun v => siteStateSig st v = σ)

lemma sum_stateLabeledOpenSet_card {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (A : Finset (Fin n × Fin n)) :
    (∑ σ : Band1StateSig R0, ((stateLabeledOpenSet st A σ).card : ℝ)) =
      ((st.openSet ∩ A).card : ℝ) := by
  have hNat : (∑ σ : Band1StateSig R0, (stateLabeledOpenSet st A σ).card) =
      (st.openSet ∩ A).card := by
    unfold stateLabeledOpenSet
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ⟨siteStateSig st v, hv, rfl⟩⟩
    · intro σ₁ _ σ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  exact_mod_cast hNat

/-- On `concretePaperSpecFull`, `band1CloseSet spec st v` is the exact image of `{d | siteStateSig st v d = true}`
    under the injective map `d ↦ band1LineOfPtDir d v`! -/
lemma band1CloseSet_concrete_eq_image {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (st : FullProcessState n (PaperBand1LineIdx n R0)) (v : Fin n × Fin n) :
    band1CloseSet (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st v =
      (Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = true)).image
        (fun d => band1LineOfPtDir d v) := by
  ext l
  simp only [band1CloseSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hSt1, hvL⟩
    have hEq : l = band1LineOfPtDir l.dirIdx v :=
      (mem_latticeLinePts_iff_eq_band1LineOfPtDir l v).mp hvL
    refine ⟨l.dirIdx, ?_, hEq.symm⟩
    unfold siteStateSig
    rw [← hEq]
    exact decide_eq_true hSt1
  · rintro ⟨d, hdTrue, rfl⟩
    unfold siteStateSig at hdTrue
    exact ⟨of_decide_eq_true hdTrue, mem_latticeLinePts_band1LineOfPtDir d v⟩

/-- Exact site-independence of `spec.targetRate k` on every refined cell `c : PaperRefinedCell R0`! -/
lemma concretePaperSpecFull_targetRate_on_cell {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (k : ℕ) (c : PaperRefinedCell R0) {v : Fin n × Fin n}
    (hv : v ∈ paperRefinedCellPts hn R0 M_dir c) (d : PaperBand1DirIdx R0) :
    (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate k (band1LineOfPtDir d v) =
      band1BlockTargetRate M_dir n k d.1 (c.band1Band d) := by
  have hBand : c.band1Band (band1LineOfPtDir d v).dirIdx =
      Int.ediv ((band1LineOfPtDir d v).paperIntercept * (M_dir : ℤ)) (n : ℤ) :=
    paperRefinedCellPts_band_eq_on_line hn R0 M_dir (band1LineOfPtDir d v) c
      (mem_latticeLinePts_band1LineOfPtDir d v) hv
  rw [band1LineOfPtDir_dirIdx] at hBand
  exact concreteTargetRateGen_eq_on_block (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    (certStageOfStep n) M_dir n R0 k rfl hBand.symm

/-- Exact site-independence of `∑ l ∈ band1CloseSet spec st v, spec.targetRate k l` given `siteStateSig st v`! -/
lemma sum_band1CloseSet_targetRate_on_cell {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c : PaperRefinedCell R0) {v : Fin n × Fin n}
    (hv : v ∈ paperRefinedCellPts hn R0 M_dir c) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    (∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) =
      ∑ d : PaperBand1DirIdx R0,
        if siteStateSig st v d = true then band1BlockTargetRate M_dir n k d.1 (c.band1Band d) else 0 := by
  intro spec
  rw [band1CloseSet_concrete_eq_image hn R0 M_dir RB2 C0 uMax eta1 st v]
  rw [Finset.sum_image (fun d₁ _ d₂ _ h => band1LineOfPtDir_injective v h)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : siteStateSig st v d = true
  · rw [if_pos hd, if_pos hd]
    exact concretePaperSpecFull_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 k c hv d
  · rw [if_neg hd, if_neg hd]

/-- Closed-form Section 4.3 `2^D`-state Band-1 product probability `∏_d β_d^{(σ(d))}(t_k, b_d(c))`. -/
noncomputable def band1SigProbStepGen (stageFn valFn : ℕ → ℕ → ℕ)
    (stageOfStep : ℕ → Fin 10594) {R0 : ℕ} (M_dir n k : ℕ)
    (c : PaperRefinedCell R0) (σ : Band1StateSig R0) : ℝ :=
  ∏ d : PaperBand1DirIdx R0,
    if σ d then band1Beta1StepGen stageFn valFn stageOfStep M_dir n k d.1 (c.band1Band d)
    else band1Beta0StepGen stageFn valFn stageOfStep M_dir n k d.1 (c.band1Band d)

/-- Concrete `cert_M400_g2.5.txt` `2^D`-state Band-1 product probability. -/
noncomputable def band1SigProbStep {R0 : ℕ} (M_dir n k : ℕ)
    (c : PaperRefinedCell R0) (σ : Band1StateSig R0) : ℝ :=
  band1SigProbStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    (certStageOfStep n) M_dir n k c σ

/-- Closed-form Section 4.3 `2^D`-state open-site reference count `q_k^{(σ)}(c)`. -/
noncomputable def concreteStateQRefGen (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (stageOfStep : ℕ → Fin 10594) {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (k : ℕ) (c : PaperRefinedCell R0) (σ : Band1StateSig R0) : ℝ :=
  ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) *
    band1SigProbStepGen stageFn valFn stageOfStep M_dir n k c σ *
    concreteQSlHatGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 C0 uMax eta1 k c

/-- Concrete `cert_M400_g2.5.txt` `2^D`-state open-site reference count `q_k^{(σ)}(c)`. -/
noncomputable def concreteStateQRef {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (k : ℕ) (c : PaperRefinedCell R0) (σ : Band1StateSig R0) : ℝ :=
  concreteStateQRefGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
    (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c σ

lemma band1SigProbStepGen_zero (stageFn valFn : ℕ → ℕ → ℕ)
    (stageOfStep : ℕ → Fin 10594) {R0 : ℕ} (M_dir n : ℕ)
    (c : PaperRefinedCell R0) (σ : Band1StateSig R0) :
    band1SigProbStepGen stageFn valFn stageOfStep M_dir n 0 c σ =
      if σ = (fun _ => false) then (1 : ℝ) else 0 := by
  unfold band1SigProbStepGen band1Beta1StepGen band1Beta0StepGen
  simp_rw [band1CumLoadStepGen_zero, band1ParamOfLoad_zero]
  have hB0 : beta0Of 0 = 1 := by unfold beta0Of; simp
  have hB1 : beta1Of 0 = 0 := by unfold beta1Of; simp
  simp_rw [hB0, hB1]
  by_cases hAll : σ = (fun _ => false)
  · rw [if_pos hAll]
    refine Finset.prod_eq_one fun d _ => ?_
    rw [hAll]; simp
  · rw [if_neg hAll]
    have hEx : ∃ d : PaperBand1DirIdx R0, σ d = true := by
      by_contra hNo
      apply hAll; funext d
      cases hd : σ d
      · rfl
      · exact (hNo ⟨d, hd⟩).elim
    rcases hEx with ⟨d₀, hd₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ d₀) (by simp [hd₀])

/-- Exact partition of unity across all `2^D` states:
    `∑_σ band1SigProbStepGen k c σ = ∏_d band1BetaTotStepGen k d (c.band1Band d)`! -/
theorem sum_band1SigProbStepGen_eq_prod (stageFn valFn : ℕ → ℕ → ℕ)
    (stageOfStep : ℕ → Fin 10594) {R0 : ℕ} (M_dir n k : ℕ) (c : PaperRefinedCell R0) :
    (∑ σ : Band1StateSig R0, band1SigProbStepGen stageFn valFn stageOfStep M_dir n k c σ) =
      ∏ d : PaperBand1DirIdx R0,
        band1BetaTotStepGen stageFn valFn stageOfStep M_dir n k d.1 (c.band1Band d) := by
  unfold band1SigProbStepGen
  rw [sum_boolFun_prod (fun (d : PaperBand1DirIdx R0) (b : Bool) =>
    if b then band1Beta1StepGen stageFn valFn stageOfStep M_dir n k d.1 (c.band1Band d)
    else band1Beta0StepGen stageFn valFn stageOfStep M_dir n k d.1 (c.band1Band d))]
  refine Finset.prod_congr rfl fun d _ => ?_
  simp only [↓reduceIte, Bool.false_eq_true]
  unfold band1Beta1StepGen band1Beta0StepGen band1BetaTotStepGen beta1Of beta0Of betaTotOf
  ring

/-- Exact sum of `concreteStateQRefGen` over all `2^D` signatures recovers `concreteQRefGen`! -/
theorem sum_concreteStateQRefGen_eq_concreteQRefGen (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (stageOfStep : ℕ → Fin 10594) {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (k : ℕ) (c : PaperRefinedCell R0) :
    (∑ σ : Band1StateSig R0,
        concreteStateQRefGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 C0 uMax eta1 k c σ) =
      concreteQRefGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 C0 uMax eta1 k c := by
  unfold concreteStateQRefGen concreteQRefGen concreteQHatGen
  rw [← Finset.sum_mul, ← Finset.mul_sum,
      sum_band1SigProbStepGen_eq_prod stageFn valFn stageOfStep M_dir n k c, mul_assoc]

theorem sum_concreteStateQRef_eq_concreteQRef {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (k : ℕ) (c : PaperRefinedCell R0) :
    (∑ σ : Band1StateSig R0, concreteStateQRef hn R0 M_dir RB2 C0 uMax eta1 k c σ) =
      concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c :=
  sum_concreteStateQRefGen_eq_concreteQRefGen _ _ _ _ hn R0 M_dir RB2 C0 uMax eta1 k c

/-! ### 2. Exact One-Step `2^D`-State Conditional Transition Probabilities & Metzler Drift -/

/-- Partial order on `2^D` signatures: `τ ≤ σ` iff every `1`-bit of `τ` remains `1` in `σ`. -/
def sigLe {R0 : ℕ} (τ σ : Band1StateSig R0) : Prop :=
  ∀ d : PaperBand1DirIdx R0, τ d = true → σ d = true

/-- Set of directions flipped from `0` (`false`) to `1` (`true`) between `τ` and `σ`. -/
noncomputable def sigFlipSet {R0 : ℕ} (τ σ : Band1StateSig R0) : Finset (PaperBand1DirIdx R0) :=
  Finset.univ.filter (fun d => τ d = false ∧ σ d = true)

/-- Exact trajectory-level characterization of `siteStateSig` evolution along any positive-probability step:
    if `FullBand1Invariant spec st` and `FullBand1Invariant spec next` and `v ∈ next.openSet` with
    `(st.lineState l).1 ≤ (next.lineState l).1` for every Band-1 line `l`, then:
    1. Every `1`-bit of `siteStateSig st v` stays `1`;
    2. Every `0`-bit `d` flips to `1` iff `next.lineState (L_d(v)) = bumpLineState (st.lineState (L_d(v)))`! -/
lemma siteStateSig_next_char {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    {st next : FullProcessState n (PaperBand1LineIdx n R0)} {v : Fin n × Fin n}
    (hInvSt : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st)
    (hInvNext : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) next)
    (hMono : ∀ l : PaperBand1LineIdx n R0, (st.lineState l).1 ≤ (next.lineState l).1)
    (hvSt : v ∈ st.openSet) (hvNext : v ∈ next.openSet)
    (d : PaperBand1DirIdx R0) :
    let l := band1LineOfPtDir d v
    (st.lineState l).1 < 2 ∧
    (siteStateSig st v d = true → siteStateSig next v d = true) ∧
    (siteStateSig st v d = false →
      (siteStateSig next v d = true ↔ next.lineState l = bumpLineState (st.lineState l))) := by
  intro l
  have hvL : v ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).linePts l :=
    mem_latticeLinePts_band1LineOfPtDir d v
  have hStNe2 : st.lineState l ≠ 2 := fun h2 =>
    Finset.disjoint_left.mp (hInvSt.1 l h2) hvSt hvL
  have hNextNe2 : next.lineState l ≠ 2 := fun h2 =>
    Finset.disjoint_left.mp (hInvNext.1 l h2) hvNext hvL
  have hStLt2 : (st.lineState l).1 < 2 := by
    have hLt3 := (st.lineState l).2
    have hValNe2 : (st.lineState l).1 ≠ 2 := fun h => hStNe2 (Fin.ext h)
    omega
  have hNextLt2 : (next.lineState l).1 < 2 := by
    have hLt3 := (next.lineState l).2
    have hValNe2 : (next.lineState l).1 ≠ 2 := fun h => hNextNe2 (Fin.ext h)
    omega
  refine ⟨hStLt2, ?_, ?_⟩
  · intro hT
    have hSt1 : st.lineState l = 1 := of_decide_eq_true hT
    have hGe1 : 1 ≤ (next.lineState l).1 := by
      have := hMono l; rw [hSt1] at this; exact this
    have hNext1 : next.lineState l = 1 := Fin.ext (by omega)
    exact decide_eq_true hNext1
  · intro hF
    have hStNe1 : st.lineState l ≠ 1 := fun h1 => by
      have : siteStateSig st v d = true := decide_eq_true h1
      rw [hF] at this; cases this
    have hSt0 : st.lineState l = 0 := Fin.ext (by
      have hValNe1 : (st.lineState l).1 ≠ 1 := fun h => hStNe1 (Fin.ext h)
      omega)
    have hBump0 : bumpLineState (st.lineState l) = 1 := by
      rw [hSt0]; unfold bumpLineState; decide
    unfold siteStateSig
    rw [hBump0]
    change decide (next.lineState l = 1) = true ↔ next.lineState l = 1
    simp

/-- Exact support characterization of `fullThreeBandTrans`: every positive-probability successor is
    either `st`, `{ st with aborted := true }`, or `stepFromCoins spec.linePts st w virt thin`. -/
private lemma fullThreeBandTrans_pos_cases {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st next : FullProcessState n L_idx)
    (hPos : 0 < fullThreeBandTrans spec k st next) :
    next = st ∨ next = { st with aborted := true } ∨
      ∃ w virt thin, next = stepFromCoins spec.linePts st w virt thin := by
  unfold fullThreeBandTrans at hPos
  cases hAb : st.aborted
  · rw [hAb] at hPos; simp only [Bool.false_eq_true, ↓reduceIte] at hPos
    obtain ⟨c, hc, hcPos⟩ : ∃ c ∈ spec.A_cur k, 0 < spec.pCell k c * (
        let Vc := st.openSet ∩ spec.cellPts c
        if Vc.card = 0 then if next = { st with aborted := true } then (1 : ℝ) else 0
        else (1 / (Vc.card : ℝ)) *
          ∑ w ∈ Vc, ∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
            ∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
              (if next = stepFromCoins spec.linePts st w virt thin then (1 : ℝ) else 0)) := by
      by_contra hAll; push Not at hAll
      have hZ : ∑ c ∈ spec.A_cur k, spec.pCell k c * _ ≤ 0 :=
        (Finset.sum_le_sum hAll).trans_eq Finset.sum_const_zero
      exact not_lt_of_ge hZ hPos
    dsimp only at hcPos
    by_cases hCard0 : (st.openSet ∩ spec.cellPts c).card = 0
    · rw [ite_eq_left_iff.mpr fun h => absurd hCard0 h] at hcPos
      right; left
      by_contra hne; rw [ite_eq_right_iff.mpr fun h => absurd h hne, mul_zero] at hcPos; exact lt_irrefl 0 hcPos
    · rw [ite_eq_right_iff.mpr fun h => absurd h hCard0] at hcPos
      obtain ⟨w, _, hwPos⟩ : ∃ w ∈ st.openSet ∩ spec.cellPts c,
          0 < ∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
            ∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
              (if next = stepFromCoins spec.linePts st w virt thin then (1 : ℝ) else 0) := by
        by_contra hAll; push Not at hAll
        have hZ : ∑ w ∈ st.openSet ∩ spec.cellPts c,
            ∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
              ∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
                (if next = stepFromCoins spec.linePts st w virt thin then (1 : ℝ) else 0) ≤ 0 :=
          (Finset.sum_le_sum hAll).trans_eq Finset.sum_const_zero
        have hFac : 0 ≤ spec.pCell k c * (1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) :=
          mul_nonneg (spec.hp0 k c hc) (div_nonneg zero_le_one (Nat.cast_nonneg _))
        rw [← mul_assoc] at hcPos
        exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hFac hZ) hcPos
      obtain ⟨virt, _, hvPos⟩ : ∃ virt ∈ (Finset.univ : Finset (L_idx → Bool)),
          0 < bernWeight (pVirtOfState spec k st) virt *
            ∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
              (if next = stepFromCoins spec.linePts st w virt thin then (1 : ℝ) else 0) := by
        by_contra hAll; push Not at hAll
        have hZ : ∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
            ∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
              (if next = stepFromCoins spec.linePts st w virt thin then (1 : ℝ) else 0) ≤ 0 :=
          (Finset.sum_le_sum hAll).trans_eq Finset.sum_const_zero
        exact not_lt_of_ge hZ hwPos
      obtain ⟨thin, _, htPos⟩ : ∃ thin ∈ (Finset.univ : Finset ((Fin n × Fin n) → Bool)),
          0 < bernWeight (pThinOfState spec k st) thin *
            (if next = stepFromCoins spec.linePts st w virt thin then (1 : ℝ) else 0) := by
        by_contra hAll; push Not at hAll
        have hZ : ∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
            (if next = stepFromCoins spec.linePts st w virt thin then (1 : ℝ) else 0) ≤ 0 :=
          (Finset.sum_le_sum hAll).trans_eq Finset.sum_const_zero
        have hvNN := bernWeight_nonneg (fun l' => (pVirtOfState_bounds spec k st l').1)
          (fun l' => (pVirtOfState_bounds spec k st l').2) virt
        exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hvNN hZ) hvPos
      right; right; refine ⟨w, virt, thin, ?_⟩
      by_contra hne; rw [ite_eq_right_iff.mpr fun h => absurd h hne, mul_zero] at htPos; exact lt_irrefl 0 htPos
  · rw [hAb] at hPos; simp only [↓reduceIte] at hPos
    left
    by_contra hne; rw [ite_eq_right_iff.mpr fun h => absurd h hne] at hPos; exact lt_irrefl 0 hPos

/-- On any positive-probability step of `fullThreeBandTrans`, `lineState` is monotone. -/
lemma fullThreeBandTrans_lineState_mono {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st next : FullProcessState n L_idx)
    (hPos : 0 < fullThreeBandTrans spec k st next) (l : L_idx) :
    (st.lineState l).1 ≤ (next.lineState l).1 := by
  rcases fullThreeBandTrans_pos_cases spec k st next hPos with rfl | rfl | ⟨w, virt, thin, rfl⟩
  · exact le_rfl
  · exact le_rfl
  · exact stepFromCoins_lineState_mono spec.linePts st w virt thin l

/-- On any positive-probability step of `fullThreeBandTrans`, `next.openSet ⊆ st.openSet`. -/
lemma fullThreeBandTrans_openSet_subset {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st next : FullProcessState n L_idx)
    (hPos : 0 < fullThreeBandTrans spec k st next) :
    next.openSet ⊆ st.openSet := by
  rcases fullThreeBandTrans_pos_cases spec k st next hPos with rfl | rfl | ⟨w, virt, thin, rfl⟩
  · exact Finset.Subset.refl _
  · exact Finset.Subset.refl _
  · intro v hv
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1

private lemma fiberProb_nonneg_local {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω)
    (ℱ : FinFiltration Ω) (k : ℕ) (ω : Ω) : 0 ≤ μ.fiberProb ℱ k ω := by
  unfold FinProbSpace.fiberProb
  exact Finset.sum_nonneg fun ω' _ => by split_ifs; exact μ.prob_nonneg ω'; exact le_rfl

private lemma condExp_finset_sum_local {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (k : ℕ) (s : Finset α)
    (f : α → Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ k (fun ω' => ∑ a ∈ s, f a ω') ω = ∑ a ∈ s, μ.condExp ℱ k (f a) ω := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold FinProbSpace.condExp
    split_ifs with hZ
    · rfl
    · simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [μ.condExp_add ℱ k, ih]

/-- Helper: conditional expectation monotonicity on a fiber restricted to positive-probability paths. -/
lemma condExp_le_of_fiber_pos {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω)
    (ℱ : FinFiltration Ω) (k : ℕ) (f g : Ω → ℝ) (ω : Ω)
    (hFG : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' → f ω' ≤ g ω') :
    μ.condExp ℱ k f ω ≤ μ.condExp ℱ k g ω := by
  unfold FinProbSpace.condExp
  split_ifs with hZ
  · exact le_rfl
  · apply div_le_div_of_nonneg_right _ (fiberProb_nonneg_local μ ℱ k ω)
    refine Finset.sum_le_sum fun ω' _ => ?_
    by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
    · rw [if_pos hH, if_pos hH]
      by_cases hP : 0 < μ.prob ω'
      · exact mul_le_mul_of_nonneg_left (hFG ω' hH hP) (μ.prob_nonneg ω')
      · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω')
        simp [h0]
    · rw [if_neg hH, if_neg hH]

lemma condExp_congr_of_fiber_pos {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω)
    (ℱ : FinFiltration Ω) (k : ℕ) (f g : Ω → ℝ) (ω : Ω)
    (hFG : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' → f ω' = g ω') :
    μ.condExp ℱ k f ω = μ.condExp ℱ k g ω :=
  le_antisymm
    (condExp_le_of_fiber_pos μ ℱ k f g ω fun ω' hH hP => (hFG ω' hH hP).le)
    (condExp_le_of_fiber_pos μ ℱ k g f ω fun ω' hH hP => (hFG ω' hH hP).symm.le)

/-- Explicit second-order conditional overlap error budget at step `k` for a live subset `A` and
    target Band-1 signature `σ` (sums ONLY `O(ln n / n²)` pairwise-hit / death-hit overlaps plus
    Band-3 discrepancy `|band3DelProb - α'_disc * (ln n / n)|`!). -/
noncomputable def stateLabeledDriftErr {n N k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (hk : k < N)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
  let died : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
    fun v ω' => v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet
  let hit : (Fin n × Fin n) → PaperBand1DirIdx R0 →
      (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
    fun v d ω' => (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState (band1LineOfPtDir d v) =
      bumpLineState (st.lineState (band1LineOfPtDir d v))
  let pairErr : (Fin n × Fin n) → ℝ := fun v =>
    (∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
        μ.condExp ℱ k (fun ω' => if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0) ω) +
    (∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
        μ.condExp ℱ k (fun ω' => if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ω)
  (∑ v ∈ stateLabeledOpenSet st A σ,
      (|band3DelProb spec k st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))| +
       step3OverlapErr spec k st v +
       (spec.hLowMax k + spec.pSub k v) *
         ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) +
          spec.hLowMax k + band3DelProb spec k st v) +
       pairErr v)) +
  (∑ v ∈ st.openSet ∩ A, if siteStateSig st v ≠ σ then pairErr v else 0)

/-- **SIGNED-BAND-3 ONE-STEP METZLER DRIFT ERROR (`stateLabeledDriftErrSigned`)**:
    Matches Section 7.2 Eqs. (28)–(35) verbatim by keeping the Band-3 discrepancy as the
    **SIGNED MACROSCOPIC SUM** `|∑_{v ∈ V_k^{(σ)}(A)} (band3DelProb - α'_disc * ln n / n)|`
    (discharged directly from macroscopic `E_glo` triple tracking!), rather than summing
    pointwise absolute values over individual vertices `v`! -/
noncomputable def stateLabeledDriftErrSigned {n N k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (hk : k < N)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
  let died : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
    fun v ω' => v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet
  let hit : (Fin n × Fin n) → PaperBand1DirIdx R0 →
      (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
    fun v d ω' => (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState (band1LineOfPtDir d v) =
      bumpLineState (st.lineState (band1LineOfPtDir d v))
  let pairErr : (Fin n × Fin n) → ℝ := fun v =>
    (∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
        μ.condExp ℱ k (fun ω' => if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0) ω) +
    (∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
        μ.condExp ℱ k (fun ω' => if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ω)
  |∑ v ∈ stateLabeledOpenSet st A σ,
      (band3DelProb spec k st v -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))| +
  (∑ v ∈ stateLabeledOpenSet st A σ,
      (step3OverlapErr spec k st v +
       (spec.hLowMax k + spec.pSub k v) *
         ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) +
          spec.hLowMax k + band3DelProb spec k st v) +
       pairErr v)) +
  (∑ v ∈ st.openSet ∩ A, if siteStateSig st v ≠ σ then pairErr v else 0)

theorem stateLabeledDriftErrSigned_le {n N k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (hk : k < N)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :
    stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω ≤
      stateLabeledDriftErr hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω := by
  unfold stateLabeledDriftErrSigned stateLabeledDriftErr
  dsimp only
  simp only [add_assoc, Finset.sum_add_distrib]
  have hAbs := Finset.abs_sum_le_sum_abs
    (fun v => band3DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
        (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v -
      concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))
    (stateLabeledOpenSet (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) A σ)
  linarith

/-- **SHARPER SIGNED-BAND-3 ONE-STEP `2^D`-STATE METZLER CONDITIONAL DRIFT BOUNDS**:
    For EVERY refined cell `c`, EVERY live subset `A ⊆ paperRefinedCellPts hn R0 M_dir c`, and EVERY
    Band-1 signature `σ : Band1StateSig R0`:
    ```
      | 𝔼[ |V_{k+1}^{(σ)} ∩ A| - |V_k^{(σ)} ∩ A| | ℱ_k ]
        - ( ∑_{d : σ d = true} r_{k,c}(d) * |V_k^{(update σ d false)} ∩ A|
            - (∑_d r_{k,c}(d) + H_k^{low,max} + barAlpha'_disc(k, c) * (ln n / n)) * |V_k^{(σ)} ∩ A| ) |
        ≤ stateLabeledDriftErrSigned ...
    ```
    where BOTH `band2DelProb` AND site-dependent `α'_disc(k, v)` have cancelled IDENTICALLY, AND the
    Band-3 discrepancy stays as a **signed macroscopic sum** over `V_k^{(σ)}(A)`! -/
theorem fullThreeBandKernel_oneStep_stateLabeled_drift_bounds_signed
    {n N k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) (hk : k < N)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (hASub : A ⊆ paperRefinedCellPts hn R0 M_dir c)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hFiber : (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).fiberProb
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hALive : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      v ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).livePts k)
    (hB2Le : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
        (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v ≤
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k)
    (hThinLe1 : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k -
        band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
          (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v +
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub k v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).lineState l).1 < 2 →
      realHitProb ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k)
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell k)
        (fun c' => (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c')
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).linePts l) ≤
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate k l ∧
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ 1 ∧
      realHitProb ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k)
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell k)
        (fun c' => (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c')
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).linePts l) < 1) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n k d.1 (c.band1Band d)
    let barAlphaRate : ℝ :=
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c * (Real.log (n : ℝ) / (n : ℝ))
    let drift : ℝ :=
      (∑ d : PaperBand1DirIdx R0,
          if σ d = true then rC d * ((stateLabeledOpenSet st A (Function.update σ d false)).card : ℝ) else 0) -
      ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) *
        ((stateLabeledOpenSet st A σ).card : ℝ)
    |μ.condExp ℱ k (fun ω' =>
        ((stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ).card : ℝ) -
        ((stateLabeledOpenSet (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) A σ).card : ℝ)) ω -
      drift| ≤
      stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω := by
  intro spec μ ℱ st rC barAlphaRate drift
  -- Step 0: Collect invariants on every positive-probability trajectory in the `ℱ_k`-fiber.
  have hB2Col : ∀ p w v', spec.isBand2Triple p w v' → Collinear (toZ p) (toZ w) (toZ v') :=
    fun _ _ _ h => h.2.2.2.1
  have hPSubNN : ∀ v ∈ st.openSet ∩ A, 0 ≤ spec.pSub k v := fun v _ =>
    concretePSubGen_nonneg _ _ _ _ hn R0 M_dir RB2 k v
  have hFiberPath : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' →
      ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ = st ∧
      FullBand1Invariant spec st ∧
      FullBand1Invariant spec (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) ∧
      (∀ l, (st.lineState l).1 ≤ ((ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState l).1) ∧
      (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ⊆ st.openSet := by
    intro ω' hH hPos
    have hAtK : ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ = st := by
      have hMin : min k N = k := min_eq_left hk.le
      have hFun := congrFun hH ⟨k, by rw [hMin]; omega⟩
      simpa [ℱ, pathFiltration, pathPrefix, st] using hFun
    have hInvK : FullBand1Invariant spec st := by
      rw [← hAtK]
      exact fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω' hPos k hk.le
    have hInvNext : FullBand1Invariant spec (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) :=
      fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω' hPos (k + 1) hk
    have hStepPos : 0 < fullThreeBandTrans spec k st (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) := by
      rw [← hAtK]
      have hProdPos : 0 < (if ω' 0 = initFullState n (PaperBand1LineIdx n R0) then (1 : ℝ) else 0) *
          ∏ j : Fin N, fullThreeBandTrans spec j.1 (ω' j.castSucc) (ω' j.succ) := hPos
      by_contra hLe
      have h0 : fullThreeBandTrans spec k (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩)
          (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) = 0 :=
        le_antisymm (not_lt.mp hLe) ((fullThreeBandKernel spec).nonneg k _ _)
      have hProd0 : (∏ j : Fin N, fullThreeBandTrans spec j.1 (ω' j.castSucc) (ω' j.succ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨k, hk⟩ : Fin N)) h0
      rw [hProd0, mul_zero] at hProdPos
      exact lt_irrefl 0 hProdPos
    exact ⟨hAtK, hInvK, hInvNext,
      fullThreeBandTrans_lineState_mono spec k st _ hStepPos,
      fullThreeBandTrans_openSet_subset spec k st _ hStepPos⟩
  -- Since `hFiber ≠ 0`, there is at least one positive-probability trajectory in the fiber, giving `FullBand1Invariant spec st`!
  have hInvSt : FullBand1Invariant spec st := by
    have hPosFib : 0 < μ.fiberProb ℱ k ω :=
      lt_of_le_of_ne (fiberProb_nonneg_local μ ℱ k ω) (Ne.symm hFiber)
    obtain ⟨ω', _, hTermPos⟩ : ∃ ω' ∈ (Finset.univ : Finset _),
        0 < (if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' else 0) := by
      by_contra hAll; push Not at hAll
      have hZ : μ.fiberProb ℱ k ω ≤ 0 :=
        (Finset.sum_le_sum hAll).trans_eq Finset.sum_const_zero
      exact not_lt_of_ge hZ hPosFib
    by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
    · rw [if_pos hH] at hTermPos
      exact (hFiberPath ω' hH hTermPos).2.1
    · rw [if_neg hH] at hTermPos; exact (lt_irrefl 0 hTermPos).elim
  -- Step 1: Decompose the increment into `∑ v ∈ st.openSet ∩ A, (enter_v - leave_v)` on positive-prob paths!
  let enter : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun v ω' => if v ∈ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ then (1 : ℝ) else 0
  let leave : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun v ω' => if v ∉ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ then (1 : ℝ) else 0
  have hDecomp :
      μ.condExp ℱ k (fun ω' =>
        ((stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ).card : ℝ) -
        ((stateLabeledOpenSet (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) A σ).card : ℝ)) ω =
      (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), μ.condExp ℱ k (enter v) ω) -
      (∑ v ∈ stateLabeledOpenSet st A σ, μ.condExp ℱ k (leave v) ω) := by
    have hPtEq : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' →
        ((stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ).card : ℝ) -
        ((stateLabeledOpenSet (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) A σ).card : ℝ) =
        (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), enter v ω') -
        (∑ v ∈ stateLabeledOpenSet st A σ, leave v ω') := by
      intro ω' hH hPos
      rcases hFiberPath ω' hH hPos with ⟨hAtK, _, _, _, hSubOpen⟩
      rw [hAtK]
      set next := ω' ⟨k + 1, Nat.succ_lt_succ hk⟩
      have hNextSub : stateLabeledOpenSet next A σ ⊆ st.openSet ∩ A := fun v hv => by
        have hM := (Finset.mem_filter.mp hv).1
        exact Finset.mem_inter.mpr ⟨hSubOpen (Finset.mem_inter.mp hM).1, (Finset.mem_inter.mp hM).2⟩
      have hNextCard : ((stateLabeledOpenSet next A σ).card : ℝ) =
          ∑ v ∈ st.openSet ∩ A, enter v ω' := by
        dsimp only [enter]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        have : (st.openSet ∩ A).filter (fun v => v ∈ stateLabeledOpenSet next A σ) =
            stateLabeledOpenSet next A σ := by
          ext v; simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hNextSub h, h⟩⟩
        rw [this]
      rw [hNextCard]
      have hSplit := (Finset.sum_filter_add_sum_filter_not (st.openSet ∩ A)
        (fun v => siteStateSig st v = σ) (fun v => enter v ω')).symm
      rw [hSplit]
      change ((∑ v ∈ stateLabeledOpenSet st A σ, enter v ω') +
          ∑ v ∈ (st.openSet ∩ A).filter (fun v => ¬ siteStateSig st v = σ), enter v ω') -
          ((stateLabeledOpenSet st A σ).card : ℝ) = _
      have hStayLeave : (∑ v ∈ stateLabeledOpenSet st A σ, enter v ω') +
          (∑ v ∈ stateLabeledOpenSet st A σ, leave v ω') =
          ((stateLabeledOpenSet st A σ).card : ℝ) := by
        rw [← Finset.sum_add_distrib]
        trans (∑ _v ∈ stateLabeledOpenSet st A σ, (1 : ℝ))
        · refine Finset.sum_congr rfl fun v _ => by
            dsimp only [enter, leave]
            by_cases hM : v ∈ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ <;> simp [hM]
        · simp
      linarith
    rw [condExp_congr_of_fiber_pos μ ℱ k _ _ ω hPtEq]
    have hSubLinear : ∀ (f g : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ),
        μ.condExp ℱ k (fun ω' => f ω' - g ω') ω = μ.condExp ℱ k f ω - μ.condExp ℱ k g ω := by
      intro f g
      have hEq : (fun ω' => f ω' - g ω') = (fun ω' => f ω' + (-1 : ℝ) * g ω') := by
        funext ω'; ring
      rw [hEq, μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k]; ring
    rw [hSubLinear, condExp_finset_sum_local μ ℱ k, condExp_finset_sum_local μ ℱ k]
  -- Step 2: Shorthand events `died`, `hit`, `pairErr`.
  let died : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
    fun v ω' => v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet
  let hit : (Fin n × Fin n) → PaperBand1DirIdx R0 →
      (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
    fun v d ω' => (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState (band1LineOfPtDir d v) =
      bumpLineState (st.lineState (band1LineOfPtDir d v))
  let pairErr : (Fin n × Fin n) → ℝ := fun v =>
    (∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
        μ.condExp ℱ k (fun ω' => if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0) ω) +
    (∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
        μ.condExp ℱ k (fun ω' => if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ω)
  have hPairErrNN : ∀ v, 0 ≤ pairErr v := fun v => by
    dsimp only [pairErr]
    refine add_nonneg (Finset.sum_nonneg fun d _ => ?_)
      (Finset.sum_nonneg fun d₁ _ => Finset.sum_nonneg fun d₂ _ => ?_)
    · exact μ.condExp_nonneg ℱ k (fun _ => by split_ifs <;> norm_num) ω
    · exact μ.condExp_nonneg ℱ k (fun _ => by split_ifs <;> norm_num) ω
  -- Exact conditional hit probability of any open Band-1 line `L_d(v)` (`v ∈ st.openSet ∩ A`) equals `rC d`!
  have hHitProb : ∀ v ∈ st.openSet ∩ A, ∀ d : PaperBand1DirIdx R0,
      μ.condExp ℱ k (fun ω' => if hit v d ω' then (1 : ℝ) else 0) ω = rC d := by
    intro v hv d
    have hvSt : v ∈ st.openSet := (Finset.mem_inter.mp hv).1
    have hvCell : v ∈ paperRefinedCellPts hn R0 M_dir c := hASub (Finset.mem_inter.mp hv).2
    have hlOpen : (st.lineState (band1LineOfPtDir d v)).1 < 2 := by
      have hvL : v ∈ spec.linePts (band1LineOfPtDir d v) := mem_latticeLinePts_band1LineOfPtDir d v
      have hNe2 : st.lineState (band1LineOfPtDir d v) ≠ 2 := fun h2 =>
        Finset.disjoint_left.mp (hInvSt.1 _ h2) hvSt hvL
      have hLt3 := (st.lineState (band1LineOfPtDir d v)).2
      have hValNe2 : (st.lineState (band1LineOfPtDir d v)).1 ≠ 2 := fun h => hNe2 (Fin.ext h)
      omega
    have hSl := hSlackAll (band1LineOfPtDir d v) hlOpen
    have hEqT := fullThreeBandKernel_oneStep_lineBump_eq_target spec hk (band1LineOfPtDir d v)
      ω hFiber hNotAb hNonempty hlOpen hSl.1 hSl.2.1 hSl.2.2
    rw [concretePaperSpecFull_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 k c hvCell d] at hEqT
    exact hEqT
  -- Step 3: Per-site leave bounds for `v ∈ stateLabeledOpenSet st A σ` (signed Band-3 residual)!
  have hLeaveBound : ∀ v ∈ stateLabeledOpenSet st A σ,
      |μ.condExp ℱ k (leave v) ω - ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) -
        (band3DelProb spec k st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))| ≤
        step3OverlapErr spec k st v +
        (spec.hLowMax k + spec.pSub k v) *
          ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) +
           spec.hLowMax k + band3DelProb spec k st v) +
        pairErr v := by
    intro v hv
    have hvInter : v ∈ st.openSet ∩ A := (Finset.mem_filter.mp hv).1
    have hSigEq : siteStateSig st v = σ := (Finset.mem_filter.mp hv).2
    have hvSt : v ∈ st.openSet := (Finset.mem_inter.mp hvInter).1
    have hvA : v ∈ A := (Finset.mem_inter.mp hvInter).2
    have hvCell : v ∈ paperRefinedCellPts hn R0 M_dir c := hASub hvA
    have hCellOfPt : paperRefinedCellOfPt hn R0 M_dir v = c := (Finset.mem_filter.mp hvCell).2
    have hPSubCancel : concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)) +
        spec.pSub k v = barAlphaRate := by
      change _ + concretePSubGen _ _ _ _ hn R0 M_dir RB2 k v = _
      unfold concretePSubGen
      dsimp only
      rw [hCellOfPt]
      dsimp only [barAlphaRate]
      ring
    -- Exact site deletion bounds from `ConcreteSiteSurvival`:
    have hSlackV : ∀ l ∈ band1CloseSet spec st v,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
          spec.targetRate k l ∧
        spec.targetRate k l ≤ 1 ∧
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1 :=
      fun l hl => hSlackAll l (by rw [(Finset.mem_filter.mp hl).2.1]; decide)
    have hDiedHi := fullThreeBandKernel_oneStep_siteDel_upper_exact spec hk v ω hFiber hNotAb hNonempty
      hB2Col hvSt (hALive v hvInter) (hB2Le v hvInter) (hPSubNN v hvInter) (hThinLe1 v hvInter) hSlackV
    have hDiedLo := fullThreeBandKernel_oneStep_siteDel_lower_exact spec hk v ω hFiber hNotAb hNonempty
      hB2Col hvSt (hALive v hvInter) (hB2Le v hvInter) (hPSubNN v hvInter) (hThinLe1 v hvInter) hSlackV
    -- Characterize `leave v` on positive-prob fiber paths: `died v ∨ ∃ d, σ d = false ∧ hit v d`!
    set S0 : Finset (PaperBand1DirIdx R0) := Finset.univ.filter (fun d => σ d = false)
    have hLeaveIff : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' →
        (v ∉ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ ↔
          died v ω' ∨ ∃ d ∈ S0, hit v d ω') := by
      intro ω' hH hPos
      rcases hFiberPath ω' hH hPos with ⟨hAtK, _, hInvNext, hMono, _⟩
      set next := ω' ⟨k + 1, Nat.succ_lt_succ hk⟩
      by_cases hNextOpen : v ∈ next.openSet
      · have hNotDied : ¬ died v ω' := fun h => h hNextOpen
        have hChar := fun d => siteStateSig_next_char hn R0 M_dir RB2 C0 uMax eta1
          hInvSt hInvNext hMono hvSt hNextOpen d
        simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter, hNextOpen, hvA,
          true_and, hNotDied, false_or]
        constructor
        · intro hNe
          have hEx : ∃ d : PaperBand1DirIdx R0, siteStateSig next v d ≠ σ d := by
            by_contra hAll; push Not at hAll; exact hNe (funext hAll)
          rcases hEx with ⟨d, hdNe⟩
          cases hSd : σ d
          · have hNextT : siteStateSig next v d = true := by
              cases hN : siteStateSig next v d
              · exact (hdNe (by rw [hN, hSd])).elim
              · rfl
            have hStF : siteStateSig st v d = false := by rw [hSigEq, hSd]
            exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hSd⟩,
              ((hChar d).2.2 hStF).mp hNextT⟩
          · have hStT : siteStateSig st v d = true := by rw [hSigEq, hSd]
            have hNextT : siteStateSig next v d = true := (hChar d).2.1 hStT
            exact (hdNe (by rw [hNextT, hSd])).elim
        · rintro ⟨d, hdS0, hHit⟩
          have hSd : σ d = false := (Finset.mem_filter.mp hdS0).2
          have hStF : siteStateSig st v d = false := by rw [hSigEq, hSd]
          have hNextT : siteStateSig next v d = true := ((hChar d).2.2 hStF).mpr hHit
          intro hEq
          have := congrFun hEq d
          rw [hNextT, hSd] at this; cases this
      · have hDied : died v ω' := hNextOpen
        simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter, hNextOpen, false_and,
          not_false_eq_true, hDied, true_or]
    -- Upper bound on `leave v` via union bound `1_{D ∨ ∃ d ∈ S0, H_d} ≤ 1_D + ∑_{d ∈ S0} 1_{H_d}`:
    have hLeaveHi : μ.condExp ℱ k (leave v) ω ≤
        μ.condExp ℱ k (fun ω' => if died v ω' then (1 : ℝ) else 0) ω +
        ∑ d ∈ S0, μ.condExp ℱ k (fun ω' => if hit v d ω' then (1 : ℝ) else 0) ω := by
      have hPt : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' →
          leave v ω' ≤ (if died v ω' then (1 : ℝ) else 0) +
            ∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0 := by
        intro ω' hH hPos
        dsimp only [leave]
        by_cases hL : v ∉ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ
        · rw [if_pos hL]
          rcases (hLeaveIff ω' hH hPos).mp hL with hD | ⟨d, hdS0, hHit⟩
          · have hSNN : 0 ≤ ∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0 :=
              Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            rw [if_pos hD]; linarith
          · have hDNN : (0 : ℝ) ≤ if died v ω' then 1 else 0 := by split_ifs <;> norm_num
            have h1 : (1 : ℝ) ≤ ∑ d' ∈ S0, if hit v d' ω' then (1 : ℝ) else 0 := by
              calc (1 : ℝ) = if hit v d ω' then 1 else 0 := by rw [if_pos hHit]
                _ ≤ _ := Finset.single_le_sum (f := fun d' => if hit v d' ω' then (1 : ℝ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num) hdS0
            linarith
        · rw [if_neg hL]
          have h1 : (0 : ℝ) ≤ if died v ω' then 1 else 0 := by split_ifs <;> norm_num
          have h2 : 0 ≤ ∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          linarith
      calc μ.condExp ℱ k (leave v) ω
          ≤ μ.condExp ℱ k (fun ω' => (if died v ω' then (1 : ℝ) else 0) +
              ∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0) ω :=
            condExp_le_of_fiber_pos μ ℱ k _ _ ω hPt
        _ = _ := by rw [μ.condExp_add ℱ k, condExp_finset_sum_local μ ℱ k]
    -- Lower bound on `leave v` via Bonferroni `1_D + ∑_{d ∈ S0} 1_{H_d} - ∑_{d ∈ S0} 1_{D ∧ H_d} - ∑_{d1 ≠ d2 ∈ S0} 1_{H_d1 ∧ H_d2} ≤ 1_{leave}`:
    have hLeaveLo :
        μ.condExp ℱ k (fun ω' => if died v ω' then (1 : ℝ) else 0) ω +
        (∑ d ∈ S0, μ.condExp ℱ k (fun ω' => if hit v d ω' then (1 : ℝ) else 0) ω) - pairErr v ≤
        μ.condExp ℱ k (leave v) ω := by
      have hPt : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' →
          (if died v ω' then (1 : ℝ) else 0) +
          (∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0) -
          (∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
              if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0) -
          (∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
              if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ≤
          leave v ω' := by
        intro ω' hH hPos
        dsimp only [leave]
        set T := S0.filter (fun d => hit v d ω')
        have hTCard : (∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0) = (T.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hPairGe : (T.card : ℝ) * ((T.card : ℝ) - 1) ≤
            ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
              if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 := by
          have hSub : ∑ d₁ ∈ T, ∑ d₂ ∈ T.erase d₁, (1 : ℝ) ≤
              ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
                if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 := by
            calc ∑ d₁ ∈ T, ∑ d₂ ∈ T.erase d₁, (1 : ℝ)
                = ∑ d₁ ∈ T, ∑ d₂ ∈ T.erase d₁, if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 := by
                  refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
                  rw [if_pos ⟨(Finset.mem_filter.mp hd₁).2,
                    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hd₂)).2⟩]
              _ ≤ ∑ d₁ ∈ T, ∑ d₂ ∈ Finset.univ.erase d₁,
                    if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 := by
                  refine Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum_of_subset_of_nonneg
                    (fun d₂ hd₂ => Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hd₂, Finset.mem_univ d₂⟩)
                    (fun _ _ _ => by split_ifs <;> norm_num)
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
                    (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          have hT2 : (∑ d₁ ∈ T, ∑ d₂ ∈ T.erase d₁, (1 : ℝ)) = (T.card : ℝ) * ((T.card : ℝ) - 1) := by
            by_cases hNe : T.Nonempty
            · have hIn : ∀ d₁ ∈ T, (∑ d₂ ∈ T.erase d₁, (1 : ℝ)) = (T.card : ℝ) - 1 := fun d₁ hd₁ => by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hd₁,
                    Nat.cast_sub (Finset.card_pos.mpr ⟨d₁, hd₁⟩), Nat.cast_one]
              rw [Finset.sum_congr rfl hIn, Finset.sum_const, nsmul_eq_mul]
            · rw [Finset.not_nonempty_iff_eq_empty.mp hNe]; simp
          linarith
        have hDHGe : (if died v ω' then (T.card : ℝ) else 0) ≤
            ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
              if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0 := by
          have hTSub0 : T ⊆ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false) := by
            intro d hd
            have hdS0 : d ∈ S0 := (Finset.mem_filter.mp hd).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ d, by rw [hSigEq]; exact (Finset.mem_filter.mp hdS0).2⟩
          by_cases hD : died v ω'
          · rw [if_pos hD]
            calc (T.card : ℝ) = ∑ d ∈ T, (1 : ℝ) := by simp
              _ = ∑ d ∈ T, if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0 :=
                  Finset.sum_congr rfl fun d hd => by rw [if_pos ⟨hD, (Finset.mem_filter.mp hd).2⟩]
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hTSub0
                  (fun _ _ _ => by split_ifs <;> norm_num)
          · rw [if_neg hD]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        rw [hTCard]
        by_cases hD : died v ω'
        · have hL : v ∉ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ :=
            (hLeaveIff ω' hH hPos).mpr (Or.inl hD)
          rw [if_pos hD, if_pos hL]
          rw [if_pos hD] at hDHGe
          have hPNN : 0 ≤ ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
              if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          linarith
        · rw [if_neg hD]
          rw [if_neg hD] at hDHGe
          by_cases hNe : T.Nonempty
          · rcases hNe with ⟨d₀, hd₀⟩
            have hL : v ∉ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ :=
              (hLeaveIff ω' hH hPos).mpr (Or.inr ⟨d₀, (Finset.mem_filter.mp hd₀).1, (Finset.mem_filter.mp hd₀).2⟩)
            rw [if_pos hL]
            have hTsq : (T.card : ℝ) - (T.card : ℝ) * ((T.card : ℝ) - 1) ≤ 1 := by
              set x : ℝ := (T.card : ℝ)
              nlinarith only [sq_nonneg (x - 1)]
            linarith only [hTsq, hPairGe, hDHGe]
          · have hCard0 : T.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hNe)
            rw [hCard0, Nat.cast_zero]
            have hLNN : (0 : ℝ) ≤ if v ∉ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ then 1 else 0 := by
              split_ifs <;> norm_num
            have hPNN : 0 ≤ ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
                if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            linarith only [hLNN, hPNN, hDHGe]
      have hSubLinear : ∀ (f g : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ),
          μ.condExp ℱ k (fun ω' => f ω' - g ω') ω = μ.condExp ℱ k f ω - μ.condExp ℱ k g ω := by
        intro f g
        have hEq : (fun ω' => f ω' - g ω') = (fun ω' => f ω' + (-1 : ℝ) * g ω') := by
          funext ω'; ring
        rw [hEq, μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k]; ring
      have hCE := condExp_le_of_fiber_pos μ ℱ k _ _ ω hPt
      rw [hSubLinear, hSubLinear, μ.condExp_add ℱ k, condExp_finset_sum_local μ ℱ k,
          condExp_finset_sum_local μ ℱ k, condExp_finset_sum_local μ ℱ k] at hCE
      have hInner : (∑ d₁ : PaperBand1DirIdx R0,
            μ.condExp ℱ k (fun ω' => ∑ d₂ ∈ Finset.univ.erase d₁,
              if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ω) =
          ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
            μ.condExp ℱ k (fun ω' => if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ω :=
        Finset.sum_congr rfl fun d₁ _ => condExp_finset_sum_local μ ℱ k _ _ ω
      rw [hInner] at hCE
      dsimp only [pairErr]
      linarith
    -- Combine `S1` (from `band1CloseSet`) and `S0` (from `hit` on `σ d = false`) into `∑ d, rC d`!
    have hS0Sum : (∑ d ∈ S0, μ.condExp ℱ k (fun ω' => if hit v d ω' then (1 : ℝ) else 0) ω) =
        ∑ d : PaperBand1DirIdx R0, if σ d = false then rC d else 0 := by
      rw [Finset.sum_congr rfl fun d _ => hHitProb v hvInter d, Finset.sum_filter]
    have hS1Sum : (∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) =
        ∑ d : PaperBand1DirIdx R0, if σ d = true then rC d else 0 := by
      rw [sum_band1CloseSet_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 k st c hvCell, hSigEq]
    have hMerge : (∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) +
        (∑ d ∈ S0, μ.condExp ℱ k (fun ω' => if hit v d ω' then (1 : ℝ) else 0) ω) =
        ∑ d : PaperBand1DirIdx R0, rC d := by
      rw [hS1Sum, hS0Sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by cases hSd : σ d <;> simp [hSd]
    have hStep3ErrNN : 0 ≤ step3OverlapErr spec k st v := by
      unfold step3OverlapErr
      have hB2NN : 0 ≤ band2DelProb spec k st v :=
        (realHitProb_bounds (spec.A_cur k) (spec.pCell k) _ _ (spec.hp0 k) (spec.hpSum k).le).1
      have hB3NN : 0 ≤ band3DelProb spec k st v :=
        (realHitProb_bounds (spec.A_cur k) (spec.pCell k) _ _ (spec.hp0 k) (spec.hpSum k).le).1
      have hRNN : ∀ l, 0 ≤ spec.targetRate k l := fun l =>
        (concreteTargetRateGen_pos _ _ _ hn k l).le
      refine add_nonneg (add_nonneg (Finset.sum_nonneg fun l _ =>
          (realHitProb_bounds (spec.A_cur k) (spec.pCell k) _ _ (spec.hp0 k) (spec.hpSum k).le).1)
        (mul_nonneg (add_nonneg hB2NN hB3NN) (Finset.sum_nonneg fun l _ => hRNN l)))
        (Finset.sum_nonneg fun l₁ _ => Finset.sum_nonneg fun l₂ _ =>
          add_nonneg (realHitProb_bounds (spec.A_cur k) (spec.pCell k) _ _ (spec.hp0 k) (spec.hpSum k).le).1
            (by have := hRNN l₁; have := hRNN l₂; positivity))
    have hProdErrNN : 0 ≤ (spec.hLowMax k + spec.pSub k v) *
        ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) +
         spec.hLowMax k + band3DelProb spec k st v) := by
      have hB2NN : 0 ≤ band2DelProb spec k st v :=
        (realHitProb_bounds (spec.A_cur k) (spec.pCell k) _ _ (spec.hp0 k) (spec.hpSum k).le).1
      have hHNN : 0 ≤ spec.hLowMax k := le_trans hB2NN (hB2Le v hvInter)
      have hB3NN : 0 ≤ band3DelProb spec k st v :=
        (realHitProb_bounds (spec.A_cur k) (spec.pCell k) _ _ (spec.hp0 k) (spec.hpSum k).le).1
      have hS1NN : 0 ≤ ∑ l ∈ band1CloseSet spec st v, spec.targetRate k l :=
        Finset.sum_nonneg fun l _ => (concreteTargetRateGen_pos _ _ _ hn k l).le
      exact mul_nonneg (add_nonneg hHNN (hPSubNN v hvInter)) (by linarith)
    rw [abs_le]
    constructor <;> linarith [hPairErrNN v]
  -- Step 4: Per-site entry bounds for `v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ)`!
  have hEnterBound : ∀ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
      |μ.condExp ℱ k (enter v) ω -
          (∑ d : PaperBand1DirIdx R0,
            if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0)| ≤
        pairErr v := by
    intro v hv
    have hvInter : v ∈ st.openSet ∩ A := (Finset.mem_filter.mp hv).1
    have hSigNe : siteStateSig st v ≠ σ := (Finset.mem_filter.mp hv).2
    have hvSt : v ∈ st.openSet := (Finset.mem_inter.mp hvInter).1
    have hvA : v ∈ A := (Finset.mem_inter.mp hvInter).2
    set τ := siteStateSig st v
    -- Case split on whether `τ` is a single-bit predecessor of `σ`!
    by_cases hPred : ∃ d₀ : PaperBand1DirIdx R0, σ d₀ = true ∧ τ = Function.update σ d₀ false
    · rcases hPred with ⟨d₀, hσd₀, hτEq⟩
      -- Unique `d₀` satisfies `σ d₀ = true ∧ τ = Function.update σ d₀ false`:
      have hSumSingle : (∑ d : PaperBand1DirIdx R0,
            if σ d = true ∧ τ = Function.update σ d false then rC d else 0) = rC d₀ := by
        rw [Finset.sum_eq_single d₀]
        · rw [if_pos ⟨hσd₀, hτEq⟩]
        · intro d _ hdNe
          rw [if_neg]
          rintro ⟨_, hEq⟩
          have hAtD : τ d = false := by rw [hEq]; simp
          have hAtD' : τ d = σ d := by rw [hτEq, Function.update_of_ne hdNe]
          rw [hAtD'] at hAtD
          -- wait: `hEq` also says `σ d = true`? Yes, from the `∧`!
          -- Simpler: evaluate at `d₀`!
          have h1 : τ d₀ = false := by rw [hτEq]; simp
          have h2 : τ d₀ = σ d₀ := by rw [hEq, Function.update_of_ne hdNe.symm]
          rw [hσd₀] at h2; rw [h1] at h2; cases h2
        · intro hNot; exact (hNot (Finset.mem_univ d₀)).elim
      rw [hSumSingle]
      have hτd₀ : τ d₀ = false := by rw [hτEq]; simp
      -- On positive-prob paths: `enter v = 1` iff `hit v d₀ ∧ ¬ died v ∧ ∀ d ≠ d₀, τ d = false → ¬ hit v d`!
      have hEnterHi : μ.condExp ℱ k (enter v) ω ≤ rC d₀ := by
        rw [← hHitProb v hvInter d₀]
        refine condExp_le_of_fiber_pos μ ℱ k _ _ ω fun ω' hH hPos => ?_
        rcases hFiberPath ω' hH hPos with ⟨_, _, hInvNext, hMono, _⟩
        dsimp only [enter]
        by_cases hE : v ∈ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ
        · rw [if_pos hE]
          have hvNext : v ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet :=
            (Finset.mem_inter.mp (Finset.mem_filter.mp hE).1).1
          have hNextSig : siteStateSig (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) v = σ :=
            (Finset.mem_filter.mp hE).2
          have hChar := siteStateSig_next_char hn R0 M_dir RB2 C0 uMax eta1
            hInvSt hInvNext hMono hvSt hvNext d₀
          have hHit : hit v d₀ ω' := (hChar.2.2 hτd₀).mp (by rw [hNextSig, hσd₀])
          rw [if_pos hHit]
        · rw [if_neg hE]; split_ifs <;> norm_num
      have hEnterLo : rC d₀ - pairErr v ≤ μ.condExp ℱ k (enter v) ω := by
        have hPt : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' →
            (if hit v d₀ ω' then (1 : ℝ) else 0) -
            (∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
                if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0) -
            (∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
                if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ≤
            enter v ω' := by
          intro ω' hH hPos
          rcases hFiberPath ω' hH hPos with ⟨_, _, hInvNext, hMono, _⟩
          dsimp only [enter]
          have hENN : (0 : ℝ) ≤ if v ∈ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ then 1 else 0 := by
            split_ifs <;> norm_num
          have hS1NN : 0 ≤ ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
              if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          have hS2NN : 0 ≤ ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
              if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          by_cases hH0 : hit v d₀ ω'
          · rw [if_pos hH0]
            by_cases hD : died v ω'
            · have h1 : (1 : ℝ) ≤ ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
                  if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0 := by
                calc (1 : ℝ) = if died v ω' ∧ hit v d₀ ω' then 1 else 0 := by rw [if_pos ⟨hD, hH0⟩]
                  _ ≤ _ := Finset.single_le_sum
                      (f := fun d => if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0)
                      (fun _ _ => by split_ifs <;> norm_num)
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ d₀, hτd₀⟩)
              linarith
            · have hvNext : v ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet := not_not.mp hD
              by_cases hOther : ∃ d : PaperBand1DirIdx R0, d ≠ d₀ ∧ τ d = false ∧ hit v d ω'
              · rcases hOther with ⟨d₁, hd₁Ne, _, hHit1⟩
                have h1 : (1 : ℝ) ≤ ∑ d₁' : PaperBand1DirIdx R0, ∑ d₂' ∈ Finset.univ.erase d₁',
                    if hit v d₁' ω' ∧ hit v d₂' ω' then (1 : ℝ) else 0 := by
                  calc (1 : ℝ) = if hit v d₀ ω' ∧ hit v d₁ ω' then 1 else 0 := by rw [if_pos ⟨hH0, hHit1⟩]
                    _ ≤ ∑ d₂' ∈ Finset.univ.erase d₀, if hit v d₀ ω' ∧ hit v d₂' ω' then (1 : ℝ) else 0 :=
                        Finset.single_le_sum (f := fun d₂' => if hit v d₀ ω' ∧ hit v d₂' ω' then (1 : ℝ) else 0)
                          (fun _ _ => by split_ifs <;> norm_num)
                          (Finset.mem_erase.mpr ⟨hd₁Ne, Finset.mem_univ d₁⟩)
                    _ ≤ _ := Finset.single_le_sum
                        (f := fun d₁' => ∑ d₂' ∈ Finset.univ.erase d₁',
                          if hit v d₁' ω' ∧ hit v d₂' ω' then (1 : ℝ) else 0)
                        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
                        (Finset.mem_univ d₀)
                linarith
              · push Not at hOther
                have hMem : v ∈ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hvNext, hvA⟩, ?_⟩
                  funext d
                  have hChar := siteStateSig_next_char hn R0 M_dir RB2 C0 uMax eta1
                    hInvSt hInvNext hMono hvSt hvNext d
                  by_cases hd0 : d = d₀
                  · subst hd0
                    rw [hσd₀]
                    exact (hChar.2.2 hτd₀).mpr hH0
                  · have hσEqτ : σ d = τ d := by rw [hτEq, Function.update_of_ne hd0]
                    rw [hσEqτ]
                    cases hτd : τ d
                    · cases hNextD : siteStateSig (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) v d
                      · rfl
                      · exact (hOther d hd0 hτd ((hChar.2.2 hτd).mp hNextD)).elim
                    · exact hChar.2.1 hτd
                rw [if_pos hMem]; linarith
          · rw [if_neg hH0]; linarith
        have hSubLinear : ∀ (f g : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ),
            μ.condExp ℱ k (fun ω' => f ω' - g ω') ω = μ.condExp ℱ k f ω - μ.condExp ℱ k g ω := by
          intro f g
          have hEq : (fun ω' => f ω' - g ω') = (fun ω' => f ω' + (-1 : ℝ) * g ω') := by
            funext ω'; ring
          rw [hEq, μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k]; ring
        have hCE := condExp_le_of_fiber_pos μ ℱ k _ _ ω hPt
        rw [hSubLinear, hSubLinear, hHitProb v hvInter d₀, condExp_finset_sum_local μ ℱ k,
            condExp_finset_sum_local μ ℱ k] at hCE
        have hInner : (∑ d₁ : PaperBand1DirIdx R0,
              μ.condExp ℱ k (fun ω' => ∑ d₂ ∈ Finset.univ.erase d₁,
                if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ω) =
            ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
              μ.condExp ℱ k (fun ω' => if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ω :=
          Finset.sum_congr rfl fun d₁ _ => condExp_finset_sum_local μ ℱ k _ _ ω
        rw [hInner] at hCE
        dsimp only [pairErr]; linarith
      rw [abs_le]; constructor <;> linarith [hPairErrNN v]
    · -- Not a single-bit predecessor of `σ`: target sum is `0`, and entry requires either `¬ sigLe τ σ`
      -- (probability `0`!) or `≥ 2` simultaneous hits `hit v d₁ ∧ hit v d₂` (bounded by `pairErr v`)!
      have hSum0 : (∑ d : PaperBand1DirIdx R0,
            if σ d = true ∧ τ = Function.update σ d false then rC d else 0) = 0 :=
        Finset.sum_eq_zero fun d _ => if_neg (fun h => hPred ⟨d, h⟩)
      rw [hSum0, sub_zero]
      have hEnterNN : 0 ≤ μ.condExp ℱ k (enter v) ω :=
        μ.condExp_nonneg ℱ k (fun _ => by dsimp only [enter]; split_ifs <;> norm_num) ω
      have hEnterLePair : μ.condExp ℱ k (enter v) ω ≤ pairErr v := by
        have hPt : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' →
            enter v ω' ≤
              (∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
                if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0) +
              (∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
                if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) := by
          intro ω' hH hPos
          rcases hFiberPath ω' hH hPos with ⟨_, _, hInvNext, hMono, _⟩
          dsimp only [enter]
          have hS1NN : 0 ≤ ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
              if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          have hS2NN : 0 ≤ ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
              if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          by_cases hE : v ∈ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ
          · rw [if_pos hE]
            have hvNext : v ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet :=
              (Finset.mem_inter.mp (Finset.mem_filter.mp hE).1).1
            have hNextSig : siteStateSig (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) v = σ :=
              (Finset.mem_filter.mp hE).2
            have hLe : sigLe τ σ := fun d hτd => by
              have hChar := siteStateSig_next_char hn R0 M_dir RB2 C0 uMax eta1
                hInvSt hInvNext hMono hvSt hvNext d
              rw [← hNextSig]; exact hChar.2.1 hτd
            -- Since `τ ≠ σ` and `sigLe τ σ`, there exists `d₁` with `τ d₁ = false ∧ σ d₁ = true`.
            have hEx1 : ∃ d₁ : PaperBand1DirIdx R0, τ d₁ = false ∧ σ d₁ = true := by
              by_contra hNo; push Not at hNo
              apply hSigNe; funext d
              cases hτd : τ d
              · cases hσd : σ d
                · rfl
                · exact (hNo d hτd hσd).elim
              · exact (hLe d hτd).symm
            rcases hEx1 with ⟨d₁, hτ1, hσ1⟩
            -- Since `¬ hPred`, `τ ≠ Function.update σ d₁ false`, so there exists `d₂ ≠ d₁` with `τ d₂ = false ∧ σ d₂ = true`!
            have hEx2 : ∃ d₂ : PaperBand1DirIdx R0, d₂ ≠ d₁ ∧ τ d₂ = false ∧ σ d₂ = true := by
              by_contra hNo; push Not at hNo
              apply hPred; refine ⟨d₁, hσ1, ?_⟩
              funext d
              by_cases hd : d = d₁
              · rw [hd, hτ1]; simp
              · rw [Function.update_of_ne hd]
                cases hτd : τ d
                · cases hσd : σ d
                  · rfl
                  · exact (hNo d hd hτd hσd).elim
                · exact (hLe d hτd).symm
            rcases hEx2 with ⟨d₂, hd₂Ne, hτ2, hσ2⟩
            have hHit1 : hit v d₁ ω' := ((siteStateSig_next_char hn R0 M_dir RB2 C0 uMax eta1
              hInvSt hInvNext hMono hvSt hvNext d₁).2.2 hτ1).mp (by rw [hNextSig, hσ1])
            have hHit2 : hit v d₂ ω' := ((siteStateSig_next_char hn R0 M_dir RB2 C0 uMax eta1
              hInvSt hInvNext hMono hvSt hvNext d₂).2.2 hτ2).mp (by rw [hNextSig, hσ2])
            have h1 : (1 : ℝ) ≤ ∑ d₁' : PaperBand1DirIdx R0, ∑ d₂' ∈ Finset.univ.erase d₁',
                if hit v d₁' ω' ∧ hit v d₂' ω' then (1 : ℝ) else 0 := by
              calc (1 : ℝ) = if hit v d₁ ω' ∧ hit v d₂ ω' then 1 else 0 := by rw [if_pos ⟨hHit1, hHit2⟩]
                _ ≤ ∑ d₂' ∈ Finset.univ.erase d₁, if hit v d₁ ω' ∧ hit v d₂' ω' then (1 : ℝ) else 0 :=
                    Finset.single_le_sum (f := fun d₂' => if hit v d₁ ω' ∧ hit v d₂' ω' then (1 : ℝ) else 0)
                      (fun _ _ => by split_ifs <;> norm_num)
                      (Finset.mem_erase.mpr ⟨hd₂Ne, Finset.mem_univ d₂⟩)
                _ ≤ _ := Finset.single_le_sum
                    (f := fun d₁' => ∑ d₂' ∈ Finset.univ.erase d₁',
                      if hit v d₁' ω' ∧ hit v d₂' ω' then (1 : ℝ) else 0)
                    (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
                    (Finset.mem_univ d₁)
            linarith
          · rw [if_neg hE]; linarith
        have hCE := condExp_le_of_fiber_pos μ ℱ k _ _ ω hPt
        rw [μ.condExp_add ℱ k, condExp_finset_sum_local μ ℱ k, condExp_finset_sum_local μ ℱ k] at hCE
        have hInner : (∑ d₁ : PaperBand1DirIdx R0,
              μ.condExp ℱ k (fun ω' => ∑ d₂ ∈ Finset.univ.erase d₁,
                if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ω) =
            ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
              μ.condExp ℱ k (fun ω' => if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ω :=
          Finset.sum_congr rfl fun d₁ _ => condExp_finset_sum_local μ ℱ k _ _ ω
        rw [hInner] at hCE
        exact hCE
      rw [abs_of_nonneg hEnterNN]
      exact hEnterLePair
  -- Step 5: Assemble the full cell drift by summing `hEnterBound` and `hLeaveBound`!
  have hInflowEq :
      (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
        ∑ d : PaperBand1DirIdx R0,
          if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0) =
      ∑ d : PaperBand1DirIdx R0,
        if σ d = true then rC d * ((stateLabeledOpenSet st A (Function.update σ d false)).card : ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hσd : σ d = true
    · rw [if_pos hσd]
      have hNeUpd : Function.update σ d false ≠ σ := fun h => by
        have := congrFun h d; simp [hσd] at this
      have hFilt : ((st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ)).filter
            (fun v => siteStateSig st v = Function.update σ d false) =
          stateLabeledOpenSet st A (Function.update σ d false) := by
        ext v; simp only [Finset.mem_filter, stateLabeledOpenSet]
        exact ⟨fun ⟨⟨hv, _⟩, hEq⟩ => ⟨hv, hEq⟩, fun ⟨hv, hEq⟩ => ⟨⟨hv, hEq ▸ hNeUpd⟩, hEq⟩⟩
      trans (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
          if siteStateSig st v = Function.update σ d false then rC d else 0)
      · refine Finset.sum_congr rfl fun v _ => by simp [hσd]
      · rw [← Finset.sum_filter, hFilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · rw [if_neg hσd]
      exact Finset.sum_eq_zero fun v _ => by simp [hσd]
  have hOutflowEq :
      (∑ _v ∈ stateLabeledOpenSet st A σ,
          ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate)) =
      ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) *
        ((stateLabeledOpenSet st A σ).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hDecomp]
  dsimp only [drift]
  rw [← hInflowEq, ← hOutflowEq]
  have hDiffEq :
      ((∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), μ.condExp ℱ k (enter v) ω) -
       (∑ v ∈ stateLabeledOpenSet st A σ, μ.condExp ℱ k (leave v) ω)) -
      ((∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
          ∑ d : PaperBand1DirIdx R0,
            if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0) -
       (∑ _v ∈ stateLabeledOpenSet st A σ,
          ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate))) =
      (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
        (μ.condExp ℱ k (enter v) ω -
          ∑ d : PaperBand1DirIdx R0,
            if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0)) -
      (∑ v ∈ stateLabeledOpenSet st A σ,
        (μ.condExp ℱ k (leave v) ω -
          ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
  rw [hDiffEq]
  have hTri := abs_sub
    (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
      (μ.condExp ℱ k (enter v) ω -
        ∑ d : PaperBand1DirIdx R0,
          if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0))
    (∑ v ∈ stateLabeledOpenSet st A σ,
      (μ.condExp ℱ k (leave v) ω -
        ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate)))
  have hSumEnter :
      |∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
        (μ.condExp ℱ k (enter v) ω -
          ∑ d : PaperBand1DirIdx R0,
            if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0)| ≤
      ∑ v ∈ st.openSet ∩ A, if siteStateSig st v ≠ σ then pairErr v else 0 := by
    calc _ ≤ ∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
              |μ.condExp ℱ k (enter v) ω -
                ∑ d : PaperBand1DirIdx R0,
                  if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), pairErr v :=
            Finset.sum_le_sum hEnterBound
      _ = _ := by rw [Finset.sum_filter]
  have hSumLeave :
      |∑ v ∈ stateLabeledOpenSet st A σ,
        (μ.condExp ℱ k (leave v) ω -
          ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate))| ≤
      |∑ v ∈ stateLabeledOpenSet st A σ,
        (band3DelProb spec k st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))| +
      ∑ v ∈ stateLabeledOpenSet st A σ,
        (step3OverlapErr spec k st v +
         (spec.hLowMax k + spec.pSub k v) *
           ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) +
            spec.hLowMax k + band3DelProb spec k st v) +
         pairErr v) := by
    have hSplitL :
        (∑ v ∈ stateLabeledOpenSet st A σ,
          (μ.condExp ℱ k (leave v) ω -
            ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate))) =
        (∑ v ∈ stateLabeledOpenSet st A σ,
          (band3DelProb spec k st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))) +
        (∑ v ∈ stateLabeledOpenSet st A σ,
          (μ.condExp ℱ k (leave v) ω -
            ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) -
            (band3DelProb spec k st v -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hSplitL]
    calc _ ≤ |∑ v ∈ stateLabeledOpenSet st A σ,
                (band3DelProb spec k st v -
                  concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))| +
              |∑ v ∈ stateLabeledOpenSet st A σ,
                (μ.condExp ℱ k (leave v) ω -
                  ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) -
                  (band3DelProb spec k st v -
                    concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))))| :=
            abs_add_le _ _
      _ ≤ |∑ v ∈ stateLabeledOpenSet st A σ,
                (band3DelProb spec k st v -
                  concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))| +
              ∑ v ∈ stateLabeledOpenSet st A σ,
                |μ.condExp ℱ k (leave v) ω -
                  ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) -
                  (band3DelProb spec k st v -
                    concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))| :=
            add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum hLeaveBound)
  unfold stateLabeledDriftErrSigned
  dsimp only
  linarith

/-- **EXACT ONE-STEP `2^D`-STATE METZLER CONDITIONAL DRIFT BOUNDS ON `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`**:
    Corollary of `fullThreeBandKernel_oneStep_stateLabeled_drift_bounds_signed` via `stateLabeledDriftErrSigned_le`! -/
theorem fullThreeBandKernel_oneStep_stateLabeled_drift_bounds
    {n N k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) (hk : k < N)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (hASub : A ⊆ paperRefinedCellPts hn R0 M_dir c)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hFiber : (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).fiberProb
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hALive : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      v ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).livePts k)
    (hB2Le : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
        (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v ≤
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k)
    (hThinLe1 : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k -
        band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
          (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v +
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub k v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n k d.1 (c.band1Band d)
    let barAlphaRate : ℝ :=
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c * (Real.log (n : ℝ) / (n : ℝ))
    let drift : ℝ :=
      (∑ d : PaperBand1DirIdx R0,
          if σ d = true then rC d * ((stateLabeledOpenSet st A (Function.update σ d false)).card : ℝ) else 0) -
        ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) *
          ((stateLabeledOpenSet st A σ).card : ℝ)
    |μ.condExp ℱ k
        (fun ω' => ((stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ).card : ℝ) -
                   ((stateLabeledOpenSet (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) A σ).card : ℝ)) ω - drift| ≤
      stateLabeledDriftErr hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω :=
  le_trans
    (fullThreeBandKernel_oneStep_stateLabeled_drift_bounds_signed hn R0 M_dir RB2 C0 uMax eta1 hk c A σ
      hASub ω hFiber hNotAb hNonempty hALive hB2Le hThinLe1 hSlackAll)
    (stateLabeledDriftErrSigned_le hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω)

/-! ### 3. Exact `ℓ₁`-Contraction of the `2^D`-State Metzler Operator & Multivariate Euler Error -/

/-- Discrete `2^D`-state Band-1 Metzler transition operator:
    `metzlerOp r u σ = (1 - ∑_d r d) * u σ + ∑_{d : σ d = true} r d * u (Function.update σ d false)`. -/
noncomputable def metzlerOp {D : Type*} [Fintype D] [DecidableEq D]
    (r : D → ℝ) (u : (D → Bool) → ℝ) (σ : D → Bool) : ℝ :=
  (1 - ∑ d : D, r d) * u σ +
    ∑ d : D, if σ d = true then r d * u (Function.update σ d false) else 0

lemma metzlerOp_add {D : Type*} [Fintype D] [DecidableEq D]
    (r : D → ℝ) (u v : (D → Bool) → ℝ) (σ : D → Bool) :
    metzlerOp r (fun τ => u τ + v τ) σ = metzlerOp r u σ + metzlerOp r v σ := by
  unfold metzlerOp
  have hS : (∑ d : D, if σ d = true then r d * (u (Function.update σ d false) + v (Function.update σ d false)) else 0) =
      (∑ d : D, if σ d = true then r d * u (Function.update σ d false) else 0) +
      (∑ d : D, if σ d = true then r d * v (Function.update σ d false) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
  rw [hS]; ring

/-- Key bijection identity for `2^D` bit-flip sums:
    `∑_σ (if σ d = true then f (update σ d false) else 0) = ∑_τ (if τ d = false then f τ else 0)`! -/
private lemma sum_boolFun_flip_bit {D : Type*} [Fintype D] [DecidableEq D]
    (d : D) (f : (D → Bool) → ℝ) :
    (∑ σ : D → Bool, if σ d = true then f (Function.update σ d false) else 0) =
      ∑ τ : D → Bool, if τ d = false then f τ else 0 := by
  refine Finset.sum_bij (fun σ _ => Function.update σ d (!σ d))
    (fun _ _ => Finset.mem_univ _)
    (fun σ₁ _ σ₂ _ h => by
      funext d'
      by_cases hd : d' = d
      · have hAt := congrFun h d
        simp only [Function.update_self] at hAt
        rw [hd]
        cases h1 : σ₁ d <;> cases h2 : σ₂ d <;> simp_all
      · have hAt := congrFun h d'
        simpa [Function.update_of_ne hd] using hAt)
    (fun τ _ => ⟨Function.update τ d (!τ d), Finset.mem_univ _, by
      funext d'
      by_cases hd : d' = d
      · rw [hd]; simp
      · simp [Function.update_of_ne hd]⟩)
    (fun σ _ => by
      cases hσ : σ d
      · simp [hσ]
      · simp [hσ])

/-- **EXACT `ℓ₁`-CONTRACTION OF THE `2^D`-STATE METZLER OPERATOR (`metzlerOp_l1_contraction`)**:
    Whenever `r d ≥ 0` for all `d` and `∑_d r d ≤ 1`,
    ```
      ∑_{σ : D → Bool} |metzlerOp r u σ| ≤ ∑_{σ : D → Bool} |u σ|!
    ```
    (Eliminates ALL exponential-in-`D` Gronwall blowup!) -/
theorem metzlerOp_l1_contraction {D : Type*} [Fintype D] [DecidableEq D]
    (r : D → ℝ) (u : (D → Bool) → ℝ)
    (hr0 : ∀ d : D, 0 ≤ r d) (hrSum : ∑ d : D, r d ≤ 1) :
    (∑ σ : D → Bool, |metzlerOp r u σ|) ≤ ∑ σ : D → Bool, |u σ| := by
  have h1m : 0 ≤ 1 - ∑ d : D, r d := sub_nonneg.mpr hrSum
  have hStep : ∀ σ : D → Bool,
      |metzlerOp r u σ| ≤
        (1 - ∑ d : D, r d) * |u σ| +
        ∑ d : D, if σ d = true then r d * |u (Function.update σ d false)| else 0 := by
    intro σ
    unfold metzlerOp
    calc |(1 - ∑ d : D, r d) * u σ +
            ∑ d : D, if σ d = true then r d * u (Function.update σ d false) else 0|
        ≤ |(1 - ∑ d : D, r d) * u σ| +
            |∑ d : D, if σ d = true then r d * u (Function.update σ d false) else 0| :=
          abs_add_le _ _
      _ ≤ (1 - ∑ d : D, r d) * |u σ| +
            ∑ d : D, |if σ d = true then r d * u (Function.update σ d false) else 0| := by
          rw [abs_mul, abs_of_nonneg h1m]
          exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hσ : σ d = true
          · rw [if_pos hσ, if_pos hσ, abs_mul, abs_of_nonneg (hr0 d)]
          · rw [if_neg hσ, if_neg hσ, abs_zero]
  calc (∑ σ : D → Bool, |metzlerOp r u σ|)
      ≤ (∑ σ : D → Bool, (1 - ∑ d : D, r d) * |u σ|) +
        (∑ σ : D → Bool, ∑ d : D, if σ d = true then r d * |u (Function.update σ d false)| else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun σ _ => hStep σ
    _ = (∑ τ : D → Bool, (1 - ∑ d : D, r d) * |u τ|) +
        (∑ τ : D → Bool, ∑ d : D, if τ d = false then r d * |u τ| else 0) := by
          congr 1
          rw [Finset.sum_comm]
          trans (∑ d : D, ∑ τ : D → Bool, if τ d = false then r d * |u τ| else 0)
          · refine Finset.sum_congr rfl fun d _ =>
              sum_boolFun_flip_bit d (fun τ => r d * |u τ|)
          · rw [Finset.sum_comm]
    _ = ∑ τ : D → Bool, (1 - ∑ d : D, if τ d = true then r d else 0) * |u τ| := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun τ _ => ?_
          have hSplit : (∑ d : D, r d) =
              (∑ d : D, if τ d = true then r d else 0) +
              (∑ d : D, if τ d = false then r d else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun d _ => by cases hτ : τ d <;> simp [hτ]
          have hPull : (∑ d : D, if τ d = false then r d * |u τ| else 0) =
              (∑ d : D, if τ d = false then r d else 0) * |u τ| := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
          rw [hPull, hSplit]; ring
    _ ≤ ∑ τ : D → Bool, |u τ| := by
          refine Finset.sum_le_sum fun τ _ => ?_
          have hNN : 0 ≤ ∑ d : D, if τ d = true then r d else 0 :=
            Finset.sum_nonneg fun d _ => by split_ifs; exact hr0 d; exact le_rfl
          nlinarith [abs_nonneg (u τ)]

/-- Exact `ℓ₁` operator norm bound on `metzlerOp r - Id`:
    `∑_σ |metzlerOp r u σ - u σ| ≤ 2 * (∑_d r d) * ∑_σ |u σ|`! -/
theorem metzlerOp_sub_id_l1_le {D : Type*} [Fintype D] [DecidableEq D]
    (r : D → ℝ) (u : (D → Bool) → ℝ) (hr0 : ∀ d : D, 0 ≤ r d) :
    (∑ σ : D → Bool, |metzlerOp r u σ - u σ|) ≤
      2 * (∑ d : D, r d) * (∑ σ : D → Bool, |u σ|) := by
  have hStep : ∀ σ : D → Bool,
      |metzlerOp r u σ - u σ| ≤
        (∑ d : D, r d) * |u σ| +
        ∑ d : D, if σ d = true then r d * |u (Function.update σ d false)| else 0 := by
    intro σ
    unfold metzlerOp
    have hEq : (1 - ∑ d : D, r d) * u σ +
        (∑ d : D, if σ d = true then r d * u (Function.update σ d false) else 0) - u σ =
        (-(∑ d : D, r d) * u σ) +
        (∑ d : D, if σ d = true then r d * u (Function.update σ d false) else 0) := by ring
    rw [hEq]
    have hSumNN : 0 ≤ ∑ d : D, r d := Finset.sum_nonneg fun d _ => hr0 d
    calc |(-(∑ d : D, r d) * u σ) +
            ∑ d : D, if σ d = true then r d * u (Function.update σ d false) else 0|
        ≤ |-(∑ d : D, r d) * u σ| +
            |∑ d : D, if σ d = true then r d * u (Function.update σ d false) else 0| :=
          abs_add_le _ _
      _ ≤ (∑ d : D, r d) * |u σ| +
            ∑ d : D, |if σ d = true then r d * u (Function.update σ d false) else 0| := by
          rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hSumNN]
          exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hσ : σ d = true
          · rw [if_pos hσ, if_pos hσ, abs_mul, abs_of_nonneg (hr0 d)]
          · rw [if_neg hσ, if_neg hσ, abs_zero]
  calc (∑ σ : D → Bool, |metzlerOp r u σ - u σ|)
      ≤ (∑ σ : D → Bool, (∑ d : D, r d) * |u σ|) +
        (∑ σ : D → Bool, ∑ d : D, if σ d = true then r d * |u (Function.update σ d false)| else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun σ _ => hStep σ
    _ = (∑ d : D, r d) * (∑ τ : D → Bool, |u τ|) +
        (∑ τ : D → Bool, ∑ d : D, if τ d = false then r d * |u τ| else 0) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          trans (∑ d : D, ∑ τ : D → Bool, if τ d = false then r d * |u τ| else 0)
          · refine Finset.sum_congr rfl fun d _ =>
              sum_boolFun_flip_bit d (fun τ => r d * |u τ|)
          · rw [Finset.sum_comm]
    _ ≤ (∑ d : D, r d) * (∑ τ : D → Bool, |u τ|) +
        (∑ τ : D → Bool, (∑ d : D, r d) * |u τ|) := by
          apply add_le_add le_rfl
          refine Finset.sum_le_sum fun τ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun d _ => ?_
          by_cases hτ : τ d = false
          · rw [if_pos hτ]
          · rw [if_neg hτ]; exact mul_nonneg (hr0 d) (abs_nonneg _)
    _ = 2 * (∑ d : D, r d) * (∑ σ : D → Bool, |u σ|) := by
          rw [← Finset.mul_sum]; ring

/-- **DETERMINISTIC LINEAR-IN-`D` `2^D`-STATE METZLER DOOB COMPARISON (`metzler_2D_doob_l1_bound`)**:
    Given ANY sequence of `2^D`-vectors `e k` (`e 0 = 0`) and Doob martingale `M k` (`M 0 = 0`)
    such that `u k := e k - M k` satisfies
    `|(u (j + 1) σ - u j σ) - (metzlerOp (r j) (e j) σ - e j σ)| ≤ δ j σ`
    with `r j d ≥ 0` and `∑_d r j d ≤ 1`, we have for EVERY `k`:
    ```
      ∑_σ |e k σ| ≤ (1 + 2 * ∑_{j < k} ∑_d r j d) * M_max + ∑_{j < k} ∑_σ δ j σ
    ```
    whenever `∀ j ≤ k, ∑_σ |M j σ| ≤ M_max`! (ZERO exponential Gronwall factor!) -/
theorem metzler_2D_doob_l1_bound {D : Type*} [Fintype D] [DecidableEq D]
    (r : ℕ → D → ℝ) (e M δ : ℕ → (D → Bool) → ℝ) {M_max : ℝ} (_hMNN : 0 ≤ M_max)
    (he0 : ∀ σ, e 0 σ = 0) (hM0 : ∀ σ, M 0 σ = 0) :
    ∀ k : ℕ,
      (∀ j < k, ∀ d, 0 ≤ r j d) →
      (∀ j < k, ∑ d : D, r j d ≤ 1) →
      (∀ j < k, ∀ σ,
        |((e (j + 1) σ - M (j + 1) σ) - (e j σ - M j σ)) -
          (metzlerOp (r j) (e j) σ - e j σ)| ≤ δ j σ) →
      (∀ j ≤ k, (∑ σ : D → Bool, |M j σ|) ≤ M_max) →
      (∑ σ : D → Bool, |e k σ|) ≤
        (1 + 2 * ∑ j ∈ Finset.range k, ∑ d : D, r j d) * M_max +
        ∑ j ∈ Finset.range k, ∑ σ : D → Bool, δ j σ := by
  let u : ℕ → (D → Bool) → ℝ := fun j σ => e j σ - M j σ
  have hU : ∀ k : ℕ,
      (∀ j < k, ∀ d, 0 ≤ r j d) →
      (∀ j < k, ∑ d : D, r j d ≤ 1) →
      (∀ j < k, ∀ σ, |(u (j + 1) σ - u j σ) - (metzlerOp (r j) (e j) σ - e j σ)| ≤ δ j σ) →
      (∀ j ≤ k, (∑ σ : D → Bool, |M j σ|) ≤ M_max) →
      (∑ σ : D → Bool, |u k σ|) ≤
        (2 * ∑ j ∈ Finset.range k, ∑ d : D, r j d) * M_max +
        ∑ j ∈ Finset.range k, ∑ σ : D → Bool, δ j σ := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ _
      simp [u, he0, hM0]
    | succ k ih =>
      intro hr0 hrSum hStep hMBd
      have hPrev := ih
        (fun j hj => hr0 j (Nat.lt_succ_of_lt hj))
        (fun j hj => hrSum j (Nat.lt_succ_of_lt hj))
        (fun j hj => hStep j (Nat.lt_succ_of_lt hj))
        (fun j hj => hMBd j (Nat.le_succ_of_le hj))
      have hEj : e k = fun τ => u k τ + M k τ := funext fun τ => by dsimp only [u]; ring
      have hUstep : ∀ σ : D → Bool,
          |u (k + 1) σ| ≤ |metzlerOp (r k) (u k) σ| + |metzlerOp (r k) (M k) σ - M k σ| + δ k σ := by
        intro σ
        have hMetAdd : metzlerOp (r k) (e k) σ = metzlerOp (r k) (u k) σ + metzlerOp (r k) (M k) σ := by
          rw [hEj]; exact metzlerOp_add (r k) (u k) (M k) σ
        have hId : u (k + 1) σ =
            metzlerOp (r k) (u k) σ + (metzlerOp (r k) (M k) σ - M k σ) +
            ((u (k + 1) σ - u k σ) - (metzlerOp (r k) (e k) σ - e k σ)) := by
          rw [hMetAdd]; dsimp only [u]; ring
        rw [hId]
        calc |metzlerOp (r k) (u k) σ + (metzlerOp (r k) (M k) σ - M k σ) +
                ((u (k + 1) σ - u k σ) - (metzlerOp (r k) (e k) σ - e k σ))|
            ≤ |metzlerOp (r k) (u k) σ + (metzlerOp (r k) (M k) σ - M k σ)| +
              |(u (k + 1) σ - u k σ) - (metzlerOp (r k) (e k) σ - e k σ)| :=
              abs_add_le _ _
          _ ≤ |metzlerOp (r k) (u k) σ| + |metzlerOp (r k) (M k) σ - M k σ| + δ k σ :=
              add_le_add (abs_add_le _ _) (hStep k (Nat.lt_succ_self k) σ)
      have hContr := metzlerOp_l1_contraction (r k) (u k)
        (hr0 k (Nat.lt_succ_self k)) (hrSum k (Nat.lt_succ_self k))
      have hOp := metzlerOp_sub_id_l1_le (r k) (M k) (hr0 k (Nat.lt_succ_self k))
      have hMk := hMBd k (Nat.le_succ k)
      have hSumR0 : 0 ≤ ∑ d : D, r k d := Finset.sum_nonneg fun d _ => hr0 k (Nat.lt_succ_self k) d
      have hOpM : 2 * (∑ d : D, r k d) * (∑ σ : D → Bool, |M k σ|) ≤
          2 * (∑ d : D, r k d) * M_max :=
        mul_le_mul_of_nonneg_left hMk (by linarith)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc (∑ σ : D → Bool, |u (k + 1) σ|)
          ≤ (∑ σ : D → Bool, |metzlerOp (r k) (u k) σ|) +
            (∑ σ : D → Bool, |metzlerOp (r k) (M k) σ - M k σ|) +
            (∑ σ : D → Bool, δ k σ) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun σ _ => hUstep σ
        _ ≤ (∑ σ : D → Bool, |u k σ|) + 2 * (∑ d : D, r k d) * M_max +
            (∑ σ : D → Bool, δ k σ) := by linarith
        _ ≤ _ := by linarith
  intro k hr0 hrSum hStep hMBd
  have hUk := hU k hr0 hrSum hStep hMBd
  have hMk := hMBd k le_rfl
  have hTri : (∑ σ : D → Bool, |e k σ|) ≤ (∑ σ : D → Bool, |u k σ|) + (∑ σ : D → Bool, |M k σ|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ _ => ?_
    have hEq : e k σ = u k σ + M k σ := by dsimp only [u]; ring
    rw [hEq]; exact abs_add_le _ _
  linarith

/-! ### 4. Multivariate Product-Rule Taylor Lemma & Exact `2^D`-State Euler Discretization Error -/

private lemma abs_prod_sub_prod_le {D : Type*} [DecidableEq D] (s : Finset D)
    (a δ : D → ℝ)
    (ha : ∀ d ∈ s, |a d| ≤ 1)
    (had : ∀ d ∈ s, |a d + δ d| ≤ 1) :
    |(∏ d ∈ s, (a d + δ d)) - ∏ d ∈ s, a d| ≤ ∑ d ∈ s, |δ d| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hProdLe : |∏ d ∈ s, a d| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun d _ => abs_nonneg _) (fun d hd => ha d (Finset.mem_insert_of_mem hd))
    have hIH := ih (fun d hd => ha d (Finset.mem_insert_of_mem hd))
      (fun d hd => had d (Finset.mem_insert_of_mem hd))
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hEq : (a x + δ x) * (∏ d ∈ s, (a d + δ d)) - a x * (∏ d ∈ s, a d) =
        (a x + δ x) * ((∏ d ∈ s, (a d + δ d)) - ∏ d ∈ s, a d) + δ x * (∏ d ∈ s, a d) := by ring
    rw [hEq]
    calc |(a x + δ x) * ((∏ d ∈ s, (a d + δ d)) - ∏ d ∈ s, a d) + δ x * (∏ d ∈ s, a d)|
        ≤ |(a x + δ x) * ((∏ d ∈ s, (a d + δ d)) - ∏ d ∈ s, a d)| + |δ x * (∏ d ∈ s, a d)| :=
          abs_add_le _ _
      _ = |a x + δ x| * |(∏ d ∈ s, (a d + δ d)) - ∏ d ∈ s, a d| + |δ x| * |∏ d ∈ s, a d| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * (∑ d ∈ s, |δ d|) + |δ x| * 1 := by
          apply add_le_add
          · exact mul_le_mul (had x (Finset.mem_insert_self x s)) hIH (abs_nonneg _) zero_le_one
          · exact mul_le_mul_of_nonneg_left hProdLe (abs_nonneg _)
      _ = |δ x| + ∑ d ∈ s, |δ d| := by ring

/-- Exact elementary multivariate product-rule Taylor bound (zero derivatives needed!):
    for `|a d| ≤ 1` and `|a d + δ d| ≤ 1`,
    `|∏ (a d + δ d) - ∏ a d - ∑ δ d * ∏_{d' ≠ d} a d'| ≤ ∑_d |δ d| * ∑_{d' ≠ d} |δ d'|`! -/
theorem abs_prod_linear_err_le {D : Type*} [DecidableEq D] (s : Finset D)
    (a δ : D → ℝ)
    (ha : ∀ d ∈ s, |a d| ≤ 1)
    (had : ∀ d ∈ s, |a d + δ d| ≤ 1) :
    |(∏ d ∈ s, (a d + δ d)) - (∏ d ∈ s, a d) - ∑ d ∈ s, δ d * ∏ d' ∈ s.erase d, a d'| ≤
      ∑ d ∈ s, |δ d| * ∑ d' ∈ s.erase d, |δ d'| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have haS : ∀ d ∈ s, |a d| ≤ 1 := fun d hd => ha d (Finset.mem_insert_of_mem hd)
    have hadS : ∀ d ∈ s, |a d + δ d| ≤ 1 := fun d hd => had d (Finset.mem_insert_of_mem hd)
    have hIH := ih haS hadS
    have hDiff := abs_prod_sub_prod_le s a δ haS hadS
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hEraseX : (insert x s).erase x = s := Finset.erase_insert hx
    rw [hEraseX]
    have hLinearS : (∑ d ∈ s, δ d * ∏ d' ∈ (insert x s).erase d, a d') =
        a x * ∑ d ∈ s, δ d * ∏ d' ∈ s.erase d, a d' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hne : x ≠ d := fun h => hx (h ▸ hd)
      have hEr : (insert x s).erase d = insert x (s.erase d) := by
        ext y; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hyd, rfl | hys⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyd, hys⟩
        · rintro (rfl | ⟨hyd, hys⟩)
          · exact ⟨hne, Or.inl rfl⟩
          · exact ⟨hyd, Or.inr hys⟩
      rw [hEr, Finset.prod_insert (fun h => hx (Finset.mem_of_mem_erase h))]
      ring
    rw [hLinearS]
    have hEq : (a x + δ x) * (∏ d ∈ s, (a d + δ d)) - a x * (∏ d ∈ s, a d) -
        (δ x * (∏ d ∈ s, a d) + a x * ∑ d ∈ s, δ d * ∏ d' ∈ s.erase d, a d') =
        a x * ((∏ d ∈ s, (a d + δ d)) - (∏ d ∈ s, a d) - ∑ d ∈ s, δ d * ∏ d' ∈ s.erase d, a d') +
        δ x * ((∏ d ∈ s, (a d + δ d)) - ∏ d ∈ s, a d) := by ring
    rw [hEq]
    have hRHS : (∑ d ∈ insert x s, |δ d| * ∑ d' ∈ (insert x s).erase d, |δ d'|) =
        |δ x| * (∑ d' ∈ s, |δ d'|) +
        (∑ d ∈ s, |δ d| * (|δ x| + ∑ d' ∈ s.erase d, |δ d'|)) := by
      rw [Finset.sum_insert hx, hEraseX]
      congr 1
      refine Finset.sum_congr rfl fun d hd => ?_
      have hne : x ≠ d := fun h => hx (h ▸ hd)
      have hEr : (insert x s).erase d = insert x (s.erase d) := by
        ext y; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hyd, rfl | hys⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyd, hys⟩
        · rintro (rfl | ⟨hyd, hys⟩)
          · exact ⟨hne, Or.inl rfl⟩
          · exact ⟨hyd, Or.inr hys⟩
      rw [hEr, Finset.sum_insert (fun h => hx (Finset.mem_of_mem_erase h))]
    rw [hRHS]
    have hExtraNN : 0 ≤ ∑ d ∈ s, |δ d| * |δ x| :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hSplitS : (∑ d ∈ s, |δ d| * (|δ x| + ∑ d' ∈ s.erase d, |δ d'|)) =
        (∑ d ∈ s, |δ d| * |δ x|) + ∑ d ∈ s, |δ d| * ∑ d' ∈ s.erase d, |δ d'| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hSplitS]
    calc |a x * ((∏ d ∈ s, (a d + δ d)) - (∏ d ∈ s, a d) - ∑ d ∈ s, δ d * ∏ d' ∈ s.erase d, a d') +
            δ x * ((∏ d ∈ s, (a d + δ d)) - ∏ d ∈ s, a d)|
        ≤ |a x| * |(∏ d ∈ s, (a d + δ d)) - (∏ d ∈ s, a d) - ∑ d ∈ s, δ d * ∏ d' ∈ s.erase d, a d'| +
          |δ x| * |(∏ d ∈ s, (a d + δ d)) - ∏ d ∈ s, a d| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * (∑ d ∈ s, |δ d| * ∑ d' ∈ s.erase d, |δ d'|) + |δ x| * (∑ d ∈ s, |δ d|) := by
          apply add_le_add
          · exact mul_le_mul (ha x (Finset.mem_insert_self x s)) hIH (abs_nonneg _) zero_le_one
          · exact mul_le_mul_of_nonneg_left hDiff (abs_nonneg _)
      _ ≤ _ := by linarith

/-- Companion exact one-step Euler error bound for `β₁(u) = u e^{-u}` directly from `beta0_euler_error_load`! -/
theorem beta1_euler_error_load {u v c : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hc : 0 < c) (hCap : c ≤ band1Cap v) :
    let Δ := band1Cap u - band1Cap v
    let r := Δ / betaTotOf u
    |beta1Of v - beta1Of u - (r * beta0Of u - r * beta1Of u)| ≤ 4 * Δ ^ 2 / c := by
  intro Δ r
  have hB0 := beta0_euler_error_load hu huv hc hCap
  dsimp only at hB0
  have hEpos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hU1pos : 0 < 1 + u := by linarith
  have hBetaTotPos : 0 < betaTotOf u := by unfold betaTotOf; positivity
  have hR_b0_b1 : r * beta0Of u - r * beta1Of u = -Δ + 2 * (Δ / (1 + u)) := by
    dsimp only [r]
    unfold beta0Of beta1Of betaTotOf
    field_simp [hEpos.ne', hU1pos.ne']
    ring
  have hBand1Id : ∀ x : ℝ, beta1Of x = band1Cap x - 2 * beta0Of x := fun x => by
    unfold beta1Of band1Cap beta0Of; ring
  have hDiff : beta1Of v - beta1Of u - (r * beta0Of u - r * beta1Of u) =
      -2 * (beta0Of v - beta0Of u + Δ / (1 + u)) := by
    rw [hR_b0_b1, hBand1Id v, hBand1Id u]
    dsimp only [Δ]; ring
  rw [hDiff, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hB0.1]
  dsimp only [Δ]
  have h4 : 2 * (2 * (band1Cap u - band1Cap v) ^ 2 / c) = 4 * (band1Cap u - band1Cap v) ^ 2 / c := by ring
  linarith [hB0.2, h4]

/-- **EXACT ONE-STEP `2^D`-STATE BAND-1 EULER DISCRETIZATION BOUND (`band1SigProbStep_euler_err`)**:
    For every refined cell `c : PaperRefinedCell R0`, every `σ : Band1StateSig R0`, and every step `k`
    where cumulative Band-1 load stays `≤ 2 - c_cap` (`c_cap > 0`) and each stage rate `≤ L`:
    ```
      | band1SigProbStep (k + 1) c σ - metzlerOp r_k (band1SigProbStep k c) σ |
        ≤ D * (4 * (L / n)² / c_cap) + (D * (2 * L / (c_cap * n) + 4 * (L / n)² / c_cap))²!
    ``` -/
theorem band1SigProbStep_euler_err {R0 M_dir n k : ℕ} (hn : 0 < n)
    (c : PaperRefinedCell R0) (σ : Band1StateSig R0)
    {c_cap L : ℝ} (hcPos : 0 < c_cap) (hLPos : 0 < L)
    (hCapNext : ∀ d : PaperBand1DirIdx R0,
      band1CumLoadStep M_dir n (k + 1) d.1 (c.band1Band d) ≤ 2 - c_cap)
    (hRateLe : ∀ d : PaperBand1DirIdx R0,
      band1TildeLambda M_dir (certStageOfStep n k) d.1 (c.band1Band d) ≤ L) :
    let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n k d.1 (c.band1Band d)
    let D_card : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let e1 : ℝ := 4 * (L / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L / (c_cap * (n : ℝ)) + e1
    |band1SigProbStep M_dir n (k + 1) c σ -
        metzlerOp rC (band1SigProbStep M_dir n k c) σ| ≤
      D_card * e1 + (D_card * stepB) ^ 2 := by
  intro rC D_card e1 stepB
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let a : PaperBand1DirIdx R0 → ℝ := fun d =>
    if σ d then band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      (certStageOfStep n) M_dir n k d.1 (c.band1Band d)
    else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      (certStageOfStep n) M_dir n k d.1 (c.band1Band d)
  let aNext : PaperBand1DirIdx R0 → ℝ := fun d =>
    if σ d then band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      (certStageOfStep n) M_dir n (k + 1) d.1 (c.band1Band d)
    else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      (certStageOfStep n) M_dir n (k + 1) d.1 (c.band1Band d)
  let δ : PaperBand1DirIdx R0 → ℝ := fun d => aNext d - a d
  have hB01Bounds : ∀ (u : ℝ), 0 ≤ u → 0 ≤ beta0Of u ∧ beta0Of u ≤ 1 ∧ 0 ≤ beta1Of u ∧ beta1Of u ≤ 1 := by
    intro u hu
    have hExpLe : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hExpPos : 0 < Real.exp (-u) := Real.exp_pos (-u)
    have h1u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hB1Le : beta1Of u ≤ 1 := by
      unfold beta1Of
      have hMul := mul_le_mul_of_nonneg_right h1u hExpPos.le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hMul
      nlinarith
    exact ⟨hExpPos.le, hExpLe, mul_nonneg hu hExpPos.le, hB1Le⟩
  -- Per-direction load/parameter/Euler facts:
  have hDir : ∀ d : PaperBand1DirIdx R0,
      let b0 := band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        (certStageOfStep n) M_dir n k d.1 (c.band1Band d)
      let b1 := band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        (certStageOfStep n) M_dir n k d.1 (c.band1Band d)
      |a d| ≤ 1 ∧ |a d + δ d| ≤ 1 ∧
      |δ d - (if σ d then rC d * b0 - rC d * b1 else -rC d * b0)| ≤ e1 ∧
      |δ d| ≤ stepB := by
    intro d b0 b1
    set Λk := band1CumLoadStep M_dir n k d.1 (c.band1Band d)
    set Λk1 := band1CumLoadStep M_dir n (k + 1) d.1 (c.band1Band d)
    set uk := band1ParamOfLoad Λk
    set uk1 := band1ParamOfLoad Λk1
    set Δ := band1TildeLambda M_dir (certStageOfStep n k) d.1 (c.band1Band d) / (n : ℝ)
    have hΔPos : 0 < Δ := div_pos (band1TildeLambdaGen_pos _ _ _ _ _ _) hnPos
    have hΔLe : Δ ≤ L / (n : ℝ) := div_le_div_of_nonneg_right (hRateLe d) hnPos.le
    have hΛStep : Λk1 = Λk + Δ := by
      dsimp only [Λk1, Λk, Δ]
      unfold band1CumLoadStep band1CumLoadStepGen band1TildeLambda
      rw [Finset.sum_range_succ]; ring
    have hΛk0 : 0 ≤ Λk := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
    have hΛk1Cap : Λk1 ≤ 2 - c_cap := hCapNext d
    have hΛkCap : Λk ≤ 2 - c_cap := by linarith
    have hSpecK := band1ParamOfLoad_spec hΛk0 (by linarith : Λk < 2)
    have hSpecK1 := band1ParamOfLoad_spec (by linarith : 0 ≤ Λk1) (by linarith : Λk1 < 2)
    have hukLe : uk ≤ uk1 := by
      by_contra hGt; push Not at hGt
      have hAnti := band1Cap_strictAntiOn hSpecK1.1 hSpecK.1 hGt
      linarith [hSpecK.2, hSpecK1.2]
    have hCapUk1 : c_cap ≤ band1Cap uk1 := by linarith [hSpecK1.2, hΛk1Cap]
    have hCapDiff : band1Cap uk - band1Cap uk1 = Δ := by linarith [hSpecK.2, hSpecK1.2, hΛStep]
    have hBetaTotGe : c_cap / 2 ≤ betaTotOf uk := by
      have hCapUk : c_cap ≤ band1Cap uk := by linarith [hSpecK.2, hΛkCap]
      unfold band1Cap at hCapUk; unfold betaTotOf
      nlinarith [mul_nonneg hSpecK.1 (Real.exp_pos (-uk)).le]
    have hRC_eq : rC d = Δ / betaTotOf uk := by
      dsimp only [rC, Δ, uk, Λk]
      unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
        band1CumLoadStep band1TildeLambda
      rw [div_div, mul_comm (betaTotOf _) (n : ℝ)]
    have hRC_le : rC d ≤ 2 * L / (c_cap * (n : ℝ)) := by
      rw [hRC_eq]
      calc Δ / betaTotOf uk ≤ (L / (n : ℝ)) / (c_cap / 2) :=
            div_le_div₀ (by positivity) hΔLe (by linarith) hBetaTotGe
        _ = 2 * L / (c_cap * (n : ℝ)) := by field_simp [hnPos.ne', hcPos.ne']
    have hRC_nn : 0 ≤ rC d := by rw [hRC_eq]; exact div_nonneg hΔPos.le (by linarith)
    have hE0 := beta0_euler_error_load hSpecK.1 hukLe hcPos hCapUk1
    dsimp only at hE0
    rw [hCapDiff] at hE0
    have hE1 := beta1_euler_error_load hSpecK.1 hukLe hcPos hCapUk1
    dsimp only at hE1
    rw [hCapDiff] at hE1
    have hB_uk := hB01Bounds uk hSpecK.1
    have hB_uk1 := hB01Bounds uk1 hSpecK1.1
    have hb0Eq : b0 = beta0Of uk := rfl
    have hb1Eq : b1 = beta1Of uk := rfl
    have hA_bd : |a d| ≤ 1 := by
      dsimp only [a]; split_ifs
      · change |beta1Of uk| ≤ 1; rw [abs_of_nonneg hB_uk.2.2.1]; exact hB_uk.2.2.2
      · change |beta0Of uk| ≤ 1; rw [abs_of_nonneg hB_uk.1]; exact hB_uk.2.1
    have hAD_bd : |a d + δ d| ≤ 1 := by
      have : a d + δ d = aNext d := by dsimp only [δ]; ring
      rw [this]; dsimp only [aNext]; split_ifs
      · change |beta1Of uk1| ≤ 1; rw [abs_of_nonneg hB_uk1.2.2.1]; exact hB_uk1.2.2.2
      · change |beta0Of uk1| ≤ 1; rw [abs_of_nonneg hB_uk1.1]; exact hB_uk1.2.1
    have hΔSqLe : Δ ^ 2 ≤ (L / (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hΔPos.le hΔLe 2
    have hErr : |δ d - (if σ d then rC d * b0 - rC d * b1 else -rC d * b0)| ≤ e1 := by
      dsimp only [δ, aNext, a, b0, b1, e1]
      cases hσ : σ d
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hEqR : rC d * beta0Of uk = Δ / (1 + uk) := by
          rw [hRC_eq]; unfold beta0Of betaTotOf
          have he : (Real.exp (-uk)) ≠ 0 := (Real.exp_pos (-uk)).ne'
          have h1u : (1 + uk) ≠ 0 := by linarith [hSpecK.1]
          field_simp [he, h1u]
        change |beta0Of uk1 - beta0Of uk - (-rC d * beta0Of uk)| ≤ 4 * (L / (n : ℝ)) ^ 2 / c_cap
        rw [neg_mul, sub_neg_eq_add, hEqR, abs_of_nonneg hE0.1]
        calc beta0Of uk1 - beta0Of uk + Δ / (1 + uk)
            ≤ 2 * Δ ^ 2 / c_cap := hE0.2
          _ ≤ 4 * (L / (n : ℝ)) ^ 2 / c_cap := by
              apply div_le_div_of_nonneg_right _ hcPos.le
              nlinarith [sq_nonneg Δ]
      · simp only [↓reduceIte]
        change |beta1Of uk1 - beta1Of uk - (rC d * beta0Of uk - rC d * beta1Of uk)| ≤
          4 * (L / (n : ℝ)) ^ 2 / c_cap
        rw [hRC_eq]
        exact le_trans hE1 (div_le_div_of_nonneg_right (by linarith) hcPos.le)
    have hLinAbs : |if σ d then rC d * b0 - rC d * b1 else -rC d * b0| ≤ rC d := by
      cases hσ : σ d
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, abs_neg, abs_mul, abs_of_nonneg hRC_nn]
        have : |b0| ≤ 1 := by rw [hb0Eq, abs_of_nonneg hB_uk.1]; exact hB_uk.2.1
        nlinarith
      · simp only [↓reduceIte]
        have hSub : |b0 - b1| ≤ 1 := by
          rw [hb0Eq, hb1Eq, abs_le]; constructor <;> linarith [hB_uk.1, hB_uk.2.1, hB_uk.2.2.1, hB_uk.2.2.2]
        have hEq : rC d * b0 - rC d * b1 = rC d * (b0 - b1) := by ring
        rw [hEq, abs_mul, abs_of_nonneg hRC_nn]
        nlinarith
    have hδBd : |δ d| ≤ stepB := by
      have hTri := abs_sub_abs_le_abs_sub (δ d) (if σ d then rC d * b0 - rC d * b1 else -rC d * b0)
      dsimp only [stepB]; linarith
    exact ⟨hA_bd, hAD_bd, hErr, hδBd⟩
  -- Apply `abs_prod_linear_err_le` to `Finset.univ`:
  have hTaylor := abs_prod_linear_err_le (Finset.univ : Finset (PaperBand1DirIdx R0)) a δ
    (fun d _ => (hDir d).1) (fun d _ => (hDir d).2.1)
  have hNextEq : band1SigProbStep M_dir n (k + 1) c σ = ∏ d : PaperBand1DirIdx R0, (a d + δ d) := by
    unfold band1SigProbStep band1SigProbStepGen
    refine Finset.prod_congr rfl fun d _ => by dsimp only [a, δ, aNext]; ring
  have hCurEq : band1SigProbStep M_dir n k c σ = ∏ d : PaperBand1DirIdx R0, a d := rfl
  -- Identify the linear Metzler increment `metzlerOp rC (band1SigProbStep k c) σ - band1SigProbStep k c σ`!
  have hMetzlerLinear :
      metzlerOp rC (band1SigProbStep M_dir n k c) σ - band1SigProbStep M_dir n k c σ =
      ∑ d : PaperBand1DirIdx R0,
        (if σ d then
            rC d * band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d.1 (c.band1Band d) -
            rC d * band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d.1 (c.band1Band d)
         else
            -rC d * band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d.1 (c.band1Band d)) *
        ∏ d' ∈ Finset.univ.erase d, a d' := by
    unfold metzlerOp
    have hSub : (1 - ∑ d : PaperBand1DirIdx R0, rC d) * band1SigProbStep M_dir n k c σ +
        (∑ d : PaperBand1DirIdx R0,
          if σ d = true then rC d * band1SigProbStep M_dir n k c (Function.update σ d false) else 0) -
        band1SigProbStep M_dir n k c σ =
        ∑ d : PaperBand1DirIdx R0,
          ((if σ d = true then rC d * band1SigProbStep M_dir n k c (Function.update σ d false) else 0) -
           rC d * band1SigProbStep M_dir n k c σ) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    rw [hSub]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hProdCur : band1SigProbStep M_dir n k c σ = a d * ∏ d' ∈ Finset.univ.erase d, a d' := by
      rw [hCurEq, ← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ d)]
    have hProdUpd : band1SigProbStep M_dir n k c (Function.update σ d false) =
        band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          (certStageOfStep n) M_dir n k d.1 (c.band1Band d) *
        ∏ d' ∈ Finset.univ.erase d, a d' := by
      unfold band1SigProbStep band1SigProbStepGen
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d)]
      apply congrArg₂ HMul.hMul
      · simp
      · refine Finset.prod_congr rfl fun d' hd' => ?_
        have hne : d' ≠ d := Finset.ne_of_mem_erase hd'
        simp only [Function.update_of_ne hne, a]
    cases hσ : σ d
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub]
      rw [hProdCur]; dsimp only [a]; simp only [hσ, Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [↓reduceIte]
      rw [hProdUpd, hProdCur]; dsimp only [a]; simp only [hσ, ↓reduceIte]; ring
  -- Bound the first-order residual and second-order Taylor term:
  have hQuadBd : (∑ d : PaperBand1DirIdx R0, |δ d| * ∑ d' ∈ Finset.univ.erase d, |δ d'|) ≤
      (D_card * stepB) ^ 2 := by
    have hStepNN : 0 ≤ stepB := by dsimp only [stepB, e1]; positivity
    calc (∑ d : PaperBand1DirIdx R0, |δ d| * ∑ d' ∈ Finset.univ.erase d, |δ d'|)
        ≤ ∑ d : PaperBand1DirIdx R0, stepB * ∑ _d' : PaperBand1DirIdx R0, stepB := by
            refine Finset.sum_le_sum fun d _ => mul_le_mul (hDir d).2.2.2 ?_
              (Finset.sum_nonneg fun _ _ => abs_nonneg _) hStepNN
            calc (∑ d' ∈ Finset.univ.erase d, |δ d'|)
                ≤ ∑ d' : PaperBand1DirIdx R0, |δ d'| :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                    (fun _ _ _ => abs_nonneg _)
              _ ≤ ∑ _d' : PaperBand1DirIdx R0, stepB :=
                  Finset.sum_le_sum fun d' _ => (hDir d').2.2.2
      _ = (D_card * stepB) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D_card]; ring
  have hLinErrBd :
      |(∑ d : PaperBand1DirIdx R0, δ d * ∏ d' ∈ Finset.univ.erase d, a d') -
       (metzlerOp rC (band1SigProbStep M_dir n k c) σ - band1SigProbStep M_dir n k c σ)| ≤
      D_card * e1 := by
    rw [hMetzlerLinear, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ d : PaperBand1DirIdx R0,
              |δ d * (∏ d' ∈ Finset.univ.erase d, a d') -
                (if σ d then
                    rC d * band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      (certStageOfStep n) M_dir n k d.1 (c.band1Band d) -
                    rC d * band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      (certStageOfStep n) M_dir n k d.1 (c.band1Band d)
                 else
                    -rC d * band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      (certStageOfStep n) M_dir n k d.1 (c.band1Band d)) *
                ∏ d' ∈ Finset.univ.erase d, a d'| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d : PaperBand1DirIdx R0, e1 := by
            refine Finset.sum_le_sum fun d _ => ?_
            rw [← sub_mul, abs_mul]
            have hPLe : |∏ d' ∈ Finset.univ.erase d, a d'| ≤ 1 := by
              rw [Finset.abs_prod]
              exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun d' _ => (hDir d').1)
            have hE := (hDir d).2.2.1
            have he1NN : 0 ≤ e1 := by dsimp only [e1]; positivity
            calc _ ≤ e1 * 1 := mul_le_mul hE hPLe (abs_nonneg _) he1NN
              _ = e1 := mul_one e1
      _ = D_card * e1 := by simp [D_card]
  have hSplitEq :
      band1SigProbStep M_dir n (k + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n k c) σ =
      ((∏ d : PaperBand1DirIdx R0, (a d + δ d)) - (∏ d : PaperBand1DirIdx R0, a d) -
        ∑ d : PaperBand1DirIdx R0, δ d * ∏ d' ∈ Finset.univ.erase d, a d') +
      ((∑ d : PaperBand1DirIdx R0, δ d * ∏ d' ∈ Finset.univ.erase d, a d') -
       (metzlerOp rC (band1SigProbStep M_dir n k c) σ - band1SigProbStep M_dir n k c σ)) := by
    rw [hNextEq, hCurEq]; ring
  rw [hSplitEq]
  exact le_trans (abs_add_le _ _) (by linarith)

/-! ### 5. Concrete Normalized `2^D`-State Doob Martingale Freedman Concentration & `I_glo` Tail -/

/-- Exact normalized `2^D`-state open count `Ṽ_k^{(σ)}(A) = |V_k^{(σ)} ∩ A| / qSl(k, c)`. -/
noncomputable def normStateOpenCount {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (σ : Band1StateSig R0) (k : ℕ)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  if h : k ≤ N then
    ((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le h⟩) A σ).card : ℝ) /
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
  else 0

/-- Exact Doob martingale of `normStateOpenCount`:
    `M_k = (Ṽ_k - Ṽ_0) - ∑_{j < k} 𝔼[Ṽ_{j+1} - Ṽ_j | ℱ_j]`. -/
noncomputable def normStateDoobMartingale {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (σ : Band1StateSig R0) (k : ℕ)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  let X := normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ
  (X k ω - X 0 ω) - ∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => X (j + 1) ω' - X j ω') ω

lemma normStateOpenCount_isMeasurable {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (σ : Band1StateSig R0) {k : ℕ} (hk : k ≤ N) :
    IsMeasurable (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) k
      (normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ k) := by
  intro ω₁ ω₂ hHist
  unfold normStateOpenCount
  rw [dif_pos hk, dif_pos hk]
  have hAtK : ω₁ ⟨k, Nat.lt_succ_of_le hk⟩ = ω₂ ⟨k, Nat.lt_succ_of_le hk⟩ := by
    have hMin : min k N = k := min_eq_left hk
    have hFun := congrFun hHist ⟨k, by rw [hMin]; omega⟩
    simpa [pathFiltration, pathPrefix] using hFun
  rw [hAtK]

lemma normStateDoobMartingale_zero {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (σ : Band1StateSig R0) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :
    normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ 0 ω = 0 := by
  unfold normStateDoobMartingale; simp

lemma normStateDoobMartingale_step {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (σ : Band1StateSig R0) (j : ℕ)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let X := normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ
    normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω -
    normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω =
      (X (j + 1) ω - X j ω) - μ.condExp ℱ j (fun ω' => X (j + 1) ω' - X j ω') ω := by
  unfold normStateDoobMartingale
  dsimp only
  rw [Finset.sum_range_succ]
  ring

lemma normStateDoobMartingale_isMeasurable {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (σ : Band1StateSig R0) {k : ℕ} (hk : k ≤ N) :
    IsMeasurable (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) k
      (normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ k) := by
  intro ω₁ ω₂ hHist
  have hX_k := normStateOpenCount_isMeasurable (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ hk ω₁ ω₂ hHist
  have hX_0 := isMeasurable_mono (Nat.zero_le k)
    (normStateOpenCount_isMeasurable (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (Nat.zero_le N))
    ω₁ ω₂ hHist
  unfold normStateDoobMartingale
  dsimp only
  rw [hX_k, hX_0]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjLe : j ≤ k := le_of_lt (Finset.mem_range.mp hj)
  exact isMeasurable_mono hjLe (FinProbSpace.condExp_isMeasurable _ _ j _) ω₁ ω₂ hHist

lemma normStateDoobMartingale_condExp_zero {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (σ : Band1StateSig R0) (j : ℕ)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    μ.condExp ℱ j (fun ω' =>
      normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' -
      normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω') ω = 0 := by
  intro spec μ ℱ
  set X := normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ
  have hStep : (fun ω' =>
      normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' -
      normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω') =
      (fun ω' => (X (j + 1) ω' - X j ω') +
        (-1 : ℝ) * μ.condExp ℱ j (fun ω'' => X (j + 1) ω'' - X j ω'') ω') := by
    funext ω'
    rw [normStateDoobMartingale_step hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω']
    ring
  rw [hStep, μ.condExp_add ℱ j, μ.condExp_const_mul ℱ j]
  have hIdem : μ.condExp ℱ j (fun ω' => μ.condExp ℱ j (fun ω'' => X (j + 1) ω'' - X j ω'') ω') ω =
      μ.condExp ℱ j (fun ω'' => X (j + 1) ω'' - X j ω'') ω := by
    have hMeas := μ.condExp_isMeasurable ℱ j (fun ω'' => X (j + 1) ω'' - X j ω'')
    have hEq := μ.condExp_mul_of_measurable ℱ j hMeas (fun _ => (1 : ℝ)) ω
    have hOne : μ.condExp ℱ j (fun _ => (1 : ℝ)) ω = if μ.fiberProb ℱ j ω = 0 then 0 else 1 := by
      unfold FinProbSpace.condExp
      split_ifs with hZ
      · rfl
      · have hNum : (∑ ω' : _, if ℱ.hist j ω' = ℱ.hist j ω then μ.prob ω' * 1 else 0) =
            μ.fiberProb ℱ j ω := by
          unfold FinProbSpace.fiberProb
          refine Finset.sum_congr rfl fun _ _ => by simp
        rw [hNum, div_self hZ]
    have hLhs : (fun ω' => μ.condExp ℱ j (fun ω'' => X (j + 1) ω'' - X j ω'') ω' * 1) =
        (fun ω' => μ.condExp ℱ j (fun ω'' => X (j + 1) ω'' - X j ω'') ω') := by
      funext ω'; ring
    rw [hLhs, hOne] at hEq
    by_cases hZ : μ.fiberProb ℱ j ω = 0
    · rw [if_pos hZ, mul_zero] at hEq
      have hCE0 : μ.condExp ℱ j (fun ω'' => X (j + 1) ω'' - X j ω'') ω = 0 := by
        unfold FinProbSpace.condExp; rw [if_pos hZ]
      rw [hEq, hCE0]
    · rw [if_neg hZ, mul_one] at hEq; exact hEq
  rw [hIdem]; ring

/-- **CONCRETE TWO-SIDED `2^D`-STATE DOOB MARTINGALE FREEDMAN TAIL ON `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`**:
    Controls `|normStateDoobMartingale r σ k ω| ≤ a` simultaneously across ALL `(r : ι, σ : Band1StateSig R0)`
    and ALL `k ≤ min N (prefixStop rStop ω)` with failure probability `≤ 2 * |ι| * 2^D * exp(-R_F)`! -/
theorem concretePaperSpecFull_stateDoob_twoSided_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι : Type*} [Fintype ι]
    (cellOf : ι → PaperRefinedCell R0) (subOf : ι → Finset (Fin n × Fin n))
    {M_step V_max lam R_F : ℝ}
    (hMpos : 0 < M_step) (hVpos : 0 < V_max) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (V_max + M_step * lam / 3)) ≤ lam ^ 2)
    (hCapGood : ∀ (r : ι) (σ : Band1StateSig R0), ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      |normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf r) (subOf r) σ (j + 1) ω -
       normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf r) (subOf r) σ j ω| ≤ M_step)
    (hQuadGood : ∀ (r : ι) (σ : Band1StateSig R0), ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
            (initFullState n (PaperBand1LineIdx n R0)) N).condExp
            (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) j
            (fun ω' =>
              (normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf r) (subOf r) σ (j + 1) ω' -
               normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf r) (subOf r) σ j ω') ^ 2) ω
        else 0) ≤ V_max) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let I := prefixStop rStop
    μ.probOf (fun ω => ∃ r : ι, ∃ σ : Band1StateSig R0, ∃ k ≤ N, k ≤ I ω ∧
        lam ≤ |normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf r) (subOf r) σ k ω|) ≤
      2 * (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) := by
  intro spec μ I
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  let M : (ι × Band1StateSig R0) → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun p k ω => normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf p.1) (subOf p.1) p.2 k ω
  let Mneg : (ι × Band1StateSig R0) → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun p k ω => -M p k ω
  have hIAdapt : ∀ k < N, IsMeasurable ℱ k (fun ω => decide (k < I ω)) := fun k hk ω₁ ω₂ hEq => by
    have hLe : decide (I ω₁ ≤ k) = decide (I ω₂ ≤ k) :=
      prefixStop_le_isMeasurable hk.le rStop ω₁ ω₂ hEq
    have hIff : I ω₁ ≤ k ↔ I ω₂ ≤ k := decide_eq_decide.mp hLe
    exact decide_eq_decide.mpr (by omega)
  have hPosTail : μ.probOf (fun ω => ∃ p : ι × Band1StateSig R0, ∃ k ≤ N, k ≤ I ω ∧ lam ≤ M p k ω) ≤
      (Fintype.card (ι × Band1StateSig R0) : ℝ) * Real.exp (-R_F) :=
    stopped_freedman_firstFailure_bound μ ℱ N I hIAdapt M
      (fun p ω => normStateDoobMartingale_zero hn R0 M_dir RB2 C0 uMax eta1 (cellOf p.1) (subOf p.1) p.2 ω)
      (fun p k hk => normStateDoobMartingale_isMeasurable hn R0 M_dir RB2 C0 uMax eta1 (cellOf p.1) (subOf p.1) p.2 hk)
      hMpos hVpos hLamPos hRatio
      (fun p j _ ω _ => (normStateDoobMartingale_condExp_zero hn R0 M_dir RB2 C0 uMax eta1
        (cellOf p.1) (subOf p.1) p.2 j ω).le)
      (fun p j hj ω hG => le_trans (le_abs_self _) (hCapGood p.1 p.2 j hj ω hG))
      (fun p k hk ω hkI => hQuadGood p.1 p.2 k hk ω hkI)
  have hNegTail : μ.probOf (fun ω => ∃ p : ι × Band1StateSig R0, ∃ k ≤ N, k ≤ I ω ∧ lam ≤ Mneg p k ω) ≤
      (Fintype.card (ι × Band1StateSig R0) : ℝ) * Real.exp (-R_F) :=
    stopped_freedman_firstFailure_bound μ ℱ N I hIAdapt Mneg
      (fun p ω => by dsimp only [Mneg, M]; rw [normStateDoobMartingale_zero]; ring)
      (fun p k hk ω₁ ω₂ hH => by
        dsimp only [Mneg, M]
        rw [normStateDoobMartingale_isMeasurable hn R0 M_dir RB2 C0 uMax eta1 (cellOf p.1) (subOf p.1) p.2 hk ω₁ ω₂ hH])
      hMpos hVpos hLamPos hRatio
      (fun p j _ ω _ => by
        have hEq : (fun ω' => Mneg p (j + 1) ω' - Mneg p j ω') =
            (fun ω' => (-1 : ℝ) * (M p (j + 1) ω' - M p j ω')) := by
          funext ω'; dsimp only [Mneg]; ring
        rw [hEq, μ.condExp_const_mul ℱ j,
            normStateDoobMartingale_condExp_zero hn R0 M_dir RB2 C0 uMax eta1 (cellOf p.1) (subOf p.1) p.2 j ω]
        norm_num)
      (fun p j hj ω hG => by
        have hEq : Mneg p (j + 1) ω - Mneg p j ω = -(M p (j + 1) ω - M p j ω) := by
          dsimp only [Mneg]; ring
        rw [hEq]
        exact le_trans (neg_le_abs _) (hCapGood p.1 p.2 j hj ω hG))
      (fun p k hk ω hkI => by
        have hSq : ∀ j, (fun ω' => (Mneg p (j + 1) ω' - Mneg p j ω') ^ 2) =
            (fun ω' => (M p (j + 1) ω' - M p j ω') ^ 2) := fun j => by
          funext ω'; dsimp only [Mneg]; ring
        simp_rw [hSq]
        exact hQuadGood p.1 p.2 k hk ω hkI)
  have hUnion : μ.probOf (fun ω => ∃ r : ι, ∃ σ : Band1StateSig R0, ∃ k ≤ N, k ≤ I ω ∧
        lam ≤ |M (r, σ) k ω|) ≤
      μ.probOf (fun ω => ∃ p : ι × Band1StateSig R0, ∃ k ≤ N, k ≤ I ω ∧ lam ≤ M p k ω) +
      μ.probOf (fun ω => ∃ p : ι × Band1StateSig R0, ∃ k ≤ N, k ≤ I ω ∧ lam ≤ Mneg p k ω) := by
    refine le_trans (μ.probOf_mono ?_) (μ.probOf_or_le _ _)
    rintro ω ⟨r, σ, k, hkN, hkI, hAbs⟩
    rw [le_abs] at hAbs
    rcases hAbs with hP | hN
    · exact Or.inl ⟨(r, σ), k, hkN, hkI, hP⟩
    · exact Or.inr ⟨(r, σ), k, hkN, hkI, hN⟩
  have hCardProd : (Fintype.card (ι × Band1StateSig R0) : ℝ) =
      (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
  rw [hCardProd] at hPosTail hNegTail
  linarith

/-- **CONCRETE GLOBAL OPEN-SITE & `2^D`-STATE TRACKING TAIL (`concretePaperSpecFull_globalOpen_tracking_tail`)**:
    Combines `concretePaperSpecFull_stateDoob_twoSided_tail` with `metzler_2D_doob_l1_bound` directly on
    `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` to simultaneously bound BOTH:
    1. All `2^D`-state counts `∑_σ | |V_k^{(σ)}(c)| - concreteStateQRef k c σ |`, AND
    2. Total refined-cell open counts `| |V_k(c)| - concreteQRef k c |`,
    with ZERO exponential Gronwall blowup! -/
theorem concretePaperSpecFull_globalOpen_tracking_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι : Type*} [Fintype ι]
    (cellOf : ι → PaperRefinedCell R0)
    {M_step V_max lam R_F R_tot E_drift : ℝ}
    (hMpos : 0 < M_step) (hVpos : 0 < V_max) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (V_max + M_step * lam / 3)) ≤ lam ^ 2)
    (hRateSum : ∀ r : ι, ∀ j < N,
      ∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n j d.1 ((cellOf r).band1Band d) ≤ 1)
    (hRateTot : ∀ r : ι,
      ∑ j ∈ Finset.range N, ∑ d : PaperBand1DirIdx R0,
        band1BlockTargetRate M_dir n j d.1 ((cellOf r).band1Band d) ≤ R_tot)
    (hCapGood : ∀ (r : ι) (σ : Band1StateSig R0), ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      |normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf r)
          (paperRefinedCellPts hn R0 M_dir (cellOf r)) σ (j + 1) ω -
       normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf r)
          (paperRefinedCellPts hn R0 M_dir (cellOf r)) σ j ω| ≤ M_step)
    (hQuadGood : ∀ (r : ι) (σ : Band1StateSig R0), ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
            (initFullState n (PaperBand1LineIdx n R0)) N).condExp
            (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) j
            (fun ω' =>
              (normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf r)
                  (paperRefinedCellPts hn R0 M_dir (cellOf r)) σ (j + 1) ω' -
               normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf r)
                  (paperRefinedCellPts hn R0 M_dir (cellOf r)) σ j ω') ^ 2) ω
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
    let M_max : ℝ := (Fintype.card (Band1StateSig R0) : ℝ) * lam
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
      2 * (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) := by
  intro spec μ I M_max B_tot
  have hTail := concretePaperSpecFull_stateDoob_twoSided_tail hn R0 M_dir RB2 C0 uMax eta1
    rStop cellOf (fun r => paperRefinedCellPts hn R0 M_dir (cellOf r))
    hMpos hVpos hLamPos hRatio hCapGood hQuadGood
  -- Use `probOf_mono` on positive-probability paths (where `ω 0 = initFullState` so `e 0 = 0`!):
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
  set A := paperRefinedCellPts hn R0 M_dir c
  -- Show `ω 0 = initFullState` from `0 < μ.prob ω`, hence `e 0 σ = 0`!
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
  have hMBd : ∀ j ≤ k, (∑ σ : Band1StateSig R0, |M_m j σ|) ≤ M_max := fun j hjk => by
    calc (∑ σ : Band1StateSig R0, |M_m j σ|)
        ≤ ∑ _σ : Band1StateSig R0, lam :=
          Finset.sum_le_sum fun σ _ => le_of_lt (hAllSmall r σ j (le_trans hjk hkN) (le_trans hjk hkI))
      _ = M_max := by simp [M_max]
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
  have hL1 := metzler_2D_doob_l1_bound rFn e M_m δFn (by dsimp only [M_max]; positivity) he0 hM0 k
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
  have hMmaxNN : 0 ≤ M_max := by dsimp only [M_max]; positivity
  have hE_le : (∑ σ : Band1StateSig R0, |e k σ|) ≤ B_tot := by
    dsimp only [B_tot]; nlinarith
  set qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
  have hQSlPos : 0 < qSl := Real.exp_pos _
  have hScaleEq : (∑ σ : Band1StateSig R0,
      |((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩) A σ).card : ℝ) -
        concreteStateQRef hn R0 M_dir RB2 C0 uMax eta1 k c σ|) =
      qSl * (∑ σ : Band1StateSig R0, |e k σ|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only [e]
    unfold normStateOpenCount concreteStateQRef concreteStateQRefGen band1SigProbStep
    rw [dif_pos hkN, ← abs_of_pos hQSlPos, ← abs_mul]
    apply congrArg abs
    have hA : paperRefinedCellPts hn R0 M_dir c = A := rfl
    rw [hA]
    change _ - _ * qSl = qSl * (_ / qSl - _)
    field_simp [hQSlPos.ne']
  have hStateLe : (∑ σ : Band1StateSig R0,
      |((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩) A σ).card : ℝ) -
        concreteStateQRef hn R0 M_dir RB2 C0 uMax eta1 k c σ|) ≤ qSl * B_tot := by
    rw [hScaleEq]
    exact mul_le_mul_of_nonneg_left hE_le hQSlPos.le
  have hTotalLe : |(((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ A).card : ℝ) -
        concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c| ≤ qSl * B_tot := by
    rw [← sum_stateLabeledOpenSet_card, ← sum_concreteStateQRef_eq_concreteQRef, ← Finset.sum_sub_distrib]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) hStateLe
  rcases hBad with hBad1 | hBad2
  · exact not_lt_of_ge hStateLe hBad1
  · exact not_lt_of_ge hTotalLe hBad2

/-- **DETERMINISTIC REDUNDANCY OF `ruleGloOpenLower concreteEmptyThresh`, `ruleGloBand1Slack`, AND
    `ruleGloTargetLeOne` UNDER OPEN-SITE + BAND-1 LINE TRACKING**:
    Whenever a stopping rule `rTrack` enforces `(1 - ε_glo) * concreteQRef k c ≤ |V_k(c)|`
    (with `(1 - ε_glo) * concreteQRef k c ≥ 1/2`), Band-1 line open tracking (with slack absorption),
    and `concreteTargetRate k l < 1` (proved unconditionally from `hDirCap`!), then NEITHER
    `ruleGloOpenLower concreteEmptyThresh`, NOR `ruleGloBand1Slack`, NOR `ruleGloTargetLeOne` can
    EVER trigger before `rTrack`! -/
theorem prefixStop_glo_core_rules_redundant_of_tracking
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rTrack : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    (hTrackImpliesNoEmpty : ∀ (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      ¬ rTrack k pref → ¬ ruleGloOpenLower (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
        concreteEmptyThresh k pref)
    (hTrackImpliesSlack : ∀ (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      ¬ rTrack k pref → ¬ ruleGloBand1Slack (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k pref)
    (hTrackImpliesTarget : ∀ (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      ¬ rTrack k pref → ¬ ruleGloTargetLeOne (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k pref)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    prefixStop
      (orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
        (orFailureRule (ruleGloBand1Slack spec)
          (orFailureRule (ruleGloTargetLeOne spec) rTrack))) ω =
      prefixStop rTrack ω := by
  intro spec
  have hRuleEq : ∀ (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
        (orFailureRule (ruleGloBand1Slack spec)
          (orFailureRule (ruleGloTargetLeOne spec) rTrack)) k pref ↔
      rTrack k pref := by
    intro k pref
    unfold orFailureRule
    constructor
    · rintro (hE | hS | hT | hR)
      · by_contra hNR; exact hTrackImpliesNoEmpty k pref hNR hE
      · by_contra hNR; exact hTrackImpliesSlack k pref hNR hS
      · by_contra hNR; exact hTrackImpliesTarget k pref hNR hT
      · exact hR
    · intro hR; exact Or.inr (Or.inr (Or.inr hR))
  have hLe : ∀ m : ℕ,
      prefixStop (orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
        (orFailureRule (ruleGloBand1Slack spec)
          (orFailureRule (ruleGloTargetLeOne spec) rTrack))) ω ≤ m ↔
      prefixStop rTrack ω ≤ m := by
    intro m
    by_cases hm : m ≤ N
    · let mf : Fin (N + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
      rw [show m = mf.1 from rfl]
      unfold prefixStop
      rw [firstFailure_le_iff, firstFailure_le_iff]
      exact exists_congr fun j => and_congr_right fun _ => hRuleEq j (pathPrefix ω j)
    · have hB : ∀ r : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N,
          prefixStop r ω ≤ N + 1 := fun r => by
        unfold prefixStop firstFailure; dsimp only
        split_ifs with h
        · exact Nat.le_of_lt (Finset.min' _ h).2
        · exact le_rfl
      have hm1 : N + 1 ≤ m := by omega
      exact ⟨fun _ => le_trans (hB _) hm1, fun _ => le_trans (hB _) hm1⟩
  exact le_antisymm ((hLe _).mpr le_rfl) ((hLe _).mp le_rfl)

end NoThreeInLine.Closure

