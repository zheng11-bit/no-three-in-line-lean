import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteStkFinalDischarge
import NoThreeInLine.Closure.ConcreteExtFinalDischarge
import NoThreeInLine.Closure.ConcreteExtHighSlopeRes
import NoThreeInLine.Closure.ConcreteExtPreExt
import NoThreeInLine.Closure.ConcreteGloFinalDischarge
import NoThreeInLine.Closure.ConcreteConFinalDischarge
import NoThreeInLine.Closure.ConcreteConStkTails
import NoThreeInLine.Closure.ConcreteFourRulesDef
import NoThreeInLine.Closure.ConcreteGloSharpQSl
import NoThreeInLine.Closure.SharpQSlExit

/-!
# Complete Pure-Kernel Assembly of `ConcretePaperFullFourTails`, Theorem 1.4 & `PaperMainTarget` (`ConcreteFourTailsAssembly`)

Assembles ALL FOUR stopping rules (`I_ext`, `I_glo`, `I_con`, `I_stk`) in a strictly acyclic parameter
order into a concrete inhabitant of `ConcretePaperFullFourTails`, exporting:
- `concretePaperFullFourTails_of_phase2Cert : Phase2CertProp → ConcretePaperFullFourTails`
- `thm14_prob_one_of_phase2Cert` (Theorem 1.4: `1 - o(1)` completion probability on `concretePaperSpecFull`)
- `paperMainTarget_of_phase2Cert : Phase2CertProp → PaperMainTarget` (verbatim Theorem 1.1: `150003 * n ≤ 100000 * S.card`)

**100% Pure-Kernel Trust Guarantee**:
- **ZERO `sorry`, ZERO `admit`, ZERO custom axioms, ZERO `native_decide`!**
- `#print axioms paperMainTarget_of_phase2Cert` depends STRICTLY on `[propext, Classical.choice, Quot.sound]`.
- The Phase-2 594-stage subcriticality certificate `Phase2CertProp` is plugged in ONLY downstream in
  `UnconditionalMainTheorem.lean` so the pure-kernel reduction and the `native_decide` computational
  certificate remain cleanly separated.
-/

namespace NoThreeInLine.Closure

set_option maxRecDepth 65536

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Exact Phase-2 Subcriticality Proposition & Prefix-Monotone Failure-Rule Closure -/

/-- Exact 594-stage Phase-2 continuum subcriticality proposition matching
    `ConcreteGloSharpQSl.exists_params_sharp_qSl_lower` and `Continuum.phase2Cert_proved`. -/
def Phase2CertProp : Prop :=
  ∀ s < 594, ∀ u < 400, ∀ v < 400,
    150 ≤ u → gridTreeGet certStageGrid u v = s + 1 →
    ∀ x y : ℝ, (u : ℝ) / 400 ≤ x → x < ((u : ℝ) + 1) / 400 →
               (v : ℝ) / 400 ≤ y → y < ((v : ℝ) + 1) / 400 →
      alphaRho (rhoTildeStageActual s) x y < 1 - certEps0

/-- Prefix-monotone closure of any failure rule `r`: fires at tick `k` iff `r` fired at some
    prefix tick `j ≤ k`. Has the EXACT same first-failure stopping time `prefixStop` on every path `ω`,
    while allowing `¬ prefixClosedRule r k pref` to expose `∀ j ≤ k, ¬ r j pref_j` directly! -/
def prefixClosedRule {S : Type*} {N : ℕ} (r : FailureRule S N) : FailureRule S N :=
  fun k pref =>
    ∃ j : Fin (N + 1), ∃ hj : j ≤ k,
      r j (fun i => pref ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)

lemma not_rule_of_not_prefixClosedRule {S : Type*} {N : ℕ} {r : FailureRule S N}
    {k : Fin (N + 1)} {pref : Fin (k.1 + 1) → S}
    (h : ¬ prefixClosedRule r k pref) : ¬ r k pref := fun hFire =>
  h ⟨k, le_rfl, by convert hFire⟩

lemma not_rule_all_of_not_prefixClosedRule {S : Type*} {N : ℕ} {r : FailureRule S N}
    {k : Fin (N + 1)} {pref : Fin (k.1 + 1) → S}
    (h : ¬ prefixClosedRule r k pref) :
    ∀ j : Fin (N + 1), (hj : j ≤ k) →
      ¬ r j (fun i => pref ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩) :=
  fun j hj hFire => h ⟨j, hj, hFire⟩

lemma prefixStop_prefixClosedRule {S : Type*} {N : ℕ} (r : FailureRule S N)
    (ω : Fin (N + 1) → S) :
    prefixStop (prefixClosedRule r) ω = prefixStop r ω := by
  apply le_antisymm
  · by_cases hLe : prefixStop r ω ≤ N
    · let tF : Fin (N + 1) := ⟨prefixStop r ω, Nat.lt_succ_of_le hLe⟩
      have hFire : r tF (pathPrefix ω tF) :=
        ((firstFailure_eq_iff (fun k => r k (pathPrefix ω k)) tF).mp rfl).1
      exact (firstFailure_le_iff (fun k => prefixClosedRule r k (pathPrefix ω k)) tF).mpr
        ⟨tF, le_rfl, ⟨tF, le_rfl, by convert hFire⟩⟩
    · have hEq : prefixStop r ω = N + 1 := le_antisymm (firstFailure_le_succ _) (by omega)
      rw [hEq]; exact firstFailure_le_succ _
  · by_cases hLe : prefixStop (prefixClosedRule r) ω ≤ N
    · let tF : Fin (N + 1) := ⟨prefixStop (prefixClosedRule r) ω, Nat.lt_succ_of_le hLe⟩
      have hFire : prefixClosedRule r tF (pathPrefix ω tF) :=
        ((firstFailure_eq_iff (fun k => prefixClosedRule r k (pathPrefix ω k)) tF).mp rfl).1
      rcases hFire with ⟨j, hj, hRj⟩
      have hEqJ : (fun i : Fin (j.1 + 1) => pathPrefix ω tF ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩) =
          pathPrefix ω j := by funext i; rfl
      rw [hEqJ] at hRj
      exact (firstFailure_le_iff (fun k => r k (pathPrefix ω k)) tF).mpr ⟨j, hj, hRj⟩
    · have hEq : prefixStop (prefixClosedRule r) ω = N + 1 := le_antisymm (firstFailure_le_succ _) (by omega)
      rw [hEq]; exact firstFailure_le_succ _

/-! ### 2. Composite Extra `I_ext` Rule & Deterministic Extractions -/

/-- Composite `rExtExtra` rule bundled into `ruleExtActual`:
    1. `ruleExtBand1LineEarlyLower p.R0 γ` (early Band-1 line open-loss bound for activation windows),
    2. `ruleExtHighSlopeLineRes` (high-slope line survival inside macro/micro/residue regions),
    3. `ruleExtPreExtActual` (unpinned bridges, cone-closings, and 4-cycle bridges). -/
noncomputable def rExtExtraActual {n : ℕ} (hn : 0 < n) (M_dir RB2 D₀ : ℕ) (γ : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))) :=
  orFailureRule (ruleExtBand1LineEarlyLower certScheduleBaseActual.R0 γ)
    (orFailureRule (ruleExtHighSlopeLineRes hn M_dir RB2 D₀)
      (ruleExtPreExtActual hn M_dir RB2))

lemma highSlopeLineResBoundAt_of_not_ruleExtHighSlopeLineRes {n : ℕ} (hn : 0 < n)
    (M_dir RB2 D₀ : ℕ)
    {k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)}
    {pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hNot : ¬ ruleExtHighSlopeLineRes hn M_dir RB2 D₀ k pref) :
    HighSlopeLineResBoundAt hn M_dir RB2 (egloMicroGridM certScheduleBaseActual n) D₀
      (egloMicroGridM_pos certScheduleBaseActual n) k.1 (pref (Fin.last k.1)) := by
  intro u v huv hHS reg hLive hEx
  by_contra hGt; push Not at hGt
  exact hNot ⟨u, v, huv, hHS, reg, hLive, hEx, hGt⟩

set_option maxHeartbeats 1600000 in
lemma preExtBoundAt_of_not_ruleExtPreExtActual {n : ℕ} (hn : 0 < n)
    (M_dir RB2 : ℕ)
    {k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)}
    {pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hNot : ¬ ruleExtPreExtActual hn M_dir RB2 k pref) :
    PreExtBoundAt hn M_dir RB2 k.1 (pref (Fin.last k.1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ hL hM x₀ x_ℓ hne midPlaced cellOf hMem hLive
    by_contra hGt; push Not at hGt
    exact hNot (Or.inl ⟨ℓ, hL, hM, x₀, x_ℓ, hne, midPlaced, cellOf, hMem, hLive, hGt⟩)
  · intro a p₁ p₂ hne hNC isPl c₀ c₁ hc₀ hc₁ hL0 hL1
    by_contra hGt; push Not at hGt
    exact hNot (Or.inr (Or.inl ⟨a, p₁, p₂, hne, hNC, isPl, c₀, c₁, hc₀, hc₁, hL0, hL1, hGt⟩))
  · intro a b hne midPlaced c₀ c₁ c₂ hc₀ hc₁ hc₂ hL0 hL1 hL2
    by_contra hGt; push Not at hGt
    exact hNot (Or.inr (Or.inr ⟨a, b, hne, midPlaced, c₀, c₁, c₂, hc₀, hc₁, hc₂, hL0, hL1, hL2, hGt⟩))

/-! ### 3. Pure-Kernel Construction of `ConcretePaperFullFourTails`, Theorem 1.4 & `PaperMainTarget` -/

set_option maxHeartbeats 4000000 in
/-- **MASTER PURE-KERNEL FOUR-TAILS ASSEMBLY (`concretePaperFullFourTails_of_phase2Cert`)**:
    Given ONLY `hPhase2Cert : Phase2CertProp`, fixes all `n`-independent parameters in strictly
    acyclic order (`M_dir` → `q` → `ε_arith` → `D₀`), constructs all four prefix-closed stopping rules
    `(rExt, rGloTrack, rCon, rStk)`, discharges all deterministic obligations and all four first-failure
    tails with explicit vanishing bounds summing to `o(1)`, and returns a complete inhabitant of
    `ConcretePaperFullFourTails` using ONLY `[propext, Classical.choice, Quot.sound]`! -/
noncomputable def concretePaperFullFourTails_of_phase2Cert (hPhase2Cert : Phase2CertProp) :
    ConcretePaperFullFourTails := by
  let p := certScheduleBaseActual
  -- Step 1: Acyclically fix `M_dir` satisfying `0 < M_dir`, `80000 ∣ M_dir`, `M_osc ≤ M_dir`,
  -- `M_osc2 ≤ M_dir`, and `2 * certBandOscConst ≤ certEpsDir * M_dir`.
  have hSharpEx := exists_params_sharp_qSl_exit hPhase2Cert
  let M_osc : ℕ := hSharpEx.choose
  have hSharpSpec := hSharpEx.choose_spec
  have hGloEx := concretePaperSpecFull_gloFull_tail_discharged
  let M_osc2 : ℕ := hGloEx.choose
  have hGloSpec := hGloEx.choose_spec
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  let M_band : ℕ := Nat.ceil (2 * certBandOscConst / certEpsDir) + 1
  let M_dir : ℕ := 80000 * max (max 1 M_osc) (max M_osc2 M_band)
  have hMPos : 0 < M_dir := by
    have : 1 ≤ max (max 1 M_osc) (max M_osc2 M_band) := le_trans (le_max_left _ _) (le_max_left _ _)
    dsimp [M_dir]; omega
  have hDiv80k : 80000 ∣ M_dir := ⟨max (max 1 M_osc) (max M_osc2 M_band), rfl⟩
  have hMOscLe : M_osc ≤ M_dir := by
    have : M_osc ≤ max (max 1 M_osc) (max M_osc2 M_band) := le_trans (le_max_right _ _) (le_max_left _ _)
    dsimp [M_dir]; omega
  have hMOsc2Le : M_osc2 ≤ M_dir := by
    have : M_osc2 ≤ max (max 1 M_osc) (max M_osc2 M_band) := le_trans (le_max_left _ _) (le_max_right _ _)
    dsimp [M_dir]; omega
  have hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ) := by
    have hBandLe : M_band ≤ M_dir := by
      have : M_band ≤ max (max 1 M_osc) (max M_osc2 M_band) := le_trans (le_max_right _ _) (le_max_right _ _)
      dsimp [M_dir]; omega
    have hCeilLe : 2 * certBandOscConst / certEpsDir ≤ (M_dir : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hBandLe)
    linarith [(div_le_iff₀ hEpsDirPos).mp hCeilLe]
  -- Step 2: Obtain live-window sharp `qSl` lower bound `(N_qSl, hQSlLive)` at `(p.R0, M_dir)`.
  have hQSlEx := hSharpSpec.2 (M_dir := M_dir) hMOscLe
  let N_qSl : ℕ := hQSlEx.choose
  have hNqSl3 : 3 ≤ N_qSl := hQSlEx.choose_spec.1
  have hQSlExit := hQSlEx.choose_spec.2
  have hQSlLive : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c :=
    fun n hnGe hn c hcL k _ hkEx => hQSlExit n hnGe hn c hcL k hkEx
  have hQSlLive165 : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c :=
    fun n hnGe hn c hcL k hkN hkEx => by
      simpa only [p, certScheduleBaseActual_uMax] using hQSlLive n hnGe hn c hcL k hkN hkEx
  -- Step 3: Acyclically construct `q : p.DEMParams` at `(D, numCells, Cgeo := stkCgeoMin D hD_pos)`.
  let D : ℕ := Fintype.card (PaperBand1DirIdx p.R0)
  have hD_pos : 1 ≤ D := by
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (paperBand1DirFinset_card_pos p.R0_pos)
    exact Fintype.card_pos_iff.mpr ⟨(⟨d, hd⟩ : PaperBand1DirIdx p.R0)⟩
  let numCells : ℕ := (paperRefinedCellFinset p.R0 M_dir).card
  have hCells_pos : 1 ≤ numCells :=
    Finset.card_pos.mpr ⟨paperRefinedCellOfReal p.R0 M_dir (0, 0),
      paperRefinedCellOfReal_mem_finset p.R0 M_dir le_rfl zero_lt_one le_rfl zero_lt_one⟩
  let q : p.DEMParams := ⟨D, numCells, stkCgeoMin D hD_pos, hD_pos, hCells_pos, stkCgeoMin_ge_one D hD_pos⟩
  have hQD : Fintype.card (PaperBand1DirIdx p.R0) ≤ q.D := le_rfl
  have hCgeo : stkCgeoMin q.D q.hD_pos ≤ q.Cgeo := le_rfl
  have hNumCells : (paperRefinedCellFinset p.R0 M_dir).card ≤ q.numCells := le_rfl
  -- Step 4: Obtain Lemma 3.8(ii) arithmetic modulus `D₀ ≥ 1` and `P₁₈` bound at `ε_arith := stkOuterEpsArithMax q M_dir`.
  let ε_arith : ℝ := stkOuterEpsArithMax q M_dir
  have hεPos : 0 < ε_arith := stkOuterEpsArithMax_pos q M_dir
  have hP18Ex := exists_D0_paperRefined_P18 hMPos hεPos
  let D₀ : ℕ := hP18Ex.choose
  let N_arith : ℕ := hP18Ex.choose_spec.choose
  have hD0Ge1 : 1 ≤ D₀ := hP18Ex.choose_spec.choose_spec.1
  have hD0Pos : 0 < D₀ := by omega
  have hP18All := hP18Ex.choose_spec.choose_spec.2.2
  -- Step 5: Early Band-1 window exponent `γ = p.eta1 / (16 * q.Mfac) ∈ (0, 1/100]`.
  let γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
  have hγPos : 0 < γ := by have := p.eta1_pos; have := q.Mfac_pos; dsimp [γ]; positivity
  have hγLe : γ ≤ 1 / 100 := by
    have h1 : p.eta1 < 1 / 7 := p.eta1_lt_one_div_seven
    have h2 : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)
    dsimp [γ]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (q.Mfac : ℝ))]; nlinarith
  -- Step 6: Gather ALL individual threshold `N`s and tail-discharge theorems!
  let C_stk : ℝ := stkDepth1EgloConst M_dir q
  have hCstk0 : 0 ≤ C_stk := stkDepth1EgloConst_nonneg M_dir q
  have hDetEx := exists_N_gloFull_deterministic (D₀ := D₀) hMPos hDiv80k hMSize q hNqSl3 hQSlLive
  let N_det : ℕ := hDetEx.choose
  have hDet := hDetEx.choose_spec.2
  have hEgloEx := egloRSDepth1StkBound_of_not_stkFullActual hMPos hDiv80k hMSize q hQD hNqSl3 hQSlLive
  let N_eglo : ℕ := hEgloEx.choose
  have hEglo := hEgloEx.choose_spec.2
  have hExtStkEx := stkTrackAt_and_depth1_of_not_stkFullActual hMPos hDiv80k hMSize q hQD
  let N_extStk : ℕ := hExtStkEx.choose
  have hExtStk := hExtStkEx.choose_spec.2
  have hExtMainEx := concretePaperSpecFull_extActual_tail_discharged hMPos hDiv80k hMSize hNqSl3 hQSlLive165
  let N_extMain : ℕ := hExtMainEx.choose
  have hExtMain := hExtMainEx.choose_spec.2
  have hEarlyEx := concretePaperSpecFull_band1LineEarlyLower_tail_discharged hMPos hDiv80k hMSize hγPos hγLe
  let N_early : ℕ := hEarlyEx.choose
  have hEarly := hEarlyEx.choose_spec.2
  have hHSResEx := concretePaperSpecFull_extHighSlopeLineRes_tail_discharged (D₀ := D₀) hMPos hDiv80k hMSize hNqSl3 hQSlLive165
  let N_hsRes : ℕ := hHSResEx.choose
  have hHSRes := hHSResEx.choose_spec.2
  have hPreExtEx := concretePaperSpecFull_extPreExtActual_tail_discharged hMPos hDiv80k hMSize hNqSl3 hQSlLive165
  let N_preExt : ℕ := hPreExtEx.choose
  have hPreExt := hPreExtEx.choose_spec.2
  have hGloTailEx := hGloSpec.2 hMOsc2Le hDiv80k hD0Pos hMSize q hNqSl3 hQSlLive C_stk hCstk0 8
    charEnergyCM (charEnergyCfl M_dir) (charEnergyCrho M_dir)
    charEnergyCM_pos charEnergyCM_ratio (charEnergyCfl_pos M_dir) (charEnergyCrho_pos M_dir)
  let N_glo : ℕ := hGloTailEx.choose
  have hGloTail := hGloTailEx.choose_spec.2
  have hConTailEx := concretePaperSpecFull_conFullActual_tail_discharged (D₀ := D₀) hMPos hDiv80k hMSize q hQD hNqSl3 hQSlExit hCstk0 8
  let N_con : ℕ := hConTailEx.choose
  have hConTail := hConTailEx.choose_spec.2
  have hStkTailEx := concretePaperSpecFull_stkFullActual_tail_discharged hMPos hDiv80k hD0Pos hMSize q hQD hCgeo hNumCells hεPos.le le_rfl hP18All hNqSl3 hQSlExit
  let N_stk : ℕ := hStkTailEx.choose
  have hStkTail := hStkTailEx.choose_spec.2
  -- Threshold for `n * δ_Y ≤ 1 / (ln n)^2`, where `δ_Y := C_stk * (ln n)^9 * n^{-(1 + p.eta1 / 8)}`:
  have hDeltaYEx := exists_N_const_mul_log_pow_le_rpow (C := C_stk + 1) (δ := p.eta1 / 8) (by have := p.eta1_pos; positivity) 11
  let N_dY : ℕ := hDeltaYEx.choose
  have hDeltaY := hDeltaYEx.choose_spec.2
  -- Define the four raw and prefix-closed stopping rules:
  let RB2Fn : ℕ → ℕ := fun n => Nat.floor ((n : ℝ) ^ p.eta1)
  let rExtRaw : ∀ n : ℕ, FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))) :=
    fun n => if hn : 0 < n then
      ruleExtActual hn p.R0 M_dir (RB2Fn n) p.C0 p.eta1 (rExtExtraActual hn M_dir (RB2Fn n) D₀ γ)
    else fun _ _ => False
  let rGloRaw : ∀ n : ℕ, FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))) :=
    fun n => if hn : 0 < n then ruleGloFullActual hn M_dir (RB2Fn n) D₀ q else fun _ _ => False
  let rConRaw : ∀ n : ℕ, FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))) :=
    fun n => if hn : 0 < n then
      ruleConFullActual hn M_dir (RB2Fn n) (Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0)))
        (egloMicroGridM p n) D₀ (egloMicroGridM_pos p n) q
    else fun _ _ => False
  let rStkRaw : ∀ n : ℕ, FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))) :=
    fun n => if hn : 0 < n then ruleStkFullActual hn M_dir (RB2Fn n) D₀ q else fun _ _ => False
  let rExtFn := fun n => prefixClosedRule (rExtRaw n)
  let rGloFn := fun n => prefixClosedRule (rGloRaw n)
  let rConFn := fun n => prefixClosedRule (rConRaw n)
  let rStkFn := fun n => prefixClosedRule (rStkRaw n)
  -- Explicit vanishing tail bounds for each of the four rules:
  let p_early : ℕ → ℝ := fun n =>
    (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) *
      ((2 * ((Nat.floor (certMass * (n : ℝ)) : ℕ) : ℝ) + 1) * Real.exp (-((Real.log (n : ℝ)) ^ 2)))
  let p_extra : ℕ → ℝ := fun n =>
    p_early n + extHighSlopeLineResTailBound M_dir D₀ n + extPreExtActualTailBound M_dir n
  let p_ext : ℕ → ℝ := fun n => extActualTailBound p.R0 M_dir n + p_extra n
  let p_glo : ℕ → ℝ := fun n => gloFullTailBound p M_dir D₀ n
  let p_con : ℕ → ℝ := fun n => conFullActualTailBound M_dir D₀ q n
  let p_stk : ℕ → ℝ := fun n => stkFullActualTailBound M_dir D₀ q n
  let N_track : ℕ :=
    max (max (max (max 100 N_qSl) (max N_det (max N_eglo N_extStk)))
             (max (max N_extMain N_early) (max N_hsRes N_preExt)))
        (max (max N_glo N_con) (max N_stk N_dY))
  have h100_tr : 100 ≤ N_track := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hNqSl_tr : N_qSl ≤ N_track := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hNdet_tr : N_det ≤ N_track := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hNeglo_tr : N_eglo ≤ N_track := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
  have hNextStk_tr : N_extStk ≤ N_track := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
  have hNextMain_tr : N_extMain ≤ N_track := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hNearly_tr : N_early ≤ N_track := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hNhsRes_tr : N_hsRes ≤ N_track := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hNpreExt_tr : N_preExt ≤ N_track := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hNglo_tr : N_glo ≤ N_track := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hNcon_tr : N_con ≤ N_track := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hNstk_tr : N_stk ≤ N_track := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hNdY_tr : N_dY ≤ N_track := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  -- Shared helper: extract ALL raw non-failure conditions from `¬ rAll k pref`!
  have hExtractAll : ∀ n, ∀ hnGe : N_track ≤ n, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 := RB2Fn n
      let R_bdy := Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let rAll := or4FailureRule (rExtFn n) (rGloFn n) (rConFn n) (rStkFn n)
      (∀ k pref, ¬ rAll k pref → ¬ ruleGloFullActual hn M_dir RB2 D₀ q k pref) ∧
      (∀ k pref, ¬ rAll k pref → ¬ ruleExtActual hn p.R0 M_dir RB2 p.C0 p.eta1 (rExtExtraActual hn M_dir RB2 D₀ γ) k pref) ∧
      (∀ k pref, ¬ rAll k pref → ¬ ruleConFullActual hn M_dir RB2 R_bdy m_micro D₀ hm q k pref) ∧
      (∀ k pref, ¬ rAll k pref → ¬ ruleStkFullActual hn M_dir RB2 D₀ q k pref) ∧
      (∀ k pref, ¬ rAll k pref →
        ¬ ruleExtBand1LineEarlyLower p.R0 γ k pref ∧
        HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k.1 (pref (Fin.last k.1)) ∧
        PreExtBoundAt hn M_dir RB2 k.1 (pref (Fin.last k.1)) ∧
        StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm (28 * (2 : ℝ) ^ (2 * D) * ((330000 : ℝ) ^ p.Mstk + 2)) k.1 (pref (Fin.last k.1))) ∧
      EgloRSDepth1StkBound (hNqSl3.trans (hNqSl_tr.trans hnGe)) M_dir RB2 D₀ C_stk 8 rAll := by
    intro n hnGe hn N RB2 R_bdy m_micro hm rAll
    have hnQSl : N_qSl ≤ n := by omega
    have hnEglo : N_eglo ≤ n := by omega
    have hnExtStk : N_extStk ≤ n := by omega
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hCovExt : ∀ k pref, ¬ rAll k pref → ¬ ruleExtActual hn p.R0 M_dir RB2 p.C0 p.eta1 (rExtExtraActual hn M_dir RB2 D₀ γ) k pref :=
      fun k pref hNA => by
        have h1 := not_rule_of_not_prefixClosedRule (fun h => hNA (Or.inl h))
        dsimp only [rExtRaw] at h1; rwa [dif_pos hn] at h1
    have hCovGlo : ∀ k pref, ¬ rAll k pref → ¬ ruleGloFullActual hn M_dir RB2 D₀ q k pref :=
      fun k pref hNA => by
        have h1 := not_rule_of_not_prefixClosedRule (fun h => hNA (Or.inr (Or.inl h)))
        dsimp only [rGloRaw] at h1; rwa [dif_pos hn] at h1
    have hCovCon : ∀ k pref, ¬ rAll k pref → ¬ ruleConFullActual hn M_dir RB2 R_bdy m_micro D₀ hm q k pref :=
      fun k pref hNA => by
        have h1 := not_rule_of_not_prefixClosedRule (fun h => hNA (Or.inr (Or.inr (Or.inl h))))
        dsimp only [rConRaw] at h1; rwa [dif_pos hn] at h1
    have hCovStk : ∀ k pref, ¬ rAll k pref → ¬ ruleStkFullActual hn M_dir RB2 D₀ q k pref :=
      fun k pref hNA => by
        have h1 := not_rule_of_not_prefixClosedRule (fun h => hNA (Or.inr (Or.inr (Or.inr h))))
        dsimp only [rStkRaw] at h1; rwa [dif_pos hn] at h1
    have hCovPre : ∀ k pref, ¬ rAll k pref → PreExtBoundAt hn M_dir RB2 k.1 (pref (Fin.last k.1)) :=
      fun k pref hNA =>
        preExtBoundAt_of_not_ruleExtPreExtActual hn M_dir RB2
          (fun hPE => hCovExt k pref hNA (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hPE)))))))))
    have hCovAux : ∀ k pref, ¬ rAll k pref →
        ¬ ruleExtBand1LineEarlyLower p.R0 γ k pref ∧
        HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k.1 (pref (Fin.last k.1)) ∧
        PreExtBoundAt hn M_dir RB2 k.1 (pref (Fin.last k.1)) ∧
        StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm (28 * (2 : ℝ) ^ (2 * D) * ((330000 : ℝ) ^ p.Mstk + 2)) k.1 (pref (Fin.last k.1)) := by
      intro k pref hNA
      have hNE := hCovExt k pref hNA
      have hEarlyN : ¬ ruleExtBand1LineEarlyLower p.R0 γ k pref :=
        fun h => hNE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      have hHSN : HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k.1 (pref (Fin.last k.1)) :=
        highSlopeLineResBoundAt_of_not_ruleExtHighSlopeLineRes hn M_dir RB2 D₀
          (fun h => hNE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
      have hPreK : PreExtBoundAt hn M_dir RB2 k.1 (pref (Fin.last k.1)) := hCovPre k pref hNA
      have hPre0 : PreExtBoundAt hn M_dir RB2 0 (pref 0) := by
        have hNotExt0 := not_rule_all_of_not_prefixClosedRule (fun h => hNA (Or.inl h)) 0 (Fin.zero_le k)
        dsimp only [rExtRaw] at hNotExt0; rw [dif_pos hn] at hNotExt0
        have hP0 := preExtBoundAt_of_not_ruleExtPreExtActual hn M_dir RB2
          (fun hPE => hNotExt0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hPE)))))))))
        simpa using hP0
      have hQSl0 : ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
          0 ≤ paperRefinedCellExitTick n p.R0 c →
          (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 0 c := fun c hcL hEx => by
        have h1 := hQSlLive n hnQSl hn c hcL 0 (Nat.zero_le N) hEx
        have hEq : (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) =
            Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) := by
          rw [Real.rpow_def_of_pos hnPos]; congr 1; ring
        rw [hEq]; exact h1
      have hNotStkAll : ∀ j : Fin (N + 1), (hj : j ≤ k) →
          ¬ ruleStkFullActual hn M_dir RB2 D₀ q j
            (fun i => pref ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩) :=
        fun j hj => by
          have h1 := not_rule_all_of_not_prefixClosedRule (fun h => hNA (Or.inr (Or.inr (Or.inr h)))) j hj
          dsimp only [rStkRaw] at h1; rwa [dif_pos hn] at h1
      have hStk1 := (hExtStk n hnExtStk hn D₀ k pref hPre0 hQSl0 hNotStkAll).2.2.1
      exact ⟨hEarlyN, hHSN, hPreK, hStk1⟩
    have hStkEglo : EgloRSDepth1StkBound (by omega : 3 ≤ n) M_dir RB2 D₀ C_stk 8 rAll :=
      hEglo n hnEglo (by omega) D₀ rAll hCovStk
        (fun k pref hNA hQ => hCovGlo k pref hNA (Or.inl (Or.inr (Or.inr (Or.inl hQ)))))
        hCovPre
    exact ⟨hCovGlo, hCovExt, hCovCon, hCovStk, hCovAux, hStkEglo⟩
  -- Assemble the `ConcretePaperFullFourTails` structure:
  refine
    { R0 := p.R0
      M_dir := M_dir
      RB2 := RB2Fn
      C0 := p.C0
      uMax := p.uMax
      eta1 := p.eta1
      rExt := rExtFn
      rGloTrack := rGloFn
      rCon := rConFn
      rStk := rStkFn
      N_track := N_track
      hTrackImpliesNoEmpty := fun n hnGe hn k pref hNotGlo => by
        have hRaw : ¬ ruleGloFullActual hn M_dir (RB2Fn n) D₀ q k pref := by
          have h1 := not_rule_of_not_prefixClosedRule hNotGlo; dsimp only [rGloRaw] at h1; rwa [dif_pos hn] at h1
        exact (hDet n (by omega) hn k pref hRaw).2.1
      hTrackImpliesSlack := fun n hnGe hn k pref hNotGlo => by
        have hRaw : ¬ ruleGloFullActual hn M_dir (RB2Fn n) D₀ q k pref := by
          have h1 := not_rule_of_not_prefixClosedRule hNotGlo; dsimp only [rGloRaw] at h1; rwa [dif_pos hn] at h1
        exact (hDet n (by omega) hn k pref hRaw).2.2.1
      hTrackImpliesTarget := fun n hnGe hn k pref hNotGlo => by
        have hRaw : ¬ ruleGloFullActual hn M_dir (RB2Fn n) D₀ q k pref := by
          have h1 := not_rule_of_not_prefixClosedRule hNotGlo; dsimp only [rGloRaw] at h1; rwa [dif_pos hn] at h1
        exact (hDet n (by omega) hn k pref hRaw).2.2.2
      p_ext := p_ext
      p_glo := p_glo
      p_con := p_con
      p_stk := p_stk
      hExtBound := fun n hnGe hn => by
        intro N spec rAll μ
        rcases hExtractAll n hnGe hn with ⟨hCovGlo, hCovExt, _, _, _, hStkEglo⟩
        have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hn3 : 3 ≤ n := by omega
        have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hCovCore : ∀ k pref, ¬ rAll k pref → ¬ ruleGloCore hn p.R0 M_dir (RB2Fn n) p.C0 p.uMax p.eta1 k pref :=
          fun k pref hNA => (hDet n (by omega) hn k pref (hCovGlo k pref hNA)).1
        let δ_Y : ℝ := C_stk * (Real.log (n : ℝ)) ^ 9 * (n : ℝ) ^ (-(1 + p.eta1 / 8))
        have hδY0 : 0 ≤ δ_Y := by dsimp [δ_Y]; positivity
        have hδYSm : (n : ℝ) * δ_Y ≤ 1 / (Real.log (n : ℝ)) ^ 2 := by
          have hBig := hDeltaY n (by omega)
          have hEq : (n : ℝ) * δ_Y = C_stk * (Real.log (n : ℝ)) ^ 9 * (n : ℝ) ^ (-(p.eta1 / 8)) := by
            dsimp [δ_Y]
            have h1 : (n : ℝ) * (n : ℝ) ^ (-(1 + p.eta1 / 8)) = (n : ℝ) ^ (-(p.eta1 / 8)) := by
              conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hnPos]; congr 1; ring
            calc (n : ℝ) * (C_stk * (Real.log (n : ℝ)) ^ 9 * (n : ℝ) ^ (-(1 + p.eta1 / 8)))
                = C_stk * (Real.log (n : ℝ)) ^ 9 * ((n : ℝ) * (n : ℝ) ^ (-(1 + p.eta1 / 8))) := by ring
              _ = _ := by rw [h1]
          rw [hEq, le_div_iff₀ (sq_pos_of_pos hLogPos), Real.rpow_neg hnPos.le,
              mul_right_comm, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnPos _), one_mul]
          have hPow11 : (Real.log (n : ℝ)) ^ 9 * (Real.log (n : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ 11 := by rw [← pow_add]
          rw [mul_assoc, hPow11]
          exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hBig
        have hB3Pt : ∀ (j : ℕ) (hj : j < N) (ω), j < prefixStop rAll ω →
            let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
            ∀ u ∈ st.openSet,
              |band3DelProb spec j st u -
                concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir (RB2Fn n) j u * (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_Y := by
          intro j hj ω hjLt st u hu
          have h1 := hStkEglo.hB3Pt j hj ω hjLt u hu
          have hEHi : egloEClock p n j ≤ (n : ℝ) ^ (-(p.eta1 / 8)) :=
            (egloEClock_bounds p (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hj.le)).2.1
          have hPowEq : (Real.log (n : ℝ)) ^ 8 * (Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (-(p.eta1 / 8)) =
              (Real.log (n : ℝ)) ^ 9 * (n : ℝ) ^ (-(1 + p.eta1 / 8)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one]
            calc (Real.log (n : ℝ)) ^ 8 * (Real.log (n : ℝ) * (n : ℝ) ^ (-1 : ℝ)) * (n : ℝ) ^ (-(p.eta1 / 8))
                = ((Real.log (n : ℝ)) ^ 8 * Real.log (n : ℝ)) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-(p.eta1 / 8))) := by ring
              _ = (Real.log (n : ℝ)) ^ 9 * (n : ℝ) ^ (-(1 + p.eta1 / 8)) := by
                  rw [← pow_succ, ← Real.rpow_add hnPos]; congr 2; ring
          refine le_trans h1 ?_
          dsimp only [δ_Y]
          rw [mul_assoc C_stk ((Real.log (n : ℝ)) ^ 9), ← hPowEq]
          calc C_stk * (Real.log (n : ℝ)) ^ 8 * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j
              ≤ C_stk * (Real.log (n : ℝ)) ^ 8 * (Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (-(p.eta1 / 8)) :=
                mul_le_mul_of_nonneg_left hEHi (by positivity)
            _ = _ := by ring
        have hExtraTail : μ.probOf (fun ω =>
            prefixStop (rExtExtraActual hn M_dir (RB2Fn n) D₀ γ) ω ≤ N ∧
            prefixStop (rExtExtraActual hn M_dir (RB2Fn n) D₀ γ) ω ≤ prefixStop rAll ω) ≤ p_extra n := by
          have hU1 := probOf_prefixStop_or_firstFailure_le μ (ruleExtBand1LineEarlyLower p.R0 γ)
            (orFailureRule (ruleExtHighSlopeLineRes hn M_dir (RB2Fn n) D₀) (ruleExtPreExtActual hn M_dir (RB2Fn n))) rAll
          have hU2 := probOf_prefixStop_or_firstFailure_le μ (ruleExtHighSlopeLineRes hn M_dir (RB2Fn n) D₀)
            (ruleExtPreExtActual hn M_dir (RB2Fn n)) rAll
          have hT1 := hEarly n (by omega) hn3 rAll hCovCore
            (fun k pref hNA hCJ => hCovExt k pref hNA (Or.inr (Or.inr (Or.inr (Or.inl hCJ)))))
          have hT2 := hHSRes n (by omega) hn (rExtExtraActual hn M_dir (RB2Fn n) D₀ γ) rAll δ_Y
            hδY0 hδYSm hCovCore hCovExt hB3Pt
          have hT3 := hPreExt n (by omega) hn (rExtExtraActual hn M_dir (RB2Fn n) D₀ γ) rAll δ_Y
            hδY0 hδYSm hCovCore hCovExt hB3Pt
          dsimp only [rExtExtraActual, p_extra, p_early]; linarith
        have hTransfer : μ.probOf (fun ω => prefixStop (rExtFn n) ω ≤ N ∧ prefixStop (rExtFn n) ω ≤ prefixStop rAll ω) =
            μ.probOf (fun ω => prefixStop (ruleExtActual hn p.R0 M_dir (RB2Fn n) p.C0 p.eta1 (rExtExtraActual hn M_dir (RB2Fn n) D₀ γ)) ω ≤ N ∧
              prefixStop (ruleExtActual hn p.R0 M_dir (RB2Fn n) p.C0 p.eta1 (rExtExtraActual hn M_dir (RB2Fn n) D₀ γ)) ω ≤ prefixStop rAll ω) := by
          congr 1; funext ω; dsimp only [rExtFn]; rw [prefixStop_prefixClosedRule]; dsimp only [rExtRaw]; rw [dif_pos hn]
        rw [hTransfer]
        simpa only [spec, μ, p, RB2Fn, certScheduleBaseActual_uMax] using
          hExtMain n (by omega) hn (rExtExtraActual hn M_dir (RB2Fn n) D₀ γ) rAll δ_Y (p_extra n)
            hδY0 hδYSm (by simpa only [p, RB2Fn, certScheduleBaseActual_uMax] using hCovCore) hCovExt
            (by simpa only [spec, p, RB2Fn, certScheduleBaseActual_uMax] using hB3Pt)
            (by simpa only [spec, μ, p, RB2Fn, certScheduleBaseActual_uMax] using hExtraTail)
      hGloBound := fun n hnGe hn => by
        intro N spec rAll μ
        rcases hExtractAll n hnGe hn with ⟨hCovGlo, hCovExt, _, hCovStk, _, hStkEglo⟩
        have hTransfer : μ.probOf (fun ω => prefixStop (rGloFn n) ω ≤ N ∧ prefixStop (rGloFn n) ω ≤ prefixStop rAll ω) =
            μ.probOf (fun ω => prefixStop (ruleGloFullActual hn M_dir (RB2Fn n) D₀ q) ω ≤ N ∧
              prefixStop (ruleGloFullActual hn M_dir (RB2Fn n) D₀ q) ω ≤ prefixStop rAll ω) := by
          congr 1; funext ω; dsimp only [rGloFn]; rw [prefixStop_prefixClosedRule]; dsimp only [rGloRaw]; rw [dif_pos hn]
        rw [hTransfer]
        exact hGloTail n (by omega) (by omega) (rExtExtraActual hn M_dir (RB2Fn n) D₀ γ) rAll
          hCovGlo hCovExt hStkEglo
          (egloQHatCharEnergyBound_of_not_stkFullActual (by omega) M_dir (RB2Fn n) D₀ q rAll hCovStk)
      hConBound := fun n hnGe hn => by
        intro N spec rAll μ
        rcases hExtractAll n hnGe hn with ⟨hCovGlo, hCovExt, hCovCon, _, hCovAux, hStkEglo⟩
        have hTransfer : μ.probOf (fun ω => prefixStop (rConFn n) ω ≤ N ∧ prefixStop (rConFn n) ω ≤ prefixStop rAll ω) =
            μ.probOf (fun ω => prefixStop (ruleConFullActual hn M_dir (RB2Fn n)
                (Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))) (egloMicroGridM p n) D₀ (egloMicroGridM_pos p n) q) ω ≤ N ∧
              prefixStop (ruleConFullActual hn M_dir (RB2Fn n)
                (Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))) (egloMicroGridM p n) D₀ (egloMicroGridM_pos p n) q) ω ≤ prefixStop rAll ω) := by
          congr 1; funext ω; dsimp only [rConFn]; rw [prefixStop_prefixClosedRule]; dsimp only [rConRaw]; rw [dif_pos hn]
        rw [hTransfer]
        exact hConTail n (by omega) (by omega) (rExtExtraActual hn M_dir (RB2Fn n) D₀ γ) rAll
          hCovGlo hCovExt hCovCon hCovAux hStkEglo
      hStkBound := fun n hnGe hn => by
        intro N spec rAll μ
        rcases hExtractAll n hnGe hn with ⟨hCovGlo, hCovExt, hCovCon, hCovStk, hCovAux, _⟩
        have hTransfer : μ.probOf (fun ω => prefixStop (rStkFn n) ω ≤ N ∧ prefixStop (rStkFn n) ω ≤ prefixStop rAll ω) =
            μ.probOf (fun ω => prefixStop (ruleStkFullActual hn M_dir (RB2Fn n) D₀ q) ω ≤ N ∧
              prefixStop (ruleStkFullActual hn M_dir (RB2Fn n) D₀ q) ω ≤ prefixStop rAll ω) := by
          congr 1; funext ω; dsimp only [rStkFn]; rw [prefixStop_prefixClosedRule]; dsimp only [rStkRaw]; rw [dif_pos hn]
        rw [hTransfer]
        exact hStkTail n (by omega) (by omega) (rExtExtraActual hn M_dir (RB2Fn n) D₀ γ) rAll
          hCovGlo hCovExt hCovCon hCovStk
          (fun k pref hNA => let hA := hCovAux k pref hNA; ⟨hA.1, hA.2.1, hA.2.2.1⟩)
      hSumTendsto := fun ε hε => by
        have hLimEarly : Tendsto p_early atTop (nhds 0) := by
          have hPoly := tendsto_poly_mul_exp_neg_sq_log_zero (25 * (D : ℝ) * (p.R0 : ℝ)) 2
          refine squeeze_zero_norm' ?_ hPoly
          filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          have hNN : 0 ≤ p_early n := by dsimp [p_early]; positivity
          rw [Real.norm_eq_abs, abs_of_nonneg hNN]
          have hCardL : (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) ≤ 5 * (D : ℝ) * (p.R0 : ℝ) * (n : ℝ) := by
            have h1 : (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) ≤ (D : ℝ) * (4 * (p.R0 : ℝ) * (n : ℝ) + 1) :=
              card_paperBand1LineIdx_le n p.R0
            have hR1 : (1 : ℝ) ≤ (p.R0 : ℝ) := by exact_mod_cast p.R0_pos
            have h4 : 4 * (p.R0 : ℝ) * (n : ℝ) + 1 ≤ 5 * (p.R0 : ℝ) * (n : ℝ) := by nlinarith only [hR1, hn1]
            exact h1.trans ((mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg D)).trans_eq (by ring))
          have hN2 : 2 * ((Nat.floor (certMass * (n : ℝ)) : ℕ) : ℝ) + 1 ≤ 5 * (n : ℝ) := by
            have hF : ((Nat.floor (certMass * (n : ℝ)) : ℕ) : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
            have hM2 : certMass ≤ 2 := by unfold certMass; norm_num
            nlinarith
          dsimp [p_early]
          calc _ ≤ (5 * (D : ℝ) * (p.R0 : ℝ) * (n : ℝ)) * ((5 * (n : ℝ)) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) :=
                mul_le_mul hCardL (mul_le_mul_of_nonneg_right hN2 (Real.exp_pos _).le) (by positivity) (by positivity)
            _ = _ := by ring
        have hLimExt : Tendsto p_ext atTop (nhds 0) := by
          have h1 := tendsto_extActualTailBound_zero p.R0 M_dir
          have h2 := tendsto_extHighSlopeLineResTailBound_zero M_dir D₀
          have h3 := tendsto_extPreExtActualTailBound_zero M_dir
          simpa only [p_ext, p_extra, add_zero] using h1.add ((hLimEarly.add h2).add h3)
        have hLimCon : Tendsto p_con atTop (nhds 0) := conFullActualTailBound_tendsto_zero M_dir D₀ q
        have hLimStk : Tendsto p_stk atTop (nhds 0) := stkFullActualTailBound_tendsto_zero M_dir D₀ q
        have hLim3 : Tendsto (fun n => p_ext n + p_con n + p_stk n) atTop (nhds 0) := by
          simpa only [add_zero] using (hLimExt.add hLimCon).add hLimStk
        have hEv3 : ∀ᶠ n in atTop, p_ext n + p_con n + p_stk n < ε / 2 :=
          (Metric.tendsto_nhds.mp hLim3 (ε / 2) (half_pos hε)).mono fun n hn => by
            rw [Real.dist_eq, sub_zero] at hn; exact lt_of_le_of_lt (le_abs_self _) hn
        obtain ⟨N_3, hN3⟩ := Filter.eventually_atTop.mp hEv3
        obtain ⟨N_g, hNg⟩ := tendsto_gloFullTailBound_zero p M_dir D₀ (ε / 2) (half_pos hε)
        refine ⟨max N_3 N_g, fun n hn => ?_⟩
        have h1 := hN3 n (le_trans (le_max_left _ _) hn)
        have h2 := hNg n (le_trans (le_max_right _ _) hn)
        dsimp only [p_glo]; linarith }

/-- **PURE-KERNEL THEOREM 1.4 (`thm14_prob_one_of_phase2Cert`)**:
    Given `hPhase2Cert : Phase2CertProp`, for every `ε > 0` and all sufficiently large `n`,
    the concrete Section 4.1–4.3 three-band lattice process completes all `⌊certMass * n⌋` steps
    without aborting with probability `> 1 - ε` (using ONLY `[propext, Classical.choice, Quot.sound]`). -/
theorem thm14_prob_one_of_phase2Cert (hPhase2Cert : Phase2CertProp) :
    let W := concretePaperFullFourTails_of_phase2Cert hPhase2Cert
    ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n ≥ N_ε, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn W.R0 W.M_dir (W.RB2 n) W.C0 W.uMax W.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n W.R0)) N
      1 - ε < 1 - μ.probOf (fun ω => (ω (Fin.last N)).aborted = true) :=
  concretePaperSpecFull_thm14_prob_one (concretePaperFullFourTails_of_phase2Cert hPhase2Cert)

/-- **PURE-KERNEL VERBATIM `PaperMainTarget` (`paperMainTarget_of_phase2Cert`)**:
    Proves verbatim `∃ N, ∀ n ≥ N, ∃ S : Finset (Fin n × Fin n), GeneralPosition S ∧ 150003 * n ≤ 100000 * S.card`
    from `Phase2CertProp` using STRICTLY standard Lean axioms `[propext, Classical.choice, Quot.sound]`! -/
theorem paperMainTarget_of_phase2Cert (hPhase2Cert : Phase2CertProp) :
    PaperMainTarget :=
  concretePaperSpecFull_paperMainTarget (concretePaperFullFourTails_of_phase2Cert hPhase2Cert)

end NoThreeInLine.Closure
