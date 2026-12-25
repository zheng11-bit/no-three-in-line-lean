import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteConSeqDischarge

/-!
# Post-Activation Drift, Jump Caps & Quadratic Variation for `E_con^+` and `E_con` (`ConcreteConDrift`)

Provides the complete post-activation martingale machinery for BOTH the auxiliary one-sided upper
boundary ensemble `E_con^+` (`M ∈ [p.Maux, p.Mstk - 1]`) and the top two-sided boundary ensemble
`E_con` (`M = p.Mstk`) directly on `concretePaperSpecFull`, with **ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Exact `β₀`-Carrying Post-Activation Barrier & Kink-Free Amplifier (`conBeta0Prod`, `conResVScaleExact`,
   `conResPostGV`, `conResBarrierExact`, `conResWCrit`, `conCg`)**:
   - Retains `conBeta0Prod` (`∏_{open, σ=0} β₀`) inside `conResVScaleExact` so that `conResVRef` and
     `conResVScaleExact` share the exact same time-dependent product weight, giving **zero-leakage**
     `∑_σ band1SigProbStep / β_tot = 1` creation cancellation and exact `β₀ / β₁` promotion cancellation;
   - Uses `conK1Post`, `conCstatePost`, `conK2Post` calibrated against `Ψ'_eff = 20 C_0 u_max η_1 +
     certAlphaDiscDerivMax + D * C_dir + 2` (all `n`-independent constants), closing BOTH small-turn-on
     and bulk regimes with `egloEClock` while matching `ConcreteConSeqDischarge` verbatim via `C_g := conCg`.
2. **Zero-`ConTierBoundAt` Low-Slope Line & Band-2 Pair Pinning (`card_conBase_lowLine_noCon_pin_le`,
   `card_conBase_band2Pair_le`)**:
   - Proves sharp `n^{-0.755 ε₀}` low-slope line pinning and `n^{-0.74 ε₀}` Band-2 collinear pair
     counting for ALL `M ∈ [p.Maux, p.Mstk]` without requiring `ConTierBoundAt ... (M - 1)`.
3. **One-Step Markov Drift (`condExp_conUpPostZProc_le_zero`, `condExp_conResPostZProc_le_zero`)**:
   - Proves `E[Δ Z_j | ℱ_j] ≤ 0` strictly inside the critical window `(-W_crit, 0)` via
     `oneStep_atMostOne_events_err_le`, `concretePaperSpecFull_siteHaz_eq_barAlpha_add_deltaB3`,
     `DEM.rho_cancel_creation_multistate`, `DEM.beta_cancel_promotion`, and `DEM.trend_glo_con_nonpos`.
4. **Weighted-Bernoulli Chernoff, Observable Bad-Step Events, Jump Caps & Untruncated Quadratic Variation**:
   - Proves `weighted_bern_chernoff_le`, path-observable `badBand1LinesChanged` & `badConThinStep`
     `exp(-(ln n)^2)` tails, `O((ln n)^2 L^{3 M_fac} n^{-3 η₁ / 4}) * W_crit(k')` jump caps, and
     `O(ln n * L^{6 M_fac} n^{-η₁ / 2}) * W_crit(k')^2` cumulative predictable quadratic variation.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

private lemma isSlotActiveAt_of_iff {n R0 m₁ m₂ : ℕ}
    {st : FullProcessState n (PaperBand1LineIdx n R0)}
    {P₁ : Finset (Fin m₁)} {P₂ : Finset (Fin m₂)}
    {i₁ : Fin (2 * m₁ + 1)} {i₂ : Fin (2 * m₂ + 1)} {pt : Fin n × Fin n}
    (hIff : (∃ j ∈ P₁, i₁ = midSlot j) ↔ (∃ j ∈ P₂, i₂ = midSlot j))
    (hA : IsSlotActiveAt st P₂ i₂ pt) : IsSlotActiveAt st P₁ i₁ pt := by
  unfold IsSlotActiveAt at hA ⊢
  by_cases h : ∃ j ∈ P₁, i₁ = midSlot j
  · rw [if_pos h]; rwa [if_pos (hIff.mp h)] at hA
  · rw [if_neg h]; rwa [if_neg (fun h2 => h (hIff.mpr h2))] at hA

private lemma real_one_le_prod_con {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa [Finset.prod_const_one] using
    Finset.prod_le_prod₀ (fun _ _ => zero_le_one) hf

/-! ### 1. Exact `β₀`-Carrying Post-Activation Scales, Amplifiers & Retired-Frozen Processes -/

/-- Exact uniform positive lower constant for `band1Beta0Step` across all `k ≤ N` (`> 0`, `≤ 1`). -/
noncomputable def conBeta0Lo : ℝ :=
  0.225 * certEpsDir / (1 + 10 / (0.45 * certEpsDir))

lemma conBeta0Lo_pos : 0 < conBeta0Lo := by
  unfold conBeta0Lo certEpsDir; norm_num

lemma conBeta0Lo_le_one : conBeta0Lo ≤ 1 := by
  unfold conBeta0Lo certEpsDir; norm_num

/-- Product of `band1Beta0Step` factors over all free open slots and state-`0` Band-1 directions of `r`. -/
noncomputable def conBeta0Prod {n M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ) : ℝ :=
  ∏ i ∈ r.freeOpenSlots,
    ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = false),
      band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region i)).band1Band d)

/-- Uniform lower bound `conBeta0Lo ≤ band1Beta0Step` and upper bound `≤ 1` for EVERY `k ≤ N` (including `k = 0`)! -/
lemma band1Beta0Step_bounds_all {n M_dir : ℕ} (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (d : PaperBand1DirIdx certScheduleBaseActual.R0) (b : ℤ) :
    conBeta0Lo ≤ band1Beta0Step M_dir n k d.1 b ∧ band1Beta0Step M_dir n k d.1 b ≤ 1 := by
  set Λ := band1CumLoadStep M_dir n k d.1 b
  have hΛ0 : 0 ≤ Λ := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
  have hCap : Λ ≤ 2 - 0.45 * certEpsDir := by
    have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k
      (fun d' hd' x y => (certM400_all_directions_pure d' hd' x y).1) hMSize hnSize d b
    have hMono : Λ ≤ band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d.1 b := by
      dsimp only [Λ]; unfold band1CumLoadStep band1CumLoadStepGen
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN)
          fun j _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (by positivity)
    have h45 : (45 / 100 : ℝ) = (0.45 : ℝ) := by norm_num
    rw [h45] at hEnd
    exact le_trans hMono hEnd
  set u := band1ParamOfLoad Λ
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hSpec := band1ParamOfLoad_spec hΛ0 (by linarith)
  have hu0 : 0 ≤ u := hSpec.1
  have hExpPos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hExpLe1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hBtLo : 0.225 * certEpsDir ≤ betaTotOf u := betaTotOf_band1ParamOfLoad_ge_of_cap hΛ0 hCap
  have huLe : u ≤ 10 / (0.45 * certEpsDir) := by
    have hCapEq : (2 + u) * Real.exp (-u) = 2 - Λ := by
      have h1 := hSpec.2; unfold band1Cap at h1; linarith
    have hExpHalf : (1 + u / 2) ^ 2 ≤ Real.exp u := by
      have h1 : 1 + u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
      have hSq := pow_le_pow_left₀ (by linarith) h1 2
      have hE2 : (Real.exp (u / 2)) ^ 2 = Real.exp u := by rw [sq, ← Real.exp_add]; congr 1; ring
      linarith
    have hPos2u : 0 < 2 + u := by linarith
    have hCapLo : 0.45 * certEpsDir ≤ (2 + u) * Real.exp (-u) := by linarith [hCapEq]
    have hExpInv : Real.exp (-u) ≤ 1 / ((1 + u / 2) ^ 2) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hExpHalf
    have hUp : (2 + u) * Real.exp (-u) ≤ 4 / (2 + u) :=
      calc (2 + u) * Real.exp (-u) ≤ (2 + u) * (1 / ((1 + u / 2) ^ 2)) :=
            mul_le_mul_of_nonneg_left hExpInv hPos2u.le
        _ = 4 / (2 + u) := by field_simp [hPos2u.ne'] <;> ring
    have h4 : 0.45 * certEpsDir ≤ 4 / (2 + u) := le_trans hCapLo hUp
    rw [le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ hPos2u).mp h4
    linarith
  have hB0Eq : band1Beta0Step M_dir n k d.1 b = beta0Of u := rfl
  rw [hB0Eq]
  refine ⟨?_, hExpLe1⟩
  unfold conBeta0Lo beta0Of
  have h1uPos : 0 < 1 + u := by linarith
  have hBtEq : betaTotOf u = (1 + u) * Real.exp (-u) := by unfold betaTotOf; ring
  have hDiv1 : 0.225 * certEpsDir / (1 + u) ≤ Real.exp (-u) := by
    rw [div_le_iff₀' h1uPos]; linarith [hBtLo, hBtEq]
  exact le_trans (div_le_div_of_nonneg_left (by positivity) h1uPos (by linarith)) hDiv1

/-- Exact two-sided bounds on `conBeta0Prod r k` for EVERY `M ≤ p.Mstk` and EVERY `k ≤ N`! -/
lemma conBeta0Prod_bounds {n M_dir m_micro D₀ M : ℕ}
    (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hMLe : M ≤ certScheduleBaseActual.Mstk)
    {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) :
    let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
    conBeta0Lo ^ (D * (2 * certScheduleBaseActual.Mstk + 1)) ≤ conBeta0Prod r k ∧
    conBeta0Prod r k ≤ 1 := by
  intro D
  have hEach := fun i d => band1Beta0Step_bounds_all hn hM hDiv80k hMSize hnSize hkN d
    ((band3RegionResCell (r.template.region i)).band1Band d)
  have hB0Pos : 0 < conBeta0Lo := conBeta0Lo_pos
  have hB0Le1 : conBeta0Lo ≤ 1 := conBeta0Lo_le_one
  unfold conBeta0Prod
  constructor
  · have hIn : ∀ i ∈ r.freeOpenSlots,
        conBeta0Lo ^ D ≤
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = false),
            band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region i)).band1Band d) := fun i _ => by
      have h1 : conBeta0Lo ^ (Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 =>
            r.template.sig i d = false)).card ≤
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = false),
            band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region i)).band1Band d) := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => hB0Pos.le) (fun d _ => (hEach i d).1)
      have hCLe : (Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 =>
            r.template.sig i d = false)).card ≤ D := le_trans (Finset.card_le_univ _) le_rfl
      exact le_trans (pow_le_pow_of_le_one hB0Pos.le hB0Le1 hCLe) h1
    have hOut : (conBeta0Lo ^ D) ^ r.freeOpenSlots.card ≤
        ∏ i ∈ r.freeOpenSlots,
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = false),
            band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region i)).band1Band d) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hIn
    have hOpLe : r.freeOpenSlots.card ≤ 2 * certScheduleBaseActual.Mstk + 1 := by
      have hPL : r.pathLen ≤ certScheduleBaseActual.Mstk := by cases r <;> dsimp [ConResIdx.pathLen] <;> omega
      exact le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
    rw [pow_mul]
    exact le_trans (pow_le_pow_of_le_one (by positivity) (pow_le_one₀ hB0Pos.le hB0Le1) hOpLe) hOut
  · exact Finset.prod_le_one₀ (fun i _ => Finset.prod_nonneg fun d _ => le_trans hB0Pos.le (hEach i d).1)
      (fun i _ => Finset.prod_le_one₀ (fun d _ => le_trans hB0Pos.le (hEach i d).1) (fun d _ => (hEach i d).2))

/-- Exact `n`-independent effective exit-rate slope `Ψ'_eff` dominating `20 C_0 u_max η_1 + α'_disc + D * C_dir + 2`. -/
noncomputable def conPsiEff : ℝ :=
  let p := certScheduleBaseActual
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + (D : ℝ) * p.Cdir + 2

lemma conPsiEff_ge_two : 2 ≤ conPsiEff := by
  unfold conPsiEff certAlphaDiscDerivMax
  have h1 := certScheduleBaseActual.C0_pos
  have h2 : 0 < certScheduleBaseActual.uMax := lt_of_lt_of_le zero_lt_one certScheduleBaseActual.huMax_ge1
  have h3 := certScheduleBaseActual.eta1_pos
  have h4 := certScheduleBaseActual.Cdir_pos
  have h5 : (0 : ℝ) ≤ (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * certScheduleBaseActual.Cdir := by
    positivity
  linarith [show 0 ≤ 20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 by positivity]

/-- Post-activation `n`-independent local turn-on exponent `K1_post ≥ q.K1` calibrated to `conPsiEff`! -/
noncomputable def conK1Post (q : certScheduleBaseActual.DEMParams) : ℝ :=
  let p := certScheduleBaseActual
  20 * (q.Mfac : ℝ) * (conPsiEff + p.uMax + p.Cdir) / min p.uMin (0.005 * p.epsDir)

lemma conK1Post_ge_K1 (q : certScheduleBaseActual.DEMParams) : q.K1 ≤ conK1Post q := by
  unfold conK1Post ScheduleBase.DEMParams.K1
  have hDen : 0 < min certScheduleBaseActual.uMin (0.005 * certScheduleBaseActual.epsDir) :=
    lt_min certScheduleBaseActual.huMin_pos (by linarith [certScheduleBaseActual.hepsDir_pos])
  apply div_le_div_of_nonneg_right _ hDen.le
  have hPsi : certScheduleBaseActual.maxPsiDeriv ≤ conPsiEff := by
    change (2 : ℝ) ≤ conPsiEff; exact conPsiEff_ge_two
  have hM : (0 : ℝ) ≤ 20 * (q.Mfac : ℝ) := by positivity
  nlinarith

lemma conK1Post_pos (q : certScheduleBaseActual.DEMParams) : 0 < conK1Post q :=
  lt_of_lt_of_le q.K1_pos (conK1Post_ge_K1 q)

/-- Post-activation `n`-independent multistate creation constant `Cstate_post ≥ q.Cstate`! -/
noncomputable def conCstatePost (q : certScheduleBaseActual.DEMParams) : ℝ :=
  (4 * Real.exp (conK1Post q) / (0.22 * certScheduleBaseActual.epsDir)) ^ q.D

lemma conCstatePost_ge_Cstate (q : certScheduleBaseActual.DEMParams) : q.Cstate ≤ conCstatePost q := by
  unfold conCstatePost ScheduleBase.DEMParams.Cstate
  have hEps := certScheduleBaseActual.hepsDir_pos
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (conK1Post_ge_K1 q)) (by norm_num)) (by positivity)) q.D

lemma conCstatePost_pos (q : certScheduleBaseActual.DEMParams) : 0 < conCstatePost q :=
  lt_of_lt_of_le q.Cstate_pos (conCstatePost_ge_Cstate q)

/-- Post-activation `n`-independent exponential amplifier `K2_post ≥ q.K2`! -/
noncomputable def conK2Post (q : certScheduleBaseActual.DEMParams) : ℝ :=
  20 * (q.Mfac : ℝ) * (conCstatePost q * certScheduleBaseActual.uMax + certScheduleBaseActual.Cdir)

lemma conK2Post_ge_K2 (q : certScheduleBaseActual.DEMParams) : q.K2 ≤ conK2Post q := by
  unfold conK2Post ScheduleBase.DEMParams.K2
  have hC := conCstatePost_ge_Cstate q
  have hU : 0 ≤ certScheduleBaseActual.uMax := (lt_of_lt_of_le zero_lt_one certScheduleBaseActual.huMax_ge1).le
  have hM : 0 ≤ 20 * (q.Mfac : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hC hU) le_rfl) hM

lemma conK2Post_pos (q : certScheduleBaseActual.DEMParams) : 0 < conK2Post q := by
  have h1 : 0 < q.K2 := by
    unfold ScheduleBase.DEMParams.K2
    have := q.Mfac_pos; have := q.Cstate_pos; have := certScheduleBaseActual.Cdir_pos
    have : 0 < certScheduleBaseActual.uMax := lt_of_lt_of_le zero_lt_one certScheduleBaseActual.huMax_ge1
    positivity
  exact lt_of_lt_of_le h1 (conK2Post_ge_K2 q)

/-- Inverse of the uniform `conBeta0Prod` lower bound (`≥ 1`). -/
noncomputable def conBeta0Inv : ℝ :=
  1 / (conBeta0Lo ^ (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) * (2 * certScheduleBaseActual.Mstk + 1)))

lemma conBeta0Inv_ge_one : 1 ≤ conBeta0Inv := by
  unfold conBeta0Inv
  rw [one_le_div (pow_pos conBeta0Lo_pos _)]
  exact pow_le_one₀ conBeta0Lo_pos.le conBeta0Lo_le_one

lemma conBeta0Inv_pos : 0 < conBeta0Inv := lt_of_lt_of_le zero_lt_one conBeta0Inv_ge_one

/-- Exact `n`-independent constant ratio between `conResPostGV` and `conResGV` (`≥ 1`). -/
noncomputable def conPostAmpRatio (q : certScheduleBaseActual.DEMParams) : ℝ :=
  Real.exp (2 * conK2Post q + (q.Mfac : ℝ) * conK1Post q)

lemma conPostAmpRatio_ge_one (q : certScheduleBaseActual.DEMParams) : 1 ≤ conPostAmpRatio q := by
  unfold conPostAmpRatio
  exact Real.one_le_exp (by have := conK2Post_pos q; have := conK1Post_pos q; positivity)

/-- Exact `n`-independent `C_g` parameter passed to `ConcreteConSeqDischarge` (`≥ 2`)! -/
noncomputable def conCg (q : certScheduleBaseActual.DEMParams) : ℝ :=
  2 * conBeta0Inv * conPostAmpRatio q

lemma conCg_ge_two (q : certScheduleBaseActual.DEMParams) : 2 ≤ conCg q := by
  unfold conCg
  have h1 := conBeta0Inv_ge_one
  have h2 := conPostAmpRatio_ge_one q
  nlinarith

/-- Exact `β₀`-carrying full scale `v_scale^{exact}(r; k) = conResVScaleFull r k * conBeta0Prod r k`. -/
noncomputable def conResVScaleExact {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ) : ℝ :=
  conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k * conBeta0Prod r k

/-- Post-activation turn-on amplifier `g_V^{post}(r; k)` using `conK1Post` and `conK2Post`. -/
noncomputable def conResPostGV (q : certScheduleBaseActual.DEMParams)
    {n M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let L_n := egloL n
  let ln_n := Real.log (n : ℝ)
  let t_k := (k : ℝ) / (n : ℝ)
  let T := r.template
  egloEClock p n k * L_n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * t_k) *
    (∏ i ∈ T.placedSlots,
      localAmp (conK1Post q) ln_n (concreteRhoCell n k (band3RegionResCell (T.region i))) *
        (1 + 1 / concreteRhoCell n k (band3RegionResCell (T.region i)))) *
    (∏ i ∈ r.freeOpenSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => T.sig i d = true),
        localAmp (conK1Post q) ln_n (concreteBeta1Cell M_dir n k (band3RegionResCell (T.region i)) d) *
          (1 + 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (T.region i)) d))

/-- Non-singular cancelled product `g_V^{post}(r; k) * v_scale^{exact}(r; k)` (well-defined at ALL `k ≥ 0`)! -/
noncomputable def conResPostGVVScaleExact (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let L_n := egloL n
  let ln_n := Real.log (n : ℝ)
  let t_k := (k : ℝ) / (n : ℝ)
  let T := r.template
  egloEClock p n k * L_n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * t_k) *
    (∏ i ∈ T.placedSlots,
      localAmp (conK1Post q) ln_n (concreteRhoCell n k (band3RegionResCell (T.region i))) *
        (concreteRhoCell n k (band3RegionResCell (T.region i)) + 1)) *
    (∏ i ∈ r.freeOpenSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => T.sig i d = true),
        localAmp (conK1Post q) ln_n (concreteBeta1Cell M_dir n k (band3RegionResCell (T.region i)) d) *
          (concreteBeta1Cell M_dir n k (band3RegionResCell (T.region i)) d + 1)) *
    conResVScale hn M_dir RB2 R_bdy hm D₀ r k * conBeta0Prod r k

/-- Exact critical-window width `W_crit(r; k) := conBeta0Inv * conResPostGVVScaleExact q r k`. -/
noncomputable def conResWCrit (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ) : ℝ :=
  conBeta0Inv * conResPostGVVScaleExact q hn M_dir RB2 R_bdy hm D₀ r k

/-- Exact post-activation barrier `B_exact(r; k) := f_V(k) * v_scale^{exact}(r; k) + 2 * W_crit(r; k)`. -/
noncomputable def conResBarrierExact (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ) : ℝ :=
  conResFV n k * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r k +
    2 * conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k

/-- Prefix-adapted full retirement rule `J_V` for `ConResIdx` (matches `conResRetired`). -/
def conResFullRetireRule {n N M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N :=
  fun k pref => conResRetired r k.1 (pref (Fin.last k.1))

/-- Exact raw discrepancy-minus-barrier observable `G_sgn(r; k, st)` (`sgn = true` upper, `false` lower). -/
noncomputable def conResPostRawG (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (sgn : Bool)
    (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : ℝ :=
  let diff := conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r st -
    conResVRef hn M_dir RB2 R_bdy hm D₀ r k
  (if sgn then diff else -diff) - conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r k

/-- Retired-frozen post-activation critical-window prefix process `Z_sgn(r; k, pref)` guarded at `k_act`:
    - If `r` is already retired at or before `min(k, k_act)`, stays at `-W_crit(r, k_act)` (guaranteeing `hInit`!);
    - Otherwise starts at `G_sgn(r; k_act, pref(k_act))` and accumulates increments `Δ G_sgn` while unretired,
      so `Z_sgn(r; k, pref) = G_sgn(r; k, pref(k))` whenever `k_act ≤ k` and `r` has not retired by `k`! -/
noncomputable def conResPostZProc (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (sgn : Bool) :
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) →
    (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) → ℝ :=
  let N := Nat.floor (certMass * (n : ℝ))
  let k_act := conResKAct (N := N) q r
  fun k pref =>
    if hkAct : k_act ≤ k.1 then
      if conResRetired r k_act (pref ⟨k_act, Nat.lt_succ_of_le hkAct⟩) then
        -conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k_act
      else
        conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn k_act (pref ⟨k_act, Nat.lt_succ_of_le hkAct⟩) +
          retiredFrozenPrefProc k_act (conResFullRetireRule (N := N) r)
            (fun j pj => conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn j.1 (pj (Fin.last j.1))) k pref
    else
      -conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k_act

/-! #### Basic Exact Identities & Comparisons for `conResVScaleExact`, `conResPostGVVScaleExact`, `conResWCrit` -/

lemma conResKAct_le_N (q : certScheduleBaseActual.DEMParams)
    {n N M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) :
    conResKAct (N := N) q r ≤ N := by
  unfold conResKAct; dsimp only
  split_ifs with h0 hNE
  · exact Nat.zero_le N
  · exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hNE)).1)
  · exact le_rfl

lemma conResGeoFloor_pos {n R0 M_dir m_micro D₀ M : ℕ} (hn3 : 3 ≤ n)
    (r : ConResIdx n R0 M_dir m_micro D₀ M) :
    0 < conResGeoFloor r := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hTauPos : (0 : ℝ) < (tauMax (4 * n ^ 2) : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_tauMax_of_pos (by nlinarith))
  cases r <;> unfold conResGeoFloor <;> positivity

lemma conResVScale_pos {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ) :
    0 < conResVScale (by omega) M_dir RB2 R_bdy hm D₀ r k := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hFl := conResGeoFloor_pos hn3 r
  unfold conResVScale
  exact mul_pos (mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo (by omega) certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card])
    (Finset.prod_pos fun _ _ => by positivity)) (Finset.prod_pos fun _ _ => Real.exp_pos _)

/-- Exact factorization of `conResVScaleExact`: identical time-dependent weight as `conResVRef`! -/
theorem conResVScaleExact_eq_prod {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ) :
    conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r k =
      (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
        (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
        (∏ i ∈ r.freeOpenSlots,
          band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) := by
  unfold conResVScaleExact conResVScaleFull conResVScale conBeta0Prod
  have hPl : (∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
      (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) =
      ∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
  have hSig : ∀ i ∈ r.freeOpenSlots,
      (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
        concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
      (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = false),
        band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) =
      band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) := fun i _ => by
    unfold band1SigProbStep band1SigProbStepGen concreteBeta1Cell band1Beta0Step
    have hPart : (Finset.univ : Finset (PaperBand1DirIdx certScheduleBaseActual.R0)) =
        (Finset.univ.filter fun d => r.template.sig i d = true) ∪
        (Finset.univ.filter fun d => r.template.sig i d = false) := by
      ext d; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      cases r.template.sig i d <;> simp
    have hDisj : Disjoint (Finset.univ.filter fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true)
        (Finset.univ.filter fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = false) :=
      Finset.disjoint_left.mpr fun d h1 h2 => by
        have h2' := (Finset.mem_filter.mp h2).2; rw [(Finset.mem_filter.mp h1).2] at h2'; exact Bool.noConfusion h2'
    conv_rhs => rw [hPart, Finset.prod_union hDisj]
    congr 1
    · refine Finset.prod_congr rfl fun d hd => by rw [if_pos (Finset.mem_filter.mp hd).2]
    · refine Finset.prod_congr rfl fun d hd => by rw [if_neg (by rw [(Finset.mem_filter.mp hd).2]; decide)]
  have hOp : (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
      (∏ i ∈ r.freeOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
      (∏ i ∈ r.freeOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = false),
          band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) =
      ∏ i ∈ r.freeOpenSlots,
        band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := by
    rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => by rw [hSig i hi]; ring
  calc _ = (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
          ((∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
           (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)))) *
          ((∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
           (∏ i ∈ r.freeOpenSlots,
             ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
               concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
           (∏ i ∈ r.freeOpenSlots,
             ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = false),
               band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region i)).band1Band d))) := by ring
    _ = _ := by rw [hPl, hOp]

lemma conResVRef_le_vScaleExact {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ) :
    0 ≤ conResVRef (by omega) M_dir RB2 R_bdy hm D₀ r k ∧
    conResVRef (by omega) M_dir RB2 R_bdy hm D₀ r k ≤
      conResVScaleExact (by omega) M_dir RB2 R_bdy hm D₀ r k := by
  have hn : 0 < n := by omega
  have hSigNN : ∀ (c : PaperRefinedCell certScheduleBaseActual.R0) (σ : Band1StateSig certScheduleBaseActual.R0),
      0 ≤ band1SigProbStep M_dir n k c σ := fun c σ => by
    unfold band1SigProbStep band1SigProbStepGen; refine Finset.prod_nonneg fun d _ => ?_
    split_ifs
    · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
    · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
  have hW0 : 0 ≤ (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
      (∏ i ∈ r.freeOpenSlots,
        band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg k _) (Nat.cast_nonneg _))
      (Finset.prod_nonneg fun _ _ => mul_nonneg (hSigNN _ _) (Real.exp_pos _).le)
  have hFl := conResGeoFloor_pos hn3 r
  constructor
  · unfold conResVRef; rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hW0
  · rw [conResVScaleExact_eq_prod]; unfold conResVRef; rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hW0

/-- Exact algebraic cancellation `conResPostGVVScaleExact = conResPostGV * conResVScaleExact` whenever active `ρ, β₁ > 0`! -/
theorem conResPostGVVScaleExact_eq_mul (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ) {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M : ℕ)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ)
    (hRhoPos : ∀ i ∈ r.template.placedSlots, 0 < concreteRhoCell n k (band3RegionResCell (r.template.region i)))
    (hBetaPos : ∀ i ∈ r.freeOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0,
      r.template.sig i d = true → 0 < concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) :
    conResPostGVVScaleExact q hn M_dir RB2 R_bdy hm D₀ r k =
      conResPostGV q r k * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r k := by
  unfold conResPostGVVScaleExact conResPostGV conResVScaleExact conResVScaleFull
  have hP : (∏ i ∈ r.template.placedSlots,
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (1 + 1 / concreteRhoCell n k (band3RegionResCell (r.template.region i)))) *
      (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) =
      ∏ i ∈ r.template.placedSlots,
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => by have := hRhoPos i hi; field_simp [this.ne'] <;> ring
  have hB : (∏ i ∈ r.freeOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (1 + 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d)) *
      (∏ i ∈ r.freeOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) =
      ∏ i ∈ r.freeOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d hd => by
      have := hBetaPos i hi d (Finset.mem_filter.mp hd).2; field_simp [this.ne'] <;> ring
  dsimp only; rw [← hP, ← hB]; ring

/-- Exact two-sided comparison between `conResGVVScaleFull` and `conResWCrit`:
    1. `(1/2) * conResGVVScaleFull ≤ (1/2) * conResWCrit` (Win → Post initialization!);
    2. `conResBarrierExact ≤ conResFV * conResVScaleFull + conCg * conResGVVScaleFull` (Post → Win coverage!). -/
theorem conResWCrit_compare_full (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {n M_dir RB2 R_bdy m_micro D₀ M : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hm : 0 < m_micro) (hMLe : M ≤ certScheduleBaseActual.Mstk)
    {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) :
    let hn : 0 < n := by omega
    0 < conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k ∧
    conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k ≤ conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k ∧
    conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r k ≤
      conResFV n k * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k +
      conCg q * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k := by
  intro hn
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hB0B := conBeta0Prod_bounds hn hM hDiv80k hMSize hnSize hMLe hkN r
  have hB0Pos : 0 < conBeta0Prod r k := lt_of_lt_of_le (pow_pos conBeta0Lo_pos _) hB0B.1
  have hB0MulGe : 1 ≤ conBeta0Inv * conBeta0Prod r k := by
    unfold conBeta0Inv
    rw [one_div_mul_eq_div, one_le_div (pow_pos conBeta0Lo_pos _)]
    exact hB0B.1
  have hVS0 : 0 < conResVScale hn M_dir RB2 R_bdy hm D₀ r k := conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r k
  have hBeta0 : ∀ (c : PaperRefinedCell certScheduleBaseActual.R0) (d : PaperBand1DirIdx certScheduleBaseActual.R0), 0 ≤ concreteBeta1Cell M_dir n k c d := fun c d => by
    unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
  have hK1Le := conK1Post_ge_K1 q
  have hK2Le := conK2Post_ge_K2 q
  have hAmpMono : ∀ x, 0 ≤ x →
      localAmp q.K1 (Real.log (n : ℝ)) x ≤ localAmp (conK1Post q) (Real.log (n : ℝ)) x ∧
      localAmp (conK1Post q) (Real.log (n : ℝ)) x ≤ Real.exp (conK1Post q) * localAmp q.K1 (Real.log (n : ℝ)) x := fun x hx => by
    have hM0 : 0 ≤ min x (1 / Real.log (n : ℝ)) := le_min hx (by positivity)
    have hB1 := localAmp_bounds q.K1_pos.le hLogPos hx
    have hB2 := localAmp_bounds (conK1Post_pos q).le hLogPos hx
    refine ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1Le hLogPos.le) hM0), ?_⟩
    calc localAmp (conK1Post q) (Real.log (n : ℝ)) x ≤ Real.exp (conK1Post q) := hB2.2
      _ = Real.exp (conK1Post q) * 1 := (mul_one _).symm
      _ ≤ Real.exp (conK1Post q) * localAmp q.K1 (Real.log (n : ℝ)) x := mul_le_mul_of_nonneg_left hB1.1 (Real.exp_pos _).le
  let P_q := ∏ i ∈ r.template.placedSlots,
        localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)
  let P_p := ∏ i ∈ r.template.placedSlots,
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)
  let B_q := ∏ i ∈ r.freeOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)
  let B_p := ∏ i ∈ r.freeOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)
  have hPq0 : 0 ≤ P_q := Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg (n := n) k _) zero_le_one)
  have hPp0 : 0 ≤ P_p := Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg (n := n) k _) zero_le_one)
  have hBq0 : 0 ≤ B_q := Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (hBeta0 _ d) zero_le_one)
  have hBp0 : 0 ≤ B_p := Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (hBeta0 _ d) zero_le_one)
  have hPMono : P_q ≤ P_p :=
    Finset.prod_le_prod₀ (fun i _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg (n := n) k _) zero_le_one))
      fun i _ => mul_le_mul_of_nonneg_right (hAmpMono _ (concreteRhoCell_nonneg (n := n) k _)).1 (add_nonneg (concreteRhoCell_nonneg (n := n) k _) zero_le_one)
  have hBMono : B_q ≤ B_p :=
    Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (hBeta0 _ d) zero_le_one))
      fun i _ => Finset.prod_le_prod₀ (fun d _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (hBeta0 _ d) zero_le_one))
        fun d _ => mul_le_mul_of_nonneg_right (hAmpMono _ (hBeta0 _ d)).1 (add_nonneg (hBeta0 _ d) zero_le_one)
  have hWPos : 0 < conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k := by
    unfold conResWCrit conResPostGVVScaleExact
    have hLPos : 0 < egloL n := egloL_pos (by omega)
    exact mul_pos conBeta0Inv_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (egloEClock_pos _ _ _)
      (Real.rpow_pos_of_pos hLPos _)) (Real.exp_pos _))
      (Finset.prod_pos fun i _ => mul_pos (localAmp_pos _ _ _) (add_pos_of_nonneg_of_pos (concreteRhoCell_nonneg (n := n) k _) zero_lt_one)))
      (Finset.prod_pos fun i _ => Finset.prod_pos fun d _ => mul_pos (localAmp_pos _ _ _) (add_pos_of_nonneg_of_pos (hBeta0 _ d) zero_lt_one))) hVS0) hB0Pos)
  have hFullLeW : conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k ≤ conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k := by
    unfold conResGVVScaleFull conResWCrit conResPostGVVScaleExact; dsimp only
    have hExpMono : Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) ≤ Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK2Le (by positivity))
    have hLPos : 0 < egloL n := egloL_pos (by omega)
    have hBaseLe :
        egloEClock certScheduleBaseActual n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
          P_q * B_q * conResVScale hn M_dir RB2 R_bdy hm D₀ r k ≤
        egloEClock certScheduleBaseActual n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
          P_p * B_p * conResVScale hn M_dir RB2 R_bdy hm D₀ r k :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hExpMono
        (mul_nonneg (egloEClock_pos _ _ _).le (Real.rpow_pos_of_pos hLPos _).le)) hPMono hPq0
        (mul_nonneg (mul_nonneg (egloEClock_pos _ _ _).le (Real.rpow_pos_of_pos hLPos _).le) (Real.exp_pos _).le)) hBMono hBq0
        (mul_nonneg (mul_nonneg (mul_nonneg (egloEClock_pos _ _ _).le (Real.rpow_pos_of_pos hLPos _).le) (Real.exp_pos _).le) hPp0)) hVS0.le
    change egloEClock certScheduleBaseActual n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
        P_q * B_q * conResVScale hn M_dir RB2 R_bdy hm D₀ r k ≤
      conBeta0Inv * (egloEClock certScheduleBaseActual n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
        P_p * B_p * conResVScale hn M_dir RB2 R_bdy hm D₀ r k * conBeta0Prod r k)
    have hRhs0 : 0 ≤ egloEClock certScheduleBaseActual n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
        P_p * B_p * conResVScale hn M_dir RB2 R_bdy hm D₀ r k :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (egloEClock_pos _ _ _).le
        (Real.rpow_pos_of_pos hLPos _).le) (Real.exp_pos _).le) hPp0) hBp0) hVS0.le
    calc _ ≤ egloEClock certScheduleBaseActual n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
            P_p * B_p * conResVScale hn M_dir RB2 R_bdy hm D₀ r k := hBaseLe
      _ = _ * 1 := (mul_one _).symm
      _ ≤ _ * (conBeta0Inv * conBeta0Prod r k) := mul_le_mul_of_nonneg_left hB0MulGe hRhs0
      _ = _ := by ring
  -- Reverse ratio bound for `conResBarrierExact ≤ conResFV * conResVScaleFull + conCg * conResGVVScaleFull`:
  have hPRat : P_p ≤ Real.exp (conK1Post q) ^ r.template.placedSlots.card * P_q := by
    dsimp only [P_p, P_q]
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg (n := n) k _) zero_le_one))
      fun i _ => by
        have h1 := (hAmpMono _ (concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i)))).2
        have hM := mul_le_mul_of_nonneg_right h1 (add_nonneg (concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))) zero_le_one)
        exact hM.trans_eq (by ring)
  have hBRat : B_p ≤ Real.exp (conK1Post q) ^ r.freeState1Count * B_q := by
    dsimp only [B_p, B_q]; unfold ConResIdx.freeState1Count
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (hBeta0 _ d) zero_le_one)) fun i _ => ?_
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun d _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (hBeta0 _ d) zero_le_one)) fun d _ => by
      have h1 := (hAmpMono _ (hBeta0 (band3RegionResCell (r.template.region i)) d)).2
      have hM := mul_le_mul_of_nonneg_right h1 (add_nonneg (hBeta0 (band3RegionResCell (r.template.region i)) d) zero_le_one)
      exact hM.trans_eq (by ring)
  have hExpRat : Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) ≤
      Real.exp (2 * conK2Post q) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) := by
    have hk2 : (k : ℝ) / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hnPos]
      have h1 : (k : ℝ) ≤ certMass * (n : ℝ) := le_trans (Nat.cast_le.mpr hkN) (Nat.floor_le (by unfold certMass; positivity))
      have h2 : certMass ≤ 2 := by unfold certMass; norm_num
      nlinarith
    have hK20 : 0 ≤ q.K2 := le_trans (by positivity) (show 0 ≤ q.K2 by unfold ScheduleBase.DEMParams.K2; have := q.Cstate_pos; have := certScheduleBaseActual.Cdir_pos; have := certScheduleBaseActual.huMax_ge1; positivity)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [conK2Post_pos q])
  have hFacLe : r.template.placedSlots.card + r.freeState1Count ≤ q.Mfac := conRes_fac_le_Mfac q hQD hMLe r
  have hPowExp : Real.exp (2 * conK2Post q) * (Real.exp (conK1Post q) ^ r.template.placedSlots.card * Real.exp (conK1Post q) ^ r.freeState1Count) ≤
      conPostAmpRatio q := by
    rw [← pow_add, ← Real.exp_nat_mul, ← Real.exp_add]
    unfold conPostAmpRatio
    apply Real.exp_le_exp.mpr
    have h1 : ((r.template.placedSlots.card + r.freeState1Count : ℕ) : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast hFacLe
    nlinarith [conK1Post_pos q]
  have hGPostLe : conResPostGVVScaleExact q hn M_dir RB2 R_bdy hm D₀ r k ≤
      conPostAmpRatio q * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k := by
    unfold conResPostGVVScaleExact conResGVVScaleFull; dsimp only
    have hLPos : 0 < egloL n := egloL_pos (by omega)
    change egloEClock certScheduleBaseActual n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
        P_p * B_p * conResVScale hn M_dir RB2 R_bdy hm D₀ r k * conBeta0Prod r k ≤
      conPostAmpRatio q * (egloEClock certScheduleBaseActual n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
        P_q * B_q * conResVScale hn M_dir RB2 R_bdy hm D₀ r k)
    have hLhs0 : 0 ≤ egloEClock certScheduleBaseActual n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
        P_p * B_p * conResVScale hn M_dir RB2 R_bdy hm D₀ r k :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (egloEClock_pos _ _ _).le
        (Real.rpow_pos_of_pos hLPos _).le) (Real.exp_pos _).le) hPp0) hBp0) hVS0.le
    refine le_trans (mul_le_of_le_one_right hLhs0 hB0B.2) ?_
    have hPre0 : 0 ≤ egloEClock certScheduleBaseActual n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
        (Real.exp (2 * conK2Post q) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ)))) :=
      mul_nonneg (mul_nonneg (egloEClock_pos _ _ _).le (Real.rpow_pos_of_pos hLPos _).le) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have hM := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hExpRat
        (mul_nonneg (egloEClock_pos _ _ _).le (Real.rpow_pos_of_pos hLPos _).le)) hPRat hPp0 hPre0)
        hBRat hBp0 (mul_nonneg hPre0 (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) hPq0))) hVS0.le
    have hBaseQ0 : 0 ≤ egloEClock certScheduleBaseActual n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
        P_q * B_q * conResVScale hn M_dir RB2 R_bdy hm D₀ r k :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (egloEClock_pos _ _ _).le
        (Real.rpow_pos_of_pos hLPos _).le) (Real.exp_pos _).le) hPq0) hBq0) hVS0.le
    calc _ ≤ _ := hM
      _ = (Real.exp (2 * conK2Post q) * (Real.exp (conK1Post q) ^ r.template.placedSlots.card * Real.exp (conK1Post q) ^ r.freeState1Count)) *
            (egloEClock certScheduleBaseActual n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
              P_q * B_q * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) := by ring
      _ ≤ conPostAmpRatio q * _ := mul_le_mul_of_nonneg_right hPowExp hBaseQ0
  refine ⟨hWPos, hFullLeW, ?_⟩
  unfold conResBarrierExact conResVScaleExact conResWCrit conCg
  have hVSFull0 : 0 ≤ conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := by
    unfold conResVScaleFull
    exact mul_nonneg (mul_nonneg hVS0.le (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg _ _))
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hBeta0 _ _)
  have hTerm1 : conResFV n k * (conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k * conBeta0Prod r k) ≤
      conResFV n k * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hVSFull0 hB0B.2) (Real.rpow_nonneg (egloEClock_pos _ _ _).le _)
  have hTerm2 : 2 * (conBeta0Inv * conResPostGVVScaleExact q hn M_dir RB2 R_bdy hm D₀ r k) ≤
      2 * conBeta0Inv * conPostAmpRatio q * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k := by
    have := mul_le_mul_of_nonneg_left hGPostLe (show 0 ≤ 2 * conBeta0Inv by have := conBeta0Inv_pos; positivity)
    linarith
  linarith

/-- **UNIVERSAL UNCONDITIONAL SCALE-TO-WINDOW RATIO (`conResVScale_le_wCrit_mul`)**:
    For EVERY `r`, EVERY `k' ≤ j ≤ N`, `conResVScale r j ≤ (egloL n)^{3 M_fac} * n^{η₁ / 4} * conResWCrit q r k'`!
    (Holds unconditionally with ZERO `1 / ρ` or `1 / β₁` dependence!) -/
theorem conResVScale_le_wCrit_mul (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 R_bdy m_micro D₀ M : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hm : 0 < m_micro) (hMLe : M ≤ certScheduleBaseActual.Mstk)
    {k' j : ℕ} (hk'j : k' ≤ j) (hk'N : k' ≤ Nat.floor (certMass * (n : ℝ)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) :
    let hn : 0 < n := by omega
    conResVScale hn M_dir RB2 R_bdy hm D₀ r j ≤
      ((egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (certScheduleBaseActual.eta1 / 4)) *
        conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k' := by
  intro hn
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLPos : 0 < egloL n := egloL_pos (by omega)
  have hQMono : conResVScale hn M_dir RB2 R_bdy hm D₀ r j ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k' := by
    unfold conResVScale
    have hFl := conResGeoFloor_pos hn3 r
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_)
      (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card])
        (Finset.prod_nonneg fun _ _ => by positivity))
    unfold concreteQSlCell concreteQSlHatGen
    apply Real.exp_le_exp.mpr
    have hAlphaMono : concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0
        certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k' (band3RegionResCell (r.template.region i)) ≤
      concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0
        certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j (band3RegionResCell (r.template.region i)) := by
      unfold concreteAlphaTotGen
      have h1 : (∑ s ∈ Finset.range k', ∫ u in (0 : ℝ)..(1 / (n : ℝ)),
            concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
              (certStageOfStep n) hn certScheduleBaseActual.R0 M_dir RB2 s (band3RegionResCell (r.template.region i)) u) ≤
          ∑ s ∈ Finset.range j, ∫ u in (0 : ℝ)..(1 / (n : ℝ)),
            concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
              (certStageOfStep n) hn certScheduleBaseActual.R0 M_dir RB2 s (band3RegionResCell (r.template.region i)) u :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk'j) fun s _ _ =>
          intervalIntegral.integral_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
            fun x hx => concreteAlphaDiscDerivBarStepGen_nonneg _ _ _ _ hn _ _ _ s _ hx.1
      have h2 : 20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 * ((k' : ℝ) / (n : ℝ)) ≤
          20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 * ((j : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk'j) hnPos.le)
          (by have := certScheduleBaseActual.C0_pos; have := certScheduleBaseActual.huMax_ge1; have := certScheduleBaseActual.eta1_pos; positivity)
      linarith
    have := mul_le_mul_of_nonneg_right hAlphaMono hLogPos.le
    linarith
  have hB0B := conBeta0Prod_bounds hn hM hDiv80k hMSize hnSize hMLe hk'N r
  have hB0MulGe : 1 ≤ conBeta0Inv * conBeta0Prod r k' := by
    unfold conBeta0Inv; rw [one_div_mul_eq_div, one_le_div (pow_pos conBeta0Lo_pos _)]; exact hB0B.1
  have hEClockLo : (n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 4)) ≤ egloEClock certScheduleBaseActual n k' :=
    (egloEClock_bounds certScheduleBaseActual (by omega : 1 < n) le_rfl (by simpa [certScheduleBaseActual] using hk'N)).1
  have hBeta0 : ∀ (c : PaperRefinedCell certScheduleBaseActual.R0) (d : PaperBand1DirIdx certScheduleBaseActual.R0), 0 ≤ concreteBeta1Cell M_dir n k' c d := fun c d => by
    unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
  have hPGe1 : 1 ≤ ∏ i ∈ r.template.placedSlots,
      localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k' (band3RegionResCell (r.template.region i))) *
        (concreteRhoCell n k' (band3RegionResCell (r.template.region i)) + 1) :=
    real_one_le_prod_con fun i _ => by
      have h1 := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteRhoCell_nonneg (n := n) k' (band3RegionResCell (r.template.region i)))).1
      have h2 := concreteRhoCell_nonneg (n := n) k' (band3RegionResCell (r.template.region i))
      nlinarith
  have hBGe1 : 1 ≤ ∏ i ∈ r.freeOpenSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k' (band3RegionResCell (r.template.region i)) d) *
          (concreteBeta1Cell M_dir n k' (band3RegionResCell (r.template.region i)) d + 1) :=
    real_one_le_prod_con fun i _ => real_one_le_prod_con fun d _ => by
      have h1 := (localAmp_bounds (conK1Post_pos q).le hLogPos (hBeta0 (band3RegionResCell (r.template.region i)) d)).1
      have h2 := hBeta0 (band3RegionResCell (r.template.region i)) d
      nlinarith
  have hExpGe1 : 1 ≤ Real.exp (conK2Post q * ((k' : ℝ) / (n : ℝ))) :=
    Real.one_le_exp (mul_nonneg (conK2Post_pos q).le (by positivity))
  have hVS0 := conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r k'
  have hWGe : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 4)) *
      conResVScale hn M_dir RB2 R_bdy hm D₀ r k' ≤ conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k' := by
    unfold conResWCrit conResPostGVVScaleExact
    have hPre : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 4)) ≤
        egloEClock certScheduleBaseActual n k' * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hEClockLo (Real.rpow_pos_of_pos hLPos _).le
    let P_k' := ∏ i ∈ r.template.placedSlots,
      localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k' (band3RegionResCell (r.template.region i))) *
        (concreteRhoCell n k' (band3RegionResCell (r.template.region i)) + 1)
    let B_k' := ∏ i ∈ r.freeOpenSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k' (band3RegionResCell (r.template.region i)) d) *
          (concreteBeta1Cell M_dir n k' (band3RegionResCell (r.template.region i)) d + 1)
    have hProdGe1 : 1 ≤ Real.exp (conK2Post q * ((k' : ℝ) / (n : ℝ))) * P_k' * B_k' * (conBeta0Inv * conBeta0Prod r k') := by
      have h1 : 1 ≤ Real.exp (conK2Post q * ((k' : ℝ) / (n : ℝ))) * P_k' := by nlinarith [hExpGe1, hPGe1]
      have h2 : 1 ≤ Real.exp (conK2Post q * ((k' : ℝ) / (n : ℝ))) * P_k' * B_k' := by nlinarith [h1, hBGe1]
      nlinarith [h2, hB0MulGe]
    have hMul := mul_le_mul hPre hProdGe1 zero_le_one (mul_nonneg (egloEClock_pos _ _ _).le (Real.rpow_pos_of_pos hLPos _).le)
    have hMulV := mul_le_mul_of_nonneg_right hMul hVS0.le
    calc _ = ((egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 4)) * 1) *
            conResVScale hn M_dir RB2 R_bdy hm D₀ r k' := by ring
      _ ≤ _ := hMulV
      _ = _ := by ring
  have hInv : ((egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (certScheduleBaseActual.eta1 / 4)) *
      ((egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 4))) = 1 := by
    rw [show (egloL n) ^ (3 * q.Mfac) = (egloL n) ^ ((3 * (q.Mfac : ℝ))) by
          rw [show (3 * (q.Mfac : ℝ)) = ((3 * q.Mfac : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast],
        show ((egloL n) ^ (3 * (q.Mfac : ℝ)) * (n : ℝ) ^ (certScheduleBaseActual.eta1 / 4)) *
          ((egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 4))) =
          ((egloL n) ^ (3 * (q.Mfac : ℝ)) * (egloL n) ^ (-(3 * (q.Mfac : ℝ)))) *
          ((n : ℝ) ^ (certScheduleBaseActual.eta1 / 4) * (n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 4))) by ring,
        ← Real.rpow_add hLPos, ← Real.rpow_add hnPos, add_neg_cancel, add_neg_cancel, Real.rpow_zero, Real.rpow_zero, mul_one]
  calc conResVScale hn M_dir RB2 R_bdy hm D₀ r j
      ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k' := hQMono
    _ = ((egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (certScheduleBaseActual.eta1 / 4)) *
          ((egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 4)) *
            conResVScale hn M_dir RB2 R_bdy hm D₀ r k') := by rw [← mul_assoc, hInv, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hWGe (by positivity)

/-- Exact `conResPostZProc` value identities: at `k_act`, at any unretired `k ≥ k_act`, and one-step increment! -/
lemma conResPostZProc_identities (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (sgn : Bool) :
    let N := Nat.floor (certMass * (n : ℝ))
    let k_act := conResKAct (N := N) q r
    let Z := fun (_ : Unit) => conResPostZProc q hn M_dir RB2 R_bdy hm D₀ r sgn
    let G := fun k st => conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn k st
    (∀ ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0),
      liftPrefixProc Z () k_act ω =
        if conResRetired r k_act (ω ⟨k_act, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩) then
          -conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k_act
        else G k_act (ω ⟨k_act, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩)) ∧
    (∀ (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)),
      k_act ≤ k.1 →
      (∀ m : Fin (k.1 + 1), ¬ conResRetired r m.1 (pref m)) →
      conResPostZProc q hn M_dir RB2 R_bdy hm D₀ r sgn k pref = G k.1 (pref (Fin.last k.1))) ∧
    (∀ (j : ℕ) (hj : j < N) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)),
      k_act ≤ j →
      liftPrefixProc Z () (j + 1) ω - liftPrefixProc Z () j ω =
        if ¬ conResRetired r k_act (ω ⟨k_act, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩) ∧
            j + 1 < prefixStop (conResFullRetireRule (N := N) r) ω then
          G (j + 1) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) - G j (ω ⟨j, Nat.lt_succ_of_lt hj⟩)
        else 0) := by
  intro N k_act Z G
  have hkActLeN : k_act ≤ N := conResKAct_le_N q r
  refine ⟨?_, ?_, ?_⟩
  · intro ω
    unfold liftPrefixProc Z conResPostZProc
    rw [dif_pos hkActLeN, dif_pos le_rfl]
    have hZero : retiredFrozenPrefProc k_act (conResFullRetireRule (N := N) r)
        (fun j pj => G j.1 (pj (Fin.last j.1))) ⟨k_act, Nat.lt_succ_of_le hkActLeN⟩
        (pathPrefix ω ⟨k_act, Nat.lt_succ_of_le hkActLeN⟩) = 0 := by
      unfold retiredFrozenPrefProc
      exact Finset.sum_eq_zero fun i _ => if_neg (fun h => not_le_of_gt i.2 h.1)
    dsimp only [pathPrefix, k_act, G, N] at hZero ⊢; rw [hZero, add_zero]
    by_cases hR : conResRetired r (conResKAct (N := Nat.floor (certMass * (n : ℝ))) q r)
        (ω ⟨conResKAct (N := Nat.floor (certMass * (n : ℝ))) q r, Nat.lt_succ_of_le hkActLeN⟩)
    · simp only [hR, ↓reduceIte]
    · simp only [hR, ↓reduceIte]
  · intro k pref hkAct hAllNotRet
    unfold conResPostZProc
    rw [dif_pos hkAct, if_neg (hAllNotRet ⟨k_act, Nat.lt_succ_of_le hkAct⟩)]
    have hSumEq : retiredFrozenPrefProc k_act (conResFullRetireRule (N := N) r)
        (fun j pj => G j.1 (pj (Fin.last j.1))) k pref =
        G k.1 (pref (Fin.last k.1)) - G k_act (pref ⟨k_act, Nat.lt_succ_of_le hkAct⟩) := by
      unfold retiredFrozenPrefProc
      have hTerm : ∀ i : Fin k.1,
          (if k_act ≤ i.1 ∧
              ¬ ∃ m : Fin (i.1 + 2),
                conResFullRetireRule (N := N) r ⟨m.1, by have := m.2; have := i.2; have := k.2; omega⟩
                  (restrictPref pref (m := m.1) (by have := m.2; have := i.2; omega)) then
            G (i.1 + 1) (restrictPref pref (m := i.1 + 1) i.2 (Fin.last (i.1 + 1))) -
            G i.1 (restrictPref pref (m := i.1) i.2.le (Fin.last i.1))
          else 0) =
          if k_act ≤ i.1 then
            G (i.1 + 1) (pref ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) - G i.1 (pref ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          else 0 := fun i => by
        have hNoEx : ¬ ∃ m : Fin (i.1 + 2),
            conResFullRetireRule (N := N) r ⟨m.1, by have := m.2; have := i.2; have := k.2; omega⟩
              (restrictPref pref (m := m.1) (by have := m.2; have := i.2; omega)) := by
          rintro ⟨m, hm⟩
          exact hAllNotRet ⟨m.1, by have := m.2; have := i.2; omega⟩ hm
        by_cases hge : k_act ≤ i.1
        · rw [if_pos ⟨hge, hNoEx⟩, if_pos hge]; rfl
        · rw [if_neg (fun h => hge h.1), if_neg hge]
      simp_rw [hTerm]
      let f : ℕ → ℝ := fun t => if ht : t ≤ k.1 then G t (pref ⟨t, Nat.lt_succ_of_le ht⟩) else 0
      have hRange : (∑ i : Fin k.1, if k_act ≤ i.1 then
            G (i.1 + 1) (pref ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) - G i.1 (pref ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          else 0) = ∑ i ∈ Finset.Ico k_act k.1, (f (i + 1) - f i) := by
        have hEqF : (∑ i : Fin k.1, if k_act ≤ i.1 then
            G (i.1 + 1) (pref ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) - G i.1 (pref ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          else 0) = ∑ i : Fin k.1, if k_act ≤ i.1 then f (i.1 + 1) - f i.1 else 0 :=
          Finset.sum_congr rfl fun i _ => by dsimp only [f]; rw [dif_pos (Nat.succ_le_of_lt i.2), dif_pos i.2.le]
        rw [hEqF, Fin.sum_univ_eq_sum_range (fun i => if k_act ≤ i then f (i + 1) - f i else 0)]
        rw [← Finset.sum_range_add_sum_Ico _ hkAct]
        have hHead0 : ∑ i ∈ Finset.range k_act, (if k_act ≤ i then f (i + 1) - f i else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => if_neg (not_le.mpr (Finset.mem_range.mp hi))
        rw [hHead0, zero_add]
        exact Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_Ico.mp hi).1
      rw [hRange]
      have hTele := Finset.sum_range_add_sum_Ico (fun i => f (i + 1) - f i) hkAct
      rw [Finset.sum_range_sub f k_act, Finset.sum_range_sub f k.1] at hTele
      have hEq1 : ∑ i ∈ Finset.Ico k_act k.1, (f (i + 1) - f i) = f k.1 - f k_act := by linarith
      rw [hEq1]; dsimp only [f]; rw [dif_pos le_rfl, dif_pos hkAct]; rfl
    rw [hSumEq]; ring
  · intro j hj ω hkActJ
    have hj1N : j + 1 ≤ N := hj
    have hjN : j ≤ N := hj.le
    unfold liftPrefixProc Z conResPostZProc
    rw [dif_pos hj1N, dif_pos hjN, dif_pos (le_trans hkActJ (Nat.le_succ j)), dif_pos hkActJ]
    dsimp only [pathPrefix, k_act, N]
    by_cases hRetAct : conResRetired r (conResKAct (N := Nat.floor (certMass * (n : ℝ))) q r)
        (ω ⟨conResKAct (N := Nat.floor (certMass * (n : ℝ))) q r, Nat.lt_succ_of_le hkActLeN⟩)
    · simp only [hRetAct, ↓reduceIte, sub_self, not_true_eq_false, false_and]
    · simp only [hRetAct, ↓reduceIte, not_false_eq_true, true_and]
      have hStep := liftPrefixProc_retiredFrozen_step k_act (conResFullRetireRule (N := N) r)
        (fun t pt => G t.1 (pt (Fin.last t.1))) j hj ω
      unfold liftPrefixProc at hStep
      rw [dif_pos hj1N, dif_pos hjN] at hStep
      have hSubEq :
          (G k_act (ω ⟨k_act, Nat.lt_succ_of_le hkActLeN⟩) +
            retiredFrozenPrefProc k_act (conResFullRetireRule (N := N) r)
              (fun t pt => G t.1 (pt (Fin.last t.1))) ⟨j + 1, Nat.succ_lt_succ hj⟩
              (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩)) -
          (G k_act (ω ⟨k_act, Nat.lt_succ_of_le hkActLeN⟩) +
            retiredFrozenPrefProc k_act (conResFullRetireRule (N := N) r)
              (fun t pt => G t.1 (pt (Fin.last t.1))) ⟨j, Nat.lt_succ_of_lt hj⟩
              (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩)) =
          retiredFrozenPrefProc k_act (conResFullRetireRule (N := N) r)
            (fun t pt => G t.1 (pt (Fin.last t.1))) ⟨j + 1, Nat.succ_lt_succ hj⟩
            (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) -
          retiredFrozenPrefProc k_act (conResFullRetireRule (N := N) r)
            (fun t pt => G t.1 (pt (Fin.last t.1))) ⟨j, Nat.lt_succ_of_lt hj⟩
            (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) := by ring
      change _ = _
      rw [hSubEq, hStep]
      by_cases hLt : j + 1 < prefixStop (conResFullRetireRule (N := N) r) ω
      · simp only [hkActJ, hLt, and_self, ↓reduceIte]; rfl
      · simp only [hLt, and_false, ↓reduceIte]

/-! ### 2. Tight Band-1 & Cell Rate Bounds, Turn-On Monotonicity, Barrier Step Lower Bound & Two-Regime Drift -/

/-- Exact pointwise continuum density-to-mass ratio bound: `unifiedStageDensityInc st p ≤ 165000 * unifiedStageMassReal st`. -/
lemma unifiedStageDensityInc_le_uMax_mul_mass (st : Fin 10594) (p : ℝ × ℝ) :
    unifiedStageDensityInc st p ≤ certScheduleBaseActual.uMax * unifiedStageMassReal st := by
  have hUMax : certScheduleBaseActual.uMax = 165000 := rfl
  rw [hUMax]
  unfold unifiedStageDensityInc unifiedStageDensityIncGen unifiedStageMassReal unifiedStageMassNum
  by_cases hBox : 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1
  · rw [if_pos hBox]
    by_cases hPh1 : st.1 < 10000
    · rw [if_pos hPh1, if_pos hPh1]
      split_ifs
      · unfold certScaleNum certScaleDen phase1SliceMassNum certMassDen; norm_num
      · unfold phase1SliceMassNum certMassDen; norm_num
    · rw [if_neg hPh1, if_neg hPh1]
      dsimp only
      split_ifs with hAct
      · have hs : st.1 - 10000 < 594 := by omega
        have hcxLt : Nat.floor (400 * p.1) < 400 :=
          (Nat.floor_lt (by linarith [hBox.1])).mpr (by push_cast; linarith [hBox.2.1])
        have hcyLt : Nat.floor (400 * p.2) < 400 :=
          (Nat.floor_lt (by linarith [hBox.2.2.1])).mpr (by push_cast; linarith [hBox.2.2.2])
        have hValLe : (gridTreeGet certValGrid (Nat.floor (400 * p.2)) (Nat.floor (400 * p.1)) : ℝ) ≤
            (certStageMass (st.1 - 10000) : ℝ) :=
          Nat.cast_le.mpr (selected_weight_le_stage_mass (st.1 - 10000)
            (Nat.floor (400 * p.2)) (Nat.floor (400 * p.1)) hs hcyLt hcxLt hAct)
        unfold certScaleNum certScaleDen certMassDen
        push_cast
        have hCoef : (1999 : ℝ) / 2000 / 10000 ≤ 165000 * (1999 / 3200000000000 : ℝ) := by norm_num
        calc ((1999 : ℝ) / 2000) * ((gridTreeGet certValGrid (Nat.floor (400 * p.2)) (Nat.floor (400 * p.1)) : ℝ) / 10000)
            = ((1999 : ℝ) / 2000 / 10000) * (gridTreeGet certValGrid (Nat.floor (400 * p.2)) (Nat.floor (400 * p.1)) : ℝ) := by ring
          _ ≤ (165000 * (1999 / 3200000000000 : ℝ)) * (certStageMass (st.1 - 10000) : ℝ) :=
              mul_le_mul hCoef hValLe (Nat.cast_nonneg _) (by norm_num)
          _ = 165000 * (1999 * (certStageMass (st.1 - 10000) : ℝ) / 3200000000000) := by ring
      · positivity
  · rw [if_neg hBox]
    exact mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (by unfold certMassDen; norm_num))

/-- Tight `uMax` bound on `band1BarLambda` and `uMax + 1` bound on `band1TildeLambda`! -/
theorem band1TildeLambda_le_uMax_add_one (M_dir : ℕ) (st : Fin 10594) (d : ℤ × ℤ) (b : ℤ) :
    band1BarLambda M_dir st d b ≤ certScheduleBaseActual.uMax ∧
    band1TildeLambda M_dir st d b ≤ certScheduleBaseActual.uMax + 1 := by
  have hUMaxPos : (0 : ℝ) ≤ certScheduleBaseActual.uMax := by unfold certScheduleBaseActual; norm_num
  have hMassPos : 0 < unifiedStageMassReal st := unifiedStageMassReal_pos st
  have hBarLe : band1BarLambda M_dir st d b ≤ certScheduleBaseActual.uMax := by
    unfold band1BarLambda band1BarLambdaGen
    split_ifs with hM0
    · exact hUMaxPos
    · have hMR : (0 : ℝ) < (M_dir : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
      have hMem : (b : ℝ) / (M_dir : ℝ) ∈ band1BandInterval M_dir b :=
        ⟨le_rfl, div_lt_div_of_pos_right (by linarith) hMR⟩
      refine csSup_le ⟨_, ⟨(b : ℝ) / (M_dir : ℝ), hMem, rfl⟩⟩ ?_
      rintro v ⟨ξ, _, rfl⟩
      rw [div_le_iff₀ hMassPos]
      exact lambdaLine_le_of_le (mul_nonneg hUMaxPos hMassPos.le)
        (unifiedStageDensityInc_le_uMax_mul_mass st) d _ _
  refine ⟨hBarLe, ?_⟩
  unfold band1TildeLambda band1TildeLambdaGen; unfold band1BarLambda at hBarLe
  have hEpsLe : (1 / 100 : ℝ) * certEpsDir ≤ 1 := by unfold certEpsDir; norm_num
  linarith

/-- Sharp `Cdir / n` bound on EVERY `band1BlockTargetRate M_dir n j d.1 b` (`j ≤ N`)! -/
theorem band1BlockTargetRate_le_Cdir_div_n {R0 M_dir n : ℕ}
    (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    {j : ℕ} (hj : j ≤ Nat.floor (certMass * (n : ℝ)))
    (d : PaperBand1DirIdx R0) (b : ℤ) :
    band1BlockTargetRate M_dir n j d.1 b ≤ certScheduleBaseActual.Cdir / (n : ℝ) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hCapN := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k
    (fun d' hd' x y => (certM400_all_directions_pure d' hd' x y).1) hMSize hnSize d b
  have hCapJ : band1CumLoadStep M_dir n j d.1 b ≤ 2 - 0.45 * certEpsDir := by
    have hSub : band1CumLoadStep M_dir n j d.1 b ≤
        band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d.1 b := by
      unfold band1CumLoadStep band1CumLoadStepGen
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
          fun _ _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (by positivity)
    linarith [show (45 / 100 : ℝ) * certEpsDir = 0.45 * certEpsDir by ring]
  have hBtGe : 0.225 * certEpsDir ≤ band1BetaTotStep M_dir n j d.1 b :=
    betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) hCapJ
  have hBtPos : 0 < band1BetaTotStep M_dir n j d.1 b := lt_of_lt_of_le (by positivity) hBtGe
  have hTL := (band1TildeLambda_le_uMax_add_one M_dir (certStageOfStep n j) d.1 b).2
  unfold band1BlockTargetRate band1BlockTargetRateGen
  change band1TildeLambda M_dir (certStageOfStep n j) d.1 b /
      (band1BetaTotStep M_dir n j d.1 b * (n : ℝ)) ≤ certScheduleBaseActual.Cdir / (n : ℝ)
  rw [← div_div]
  refine div_le_div_of_nonneg_right ?_ hnPos.le
  have hUMaxPos : (0 : ℝ) ≤ certScheduleBaseActual.uMax + 1 := by unfold certScheduleBaseActual; norm_num
  calc band1TildeLambda M_dir (certStageOfStep n j) d.1 b / band1BetaTotStep M_dir n j d.1 b
      ≤ (certScheduleBaseActual.uMax + 1) / band1BetaTotStep M_dir n j d.1 b :=
        div_le_div_of_nonneg_right hTL hBtPos.le
    _ ≤ (certScheduleBaseActual.uMax + 1) / (0.225 * certEpsDir) :=
        div_le_div_of_nonneg_left hUMaxPos (by positivity) hBtGe
    _ ≤ 10 * (certScheduleBaseActual.uMax + 1) / certEpsDir := by
        rw [div_le_div_iff₀ (by positivity) hEpsPos]; nlinarith
    _ = certScheduleBaseActual.Cdir := rfl

/-- Every live active `(st, c)` has stage velocity `≥ certScheduleBaseActual.uMin = 1 / 10000`! -/
theorem unifiedStageCellVel_ge_uMin_of_live_stage {R0 : ℕ} (st : Fin 10594) (c : PaperRefinedCell R0)
    (hAct : match c.phase1Slice with
      | some j => st.1 = j.1
      | none => 150 ≤ c.coarseCell.2.1 ∧
          0 < gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1 ∧
          gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1 ≤ 594 ∧
          st.1 = 10000 + gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1 - 1) :
    certScheduleBaseActual.uMin ≤
      unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c := by
  have huMin : certScheduleBaseActual.uMin = 1 / 10000 := rfl
  rw [huMin]; unfold unifiedStageCellVelGen
  cases hSl : c.phase1Slice with
  | some j =>
    rw [hSl] at hAct
    have hLt : st.1 < 10000 := by rw [hAct]; exact j.2
    rw [dif_pos hLt, if_pos (congrArg some (Fin.ext hAct.symm))]
    norm_num
  | none =>
    rw [hSl] at hAct
    rcases hAct with ⟨h150, hStPos, hStLe, hStEq⟩
    have hGe : ¬ st.1 < 10000 := by omega
    rw [dif_neg hGe]
    dsimp only
    have hCond : 150 ≤ c.coarseCell.2.1 ∧
        gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1 = st.1 - 10000 + 1 := by
      exact ⟨h150, by omega⟩
    rw [if_pos hCond]
    have hs : st.1 - 10000 < 594 := by omega
    have hMassPos : (0 : ℝ) < (certStageMass (st.1 - 10000) : ℝ) := Nat.cast_pos.mpr (certStageMass_pos _ hs)
    have hMassLe : (certStageMass (st.1 - 10000) : ℝ) ≤ 1203648911 :=
      Nat.cast_le.mpr (certStageMass_le_total _ hs)
    have hValGe1 : (1 : ℝ) ≤ (gridTreeGet certValGrid c.coarseCell.2.1 c.coarseCell.1.1 : ℝ) := by
      exact_mod_cast certValGrid_pos_of_stage_pos c.coarseCell.2.1 c.coarseCell.1.1
        c.coarseCell.2.2 c.coarseCell.1.2 hStPos
    rw [div_le_div_iff₀ (by norm_num) hMassPos]
    calc 1 * (certStageMass (st.1 - 10000) : ℝ)
        ≤ 1203648911 := by rw [one_mul]; exact hMassLe
      _ ≤ 160000 * 1 * 10000 := by norm_num
      _ ≤ 160000 * (gridTreeGet certValGrid c.coarseCell.2.1 c.coarseCell.1.1 : ℝ) * 10000 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hValGe1 (by norm_num)) (by norm_num)

/-- Exact step-increment lower/upper bounds for `concreteRhoCell` on any live cell `c`:
    1. If `entryTick c < j ≤ N` (and `certMassDen ≤ n`), then `0 < concreteRhoCell n j c`.
    2. If `entryTick c ≤ j < N`, `2 * certMassDen ≤ n`, `Real.log n ≥ 40000`, and
       `concreteRhoCell n j c < 1 / (2 * Real.log n)`, then `j < exitTick c` and
       `p.uMin / n ≤ concreteRhoCell n (j + 1) c - concreteRhoCell n j c ≤ p.uMax / n`! -/
theorem concreteRhoCell_step_props {R0 n j : ℕ}
    (hnDen : 2 * certMassDen ≤ n) (hLog40k : (40000 : ℝ) ≤ Real.log (n : ℝ))
    (hjN : j < Nat.floor (certMass * (n : ℝ)))
    (c : PaperRefinedCell R0) (hLive : paperRefinedCellIsLive R0 c) :
    let st := paperRefinedCellStage c hLive
    let tEnter := paperRefinedCellEntryTick n R0 c
    let tExit := paperRefinedCellExitTick n R0 c
    (tEnter = certTick (unifiedCumMassNum st.castSucc) n ∧
     tExit = certTick (unifiedCumMassNum st.succ) n) ∧
    (0 ≤ concreteRhoCell n (j + 1) c - concreteRhoCell n j c ∧
     concreteRhoCell n (j + 1) c - concreteRhoCell n j c ≤ certScheduleBaseActual.uMax / (n : ℝ)) ∧
    (tEnter < j → 0 < concreteRhoCell n j c) ∧
    (tEnter ≤ j → concreteRhoCell n j c < 1 / (2 * Real.log (n : ℝ)) →
      j < tExit ∧ certScheduleBaseActual.uMin / (n : ℝ) ≤ concreteRhoCell n (j + 1) c - concreteRhoCell n j c) := by
  intro st tEnter tExit
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by unfold certMassDen at hnDen; omega)
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith
  have hTickEq : tEnter = certTick (unifiedCumMassNum st.castSucc) n ∧
      tExit = certTick (unifiedCumMassNum st.succ) n :=
    ⟨paperRefinedCellEntryTick_eq_stageTick c hLive, paperRefinedCellExitTick_eq_stageTick c hLive⟩
  have hActSt : match c.phase1Slice with
      | some j1 => st.1 = j1.1
      | none => 150 ≤ c.coarseCell.2.1 ∧
          0 < gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1 ∧
          gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1 ≤ 594 ∧
          st.1 = 10000 + gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1 - 1 := by
    dsimp only [st, paperRefinedCellStage]
    cases hSl : c.phase1Slice with
    | some j1 => rfl
    | none =>
      unfold paperRefinedCellIsLive at hLive; rw [hSl] at hLive; dsimp only at hLive
      exact ⟨hLive.1, hLive.2.1, hLive.2.2, by dsimp only; have := hLive.2.2; omega⟩
  have huMinGe := unifiedStageCellVel_ge_uMin_of_live_stage st c hActSt
  have hDiffEq : ∀ t, concreteRhoCell n (t + 1) c - concreteRhoCell n t c =
      unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n t) c / (n : ℝ) := fun t => by
    unfold concreteRhoCell unifiedStepCellDensityGen
    rw [Finset.sum_range_succ]; ring
  have hStepBounds : 0 ≤ concreteRhoCell n (j + 1) c - concreteRhoCell n j c ∧
      concreteRhoCell n (j + 1) c - concreteRhoCell n j c ≤ certScheduleBaseActual.uMax / (n : ℝ) := by
    rw [hDiffEq j]
    refine ⟨div_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) hnPos.le,
      div_le_div_of_nonneg_right (le_trans (stage_cell_velocity_le _ c) (by unfold certScheduleBaseActual; norm_num)) hnPos.le⟩
  have hGap : tEnter + n / certMassDen ≤ tExit := by
    rw [hTickEq.1, hTickEq.2]; exact certStage_tick_gap_ge st n
  have hGap1 : 1 ≤ n / certMassDen := (Nat.le_div_iff_mul_le (by unfold certMassDen; omega)).mpr (by omega)
  have hPosOfGt : tEnter < j → 0 < concreteRhoCell n j c := fun hGt => by
    have hMem : tEnter ∈ Finset.range j := Finset.mem_range.mpr hGt
    have hLtN : tEnter < Nat.floor (certMass * (n : ℝ)) := lt_trans hGt hjN
    have hStAt : certStageOfStep n tEnter = st := by
      rw [certStageOfStep_eq_iff_window hLtN st, ← hTickEq.1, ← hTickEq.2]
      exact ⟨le_rfl, by omega⟩
    have hSingle : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n tEnter) c ≤
        ∑ t ∈ Finset.range j, unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n t) c :=
      Finset.single_le_sum (fun _ _ => unifiedStageCellVelGen_nonneg _ _ _ _ _) hMem
    rw [hStAt] at hSingle
    unfold concreteRhoCell unifiedStepCellDensityGen
    have huPos : 0 < certScheduleBaseActual.uMin := certScheduleBaseActual.huMin_pos
    exact mul_pos (by positivity) (lt_of_lt_of_le huPos (le_trans huMinGe hSingle))
  -- Total mass accumulated once `tExit ≤ j`: at least `1 / 40000 > 1 / (2 * ln n)`!
  have hFullMass : tExit ≤ j → (1 / 40000 : ℝ) ≤ concreteRhoCell n j c := fun hExitLe => by
    have hSub : Finset.Ico tEnter tExit ⊆ Finset.range j := fun t ht =>
      Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hExitLe)
    have hSumGe : ((tExit - tEnter : ℕ) : ℝ) *
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c ≤
        ∑ t ∈ Finset.range j, unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n t) c := by
      calc _ = ∑ _t ∈ Finset.Ico tEnter tExit,
              unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ = ∑ t ∈ Finset.Ico tEnter tExit,
              unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
                (certStageOfStep n t) c := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have htN : t < Nat.floor (certMass * (n : ℝ)) := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 (le_trans hExitLe hjN.le)
            have hEqSt : certStageOfStep n t = st := by
              rw [certStageOfStep_eq_iff_window htN st, ← hTickEq.1, ← hTickEq.2]
              exact Finset.mem_Ico.mp ht
            rw [hEqSt]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => unifiedStageCellVelGen_nonneg _ _ _ _ _
    -- Exact tick width lower bound: `(tExit - tEnter : ℝ) ≥ unifiedStageMassReal st * n - 1`!
    have hTickDiff : unifiedStageMassReal st * (n : ℝ) - 1 ≤ ((tExit - tEnter : ℕ) : ℝ) := by
      have hDenPos : 0 < certMassDen := by unfold certMassDen; omega
      have hDenR : (0 : ℝ) < (certMassDen : ℝ) := Nat.cast_pos.mpr hDenPos
      have hEnterLeExit : tEnter ≤ tExit := by omega
      rw [Nat.cast_sub hEnterLeExit, hTickEq.1, hTickEq.2]
      unfold certTick unifiedStageMassReal
      have hHiE : (((unifiedCumMassNum st.castSucc * n + certMassDen - 1) / certMassDen : ℕ) : ℝ) ≤
          ((unifiedCumMassNum st.castSucc : ℝ) * (n : ℝ) + (certMassDen : ℝ) - 1) / (certMassDen : ℝ) := by
        rw [le_div_iff₀ hDenR]
        have hMul := Nat.div_mul_le_self (unifiedCumMassNum st.castSucc * n + certMassDen - 1) certMassDen
        have hCast : (((unifiedCumMassNum st.castSucc * n + certMassDen - 1) / certMassDen : ℕ) : ℝ) * (certMassDen : ℝ) ≤
            ((unifiedCumMassNum st.castSucc * n + certMassDen - 1 : ℕ) : ℝ) := by exact_mod_cast hMul
        have hSub : ((unifiedCumMassNum st.castSucc * n + certMassDen - 1 : ℕ) : ℝ) =
            (unifiedCumMassNum st.castSucc : ℝ) * (n : ℝ) + (certMassDen : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul]; norm_num
        linarith
      have hLoS : ((unifiedCumMassNum st.succ : ℝ) * (n : ℝ)) / (certMassDen : ℝ) ≤
          (((unifiedCumMassNum st.succ * n + certMassDen - 1) / certMassDen : ℕ) : ℝ) := by
        rw [div_le_iff₀ hDenR]
        have hMod := Nat.div_add_mod (unifiedCumMassNum st.succ * n + certMassDen - 1) certMassDen
        rw [mul_comm] at hMod
        have hLt := Nat.mod_lt (unifiedCumMassNum st.succ * n + certMassDen - 1) hDenPos
        have hNat : unifiedCumMassNum st.succ * n ≤
            ((unifiedCumMassNum st.succ * n + certMassDen - 1) / certMassDen) * certMassDen := by omega
        exact_mod_cast hNat
      have hCumEq : (unifiedCumMassNum st.succ : ℝ) - (unifiedCumMassNum st.castSucc : ℝ) =
          (unifiedStageMassNum st : ℝ) := by
        have hS := unifiedCumMassNum_succ st
        have : (unifiedCumMassNum st.succ : ℝ) = (unifiedCumMassNum st.castSucc : ℝ) + (unifiedStageMassNum st : ℝ) := by
          exact_mod_cast hS
        linarith
      have hAlg : ((unifiedCumMassNum st.succ : ℝ) * (n : ℝ)) / (certMassDen : ℝ) -
          ((unifiedCumMassNum st.castSucc : ℝ) * (n : ℝ) + (certMassDen : ℝ) - 1) / (certMassDen : ℝ) =
          ((unifiedStageMassNum st : ℝ) / (certMassDen : ℝ)) * (n : ℝ) - 1 + 1 / (certMassDen : ℝ) := by
        rw [← hCumEq]; field_simp [hDenR.ne'] <;> ring
      linarith [show (0 : ℝ) < 1 / (certMassDen : ℝ) by positivity]
    -- Product `unifiedStageMassReal st * u(st, c) ≥ 1999 / 20000000 ≥ 1 / 12000`!
    have hProdGe : (1 / 12000 : ℝ) ≤ unifiedStageMassReal st *
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c := by
      unfold unifiedStageMassReal unifiedStageMassNum unifiedStageCellVelGen
      cases hSl : c.phase1Slice with
      | some j1 =>
        rw [hSl] at hActSt
        have hLt : st.1 < 10000 := by rw [hActSt]; exact j1.2
        rw [if_pos hLt, dif_pos hLt, if_pos (congrArg some (Fin.ext hActSt.symm))]
        unfold phase1SliceMassNum certMassDen; norm_num
      | none =>
        rw [hSl] at hActSt
        rcases hActSt with ⟨h150, hStPos, hStLe, hStEq⟩
        have hGe : ¬ st.1 < 10000 := by omega
        rw [if_neg hGe, dif_neg hGe]; dsimp only
        rw [if_pos ⟨h150, by omega⟩]
        have hs : st.1 - 10000 < 594 := by omega
        have hMassPos : (0 : ℝ) < (certStageMass (st.1 - 10000) : ℝ) := Nat.cast_pos.mpr (certStageMass_pos _ hs)
        have hVal1 : (1 : ℝ) ≤ (gridTreeGet certValGrid c.coarseCell.2.1 c.coarseCell.1.1 : ℝ) := by
          exact_mod_cast certValGrid_pos_of_stage_pos c.coarseCell.2.1 c.coarseCell.1.1
            c.coarseCell.2.2 c.coarseCell.1.2 hStPos
        unfold certMassDen; push_cast
        have hCancel : (1999 * (certStageMass (st.1 - 10000) : ℝ) / 3200000000000) *
            (160000 * (gridTreeGet certValGrid c.coarseCell.2.1 c.coarseCell.1.1 : ℝ) / (certStageMass (st.1 - 10000) : ℝ)) =
            (1999 / 20000000 : ℝ) * (gridTreeGet certValGrid c.coarseCell.2.1 c.coarseCell.1.1 : ℝ) := by
          field_simp [hMassPos.ne'] <;> ring
        rw [hCancel]; exact le_trans (by norm_num : (1 / 12000 : ℝ) ≤ (1999 / 20000000 : ℝ) * 1) (mul_le_mul_of_nonneg_left hVal1 (by norm_num))
    have huLe : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c ≤ 160000 :=
      stage_cell_velocity_le st c
    have huNN : 0 ≤ unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c :=
      unifiedStageCellVelGen_nonneg _ _ _ _ _
    have hDivSmall : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c / (n : ℝ) ≤
        (1 / 24000 : ℝ) := by
      rw [div_le_iff₀ hnPos]
      have hnBig : (6400000000000 : ℝ) ≤ (n : ℝ) := by unfold certMassDen at hnDen; exact_mod_cast hnDen
      nlinarith
    have hFinal : (1 / 40000 : ℝ) ≤ (1 / (n : ℝ)) * (((tExit - tEnter : ℕ) : ℝ) *
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c) := by
      have hM := mul_le_mul_of_nonneg_right hTickDiff huNN
      have hM2 := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      have hEq : (1 / (n : ℝ)) * ((unifiedStageMassReal st * (n : ℝ) - 1) *
          unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c) =
          unifiedStageMassReal st *
            unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c -
          unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c / (n : ℝ) := by
        field_simp [hnPos.ne'] <;> ring
      linarith
    unfold concreteRhoCell unifiedStepCellDensityGen
    exact le_trans hFinal (mul_le_mul_of_nonneg_left hSumGe (by positivity))
  refine ⟨hTickEq, hStepBounds, hPosOfGt, fun hGe hSmall => ?_⟩
  have hLtExit : j < tExit := by
    by_contra hNot
    have hExitLe : tExit ≤ j := not_lt.mp hNot
    have hFull := hFullMass hExitLe
    have hSmall80k : 1 / (2 * Real.log (n : ℝ)) ≤ (1 / 80000 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hStJ : certStageOfStep n j = st := by
    rw [certStageOfStep_eq_iff_window hjN st, ← hTickEq.1, ← hTickEq.2]
    exact ⟨hGe, hLtExit⟩
  refine ⟨hLtExit, ?_⟩
  rw [hDiffEq j, hStJ]
  exact div_le_div_of_nonneg_right huMinGe hnPos.le

/-- Monotone helper functions on `u ≥ 0` giving exact step bounds on `beta1Of u` and `beta0Of u`! -/
private lemma beta1Of_monotone_aux {u₁ u₂ : ℝ} (h0 : 0 ≤ u₁) (h12 : u₁ ≤ u₂) :
    beta1Of u₂ - beta1Of u₁ ≤ band1Cap u₁ - band1Cap u₂ ∧
    -(band1Cap u₁ - band1Cap u₂) ≤ beta1Of u₂ - beta1Of u₁ ∧
    (u₂ ≤ 1 / 4 → 0.55 * (band1Cap u₁ - band1Cap u₂) ≤ beta1Of u₂ - beta1Of u₁) ∧
    (u₂ ≤ 1 → beta1Of u₁ ≤ beta1Of u₂) := by
  have hDerivB1 : ∀ u, HasDerivAt beta1Of ((1 - u) * Real.exp (-u)) u := fun u => by
    have h1 : HasDerivAt (fun x : ℝ => x * Real.exp (-x)) (1 * Real.exp (-u) + u * (Real.exp (-u) * (-1))) u :=
      (hasDerivAt_id u).mul ((hasDerivAt_id u).neg.exp)
    exact h1.congr_deriv (by ring)
  have hDerivCap : ∀ u, HasDerivAt band1Cap (-(1 + u) * Real.exp (-u)) u := fun u => by
    have h1 : HasDerivAt (fun x : ℝ => (2 + x) * Real.exp (-x))
        ((0 + 1) * Real.exp (-u) + (2 + u) * (Real.exp (-u) * (-1))) u :=
      ((hasDerivAt_const u (2 : ℝ)).add (hasDerivAt_id u)).mul ((hasDerivAt_id u).neg.exp)
    exact h1.congr_deriv (by ring)
  have hAnti1 : AntitoneOn (fun u => beta1Of u + band1Cap u) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u _ => ((hDerivB1 u).add (hDerivCap u)).continuousAt.continuousWithinAt)
      (fun u _ => ((hDerivB1 u).add (hDerivCap u)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hD : deriv (fun x => beta1Of x + band1Cap x) u = (1 - u) * Real.exp (-u) + -(1 + u) * Real.exp (-u) :=
          ((hDerivB1 u).add (hDerivCap u)).deriv
        rw [hD]
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        have : (1 - u) * Real.exp (-u) + -(1 + u) * Real.exp (-u) = -2 * u * Real.exp (-u) := by ring
        rw [this]; nlinarith [Real.exp_pos (-u)])
  have hMono2 : MonotoneOn (fun u => beta1Of u - band1Cap u) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => ((hDerivB1 u).sub (hDerivCap u)).continuousAt.continuousWithinAt)
      (fun u _ => ((hDerivB1 u).sub (hDerivCap u)).differentiableAt.differentiableWithinAt)
      (fun u _ => by
        have hD : deriv (fun x => beta1Of x - band1Cap x) u = (1 - u) * Real.exp (-u) - -(1 + u) * Real.exp (-u) :=
          ((hDerivB1 u).sub (hDerivCap u)).deriv
        rw [hD]
        have : (1 - u) * Real.exp (-u) - -(1 + u) * Real.exp (-u) = 2 * Real.exp (-u) := by ring
        rw [this]; positivity)
  have hMono3 : MonotoneOn (fun u => beta1Of u + 0.55 * band1Cap u) (Set.Icc 0 (1 / 4)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
      (fun u _ => ((hDerivB1 u).add ((hDerivCap u).const_mul 0.55)).continuousAt.continuousWithinAt)
      (fun u _ => ((hDerivB1 u).add ((hDerivCap u).const_mul 0.55)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hD : deriv (fun x => beta1Of x + 0.55 * band1Cap x) u = (1 - u) * Real.exp (-u) + 0.55 * (-(1 + u) * Real.exp (-u)) :=
          ((hDerivB1 u).add ((hDerivCap u).const_mul 0.55)).deriv
        rw [hD]
        have huI : 0 ≤ u ∧ u ≤ 1 / 4 := by
          rw [interior_Icc] at hu; exact ⟨hu.1.le, hu.2.le⟩
        have : (1 - u) * Real.exp (-u) + 0.55 * (-(1 + u) * Real.exp (-u)) = (0.45 - 1.55 * u) * Real.exp (-u) := by ring
        rw [this]; exact mul_nonneg (by linarith) (Real.exp_pos _).le)
  have hMono4 : MonotoneOn beta1Of (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun u _ => (hDerivB1 u).continuousAt.continuousWithinAt)
      (fun u _ => (hDerivB1 u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hDerivB1 u).deriv]
        rw [interior_Icc] at hu
        exact mul_nonneg (by linarith [hu.2]) (Real.exp_pos _).le)
  have h1 := hAnti1 h0 (le_trans h0 h12) h12
  have h2 := hMono2 h0 (le_trans h0 h12) h12
  refine ⟨by linarith, by linarith, fun hu2 => ?_, fun hu2 => hMono4 ⟨h0, by linarith⟩ ⟨by linarith, hu2⟩ h12⟩
  have h3 := hMono3 ⟨h0, by linarith⟩ ⟨by linarith, hu2⟩ h12
  linarith

set_option maxHeartbeats 800000 in
/-- Exact `n`-independent `beta1Of` step monotonicity, kink-free `localAmp` monotonicity, and
    small-turn-on slope `≥ 0.005 * epsDir / n` for ALL `j < N`! -/
theorem band1Beta1_step_props (q : certScheduleBaseActual.DEMParams)
    {R0 M_dir n j : ℕ} (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hLogBig : max 16 (Real.exp (10 / (0.45 * certEpsDir))) ≤ Real.log (n : ℝ))
    (hnRate : 8 * (certScheduleBaseActual.uMax + 1) ≤ (0.225 * certEpsDir) * (n : ℝ))
    (hnLogRate : 2 * (certScheduleBaseActual.uMax + 1) * Real.log (n : ℝ) ≤ (n : ℝ))
    (hjN : j < Nat.floor (certMass * (n : ℝ)))
    (c : PaperRefinedCell R0) (d : PaperBand1DirIdx R0) :
    let β0 := concreteBeta1Cell M_dir n j c d
    let β1 := concreteBeta1Cell M_dir n (j + 1) c d
    let b0 := band1Beta0Step M_dir n j d.1 (c.band1Band d)
    let b1 := band1Beta0Step M_dir n (j + 1) d.1 (c.band1Band d)
    let rD := band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
    (0 < j → 0 < β0) ∧
    (-(certScheduleBaseActual.uMax + 1) / (n : ℝ) ≤ β1 - β0 ∧
     β1 - β0 ≤ (certScheduleBaseActual.uMax + 1) / (n : ℝ)) ∧
    localAmp (conK1Post q) (Real.log (n : ℝ)) β0 ≤ localAmp (conK1Post q) (Real.log (n : ℝ)) β1 ∧
    Real.exp (-(rD + ((certScheduleBaseActual.uMax + 1) / (n : ℝ)) ^ 2 / (0.225 * certEpsDir) ^ 3)) * b0 ≤ b1 ∧
    (β0 < 1 / (2 * Real.log (n : ℝ)) →
      0.005 * certScheduleBaseActual.epsDir / (n : ℝ) ≤ β1 - β0 ∧
      β1 < 1 / Real.log (n : ℝ)) := by
  intro β0 β1 b0 b1 rD
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) (le_trans (le_max_left _ _) hLogBig)
  have hExpULo : Real.exp (10 / (0.45 * certEpsDir)) ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hLogBig
  set b := c.band1Band d
  set Λ0 := band1CumLoadStep M_dir n j d.1 b
  set Λ1 := band1CumLoadStep M_dir n (j + 1) d.1 b
  set ΔΛ := band1TildeLambda M_dir (certStageOfStep n j) d.1 b / (n : ℝ)
  have hΛStep : Λ1 = Λ0 + ΔΛ := by
    dsimp only [Λ0, Λ1, ΔΛ]; unfold band1CumLoadStep band1CumLoadStepGen band1TildeLambda
    rw [Finset.sum_range_succ]; ring
  have hΔPos : 0 < ΔΛ := div_pos (band1TildeLambdaGen_pos _ _ _ _ _ _) hnPos
  have hΔLo : (1 / 100 : ℝ) * certEpsDir / (n : ℝ) ≤ ΔΛ :=
    div_le_div_of_nonneg_right (band1TildeLambdaGen_ge_slack _ _ _ _ _ _) hnPos.le
  have hΔHi : ΔΛ ≤ (certScheduleBaseActual.uMax + 1) / (n : ℝ) :=
    div_le_div_of_nonneg_right (band1TildeLambda_le_uMax_add_one M_dir (certStageOfStep n j) d.1 b).2 hnPos.le
  have hCapN := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k
    (fun d' hd' x y => (certM400_all_directions_pure d' hd' x y).1) hMSize hnSize d b
  have hCap1 : Λ1 ≤ 2 - 0.45 * certEpsDir := by
    have hSub : Λ1 ≤ band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d.1 b := by
      dsimp only [Λ1]; unfold band1CumLoadStep band1CumLoadStepGen
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjN)
          fun _ _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (by positivity)
    linarith [show (45 / 100 : ℝ) * certEpsDir = 0.45 * certEpsDir by ring]
  have hΛ0NN : 0 ≤ Λ0 := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
  have hΛ0Cap : Λ0 ≤ 2 - 0.45 * certEpsDir := by linarith
  have hSpec0 := band1ParamOfLoad_spec hΛ0NN (by linarith : Λ0 < 2)
  have hSpec1 := band1ParamOfLoad_spec (by linarith : 0 ≤ Λ1) (by linarith : Λ1 < 2)
  set u0 := band1ParamOfLoad Λ0
  set u1 := band1ParamOfLoad Λ1
  have hu01 : u0 ≤ u1 := by
    by_contra hGt; push Not at hGt
    have hA := band1Cap_strictAntiOn hSpec1.1 hSpec0.1 hGt
    linarith [hSpec0.2, hSpec1.2]
  have hCapDiff : band1Cap u0 - band1Cap u1 = ΔΛ := by linarith [hSpec0.2, hSpec1.2, hΛStep]
  have hu1Le : u1 ≤ 10 / (0.45 * certEpsDir) := by
    have hCapLo : 0.45 * certEpsDir ≤ (2 + u1) * Real.exp (-u1) := by
      have := hSpec1.2; unfold band1Cap at this; linarith
    have hExpHalf : (1 + u1 / 2) ^ 2 ≤ Real.exp u1 := by
      have h1 : 1 + u1 / 2 ≤ Real.exp (u1 / 2) := by linarith [Real.add_one_le_exp (u1 / 2)]
      have hSq := pow_le_pow_left₀ (by linarith [hSpec1.1]) h1 2
      have hE2 : (Real.exp (u1 / 2)) ^ 2 = Real.exp u1 := by rw [sq, ← Real.exp_add]; congr 1; ring
      linarith
    have hPos2u : 0 < 2 + u1 := by linarith [hSpec1.1]
    have hExpInv : Real.exp (-u1) ≤ 1 / ((1 + u1 / 2) ^ 2) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (sq_pos_of_pos (by linarith only [hSpec1.1])) hExpHalf
    have hUp : (2 + u1) * Real.exp (-u1) ≤ 4 / (2 + u1) :=
      calc (2 + u1) * Real.exp (-u1) ≤ (2 + u1) * (1 / ((1 + u1 / 2) ^ 2)) :=
            mul_le_mul_of_nonneg_left hExpInv hPos2u.le
        _ = 4 / (2 + u1) := by field_simp [hPos2u.ne'] <;> ring
    rw [le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ hPos2u).mp (le_trans hCapLo hUp)
    linarith
  have hMono := beta1Of_monotone_aux hSpec0.1 hu01
  have hB0Eq : β0 = beta1Of u0 := rfl
  have hB1Eq : β1 = beta1Of u1 := rfl
  have hBt0Ge : 0.225 * certEpsDir ≤ betaTotOf u0 := betaTotOf_band1ParamOfLoad_ge_of_cap hΛ0NN hΛ0Cap
  have hBt1Ge : 0.225 * certEpsDir ≤ betaTotOf u1 := betaTotOf_band1ParamOfLoad_ge_of_cap (by linarith) hCap1
  have hduLe : u1 - u0 ≤ ΔΛ / betaTotOf u1 := by
    have hDerivCap : ∀ u, HasDerivAt band1Cap (-betaTotOf u) u := fun u => by
      have h1 : HasDerivAt (fun x : ℝ => (2 + x) * Real.exp (-x))
          ((0 + 1) * Real.exp (-u) + (2 + u) * (Real.exp (-u) * (-1))) u :=
        ((hasDerivAt_const u (2 : ℝ)).add (hasDerivAt_id u)).mul ((hasDerivAt_id u).neg.exp)
      exact h1.congr_deriv (by unfold betaTotOf; ring)
    have hDerivBt : ∀ u, HasDerivAt betaTotOf (-u * Real.exp (-u)) u := fun u => by
      have h1 : HasDerivAt (fun x : ℝ => (1 + x) * Real.exp (-x))
          ((0 + 1) * Real.exp (-u) + (1 + u) * (Real.exp (-u) * (-1))) u :=
        ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).mul ((hasDerivAt_id u).neg.exp)
      exact h1.congr_deriv (by ring)
    have hBtAnti : AntitoneOn betaTotOf (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun u _ => (hDerivBt u).continuousAt.continuousWithinAt)
        (fun u _ => (hDerivBt u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hDerivBt u).deriv]
          have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
          nlinarith [Real.exp_pos (-u)])
    have hAuxMono : AntitoneOn (fun u => band1Cap u + betaTotOf u1 * u) (Set.Icc u0 u1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc u0 u1)
        (fun u _ => ((hDerivCap u).add ((hasDerivAt_id u).const_mul (betaTotOf u1))).continuousAt.continuousWithinAt)
        (fun u _ => ((hDerivCap u).add ((hasDerivAt_id u).const_mul (betaTotOf u1))).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hD : deriv (fun x => band1Cap x + betaTotOf u1 * x) u = -betaTotOf u + betaTotOf u1 * 1 :=
            ((hDerivCap u).add ((hasDerivAt_id u).const_mul (betaTotOf u1))).deriv
          rw [hD]
          rw [interior_Icc] at hu
          have := hBtAnti (le_trans hSpec0.1 hu.1.le) (le_trans hSpec0.1 hu01) hu.2.le
          linarith)
    have hEv := hAuxMono ⟨le_rfl, hu01⟩ ⟨hu01, le_rfl⟩ hu01
    rw [le_div_iff₀ (lt_of_lt_of_le (by positivity) hBt1Ge)]
    linarith
  -- Step bound on `beta0Of u1 / beta0Of u0 = exp(-(u1 - u0))`!
  have hB0Step : Real.exp (-(rD + ((certScheduleBaseActual.uMax + 1) / (n : ℝ)) ^ 2 / (0.225 * certEpsDir) ^ 3)) * b0 ≤ b1 := by
    have hDerivBt : ∀ u, HasDerivAt betaTotOf (-u * Real.exp (-u)) u := fun u => by
      have h1 : HasDerivAt (fun x : ℝ => (1 + x) * Real.exp (-x))
          ((0 + 1) * Real.exp (-u) + (1 + u) * (Real.exp (-u) * (-1))) u :=
        ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).mul ((hasDerivAt_id u).neg.exp)
      exact h1.congr_deriv (by ring)
    have hBtLip : betaTotOf u0 - betaTotOf u1 ≤ u1 - u0 := by
      have hM : MonotoneOn (fun u => betaTotOf u + u) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => ((hDerivBt u).add (hasDerivAt_id u)).continuousAt.continuousWithinAt)
          (fun u _ => ((hDerivBt u).add (hasDerivAt_id u)).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have hD : deriv (fun x => betaTotOf x + x) u = -u * Real.exp (-u) + 1 :=
              ((hDerivBt u).add (hasDerivAt_id u)).deriv
            rw [hD]
            have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
            have h1u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
            have hMul := mul_le_mul_of_nonneg_right h1u (Real.exp_pos (-u)).le
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hMul
            nlinarith [Real.exp_pos (-u)])
      linarith [hM hSpec0.1 hSpec1.1 hu01]
    have hBt0Pos : 0 < betaTotOf u0 := lt_of_lt_of_le (by positivity) hBt0Ge
    have hBt1Pos : 0 < betaTotOf u1 := lt_of_lt_of_le (by positivity) hBt1Ge
    have hRDDef : rD = ΔΛ / betaTotOf u0 := by
      dsimp only [rD, ΔΛ, u0, Λ0, b]
      unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen band1TildeLambda band1CumLoadStep
      ring
    have hDiffInv : ΔΛ / betaTotOf u1 - ΔΛ / betaTotOf u0 ≤
        ((certScheduleBaseActual.uMax + 1) / (n : ℝ)) ^ 2 / (0.225 * certEpsDir) ^ 3 := by
      have hId : ΔΛ / betaTotOf u1 - ΔΛ / betaTotOf u0 =
          ΔΛ * (betaTotOf u0 - betaTotOf u1) / (betaTotOf u0 * betaTotOf u1) := by
        field_simp [hBt0Pos.ne', hBt1Pos.ne']
      rw [hId]
      have hduB : u1 - u0 ≤ ΔΛ / (0.225 * certEpsDir) :=
        le_trans hduLe (div_le_div_of_nonneg_left hΔPos.le (by positivity) hBt1Ge)
      have hNum : ΔΛ * (betaTotOf u0 - betaTotOf u1) ≤ ΔΛ ^ 2 / (0.225 * certEpsDir) := by
        calc ΔΛ * (betaTotOf u0 - betaTotOf u1) ≤ ΔΛ * (u1 - u0) := mul_le_mul_of_nonneg_left hBtLip hΔPos.le
          _ ≤ ΔΛ * (ΔΛ / (0.225 * certEpsDir)) := mul_le_mul_of_nonneg_left hduB hΔPos.le
          _ = ΔΛ ^ 2 / (0.225 * certEpsDir) := by ring
      calc ΔΛ * (betaTotOf u0 - betaTotOf u1) / (betaTotOf u0 * betaTotOf u1)
          ≤ (ΔΛ ^ 2 / (0.225 * certEpsDir)) / (betaTotOf u0 * betaTotOf u1) :=
            div_le_div_of_nonneg_right hNum (mul_pos hBt0Pos hBt1Pos).le
        _ ≤ (ΔΛ ^ 2 / (0.225 * certEpsDir)) / ((0.225 * certEpsDir) * (0.225 * certEpsDir)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul hBt0Ge hBt1Ge (by positivity) hBt0Pos.le)
        _ = ΔΛ ^ 2 / (0.225 * certEpsDir) ^ 3 := by ring
        _ ≤ ((certScheduleBaseActual.uMax + 1) / (n : ℝ)) ^ 2 / (0.225 * certEpsDir) ^ 3 :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hΔPos.le hΔHi 2) (by positivity)
    have huDiffLe : u1 - u0 ≤ rD + ((certScheduleBaseActual.uMax + 1) / (n : ℝ)) ^ 2 / (0.225 * certEpsDir) ^ 3 := by
      linarith
    have hB1Def : b1 = Real.exp (-(u1 - u0)) * b0 := by
      change Real.exp (-u1) = Real.exp (-(u1 - u0)) * Real.exp (-u0)
      rw [← Real.exp_add]; congr 1; ring
    rw [hB1Def]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
  -- Kink-free `localAmp` monotonicity: if `u1 ≤ 1` then `β0 ≤ β1`; if `1 < u1` then `1 / ln n ≤ β1`!
  have hAmpMono : localAmp (conK1Post q) (Real.log (n : ℝ)) β0 ≤ localAmp (conK1Post q) (Real.log (n : ℝ)) β1 := by
    unfold localAmp
    apply Real.exp_le_exp.mpr
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (conK1Post_pos q).le hLogPos.le)
    by_cases hu11 : u1 ≤ 1
    · exact min_le_min_right _ (hMono.2.2.2 hu11)
    · push Not at hu11
      have hB1Ge : 1 / Real.log (n : ℝ) ≤ β1 := by
        rw [hB1Eq]; unfold beta1Of
        have hExpInv : 1 / Real.log (n : ℝ) ≤ Real.exp (-u1) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos _) (le_trans (Real.exp_le_exp.mpr hu1Le) hExpULo)
        nlinarith [Real.exp_pos (-u1)]
      rw [min_eq_right hB1Ge]
      exact min_le_right _ _
  refine ⟨fun hjPos => ?_, ⟨by rw [hB0Eq, hB1Eq, neg_div]; linarith only [hMono.2.1, hCapDiff, hΔHi], by rw [hB0Eq, hB1Eq]; linarith only [hMono.1, hCapDiff, hΔHi]⟩, hAmpMono, hB0Step, fun hSmall => ?_⟩
  · -- `0 < j → 0 < Λ0 → 0 < u0 → 0 < β0`!
    have hΛ0Pos : 0 < Λ0 := by
      dsimp only [Λ0]; unfold band1CumLoadStep band1CumLoadStepGen
      exact mul_pos (by positivity)
        (Finset.sum_pos (fun _ _ => band1TildeLambdaGen_pos _ _ _ _ _ _) ⟨0, Finset.mem_range.mpr hjPos⟩)
    have hu0Pos : 0 < u0 := by
      by_contra h0
      have huEq0 : u0 = 0 := le_antisymm (not_lt.mp h0) hSpec0.1
      have hCap2 : band1Cap u0 = 2 := by rw [huEq0]; unfold band1Cap; simp
      linarith [hSpec0.2]
    rw [hB0Eq]; unfold beta1Of; exact mul_pos hu0Pos (Real.exp_pos _)
  · -- Small turn-on regime: `β0 < 1 / (2 * ln n)` forces `u0 < 1/8` and `u1 ≤ 1/4`!
    have hu0Lt1 : u0 ≤ 1 := by
      by_contra hGt; push Not at hGt
      have hB0Ge : 1 / Real.log (n : ℝ) ≤ β0 := by
        rw [hB0Eq]; unfold beta1Of
        have hExpInv : 1 / Real.log (n : ℝ) ≤ Real.exp (-u0) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos _) (le_trans (Real.exp_le_exp.mpr (le_trans hu01 hu1Le)) hExpULo)
        exact le_trans hExpInv (le_mul_of_one_le_left (Real.exp_pos _).le hGt.le)
      have hHalfLt : 1 / (2 * Real.log (n : ℝ)) < 1 / Real.log (n : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hLogPos]; linarith only [hLogPos]
      linarith only [hSmall, hB0Ge, hHalfLt]
    have hu0Lt18 : u0 ≤ 1 / 8 := by
      have hE1 : Real.exp (-1 : ℝ) ≤ Real.exp (-u0) := Real.exp_le_exp.mpr (by linarith only [hu0Lt1])
      have hE1Lo : (1 / 3 : ℝ) ≤ Real.exp (-1 : ℝ) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by norm_num))
      have hB0Lt : β0 < 1 / 32 := by
        have h1 : 1 / (2 * Real.log (n : ℝ)) ≤ 1 / 32 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hL16 : (16 : ℝ) ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hLogBig
          linarith only [hL16]
        linarith only [hSmall, h1]
      rw [hB0Eq] at hB0Lt; unfold beta1Of at hB0Lt
      have hLo : u0 * (1 / 3 : ℝ) ≤ u0 * Real.exp (-u0) := mul_le_mul_of_nonneg_left (le_trans hE1Lo hE1) hSpec0.1
      linarith only [hB0Lt, hLo]
    have hduSmall : u1 - u0 ≤ 1 / 8 := by
      have h1 : u1 - u0 ≤ ((certScheduleBaseActual.uMax + 1) / (n : ℝ)) / (0.225 * certEpsDir) :=
        le_trans hduLe (le_trans (div_le_div_of_nonneg_right hΔHi (lt_of_lt_of_le (by positivity) hBt1Ge).le)
          (div_le_div_of_nonneg_left (by unfold certScheduleBaseActual; positivity) (by positivity) hBt1Ge))
      have h2 : ((certScheduleBaseActual.uMax + 1) / (n : ℝ)) / (0.225 * certEpsDir) ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity), div_le_iff₀ hnPos]
        linarith only [hnRate]
      linarith only [h1, h2]
    have hu1Le14 : u1 ≤ 1 / 4 := by linarith only [hu0Lt18, hduSmall]
    have hGrow : 0.005 * certScheduleBaseActual.epsDir / (n : ℝ) ≤ β1 - β0 := by
      have h3 := hMono.2.2.1 hu1Le14
      have hEq : certScheduleBaseActual.epsDir = certEpsDir := rfl
      rw [hEq, hB0Eq, hB1Eq]
      have hLo55 : 0.55 * ((1 / 100 : ℝ) * certEpsDir / (n : ℝ)) ≤ 0.55 * ΔΛ := mul_le_mul_of_nonneg_left hΔLo (by norm_num)
      have h005 : 0.005 * certEpsDir / (n : ℝ) ≤ 0.55 * ((1 / 100 : ℝ) * certEpsDir / (n : ℝ)) := by
        have hP : 0 ≤ certEpsDir / (n : ℝ) := div_nonneg hEpsPos.le hnPos.le
        have hEq1 : 0.005 * certEpsDir / (n : ℝ) = 0.005 * (certEpsDir / (n : ℝ)) := by ring
        have hEq2 : 0.55 * ((1 / 100 : ℝ) * certEpsDir / (n : ℝ)) = 0.0055 * (certEpsDir / (n : ℝ)) := by ring
        linarith only [hP, hEq1, hEq2]
      linarith only [h3, hCapDiff, hLo55, h005]
    have hNextLt : β1 < 1 / Real.log (n : ℝ) := by
      have hΔHalf : (certScheduleBaseActual.uMax + 1) / (n : ℝ) ≤ 1 / (2 * Real.log (n : ℝ)) := by
        rw [div_le_div_iff₀ hnPos (by positivity)]; linarith only [hnLogRate]
      have h2 : 1 / (2 * Real.log (n : ℝ)) + 1 / (2 * Real.log (n : ℝ)) = 1 / Real.log (n : ℝ) := by
        field_simp [hLogPos.ne'] <;> ring
      rw [hB0Eq] at hSmall; rw [hB1Eq]
      linarith only [hSmall, hMono.1, hCapDiff, hΔHi, hΔHalf, h2]
    exact ⟨hGrow, hNextLt⟩

/-- Elementary telescoping linearization for any finite product `∏ a ∈ S, y a - ∏ a ∈ S, x a`! -/
lemma prod_sub_prod_linear_err {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x y : ι → ℝ) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hx : ∀ a ∈ S, |x a| ≤ B) (hy : ∀ a ∈ S, |y a| ≤ B) (hd : ∀ a ∈ S, |y a - x a| ≤ δ) :
    |(∏ a ∈ S, y a) - (∏ a ∈ S, x a) - ∑ a ∈ S, (y a - x a) * ∏ b ∈ S.erase a, x b| ≤
      (S.card : ℝ) ^ 2 * B ^ S.card * δ ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hxs : ∀ b ∈ s, |x b| ≤ B := fun b hb => hx b (Finset.mem_insert_of_mem hb)
    have hys : ∀ b ∈ s, |y b| ≤ B := fun b hb => hy b (Finset.mem_insert_of_mem hb)
    have hds : ∀ b ∈ s, |y b - x b| ≤ δ := fun b hb => hd b (Finset.mem_insert_of_mem hb)
    have hIH := ih hxs hys hds
    have hB0 : 0 ≤ B := by linarith
    have hProdX : |∏ b ∈ s, x b| ≤ B ^ s.card := by
      rw [Finset.abs_prod]
      calc ∏ b ∈ s, |x b| ≤ ∏ _b ∈ s, B := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hxs
        _ = B ^ s.card := by rw [Finset.prod_const]
    have hProdDiff : |(∏ b ∈ s, y b) - (∏ b ∈ s, x b)| ≤ (s.card : ℝ) * B ^ s.card * δ := by
      -- Standard telescope `|∏ y - ∏ x| ≤ |s| * B^{|s|-1} * δ ≤ |s| * B^{|s|} * δ`!
      clear ha hx hy hd hIH ih hProdX
      induction s using Finset.induction_on with
      | empty => simp
      | insert c t hc iht =>
        rw [Finset.prod_insert hc, Finset.prod_insert hc, Finset.card_insert_of_notMem hc]
        have hEq : y c * (∏ b ∈ t, y b) - x c * (∏ b ∈ t, x b) =
            (y c - x c) * (∏ b ∈ t, y b) + x c * ((∏ b ∈ t, y b) - (∏ b ∈ t, x b)) := by ring
        rw [hEq]
        have hY : |∏ b ∈ t, y b| ≤ B ^ t.card := by
          rw [Finset.abs_prod]
          calc ∏ b ∈ t, |y b| ≤ ∏ _b ∈ t, B := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
                (fun b hb => hys b (Finset.mem_insert_of_mem hb))
            _ = B ^ t.card := by rw [Finset.prod_const]
        have hT := iht (fun b hb => hxs b (Finset.mem_insert_of_mem hb))
          (fun b hb => hys b (Finset.mem_insert_of_mem hb))
          (fun b hb => hds b (Finset.mem_insert_of_mem hb))
        have h1 : |(y c - x c) * ∏ b ∈ t, y b| ≤ δ * B ^ t.card := by
          rw [abs_mul]; exact mul_le_mul (hds c (Finset.mem_insert_self _ _)) hY (abs_nonneg _) hδ
        have h2 : |x c * ((∏ b ∈ t, y b) - (∏ b ∈ t, x b))| ≤ B * ((t.card : ℝ) * B ^ t.card * δ) := by
          rw [abs_mul]; exact mul_le_mul (hxs c (Finset.mem_insert_self _ _)) hT (abs_nonneg _) hB0
        have hTri := abs_add_le ((y c - x c) * ∏ b ∈ t, y b) (x c * ((∏ b ∈ t, y b) - (∏ b ∈ t, x b)))
        have h1' : δ * B ^ t.card ≤ B * (B ^ t.card * δ) := by
          have := mul_le_mul_of_nonneg_right hB (mul_nonneg (pow_nonneg hB0 t.card) hδ)
          linarith only [this, show δ * B ^ t.card = 1 * (B ^ t.card * δ) by ring]
        push_cast; rw [pow_succ]
        have hSum : B * (B ^ t.card * δ) + B * ((t.card : ℝ) * B ^ t.card * δ) = ((t.card : ℝ) + 1) * (B ^ t.card * B) * δ := by ring
        linarith only [hTri, h1, h1', h2, hSum]
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
    have hErase : ∑ b ∈ s, (y b - x b) * ∏ c ∈ (insert a s).erase b, x c =
        x a * ∑ b ∈ s, (y b - x b) * ∏ c ∈ s.erase b, x c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hab : a ≠ b := fun h => ha (h ▸ hb)
      rw [Finset.erase_insert_of_ne hab, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring
    rw [hErase]
    have hSplit :
        y a * (∏ b ∈ s, y b) - x a * (∏ b ∈ s, x b) -
          ((y a - x a) * (∏ b ∈ s, x b) + x a * ∑ b ∈ s, (y b - x b) * ∏ c ∈ s.erase b, x c) =
        (y a - x a) * ((∏ b ∈ s, y b) - (∏ b ∈ s, x b)) +
          x a * ((∏ b ∈ s, y b) - (∏ b ∈ s, x b) - ∑ b ∈ s, (y b - x b) * ∏ c ∈ s.erase b, x c) := by ring
    rw [hSplit, Finset.card_insert_of_notMem ha]
    have hT1 : |(y a - x a) * ((∏ b ∈ s, y b) - (∏ b ∈ s, x b))| ≤ δ * ((s.card : ℝ) * B ^ s.card * δ) := by
      rw [abs_mul]; exact mul_le_mul (hd a (Finset.mem_insert_self _ _)) hProdDiff (abs_nonneg _) hδ
    have hT2 : |x a * ((∏ b ∈ s, y b) - (∏ b ∈ s, x b) - ∑ b ∈ s, (y b - x b) * ∏ c ∈ s.erase b, x c)| ≤
        B * ((s.card : ℝ) ^ 2 * B ^ s.card * δ ^ 2) := by
      rw [abs_mul]; exact mul_le_mul (hx a (Finset.mem_insert_self _ _)) hIH (abs_nonneg _) hB0
    have hTri := abs_add_le ((y a - x a) * ((∏ b ∈ s, y b) - (∏ b ∈ s, x b)))
      (x a * ((∏ b ∈ s, y b) - (∏ b ∈ s, x b) - ∑ b ∈ s, (y b - x b) * ∏ c ∈ s.erase b, x c))
    have hT1' : δ * ((s.card : ℝ) * B ^ s.card * δ) ≤ (s.card : ℝ) * (B ^ s.card * B) * δ ^ 2 := by
      have hM := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (pow_nonneg hB0 s.card)) (mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (sq_nonneg δ))
      exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring))
    have hNonneg : 0 ≤ ((s.card : ℝ) + 1) * (B ^ s.card * B) * δ ^ 2 :=
      mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (mul_nonneg (pow_nonneg hB0 s.card) hB0)) (sq_nonneg δ)
    rw [pow_succ B s.card]; push_cast
    have hAlg : (s.card : ℝ) * (B ^ s.card * B) * δ ^ 2 + B * ((s.card : ℝ) ^ 2 * B ^ s.card * δ ^ 2) +
        ((s.card : ℝ) + 1) * (B ^ s.card * B) * δ ^ 2 = ((s.card : ℝ) + 1) ^ 2 * (B ^ s.card * B) * δ ^ 2 := by ring
    linarith only [hTri, hT1, hT1', hT2, hNonneg, hAlg]

/-- Pure algebraic two-regime supermartingale drift inequality for `E_con^+` / `E_con` using `conPsiEff`,
    `conK1Post`, `conCstatePost`, `conK2Post`, with an explicit `-(conK2Post q) * W_crit / n` spare buffer! -/
theorem conRes_two_regime_drift_nonpos (q : certScheduleBaseActual.DEMParams)
    {eV oV s1V : ℕ} (hES : eV + s1V ≤ q.Mfac) (hO : oV ≤ q.Mfac)
    {fV vScaleExact gEff ln_n θLogDeriv remF remW nR : ℝ}
    (hnR : 0 < nR) (hfV : 0 ≤ fV) (hvS : 0 ≤ vScaleExact) (hgEff : 0 ≤ gEff)
    (hln : 1 ≤ ln_n) (hθ0 : 0 ≤ θLogDeriv)
    (hRemF : remF ≤ 0.60 * ((1 / 100 : ℝ) * certScheduleBaseActual.c0) * (ln_n / nR) * fV * vScaleExact)
    (hRemW : remW ≤ (conK2Post q / nR) * (gEff * vScaleExact))
    (hRegime :
      20 * (q.Mfac : ℝ) * (conPsiEff + certScheduleBaseActual.uMax + certScheduleBaseActual.Cdir) * ln_n ≤ θLogDeriv ∨
      ((oV : ℝ) + 1) * conPsiEff * gEff ≤ 0.25 * ((1 / 100 : ℝ) * certScheduleBaseActual.c0) * fV) :
    let p := certScheduleBaseActual
    let W := gEff * vScaleExact;
    -(((1 / 100 : ℝ) * p.c0) * (ln_n / nR) * fV * vScaleExact) +
      (((oV : ℝ) * conPsiEff * ln_n / nR)
        - 2 * θLogDeriv / nR
        - (2 * conK2Post q - 2 * (s1V : ℝ) * p.Cdir) / nR
        + 2 * ((eV : ℝ) * conCstatePost q * p.uMax + (s1V : ℝ) * p.Cdir) / nR) * W +
      remF + remW ≤ 0 := by
  intro p W
  have hW0 : 0 ≤ W := mul_nonneg hgEff hvS
  have hc0 : 0 < p.c0 := p.c0_pos
  have huPos : 0 < p.uMax := lt_of_lt_of_le zero_lt_one p.huMax_ge1
  have hCPos : 0 < p.Cdir := p.Cdir_pos
  have hCstPos : 0 < conCstatePost q := conCstatePost_pos q
  have hMfac1 : (1 : ℝ) ≤ (q.Mfac : ℝ) := by have := q.Mfac_ge_66; exact_mod_cast (by omega : 1 ≤ q.Mfac)
  have hES_R : (eV : ℝ) + (s1V : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast hES
  have hO_R : (oV : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast hO
  -- Spare `conK2Post` dominance: `-(2 K2 - 2 s1 Cdir) + 2(eV Cstate uMax + s1 Cdir) + K2 ≤ 0`!
  have hK2Spare : -(2 * conK2Post q - 2 * (s1V : ℝ) * p.Cdir) +
      2 * ((eV : ℝ) * conCstatePost q * p.uMax + (s1V : ℝ) * p.Cdir) + conK2Post q ≤ 0 := by
    unfold conK2Post
    have h1 : (eV : ℝ) ≤ (q.Mfac : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s1V]
    have h2 : (s1V : ℝ) ≤ (q.Mfac : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) eV]
    nlinarith [mul_pos hCstPos huPos]
  have hK2Div : (-(2 * conK2Post q - 2 * (s1V : ℝ) * p.Cdir) / nR +
      2 * ((eV : ℝ) * conCstatePost q * p.uMax + (s1V : ℝ) * p.Cdir) / nR + conK2Post q / nR) * W ≤ 0 := by
    have hEq : -(2 * conK2Post q - 2 * (s1V : ℝ) * p.Cdir) / nR +
        2 * ((eV : ℝ) * conCstatePost q * p.uMax + (s1V : ℝ) * p.Cdir) / nR + conK2Post q / nR =
        (-(2 * conK2Post q - 2 * (s1V : ℝ) * p.Cdir) +
          2 * ((eV : ℝ) * conCstatePost q * p.uMax + (s1V : ℝ) * p.Cdir) + conK2Post q) / nR := by ring
    rw [hEq]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hK2Spare hnR.le) hW0
  rcases hRegime with hSmall | hBulk
  · have hCrush : ((oV : ℝ) * conPsiEff * ln_n / nR - 2 * θLogDeriv / nR) * W ≤ 0 := by
      have hNum : (oV : ℝ) * conPsiEff * ln_n - 2 * θLogDeriv ≤ 0 := by
        have hPsi : 0 ≤ conPsiEff := by linarith [conPsiEff_ge_two]
        have h1 : (oV : ℝ) * conPsiEff ≤ (q.Mfac : ℝ) * (conPsiEff + p.uMax + p.Cdir) := by nlinarith
        have h2 : (oV : ℝ) * conPsiEff * ln_n ≤ (q.Mfac : ℝ) * (conPsiEff + p.uMax + p.Cdir) * ln_n :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
        nlinarith
      have hEq : (oV : ℝ) * conPsiEff * ln_n / nR - 2 * θLogDeriv / nR =
          ((oV : ℝ) * conPsiEff * ln_n - 2 * θLogDeriv) / nR := by ring
      rw [hEq]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hNum hnR.le) hW0
    have hBuf : 0 ≤ 0.40 * ((1 / 100 : ℝ) * p.c0) * (ln_n / nR) * fV * vScaleExact := by positivity
    have hSplit : -(((1 / 100 : ℝ) * p.c0) * (ln_n / nR) * fV * vScaleExact) +
        (((oV : ℝ) * conPsiEff * ln_n / nR)
          - 2 * θLogDeriv / nR
          - (2 * conK2Post q - 2 * (s1V : ℝ) * p.Cdir) / nR
          + 2 * ((eV : ℝ) * conCstatePost q * p.uMax + (s1V : ℝ) * p.Cdir) / nR) * W +
        remF + remW =
        ((oV : ℝ) * conPsiEff * ln_n / nR - 2 * θLogDeriv / nR) * W +
        (-(2 * conK2Post q - 2 * (s1V : ℝ) * p.Cdir) / nR +
          2 * ((eV : ℝ) * conCstatePost q * p.uMax + (s1V : ℝ) * p.Cdir) / nR + conK2Post q / nR) * W +
        (remF - 0.60 * ((1 / 100 : ℝ) * p.c0) * (ln_n / nR) * fV * vScaleExact) +
        (remW - (conK2Post q / nR) * W) -
        0.40 * ((1 / 100 : ℝ) * p.c0) * (ln_n / nR) * fV * vScaleExact := by ring
    rw [hSplit]; dsimp only [W, p] at hK2Div hCrush hBuf ⊢; linarith
  · have hThetaNeg : -(2 * θLogDeriv / nR) * W ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by have : 0 ≤ 2 * θLogDeriv / nR := (by positivity); linarith) hW0
    have hPsiPos : 0 ≤ conPsiEff := by linarith [conPsiEff_ge_two]
    have hExitLe : ((oV : ℝ) * conPsiEff * ln_n / nR) * W ≤
        0.25 * ((1 / 100 : ℝ) * p.c0) * (ln_n / nR) * fV * vScaleExact := by
      have h1 : (oV : ℝ) * conPsiEff * gEff ≤ ((oV : ℝ) + 1) * conPsiEff * gEff := by nlinarith
      have h2 : (oV : ℝ) * conPsiEff * gEff ≤ 0.25 * ((1 / 100 : ℝ) * p.c0) * fV := le_trans h1 hBulk
      have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (div_nonneg (le_trans zero_le_one hln) hnR.le) hvS)
      have hEqL : ((oV : ℝ) * conPsiEff * ln_n / nR) * W =
          ((oV : ℝ) * conPsiEff * gEff) * ((ln_n / nR) * vScaleExact) := by dsimp only [W]; ring
      have hEqR : 0.25 * ((1 / 100 : ℝ) * p.c0) * (ln_n / nR) * fV * vScaleExact =
          (0.25 * ((1 / 100 : ℝ) * p.c0) * fV) * ((ln_n / nR) * vScaleExact) := by ring
      rw [hEqL, hEqR]; exact h3
    have hBuf : 0 ≤ 0.15 * ((1 / 100 : ℝ) * p.c0) * (ln_n / nR) * fV * vScaleExact := by positivity
    have hSplit : -(((1 / 100 : ℝ) * p.c0) * (ln_n / nR) * fV * vScaleExact) +
        (((oV : ℝ) * conPsiEff * ln_n / nR)
          - 2 * θLogDeriv / nR
          - (2 * conK2Post q - 2 * (s1V : ℝ) * p.Cdir) / nR
          + 2 * ((eV : ℝ) * conCstatePost q * p.uMax + (s1V : ℝ) * p.Cdir) / nR) * W +
        remF + remW =
        (((oV : ℝ) * conPsiEff * ln_n / nR) * W - 0.25 * ((1 / 100 : ℝ) * p.c0) * (ln_n / nR) * fV * vScaleExact) +
        (-(2 * θLogDeriv / nR) * W) +
        (-(2 * conK2Post q - 2 * (s1V : ℝ) * p.Cdir) / nR +
          2 * ((eV : ℝ) * conCstatePost q * p.uMax + (s1V : ℝ) * p.Cdir) / nR + conK2Post q / nR) * W +
        (remF - 0.60 * ((1 / 100 : ℝ) * p.c0) * (ln_n / nR) * fV * vScaleExact) +
        (remW - (conK2Post q / nR) * W) -
        0.15 * ((1 / 100 : ℝ) * p.c0) * (ln_n / nR) * fV * vScaleExact := by ring
    rw [hSplit]; dsimp only [W, p] at hK2Div hThetaNeg hExitLe hBuf ⊢; linarith

/-- Exact per-`r` open-site exit rate `h_exit(r; j) = ∑_{freeOpen} (H_low_max + barAlphaRate + ∑_d r_{i,d})`. -/
noncomputable def conResHExit {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro D₀ M : ℕ} (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (j : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  ∑ i ∈ r.freeOpenSlots,
    let c := band3RegionResCell (r.template.region i)
    (concreteHLowMax p.C0 p.uMax p.eta1 n j +
     concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
       certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ)) +
     ∑ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d))

/-- Exact per-`r` creation linear rate sum `∑_{placed} u_i / (n * ρ_i)`. -/
noncomputable def conResCreateLin {n M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (j : ℕ) : ℝ :=
  ∑ i ∈ r.template.placedSlots,
    let c := band3RegionResCell (r.template.region i)
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
      (certStageOfStep n j) c / ((n : ℝ) * concreteRhoCell n j c)

/-- Exact per-`r` Band-1 promotion linear rate sum `∑_{freeOpen, σ=1} r_{i,d} * (β₀ / β₁)`. -/
noncomputable def conResPromoLin {n M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (j : ℕ) : ℝ :=
  ∑ i ∈ r.freeOpenSlots,
    let c := band3RegionResCell (r.template.region i)
    ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
      band1BlockTargetRate M_dir n j d.1 (c.band1Band d) *
        (band1Beta0Step M_dir n j d.1 (c.band1Band d) / concreteBeta1Cell M_dir n j c d)

lemma conResHExit_bounds {n M_dir RB2 m_micro D₀ M j : ℕ} (hn3 : 3 ≤ n)
    (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hjN : j ≤ Nat.floor (certMass * (n : ℝ)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) :
    0 ≤ conResHExit (by omega) M_dir RB2 r j ∧
    conResHExit (by omega) M_dir RB2 r j ≤
      (r.freeOpenSlots.card : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) := by
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  unfold conResHExit
  constructor
  · refine Finset.sum_nonneg fun i _ => add_nonneg (add_nonneg ?_ ?_) (Finset.sum_nonneg fun d _ => band1BlockTargetRate_nonneg _ _ _ _ _)
    · unfold concreteHLowMax
      have := certScheduleBaseActual.C0_pos; have := certScheduleBaseActual.huMax_ge1; have := certScheduleBaseActual.eta1_pos
      positivity
    · exact mul_nonneg (concreteAlphaDiscDerivBarGen_nonneg _ _ _ _ _ _ _ _ _ _) (by positivity)
  · calc _ ≤ ∑ _i ∈ r.freeOpenSlots, conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          set c := band3RegionResCell (r.template.region i)
          have hA := concreteCellAlphaBarGen_le_const hn3 certScheduleBaseActual.R0 M_dir RB2 hjN c
          have hB : ∑ d : PaperBand1DirIdx certScheduleBaseActual.R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d) ≤
              (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * certScheduleBaseActual.Cdir / (n : ℝ) := by
            calc _ ≤ ∑ _d : PaperBand1DirIdx certScheduleBaseActual.R0, certScheduleBaseActual.Cdir / (n : ℝ) :=
                  Finset.sum_le_sum fun d _ => band1BlockTargetRate_le_Cdir_div_n hn hM hDiv80k hMSize hnSize hjN d _
              _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
          have hBLog : (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * certScheduleBaseActual.Cdir / (n : ℝ) ≤
              (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * certScheduleBaseActual.Cdir * (Real.log (n : ℝ) / (n : ℝ)) := by
            have hC0 : 0 ≤ (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * certScheduleBaseActual.Cdir := by
              have := certScheduleBaseActual.Cdir_pos; positivity
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hC0 hLogGe1) hnPos.le
          have hAMul := mul_le_mul_of_nonneg_right hA (show 0 ≤ Real.log (n : ℝ) / (n : ℝ) by positivity)
          unfold concreteHLowMax conPsiEff
          have h2NN : 0 ≤ 2 * (Real.log (n : ℝ) / (n : ℝ)) := by positivity
          linarith [show 20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 * Real.log (n : ℝ) / (n : ℝ) =
            (20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1) * (Real.log (n : ℝ) / (n : ℝ)) by ring]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Exact `band1SigProbStep` Metzler identity whenever all `σ d = true` factors have `0 < concreteBeta1Cell`. -/
lemma metzlerOp_band1SigProbStep_sub_eq {R0 M_dir n k : ℕ}
    (c : PaperRefinedCell R0) (σ : Band1StateSig R0)
    (hBetaPos : ∀ d : PaperBand1DirIdx R0, σ d = true → 0 < concreteBeta1Cell M_dir n k c d) :
    let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n k d.1 (c.band1Band d)
    metzlerOp rC (band1SigProbStep M_dir n k c) σ - band1SigProbStep M_dir n k c σ =
      ((∑ d ∈ Finset.univ.filter (fun d => σ d = true),
          rC d * (band1Beta0Step M_dir n k d.1 (c.band1Band d) / concreteBeta1Cell M_dir n k c d)) -
       (∑ d : PaperBand1DirIdx R0, rC d)) * band1SigProbStep M_dir n k c σ := by
  intro rC
  unfold metzlerOp
  have hFlip : ∀ d : PaperBand1DirIdx R0, σ d = true →
      band1SigProbStep M_dir n k c (Function.update σ d false) =
        (band1Beta0Step M_dir n k d.1 (c.band1Band d) / concreteBeta1Cell M_dir n k c d) *
          band1SigProbStep M_dir n k c σ := fun d hd => by
    have hPos := hBetaPos d hd
    unfold band1SigProbStep band1SigProbStepGen
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d)]
    have hRest : ∏ d' ∈ Finset.univ.erase d,
        (if Function.update σ d false d' = true then
          band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d'.1 (c.band1Band d')
        else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d'.1 (c.band1Band d')) =
        ∏ d' ∈ Finset.univ.erase d,
        (if σ d' = true then
          band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d'.1 (c.band1Band d')
        else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d'.1 (c.band1Band d')) :=
      Finset.prod_congr rfl fun d' hd' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hd')]
    rw [hRest, Function.update_self, if_neg Bool.false_ne_true, if_pos hd]
    change band1Beta0Step M_dir n k d.1 (c.band1Band d) * _ =
      (band1Beta0Step M_dir n k d.1 (c.band1Band d) / concreteBeta1Cell M_dir n k c d) *
        (concreteBeta1Cell M_dir n k c d * _)
    field_simp [hPos.ne']
  have hSum : (∑ d : PaperBand1DirIdx R0,
        if σ d = true then rC d * band1SigProbStep M_dir n k c (Function.update σ d false) else 0) =
      (∑ d ∈ Finset.univ.filter (fun d => σ d = true),
        rC d * (band1Beta0Step M_dir n k d.1 (c.band1Band d) / concreteBeta1Cell M_dir n k c d)) *
        band1SigProbStep M_dir n k c σ := by
    rw [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hd
    · rw [hFlip d hd]; ring
    · ring
  rw [hSum]; ring

set_option maxHeartbeats 2400000 in
/-- **POST-ACTIVATION TWO-REGIME DICHOTOMY (`conRes_postGV_two_regime_dichotomy`)**:
    For ALL sufficiently large `n` (uniform in `r`, `M ≤ M_stk`, `j`), whenever `k_act < j < N` and every
    placed cell of `r` is live:
    1. Every active `ρ_i(j) > 0` and `β₁(c_i, d; j) > 0`;
    2. There exists `θLogDeriv ≥ 0` such that the product of `localAmp (conK1Post q)` ratios from `j` to `j + 1`
       is `≥ exp(θLogDeriv / n)` AND EITHER the small-turn-on lower bound on `θLogDeriv` OR the bulk upper
       bound on `((oV + 1) * conPsiEff) * (conBeta0Inv * conResPostGV)` holds! -/
theorem conRes_postGV_two_regime_dichotomy (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (M_dir : ℕ) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ)) :
    ∃ N_reg : ℕ, 3 ≤ N_reg ∧ ∀ (n : ℕ), N_reg ≤ n →
      ∀ {m_micro D₀ M j : ℕ} (hMLe : M ≤ certScheduleBaseActual.Mstk)
        (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M),
        let N := Nat.floor (certMass * (n : ℝ))
        conResKAct (N := N) q r < j → j < N →
        (∀ i ∈ r.template.placedSlots,
          paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) →
        (∀ i ∈ r.template.placedSlots, 0 < concreteRhoCell n j (band3RegionResCell (r.template.region i))) ∧
        (∀ i ∈ r.freeOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0,
          r.template.sig i d = true → 0 < concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) ∧
        ∃ θLogDeriv : ℝ, 0 ≤ θLogDeriv ∧
          Real.exp (θLogDeriv / (n : ℝ)) *
            ((∏ i ∈ r.template.placedSlots,
                localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i)))) *
             (∏ i ∈ r.freeOpenSlots,
                ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
                  localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d))) ≤
            ((∏ i ∈ r.template.placedSlots,
                localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i)))) *
             (∏ i ∈ r.freeOpenSlots,
                ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
                  localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d))) ∧
          (20 * (q.Mfac : ℝ) * (conPsiEff + certScheduleBaseActual.uMax + certScheduleBaseActual.Cdir) * Real.log (n : ℝ) ≤ θLogDeriv ∨
           ((r.freeOpenSlots.card : ℝ) + 1) * conPsiEff * (conBeta0Inv * conResPostGV q r j) ≤
             0.25 * ((1 / 100 : ℝ) * certScheduleBaseActual.c0) * conResFV n j) := by
  let p := certScheduleBaseActual
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  obtain ⟨N1, hN1, hLog1'⟩ := exists_N_const_le_log_pow (max 40000 (Real.exp (10 / (0.45 * certEpsDir)))) 1 Nat.zero_lt_one
  have hLog1 : ∀ n ≥ N1, max 40000 (Real.exp (10 / (0.45 * certEpsDir))) ≤ Real.log (n : ℝ) :=
    fun n hn => by simpa [pow_one] using hLog1' n hn
  -- Polynomial decay `n^{-99 η₁ / 800}` beats the `n`-independent bulk constant!
  set C_bulk : ℝ := ((q.Mfac : ℝ) + 1) * conPsiEff * conBeta0Inv *
      Real.exp (2 * conK2Post q) * (3 * Real.exp (conK1Post q)) ^ q.Mfac /
      (0.25 * ((1 / 100 : ℝ) * p.c0))
  have hExpPos : 0 < (99 / 800 : ℝ) * p.eta1 := by have := p.eta1_pos; positivity
  have hN_bulk : ∃ N2 : ℕ, 3 ≤ N2 ∧ ∀ n ≥ N2,
      C_bulk ≤ (n : ℝ) ^ ((99 / 800 : ℝ) * p.eta1) ∧
      2 * (p.uMax + 1) * Real.log (n : ℝ) ≤ (n : ℝ) := by
    have hT1 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((99 / 800 : ℝ) * p.eta1)) atTop atTop :=
      (tendsto_rpow_atTop hExpPos).comp tendsto_natCast_atTop_atTop
    have hT2 : Tendsto (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
      have hR : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) :=
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun x => by simp
      have hSimp : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        hR.comp tendsto_natCast_atTop_atTop
      exact (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSimp
        (Filter.eventually_atTop.mpr ⟨2, fun n hn => div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) (Nat.cast_pos.mpr (by omega))⟩))).congr
        fun n => inv_div (Real.log (n : ℝ)) (n : ℝ)
    rcases Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hT1 C_bulk) with ⟨Na, hNa⟩
    rcases Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hT2 (2 * (p.uMax + 1))) with ⟨Nb, hNb⟩
    refine ⟨max 3 (max Na Nb), le_max_left _ _, fun n hn => ⟨hNa n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn), ?_⟩⟩
    have hLPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hDiv := hNb n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    exact (le_div_iff₀ hLPos).mp hDiv
  rcases hN_bulk with ⟨N2, hN2, hBulk2⟩
  let N_size : ℕ := max (2 * certMassDen)
    (max (Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)))
         (Nat.ceil (8 * (p.uMax + 1) / (0.225 * certEpsDir))))
  refine ⟨max (max N1 N2) N_size, le_trans hN1 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro n hnGe m_micro D₀ M j hMLe r N hkActLt hjN hPlLive
  have hn3 : 3 ≤ n := le_trans hN1 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnGe)
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLog40k : max 40000 (Real.exp (10 / (0.45 * certEpsDir))) ≤ Real.log (n : ℝ) :=
    hLog1 n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnGe)
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := le_trans (by norm_num) (le_trans (le_max_left _ _) hLog40k)
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith
  have hnDen : 2 * certMassDen ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have hC : Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hnGe)
    have hM := (div_le_iff₀ (by positivity : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir)).mp (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hC))
    linarith
  have hnRate : 8 * (p.uMax + 1) ≤ (0.225 * certEpsDir) * (n : ℝ) := by
    have hC : Nat.ceil (8 * (p.uMax + 1) / (0.225 * certEpsDir)) ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hnGe)
    have hM := (div_le_iff₀ (by positivity : (0 : ℝ) < 0.225 * certEpsDir)).mp (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hC))
    linarith
  have hnLogRate : 2 * (p.uMax + 1) * Real.log (n : ℝ) ≤ (n : ℝ) :=
    (hBulk2 n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnGe)).2
  have hBulkPow : C_bulk ≤ (n : ℝ) ^ ((99 / 800 : ℝ) * p.eta1) :=
    (hBulk2 n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnGe)).1
  have hLogBig16 : max 16 (Real.exp (10 / (0.45 * certEpsDir))) ≤ Real.log (n : ℝ) :=
    le_trans (max_le_max_right _ (by norm_num)) hLog40k
  -- Extract `conResK0 r < j` whenever `r.template.placedSlots.card + r.freeState1Count ≠ 0`!
  have hjPos : 0 < j := Nat.zero_lt_of_lt hkActLt
  have hK0Lt : ∀ i ∈ r.template.placedSlots,
      paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)) < j := by
    intro i hi
    have hPlNe0 : r.template.placedSlots.card ≠ 0 := (Finset.card_pos.mpr ⟨i, hi⟩).ne'
    have hKActDef : conResKAct (N := N) q r < N := lt_trans hkActLt hjN
    unfold conResKAct at hKActDef hkActLt
    rw [if_neg (fun h => hPlNe0 h.2.1)] at hKActDef hkActLt
    dsimp only at hKActDef hkActLt
    split_ifs at hKActDef hkActLt with hNE
    · have hMem := Finset.mem_filter.mp (Finset.min'_mem _ hNE)
      have hLeK0 : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)) ≤ conResK0 r :=
        Finset.le_sup (f := fun i' => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i'))) hi
      omega
    · omega
  have hRhoPos : ∀ i ∈ r.template.placedSlots, 0 < concreteRhoCell n j (band3RegionResCell (r.template.region i)) :=
    fun i hi => (concreteRhoCell_step_props hnDen (le_trans (le_max_left _ _) hLog40k) hjN _ (hPlLive i hi)).2.2.1 (hK0Lt i hi)
  have hBetaPos : ∀ i ∈ r.freeOpenSlots, ∀ d : PaperBand1DirIdx p.R0,
      r.template.sig i d = true → 0 < concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d :=
    fun i _ d _ => (band1Beta1_step_props q hn hM hDiv80k hMSize hnSize hLogBig16 hnRate hnLogRate hjN _ d).1 hjPos
  -- Pointwise monotonicity of EVERY `localAmp (conK1Post q)` factor!
  have hAmpRhoMono : ∀ i ∈ r.template.placedSlots,
      localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i))) ≤
      localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))) :=
    fun i hi => by
      unfold localAmp
      apply Real.exp_le_exp.mpr
      refine mul_le_mul_of_nonneg_left (min_le_min_right _ ?_) (mul_nonneg (conK1Post_pos q).le hLogPos.le)
      linarith [(concreteRhoCell_step_props hnDen (le_trans (le_max_left _ _) hLog40k) hjN _ (hPlLive i hi)).2.1.1]
  have hAmpBetaMono : ∀ i ∈ r.freeOpenSlots, ∀ d : PaperBand1DirIdx p.R0,
      localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) ≤
      localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d) :=
    fun i _ d => (band1Beta1_step_props q hn hM hDiv80k hMSize hnSize hLogBig16 hnRate hnLogRate hjN _ d).2.2.1
  refine ⟨hRhoPos, hBetaPos, ?_⟩
  set targetTheta : ℝ := 20 * (q.Mfac : ℝ) * (conPsiEff + p.uMax + p.Cdir) * Real.log (n : ℝ)
  have hThetaPos : 0 ≤ targetTheta := by
    have := conPsiEff_ge_two; have := p.huMax_ge1; have := p.Cdir_pos; positivity
  have hK1MulGe : targetTheta ≤ conK1Post q * Real.log (n : ℝ) * min p.uMin (0.005 * p.epsDir) := by
    unfold conK1Post
    have hDenPos : 0 < min p.uMin (0.005 * p.epsDir) :=
      lt_min p.huMin_pos (by linarith [p.hepsDir_pos])
    have hCancel : 20 * (q.Mfac : ℝ) * (conPsiEff + p.uMax + p.Cdir) / min p.uMin (0.005 * p.epsDir) *
        Real.log (n : ℝ) * min p.uMin (0.005 * p.epsDir) = targetTheta := by
      dsimp only [targetTheta]; field_simp [hDenPos.ne'] <;> ring
    linarith
  -- Split: is some active factor `< 1 / (2 * ln n)`?
  by_cases hSmallRho : ∃ i ∈ r.template.placedSlots,
      concreteRhoCell n j (band3RegionResCell (r.template.region i)) < 1 / (2 * Real.log (n : ℝ))
  · rcases hSmallRho with ⟨i₀, hi₀, hLt⟩
    refine ⟨targetTheta, hThetaPos, ?_, Or.inl le_rfl⟩
    set c₀ := band3RegionResCell (r.template.region i₀)
    have hProps := concreteRhoCell_step_props hnDen (le_trans (le_max_left _ _) hLog40k) hjN c₀ (hPlLive i₀ hi₀)
    have hGrow := (hProps.2.2.2 (hK0Lt i₀ hi₀).le hLt).2
    have hNextLt : concreteRhoCell n (j + 1) c₀ < 1 / Real.log (n : ℝ) := by
      have hUp := hProps.2.1.2
      have hHalf : p.uMax / (n : ℝ) ≤ 1 / (2 * Real.log (n : ℝ)) := by
        rw [div_le_div_iff₀ hnPos (by positivity)]; linarith
      have h2 : 1 / (2 * Real.log (n : ℝ)) + 1 / (2 * Real.log (n : ℝ)) = 1 / Real.log (n : ℝ) := by
        field_simp [hLogPos.ne'] <;> ring
      linarith
    have hSingleRatio : Real.exp (targetTheta / (n : ℝ)) *
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j c₀) ≤
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n (j + 1) c₀) := by
      unfold localAmp
      have hLt1 : concreteRhoCell n j c₀ ≤ 1 / Real.log (n : ℝ) := by
        have : 1 / (2 * Real.log (n : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hLogPos]; linarith
        linarith
      rw [min_eq_left hLt1, min_eq_left hNextLt.le, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hMinLe : min p.uMin (0.005 * p.epsDir) ≤ p.uMin := min_le_left _ _
      have hDiffGe : min p.uMin (0.005 * p.epsDir) / (n : ℝ) ≤ concreteRhoCell n (j + 1) c₀ - concreteRhoCell n j c₀ :=
        le_trans (div_le_div_of_nonneg_right hMinLe hnPos.le) hGrow
      have hM := mul_le_mul_of_nonneg_left hDiffGe (mul_nonneg (conK1Post_pos q).le hLogPos.le)
      have hT : targetTheta / (n : ℝ) ≤ conK1Post q * Real.log (n : ℝ) * (min p.uMin (0.005 * p.epsDir) / (n : ℝ)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hK1MulGe hnPos.le
      linarith
    have hPProd : Real.exp (targetTheta / (n : ℝ)) *
        (∏ i ∈ r.template.placedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i)))) ≤
        ∏ i ∈ r.template.placedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))) := by
      rw [← Finset.mul_prod_erase _ _ hi₀, ← Finset.mul_prod_erase _ _ hi₀, ← mul_assoc]
      exact mul_le_mul hSingleRatio
        (Finset.prod_le_prod₀ (fun _ _ => (localAmp_pos _ _ _).le) fun i hi => hAmpRhoMono i (Finset.mem_of_mem_erase hi))
        (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le) (localAmp_pos _ _ _).le
    have hBProd :
        (∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d)) ≤
        (∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d)) :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
        fun i hi => Finset.prod_le_prod₀ (fun _ _ => (localAmp_pos _ _ _).le) fun d _ => hAmpBetaMono i hi d
    rw [← mul_assoc]
    exact mul_le_mul hPProd hBProd (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
      (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
  · by_cases hSmallBeta : ∃ i ∈ r.freeOpenSlots, ∃ d : PaperBand1DirIdx p.R0,
        r.template.sig i d = true ∧
        concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d < 1 / (2 * Real.log (n : ℝ))
    · rcases hSmallBeta with ⟨i₀, hi₀, d₀, hd₀, hLt⟩
      refine ⟨targetTheta, hThetaPos, ?_, Or.inl le_rfl⟩
      set c₀ := band3RegionResCell (r.template.region i₀)
      have hProps := (band1Beta1_step_props q hn hM hDiv80k hMSize hnSize hLogBig16 hnRate hnLogRate hjN c₀ d₀).2.2.2.2 hLt
      have hSingleRatio : Real.exp (targetTheta / (n : ℝ)) *
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c₀ d₀) ≤
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n (j + 1) c₀ d₀) := by
        unfold localAmp
        have hLt1 : concreteBeta1Cell M_dir n j c₀ d₀ ≤ 1 / Real.log (n : ℝ) := by
          have : 1 / (2 * Real.log (n : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hLogPos]; linarith
          linarith
        rw [min_eq_left hLt1, min_eq_left hProps.2.le, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hMinLe : min p.uMin (0.005 * p.epsDir) ≤ 0.005 * p.epsDir := min_le_right _ _
        have hDiffGe : min p.uMin (0.005 * p.epsDir) / (n : ℝ) ≤
            concreteBeta1Cell M_dir n (j + 1) c₀ d₀ - concreteBeta1Cell M_dir n j c₀ d₀ :=
          le_trans (div_le_div_of_nonneg_right hMinLe hnPos.le) hProps.1
        have hM := mul_le_mul_of_nonneg_left hDiffGe (mul_nonneg (conK1Post_pos q).le hLogPos.le)
        have hT : targetTheta / (n : ℝ) ≤ conK1Post q * Real.log (n : ℝ) * (min p.uMin (0.005 * p.epsDir) / (n : ℝ)) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hK1MulGe hnPos.le
        linarith
      have hInB : Real.exp (targetTheta / (n : ℝ)) *
          (∏ d ∈ Finset.univ.filter (fun d => r.template.sig i₀ d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c₀ d)) ≤
          ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i₀ d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n (j + 1) c₀ d) := by
        have hd0Mem : d₀ ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i₀ d = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀⟩
        rw [← Finset.mul_prod_erase _ _ hd0Mem, ← Finset.mul_prod_erase _ _ hd0Mem, ← mul_assoc]
        exact mul_le_mul hSingleRatio
          (Finset.prod_le_prod₀ (fun _ _ => (localAmp_pos _ _ _).le) fun d _ => hAmpBetaMono i₀ hi₀ d)
          (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le) (localAmp_pos _ _ _).le
      have hBProd : Real.exp (targetTheta / (n : ℝ)) *
          (∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d)) ≤
          ∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d) := by
        rw [← Finset.mul_prod_erase _ _ hi₀, ← Finset.mul_prod_erase _ _ hi₀, ← mul_assoc]
        exact mul_le_mul hInB
          (Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
            fun i hi => Finset.prod_le_prod₀ (fun _ _ => (localAmp_pos _ _ _).le) fun d _ => hAmpBetaMono i (Finset.mem_of_mem_erase hi) d)
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
          (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
      have hPProd : (∏ i ∈ r.template.placedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i)))) ≤
          ∏ i ∈ r.template.placedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))) :=
        Finset.prod_le_prod₀ (fun _ _ => (localAmp_pos _ _ _).le) fun i hi => hAmpRhoMono i hi
      calc Real.exp (targetTheta / (n : ℝ)) * ((∏ i ∈ r.template.placedSlots, _) * (∏ i ∈ r.freeOpenSlots, _))
          = (∏ i ∈ r.template.placedSlots, _) * (Real.exp (targetTheta / (n : ℝ)) * (∏ i ∈ r.freeOpenSlots, _)) := by ring
        _ ≤ _ := mul_le_mul hPProd hBProd (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le))
            (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
    · -- BULK REGIME: every active `ρ_i` and `β₁` is `≥ 1 / (2 * ln n)`!
      push Not at hSmallRho hSmallBeta
      refine ⟨0, le_rfl, ?_, Or.inr ?_⟩
      · rw [zero_div, Real.exp_zero, one_mul]
        exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => (localAmp_pos _ _ _).le) hAmpRhoMono)
          (Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
            fun i hi => Finset.prod_le_prod₀ (fun _ _ => (localAmp_pos _ _ _).le) fun d _ => hAmpBetaMono i hi d)
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
          (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
      · have hEachLe : ∀ x : ℝ, 1 / (2 * Real.log (n : ℝ)) ≤ x →
            localAmp (conK1Post q) (Real.log (n : ℝ)) x * (1 + 1 / x) ≤
              (3 * Real.exp (conK1Post q)) * Real.log (n : ℝ) := fun x hx => by
          have hxPos : 0 < x := lt_of_lt_of_le (by positivity) hx
          have hInv : 1 / x ≤ 2 * Real.log (n : ℝ) := by
            rw [div_le_iff₀ hxPos]; have := (div_le_iff₀ (by positivity : 0 < 2 * Real.log (n : ℝ))).mp hx; linarith
          have h1Inv : 1 + 1 / x ≤ 3 * Real.log (n : ℝ) := by linarith
          have hAmp := (localAmp_bounds (conK1Post_pos q).le hLogPos hxPos.le).2
          calc localAmp (conK1Post q) (Real.log (n : ℝ)) x * (1 + 1 / x)
              ≤ Real.exp (conK1Post q) * (3 * Real.log (n : ℝ)) :=
                mul_le_mul hAmp h1Inv (by positivity) (Real.exp_pos _).le
            _ = (3 * Real.exp (conK1Post q)) * Real.log (n : ℝ) := by ring
        have hPFac : (∏ i ∈ r.template.placedSlots,
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i))) *
                (1 + 1 / concreteRhoCell n j (band3RegionResCell (r.template.region i)))) ≤
            ((3 * Real.exp (conK1Post q)) * Real.log (n : ℝ)) ^ r.template.placedSlots.card := by
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun i hi => mul_nonneg (localAmp_pos _ _ _).le (by have := hRhoPos i hi; positivity))
            fun i hi => hEachLe _ (hSmallRho i hi)
        have hBFac : (∏ i ∈ r.freeOpenSlots,
              ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
                localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) *
                  (1 + 1 / concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d)) ≤
            ((3 * Real.exp (conK1Post q)) * Real.log (n : ℝ)) ^ r.freeState1Count := by
          unfold ConResIdx.freeState1Count
          rw [← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_le_prod₀ (fun i hi => Finset.prod_nonneg fun d hd =>
              mul_nonneg (localAmp_pos _ _ _).le (by have := hBetaPos i hi d (Finset.mem_filter.mp hd).2; positivity))
            fun i hi => by
              rw [← Finset.prod_const]
              exact Finset.prod_le_prod₀ (fun d hd => mul_nonneg (localAmp_pos _ _ _).le (by have := hBetaPos i hi d (Finset.mem_filter.mp hd).2; positivity))
                fun d hd => hEachLe _ (hSmallBeta i hi d (Finset.mem_filter.mp hd).2)
        have hFacLe : r.template.placedSlots.card + r.freeState1Count ≤ q.Mfac := conRes_fac_le_Mfac q hQD hMLe r
        have hOpLe : r.freeOpenSlots.card ≤ q.Mfac := by
          have hPL : r.pathLen ≤ p.Mstk := by dsimp only [p]; cases r <;> dsimp [ConResIdx.pathLen] <;> omega
          have h1 : r.freeOpenSlots.card ≤ 2 * p.Mstk + 1 := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
          have hD1 : 1 ≤ q.D := q.hD_pos
          dsimp only [p] at h1 ⊢; unfold ScheduleBase.DEMParams.Mfac; nlinarith
        have hExpK2 : Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) ≤ Real.exp (2 * conK2Post q) := by
          apply Real.exp_le_exp.mpr
          have hj2 : (j : ℝ) / (n : ℝ) ≤ 2 := by
            rw [div_le_iff₀ hnPos]
            have h1 : (j : ℝ) ≤ certMass * (n : ℝ) := le_trans (Nat.cast_le.mpr hjN.le) (Nat.floor_le (by unfold certMass; positivity))
            have h2 : certMass ≤ 2 := by unfold certMass; norm_num
            nlinarith
          nlinarith [conK2Post_pos q]
        have hLPos : 0 < egloL n := egloL_pos (by omega)
        have hLogPowCancel : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (Real.log (n : ℝ)) ^ q.Mfac ≤ 1 := by
          have hL1 : 1 ≤ egloL n := egloL_ge_one hn3
          have h1 : (Real.log (n : ℝ)) ^ q.Mfac ≤ (egloL n) ^ (3 * q.Mfac) := by
            rw [← egloL_sq_eq_log (by omega : 1 ≤ n), ← pow_mul]
            exact pow_le_pow_right₀ hL1 (by omega)
          have hEq : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (egloL n) ^ (3 * q.Mfac) = 1 := by
            rw [show (egloL n) ^ (3 * q.Mfac) = (egloL n) ^ (3 * (q.Mfac : ℝ)) by
              rw [show (3 * (q.Mfac : ℝ)) = ((3 * q.Mfac : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast],
              ← Real.rpow_add hLPos, neg_add_cancel, Real.rpow_zero]
          calc (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (Real.log (n : ℝ)) ^ q.Mfac
              ≤ (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (egloL n) ^ (3 * q.Mfac) :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hLPos _).le
            _ = 1 := hEq
        have hEClock99 : egloEClock p n j ≤ (n : ℝ) ^ (-((99 / 800 : ℝ) * p.eta1)) * conResFV n j := by
          unfold conResFV
          have hEPos : 0 < egloEClock p n j := egloEClock_pos p n j
          have hEHi : egloEClock p n j ≤ (n : ℝ) ^ (-(p.eta1 / 8)) :=
            (egloEClock_bounds p (by omega : 1 < n) le_rfl (by dsimp only [N, p]; rw [certScheduleBaseActual_T]; exact hjN.le)).2.1
          have hSplit : egloEClock p n j = (egloEClock p n j) ^ ((99 : ℝ) / 100) * (egloEClock p n j) ^ ((1 : ℝ) / 100) := by
            rw [← Real.rpow_add hEPos]; norm_num
          conv_lhs => rw [hSplit]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hEPos _).le
          calc (egloEClock p n j) ^ ((99 : ℝ) / 100)
              ≤ ((n : ℝ) ^ (-(p.eta1 / 8))) ^ ((99 : ℝ) / 100) :=
                Real.rpow_le_rpow hEPos.le hEHi (by norm_num)
            _ = (n : ℝ) ^ (-((99 / 800 : ℝ) * p.eta1)) := by
                rw [← Real.rpow_mul hnPos.le]; congr 1; ring
        have hBase1 : 1 ≤ (3 * Real.exp (conK1Post q)) * Real.log (n : ℝ) := by
          have := Real.one_le_exp (conK1Post_pos q).le; nlinarith
        have hProdCombined :
            ((3 * Real.exp (conK1Post q)) * Real.log (n : ℝ)) ^ r.template.placedSlots.card *
            ((3 * Real.exp (conK1Post q)) * Real.log (n : ℝ)) ^ r.freeState1Count ≤
            (3 * Real.exp (conK1Post q)) ^ q.Mfac * (Real.log (n : ℝ)) ^ q.Mfac := by
          rw [← pow_add, ← mul_pow]
          exact pow_le_pow_right₀ hBase1 hFacLe
        have hGVLe : conResPostGV q r j ≤
            Real.exp (2 * conK2Post q) * (3 * Real.exp (conK1Post q)) ^ q.Mfac *
              (n : ℝ) ^ (-((99 / 800 : ℝ) * p.eta1)) * conResFV n j := by
          unfold conResPostGV
          have h1 := mul_le_mul hPFac hBFac
            (Finset.prod_nonneg fun i hi => Finset.prod_nonneg fun d hd =>
              mul_nonneg (localAmp_pos _ _ _).le (by have := hBetaPos i hi d (Finset.mem_filter.mp hd).2; positivity))
            (by positivity)
          have h2 := le_trans h1 hProdCombined
          have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hExpK2
              (mul_nonneg (egloEClock_pos p n j).le (Real.rpow_pos_of_pos hLPos (-(3 * (q.Mfac : ℝ)))).le))
            h2 (mul_nonneg (Finset.prod_nonneg fun i hi => mul_nonneg (localAmp_pos _ _ _).le (by have := hRhoPos i hi; positivity))
              (Finset.prod_nonneg fun i hi => Finset.prod_nonneg fun d hd =>
                mul_nonneg (localAmp_pos _ _ _).le (by have := hBetaPos i hi d (Finset.mem_filter.mp hd).2; positivity)))
            (mul_nonneg (mul_nonneg (egloEClock_pos p n j).le (Real.rpow_pos_of_pos hLPos (-(3 * (q.Mfac : ℝ)))).le) (Real.exp_pos _).le)
          calc conResPostGV q r j
              ≤ egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (2 * conK2Post q) *
                  ((3 * Real.exp (conK1Post q)) ^ q.Mfac * (Real.log (n : ℝ)) ^ q.Mfac) := by
                unfold conResPostGV; simpa only [mul_assoc] using h3
            _ = (Real.exp (2 * conK2Post q) * (3 * Real.exp (conK1Post q)) ^ q.Mfac) *
                  ((egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (Real.log (n : ℝ)) ^ q.Mfac) * egloEClock p n j := by ring
            _ ≤ (Real.exp (2 * conK2Post q) * (3 * Real.exp (conK1Post q)) ^ q.Mfac) * 1 *
                  ((n : ℝ) ^ (-((99 / 800 : ℝ) * p.eta1)) * conResFV n j) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hLogPowCancel (by positivity)) hEClock99 (egloEClock_pos _ _ _).le (by positivity)
            _ = _ := by ring
        have hInvPow : C_bulk * (n : ℝ) ^ (-((99 / 800 : ℝ) * p.eta1)) ≤ 1 := by
          have hEq : (n : ℝ) ^ ((99 / 800 : ℝ) * p.eta1) * (n : ℝ) ^ (-((99 / 800 : ℝ) * p.eta1)) = 1 := by
            rw [← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero]
          calc C_bulk * (n : ℝ) ^ (-((99 / 800 : ℝ) * p.eta1))
              ≤ (n : ℝ) ^ ((99 / 800 : ℝ) * p.eta1) * (n : ℝ) ^ (-((99 / 800 : ℝ) * p.eta1)) :=
                mul_le_mul_of_nonneg_right hBulkPow (Real.rpow_pos_of_pos hnPos _).le
            _ = 1 := hEq
        have hOpR : (r.freeOpenSlots.card : ℝ) + 1 ≤ (q.Mfac : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hOpLe 1
        have hDenPos : 0 < 0.25 * ((1 / 100 : ℝ) * p.c0) := by have := p.c0_pos; positivity
        have hPsiPos : 0 ≤ conPsiEff := by linarith [conPsiEff_ge_two]
        calc ((r.freeOpenSlots.card : ℝ) + 1) * conPsiEff * (conBeta0Inv * conResPostGV q r j)
            ≤ ((q.Mfac : ℝ) + 1) * conPsiEff * (conBeta0Inv *
                (Real.exp (2 * conK2Post q) * (3 * Real.exp (conK1Post q)) ^ q.Mfac *
                  (n : ℝ) ^ (-((99 / 800 : ℝ) * p.eta1)) * conResFV n j)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hOpR hPsiPos)
                (mul_le_mul_of_nonneg_left hGVLe conBeta0Inv_pos.le)
                (mul_nonneg conBeta0Inv_pos.le (by
                  unfold conResPostGV
                  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (egloEClock_pos _ _ _).le (Real.rpow_pos_of_pos hLPos _).le)
                    (Real.exp_pos _).le) (Finset.prod_nonneg fun i hi => mul_nonneg (localAmp_pos _ _ _).le (by have := hRhoPos i hi; positivity)))
                    (Finset.prod_nonneg fun i hi => Finset.prod_nonneg fun d hd =>
                      mul_nonneg (localAmp_pos _ _ _).le (by have := hBetaPos i hi d (Finset.mem_filter.mp hd).2; positivity))))
                (by positivity)
          _ = (C_bulk * (n : ℝ) ^ (-((99 / 800 : ℝ) * p.eta1))) * (0.25 * ((1 / 100 : ℝ) * p.c0) * conResFV n j) := by
              dsimp only [C_bulk, p]; field_simp [hDenPos.ne', certScheduleBaseActual.c0_pos.ne']
          _ ≤ 1 * (0.25 * ((1 / 100 : ℝ) * p.c0) * conResFV n j) :=
              mul_le_mul_of_nonneg_right hInvPow (mul_nonneg hDenPos.le (Real.rpow_pos_of_pos (egloEClock_pos _ _ _) _).le)
          _ = _ := one_mul _

/-- Elementary 3-line exponential lower bound: for `0 ≤ y ≤ 1/2`, `Real.exp (-(y + 2 * y^2)) ≤ 1 - y`. -/
private lemma exp_neg_quad_le_one_sub {y : ℝ} (hy0 : 0 ≤ y) (hyHalf : y ≤ 1 / 2) :
    Real.exp (-(y + 2 * y ^ 2)) ≤ 1 - y := by
  have h1 : 1 + y + 2 * y ^ 2 ≤ Real.exp (y + 2 * y ^ 2) := by
    linarith [Real.add_one_le_exp (y + 2 * y ^ 2)]
  have hDenPos : 0 < 1 + y + 2 * y ^ 2 := by positivity
  have hProd : 1 ≤ (1 - y) * (1 + y + 2 * y ^ 2) := by nlinarith
  rw [Real.exp_neg]
  exact le_trans (inv_anti₀ hDenPos h1) ((inv_le_iff_one_le_mul₀ hDenPos).mpr (by linarith [hProd]))

set_option maxHeartbeats 4800000 in
/-- Exact one-step linear approximation of `conResVRef` and exact one-step lower bound on `conResBarrierExact`! -/
theorem conResBarrierExact_and_vRef_step_bounds (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (M_dir : ℕ) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ)) :
    ∃ (C_step : ℝ) (N_step : ℕ), 0 ≤ C_step ∧ 3 ≤ N_step ∧
      ∀ (n : ℕ), N_step ≤ n →
        ∀ (RB2 R_bdy m_micro D₀ M j : ℕ) (hm : 0 < m_micro) (hMLe : M ≤ certScheduleBaseActual.Mstk)
          (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M),
          let N := Nat.floor (certMass * (n : ℝ))
          conResKAct (N := N) q r < j → ∀ (hjN : j < N),
          let hn : 0 < n := by by_contra h0; have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0; subst hn0; simp [N] at hjN
          (∀ i ∈ r.template.placedSlots,
            paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) →
          let hExit := conResHExit hn M_dir RB2 r j
          let hCre := conResCreateLin r j
          let hPro := conResPromoLin r j
          let vRef0 := conResVRef hn M_dir RB2 R_bdy hm D₀ r j
          let vRef1 := conResVRef hn M_dir RB2 R_bdy hm D₀ r (j + 1)
          let vSc0 := conResVScale hn M_dir RB2 R_bdy hm D₀ r j
          let vScEx0 := conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r j
          let fV0 := conResFV n j
          let W0 := conResWCrit q hn M_dir RB2 R_bdy hm D₀ r j
          (∀ i ∈ r.template.placedSlots, 0 < concreteRhoCell n j (band3RegionResCell (r.template.region i))) ∧
          (∀ i ∈ r.freeOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0,
            r.template.sig i d = true → 0 < concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) ∧
          |vRef1 - vRef0 - (-hExit + hCre + hPro) * vRef0| ≤
            C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0 ∧
          ∃ θLogDeriv : ℝ, 0 ≤ θLogDeriv ∧
            (20 * (q.Mfac : ℝ) * (conPsiEff + certScheduleBaseActual.uMax + certScheduleBaseActual.Cdir) * Real.log (n : ℝ) ≤ θLogDeriv ∨
             ((r.freeOpenSlots.card : ℝ) + 1) * conPsiEff * (conBeta0Inv * conResPostGV q r j) ≤
               0.25 * ((1 / 100 : ℝ) * certScheduleBaseActual.c0) * fV0) ∧
            (((1 / 100 : ℝ) * certScheduleBaseActual.c0) * (Real.log (n : ℝ) / (n : ℝ)) - hExit + hCre + hPro) * (fV0 * vScEx0) +
              (2 * (certScheduleBaseActual.c0 * Real.log (n : ℝ) + θLogDeriv + conK2Post q -
                    (r.freeState1Count : ℝ) * certScheduleBaseActual.Cdir) / (n : ℝ) - 2 * hExit) * W0 -
              C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (vSc0 + W0) ≤
              conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) -
                conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j := by
  let p := certScheduleBaseActual
  set D_nat := Fintype.card (PaperBand1DirIdx p.R0)
  set D_R : ℝ := (D_nat : ℝ)
  set K_op : ℕ := 2 * p.Mstk + 1
  set K_tot : ℕ := 3 * p.Mstk + 1
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  -- Pull threshold from `conRes_postGV_two_regime_dichotomy`:
  rcases conRes_postGV_two_regime_dichotomy q hQD M_dir hM hDiv80k hMSize with ⟨N_reg, hNreg3, hDich⟩
  -- Extra size thresholds so all step increments `δ_i, errQ, (uMax+1)/n ≤ 1/4`:
  set c_cap : ℝ := 0.45 * certEpsDir
  set L_b1 : ℝ := p.uMax + 1
  set C_deltaQ : ℝ := conPsiEff + certAlphaDiscStepLip + 1
  have hN_small : ∃ N_sm : ℕ, 3 ≤ N_sm ∧ ∀ n ≥ N_sm,
      C_deltaQ * Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 4 ∧
      (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) ∧
      8 * (p.uMax + 1) ≤ (0.225 * certEpsDir) * (n : ℝ) ∧
      2 * (p.uMax + 1) * Real.log (n : ℝ) ≤ (n : ℝ) ∧
      max 40000 (Real.exp (10 / (0.45 * certEpsDir))) ≤ Real.log (n : ℝ) ∧
      2 * certMassDen ≤ n := by
    have hR : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun x => by simp
    have hT : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      hR.comp tendsto_natCast_atTop_atTop
    have hCpos : 0 < C_deltaQ := by unfold C_deltaQ certAlphaDiscStepLip; linarith [conPsiEff_ge_two]
    have hEps1 : 0 < min (1 / (4 * C_deltaQ)) (1 / (2 * (p.uMax + 1))) := by
      have : 0 < p.uMax + 1 := (by linarith [p.huMax_ge1]); positivity
    rcases Metric.tendsto_atTop.mp hT _ hEps1 with ⟨Na, hNa⟩
    rcases exists_N_const_le_log_pow (max 40000 (Real.exp (10 / (0.45 * certEpsDir)))) 1 Nat.zero_lt_one with ⟨Nb, hNb, hLogB'⟩
    have hLogB : ∀ n ≥ Nb, max 40000 (Real.exp (10 / (0.45 * certEpsDir))) ≤ Real.log (n : ℝ) :=
      fun n hn => by simpa [pow_one] using hLogB' n hn
    let Nc : ℕ := max (2 * certMassDen)
      (max (Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)))
           (Nat.ceil (8 * (p.uMax + 1) / (0.225 * certEpsDir))))
    refine ⟨max (max Na Nb) (max 3 Nc), le_trans (le_max_left _ _) (le_max_right _ _), fun n hn => ?_⟩
    have hn3 : 3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hDist := hNa n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) hnPos.le)] at hDist
    have h1 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / (4 * C_deltaQ) := le_trans hDist.le (min_le_left _ _)
    have h2 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / (2 * (p.uMax + 1)) := le_trans hDist.le (min_le_right _ _)
    refine ⟨?_, ?_, ?_, ?_, hLogB n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))⟩
    · rw [mul_div_assoc]; calc C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) ≤ C_deltaQ * (1 / (4 * C_deltaQ)) :=
            mul_le_mul_of_nonneg_left h1 hCpos.le
        _ = 1 / 4 := by field_simp [hCpos.ne']
    · have hC : Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) ≤ n :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
      have hM := (div_le_iff₀ (by positivity : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir)).mp (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hC))
      linarith
    · have hC : Nat.ceil (8 * (p.uMax + 1) / (0.225 * certEpsDir)) ≤ n :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
      have hM := (div_le_iff₀ (by positivity : (0 : ℝ) < 0.225 * certEpsDir)).mp (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hC))
      linarith
    · have hM := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * (p.uMax + 1) by linarith [p.huMax_ge1])
      rw [← mul_div_assoc, div_le_iff₀ hnPos] at hM
      have hCancel : 2 * (p.uMax + 1) * (1 / (2 * (p.uMax + 1))) = 1 := by
        have : 2 * (p.uMax + 1) ≠ 0 := by linarith [p.huMax_ge1]
        exact mul_one_div_cancel this
      rw [hCancel] at hM; linarith
  rcases hN_small with ⟨N_sm, hNsm3, hSmall⟩
  -- Define explicit `n`-independent constant `C_step`!
  set C_e1 : ℝ := 4 * L_b1 ^ 2 / c_cap
  set C_stepB : ℝ := 2 * L_b1 / c_cap + C_e1
  set C_metz : ℝ := D_R * C_e1 + (D_R * C_stepB) ^ 2
  set C_bStep : ℝ := max p.uMax (D_R * p.Cdir + C_metz)
  set C_Bquad : ℝ := ((K_tot : ℝ) ^ 2) * ((320000 : ℝ) ^ K_tot) * (C_bStep ^ 2) +
      (K_op : ℝ) * ((320000 : ℝ) ^ K_tot) * C_metz
  set C_Q1 : ℝ := (C_deltaQ ^ 2 / 2 + certAlphaDiscStepLip / 2)
  set C_Qquad : ℝ := (K_op : ℝ) * C_Q1 + ((K_op : ℝ) ^ 2) * (C_deltaQ ^ 2)
  set C_PQB : ℝ := C_Qquad * ((320000 : ℝ) ^ K_tot) + C_Bquad +
      ((K_op : ℝ) * C_deltaQ) * ((K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep)
  set C_W : ℝ := 2 * (K_op : ℝ) * (C_Q1 + 2 * C_deltaQ ^ 2 + D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3))
  set C_T1extra : ℝ := ((1 / 100 : ℝ) * p.c0) * (C_PQB + ((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * ((320000 : ℝ) ^ K_tot))
  set C_step : ℝ := C_PQB + C_T1extra + C_W + 1
  have hCdeltaQ0 : 0 ≤ C_deltaQ := by dsimp only [C_deltaQ]; unfold certAlphaDiscStepLip; linarith [conPsiEff_ge_two]
  have hCbStep0 : 0 ≤ C_bStep := le_trans (by linarith [p.huMax_ge1]) (le_max_left _ _)
  have hCQ10 : 0 ≤ C_Q1 := by dsimp only [C_Q1]; unfold certAlphaDiscStepLip; positivity
  have hCPQB0 : 0 ≤ C_PQB := by
    dsimp only [C_PQB, C_Qquad, C_Bquad, C_metz, C_e1, c_cap]; positivity
  have hCT1extra0 : 0 ≤ C_T1extra := by
    have := p.c0_pos; dsimp only [C_T1extra]; positivity
  have hCW0 : 0 ≤ C_W := by
    dsimp only [C_W]; positivity
  have hCstep0 : 0 ≤ C_step := by dsimp only [C_step]; linarith
  refine ⟨C_step, max N_reg N_sm, hCstep0, le_trans hNreg3 (le_max_left _ _), ?_⟩
  intro n hnGe RB2 R_bdy m_micro D₀ M j hm hMLe r N hkActLt hjN hn hPlLive hExit hCre hPro vRef0 vRef1 vSc0 vScEx0 fV0 W0
  have hn3 : 3 ≤ n := le_trans hNreg3 (le_trans (le_max_left _ _) hnGe)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hSm := hSmall n (le_trans (le_max_right _ _) hnGe)
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := le_trans (by norm_num) (le_trans (le_max_left _ _) hSm.2.2.2.2.1)
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith
  have hLogBig16 : max 16 (Real.exp (10 / (0.45 * certEpsDir))) ≤ Real.log (n : ℝ) :=
    le_trans (max_le_max_right _ (by norm_num)) hSm.2.2.2.2.1
  have hDichR := hDich n (le_trans (le_max_left _ _) hnGe) hMLe r hkActLt hjN hPlLive
  rcases hDichR with ⟨hRhoPos, hBetaPos, θLogDeriv, hθ0, hAmpStep, hRegime⟩
  have hPL : r.pathLen ≤ p.Mstk := by dsimp only [p]; cases r <;> dsimp [ConResIdx.pathLen] <;> omega
  have hPlCard : r.template.placedSlots.card ≤ p.Mstk := le_trans r.template.placedSlots_card_le hPL
  have hOpCard : r.freeOpenSlots.card ≤ K_op :=
    le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
  have hInvN : (1 : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right hLogGe1 hnPos.le
  have hInvN2 : (1 : ℝ) / (n : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  -- Helper: `P_Q(j)` and `P_Q(j + 1)` ratio bound via `concreteQSlHat_step_ratio_sub_approx` + `prod_sub_prod_linear_err`!
  let δQ : Fin (2 * r.pathLen + 1) → ℝ := fun i =>
    let c := band3RegionResCell (r.template.region i)
    concreteHLowMax p.C0 p.uMax p.eta1 n j +
    concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ))
  let qRat : Fin (2 * r.pathLen + 1) → ℝ := fun i =>
    concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) /
    concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))
  have hQRatBounds : ∀ i ∈ r.freeOpenSlots,
      0 ≤ δQ i ∧ δQ i ≤ C_deltaQ * Real.log (n : ℝ) / (n : ℝ) ∧
      |qRat i| ≤ 1 ∧ |(1 : ℝ) - qRat i - δQ i| ≤ C_Q1 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) ∧
      |qRat i - 1| ≤ C_deltaQ * Real.log (n : ℝ) / (n : ℝ) := fun i _ => by
    set c := band3RegionResCell (r.template.region i)
    have hδ0 : 0 ≤ δQ i := by
      dsimp only [δQ]; unfold concreteHLowMax
      have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos
      have := concreteAlphaDiscDerivBarGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c
      positivity
    have hδLe : δQ i ≤ conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp only [δQ]; unfold concreteHLowMax conPsiEff
      have hA := concreteCellAlphaBarGen_le_const hn3 p.R0 M_dir RB2 hjN.le c
      have hDC : 0 ≤ D_R * p.Cdir := mul_nonneg (Nat.cast_nonneg _) p.Cdir_pos.le
      have hAM := mul_le_mul_of_nonneg_right hA (div_nonneg hLogPos.le hnPos.le)
      linarith [show 20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ) / (n : ℝ) =
        (20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) by ring,
        show (0 : ℝ) ≤ (D_R * p.Cdir + 2) * (Real.log (n : ℝ) / (n : ℝ)) by positivity]
    have hApp := concreteQSlHat_step_ratio_sub_approx hn3 p.R0 M_dir RB2 p.C0_pos.le (by linarith [p.huMax_ge1] : (0 : ℝ) ≤ p.uMax) p.eta1_pos.le j c
    set errQ := certAlphaDiscStepLip * Real.log (n : ℝ) / (2 * (n : ℝ) ^ 2)
    have hErrQLe : errQ ≤ (certAlphaDiscStepLip / 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      dsimp only [errQ]
      have hLip0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
      have hLogSq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      calc certAlphaDiscStepLip * Real.log (n : ℝ) / (2 * (n : ℝ) ^ 2)
          = (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / (n : ℝ) ^ 2) := by ring
        _ ≤ (certAlphaDiscStepLip / 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLogSq (by positivity)) (by positivity)
    have hSumδErr : δQ i + errQ ≤ C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) := by
      have hErr1 : errQ ≤ certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) := by
        dsimp only [errQ]
        have hLip0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have h2n : (n : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
        calc certAlphaDiscStepLip * Real.log (n : ℝ) / (2 * (n : ℝ) ^ 2)
            ≤ certAlphaDiscStepLip * Real.log (n : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hnPos h2n
          _ = certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) := by ring
      dsimp only [C_deltaQ]; linarith [show 0 ≤ 1 * (Real.log (n : ℝ) / (n : ℝ)) by positivity]
    have hAppBound : |(1 : ℝ) - qRat i - δQ i| ≤ C_Q1 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      have hSq : (δQ i + errQ) ^ 2 / 2 ≤ (C_deltaQ ^ 2 / 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
        have hErr0 : 0 ≤ errQ := by dsimp only [errQ]; unfold certAlphaDiscStepLip; positivity
        have hP := pow_le_pow_left₀ (by linarith) hSumδErr 2
        rw [mul_pow, div_pow] at hP
        linarith
      have hApp' : |(1 : ℝ) - qRat i - δQ i| ≤ (δQ i + errQ) ^ 2 / 2 + errQ := hApp
      dsimp only [C_Q1]; linarith
    have hQPos : 0 < qRat i := div_pos (Real.exp_pos _) (Real.exp_pos _)
    have hQLe1 : qRat i ≤ 1 := by
      dsimp only [qRat]; unfold concreteQSlCell concreteQSlHatGen concreteAlphaTotGen
      rw [div_le_one (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have hInc : 0 ≤ (∫ x in (0 : ℝ)..(1 / (n : ℝ)),
            concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c x) +
            20 * p.C0 * p.uMax * p.eta1 / (n : ℝ) :=
        add_nonneg (intervalIntegral.integral_nonneg (by positivity) fun x hx =>
            concreteAlphaDiscDerivBarStepGen_nonneg _ _ _ _ hn _ _ _ j c hx.1)
          (by have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity)
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      have hMul := mul_nonneg hInc hLogPos.le
      set S_j : ℝ := ∑ s ∈ Finset.range j, ∫ x in (0 : ℝ)..(1 / (n : ℝ)),
        concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 s c x
      set I_j : ℝ := ∫ x in (0 : ℝ)..(1 / (n : ℝ)),
        concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c x
      have hAlg : (S_j + I_j + 20 * p.C0 * p.uMax * p.eta1 * (((j : ℝ) + 1) / (n : ℝ))) * Real.log (n : ℝ) =
          (S_j + 20 * p.C0 * p.uMax * p.eta1 * ((j : ℝ) / (n : ℝ))) * Real.log (n : ℝ) +
          (I_j + 20 * p.C0 * p.uMax * p.eta1 / (n : ℝ)) * Real.log (n : ℝ) := by ring
      dsimp only [S_j, I_j] at hAlg; linarith
    have hQDiff : |qRat i - 1| ≤ C_deltaQ * Real.log (n : ℝ) / (n : ℝ) := by
      rw [abs_of_nonpos (by linarith), neg_sub]
      -- Direct 1-line proof: `qRat i = exp(-Δα)` so `1 - qRat i ≤ Δα ≤ δQ i + errQ ≤ C_deltaQ * ln n / n`!
      have hDirect : 1 - qRat i ≤ δQ i + errQ := by
        -- From `1 - exp(-u) ≤ u` applied to `Δα`!
        set g : ℝ → ℝ := fun x => concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid)
          (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c x
        have hQuad := left_integral_error (g := g) (h := 1 / (n : ℝ)) (L := certAlphaDiscStepLip)
          (by positivity)
          ((concreteAlphaDiscDerivBarStepGen_continuous hn p.R0 M_dir RB2 j c).continuousOn)
          (fun x hx => concreteAlphaDiscDerivBarStepGen_bounds hn3 p.R0 M_dir RB2 j c hx.1)
        have hg0 : g 0 = concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c :=
          concreteAlphaDiscDerivBarStepGen_zero _ _ _ _ hn p.R0 M_dir RB2 j c
        set Δα : ℝ := ((∫ x in (0 : ℝ)..(1 / (n : ℝ)), g x) + 20 * p.C0 * p.uMax * p.eta1 / (n : ℝ)) * Real.log (n : ℝ)
        have hRatEq : qRat i = Real.exp (-Δα) := by
          dsimp only [qRat, Δα, g]; unfold concreteQSlCell concreteQSlHatGen concreteAlphaTotGen
          rw [← Real.exp_sub]; congr 1; rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; ring
        rw [hRatEq]
        have hExp1 : 1 - Real.exp (-Δα) ≤ Δα := by linarith [Real.add_one_le_exp (-Δα)]
        have hΔHi : Δα ≤ δQ i + errQ := by
          dsimp only [Δα, δQ, errQ]; unfold concreteHLowMax
          have hI := hQuad.2; rw [hg0] at hI
          have hMul := mul_le_mul_of_nonneg_right hI hLogPos.le
          have hE1 : (1 / (n : ℝ)) * concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c * Real.log (n : ℝ) +
              20 * p.C0 * p.uMax * p.eta1 / (n : ℝ) * Real.log (n : ℝ) =
              20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ) / (n : ℝ) +
              concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ)) := by ring
          have hE2 : certAlphaDiscStepLip * (1 / (n : ℝ)) ^ 2 / 2 * Real.log (n : ℝ) =
              certAlphaDiscStepLip * Real.log (n : ℝ) / (2 * (n : ℝ) ^ 2) := by field_simp [hnPos.ne']
          linarith
        linarith
      rw [mul_div_assoc]; exact le_trans hDirect hSumδErr
    refine ⟨hδ0, by rw [mul_div_assoc]; exact le_trans hδLe (mul_le_mul_of_nonneg_right (by dsimp only [C_deltaQ]; unfold certAlphaDiscStepLip; linarith) (by positivity)),
      by rw [abs_of_pos hQPos]; exact hQLe1, hAppBound, hQDiff⟩
  have hqPos : ∀ i, 0 < qRat i := fun i => div_pos (Real.exp_pos _) (Real.exp_pos _)
  -- 1. Product ratio `P_Q(j + 1) / P_Q(j)`:
  set P_Q0 : ℝ := ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))
  set P_Q1 : ℝ := ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i))
  have hPQ0Pos : 0 < P_Q0 := Finset.prod_pos fun _ _ => Real.exp_pos _
  have hPQRatEq : P_Q1 / P_Q0 = ∏ i ∈ r.freeOpenSlots, qRat i := by
    dsimp only [P_Q0, P_Q1, qRat]; rw [← Finset.prod_div_distrib]
  have hPQLin : |(P_Q1 / P_Q0) - (1 - ∑ i ∈ r.freeOpenSlots, δQ i)| ≤
      C_Qquad * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
    rw [hPQRatEq]
    have hProd := prod_sub_prod_linear_err r.freeOpenSlots (fun _ => (1 : ℝ)) qRat le_rfl
      (div_nonneg (mul_nonneg hCdeltaQ0 hLogPos.le) hnPos.le)
      (fun _ _ => by norm_num) (fun i hi => (hQRatBounds i hi).2.2.1) (fun i hi => (hQRatBounds i hi).2.2.2.2)
    simp only [Finset.prod_const_one, mul_one, one_pow] at hProd
    have hSumErr : |(∑ i ∈ r.freeOpenSlots, (qRat i - 1)) - (- ∑ i ∈ r.freeOpenSlots, δQ i)| ≤
        (r.freeOpenSlots.card : ℝ) * (C_Q1 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) := by
      have hEq : (∑ i ∈ r.freeOpenSlots, (qRat i - 1)) - (- ∑ i ∈ r.freeOpenSlots, δQ i) =
          ∑ i ∈ r.freeOpenSlots, -(1 - qRat i - δQ i) := by
        rw [sub_neg_eq_add, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hEq]
      calc |∑ i ∈ r.freeOpenSlots, -(1 - qRat i - δQ i)|
          ≤ ∑ i ∈ r.freeOpenSlots, |-(1 - qRat i - δQ i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ r.freeOpenSlots, C_Q1 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
            Finset.sum_le_sum fun i hi => by rw [abs_neg]; exact (hQRatBounds i hi).2.2.2.1
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hOpR : (r.freeOpenSlots.card : ℝ) ≤ (K_op : ℝ) := by exact_mod_cast hOpCard
    have hTri : |(∏ i ∈ r.freeOpenSlots, qRat i) - (1 - ∑ i ∈ r.freeOpenSlots, δQ i)| ≤
        |(∏ i ∈ r.freeOpenSlots, qRat i) - 1 - ∑ i ∈ r.freeOpenSlots, (qRat i - 1)| +
        |(∑ i ∈ r.freeOpenSlots, (qRat i - 1)) - (- ∑ i ∈ r.freeOpenSlots, δQ i)| := by
      have hSplit : (∏ i ∈ r.freeOpenSlots, qRat i) - (1 - ∑ i ∈ r.freeOpenSlots, δQ i) =
          ((∏ i ∈ r.freeOpenSlots, qRat i) - 1 - ∑ i ∈ r.freeOpenSlots, (qRat i - 1)) +
          ((∑ i ∈ r.freeOpenSlots, (qRat i - 1)) - (- ∑ i ∈ r.freeOpenSlots, δQ i)) := by ring
      rw [hSplit]; exact abs_add_le _ _
    have hQ1NN : 0 ≤ C_Q1 := by dsimp only [C_Q1]; unfold certAlphaDiscStepLip; positivity
    have hC1 := mul_le_mul_of_nonneg_right hOpR (mul_nonneg hQ1NN (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2))
    have hC2 : (r.freeOpenSlots.card : ℝ) ^ 2 * (C_deltaQ * Real.log (n : ℝ) / (n : ℝ)) ^ 2 ≤
        (K_op : ℝ) ^ 2 * C_deltaQ ^ 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      have hEq : (C_deltaQ * Real.log (n : ℝ) / (n : ℝ)) ^ 2 = C_deltaQ ^ 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by ring
      rw [hEq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hOpR 2) (sq_nonneg _)) (by positivity)
    dsimp only [C_Qquad]; linarith
  have hPQDiffBound : |P_Q1 / P_Q0 - 1| ≤ (K_op : ℝ) * C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) := by
    rw [hPQRatEq]
    have hProdLe1 : ∏ i ∈ r.freeOpenSlots, qRat i ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (hqPos i).le) (fun i hi => by
        have := (hQRatBounds i hi).2.2.1; rwa [abs_of_pos (hqPos i)] at this)
    rw [abs_of_nonpos (by linarith), neg_sub]
    -- Use `1 - ∏ a_i ≤ ∑ (1 - a_i)` for `a_i ∈ [0, 1]`!
    have hOneSubProd : ∀ (S : Finset (Fin (2 * r.pathLen + 1))),
        (∀ i ∈ S, 0 ≤ qRat i ∧ qRat i ≤ 1) → 1 - ∏ i ∈ S, qRat i ≤ ∑ i ∈ S, (1 - qRat i) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hS
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have haB := hS a (Finset.mem_insert_self _ _)
        have hsB := ih fun i hi => hS i (Finset.mem_insert_of_mem hi)
        have hPs : 0 ≤ ∏ i ∈ s, qRat i := Finset.prod_nonneg fun i hi => (hS i (Finset.mem_insert_of_mem hi)).1
        have hPs1 : ∏ i ∈ s, qRat i ≤ 1 := Finset.prod_le_one₀ (fun i hi => (hS i (Finset.mem_insert_of_mem hi)).1)
          (fun i hi => (hS i (Finset.mem_insert_of_mem hi)).2)
        nlinarith only [haB.1, haB.2, hsB, hPs, hPs1]
    have h1 := hOneSubProd r.freeOpenSlots fun i hi =>
      ⟨(hqPos i).le, by
        have := (hQRatBounds i hi).2.2.1; rwa [abs_of_pos (hqPos i)] at this⟩
    have hSumLe : ∑ i ∈ r.freeOpenSlots, (1 - qRat i) ≤ (r.freeOpenSlots.card : ℝ) * (C_deltaQ * Real.log (n : ℝ) / (n : ℝ)) := by
      calc _ ≤ ∑ _i ∈ r.freeOpenSlots, (C_deltaQ * Real.log (n : ℝ) / (n : ℝ)) :=
            Finset.sum_le_sum fun i hi => by
              have hA := (hQRatBounds i hi).2.2.2.2
              have hP := (hQRatBounds i hi).2.2.1
              rw [abs_of_pos (hqPos i)] at hP
              rw [abs_of_nonpos (by linarith), neg_sub] at hA; exact hA
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hOpR : (r.freeOpenSlots.card : ℝ) ≤ (K_op : ℝ) := by exact_mod_cast hOpCard
    have hC0 : 0 ≤ C_deltaQ := by unfold C_deltaQ certAlphaDiscStepLip; linarith [conPsiEff_ge_two]
    calc 1 - ∏ i ∈ r.freeOpenSlots, qRat i
        ≤ (r.freeOpenSlots.card : ℝ) * (C_deltaQ * Real.log (n : ℝ) / (n : ℝ)) := le_trans h1 hSumLe
      _ ≤ (K_op : ℝ) * (C_deltaQ * Real.log (n : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right hOpR (by positivity)
      _ = (K_op : ℝ) * C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) := by ring
  -- 2. Bounded product `B(j) = P_ρ(j) * ∏_{freeOpen} sigProb(j)` over `S_B = Sum.inl '' placed ∪ Sum.inr '' freeOpen`!
  let SB : Finset (Fin (2 * r.pathLen + 1) ⊕ Fin (2 * r.pathLen + 1)) :=
    r.template.placedSlots.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    r.freeOpenSlots.map ⟨Sum.inr, Sum.inr_injective⟩
  have hSBDisj : Disjoint (r.template.placedSlots.map ⟨Sum.inl, Sum.inl_injective⟩)
      (r.freeOpenSlots.map ⟨Sum.inr, Sum.inr_injective⟩) :=
    Finset.disjoint_left.mpr fun a h1 h2 => by
      rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨_, _, hEq⟩; cases hEq
  have hSBCard : SB.card ≤ K_tot := by
    rw [Finset.card_union_of_disjoint hSBDisj, Finset.card_map, Finset.card_map]; omega
  let bx0 : Fin (2 * r.pathLen + 1) ⊕ Fin (2 * r.pathLen + 1) → ℝ := fun s =>
    match s with
    | Sum.inl i => concreteRhoCell n j (band3RegionResCell (r.template.region i))
    | Sum.inr i => band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i)
  let bx1 : Fin (2 * r.pathLen + 1) ⊕ Fin (2 * r.pathLen + 1) → ℝ := fun s =>
    match s with
    | Sum.inl i => concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))
    | Sum.inr i => band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i)
  have hSigBounds : ∀ (k' : ℕ) (c : PaperRefinedCell p.R0) (σ : Band1StateSig p.R0),
      0 ≤ band1SigProbStep M_dir n k' c σ ∧ band1SigProbStep M_dir n k' c σ ≤ 1 := fun k' c σ => by
    unfold band1SigProbStep
    refine ⟨Finset.prod_nonneg fun d _ => ?_, Finset.prod_le_one₀ (fun d _ => ?_) (fun d _ => ?_)⟩
    · split_ifs
      · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
      · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
    · split_ifs
      · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
      · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
    · split_ifs
      · unfold band1Beta1StepGen beta1Of
        set u := band1ParamOfLoad (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k' d.1 (c.band1Band d))
        have h1u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
        have hM := mul_le_mul_of_nonneg_right h1u (Real.exp_pos (-u)).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hM
        change u * Real.exp (-u) ≤ 1; nlinarith [Real.exp_pos (-u)]
      · unfold band1Beta0StepGen beta0Of
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _))
  -- Euler bound on every `Sum.inr i` via `band1SigProbStep_euler_err`!
  have hSigEuler : ∀ i ∈ r.freeOpenSlots,
      let c := band3RegionResCell (r.template.region i)
      let σ := r.template.sig i
      let rC : PaperBand1DirIdx p.R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
      |band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ| ≤
        C_metz / (n : ℝ) ^ 2 ∧
      |band1SigProbStep M_dir n (j + 1) c σ - band1SigProbStep M_dir n j c σ| ≤
        (D_R * p.Cdir + C_metz) / (n : ℝ) := fun i hi => by
    intro c σ rC
    have hCapNext : ∀ d : PaperBand1DirIdx p.R0,
        band1CumLoadStep M_dir n (j + 1) d.1 (c.band1Band d) ≤ 2 - c_cap := fun d => by
      have hN := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k
        (fun d' hd' x y => (certM400_all_directions_pure d' hd' x y).1) hMSize hSm.2.1 d (c.band1Band d)
      have hSub : band1CumLoadStep M_dir n (j + 1) d.1 (c.band1Band d) ≤
          band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d.1 (c.band1Band d) := by
        unfold band1CumLoadStep band1CumLoadStepGen
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjN)
            fun _ _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (by positivity)
      dsimp only [c_cap]; linarith [show (45 / 100 : ℝ) * certEpsDir = 0.45 * certEpsDir by ring]
    have hEul := band1SigProbStep_euler_err hn c σ (c_cap := c_cap) (L := L_b1)
      (by dsimp only [c_cap]; positivity) (by dsimp only [L_b1]; linarith [p.huMax_ge1]) hCapNext
      (fun d => (band1TildeLambda_le_uMax_add_one M_dir (certStageOfStep n j) d.1 (c.band1Band d)).2)
    have hEulSimp : |band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ| ≤
        C_metz / (n : ℝ) ^ 2 := by
      have h1 : 4 * (L_b1 / (n : ℝ)) ^ 2 / c_cap = C_e1 / (n : ℝ) ^ 2 := by dsimp only [C_e1]; ring
      have h2 : 2 * L_b1 / (c_cap * (n : ℝ)) + C_e1 / (n : ℝ) ^ 2 ≤ C_stepB / (n : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hSq : C_e1 / (n : ℝ) ^ 2 ≤ C_e1 / (n : ℝ) :=
          div_le_div_of_nonneg_left (by dsimp only [C_e1, c_cap]; positivity) hnPos (by nlinarith)
        dsimp only [C_stepB]; linarith [show 2 * L_b1 / (c_cap * (n : ℝ)) = (2 * L_b1 / c_cap) / (n : ℝ) by ring,
          show (2 * L_b1 / c_cap + C_e1) / (n : ℝ) = (2 * L_b1 / c_cap) / (n : ℝ) + C_e1 / (n : ℝ) by ring]
      have h3 : (D_R * (2 * L_b1 / (c_cap * (n : ℝ)) + 4 * (L_b1 / (n : ℝ)) ^ 2 / c_cap)) ^ 2 ≤
          (D_R * C_stepB) ^ 2 / (n : ℝ) ^ 2 := by
        rw [h1]
        have hM := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg D_nat)
        have hP := pow_le_pow_left₀ (by dsimp only [C_e1, c_cap, L_b1]; have := p.huMax_ge1; positivity) hM 2
        calc _ ≤ (D_R * (C_stepB / (n : ℝ))) ^ 2 := hP
          _ = (D_R * C_stepB) ^ 2 / (n : ℝ) ^ 2 := by ring
      have hEul' : |band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ| ≤
          D_R * (4 * (L_b1 / (n : ℝ)) ^ 2 / c_cap) + (D_R * (2 * L_b1 / (c_cap * (n : ℝ)) + 4 * (L_b1 / (n : ℝ)) ^ 2 / c_cap)) ^ 2 := hEul
      rw [h1] at hEul' h3
      dsimp only [C_metz]; linarith [show D_R * (C_e1 / (n : ℝ) ^ 2) + (D_R * C_stepB) ^ 2 / (n : ℝ) ^ 2 =
        (D_R * C_e1 + (D_R * C_stepB) ^ 2) / (n : ℝ) ^ 2 by ring]
    -- Also bound `|metzlerOp rC u σ - u σ| ≤ D_R * p.Cdir / n`!
    have hMetzDiff : |metzlerOp rC (band1SigProbStep M_dir n j c) σ - band1SigProbStep M_dir n j c σ| ≤
        D_R * p.Cdir / (n : ℝ) := by
      unfold metzlerOp
      have hEq : (1 - ∑ d : PaperBand1DirIdx p.R0, rC d) * band1SigProbStep M_dir n j c σ +
          (∑ d : PaperBand1DirIdx p.R0, if σ d = true then rC d * band1SigProbStep M_dir n j c (Function.update σ d false) else 0) -
          band1SigProbStep M_dir n j c σ =
          ∑ d : PaperBand1DirIdx p.R0,
            rC d * ((if σ d = true then band1SigProbStep M_dir n j c (Function.update σ d false) else 0) - band1SigProbStep M_dir n j c σ) := by
        rw [sub_mul, one_mul, Finset.sum_mul, sub_add_eq_add_sub, add_sub_assoc]
        have : band1SigProbStep M_dir n j c σ +
            ((∑ d, if σ d = true then rC d * band1SigProbStep M_dir n j c (Function.update σ d false) else 0) -
             ∑ d, rC d * band1SigProbStep M_dir n j c σ) - band1SigProbStep M_dir n j c σ =
            ∑ d, ((if σ d = true then rC d * band1SigProbStep M_dir n j c (Function.update σ d false) else 0) -
              rC d * band1SigProbStep M_dir n j c σ) := by rw [Finset.sum_sub_distrib]; ring
        rw [this]; refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
      rw [hEq]
      calc |∑ d : PaperBand1DirIdx p.R0, _|
          ≤ ∑ d : PaperBand1DirIdx p.R0, |rC d * _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d : PaperBand1DirIdx p.R0, p.Cdir / (n : ℝ) := by
            refine Finset.sum_le_sum fun d _ => ?_
            rw [abs_mul, abs_of_nonneg (band1BlockTargetRate_nonneg _ _ _ _ _)]
            have hA : |(if σ d = true then band1SigProbStep M_dir n j c (Function.update σ d false) else 0) - band1SigProbStep M_dir n j c σ| ≤ 1 := by
              have hS1 := hSigBounds j c σ
              have hS2 := hSigBounds j c (Function.update σ d false)
              split_ifs <;> rw [abs_le] <;> constructor <;> linarith
            calc rC d * _ ≤ rC d * 1 := mul_le_mul_of_nonneg_left hA (band1BlockTargetRate_nonneg _ _ _ _ _)
              _ = rC d := mul_one _
              _ ≤ p.Cdir / (n : ℝ) := band1BlockTargetRate_le_Cdir_div_n hn hM hDiv80k hMSize hSm.2.1 hjN.le d _
        _ = D_R * p.Cdir / (n : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
    have hN1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hMetzNN : 0 ≤ C_metz := by dsimp only [C_metz, C_e1, c_cap]; positivity
    have hEulN : C_metz / (n : ℝ) ^ 2 ≤ C_metz / (n : ℝ) :=
      div_le_div_of_nonneg_left hMetzNN hnPos (by nlinarith)
    have hTri := abs_sub_le (band1SigProbStep M_dir n (j + 1) c σ)
      (metzlerOp rC (band1SigProbStep M_dir n j c) σ) (band1SigProbStep M_dir n j c σ)
    refine ⟨hEulSimp, by linarith [show D_R * p.Cdir / (n : ℝ) + C_metz / (n : ℝ) = (D_R * p.Cdir + C_metz) / (n : ℝ) by ring]⟩
  -- Apply `prod_sub_prod_linear_err` to `B(j) = ∏ s ∈ SB, bx0 s`!
  set B0 : ℝ := ∏ s ∈ SB, bx0 s
  set B1 : ℝ := ∏ s ∈ SB, bx1 s
  have hB0Eq : B0 = (∏ i ∈ r.template.placedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i))) *
      (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i)) := by
    dsimp only [B0, SB, bx0]
    rw [Finset.prod_union hSBDisj, Finset.prod_map, Finset.prod_map]; rfl
  have hB1Eq : B1 = (∏ i ∈ r.template.placedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))) *
      (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i)) := by
    dsimp only [B1, SB, bx1]
    rw [Finset.prod_union hSBDisj, Finset.prod_map, Finset.prod_map]; rfl
  have hB0Pos : 0 < B0 := by
    rw [hB0Eq]; refine mul_pos (Finset.prod_pos hRhoPos) (Finset.prod_pos fun i hi => ?_)
    unfold band1SigProbStep; refine Finset.prod_pos fun d _ => ?_
    split_ifs with hd
    · exact hBetaPos i hi d hd
    · unfold band1Beta0StepGen beta0Of; exact Real.exp_pos _
  have hB0Le : B0 ≤ (320000 : ℝ) ^ K_tot := by
    have hEach : ∀ s ∈ SB, 0 ≤ bx0 s ∧ bx0 s ≤ 320000 := fun s hs => by
      rcases Finset.mem_union.mp hs with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩
        simp only [Function.Embedding.coeFn_mk]; dsimp only [bx0]
        exact ⟨concreteRhoCell_nonneg (n := n) j _, unifiedStepCellDensity_le hn hjN.le _⟩
      · rcases Finset.mem_map.mp h2 with ⟨i, _, rfl⟩
        simp only [Function.Embedding.coeFn_mk]; dsimp only [bx0]
        have hS := hSigBounds j (band3RegionResCell (r.template.region i)) (r.template.sig i)
        exact ⟨hS.1, by linarith [hS.2]⟩
    calc B0 ≤ ∏ _s ∈ SB, (320000 : ℝ) := Finset.prod_le_prod₀ (fun s hs => (hEach s hs).1) (fun s hs => (hEach s hs).2)
      _ = (320000 : ℝ) ^ SB.card := Finset.prod_const _
      _ ≤ (320000 : ℝ) ^ K_tot := pow_le_pow_right₀ (by norm_num) hSBCard
  have hBxProps : (∀ s ∈ SB, |bx0 s| ≤ 320000) ∧ (∀ s ∈ SB, |bx1 s| ≤ 320000) ∧
      (∀ s ∈ SB, |bx1 s - bx0 s| ≤ C_bStep / (n : ℝ)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs; rcases Finset.mem_union.mp hs with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩
        simp only [Function.Embedding.coeFn_mk]; dsimp only [bx0]
        rw [abs_of_nonneg (concreteRhoCell_nonneg (n := n) j _)]; exact unifiedStepCellDensity_le hn hjN.le _
      · rcases Finset.mem_map.mp h2 with ⟨i, _, rfl⟩
        simp only [Function.Embedding.coeFn_mk]; dsimp only [bx0]
        have hS := hSigBounds j (band3RegionResCell (r.template.region i)) (r.template.sig i)
        rw [abs_of_nonneg hS.1]; linarith [hS.2]
    · intro s hs; rcases Finset.mem_union.mp hs with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩
        simp only [Function.Embedding.coeFn_mk]; dsimp only [bx1]
        rw [abs_of_nonneg (concreteRhoCell_nonneg (n := n) (j + 1) _)]; exact unifiedStepCellDensity_le hn hjN _
      · rcases Finset.mem_map.mp h2 with ⟨i, _, rfl⟩
        simp only [Function.Embedding.coeFn_mk]; dsimp only [bx1]
        have hS := hSigBounds (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i)
        rw [abs_of_nonneg hS.1]; linarith [hS.2]
    · intro s hs; rcases Finset.mem_union.mp hs with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨i, hi, rfl⟩
        simp only [Function.Embedding.coeFn_mk]; dsimp only [bx0, bx1]
        have hP := (concreteRhoCell_step_props hSm.2.2.2.2.2 (le_trans (le_max_left _ _) hSm.2.2.2.2.1) hjN _ (hPlLive i hi)).2.1
        rw [abs_of_nonneg hP.1]
        exact le_trans hP.2 (div_le_div_of_nonneg_right (le_max_left _ _) hnPos.le)
      · rcases Finset.mem_map.mp h2 with ⟨i, hi, rfl⟩
        simp only [Function.Embedding.coeFn_mk]; dsimp only [bx0, bx1]
        exact le_trans (hSigEuler i hi).2 (div_le_div_of_nonneg_right (le_max_right _ _) hnPos.le)
  have hBProdLin := prod_sub_prod_linear_err SB bx0 bx1 (by norm_num : (1 : ℝ) ≤ 320000)
    (by have : 0 ≤ C_bStep := le_trans (by linarith [p.huMax_ge1]) (le_max_left _ _); positivity)
    hBxProps.1 hBxProps.2.1 hBxProps.2.2
  -- Identify the linear term of `B1 - B0` with `(hCre + hPro - ∑_{freeOpen} ∑_d r_{i,d}) * B0` + `O(1/n^2)`!
  set sumR : ℝ := ∑ i ∈ r.freeOpenSlots, ∑ d : PaperBand1DirIdx p.R0,
      band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)
  have hBLinEq : |B1 - B0 - (hCre + hPro - sumR) * B0| ≤ C_Bquad / (n : ℝ) ^ 2 := by
    have hBx0Pos : ∀ s ∈ SB, 0 < bx0 s := fun s hs => by
      rcases Finset.mem_union.mp hs with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨i, hi, rfl⟩; simp only [Function.Embedding.coeFn_mk]; exact hRhoPos i hi
      · rcases Finset.mem_map.mp h2 with ⟨i, hi, rfl⟩
        simp only [Function.Embedding.coeFn_mk]; dsimp only [bx0]
        unfold band1SigProbStep; refine Finset.prod_pos fun d _ => ?_
        split_ifs with hd
        · exact hBetaPos i hi d hd
        · unfold band1Beta0StepGen beta0Of; exact Real.exp_pos _
    have hSumSplit : (∑ s ∈ SB, (bx1 s - bx0 s) * ∏ t ∈ SB.erase s, bx0 t) - (hCre + hPro - sumR) * B0 =
        ∑ i ∈ r.freeOpenSlots,
          (band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i) -
           metzlerOp (fun d => band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d))
             (band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i))) (r.template.sig i)) *
          (∏ t ∈ SB.erase (Sum.inr i), bx0 t) := by
      have hEraseMul : ∀ s ∈ SB, ∏ t ∈ SB.erase s, bx0 t = B0 / bx0 s := fun s hs => by
        rw [eq_div_iff (hBx0Pos s hs).ne', mul_comm, Finset.mul_prod_erase SB bx0 hs]
      rw [Finset.sum_union hSBDisj, Finset.sum_map, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk]
      have hLeft : ∑ i ∈ r.template.placedSlots,
          (bx1 (Sum.inl i) - bx0 (Sum.inl i)) * ∏ t ∈ SB.erase (Sum.inl i), bx0 t = hCre * B0 := by
        dsimp only [hCre, conResCreateLin]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hMem : Sum.inl i ∈ SB := Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
        rw [hEraseMul _ hMem]
        have hDiff : bx1 (Sum.inl i) - bx0 (Sum.inl i) =
            unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
              (certStageOfStep n j) (band3RegionResCell (r.template.region i)) / (n : ℝ) := by
          dsimp only [bx1, bx0]; unfold concreteRhoCell unifiedStepCellDensityGen
          rw [Finset.sum_range_succ]; ring
        rw [hDiff]; dsimp only [bx0]; field_simp [hnPos.ne', (hRhoPos i hi).ne'] <;> ring
      have hRight : (∑ i ∈ r.freeOpenSlots,
            (bx1 (Sum.inr i) - bx0 (Sum.inr i)) * ∏ t ∈ SB.erase (Sum.inr i), bx0 t) - (hPro - sumR) * B0 =
          ∑ i ∈ r.freeOpenSlots,
            (band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i) -
             metzlerOp (fun d => band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d))
               (band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i))) (r.template.sig i)) *
            (∏ t ∈ SB.erase (Sum.inr i), bx0 t) := by
        have hPS : (hPro - sumR) * B0 = ∑ i ∈ r.freeOpenSlots,
            (metzlerOp (fun d => band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d))
               (band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i))) (r.template.sig i) -
             band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i)) *
            (∏ t ∈ SB.erase (Sum.inr i), bx0 t) := by
          dsimp only [hPro, conResPromoLin, sumR]
          rw [← Finset.sum_sub_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hMem : Sum.inr i ∈ SB := Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
          have hSigPos : band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i) ≠ 0 := by
            simpa only [bx0] using (hBx0Pos _ hMem).ne'
          rw [hEraseMul _ hMem, metzlerOp_band1SigProbStep_sub_eq _ _ (hBetaPos i hi)]
          dsimp only [bx0]; field_simp [hSigPos] <;> ring
        rw [hPS, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp only [bx1, bx0]; ring
      have hDistB0 : (hCre + hPro - sumR) * B0 = hCre * B0 + (hPro - sumR) * B0 := by ring
      linarith
    have hRightBound : |(∑ s ∈ SB, (bx1 s - bx0 s) * ∏ t ∈ SB.erase s, bx0 t) - (hCre + hPro - sumR) * B0| ≤
        (K_op : ℝ) * ((320000 : ℝ) ^ K_tot) * C_metz / (n : ℝ) ^ 2 := by
      rw [hSumSplit]
      calc |∑ i ∈ r.freeOpenSlots, _|
          ≤ ∑ i ∈ r.freeOpenSlots, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ r.freeOpenSlots, (C_metz / (n : ℝ) ^ 2) * (320000 : ℝ) ^ K_tot := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [abs_mul]
            have hEraseB : |∏ t ∈ SB.erase (Sum.inr i), bx0 t| ≤ (320000 : ℝ) ^ K_tot := by
              rw [Finset.abs_prod]
              calc ∏ t ∈ SB.erase (Sum.inr i), |bx0 t|
                  ≤ ∏ _t ∈ SB.erase (Sum.inr i), (320000 : ℝ) :=
                    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t ht => hBxProps.1 t (Finset.mem_of_mem_erase ht)
                _ = (320000 : ℝ) ^ (SB.erase (Sum.inr i)).card := Finset.prod_const _
                _ ≤ (320000 : ℝ) ^ K_tot := pow_le_pow_right₀ (by norm_num) (le_trans (Finset.card_erase_le) hSBCard)
            exact mul_le_mul (hSigEuler i hi).1 hEraseB (abs_nonneg _) (by dsimp only [C_metz, C_e1, c_cap]; positivity)
        _ = (r.freeOpenSlots.card : ℝ) * ((C_metz / (n : ℝ) ^ 2) * (320000 : ℝ) ^ K_tot) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K_op : ℝ) * ((C_metz / (n : ℝ) ^ 2) * (320000 : ℝ) ^ K_tot) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hOpCard) (by dsimp only [C_metz, C_e1, c_cap]; positivity)
        _ = _ := by ring
    have hQuadB : (SB.card : ℝ) ^ 2 * (320000 : ℝ) ^ SB.card * (C_bStep / (n : ℝ)) ^ 2 ≤
        ((K_tot : ℝ) ^ 2) * ((320000 : ℝ) ^ K_tot) * (C_bStep ^ 2) / (n : ℝ) ^ 2 := by
      rw [div_pow, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hSBCard) 2)
        (pow_le_pow_right₀ (by norm_num) hSBCard) (by positivity) (by positivity)
    have hTri : |B1 - B0 - (hCre + hPro - sumR) * B0| ≤
        |B1 - B0 - ∑ s ∈ SB, (bx1 s - bx0 s) * ∏ t ∈ SB.erase s, bx0 t| +
        |(∑ s ∈ SB, (bx1 s - bx0 s) * ∏ t ∈ SB.erase s, bx0 t) - (hCre + hPro - sumR) * B0| := by
      have hSp : B1 - B0 - (hCre + hPro - sumR) * B0 =
          (B1 - B0 - ∑ s ∈ SB, (bx1 s - bx0 s) * ∏ t ∈ SB.erase s, bx0 t) +
          ((∑ s ∈ SB, (bx1 s - bx0 s) * ∏ t ∈ SB.erase s, bx0 t) - (hCre + hPro - sumR) * B0) := by ring
      rw [hSp]; exact abs_add_le _ _
    dsimp only [C_Bquad]
    linarith [show (((K_tot : ℝ) ^ 2 * 320000 ^ K_tot * C_bStep ^ 2) +
        (K_op : ℝ) * 320000 ^ K_tot * C_metz) / (n : ℝ) ^ 2 =
      ((K_tot : ℝ) ^ 2 * 320000 ^ K_tot * C_bStep ^ 2) / (n : ℝ) ^ 2 +
      ((K_op : ℝ) * 320000 ^ K_tot * C_metz) / (n : ℝ) ^ 2 by ring]
  -- Also `|B1 - B0| ≤ K_tot * 320000^K_tot * C_bStep / n`:
  have hBDiffBound : |B1 - B0| ≤ (K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep / (n : ℝ) := by
    have hTele : ∀ (S : Finset (Fin (2 * r.pathLen + 1) ⊕ Fin (2 * r.pathLen + 1))),
        S ⊆ SB → |(∏ s ∈ S, bx1 s) - (∏ s ∈ S, bx0 s)| ≤ (S.card : ℝ) * (320000 : ℝ) ^ S.card * (C_bStep / (n : ℝ)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hSub
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        have haS : a ∈ SB := hSub (Finset.mem_insert_self _ _)
        have hsS : s ⊆ SB := fun x hx => hSub (Finset.mem_insert_of_mem hx)
        have hY : |∏ b ∈ s, bx1 b| ≤ (320000 : ℝ) ^ s.card := by
          rw [Finset.abs_prod]
          calc ∏ b ∈ s, |bx1 b| ≤ ∏ _b ∈ s, (320000 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun b hb => hBxProps.2.1 b (hsS hb)
            _ = (320000 : ℝ) ^ s.card := Finset.prod_const _
        have hIH := ih hsS
        have hEq : bx1 a * (∏ b ∈ s, bx1 b) - bx0 a * (∏ b ∈ s, bx0 b) =
            (bx1 a - bx0 a) * (∏ b ∈ s, bx1 b) + bx0 a * ((∏ b ∈ s, bx1 b) - (∏ b ∈ s, bx0 b)) := by ring
        rw [hEq]
        have h1 : |(bx1 a - bx0 a) * ∏ b ∈ s, bx1 b| ≤ (C_bStep / (n : ℝ)) * (320000 : ℝ) ^ s.card := by
          rw [abs_mul]; exact mul_le_mul (hBxProps.2.2 a haS) hY (abs_nonneg _) (by have : 0 ≤ C_bStep := le_trans (by linarith [p.huMax_ge1]) (le_max_left _ _); positivity)
        have h2 : |bx0 a * ((∏ b ∈ s, bx1 b) - (∏ b ∈ s, bx0 b))| ≤
            320000 * ((s.card : ℝ) * (320000 : ℝ) ^ s.card * (C_bStep / (n : ℝ))) := by
          rw [abs_mul]; exact mul_le_mul (hBxProps.1 a haS) hIH (abs_nonneg _) (by norm_num)
        have hTri := abs_add_le ((bx1 a - bx0 a) * ∏ b ∈ s, bx1 b) (bx0 a * ((∏ b ∈ s, bx1 b) - (∏ b ∈ s, bx0 b)))
        have hCb : 0 ≤ C_bStep / (n : ℝ) := div_nonneg hCbStep0 hnPos.le
        have hPowNN : (0 : ℝ) ≤ (320000 : ℝ) ^ s.card := pow_nonneg (by norm_num) s.card
        have h1' : (C_bStep / (n : ℝ)) * (320000 : ℝ) ^ s.card ≤
            320000 * (320000 : ℝ) ^ s.card * (C_bStep / (n : ℝ)) := by
          have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 320000) (mul_nonneg hPowNN hCb)
          linarith only [this,
            show (1 : ℝ) * ((320000 : ℝ) ^ s.card * (C_bStep / (n : ℝ))) = (C_bStep / (n : ℝ)) * (320000 : ℝ) ^ s.card by ring,
            show (320000 : ℝ) * ((320000 : ℝ) ^ s.card * (C_bStep / (n : ℝ))) = 320000 * (320000 : ℝ) ^ s.card * (C_bStep / (n : ℝ)) by ring]
        rw [pow_succ]; push_cast
        have hAlg : 320000 * (320000 : ℝ) ^ s.card * (C_bStep / (n : ℝ)) +
            320000 * ((s.card : ℝ) * (320000 : ℝ) ^ s.card * (C_bStep / (n : ℝ))) =
            ((s.card : ℝ) + 1) * ((320000 : ℝ) ^ s.card * 320000) * (C_bStep / (n : ℝ)) := by ring
        linarith only [hTri, h1, h1', h2, hAlg]
    have hT := hTele SB Finset.Subset.rfl
    have hCb : 0 ≤ C_bStep := le_trans (by linarith [p.huMax_ge1]) (le_max_left _ _)
    calc |B1 - B0| ≤ (SB.card : ℝ) * (320000 : ℝ) ^ SB.card * (C_bStep / (n : ℝ)) := hT
      _ ≤ (K_tot : ℝ) * (320000 : ℝ) ^ K_tot * (C_bStep / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast hSBCard) (pow_le_pow_right₀ (by norm_num) hSBCard) (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  -- 3. Combine `P_Q * B` step error!
  have hHExitEq : hExit = (∑ i ∈ r.freeOpenSlots, δQ i) + sumR := by
    dsimp only [hExit, conResHExit, δQ, sumR]; rw [← Finset.sum_add_distrib]
  have hPQBStep : |(P_Q1 / P_Q0) * B1 - B0 - (-hExit + hCre + hPro) * B0| ≤
      C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
    have hId : (P_Q1 / P_Q0) * B1 - B0 - (-hExit + hCre + hPro) * B0 =
        ((P_Q1 / P_Q0) - (1 - ∑ i ∈ r.freeOpenSlots, δQ i)) * B0 +
        (B1 - B0 - (hCre + hPro - sumR) * B0) +
        ((P_Q1 / P_Q0) - 1) * (B1 - B0) := by rw [hHExitEq]; ring
    rw [hId]
    have hT1 : |((P_Q1 / P_Q0) - (1 - ∑ i ∈ r.freeOpenSlots, δQ i)) * B0| ≤
        C_Qquad * ((320000 : ℝ) ^ K_tot) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      rw [abs_mul, abs_of_pos hB0Pos]
      have hM := mul_le_mul hPQLin hB0Le hB0Pos.le (by dsimp only [C_Qquad, C_Q1]; unfold certAlphaDiscStepLip; positivity)
      linarith
    have hT2 : |B1 - B0 - (hCre + hPro - sumR) * B0| ≤ C_Bquad * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      have hBNN : 0 ≤ C_Bquad := by
        dsimp only [C_Bquad, C_metz, C_e1, c_cap]; positivity
      calc |B1 - B0 - (hCre + hPro - sumR) * B0| ≤ C_Bquad / (n : ℝ) ^ 2 := hBLinEq
        _ = C_Bquad * (1 / (n : ℝ) ^ 2) := by ring
        _ ≤ C_Bquad * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hInvN2 hBNN
    have hT3 : |((P_Q1 / P_Q0) - 1) * (B1 - B0)| ≤
        ((K_op : ℝ) * C_deltaQ) * ((K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      rw [abs_mul]
      have hM := mul_le_mul hPQDiffBound hBDiffBound (abs_nonneg _) (by positivity)
      have hLn1 : Real.log (n : ℝ) / (n : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      have hCoeffNN : 0 ≤ ((K_op : ℝ) * C_deltaQ) * ((K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep) := by
        have : 0 ≤ C_deltaQ := by unfold C_deltaQ certAlphaDiscStepLip; linarith [conPsiEff_ge_two]
        have : 0 ≤ C_bStep := le_trans (by linarith [p.huMax_ge1]) (le_max_left _ _)
        positivity
      calc _ ≤ ((K_op : ℝ) * C_deltaQ) * ((K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep) * (Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
              linarith [show ((K_op : ℝ) * C_deltaQ * (Real.log (n : ℝ) / (n : ℝ))) * ((K_tot : ℝ) * (320000 : ℝ) ^ K_tot * C_bStep / (n : ℝ)) =
                ((K_op : ℝ) * C_deltaQ) * ((K_tot : ℝ) * (320000 : ℝ) ^ K_tot * C_bStep) * (Real.log (n : ℝ) / (n : ℝ) ^ 2) by ring]
        _ ≤ _ := mul_le_mul_of_nonneg_left hLn1 hCoeffNN
    have hTri1 := abs_add_le (((P_Q1 / P_Q0) - (1 - ∑ i ∈ r.freeOpenSlots, δQ i)) * B0 + (B1 - B0 - (hCre + hPro - sumR) * B0))
      (((P_Q1 / P_Q0) - 1) * (B1 - B0))
    have hTri2 := abs_add_le (((P_Q1 / P_Q0) - (1 - ∑ i ∈ r.freeOpenSlots, δQ i)) * B0) (B1 - B0 - (hCre + hPro - sumR) * B0)
    dsimp only [C_PQB]; linarith
  -- Immediately deduce the `vRef` bound (multiply by `|Geo| * n^{-eV} * P_Q0 ≤ vSc0`)!
  set scalePref : ℝ := ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
      (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) * P_Q0
  have hScalePrefNN : 0 ≤ scalePref := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)) hPQ0Pos.le
  have hScalePrefLe : scalePref ≤ vSc0 := by
    dsimp only [scalePref, vSc0, P_Q0]; unfold conResVScale
    have hFl := (conResGeoFloor_pos hn3 r).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Finset.prod_nonneg fun _ _ => by positivity)) hPQ0Pos.le
  have hVRef0Eq : vRef0 = scalePref * B0 := by
    dsimp only [vRef0, scalePref, P_Q0]; rw [hB0Eq]; unfold conResVRef
    have hPl : (∏ i ∈ r.template.placedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
        (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) * (∏ i ∈ r.template.placedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i))) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
    have hOp : (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) =
        (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i)) *
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) := Finset.prod_mul_distrib
    rw [hPl, hOp]; ring
  have hVRef1Eq : vRef1 = scalePref * ((P_Q1 / P_Q0) * B1) := by
    dsimp only [vRef1, scalePref]; rw [hB1Eq]; unfold conResVRef
    have hPl : (∏ i ∈ r.template.placedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
        (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) * (∏ i ∈ r.template.placedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
    have hOp : (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i))) =
        (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i)) * P_Q1 := Finset.prod_mul_distrib
    rw [hPl, hOp]; field_simp [hPQ0Pos.ne'] <;> ring
  have hVRefBound : |vRef1 - vRef0 - (-hExit + hCre + hPro) * vRef0| ≤
      C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0 := by
    rw [hVRef1Eq, hVRef0Eq,
      show scalePref * ((P_Q1 / P_Q0) * B1) - scalePref * B0 - (-hExit + hCre + hPro) * (scalePref * B0) =
        scalePref * ((P_Q1 / P_Q0) * B1 - B0 - (-hExit + hCre + hPro) * B0) by ring,
      abs_mul, abs_of_nonneg hScalePrefNN]
    have hCLe : C_PQB ≤ C_step := by dsimp only [C_step]; linarith
    calc scalePref * |(P_Q1 / P_Q0) * B1 - B0 - (-hExit + hCre + hPro) * B0|
        ≤ vSc0 * (C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) :=
          mul_le_mul hScalePrefLe hPQBStep (abs_nonneg _) (conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r j).le
      _ ≤ vSc0 * (C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCLe (by positivity)) (conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r j).le
      _ = _ := by ring
  -- 4. Lower bound on `T1(j + 1) - T1(j) = fV(j+1)*vScEx(j+1) - fV(j)*vScEx(j)`!
  set fV1 := conResFV n (j + 1)
  set vScEx1 := conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r (j + 1)
  have hFV0Pos : 0 < fV0 := Real.rpow_pos_of_pos (egloEClock_pos _ _ _) _
  have hFV0Le1 : fV0 ≤ 1 := by
    dsimp only [fV0]; unfold conResFV
    exact Real.rpow_le_one (egloEClock_pos _ _ _).le
      (egloEClock_bounds p (by omega : 1 < n) le_rfl (by dsimp only [N, p]; rw [certScheduleBaseActual_T]; exact hjN.le)).2.2 (by norm_num)
  have hFVRat : fV1 / fV0 = Real.exp (((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ))) := by
    dsimp only [fV1, fV0]; unfold conResFV egloEClock
    rw [eClock_rpow, eClock_rpow]; unfold egloPsiStep; rw [← Real.exp_sub]; congr 1
    push_cast; field_simp [hnPos.ne'] <;> ring
  have hFVRatGe : 1 + ((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) ≤ fV1 / fV0 := by
    rw [hFVRat]; linarith [Real.add_one_le_exp (((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)))]
  have hVScEx0Eq : vScEx0 = vSc0 * B0 := by
    dsimp only [vScEx0, vSc0]; rw [conResVScaleExact_eq_prod, hB0Eq]; unfold conResVScale
    have hPl : (∏ i ∈ r.template.placedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
        (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) * (∏ i ∈ r.template.placedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i))) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
    have hOp : (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) =
        (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i)) * P_Q0 := Finset.prod_mul_distrib
    rw [hPl, hOp]; dsimp only [P_Q0]; ring
  have hVScEx1Eq : vScEx1 = vSc0 * ((P_Q1 / P_Q0) * B1) := by
    dsimp only [vScEx1, vSc0]; rw [conResVScaleExact_eq_prod, hB1Eq]; unfold conResVScale
    have hPl : (∏ i ∈ r.template.placedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
        (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) * (∏ i ∈ r.template.placedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
    have hOp : (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i))) =
        (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i)) * P_Q1 := Finset.prod_mul_distrib
    have hPQ0Def : (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) = P_Q0 := rfl
    rw [hPl, hOp, hPQ0Def]; field_simp [hPQ0Pos.ne'] <;> ring
  have hT1Lower : (((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) - hExit + hCre + hPro) * (fV0 * vScEx0) -
      (C_PQB + C_T1extra) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0 ≤ fV1 * vScEx1 - fV0 * vScEx0 := by
    have hVScEx1NN : 0 ≤ vScEx1 := by
      rw [hVScEx1Eq]; refine mul_nonneg (conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r j).le (mul_nonneg (div_nonneg (Finset.prod_pos fun _ _ => Real.exp_pos _).le hPQ0Pos.le) ?_)
      rw [hB1Eq]; exact mul_nonneg (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg (n := n) _ _) (Finset.prod_nonneg fun _ _ => (hSigBounds _ _ _).1)
    have hF1Ge : fV0 * (1 + ((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ))) ≤ fV1 :=
      (le_div_iff₀' hFV0Pos).mp hFVRatGe
    have hStep1 : fV0 * (1 + ((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ))) * vScEx1 - fV0 * vScEx0 ≤ fV1 * vScEx1 - fV0 * vScEx0 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_right hF1Ge hVScEx1NN) (fV0 * vScEx0)
    -- Bound `|(P_Q1/P_Q0)*B1 - B0| ≤ ((K_op * C_deltaQ + K_tot * C_bStep) * 320000^K_tot) * ln n / n`!
    have hPQBDiff : |(P_Q1 / P_Q0) * B1 - B0| ≤
        ((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * ((320000 : ℝ) ^ K_tot) * (Real.log (n : ℝ) / (n : ℝ)) := by
      have hId : (P_Q1 / P_Q0) * B1 - B0 = ((P_Q1 / P_Q0) - 1) * B1 + (B1 - B0) := by ring
      rw [hId]
      have hB1Le : |B1| ≤ (320000 : ℝ) ^ K_tot := by
        rw [Finset.abs_prod]
        calc ∏ s ∈ SB, |bx1 s| ≤ ∏ _s ∈ SB, (320000 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hBxProps.2.1
          _ = (320000 : ℝ) ^ SB.card := Finset.prod_const _
          _ ≤ (320000 : ℝ) ^ K_tot := pow_le_pow_right₀ (by norm_num) hSBCard
      have h1 : |((P_Q1 / P_Q0) - 1) * B1| ≤ ((K_op : ℝ) * C_deltaQ) * (Real.log (n : ℝ) / (n : ℝ)) * (320000 : ℝ) ^ K_tot := by
        rw [abs_mul]; exact mul_le_mul hPQDiffBound hB1Le (abs_nonneg _) (by positivity)
      have h2 : |B1 - B0| ≤ (K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep * (Real.log (n : ℝ) / (n : ℝ)) := by
        have hCb : 0 ≤ C_bStep := le_trans (by linarith [p.huMax_ge1]) (le_max_left _ _)
        calc |B1 - B0| ≤ (K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep * (1 / (n : ℝ)) := by
                linarith [show (K_tot : ℝ) * (320000 : ℝ) ^ K_tot * C_bStep / (n : ℝ) = (K_tot : ℝ) * (320000 : ℝ) ^ K_tot * C_bStep * (1 / (n : ℝ)) by ring]
          _ ≤ _ := mul_le_mul_of_nonneg_left hInvN (by positivity)
      have hTri := abs_add_le (((P_Q1 / P_Q0) - 1) * B1) (B1 - B0)
      have hAlg : ((K_op : ℝ) * C_deltaQ) * (Real.log (n : ℝ) / (n : ℝ)) * (320000 : ℝ) ^ K_tot +
          (K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep * (Real.log (n : ℝ) / (n : ℝ)) =
          ((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * ((320000 : ℝ) ^ K_tot) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
      linarith only [hTri, h1, h2, hAlg]
    have hVSc0Pos := conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r j
    have hDiffLo : (-hExit + hCre + hPro) * B0 - C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) ≤ (P_Q1 / P_Q0) * B1 - B0 := by
      linarith [(abs_le.mp hPQBStep).1]
    have hCrossLo : -(((1 / 100 : ℝ) * p.c0) * (((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * ((320000 : ℝ) ^ K_tot)) *
        ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) ≤
        (((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ))) * ((P_Q1 / P_Q0) * B1 - B0) := by
      have hM := mul_le_mul_of_nonneg_left (abs_le.mp hPQBDiff).1 (show 0 ≤ ((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) by have := p.c0_pos; positivity)
      linarith [show ((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) *
          (-(((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * (320000 : ℝ) ^ K_tot * (Real.log (n : ℝ) / (n : ℝ)))) =
        -(((1 / 100 : ℝ) * p.c0) * (((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * (320000 : ℝ) ^ K_tot) *
          ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) by ring]
    have hDecomp : fV0 * (1 + ((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ))) * vScEx1 - fV0 * vScEx0 =
        ((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) * (fV0 * vScEx0) +
        fV0 * vSc0 * (((P_Q1 / P_Q0) * B1 - B0) + (((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ))) * ((P_Q1 / P_Q0) * B1 - B0)) := by
      rw [hVScEx1Eq, hVScEx0Eq]; ring
    rw [hDecomp] at hStep1
    have hErrFV : fV0 * vSc0 * (C_PQB + C_T1extra) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) ≤
        (C_PQB + C_T1extra) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0 := by
      have hNN : 0 ≤ (C_PQB + C_T1extra) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0 := by positivity
      have hM := mul_le_mul_of_nonneg_right hFV0Le1 hNN
      have hEq : fV0 * vSc0 * (C_PQB + C_T1extra) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) =
          fV0 * ((C_PQB + C_T1extra) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0) := by ring
      rw [hEq]; linarith
    have hMulInner := mul_le_mul_of_nonneg_left (add_le_add hDiffLo hCrossLo) (mul_nonneg hFV0Pos.le hVSc0Pos.le)
    have hT1Ex : ((1 / 100 : ℝ) * p.c0) * (((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * (320000 : ℝ) ^ K_tot) ≤ C_T1extra := by
      have hc0NN : 0 ≤ (1 / 100 : ℝ) * p.c0 := by have := p.c0_pos; positivity
      have hPQBNonneg : 0 ≤ ((1 / 100 : ℝ) * p.c0) * C_PQB := mul_nonneg hc0NN hCPQB0
      have hEq : C_T1extra = ((1 / 100 : ℝ) * p.c0) * C_PQB +
          ((1 / 100 : ℝ) * p.c0) * (((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * (320000 : ℝ) ^ K_tot) := by
        dsimp only [C_T1extra]; ring
      linarith
    have hSumErrLe : fV0 * vSc0 * (C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
          ((1 / 100 : ℝ) * p.c0) * (((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * (320000 : ℝ) ^ K_tot) *
            ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) ≤
        (C_PQB + C_T1extra) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0 := by
      have h1 : C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
            ((1 / 100 : ℝ) * p.c0) * (((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * (320000 : ℝ) ^ K_tot) *
              ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) ≤ (C_PQB + C_T1extra) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
        calc _ = (C_PQB + ((1 / 100 : ℝ) * p.c0) * (((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * (320000 : ℝ) ^ K_tot)) *
              ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by ring
          _ ≤ (C_PQB + C_T1extra) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right (by linarith [hT1Ex]) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hFV0Pos.le hVSc0Pos.le)
      have h2' : fV0 * vSc0 * (C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
          ((1 / 100 : ℝ) * p.c0) * (((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * (320000 : ℝ) ^ K_tot) *
            ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) ≤
          fV0 * vSc0 * (C_PQB + C_T1extra) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
        simpa only [mul_assoc] using h2
      exact le_trans h2' hErrFV
    have hMainEq : fV0 * vSc0 * ((-hExit + hCre + hPro) * B0) = (-hExit + hCre + hPro) * (fV0 * vScEx0) := by
      rw [hVScEx0Eq]; ring
    have hMulSplit : fV0 * vSc0 * (((-hExit + hCre + hPro) * B0 - C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) +
        -(((1 / 100 : ℝ) * p.c0) * (((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * (320000 : ℝ) ^ K_tot) *
          ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2))) =
        fV0 * vSc0 * ((-hExit + hCre + hPro) * B0) -
        fV0 * vSc0 * (C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
          ((1 / 100 : ℝ) * p.c0) * (((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * (320000 : ℝ) ^ K_tot) *
            ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) := by ring
    have hGoalSplit : (((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) - hExit + hCre + hPro) * (fV0 * vScEx0) =
        ((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) * (fV0 * vScEx0) +
        (-hExit + hCre + hPro) * (fV0 * vScEx0) := by ring
    linarith only [hStep1, hMulInner, hSumErrLe, hMainEq, hMulSplit, hGoalSplit]
  -- 5. Exponential lower bound on `2 * W_crit(j+1) - 2 * W_crit(j)`!
  set W1 := conResWCrit q hn M_dir RB2 R_bdy hm D₀ r (j + 1)
  have hW0Pos : 0 < W0 := (conResWCrit_compare_full q hQD hn3 hM hDiv80k hMSize hSm.2.1 hm hMLe hjN.le r).1
  have hWLower : (2 * (p.c0 * Real.log (n : ℝ) + θLogDeriv + conK2Post q - (r.freeState1Count : ℝ) * p.Cdir) / (n : ℝ) -
      2 * hExit - C_W * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) * W0 ≤ 2 * W1 - 2 * W0 := by
    -- Show `W1 ≥ exp(X) * W0` where `2 * X ≥ (...)`!
    have hEClk : egloEClock p n (j + 1) = Real.exp (p.c0 * Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j := by
      unfold egloEClock eClock egloPsiStep; rw [← Real.exp_add]; congr 1; push_cast; field_simp [hnPos.ne'] <;> ring
    have hExpK2 : Real.exp (conK2Post q * (((j + 1 : ℕ) : ℝ) / (n : ℝ))) =
        Real.exp (conK2Post q / (n : ℝ)) * Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) := by
      rw [← Real.exp_add]; congr 1; push_cast; field_simp [hnPos.ne'] <;> ring
    have hRhoAdd : (∏ i ∈ r.template.placedSlots, (concreteRhoCell n j (band3RegionResCell (r.template.region i)) + 1)) ≤
        (∏ i ∈ r.template.placedSlots, (concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i)) + 1)) :=
      Finset.prod_le_prod₀ (fun _ _ => add_nonneg (concreteRhoCell_nonneg (n := n) j _) zero_le_one) fun i hi => by
        linarith [(concreteRhoCell_step_props hSm.2.2.2.2.2 (le_trans (le_max_left _ _) hSm.2.2.2.2.1) hjN _ (hPlLive i hi)).2.1.1]
    have hBetaAdd : Real.exp (-((r.freeState1Count : ℝ) * p.Cdir / (n : ℝ))) *
        (∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d + 1)) ≤
        (∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          (concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d + 1)) := by
      have hOne : ∀ i ∈ r.freeOpenSlots, ∀ d : PaperBand1DirIdx p.R0,
          Real.exp (-(p.Cdir / (n : ℝ))) * (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d + 1) ≤
          concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d + 1 := fun i _ d => by
        have hStep := (band1Beta1_step_props q hn hM hDiv80k hMSize hSm.2.1 hLogBig16 hSm.2.2.1 hSm.2.2.2.1 hjN
          (band3RegionResCell (r.template.region i)) d).2.1.1
        set y := (p.uMax + 1) / (n : ℝ)
        have huPos : 0 ≤ p.uMax + 1 := by linarith only [p.huMax_ge1]
        have hy0 : 0 ≤ y := div_nonneg huPos hnPos.le
        have hyHalf : y ≤ 1 / 2 := by
          dsimp only [y]; rw [div_le_iff₀ hnPos]
          have h1 := mul_le_mul_of_nonneg_left hLogGe1 (show 0 ≤ 2 * (p.uMax + 1) by linarith only [huPos])
          linarith only [h1, hSm.2.2.2.1]
        have h2yLe : y + 2 * y ^ 2 ≤ p.Cdir / (n : ℝ) := by
          have hsq : y * y ≤ y * (1 / 2) := mul_le_mul_of_nonneg_left hyHalf hy0
          have h1 : y + 2 * y ^ 2 ≤ 2 * y := by linarith only [hsq, show y ^ 2 = y * y by ring]
          have h2 : 2 * (p.uMax + 1) ≤ p.Cdir := by
            unfold ScheduleBase.Cdir; rw [le_div_iff₀ p.hepsDir_pos]
            have h3 := mul_le_mul_of_nonneg_left p.hepsDir_le1 (show 0 ≤ 2 * (p.uMax + 1) by linarith only [huPos])
            linarith only [h3, huPos]
          exact le_trans h1 (by dsimp only [y]; rw [show 2 * ((p.uMax + 1) / (n : ℝ)) = 2 * (p.uMax + 1) / (n : ℝ) by ring]; exact div_le_div_of_nonneg_right h2 hnPos.le)
        have hExpLe : Real.exp (-(p.Cdir / (n : ℝ))) ≤ 1 - y :=
          le_trans (Real.exp_le_exp.mpr (by linarith only [h2yLe])) (exp_neg_quad_le_one_sub hy0 hyHalf)
        have hB0NN : 0 ≤ concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d := by
          unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
        have hM := mul_le_mul_of_nonneg_right hExpLe (add_nonneg hB0NN zero_le_one)
        have hNegY : -(certScheduleBaseActual.uMax + 1) / (n : ℝ) = -y := by dsimp only [y, p]; ring
        rw [hNegY] at hStep
        have hyB0 : 0 ≤ y * concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d := mul_nonneg hy0 hB0NN
        have hAlg : (1 - y) * (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d + 1) =
            concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d -
            y * concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d + 1 - y := by ring
        linarith only [hStep, hM, hAlg, hyB0]
      unfold ConResIdx.freeState1Count
      rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (Real.exp_pos _).le
          (Finset.prod_nonneg fun d _ => add_nonneg (by unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le) zero_le_one))
        fun i hi => ?_
      have hExpC : Real.exp (-((Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true).card * p.Cdir / (n : ℝ))) =
          ∏ _d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true), Real.exp (-(p.Cdir / (n : ℝ))) := by
        rw [← Real.exp_sum, Finset.sum_const, nsmul_eq_mul]; congr 1; ring
      rw [hExpC, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun d _ => mul_nonneg (Real.exp_pos _).le
          (add_nonneg (by unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le) zero_le_one))
        fun d _ => hOne i hi d
    have hPQExp : Real.exp (-(∑ i ∈ r.freeOpenSlots, δQ i) -
        (K_op : ℝ) * (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) * P_Q0 ≤ P_Q1 := by
      have hEachQ : ∀ i ∈ r.freeOpenSlots,
          Real.exp (-(δQ i + (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2))) ≤ qRat i := fun i hi => by
        set y := 1 - qRat i
        have hB := hQRatBounds i hi
        have hy0 : 0 ≤ y := by
          have := hB.2.2.1; rw [abs_of_pos (hqPos i)] at this; linarith
        have hyLe : y ≤ C_deltaQ * Real.log (n : ℝ) / (n : ℝ) := by
          have := hB.2.2.2.2; rw [abs_of_nonpos (by linarith), neg_sub] at this; exact this
        have hyHalf : y ≤ 1 / 2 := le_trans hyLe (le_trans hSm.1 (by norm_num))
        have hyUp : y ≤ δQ i + C_Q1 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by linarith [(abs_le.mp hB.2.2.2.1).2]
        have hy2 : 2 * y ^ 2 ≤ 2 * C_deltaQ ^ 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
          have hP := pow_le_pow_left₀ hy0 hyLe 2
          calc 2 * y ^ 2 ≤ 2 * (C_deltaQ * Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by linarith
            _ = _ := by ring
        calc Real.exp (-(δQ i + (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)))
            ≤ Real.exp (-(y + 2 * y ^ 2)) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 1 - y := exp_neg_quad_le_one_sub hy0 hyHalf
          _ = qRat i := by dsimp only [y]; ring
      rw [← le_div_iff₀ hPQ0Pos, hPQRatEq]
      have hProdExp : Real.exp (-(∑ i ∈ r.freeOpenSlots, δQ i) -
            (r.freeOpenSlots.card : ℝ) * (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) =
          ∏ i ∈ r.freeOpenSlots, Real.exp (-(δQ i + (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2))) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
        have hS : ∑ i ∈ r.freeOpenSlots, (δQ i + (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) =
            (∑ i ∈ r.freeOpenSlots, δQ i) +
            (r.freeOpenSlots.card : ℝ) * ((C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) := by
          rw [Finset.sum_add_distrib (f := δQ), Finset.sum_const, nsmul_eq_mul]
        rw [hS]; exact congrArg Real.exp (by ring)
      have hOpR : (r.freeOpenSlots.card : ℝ) ≤ (K_op : ℝ) := by exact_mod_cast hOpCard
      have hMonoExp : Real.exp (-(∑ i ∈ r.freeOpenSlots, δQ i) -
            (K_op : ℝ) * (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) ≤
          Real.exp (-(∑ i ∈ r.freeOpenSlots, δQ i) -
            (r.freeOpenSlots.card : ℝ) * (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have hNN : 0 ≤ (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
          dsimp only [C_Q1]; unfold certAlphaDiscStepLip; positivity
        have hM := mul_le_mul_of_nonneg_right hOpR hNN
        have hA1 : (r.freeOpenSlots.card : ℝ) * ((C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) =
            (r.freeOpenSlots.card : ℝ) * (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by ring
        have hA2 : (K_op : ℝ) * ((C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) =
            (K_op : ℝ) * (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by ring
        linarith only [hM, hA1, hA2]
      exact le_trans hMonoExp (by rw [hProdExp]; exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hEachQ)
    have hB0Exp : Real.exp (-sumR - (K_op : ℝ) * D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) *
        conBeta0Prod r j ≤ conBeta0Prod r (j + 1) := by
      have hEachB0 : ∀ i ∈ r.freeOpenSlots,
          Real.exp (-(∑ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) -
            D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) *
          (∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = false),
            band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) ≤
          ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = false),
            band1Beta0Step M_dir n (j + 1) d.1 ((band3RegionResCell (r.template.region i)).band1Band d) := fun i _ => by
        set S0 := Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = false)
        have hS0Le : ∑ d ∈ S0, band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) ≤
            ∑ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => band1BlockTargetRate_nonneg _ _ _ _ _
        have hCardS0 : (S0.card : ℝ) ≤ D_R := by dsimp only [D_R, D_nat]; exact_mod_cast Finset.card_le_univ S0
        have hProdS0 : Real.exp (-(∑ d ∈ S0, (band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) +
              (L_b1 / (n : ℝ)) ^ 2 / (0.225 * certEpsDir) ^ 3))) *
            (∏ d ∈ S0, band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) ≤
            ∏ d ∈ S0, band1Beta0Step M_dir n (j + 1) d.1 ((band3RegionResCell (r.template.region i)).band1Band d) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod₀ (fun d _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) fun d _ => ?_
          exact (band1Beta1_step_props q hn hM hDiv80k hMSize hSm.2.1 hLogBig16 hSm.2.2.1 hSm.2.2.2.1 hjN
            (band3RegionResCell (r.template.region i)) d).2.2.2.1
        have hExpCmp : Real.exp (-(∑ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) -
              D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) ≤
            Real.exp (-(∑ d ∈ S0, (band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) +
              (L_b1 / (n : ℝ)) ^ 2 / (0.225 * certEpsDir) ^ 3))) := by
          apply Real.exp_le_exp.mpr
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have h1 : (S0.card : ℝ) * ((L_b1 / (n : ℝ)) ^ 2 / (0.225 * certEpsDir) ^ 3) ≤
              D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
            have hEq : (L_b1 / (n : ℝ)) ^ 2 / (0.225 * certEpsDir) ^ 3 = (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * (1 / (n : ℝ) ^ 2) := by ring
            rw [hEq, ← mul_assoc]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hCardS0 (by positivity)) hInvN2 (by positivity) (by positivity)
          linarith only [hS0Le, h1]
        exact le_trans (mul_le_mul_of_nonneg_right hExpCmp (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) hProdS0
      unfold conBeta0Prod
      have hOuter : Real.exp (-sumR - (r.freeOpenSlots.card : ℝ) * D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) *
          (∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = false),
            band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) ≤
          ∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = false),
            band1Beta0Step M_dir n (j + 1) d.1 ((band3RegionResCell (r.template.region i)).band1Band d) := by
        have hEqE : Real.exp (-sumR - (r.freeOpenSlots.card : ℝ) * D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) =
            ∏ i ∈ r.freeOpenSlots, Real.exp (-(∑ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) -
              D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) := by
          rw [← Real.exp_sum]; congr 1
          dsimp only [sumR]; rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul]; ring
        rw [hEqE, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) hEachB0
      have hOpR : (r.freeOpenSlots.card : ℝ) ≤ (K_op : ℝ) := by exact_mod_cast hOpCard
      have hExpM : Real.exp (-sumR - (K_op : ℝ) * D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) ≤
          Real.exp (-sumR - (r.freeOpenSlots.card : ℝ) * D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have hNN : 0 ≤ D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by positivity
        have hM := mul_le_mul_of_nonneg_right hOpR hNN
        have hA1 : (r.freeOpenSlots.card : ℝ) * (D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) =
            (r.freeOpenSlots.card : ℝ) * D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by ring
        have hA2 : (K_op : ℝ) * (D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) =
            (K_op : ℝ) * D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by ring
        linarith only [hM, hA1, hA2]
      exact le_trans (mul_le_mul_of_nonneg_right hExpM (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) hOuter
    -- Multiply all factors of `W1` together!
    set X_exp : ℝ := (p.c0 * Real.log (n : ℝ) + θLogDeriv + conK2Post q - (r.freeState1Count : ℝ) * p.Cdir) / (n : ℝ) -
        hExit - (C_W / 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)
    have hW1Ge : Real.exp X_exp * W0 ≤ W1 := by
      have hSplitW : ∀ k', conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k' =
          (conBeta0Inv * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
            (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
            (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ))) *
          egloEClock p n k' * Real.exp (conK2Post q * ((k' : ℝ) / (n : ℝ))) *
          ((∏ i ∈ r.template.placedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k' (band3RegionResCell (r.template.region i)))) *
           (∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k' (band3RegionResCell (r.template.region i)) d))) *
          (∏ i ∈ r.template.placedSlots, (concreteRhoCell n k' (band3RegionResCell (r.template.region i)) + 1)) *
          (∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
            (concreteBeta1Cell M_dir n k' (band3RegionResCell (r.template.region i)) d + 1)) *
          (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k' (band3RegionResCell (r.template.region i))) *
          conBeta0Prod r k' := fun k' => by
        unfold conResWCrit conResPostGVVScaleExact conResVScale
        simp only [Finset.prod_mul_distrib]; ring
      dsimp only [W0, W1]; rw [hSplitW j, hSplitW (j + 1)]
      have hPrefNN : 0 ≤ conBeta0Inv * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
          (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
          (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) := by
        have hB0P := conBeta0Inv_pos
        have hLP := egloL_pos (by omega : 2 ≤ n)
        have hFlP := conResGeoFloor_pos hn3 r
        exact mul_nonneg (mul_nonneg (mul_nonneg hB0P.le (Real.rpow_pos_of_pos hLP _).le)
          (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card]))
          (Finset.prod_nonneg fun _ _ => by positivity)
      have hExpSum : Real.exp X_exp =
          Real.exp (p.c0 * Real.log (n : ℝ) / (n : ℝ)) *
          Real.exp (conK2Post q / (n : ℝ)) *
          Real.exp (θLogDeriv / (n : ℝ)) *
          Real.exp (-((r.freeState1Count : ℝ) * p.Cdir / (n : ℝ))) *
          Real.exp (-(∑ i ∈ r.freeOpenSlots, δQ i) - (K_op : ℝ) * (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) *
          Real.exp (-sumR - (K_op : ℝ) * D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) := by
        simp only [← Real.exp_add]; congr 1
        dsimp only [X_exp, C_W]; rw [hHExitEq]; ring
      rw [hExpSum, hEClk, hExpK2]
      have hM1 := mul_le_mul hAmpStep hRhoAdd
        (Finset.prod_nonneg fun _ _ => add_nonneg (concreteRhoCell_nonneg (n := n) j _) zero_le_one)
        (mul_nonneg (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le))
      have hM2 := mul_le_mul hM1 hBetaAdd
        (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d _ =>
          add_nonneg (by unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le) zero_le_one))
        (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le))
          (Finset.prod_nonneg fun _ _ => add_nonneg (concreteRhoCell_nonneg (n := n) (j + 1) _) zero_le_one))
      have hM3 := mul_le_mul hM2 hPQExp (mul_nonneg (Real.exp_pos _).le hPQ0Pos.le)
        (mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le))
          (Finset.prod_nonneg fun _ _ => add_nonneg (concreteRhoCell_nonneg (n := n) (j + 1) _) zero_le_one))
          (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d _ =>
            add_nonneg (by unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le) zero_le_one))
      have hM4 := mul_le_mul hM3 hB0Exp (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le))
          (Finset.prod_nonneg fun _ _ => add_nonneg (concreteRhoCell_nonneg (n := n) (j + 1) _) zero_le_one))
          (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d _ =>
            add_nonneg (by unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le) zero_le_one))
          (Finset.prod_pos fun _ _ => Real.exp_pos _).le)
      have hM5 := mul_le_mul_of_nonneg_left hM4 (mul_nonneg (mul_nonneg (mul_nonneg hPrefNN (Real.exp_pos (p.c0 * Real.log (n : ℝ) / (n : ℝ))).le) (egloEClock_pos p n j).le)
        (mul_nonneg (Real.exp_pos (conK2Post q / (n : ℝ))).le (Real.exp_pos (conK2Post q * ((j : ℝ) / (n : ℝ)))).le))
      exact le_trans (le_of_eq (by ring)) (le_trans hM5 (le_of_eq (by ring)))
    have hExp1 : 1 + X_exp ≤ Real.exp X_exp := by linarith only [Real.add_one_le_exp X_exp]
    have hMulW := mul_le_mul_of_nonneg_right hExp1 hW0Pos.le
    dsimp only [X_exp] at hMulW
    have hWAlg : 2 * ((1 + ((p.c0 * Real.log (n : ℝ) + θLogDeriv + conK2Post q - (r.freeState1Count : ℝ) * p.Cdir) / (n : ℝ) -
        hExit - (C_W / 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2))) * W0) - 2 * W0 =
        (2 * (p.c0 * Real.log (n : ℝ) + θLogDeriv + conK2Post q - (r.freeState1Count : ℝ) * p.Cdir) / (n : ℝ) -
          2 * hExit - C_W * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) * W0 := by ring
    linarith only [hW1Ge, hMulW, hWAlg]
  -- Combine `T1` and `2 * W_crit` lower bounds!
  refine ⟨hRhoPos, hBetaPos, hVRefBound, θLogDeriv, hθ0, hRegime, ?_⟩
  have hDiffB : conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) -
      conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j =
      (fV1 * vScEx1 - fV0 * vScEx0) + (2 * W1 - 2 * W0) := by
    unfold conResBarrierExact; dsimp only [fV1, fV0, vScEx1, vScEx0, W1, W0]; ring
  rw [hDiffB]
  have hCWLe : C_W ≤ C_step := by dsimp only [C_step]; linarith
  have hCT1Le : C_PQB + C_T1extra ≤ C_step := by dsimp only [C_step]; linarith
  have hVSc0Pos := conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r j
  have hE1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCT1Le (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) hVSc0Pos.le
  have hE2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCWLe (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) hW0Pos.le
  have hWDist : (2 * (p.c0 * Real.log (n : ℝ) + θLogDeriv + conK2Post q - (r.freeState1Count : ℝ) * p.Cdir) / (n : ℝ) -
      2 * hExit - C_W * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) * W0 =
      (2 * (p.c0 * Real.log (n : ℝ) + θLogDeriv + conK2Post q - (r.freeState1Count : ℝ) * p.Cdir) / (n : ℝ) - 2 * hExit) * W0 -
      C_W * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * W0 := by ring
  have hStepDist : C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (vSc0 + W0) =
      C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0 + C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * W0 := by ring
  linarith only [hT1Lower, hWLower, hE1, hE2, hWDist, hStepDist]

/-! ### 3. Exact Same-`M` Geometric-Blocking Pinning & Zero-`ConTierBoundAt` Band-2 Pair Pinning -/

/-- Exact bridge from `conResGeoFloor * ∏ slotWtAt` (with `P_old = midPlaced`) to `conResVScale`. -/
lemma conRes_slotWtAt_prod_le_vScale {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn : 0 < n) (hm : 0 < m_micro)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) :
    let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true
    conResGeoFloor r *
      (∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i) ≤
    conResVScale hn M_dir RB2 R_bdy hm D₀ r k := by
  intro P_old
  have hPart : conFreeSlots r ∅ = r.template.placedSlots ∪ r.freeOpenSlots := by
    ext i
    simp only [conFreeSlots, ConResIdx.freeOpenSlots, Band3PathTemplateRes.placedSlots,
      Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.notMem_empty, false_and, false_implies, not_false_eq_true, implies_true, and_true]
    constructor
    · intro hNP
      cases hP : r.template.isPlaced i
      · exact Or.inr ⟨rfl, hNP⟩
      · exact Or.inl rfl
    · rintro (hP | ⟨_, hNP⟩)
      · have hiPl : i ∈ r.template.placedSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩
        rw [← r.freePlacedSlots_eq_placedSlots] at hiPl
        exact (Finset.mem_filter.mp hiPl).2
      · exact hNP
  have hDisj : Disjoint r.template.placedSlots r.freeOpenSlots := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
    rw [a1] at a2; exact Bool.noConfusion a2
  have hProdEq : (∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i) =
      (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
      (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) := by
    rw [hPart, Finset.prod_union hDisj]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hP : r.template.isPlaced i = true := (Finset.mem_filter.mp hi).2
      unfold slotWtAt
      have hEx : ∃ j ∈ P_old, i = midSlot j := by
        unfold Band3PathTemplateRes.isPlaced at hP
        split_ifs at hP with hOdd
        exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩,
          Fin.ext (by dsimp [midSlot]; omega)⟩
      rw [if_pos hEx]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hF : r.template.isPlaced i = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      unfold slotWtAt
      have hNotEx : ¬ ∃ j ∈ P_old, i = midSlot j := by
        rintro ⟨j, hj, rfl⟩
        rw [Band3PathTemplateRes.isPlaced_midSlot] at hF
        rw [(Finset.mem_filter.mp hj).2] at hF; cases hF
      rw [if_neg hNotEx]
  rw [hProdEq]; unfold conResVScale
  have hProdNN : 0 ≤ (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
      (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card]) hProdNN

set_option maxHeartbeats 2400000 in
/-- Prefix-dependent single-triple pinning helper on `geoSegResFamily` when `jS + L_blk < m'` (`ZERO ConTierBoundAt`)! -/
theorem card_geoSeg_left_tripPred_le {n M_dir RB2 R_bdy m_micro D₀ k m' : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hm'Hi : m' ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_tri saveNC : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCtri : 0 ≤ C_tri) (hSaveNC0 : 0 ≤ saveNC)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    {a b : Fin n × Fin n} (ha : a ∉ st.placed) (hb : b ∉ st.placed)
    (P' : Finset (Fin m'))
    (reg' : Fin (2 * m' + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (iS : Fin (2 * m' + 1)) (hiS0 : iS.1 ≠ 0) (hiSL : iS.1 ≠ 2 * m')
    (hiSLeft : (iS.1 - 1) / 2 + certScheduleBaseActual.Lblk < m')
    (hiSOpen : ¬ (∃ j ∈ P', iS = midSlot j))
    (hLive' : ∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), ¬ (∃ j ∈ P', i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg' i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg' i)))
    (P_pref : (Fin (2 * ((iS.1 - 1) / 2) + 1) → Fin n × Fin n) → (Fin n × Fin n) → Prop)
    (hTripBound : ∀ (g : Fin (2 * ((iS.1 - 1) / 2) + 1) → Fin n × Fin n),
      let jS := (iS.1 - 1) / 2
      let isMid := decide (iS.1 % 2 = 1)
      let iOther : Fin (2 * m' + 1) := if isMid then spineSlot ⟨jS + 1, by omega⟩ else midSlot ⟨jS, by omega⟩
      let plOther : Bool := if isMid then false else decide ((⟨jS, by omega⟩ : Fin m') ∈ P')
      let a₀ := g (spineSlot (Fin.last jS))
      a₀ ∉ st.placed →
      (∀ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), IsSlotActiveAt st
        (Finset.univ.filter fun j : Fin jS => (⟨j.1, by have := j.2; omega⟩ : Fin m') ∈ P') i (g i)) →
      g ∈ geoWalkFamily (by omega) certScheduleBaseActual.R0 M_dir RB2 hm D₀ jS a (fun i => reg' ⟨i.1, by have := i.2; omega⟩) →
      ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a₀ ∧ pr.2 ≠ a₀ ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a₀, pr.1) ∧
          pr.1 ∈ st.openSet ∩ band3RegionResPts (by omega) certScheduleBaseActual.R0 M_dir hm D₀ (reg' iS) ∧
          P_pref g pr.1 ∧
          (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
          pr.2 ∈ band3RegionResPts (by omega) certScheduleBaseActual.R0 M_dir hm D₀ (reg' iOther)).card : ℝ)) ≤
        C_tri * saveNC * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          concreteQSlCell (by omega : 0 < n) M_dir RB2 k (band3RegionResCell (reg' iS)) *
          (if plOther then 1 / (n : ℝ) else concreteQSlCell (by omega : 0 < n) M_dir RB2 k (band3RegionResCell (reg' iOther)))) :
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    let jS := (iS.1 - 1) / 2
    (((geoSegResFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
        (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
        P_pref (fun t => f ⟨t.1, by have := t.2; omega⟩) (f iS)).card : ℝ) ≤
      (C_tri * C_w ^ (m' - 1)) * (saveNC * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0))) *
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
  intro hn C_w jS
  let p := certScheduleBaseActual
  set L := p.Lblk
  set s := m' - L
  have hL4 : 4 ≤ L := by
    have h4 := p.Lblk_ge_four_div_eps0; rw [certScheduleBaseActual_eps0] at h4
    exact_mod_cast (le_trans (by unfold certEps0; norm_num : (4 : ℝ) ≤ 4 / certEps0) h4)
  have hjSDef : jS = (iS.1 - 1) / 2 := rfl
  have hLDef : L = certScheduleBaseActual.Lblk := rfl
  have hsDef : s = m' - L := rfl
  have hjSLt : jS < s := by omega
  have hsSum : s + L = m' := by omega
  have hsLeM : s ≤ m' := by omega
  have hjSLtM : jS < m' := by omega
  set isMid : Bool := decide (iS.1 % 2 = 1)
  have hiVal : iS.1 = if isMid then 2 * jS + 1 else 2 * jS + 2 := by
    dsimp only [isMid]; split_ifs with h
    · rw [decide_eq_true_iff] at h; omega
    · rw [decide_eq_true_iff] at h; omega
  have hiValT : isMid = true → iS.1 = 2 * jS + 1 := fun h => by rw [hiVal, if_pos h]
  have hiValF : isMid = false → iS.1 = 2 * jS + 2 := fun h => by rw [hiVal, if_neg (by rw [h]; exact Bool.false_ne_true)]
  let iOther : Fin (2 * m' + 1) := if isMid then spineSlot ⟨jS + 1, by omega⟩ else midSlot ⟨jS, by omega⟩
  let plOther : Bool := if isMid then false else decide ((⟨jS, by omega⟩ : Fin m') ∈ P')
  let P1 : Finset (Fin jS) := Finset.univ.filter fun j => (⟨j.1, by have := j.2; omega⟩ : Fin m') ∈ P'
  let reg1 : Fin (2 * jS + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg' ⟨i.1, by have := i.2; omega⟩
  let m2 := s - 1 - jS
  have hm2Eq : m2 + jS + 1 = s := by dsimp only [m2]; omega
  let P2 : Finset (Fin m2) := Finset.univ.filter fun j => (⟨j.1 + jS + 1, by have := j.2; omega⟩ : Fin m') ∈ P'
  let reg2 : Fin (2 * m2 + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg' ⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩
  let P_L : Finset (Fin s) := Finset.univ.filter fun j => (⟨j.1, by have := j.2; omega⟩ : Fin m') ∈ P'
  let regL : Fin (2 * s + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg' ⟨i.1, by have := i.2; omega⟩
  set G := (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
    (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
    P_pref (fun t => f ⟨t.1, by have := t.2; omega⟩) (f iS)
  let walkOf : (Fin (2 * m' + 1) → Fin n × Fin n) → (Fin (2 * s + 1) → Fin n × Fin n) :=
    fun f i => f ⟨i.1, by have := i.2; omega⟩
  let F_walk := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ s a regL).filter fun g =>
    (∀ i ∈ walkFreeSlots (∅ : Finset (Fin s)), IsSlotActiveAt st P_L i (g i)) ∧
    P_pref (fun t => g ⟨t.1, by have := t.2; omega⟩) (g ⟨iS.1, by omega⟩) ∧
    g (spineSlot (Fin.last s)) ≠ b
  -- Step 1: Partition `G` by `walkOf f ∈ F_walk` and bound each bridge fiber by `hPreExt.1`!
  have hPartW : (G.card : ℝ) ≤ ∑ g ∈ F_walk, ((G.filter fun f => walkOf f = g).card : ℝ) := by
    have hSub : G ⊆ F_walk.biUnion fun g => G.filter fun f => walkOf f = g := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfPr⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hf0, hfEnd, hReg, hTrip, hDist⟩
      refine Finset.mem_biUnion.mpr ⟨walkOf f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i₁ i₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp at this; omega),
        by dsimp only [walkOf, spineSlot] at hf0 ⊢; exact hf0,
        fun i hi0 => hReg ⟨i.1, by have := i.2; omega⟩ hi0 (by dsimp; have := i.2; omega),
        fun j => hTrip ⟨j.1, by have := j.2; omega⟩,
        fun j₁ j₂ hne => hDist ⟨j₁.1, by have := j₁.2; omega⟩ ⟨j₂.1, by have := j₂.2; omega⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩,
        fun i hi => ?_, hfPr, ?_⟩, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
      · have hA := hfAct ⟨i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hi).2.1, by dsimp; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        have hIff : (∃ j ∈ P_L, i = midSlot j) ↔ (∃ j ∈ P', (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
          · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
            exact ⟨⟨j.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
        exact isSlotActiveAt_of_iff hIff hA
      · intro hEq; have := congrArg Fin.val (hInj (hEq.trans hfEnd.symm)); dsimp [walkOf, spineSlot] at this; omega
    exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
  -- Bridge fiber bound via `hPreExt.1`:
  let midPlB : Fin L → Bool := fun j => decide ((⟨j.1 + s, by have := j.2; omega⟩ : Fin m') ∈ P')
  let cellsB : Fin (2 * L - 1) → PaperRefinedCell p.R0 :=
    fun i => band3RegionResCell (reg' ⟨i.1 + 2 * s + 1, by have := i.2; omega⟩)
  have hFibB : ∀ g ∈ F_walk, ((G.filter fun f => walkOf f = g).card : ℝ) ≤
      ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
      (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) *
      ∏ t : Fin (2 * L - 1), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨t.1 + 2 * s + 1, by have := t.2; omega⟩ := fun g hg => by
    set xS := g (spineSlot (Fin.last s))
    have hxSNe : xS ≠ b := (Finset.mem_filter.mp hg).2.2.2
    let brOf : (Fin (2 * m' + 1) → Fin n × Fin n) → (Fin (2 * L - 1) → Fin n × Fin n) :=
      fun f i => f ⟨i.1 + 2 * s + 1, by have := i.2; omega⟩
    have hInjB : Set.InjOn brOf ((G.filter fun f => walkOf f = g) : Set _) := by
      intro f₁ hf₁ f₂ hf₂ hEq
      have h1 := Finset.mem_filter.mp hf₁; have h2 := Finset.mem_filter.mp hf₂
      have hfEnd1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).2.2.2.1
      have hfEnd2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2.1).1).2.2.2.1
      funext i
      by_cases hLt : i.1 < 2 * s + 1
      · have := congrFun (h1.2.trans h2.2.symm) ⟨i.1, hLt⟩; simpa [walkOf] using this
      · by_cases hEnd : i.1 = 2 * m'
        · have hiE : i = spineSlot (Fin.last m') := Fin.ext (by dsimp [spineSlot]; omega)
          rw [hiE, hfEnd1, hfEnd2]
        · have hT := congrFun hEq ⟨i.1 - (2 * s + 1), by have := i.2; omega⟩
          dsimp only [brOf] at hT
          have hIdx : (⟨i.1 - (2 * s + 1) + 2 * s + 1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = i := Fin.ext (by dsimp; omega)
          rwa [hIdx] at hT
    have hSubB : (G.filter fun f => walkOf f = g).image brOf ⊆
        preExtRealized (bridgeFamily hn p.R0 M_dir RB2 L xS b cellsB) (bridgeIsPl midPlB) st := by
      intro h hh; rcases Finset.mem_image.mp hh with ⟨f, hf, rfl⟩
      rcases Finset.mem_filter.mp hf with ⟨hfG, hfw⟩
      rcases Finset.mem_filter.mp hfG with ⟨hfSeg, hfAct, _⟩
      rcases (Finset.mem_filter.mp hfSeg).2 with ⟨hInjF, _, hfEnd, hRegF, hTripF, hDistF⟩
      have hfxS : f ⟨2 * s, by omega⟩ = xS := by
        have := congrFun hfw (spineSlot (Fin.last s)); dsimp [walkOf, xS, spineSlot] at this ⊢; exact this
      have hfb : f ⟨2 * m', by omega⟩ = b := hfEnd
      have hBExt : ∀ t : Fin (2 * L + 1), bridgeExt xS b (brOf f) t = f ⟨t.1 + 2 * s, by have := t.2; omega⟩ := fun t => by
        unfold bridgeExt; split_ifs with h0 hL
        · rw [← hfxS]; congr 1; exact Fin.ext (by dsimp; omega)
        · rw [← hfb]; congr 1; exact Fin.ext (by dsimp; omega)
        · dsimp only [brOf]; congr 1; exact Fin.ext (by dsimp; omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i₁ i₂ hEq => Fin.ext (by have := congrArg Fin.val (hInjF hEq); dsimp at this; omega),
        fun i => ⟨fun h => by have := congrArg Fin.val (hInjF (h.trans hfxS.symm)); dsimp at this; omega,
          fun h => by have := congrArg Fin.val (hInjF (h.trans hfb.symm)); dsimp at this; omega,
          band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hRegF ⟨i.1 + 2 * s + 1, by have := i.2; omega⟩ (by dsimp; omega) (by dsimp; have := i.2; omega))⟩,
        fun j => by
          have hT := hTripF ⟨j.1 + s, by have := j.2; omega⟩
          have h0 : bridgeExt xS b (brOf f) ⟨2 * j.1, by omega⟩ = f (spineSlot (⟨j.1 + s, by have := j.2; omega⟩ : Fin m').castSucc) :=
            (hBExt _).trans (congrArg f (Fin.ext (by dsimp [spineSlot]; omega)))
          have h1 : bridgeExt xS b (brOf f) ⟨2 * j.1 + 1, by omega⟩ = f (midSlot ⟨j.1 + s, by have := j.2; omega⟩) :=
            (hBExt _).trans (congrArg f (Fin.ext (by dsimp [midSlot]; omega)))
          have h2 : bridgeExt xS b (brOf f) ⟨2 * j.1 + 2, by omega⟩ = f (spineSlot (⟨j.1 + s, by have := j.2; omega⟩ : Fin m').succ) :=
            (hBExt _).trans (congrArg f (Fin.ext (by dsimp [spineSlot]; omega)))
          rw [h0, h1, h2]; exact hT,
        fun j₁ j₂ hne => by
          have hD := hDistF ⟨j₁.1 + s, by have := j₁.2; omega⟩ ⟨j₂.1 + s, by have := j₂.2; omega⟩
            (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
          have hSp : ∀ (j : Fin L), bridgeExt xS b (brOf f) ⟨2 * j.1, by omega⟩ = f (spineSlot (⟨j.1 + s, by have := j.2; omega⟩ : Fin m').castSucc) ∧
              bridgeExt xS b (brOf f) ⟨2 * j.1 + 2, by omega⟩ = f (spineSlot (⟨j.1 + s, by have := j.2; omega⟩ : Fin m').succ) := fun j =>
            ⟨(hBExt _).trans (congrArg f (Fin.ext (by dsimp [spineSlot]; omega))),
             (hBExt _).trans (congrArg f (Fin.ext (by dsimp [spineSlot]; omega)))⟩
          rw [(hSp j₁).1, (hSp j₁).2, (hSp j₂).1, (hSp j₂).2]; exact hD⟩, ?_⟩
      have hActI : ∀ i : Fin (2 * L - 1),
          (bridgeIsPl midPlB i = true → brOf f i ∈ st.placed) ∧ (bridgeIsPl midPlB i = false → brOf f i ∈ st.openSet) := fun i => by
        have hA := hfAct ⟨i.1 + 2 * s + 1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp; omega, by dsimp; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        unfold IsSlotActiveAt at hA; unfold bridgeIsPl
        by_cases hEv : i.1 % 2 = 0
        · have hIff : (∃ j ∈ P', (⟨i.1 + 2 * s + 1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = midSlot j) ↔
              midPlB ⟨i.1 / 2, by have := i.2; omega⟩ = true := by
            dsimp only [midPlB]; rw [decide_eq_true_iff]
            constructor
            · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
              convert hj using 1; exact Fin.ext (by dsimp; omega)
            · intro hj; exact ⟨⟨i.1 / 2 + s, by have := i.2; omega⟩, hj, Fin.ext (by dsimp [midSlot]; omega)⟩
          rw [dif_pos hEv]
          constructor
          · intro hM; rwa [if_pos (hIff.mpr hM)] at hA
          · intro hM; rwa [if_neg (fun h => by have := hIff.mp h; rw [this] at hM; cases hM)] at hA
        · have hNotE : ¬ ∃ j ∈ P', (⟨i.1 + 2 * s + 1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = midSlot j := by
            rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
          rw [dif_neg hEv]
          exact ⟨(fun h => by cases h), (fun _ => by rwa [if_neg hNotE] at hA)⟩
      exact ⟨fun i h => (hActI i).1 h, fun i h => (hActI i).2 h⟩
    have hPre := hPreExt.1 L le_rfl (by omega) xS b hxSNe midPlB cellsB (fun i => band3RegionResCell_mem _) (fun i hF => by
      refine hLive' ⟨i.1 + 2 * s + 1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp; omega, by dsimp; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
      rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
      unfold bridgeIsPl at hF; rw [dif_pos (by omega)] at hF
      have hMem : midPlB ⟨i.1 / 2, by have := i.2; omega⟩ = true := by
        dsimp only [midPlB]; rw [decide_eq_true_iff]; convert hj using 1; exact Fin.ext (by dsimp; omega)
      rw [hMem] at hF; cases hF)
    have hBaseEq : bridgeBaseScale hn M_dir RB2 k L midPlB cellsB =
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) *
        ∏ t : Fin (2 * L - 1), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨t.1 + 2 * s + 1, by have := t.2; omega⟩ := by
      unfold bridgeBaseScale; congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      unfold slotWtAt bridgeIsPl
      by_cases hEv : t.1 % 2 = 0
      · have hIff : (∃ j ∈ P', (⟨t.1 + 2 * s + 1, by have := t.2; omega⟩ : Fin (2 * m' + 1)) = midSlot j) ↔
            midPlB ⟨t.1 / 2, by have := t.2; omega⟩ = true := by
          dsimp only [midPlB]; rw [decide_eq_true_iff]
          constructor
          · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
            convert hj using 1; exact Fin.ext (by dsimp; omega)
          · intro hj; exact ⟨⟨t.1 / 2 + s, by have := t.2; omega⟩, hj, Fin.ext (by dsimp [midSlot]; omega)⟩
        rw [dif_pos hEv]; by_cases hM : midPlB ⟨t.1 / 2, by have := t.2; omega⟩ = true
        · rw [if_pos hM, if_pos (hIff.mpr hM)]
        · rw [if_neg hM, if_neg (fun h => hM (hIff.mp h))]
      · have hNotE : ¬ ∃ j ∈ P', (⟨t.1 + 2 * s + 1, by have := t.2; omega⟩ : Fin (2 * m' + 1)) = midSlot j := by
          rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
        rw [dif_neg hEv, if_neg Bool.false_ne_true, if_neg hNotE]
    have hCLe : (G.filter fun f => walkOf f = g).card ≤
        (preExtRealized (bridgeFamily hn p.R0 M_dir RB2 L xS b cellsB) (bridgeIsPl midPlB) st).card := by
      rw [← Finset.card_image_of_injOn hInjB]; exact Finset.card_le_card hSubB
    rw [hBaseEq, ← mul_assoc] at hPre; exact le_trans (Nat.cast_le.mpr hCLe) hPre
  -- Step 2: Bound `F_walk` via prefix `[0, jS)` + single-triple `hTripBound` + suffix `[jS + 1, s)`!
  let prefOf : (Fin (2 * s + 1) → Fin n × Fin n) → (Fin (2 * jS + 1) → Fin n × Fin n) :=
    fun g t => g ⟨t.1, by have := t.2; omega⟩
  let sufOf : (Fin (2 * s + 1) → Fin n × Fin n) → (Fin (2 * m2 + 1) → Fin n × Fin n) :=
    fun g t => g ⟨t.1 + 2 * jS + 2, by have := t.2; omega⟩
  let F1 := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ jS a reg1).filter fun g =>
    ∀ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), IsSlotActiveAt st P1 i (g i)
  have hF1Bd : (F1.card : ℝ) ≤ (C_w ^ jS) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ jS *
      ∏ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), slotWtAt hn M_dir RB2 k m_micro D₀ jS P1 reg1 i := by
    have hS := card_walk_pin_simple_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
      hQSlLo hMomMicro hMomBdy jS a ha P1 ∅ reg1 (fun i hi hNP => by
        refine hLive' ⟨i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1,
          by dsimp; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
        rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
        exact hNP ⟨⟨j.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by dsimp [midSlot]; omega)⟩) (fun _ => a)
    simpa only [Finset.card_empty, pow_zero, mul_one, div_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] using hS
  have hPartP : (F_walk.card : ℝ) ≤ ∑ g₁ ∈ F1, ((F_walk.filter fun g => prefOf g = g₁).card : ℝ) := by
    have hSub : F_walk ⊆ F1.biUnion fun g₁ => F_walk.filter fun g => prefOf g = g₁ := by
      intro g hg; rcases Finset.mem_filter.mp hg with ⟨hgW, hgAct, _, _⟩
      rcases (Finset.mem_filter.mp hgW).2 with ⟨hInj, hg0, hReg, hTrip, hDist⟩
      refine Finset.mem_biUnion.mpr ⟨prefOf g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i₁ i₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp at this; omega),
        by dsimp only [prefOf, spineSlot] at hg0 ⊢; exact hg0,
        fun i hi0 => hReg ⟨i.1, by have := i.2; omega⟩ hi0,
        fun j => hTrip ⟨j.1, by have := j.2; omega⟩,
        fun j₁ j₂ hne => hDist ⟨j₁.1, by have := j₁.2; omega⟩ ⟨j₂.1, by have := j₂.2; omega⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩, fun i hi => ?_⟩,
        Finset.mem_filter.mpr ⟨hg, rfl⟩⟩
      have hA := hgAct ⟨i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hi).2.1, fun _ h => (Finset.notMem_empty _ h).elim⟩)
      have hIff : (∃ j ∈ P1, i = midSlot j) ↔ (∃ j ∈ P_L, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * s + 1)) = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
        · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
          exact ⟨⟨j.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
      exact isSlotActiveAt_of_iff hIff hA
    exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
  have hFibP : ∀ g₁ ∈ F1, ((F_walk.filter fun g => prefOf g = g₁).card : ℝ) ≤
      (C_tri * saveNC * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
        slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iS *
        slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iOther) *
      ((C_w ^ m2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 *
        ∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i) := fun g₁ hg₁ => by
    set a₀ := g₁ (spineSlot (Fin.last jS))
    have ha₀NP : a₀ ∉ st.placed := by
      by_cases hjS0 : jS = 0
      · have hEq : a₀ = a := by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hg₁).1).2.2.1
          dsimp only [a₀]; convert this using 2; exact Fin.ext (by simp [spineSlot, hjS0])
        rw [hEq]; exact ha
      · have hA := (Finset.mem_filter.mp hg₁).2 (spineSlot (Fin.last jS))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        exact Finset.disjoint_left.mp hDisj ((isSlotActiveAt_spineSlot st P1 _ _).mp hA)
    set G1 := F_walk.filter fun g => prefOf g = g₁
    set Trip := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
      pr.1 ≠ a₀ ∧ pr.2 ≠ a₀ ∧ pr.1 ≠ pr.2 ∧
      Collinear (Process.toZ a₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
      RB2 < bdyLineHeight (a₀, pr.1) ∧
      pr.1 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg' iS) ∧
      P_pref g₁ pr.1 ∧
      (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
      pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (reg' iOther)
    have hTB := hTripBound g₁ ha₀NP (Finset.mem_filter.mp hg₁).2 (Finset.mem_filter.mp hg₁).1
    have hPartT : (G1.card : ℝ) ≤ ∑ pr ∈ Trip, ((G1.filter fun g => g ⟨iS.1, by omega⟩ = pr.1 ∧ g ⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩ = pr.2).card : ℝ) := by
      have hSub : G1 ⊆ Trip.biUnion fun pr => G1.filter fun g =>
          g ⟨iS.1, by omega⟩ = pr.1 ∧ g ⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩ = pr.2 := by
        intro g hg; rcases Finset.mem_filter.mp hg with ⟨hgW, hgPre⟩
        rcases Finset.mem_filter.mp hgW with ⟨hgG, hgAct, hgPr, _⟩
        rcases (Finset.mem_filter.mp hgG).2 with ⟨hInj, _, hReg, hTrip, _⟩
        have hga : g (spineSlot ⟨jS, by omega⟩) = a₀ := by
          have := congrFun hgPre (spineSlot (Fin.last jS)); dsimp only [prefOf, a₀, spineSlot] at this ⊢; exact this
        have h1a : g ⟨iS.1, by omega⟩ ≠ a₀ := fun h => by
          have := congrArg Fin.val (hInj (h.trans hga.symm)); dsimp [spineSlot] at this
          cases hM : isMid <;> [have := hiValF hM; have := hiValT hM] <;> omega
        have h2a : g ⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩ ≠ a₀ := fun h => by
          have := congrArg Fin.val (hInj (h.trans hga.symm))
          cases hM : isMid <;> simp [iOther, hM, spineSlot, midSlot] at this <;> omega
        have h12 : g ⟨iS.1, by omega⟩ ≠ g ⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩ := fun h => by
          have := congrArg Fin.val (hInj h)
          cases hM : isMid <;> simp [iOther, hM, spineSlot, midSlot] at this <;> [have := hiValF hM; have := hiValT hM] <;> omega
        have hTj := hTrip ⟨jS, hjSLt⟩
        have hCol : Collinear (Process.toZ a₀) (Process.toZ (g ⟨iS.1, by omega⟩))
            (Process.toZ (g ⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩)) := by
          have hc := hTj.1; rw [show g (spineSlot (⟨jS, hjSLt⟩ : Fin s).castSucc) = a₀ from hga] at hc
          by_cases hM : isMid = true
          · have h1 : (⟨iS.1, by omega⟩ : Fin (2 * s + 1)) = midSlot ⟨jS, hjSLt⟩ := Fin.ext (by simp [midSlot, hiVal, hM])
            have h2 : (⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩ : Fin (2 * s + 1)) = spineSlot (⟨jS, hjSLt⟩ : Fin s).succ :=
              Fin.ext (by simp [iOther, hM, spineSlot])
            rw [h1, h2]; exact hc
          · have h1 : (⟨iS.1, by omega⟩ : Fin (2 * s + 1)) = spineSlot (⟨jS, hjSLt⟩ : Fin s).succ := Fin.ext (by simp [spineSlot, hiVal, hM]; omega)
            have h2 : (⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩ : Fin (2 * s + 1)) = midSlot ⟨jS, hjSLt⟩ :=
              Fin.ext (by simp [iOther, hM, midSlot])
            rw [h1, h2]; unfold Collinear at hc ⊢; linarith
        have hGt : RB2 < bdyLineHeight (a₀, g ⟨iS.1, by omega⟩) := by
          have hH := hTj.2; rw [show g (spineSlot (⟨jS, hjSLt⟩ : Fin s).castSucc) = a₀ from hga] at hH
          have hc := hTj.1; rw [show g (spineSlot (⟨jS, hjSLt⟩ : Fin s).castSucc) = a₀ from hga] at hc
          by_cases hM : isMid = true
          · have h1 : (⟨iS.1, by omega⟩ : Fin (2 * s + 1)) = midSlot ⟨jS, hjSLt⟩ := Fin.ext (by simp [midSlot, hiVal, hM])
            have haZ : a₀ ≠ g (spineSlot (⟨jS, hjSLt⟩ : Fin s).succ) := fun h => by
              have := congrArg Fin.val (hInj (hga.trans h)); dsimp [spineSlot] at this; omega
            rw [h1, bdyLineHeight_eq_of_collinear_ne (h1 ▸ h1a.symm) haZ hc]; exact hH
          · have h1 : (⟨iS.1, by omega⟩ : Fin (2 * s + 1)) = spineSlot (⟨jS, hjSLt⟩ : Fin s).succ := Fin.ext (by simp [spineSlot, hiVal, hM]; omega)
            rw [h1]; exact hH
        have hPinOp : g ⟨iS.1, by omega⟩ ∈ st.openSet := by
          have hA := hgAct ⟨iS.1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS0, fun _ h => (Finset.notMem_empty _ h).elim⟩)
          unfold IsSlotActiveAt at hA
          rwa [if_neg (by rintro ⟨j, hj, hEq⟩; apply hiSOpen; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; exact this)⟩)] at hA
        have hOthSt : if plOther then g ⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩ ∈ st.placed
            else g ⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩ ∈ st.openSet := by
          have hA := hgAct ⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
          by_cases hM : isMid = true
          · simp only [plOther, hM, ↓reduceIte, Bool.false_eq_true]
            have hE : (⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩ : Fin (2 * s + 1)) = spineSlot ⟨jS + 1, by omega⟩ :=
              Fin.ext (by simp [iOther, hM, spineSlot])
            rw [hE] at hA ⊢; exact (isSlotActiveAt_spineSlot st P_L _ _).mp hA
          · have hMF : isMid = false := Bool.eq_false_iff.mpr hM
            simp only [plOther, hMF, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
            have hE : (⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩ : Fin (2 * s + 1)) = midSlot ⟨jS, hjSLt⟩ :=
              Fin.ext (by simp [iOther, hMF, midSlot])
            rw [hE] at hA ⊢
            have hM' := (isSlotActiveAt_midSlot st P_L ⟨jS, hjSLt⟩ _).mp hA
            have hIff : (⟨jS, hjSLt⟩ : Fin s) ∈ P_L ↔ (⟨jS, by omega⟩ : Fin m') ∈ P' := by simp [P_L]
            by_cases hP : (⟨jS, by omega⟩ : Fin m') ∈ P'
            · rw [if_pos hP]; rwa [if_pos (hIff.mpr hP)] at hM'
            · rw [if_neg hP]; rwa [if_neg (fun h => hP (hIff.mp h))] at hM'
        refine Finset.mem_biUnion.mpr ⟨(g ⟨iS.1, by omega⟩, g ⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1a, h2a, h12, hCol, hGt,
            Finset.mem_inter.mpr ⟨hPinOp, hReg ⟨iS.1, by omega⟩ hiS0⟩,
            by change P_pref (prefOf g) _ at hgPr; rwa [hgPre] at hgPr, hOthSt,
            by convert hReg ⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩
                (by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot]) using 2⟩,
          Finset.mem_filter.mpr ⟨hg, rfl, rfl⟩⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hFibT : ∀ pr ∈ Trip, ((G1.filter fun g =>
        g ⟨iS.1, by omega⟩ = pr.1 ∧ g ⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩ = pr.2).card : ℝ) ≤
        (C_w ^ m2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i := fun pr hpr => by
      let zNext : Fin n × Fin n := if isMid then pr.2 else pr.1
      have hzNextNP : zNext ∉ st.placed := by
        have h := (Finset.mem_filter.mp hpr).2
        dsimp only [zNext]; split_ifs with hM
        · have : plOther = false := by simp [plOther, hM]
          rw [this] at h; exact Finset.disjoint_left.mp hDisj (by simpa using h.2.2.2.2.2.2.2.1)
        · exact Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp h.2.2.2.2.2.1).1
      have hInjS : Set.InjOn sufOf ((G1.filter fun g => g ⟨iS.1, by omega⟩ = pr.1 ∧
          g ⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩ = pr.2) : Set _) := by
        intro g₁' hg₁' g₂' hg₂' hEq
        have h1 := Finset.mem_filter.mp hg₁'; have h2 := Finset.mem_filter.mp hg₂'
        have hp1 := (Finset.mem_filter.mp h1.1).2; have hp2 := (Finset.mem_filter.mp h2.1).2
        funext i
        by_cases hLt : i.1 < 2 * jS + 1
        · have := congrFun (hp1.trans hp2.symm) ⟨i.1, hLt⟩; simpa [prefOf] using this
        · by_cases hEq1 : i.1 = 2 * jS + 1
          · by_cases hM : isMid = true
            · have hiE : i = ⟨iS.1, by omega⟩ := Fin.ext (by rw [hiVal, if_pos hM]; omega)
              rw [hiE, h1.2.1, h2.2.1]
            · have hiE : i = ⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩ :=
                Fin.ext (by dsimp [iOther]; rw [if_neg hM]; dsimp [midSlot]; omega)
              rw [hiE, h1.2.2, h2.2.2]
          · have hT := congrFun hEq ⟨i.1 - (2 * jS + 2), by have := i.2; omega⟩
            dsimp only [sufOf] at hT
            have hIdx : (⟨i.1 - (2 * jS + 2) + 2 * jS + 2, by have := i.2; omega⟩ : Fin (2 * s + 1)) = i := Fin.ext (by dsimp; omega)
            rwa [hIdx] at hT
      have hSubS : (G1.filter fun g => g ⟨iS.1, by omega⟩ = pr.1 ∧
            g ⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩ = pr.2).image sufOf ⊆
          (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ m2 zNext reg2).filter fun h =>
            ∀ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), IsSlotActiveAt st P2 i (h i) := by
        intro h hh; rcases Finset.mem_image.mp hh with ⟨g, hg, rfl⟩
        rcases Finset.mem_filter.mp hg with ⟨hgG1, hg1, hg2⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hgG1).1 with ⟨hgW, hgAct, _, _⟩
        rcases (Finset.mem_filter.mp hgW).2 with ⟨hInjG, _, hRegG, hTripG, hDistG⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i₁ i₂ hEq => Fin.ext (by have := congrArg Fin.val (hInjG hEq); dsimp at this; omega), ?_,
          fun i _ => hRegG ⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩ (by dsimp; omega),
          fun j => by
            have hT := hTripG ⟨j.1 + jS + 1, by have := j.2; omega⟩
            have h1 : sufOf g (spineSlot j.castSucc) = g (spineSlot (⟨j.1 + jS + 1, by have := j.2; omega⟩ : Fin s).castSucc) :=
              congrArg g (Fin.ext (by dsimp [spineSlot]; omega))
            have h2 : sufOf g (midSlot j) = g (midSlot ⟨j.1 + jS + 1, by have := j.2; omega⟩) :=
              congrArg g (Fin.ext (by dsimp [midSlot]; omega))
            have h3 : sufOf g (spineSlot j.succ) = g (spineSlot (⟨j.1 + jS + 1, by have := j.2; omega⟩ : Fin s).succ) :=
              congrArg g (Fin.ext (by dsimp [spineSlot]; omega))
            rw [h1, h2, h3]; exact hT,
          fun j₁ j₂ hne => by
            have hD := hDistG ⟨j₁.1 + jS + 1, by have := j₁.2; omega⟩ ⟨j₂.1 + jS + 1, by have := j₂.2; omega⟩
              (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
            have h1 : sufOf g (spineSlot j₁.castSucc) = g (spineSlot (⟨j₁.1 + jS + 1, by have := j₁.2; omega⟩ : Fin s).castSucc) :=
              congrArg g (Fin.ext (by dsimp [spineSlot]; omega))
            have h2 : sufOf g (spineSlot j₁.succ) = g (spineSlot (⟨j₁.1 + jS + 1, by have := j₁.2; omega⟩ : Fin s).succ) :=
              congrArg g (Fin.ext (by dsimp [spineSlot]; omega))
            have h3 : sufOf g (spineSlot j₂.castSucc) = g (spineSlot (⟨j₂.1 + jS + 1, by have := j₂.2; omega⟩ : Fin s).castSucc) :=
              congrArg g (Fin.ext (by dsimp [spineSlot]; omega))
            have h4 : sufOf g (spineSlot j₂.succ) = g (spineSlot (⟨j₂.1 + jS + 1, by have := j₂.2; omega⟩ : Fin s).succ) :=
              congrArg g (Fin.ext (by dsimp [spineSlot]; omega))
            rw [h1, h2, h3, h4]; exact hD⟩, fun i _ => ?_⟩
        · dsimp only [sufOf, zNext]; split_ifs with hM
          · rw [← hg2]; congr 1; exact Fin.ext (by dsimp [iOther, spineSlot]; rw [if_pos hM]; dsimp [spineSlot]; omega)
          · rw [← hg1]; congr 1; exact Fin.ext (by dsimp [spineSlot]; rw [hiVal, if_neg hM]; omega)
        · have hA := hgAct ⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
          have hIff : (∃ j ∈ P2, i = midSlot j) ↔ (∃ j ∈ P_L, (⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩ : Fin (2 * s + 1)) = midSlot j) := by
            constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + jS + 1, by have := j.2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
            · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
              exact ⟨⟨j.1 - jS - 1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by convert (Finset.mem_filter.mp hj).2 using 1; exact Fin.ext (by dsimp; omega)⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
          exact isSlotActiveAt_of_iff hIff hA
      have hSufBd := card_walk_pin_simple_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
        hQSlLo hMomMicro hMomBdy m2 zNext hzNextNP P2 ∅ reg2 (fun i _ hNP => by
          refine hLive' ⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp; omega, by dsimp; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
          rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
          exact hNP ⟨⟨j.1 - jS - 1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩, Fin.ext (by dsimp [midSlot]; omega)⟩) (fun _ => zNext)
      simp only [Finset.card_empty, pow_zero, mul_one, div_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] at hSufBd
      have hCardLe : (G1.filter fun g => g ⟨iS.1, by omega⟩ = pr.1 ∧
            g ⟨iOther.1, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot] <;> omega⟩ = pr.2).card ≤
          ((geoWalkFamily hn p.R0 M_dir RB2 hm D₀ m2 zNext reg2).filter fun h =>
            ∀ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), IsSlotActiveAt st P2 i (h i)).card := by
        rw [← Finset.card_image_of_injOn hInjS]; exact Finset.card_le_card hSubS
      exact le_trans (by exact_mod_cast hCardLe) hSufBd
    have hWtPin : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' iS)) =
        slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iS := by unfold slotWtAt; rw [if_neg hiSOpen]
    have hWtOth : (if plOther then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' iOther))) =
        slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iOther := by
      cases hM : isMid
      · simp only [plOther, iOther, hM, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        exact (slotWtAt_midSlot hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨jS, by omega⟩).symm
      · simp only [plOther, iOther, hM, ↓reduceIte, Bool.false_eq_true]
        exact (slotWtAt_spineSlot hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨jS + 1, by omega⟩).symm
    change (Trip.card : ℝ) ≤ C_tri * saveNC * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' iS)) *
        (if plOther then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' iOther))) at hTB
    rw [hWtPin, hWtOth] at hTB
    calc (G1.card : ℝ)
        ≤ (Trip.card : ℝ) * ((C_w ^ m2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 *
            ∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i) := by
          refine le_trans (le_trans hPartT (Finset.sum_le_sum hFibT)) ?_; rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hTB (mul_nonneg (by positivity)
            (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
  -- Assemble product of weights across `[0, jS) + triple jS + [jS+1, s) + bridge [s, m')`!
  have hProdAll :
      (∏ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), slotWtAt hn M_dir RB2 k m_micro D₀ jS P1 reg1 i) *
      (slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iS * slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iOther) *
      (∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i) *
      (∏ t : Fin (2 * L - 1), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨t.1 + 2 * s + 1, by have := t.2; omega⟩) =
      ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
    -- Biject the 4 disjoint slot sets with `segFreeSlots ∅ = {1, ..., 2 m' - 1}`!
    let e1 : Fin (2 * jS + 1) ↪ Fin (2 * m' + 1) :=
      ⟨fun i => ⟨i.1, by have := i.2; omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; exact this)⟩
    let e3 : Fin (2 * m2 + 1) ↪ Fin (2 * m' + 1) :=
      ⟨fun i => ⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    let e4 : Fin (2 * L - 1) ↪ Fin (2 * m' + 1) :=
      ⟨fun t => ⟨t.1 + 2 * s + 1, by have := t.2; omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have he1 : ∀ i, e1 i = ⟨i.1, by have := i.2; omega⟩ := fun _ => rfl
    have he3 : ∀ i, e3 i = ⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩ := fun _ => rfl
    have he4 : ∀ t, e4 t = ⟨t.1 + 2 * s + 1, by have := t.2; omega⟩ := fun _ => rfl
    have he1v : ∀ i, (e1 i).1 = i.1 := fun _ => rfl
    have he3v : ∀ i, (e3 i).1 = i.1 + 2 * jS + 2 := fun _ => rfl
    have he4v : ∀ t, (e4 t).1 = t.1 + 2 * s + 1 := fun _ => rfl
    let A1 : Finset (Fin (2 * m' + 1)) := (walkFreeSlots (∅ : Finset (Fin jS))).map e1
    let A2 : Finset (Fin (2 * m' + 1)) := {iS, iOther}
    let A3 : Finset (Fin (2 * m' + 1)) := (walkFreeSlots (∅ : Finset (Fin m2))).map e3
    let A4 : Finset (Fin (2 * m' + 1)) := Finset.univ.map e4
    have hNeSO : iS ≠ iOther := fun h => by
      have := congrArg Fin.val h
      cases hM : isMid <;> simp [iOther, hM, spineSlot, midSlot] at this <;> [have := hiValF hM; have := hiValT hM] <;> omega
    have hEq1 : ∏ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), slotWtAt hn M_dir RB2 k m_micro D₀ jS P1 reg1 i =
        ∏ i ∈ A1, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
      rw [Finset.prod_map]; refine Finset.prod_congr rfl fun i _ => ?_
      rw [he1]; unfold slotWtAt; dsimp only [reg1]
      have hIff : (∃ j ∈ P1, i = midSlot j) ↔ (∃ j ∈ P', (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
        · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
          exact ⟨⟨j.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
      by_cases hE : ∃ j ∈ P1, i = midSlot j
      · rw [if_pos hE, if_pos (hIff.mp hE)]
      · rw [if_neg hE, if_neg (fun h => hE (hIff.mpr h))]
    have hEq3 : ∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i =
        ∏ i ∈ A3, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
      rw [Finset.prod_map]; refine Finset.prod_congr rfl fun i _ => ?_
      rw [he3]; unfold slotWtAt; dsimp only [reg2]
      have hIff : (∃ j ∈ P2, i = midSlot j) ↔ (∃ j ∈ P', (⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + jS + 1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot]; omega)⟩
        · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
          exact ⟨⟨j.1 - jS - 1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
      by_cases hE : ∃ j ∈ P2, i = midSlot j
      · rw [if_pos hE, if_pos (hIff.mp hE)]
      · rw [if_neg hE, if_neg (fun h => hE (hIff.mpr h))]
    have hEq4 : ∏ t : Fin (2 * L - 1), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨t.1 + 2 * s + 1, by have := t.2; omega⟩ =
        ∏ i ∈ A4, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
      rw [Finset.prod_map]; rfl
    have hD12 : Disjoint A1 A2 := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_map.mp h1 with ⟨a', _, rfl⟩; have ha2 := a'.2; rcases Finset.mem_insert.mp h2 with h | h
      · have := congrArg Fin.val h; rw [he1v] at this; cases hM : isMid <;> [have := hiValF hM; have := hiValT hM] <;> omega
      · have := congrArg Fin.val (Finset.mem_singleton.mp h); rw [he1v] at this; cases hM : isMid <;> simp [iOther, hM, spineSlot, midSlot] at this <;> omega
    have hD123 : Disjoint (A1 ∪ A2) A3 := Finset.disjoint_left.mpr fun x h12 h3 => by
      rcases Finset.mem_map.mp h3 with ⟨c', hc', rfl⟩
      have hc0 : c'.1 ≠ 0 := (Finset.mem_filter.mp hc').2.1
      rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨a', _, hEq⟩; have := congrArg Fin.val hEq; rw [he1v, he3v] at this; have := a'.2; omega
      · rcases Finset.mem_insert.mp h2 with h | h
        · have := congrArg Fin.val h; rw [he3v] at this; cases hM : isMid <;> [have := hiValF hM; have := hiValT hM] <;> omega
        · have := congrArg Fin.val (Finset.mem_singleton.mp h); rw [he3v] at this; cases hM : isMid <;> simp [iOther, hM, spineSlot, midSlot] at this <;> omega
    have hD1234 : Disjoint (A1 ∪ A2 ∪ A3) A4 := Finset.disjoint_left.mpr fun x h123 h4 => by
      rcases Finset.mem_map.mp h4 with ⟨t, _, rfl⟩
      rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rcases Finset.mem_map.mp h1 with ⟨a', _, hEq⟩; have := congrArg Fin.val hEq; rw [he1v, he4v] at this; have := a'.2; omega
        · rcases Finset.mem_insert.mp h2 with h | h
          · have := congrArg Fin.val h; rw [he4v] at this; cases hM : isMid <;> [have := hiValF hM; have := hiValT hM] <;> omega
          · have := congrArg Fin.val (Finset.mem_singleton.mp h); rw [he4v] at this; cases hM : isMid <;> simp [iOther, hM, spineSlot, midSlot] at this <;> omega
      · rcases Finset.mem_map.mp h3 with ⟨c', _, hEq⟩; have := congrArg Fin.val hEq; rw [he3v, he4v] at this; have := c'.2; omega
    have hUnion : A1 ∪ A2 ∪ A3 ∪ A4 = segFreeSlots (∅ : Finset (Fin m')) := by
      ext x; simp only [A1, A2, A3, A4, Finset.mem_union, Finset.mem_map, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_univ, true_and, walkFreeSlots, segFreeSlots,
        Finset.mem_filter, Finset.notMem_empty, false_and, false_implies, not_false_eq_true, implies_true, and_true]
      constructor
      · rintro (((⟨a', ha', hEq⟩ | (hEq | hEq)) | ⟨c', hc', hEq⟩) | ⟨t, hEq⟩)
        · have hx := congrArg Fin.val hEq; rw [he1v] at hx; have := a'.2; exact ⟨by omega, by omega⟩
        · have hx := congrArg Fin.val hEq; exact ⟨by omega, by omega⟩
        · have hx := congrArg Fin.val hEq; dsimp only [iOther] at hx
          split_ifs at hx <;> simp only [spineSlot, midSlot] at hx <;> exact ⟨by omega, by omega⟩
        · have hx := congrArg Fin.val hEq; rw [he3v] at hx; have := c'.2; exact ⟨by omega, by omega⟩
        · have hx := congrArg Fin.val hEq; rw [he4v] at hx; have := t.2; exact ⟨by omega, by omega⟩
      · rintro ⟨hx0, hxL⟩
        by_cases h1 : x.1 < 2 * jS + 1
        · exact Or.inl (Or.inl (Or.inl ⟨⟨x.1, h1⟩, hx0, Fin.ext (by rw [he1v])⟩))
        · by_cases h2 : x.1 ≤ 2 * jS + 2
          · refine Or.inl (Or.inl (Or.inr ?_))
            by_cases hM : isMid = true
            · by_cases hx1 : x.1 = 2 * jS + 1
              · exact Or.inl (Fin.ext (by rw [hiVal, if_pos hM]; exact hx1))
              · exact Or.inr (Fin.ext (by dsimp [iOther]; rw [if_pos hM]; dsimp [spineSlot]; omega))
            · by_cases hx2 : x.1 = 2 * jS + 2
              · exact Or.inl (Fin.ext (by rw [hiVal, if_neg hM]; exact hx2))
              · exact Or.inr (Fin.ext (by dsimp [iOther]; rw [if_neg hM]; dsimp [midSlot]; omega))
          · by_cases h3 : x.1 ≤ 2 * s
            · exact Or.inl (Or.inr ⟨⟨x.1 - (2 * jS + 2), by omega⟩, by dsimp; omega, Fin.ext (by rw [he3v]; dsimp; omega)⟩)
            · exact Or.inr ⟨⟨x.1 - (2 * s + 1), by have := x.2; omega⟩, Fin.ext (by rw [he4v]; dsimp; omega)⟩
    rw [hEq1, ← Finset.prod_pair hNeSO, hEq3, hEq4, ← Finset.prod_union hD12, ← Finset.prod_union hD123,
      ← Finset.prod_union hD1234, hUnion]
  have hFWalkBd : (F_walk.card : ℝ) ≤ (C_tri * C_w ^ (s - 1)) * saveNC * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s *
      ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), slotWtAt hn M_dir RB2 k m_micro D₀ jS P1 reg1 i) *
       (slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iS * slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iOther) *
       (∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i)) := by
    have hStep := le_trans (le_trans hPartP (Finset.sum_le_sum hFibP)) (by rw [Finset.sum_const, nsmul_eq_mul])
    have hM := mul_le_mul_of_nonneg_right hF1Bd
      (show 0 ≤ (C_tri * saveNC * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iS *
          slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iOther) *
          ((C_w ^ m2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 *
            ∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i) from
        mul_nonneg
          (mul_nonneg (mul_nonneg (by positivity) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)))
    have hsEq1 : jS + 1 + m2 = s := by omega
    have hsEq2 : jS + m2 = s - 1 := by omega
    calc (F_walk.card : ℝ) ≤ _ := le_trans hStep hM
      _ = (C_tri * (C_w ^ jS * C_w ^ m2)) * saveNC *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ jS * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2) *
            ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), slotWtAt hn M_dir RB2 k m_micro D₀ jS P1 reg1 i) *
             (slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iS * slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iOther) *
             (∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i)) := by ring
      _ = _ := by
          rw [← pow_add C_w, hsEq2, ← pow_succ, ← pow_add ((n : ℝ) ^ 2 * Real.log (n : ℝ)), hsEq1]
  have hCwPow : C_w ^ (s - 1) ≤ C_w ^ (m' - 1) :=
    pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) (by omega)
  have hStepG := le_trans (le_trans hPartW (Finset.sum_le_sum hFibB)) (by rw [Finset.sum_const, nsmul_eq_mul])
  have hWProdNN : 0 ≤ ∏ t : Fin (2 * L - 1),
      slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨t.1 + 2 * s + 1, by have := t.2; omega⟩ :=
    Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
  have hMul := mul_le_mul_of_nonneg_right hFWalkBd
    (mul_nonneg (show 0 ≤ ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) by positivity) hWProdNN)
  calc (G.card : ℝ) ≤ _ := le_trans hStepG hMul
    _ = (C_tri * C_w ^ (s - 1)) * (saveNC * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0))) *
          ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L) / ((n : ℝ) ^ 2)) *
          ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), slotWtAt hn M_dir RB2 k m_micro D₀ jS P1 reg1 i) *
           (slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iS * slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iOther) *
           (∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i) *
           (∏ t : Fin (2 * L - 1), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨t.1 + 2 * s + 1, by have := t.2; omega⟩)) := by ring
    _ = (C_tri * C_w ^ (s - 1)) * (saveNC * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0))) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
        rw [← pow_add, hsSum, hProdAll]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hCwPow hCtri) (by positivity)) (by positivity))
          (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)

private lemma mem_filter_mpr_any {α : Type*} {s : Finset α} {p : α → Prop}
    (d : DecidablePred p) {a : α} (h : a ∈ s ∧ p a) : a ∈ @Finset.filter α p d s :=
  (@Finset.mem_filter α p d s a).mpr h

private lemma mem_filter_mp_any {α : Type*} {s : Finset α} {p : α → Prop}
    (d : DecidablePred p) {a : α} (h : a ∈ @Finset.filter α p d s) : a ∈ s ∧ p a :=
  (@Finset.mem_filter α p d s a).mp h

private lemma of_decide_eq_false_any {p : Prop} (d : Decidable p) (h : @decide p d = false) : ¬p :=
  @of_decide_eq_false p d h

private lemma of_decide_eq_true_any {p : Prop} (d : Decidable p) (h : @decide p d = true) : p :=
  @of_decide_eq_true p d h

set_option maxHeartbeats 4800000 in
/-- **ZERO-`ConTierBoundAt` BAND-2 COLLINEAR PAIR COUNTING (`card_conBase_band2Pair_le`)**:
    For ALL `M ∈ [p.Maux, p.Mstk]`, ALL 3 tiers, and ANY two distinct free open slots `i₁ < i₂`,
    counts realized `f ∈ conResGeo r` with `bdyLineHeight (f i₁, f i₂) ≤ RB2`, saving **`n^{-0.37 ε₀}`**
    with **ZERO `ConTierBoundAt`**! -/
theorem card_conBase_band2Pair_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin r.pathLen))
    (i₁ i₂ : Fin (2 * r.pathLen + 1)) (h12Lt : i₁.1 < i₂.1)
    (hi₁Free : i₁ ∈ conFreeSlots r ∅) (hi₂Free : i₂ ∈ conFreeSlots r ∅)
    (hi₁Open : ¬ (∃ j ∈ P_old, i₁ = midSlot j)) (hi₂Open : ¬ (∃ j ∈ P_old, i₂ = midSlot j))
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) :
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        bdyLineHeight (f i₁, f i₂) ≤ RB2).card : ℝ) ≤
      (500000 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn C_w
  let p := certScheduleBaseActual
  set L := p.Lblk
  have hL4 : 4 ≤ L := by
    have h4 := p.Lblk_ge_four_div_eps0; rw [certScheduleBaseActual_eps0] at h4
    exact_mod_cast (le_trans (by unfold certEps0; norm_num : (4 : ℝ) ≤ 4 / certEps0) h4)
  have hM60 : 60 ≤ M := le_trans p.Maux_ge_60 hMLo
  have hM4L : 4 * (L + 1) + 6 ≤ M := by
    have hM := p.Maux_ge_Kpin_blocks
    have hK : 4 ≤ p.Kpin := by
      have h12 := p.Kpin_sub_two_ge_twelve_div_eps0; rw [certScheduleBaseActual_eps0] at h12
      have h2N : 2 ≤ p.Kpin - 2 := by exact_mod_cast (le_trans (by unfold certEps0; norm_num : (2 : ℝ) ≤ 12 / certEps0) h12)
      omega
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right (L + 1) hK) 6) (le_trans hM hMLo)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hTau1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := one_le_tauMax_of_pos (by nlinarith)
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  -- Finite set of all nonzero integer vectors `d` with `rInfVec d ≤ RB2` (`card ≤ 9 * RB2^2`)!
  let DirB2 : Finset (ℤ × ℤ) := (Finset.Icc (-(RB2 : ℤ)) (RB2 : ℤ) ×ˢ Finset.Icc (-(RB2 : ℤ)) (RB2 : ℤ)).filter fun d => d ≠ (0, 0)
  have hDirCard : (DirB2.card : ℝ) ≤ 9 * (RB2 : ℝ) ^ 2 := by
    have hSub : DirB2.card ≤ (Finset.Icc (-(RB2 : ℤ)) (RB2 : ℤ) ×ˢ Finset.Icc (-(RB2 : ℤ)) (RB2 : ℤ)).card := Finset.card_filter_le _ _
    rw [Finset.card_product, Int.card_Icc] at hSub
    have h1 : ((2 * RB2 + 1 : ℕ) : ℝ) ≤ 3 * (RB2 : ℝ) := by exact_mod_cast (by omega : 2 * RB2 + 1 ≤ 3 * RB2)
    have hC : (DirB2.card : ℝ) ≤ ((2 * RB2 + 1 : ℕ) : ℝ) * ((2 * RB2 + 1 : ℕ) : ℝ) := by
      have : (DirB2.card : ℤ) ≤ ((RB2 : ℤ) + 1 - -(RB2 : ℤ)) * ((RB2 : ℤ) + 1 - -(RB2 : ℤ)) := by
        have hEq : (((RB2 : ℤ) + 1 - -(RB2 : ℤ)).toNat : ℤ) = (RB2 : ℤ) + 1 - -(RB2 : ℤ) := Int.toNat_of_nonneg (by omega)
        have hCast : (DirB2.card : ℤ) ≤ (((RB2 : ℤ) + 1 - -(RB2 : ℤ)).toNat * ((RB2 : ℤ) + 1 - -(RB2 : ℤ)).toNat : ℕ) :=
          Int.ofNat_le.mpr hSub
        push_cast at hCast; rw [hEq] at hCast; exact hCast
      have hR : (DirB2.card : ℝ) ≤ ((2 * (RB2 : ℝ) + 1) * (2 * (RB2 : ℝ) + 1)) := by
        have := (Int.cast_le (R := ℝ)).mpr this; push_cast at this; linarith
      push_cast; linarith
    nlinarith
  -- Helper: any low-slope `(w₁, d)` triple-pinning bound from `card_triple_anyLine_noncol_le` (for FIXED `w₁, d` with `rInfVec d ≤ RB2`)!
  have hDirLineTrip : ∀ (a w₁ : Fin n × Fin n) (d : ℤ × ℤ), d ≠ (0, 0) → rInfVec d ≤ RB2 →
      ∀ (plOther : Bool) (regPin regOther : Band3RegionRes p.R0 M_dir m_micro D₀),
      (paperRefinedCellIsLive p.R0 (band3RegionResCell regPin) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell regPin)) →
      (plOther = false →
        paperRefinedCellIsLive p.R0 (band3RegionResCell regOther) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell regOther)) →
      ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.1) ∧
          pr.1 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
          (pr.1 ≠ w₁ ∧ det2 d ((pr.1.1.1 : ℤ) - (w₁.1.1 : ℤ), (pr.1.2.1 : ℤ) - (w₁.2.1 : ℤ)) = 0) ∧
          (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
          pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther).card : ℝ)) ≤
        3 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell regPin) *
          (if plOther then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther)) := by
    intro a w₁ d hd0 hdLe plOther regPin regOther hLP hLO
    by_cases hEx : ∃ w₂ : Fin n × Fin n, w₂ ≠ w₁ ∧ det2 d ((w₂.1.1 : ℤ) - (w₁.1.1 : ℤ), (w₂.2.1 : ℤ) - (w₁.2.1 : ℤ)) = 0
    · rcases hEx with ⟨w₂, hw21, hDet2⟩
      have hH12 : bdyLineHeight (w₁, w₂) ≤ RB2 := by
        unfold bdyLineHeight Process.toZ
        have hV12 : ((w₂.1.1 : ℤ) - (w₁.1.1 : ℤ), (w₂.2.1 : ℤ) - (w₁.2.1 : ℤ)) ≠ (0, 0) := fun h => hw21 (by
          have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h; dsimp at hx hy
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        have hEq := primVec_rInf_eq_of_det2_zero hd0 hV12 hDet2
        rw [← hEq]
        exact le_trans (primVec_rInf_le_rInf hd0) hdLe
      have hSubL : ∀ x : Fin n × Fin n, det2 d ((x.1.1 : ℤ) - (w₁.1.1 : ℤ), (x.2.1 : ℤ) - (w₁.2.1 : ℤ)) = 0 →
          x ∈ primLinePts w₁ w₂ := fun x hx => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
        unfold Collinear Process.toZ; unfold det2 at hDet2 hx; dsimp only at hDet2 hx ⊢
        by_cases hd1 : d.1 ≠ 0
        · have : d.1 * (((w₂.1.1 : ℤ) - (w₁.1.1 : ℤ)) * ((x.2.1 : ℤ) - (w₁.2.1 : ℤ)) -
              ((w₂.2.1 : ℤ) - (w₁.2.1 : ℤ)) * ((x.1.1 : ℤ) - (w₁.1.1 : ℤ))) = 0 := by
            linear_combination ((w₂.1.1 : ℤ) - (w₁.1.1 : ℤ)) * hx - ((x.1.1 : ℤ) - (w₁.1.1 : ℤ)) * hDet2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd1)
        · push Not at hd1
          have hd2 : d.2 ≠ 0 := fun h => hd0 (Prod.ext hd1 h)
          have : d.2 * (((w₂.1.1 : ℤ) - (w₁.1.1 : ℤ)) * ((x.2.1 : ℤ) - (w₁.2.1 : ℤ)) -
              ((w₂.2.1 : ℤ) - (w₁.2.1 : ℤ)) * ((x.1.1 : ℤ) - (w₁.1.1 : ℤ))) = 0 := by
            linear_combination ((w₂.2.1 : ℤ) - (w₁.2.1 : ℤ)) * hx - ((x.2.1 : ℤ) - (w₁.2.1 : ℤ)) * hDet2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd2)
      by_cases hColA : Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ a)
      · have hEmp : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
            Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
            RB2 < bdyLineHeight (a, pr.1) ∧
            pr.1 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
            (pr.1 ≠ w₁ ∧ det2 d ((pr.1.1.1 : ℤ) - (w₁.1.1 : ℤ), (pr.1.2.1 : ℤ) - (w₁.2.1 : ℤ)) = 0) ∧
            (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
            pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro pr hpr
          rcases (Finset.mem_filter.mp hpr).2 with ⟨h1a, _, _, _, hGt, _, ⟨_, hDet1⟩, _, _⟩
          have haOn : a ∈ primLinePts w₁ w₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hColA⟩
          have h1On : pr.1 ∈ primLinePts w₁ w₂ := hSubL pr.1 hDet1
          have hEq := bdyLineHeight_eq_of_two_on_primLinePts hw21.symm h1a.symm haOn h1On
          omega
        rw [hEmp, Finset.card_empty, Nat.cast_zero]; have hQ1 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell regPin) := (Real.exp_pos _).le; have hQ2 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther) := (Real.exp_pos _).le; split_ifs <;> positivity
      · have hSubT : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
            Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
            RB2 < bdyLineHeight (a, pr.1) ∧
            pr.1 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
            (pr.1 ≠ w₁ ∧ det2 d ((pr.1.1.1 : ℤ) - (w₁.1.1 : ℤ), (pr.1.2.1 : ℤ) - (w₁.2.1 : ℤ)) = 0) ∧
            (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
            pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther) ⊆
          (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
            Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
            RB2 < bdyLineHeight (a, pr.1) ∧
            pr.1 ∈ st.openSet ∩ primLinePts w₁ w₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
            (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
            pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther := by
          intro pr hpr; rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, hIn, ⟨_, hDet1⟩, h7, h8⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5,
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hIn).1, hSubL pr.1 hDet1⟩, (Finset.mem_inter.mp hIn).2⟩, h7, h8⟩
        exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubT))
          (card_triple_anyLine_noncol_le (by omega) hRB2 hm hPreExt hQSlLo a w₁ w₂ hw21.symm hColA plOther regPin regOther hLP hLO)
    · have hEmp : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.1) ∧
          pr.1 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
          (pr.1 ≠ w₁ ∧ det2 d ((pr.1.1.1 : ℤ) - (w₁.1.1 : ℤ), (pr.1.2.1 : ℤ) - (w₁.2.1 : ℤ)) = 0) ∧
          (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
          pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro pr hpr
        exact hEx ⟨pr.1, (Finset.mem_filter.mp hpr).2.2.2.2.2.2.2.1⟩
      rw [hEmp, Finset.card_empty, Nat.cast_zero]; have hQ1 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell regPin) := (Real.exp_pos _).le; have hQ2 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther) := (Real.exp_pos _).le; split_ifs <;> positivity
  -- Helper: fixed-endpoint segment Band-2 pair bound for ANY `m' ∈ [Maux - 2, Mstk]` and ANY `iA < iB` with `0 < iA` or `iB < 2 m'`!
  have hSegB2Pair : ∀ (m' : ℕ) (hm'Lo : 4 * (L + 1) ≤ m') (hm'Hi : m' ≤ p.Mstk)
      (a b : Fin n × Fin n) (ha : a ∉ st.placed) (hb : b ∉ st.placed)
      (P' : Finset (Fin m'))
      (reg' : Fin (2 * m' + 1) → Band3RegionRes p.R0 M_dir m_micro D₀)
      (iA iB : Fin (2 * m' + 1)) (hAB : iA.1 < iB.1) (hNotBothEnd : ¬ (iA.1 = 0 ∧ iB.1 = 2 * m'))
      (hiAOpen : iA.1 ≠ 0 → ¬ (∃ j ∈ P', iA = midSlot j))
      (hiBOpen : iB.1 ≠ 2 * m' → ¬ (∃ j ∈ P', iB = midSlot j))
      (hLive' : ∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), ¬ (∃ j ∈ P', i = midSlot j) →
        paperRefinedCellIsLive p.R0 (band3RegionResCell (reg' i)) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg' i))),
      (((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
          (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
          bdyLineHeight (f iA, f iB) ≤ RB2).card : ℝ) ≤
        (27 * (RB2 : ℝ) ^ 2 * C_w ^ (m' - 1)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
    -- Helper when `iB < 2 m'` and `iA < 2 * jB` (guaranteed unless `iA, iB` share a triple, which is empty!)
    -- AND `jB + L < m'` (left case)!
    have hLeftPair : ∀ (m' : ℕ) (hm'Lo : 4 * (L + 1) ≤ m') (hm'Hi : m' ≤ p.Mstk)
        (a b : Fin n × Fin n) (ha : a ∉ st.placed) (hb : b ∉ st.placed)
        (P' : Finset (Fin m'))
        (reg' : Fin (2 * m' + 1) → Band3RegionRes p.R0 M_dir m_micro D₀)
        (iA iB : Fin (2 * m' + 1)) (hAB : iA.1 < iB.1) (hiBL : iB.1 ≠ 2 * m')
        (hiBLeft : (iB.1 - 1) / 2 + L < m')
        (hiBOpen : ¬ (∃ j ∈ P', iB = midSlot j))
        (hLive' : ∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), ¬ (∃ j ∈ P', i = midSlot j) →
          paperRefinedCellIsLive p.R0 (band3RegionResCell (reg' i)) ∧
          k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg' i))),
        (((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
            (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
            bdyLineHeight (f iA, f iB) ≤ RB2).card : ℝ) ≤
          (27 * (RB2 : ℝ) ^ 2 * C_w ^ (m' - 1)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
      intro m' hm'Lo hm'Hi a b ha hb P' reg' iA iB hAB hiBL hiBLeft hiBOpen hLive'
      set jB := (iB.1 - 1) / 2
      have hiB0 : iB.1 ≠ 0 := by omega
      -- If `2 * jB ≤ iA.1`, then `iA, iB` lie in the SAME triple `jB`, where `bdyLineHeight > RB2` → EMPTY!
      by_cases hSameTrip : 2 * jB ≤ iA.1
      · have hEmp : ((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
            (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
            bdyLineHeight (f iA, f iB) ≤ RB2) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfG, _, hLow⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, _, _, hTrip, _⟩
          have hT := hTrip ⟨jB, by omega⟩
          -- All 3 vertices of triple `jB` (`2*jB`, `2*jB+1`, `2*jB+2`) lie on the line of height `> RB2`!
          have hOn : ∀ t : Fin (2 * m' + 1), 2 * jB ≤ t.1 → t.1 ≤ 2 * jB + 2 →
              f t ∈ primLinePts (f (spineSlot (⟨jB, by omega⟩ : Fin m').castSucc)) (f (spineSlot (⟨jB, by omega⟩ : Fin m').succ)) := by
            intro t ht1 ht2
            rcases (by omega : t.1 = 2 * jB ∨ t.1 = 2 * jB + 1 ∨ t.1 = 2 * jB + 2) with h0 | h1 | h2
            · have : t = spineSlot (⟨jB, by omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [spineSlot]; exact h0)
              rw [this]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold Collinear; ring⟩
            · have : t = midSlot ⟨jB, by omega⟩ := Fin.ext (by dsimp [midSlot]; exact h1)
              rw [this]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (collinear_symm_123 hT.1).2.1⟩
            · have : t = spineSlot (⟨jB, by omega⟩ : Fin m').succ := Fin.ext (by dsimp [spineSlot]; exact h2)
              rw [this]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold Collinear; ring⟩
          have hSpNe : f (spineSlot (⟨jB, by omega⟩ : Fin m').castSucc) ≠ f (spineSlot (⟨jB, by omega⟩ : Fin m').succ) :=
            fun h => by have := congrArg Fin.val (hInj h); dsimp [spineSlot] at this; omega
          have hABNe : f iA ≠ f iB := fun h => by have := congrArg Fin.val (hInj h); omega
          have hEq := bdyLineHeight_eq_of_two_on_primLinePts hSpNe hABNe
            (hOn iA hSameTrip (by omega)) (hOn iB (by omega) (by omega))
          omega
        rw [hEmp, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
      · -- `iA.1 < 2 * jB`: `f iA` is fixed by the prefix `[0, jB]`! Sum over `d ∈ DirB2` + `card_geoSeg_left_tripPred_le`!
        have hiALt : iA.1 < 2 * jB + 1 := by omega
        set F := (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
          (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
          bdyLineHeight (f iA, f iB) ≤ RB2
        have hSubDir : F ⊆ DirB2.biUnion fun d =>
            (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
              (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
              (f iB ≠ f iA ∧ det2 d (((f iB).1.1 : ℤ) - ((f iA).1.1 : ℤ), ((f iB).2.1 : ℤ) - ((f iA).2.1 : ℤ)) = 0) := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hLow⟩
          have hInj := (Finset.mem_filter.mp hfG).2.1
          have hNe : f iB ≠ f iA := fun h => by have := congrArg Fin.val (hInj h); omega
          set v := (((f iB).1.1 : ℤ) - ((f iA).1.1 : ℤ), ((f iB).2.1 : ℤ) - ((f iA).2.1 : ℤ))
          have hvNe : v ≠ (0, 0) := fun h => hNe (by
            have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h; dsimp [v] at hx hy
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
          set d := primVec v
          have hdNe : d ≠ (0, 0) := primVec_ne_zero hvNe
          have hdRInf : rInfVec d ≤ RB2 := hLow
          have hdMem : d ∈ DirB2 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, hdNe⟩
            · unfold rInfVec at hdRInf; have h1 : d.1.natAbs ≤ RB2 := le_trans (le_max_left _ _) hdRInf
              exact ⟨by omega, by omega⟩
            · unfold rInfVec at hdRInf; have h2 : d.2.natAbs ≤ RB2 := le_trans (le_max_right _ _) hdRInf
              exact ⟨by omega, by omega⟩
          have hDet0 : det2 d v = 0 := primVec_det2_self v
          exact Finset.mem_biUnion.mpr ⟨d, hdMem, Finset.mem_filter.mpr ⟨hfG, hfAct, hNe, hDet0⟩⟩
        have hPerD : ∀ d ∈ DirB2,
            (((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
                (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
                (f iB ≠ f iA ∧ det2 d (((f iB).1.1 : ℤ) - ((f iA).1.1 : ℤ), ((f iB).2.1 : ℤ) - ((f iA).2.1 : ℤ)) = 0)).card : ℝ) ≤
            (3 * C_w ^ (m' - 1)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
              ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := fun d hd => by
          have hdNe : d ≠ (0, 0) := (Finset.mem_filter.mp hd).2
          have hdLe : rInfVec d ≤ RB2 := by
            rcases Finset.mem_product.mp (Finset.mem_filter.mp hd).1 with ⟨h1, h2⟩
            rcases Finset.mem_Icc.mp h1 with ⟨a1, a2⟩; rcases Finset.mem_Icc.mp h2 with ⟨b1, b2⟩
            unfold rInfVec; exact max_le (by omega) (by omega)
          have hMain := card_geoSeg_left_tripPred_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hm'Hi hCstk1
            (by norm_num : (0 : ℝ) ≤ 3) (Real.rpow_nonneg hnPos.le (-(955 / 1000 : ℝ) * certEps0)) hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy
            ha hb P' reg' iB hiB0 hiBL hiBLeft hiBOpen hLive'
            (fun g x => x ≠ g ⟨iA.1, hiALt⟩ ∧ det2 d ((x.1.1 : ℤ) - ((g ⟨iA.1, hiALt⟩).1.1 : ℤ), (x.2.1 : ℤ) - ((g ⟨iA.1, hiALt⟩).2.1 : ℤ)) = 0)
            (fun g _ _ _ => by
              have hLP : paperRefinedCellIsLive p.R0 (band3RegionResCell (reg' iB)) ∧
                  k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg' iB)) :=
                hLive' iB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiB0, hiBL, fun _ h => (Finset.notMem_empty _ h).elim⟩) hiBOpen
              have hLO : (if decide (iB.1 % 2 = 1) then false else decide ((⟨jB, by omega⟩ : Fin m') ∈ P')) = false →
                  paperRefinedCellIsLive p.R0 (band3RegionResCell (reg' (if decide (iB.1 % 2 = 1) then spineSlot ⟨jB + 1, by omega⟩ else midSlot ⟨jB, by omega⟩))) ∧
                  k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg' (if decide (iB.1 % 2 = 1) then spineSlot ⟨jB + 1, by omega⟩ else midSlot ⟨jB, by omega⟩))) := by
                intro hF; split_ifs with hM
                · exact hLive' (spineSlot ⟨jB + 1, by omega⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot], by simp [spineSlot]; omega,
                    fun _ h => (Finset.notMem_empty _ h).elim⟩) (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
                · rw [if_neg hM] at hF; have hNP : (⟨jB, by omega⟩ : Fin m') ∉ P' := of_decide_eq_false hF
                  exact hLive' (midSlot ⟨jB, by omega⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], by simp [midSlot]; omega,
                    fun _ h => (Finset.notMem_empty _ h).elim⟩) (by rintro ⟨j, hj, hEq⟩; apply hNP; convert hj using 1; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this; dsimp; omega))
              have hDir := hDirLineTrip (g (spineSlot (Fin.last jB))) (g ⟨iA.1, hiALt⟩) d hdNe hdLe
                (if decide (iB.1 % 2 = 1) then false else decide ((⟨jB, by omega⟩ : Fin m') ∈ P'))
                (reg' iB) (reg' (if decide (iB.1 % 2 = 1) then spineSlot ⟨jB + 1, by omega⟩ else midSlot ⟨jB, by omega⟩)) hLP hLO
              refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hDir
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpr ⊢; exact hpr)
          have hExpEq : (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) =
              (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) := by
            rw [← Real.rpow_add hnPos]; congr 1; ring
          dsimp only at hMain; rw [hExpEq] at hMain
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => ?_)) hMain
          simp only [Finset.mem_filter] at hf ⊢; simpa only [Fin.eta] using hf
        have hCardF : (F.card : ℝ) ≤ (DirB2.card : ℝ) * ((3 * C_w ^ (m' - 1)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i) := by
          have h1 : (F.card : ℝ) ≤ ∑ d ∈ DirB2,
              (((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
                (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
                (f iB ≠ f iA ∧ det2 d (((f iB).1.1 : ℤ) - ((f iA).1.1 : ℤ), ((f iB).2.1 : ℤ) - ((f iA).2.1 : ℤ)) = 0)).card : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card hSubDir) Finset.card_biUnion_le
          exact le_trans (le_trans h1 (Finset.sum_le_sum hPerD)) (by rw [Finset.sum_const, nsmul_eq_mul])
        have hWNN : 0 ≤ ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i :=
          Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
        have hM := mul_le_mul_of_nonneg_right hDirCard (mul_nonneg
          (show 0 ≤ (3 * C_w ^ (m' - 1)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) by positivity)
          hWNN)
        linarith
    -- Now handle ALL positions `(iA, iB)` on `[0, 2 m']` (not both endpoints):
    intro m' hm'Lo hm'Hi a b ha hb P' reg' iA iB hAB hNotBoth hiAOpen hiBOpen hLive'
    by_cases hLeft : iB.1 ≠ 2 * m' ∧ (iB.1 - 1) / 2 + L < m'
    · exact hLeftPair m' hm'Lo hm'Hi a b ha hb P' reg' iA iB hAB hLeft.1 hLeft.2 (hiBOpen hLeft.1) hLive'
    · -- Either `iB = 2 m'` OR `(iB - 1)/2 ≥ m' - L`!
      -- Check if REVERSAL puts `iA_rev = 2 m' - iB` and `iB_rev = 2 m' - iA` into `hLeftPair`!
      by_cases hRight : iA.1 ≠ 0 ∧ (2 * m' - iA.1 - 1) / 2 + L < m'
      · -- Reverse `f ↦ revF f := fun i => f (2 m' - i)` and apply `hLeftPair`!
        let revIdx : Fin (2 * m' + 1) → Fin (2 * m' + 1) := fun i => ⟨2 * m' - i.1, by have := i.2; omega⟩
        let P_rev : Finset (Fin m') := Finset.univ.filter fun j => (⟨m' - 1 - j.1, by have := j.2; omega⟩ : Fin m') ∈ P'
        let reg_rev : Fin (2 * m' + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg' (revIdx i)
        let iA' : Fin (2 * m' + 1) := revIdx iB
        let iB' : Fin (2 * m' + 1) := revIdx iA
        have hInjR : Function.Injective (fun (f : Fin (2 * m' + 1) → Fin n × Fin n) => fun i => f (revIdx i)) := by
          intro f₁ f₂ hEq; funext i
          have := congrFun hEq (revIdx i); dsimp only at this
          have hInv : revIdx (revIdx i) = i := Fin.ext (by dsimp [revIdx]; have := i.2; omega)
          rwa [hInv] at this
        have hSubR : ((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
              (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
              bdyLineHeight (f iA, f iB) ≤ RB2).image (fun f i => f (revIdx i)) ⊆
            (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' b a reg_rev).filter fun g =>
              (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P_rev i (g i)) ∧
              bdyLineHeight (g iA', g iB') ≤ RB2 := by
          intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
          rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hLow⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hf0, hfEnd, hReg, hTrip, hDist⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun x₁ x₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [revIdx] at this; have := x₁.2; have := x₂.2; omega),
            by dsimp only; rw [show revIdx (spineSlot (0 : Fin (m' + 1))) = spineSlot (Fin.last m') from Fin.ext (by dsimp [revIdx, spineSlot])]; exact hfEnd,
            by dsimp only; rw [show revIdx (spineSlot (Fin.last m')) = spineSlot (0 : Fin (m' + 1)) from Fin.ext (by dsimp [revIdx, spineSlot]; omega)]; exact hf0,
            fun i hi0 hiL => hReg (revIdx i) (by dsimp [revIdx]; have := i.2; omega) (by dsimp [revIdx]; have := i.2; omega),
            fun j => by
              have hT := hTrip ⟨m' - 1 - j.1, by have := j.2; omega⟩
              have h1 : revIdx (spineSlot j.castSucc) = spineSlot (⟨m' - 1 - j.1, by have := j.2; omega⟩ : Fin m').succ :=
                Fin.ext (by dsimp [revIdx, spineSlot]; have := j.2; omega)
              have h2 : revIdx (midSlot j) = midSlot ⟨m' - 1 - j.1, by have := j.2; omega⟩ :=
                Fin.ext (by dsimp [revIdx, midSlot]; have := j.2; omega)
              have h3 : revIdx (spineSlot j.succ) = spineSlot (⟨m' - 1 - j.1, by have := j.2; omega⟩ : Fin m').castSucc :=
                Fin.ext (by dsimp [revIdx, spineSlot]; have := j.2; omega)
              dsimp only; rw [h1, h2, h3]; refine ⟨(collinear_symm_123 hT.1).2.2.1, ?_⟩
              rw [bdyLineHeight_symm]; exact hT.2,
            fun j₁ j₂ hne => by
              have hD := hDist ⟨m' - 1 - j₁.1, by have := j₁.2; omega⟩ ⟨m' - 1 - j₂.1, by have := j₂.2; omega⟩
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := j₁.2; have := j₂.2; omega)))
              have h1 : revIdx (spineSlot j₁.castSucc) = spineSlot (⟨m' - 1 - j₁.1, by have := j₁.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [revIdx, spineSlot]; have := j₁.2; omega)
              have h2 : revIdx (spineSlot j₁.succ) = spineSlot (⟨m' - 1 - j₁.1, by have := j₁.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [revIdx, spineSlot]; have := j₁.2; omega)
              have h3 : revIdx (spineSlot j₂.castSucc) = spineSlot (⟨m' - 1 - j₂.1, by have := j₂.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [revIdx, spineSlot]; have := j₂.2; omega)
              have h4 : revIdx (spineSlot j₂.succ) = spineSlot (⟨m' - 1 - j₂.1, by have := j₂.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [revIdx, spineSlot]; have := j₂.2; omega)
              dsimp only; rw [h1, h2, h3, h4]
              rcases hD with hN | hN
              · exact Or.inr fun hc => hN (collinear_symm_123 hc).1
              · exact Or.inl fun hc => hN (collinear_symm_123 hc).1⟩,
            fun i hi => by
              have hA := hfAct (revIdx i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by dsimp [revIdx]; have := (Finset.mem_filter.mp hi).2.2.1; have := i.2; omega,
                by dsimp [revIdx]; have := (Finset.mem_filter.mp hi).2.1; have := i.2; omega,
                fun _ h => (Finset.notMem_empty _ h).elim⟩)
              have hIff : (∃ j ∈ P_rev, i = midSlot j) ↔ (∃ j ∈ P', revIdx i = midSlot j) := by
                constructor
                · rintro ⟨j, hj, rfl⟩; exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
                    Fin.ext (by dsimp [revIdx, midSlot]; have := j.2; omega)⟩
                · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at this
                  exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by convert hj using 1; exact Fin.ext (by dsimp; have := j.2; omega)⟩,
                    Fin.ext (by dsimp [midSlot]; have := i.2; have := j.2; omega)⟩
              exact isSlotActiveAt_of_iff hIff hA,
            by have hI1 : revIdx iA' = iB := Fin.ext (by dsimp [iA', revIdx]; have := iB.2; omega)
               have hI2 : revIdx iB' = iA := Fin.ext (by dsimp [iB', revIdx]; have := iA.2; omega)
               dsimp only; rw [hI1, hI2, bdyLineHeight_symm]; exact hLow⟩
        have hLP := hLeftPair m' hm'Lo hm'Hi b a hb ha P_rev reg_rev iA' iB'
          (by dsimp [iA', iB', revIdx]; have := iA.2; have := iB.2; omega)
          (by dsimp [iB', revIdx]; omega) hRight.2
          (by rintro ⟨j, hj, hEq⟩; apply hiAOpen hRight.1
              have := congrArg Fin.val hEq; dsimp [iB', revIdx, midSlot] at this
              exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
                Fin.ext (by dsimp [midSlot]; have := iA.2; have := j.2; omega)⟩)
          (fun i hi hNP => by
            refine hLive' (revIdx i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp [revIdx]; have := (Finset.mem_filter.mp hi).2.2.1; have := i.2; omega,
              by dsimp [revIdx]; have := (Finset.mem_filter.mp hi).2.1; have := i.2; omega,
              fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
            rintro ⟨j, hj, hEq⟩; apply hNP
            have := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at this
            exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by convert hj using 1; exact Fin.ext (by dsimp; have := j.2; omega)⟩,
              Fin.ext (by dsimp [midSlot]; have := i.2; have := j.2; omega)⟩)
        have hProdRev : ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P_rev reg_rev i =
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
          refine Finset.prod_bij (fun i _ => revIdx i)
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp [revIdx]; have := (Finset.mem_filter.mp hi).2.2.1; have := i.2; omega,
              by dsimp [revIdx]; have := (Finset.mem_filter.mp hi).2.1; have := i.2; omega,
              fun _ h => (Finset.notMem_empty _ h).elim⟩)
            (fun i₁ _ i₂ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp [revIdx] at this; have := i₁.2; have := i₂.2; omega))
            (fun j hj => ⟨revIdx j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp [revIdx]; have := (Finset.mem_filter.mp hj).2.2.1; have := j.2; omega,
              by dsimp [revIdx]; have := (Finset.mem_filter.mp hj).2.1; have := j.2; omega,
              fun _ h => (Finset.notMem_empty _ h).elim⟩, Fin.ext (by dsimp [revIdx]; have := j.2; omega)⟩)
            (fun i _ => by
              unfold slotWtAt; dsimp only [reg_rev]; refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
              constructor
              · rintro ⟨j, hj, rfl⟩; exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
                  Fin.ext (by dsimp [revIdx, midSlot]; have := j.2; omega)⟩
              · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [revIdx, midSlot] at this
                exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by convert hj using 1; exact Fin.ext (by dsimp; have := j.2; omega)⟩,
                  Fin.ext (by dsimp [midSlot]; have := i.2; have := j.2; omega)⟩)
        rw [hProdRev] at hLP
        have hCL := (Finset.card_image_of_injective _ hInjR).symm.trans_le (Finset.card_le_card hSubR)
        exact le_trans (by exact_mod_cast hCL) hLP
      · -- Case III: `iA ≤ 2 * L` AND `2 * (m' - L) < iB` (well-separated across `[L, m' - L)`!):
        -- Note: since `¬ (iA = 0 ∧ iB = 2 m')`, either `iB < 2 m'` OR `0 < iA`!
        -- Wait: if `iB = 2 m'` then `iA > 0` AND since `¬ hRight`, `(2 m' - iA - 1) / 2 + L ≥ m'`, so `iA ≤ 2 L`!
        -- In that case `f iB = b` is FIXED! Apply `card_geoSeg_left_tripPred_le` directly on `iA` (since `iA ≤ 2 L ⇒ (iA - 1)/2 + L < m'`)!
        -- And if `iB < 2 m'`: split at `s₁ = L`, grow walk `[0, L)` fixing `f iA` (`iA ≤ 2 L`), then apply `card_geoSeg_left_tripPred_le` on the REVERSED `[L, m')` (length `m' - L ≥ 3 L + 4`) for `iB`!
        by_cases hiBEnd : iB.1 = 2 * m'
        · -- `f iB = b` is FIXED! `0 < iA < 2 m'` and `(iA - 1)/2 + L < m'`!
          have hiA0 : iA.1 ≠ 0 := fun h0 => hNotBoth ⟨h0, hiBEnd⟩
          have hiAL : iA.1 ≠ 2 * m' := by omega
          have hiALeft : (iA.1 - 1) / 2 + L < m' := by
            have hNotR : ¬ ((2 * m' - iA.1 - 1) / 2 + L < m') := fun h => hRight ⟨hiA0, h⟩
            omega
          set F := (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
            (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
            bdyLineHeight (f iA, f iB) ≤ RB2
          have hSubDir : F ⊆ DirB2.biUnion fun d =>
              (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
                (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
                (f iA ≠ b ∧ det2 d (((f iA).1.1 : ℤ) - (b.1.1 : ℤ), ((f iA).2.1 : ℤ) - (b.2.1 : ℤ)) = 0) := by
            intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hLow⟩
            rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hfEnd, _, _, _⟩
            have hfb : f iB = b := by convert hfEnd using 2; exact Fin.ext (by simp [spineSlot, hiBEnd])
            rw [hfb] at hLow
            have hNe : f iA ≠ b := fun h => by
              have := congrArg Fin.val (hInj (h.trans hfb.symm)); omega
            set v := (((f iA).1.1 : ℤ) - (b.1.1 : ℤ), ((f iA).2.1 : ℤ) - (b.2.1 : ℤ))
            have hvNe : v ≠ (0, 0) := fun h => hNe (by
              have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h; dsimp [v] at hx hy
              exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
            set d := primVec v
            have hdRInf : rInfVec d ≤ RB2 := by rw [bdyLineHeight_symm] at hLow; exact hLow
            have hdMem : d ∈ DirB2 := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by unfold rInfVec at hdRInf; have := le_trans (le_max_left _ _) hdRInf; omega),
              Finset.mem_Icc.mpr (by unfold rInfVec at hdRInf; have := le_trans (le_max_right _ _) hdRInf; omega)⟩, primVec_ne_zero hvNe⟩
            exact Finset.mem_biUnion.mpr ⟨d, hdMem, Finset.mem_filter.mpr ⟨hfG, hfAct, hNe, primVec_det2_self v⟩⟩
          have hPerD : ∀ d ∈ DirB2,
              (((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
                  (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
                  (f iA ≠ b ∧ det2 d (((f iA).1.1 : ℤ) - (b.1.1 : ℤ), ((f iA).2.1 : ℤ) - (b.2.1 : ℤ)) = 0)).card : ℝ) ≤
              (3 * C_w ^ (m' - 1)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
                (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
                ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := fun d hd => by
            have hdNe : d ≠ (0, 0) := (Finset.mem_filter.mp hd).2
            have hdLe : rInfVec d ≤ RB2 := by
              rcases Finset.mem_product.mp (Finset.mem_filter.mp hd).1 with ⟨h1, h2⟩
              rcases Finset.mem_Icc.mp h1 with ⟨a1, a2⟩; rcases Finset.mem_Icc.mp h2 with ⟨b1, b2⟩
              unfold rInfVec; exact max_le (by omega) (by omega)
            have hMain := card_geoSeg_left_tripPred_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hm'Hi hCstk1
              (by norm_num : (0 : ℝ) ≤ 3) (Real.rpow_nonneg hnPos.le (-(955 / 1000 : ℝ) * certEps0)) hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy
              ha hb P' reg' iA hiA0 hiAL hiALeft (hiAOpen hiA0) hLive'
              (fun _ x => x ≠ b ∧ det2 d ((x.1.1 : ℤ) - (b.1.1 : ℤ), (x.2.1 : ℤ) - (b.2.1 : ℤ)) = 0)
              (fun g _ _ _ => by
                let jA := (iA.1 - 1) / 2
                have hLP := hLive' iA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiA0, hiAL, fun _ h => (Finset.notMem_empty _ h).elim⟩) (hiAOpen hiA0)
                have hLO : (if decide (iA.1 % 2 = 1) then false else decide ((⟨jA, by omega⟩ : Fin m') ∈ P')) = false →
                    paperRefinedCellIsLive p.R0 (band3RegionResCell (reg' (if decide (iA.1 % 2 = 1) then spineSlot ⟨jA + 1, by omega⟩ else midSlot ⟨jA, by omega⟩))) ∧
                    k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg' (if decide (iA.1 % 2 = 1) then spineSlot ⟨jA + 1, by omega⟩ else midSlot ⟨jA, by omega⟩))) := by
                  intro hF; split_ifs with hM
                  · exact hLive' (spineSlot ⟨jA + 1, by omega⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot], by simp [spineSlot]; omega,
                      fun _ h => (Finset.notMem_empty _ h).elim⟩) (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
                  · rw [if_neg hM] at hF; have hNP : (⟨jA, by omega⟩ : Fin m') ∉ P' := of_decide_eq_false hF
                    exact hLive' (midSlot ⟨jA, by omega⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], by simp [midSlot]; omega,
                      fun _ h => (Finset.notMem_empty _ h).elim⟩) (by rintro ⟨j, hj, hEq⟩; apply hNP; convert hj using 1; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this; dsimp; omega))
                have hDir := hDirLineTrip (g (spineSlot (Fin.last jA))) b d hdNe hdLe
                  (if decide (iA.1 % 2 = 1) then false else decide ((⟨jA, by omega⟩ : Fin m') ∈ P'))
                  (reg' iA) (reg' (if decide (iA.1 % 2 = 1) then spineSlot ⟨jA + 1, by omega⟩ else midSlot ⟨jA, by omega⟩)) hLP hLO
                refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hDir
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpr ⊢; exact hpr)
            have hExpEq : (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) =
                (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
            dsimp only at hMain; rw [hExpEq] at hMain
            refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => ?_)) hMain
            simp only [Finset.mem_filter] at hf ⊢; exact hf
          have h1 : (F.card : ℝ) ≤ (DirB2.card : ℝ) *
              ((3 * C_w ^ (m' - 1)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
                (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
                ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i) := by
            have hU : (F.card : ℝ) ≤ ∑ d ∈ DirB2,
                (((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
                  (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
                  (f iA ≠ b ∧ det2 d (((f iA).1.1 : ℤ) - (b.1.1 : ℤ), ((f iA).2.1 : ℤ) - (b.2.1 : ℤ)) = 0)).card : ℝ) := by
              exact_mod_cast le_trans (Finset.card_le_card hSubDir) Finset.card_biUnion_le
            exact le_trans (le_trans hU (Finset.sum_le_sum hPerD)) (by rw [Finset.sum_const, nsmul_eq_mul])
          have hWNN : 0 ≤ ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i :=
            Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
          have hM := mul_le_mul_of_nonneg_right hDirCard (mul_nonneg
            (show 0 ≤ (3 * C_w ^ (m' - 1)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) by positivity)
            hWNN)
          linarith
        · -- `iB < 2 m'` AND `iA ≤ 2 * L` AND `2 * (m' - L) < iB`! Split at `s₁ = L`!
          have hiALe : iA.1 ≤ 2 * L := by
            by_cases h0 : iA.1 = 0; · omega
            · have : ¬ ((2 * m' - iA.1 - 1) / 2 + L < m') := fun h => hRight ⟨h0, h⟩
              omega
          have hiBGe : 2 * (m' - L) < iB.1 := by
            have : ¬ ((iB.1 - 1) / 2 + L < m') := fun h => hLeft ⟨hiBEnd, h⟩
            omega
          let P_L : Finset (Fin L) := Finset.univ.filter fun j => (⟨j.1, by have := j.2; omega⟩ : Fin m') ∈ P'
          let reg_L : Fin (2 * L + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg' ⟨i.1, by have := i.2; omega⟩
          let mR := m' - L
          let P_R : Finset (Fin mR) := Finset.univ.filter fun j => (⟨j.1 + L, by have := j.2; omega⟩ : Fin m') ∈ P'
          let reg_R : Fin (2 * mR + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg' ⟨i.1 + 2 * L, by have := i.2; omega⟩
          set F := (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
            (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
            bdyLineHeight (f iA, f iB) ≤ RB2
          let F_L := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ L a reg_L).filter fun g =>
            ∀ i ∈ walkFreeSlots (∅ : Finset (Fin L)), IsSlotActiveAt st P_L i (g i)
          let prefL : (Fin (2 * m' + 1) → Fin n × Fin n) → (Fin (2 * L + 1) → Fin n × Fin n) :=
            fun f i => f ⟨i.1, by have := i.2; omega⟩
          have hFLBd : (F_L.card : ℝ) ≤ (C_w ^ L) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L *
              ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 k m_micro D₀ L P_L reg_L i := by
            have hS := card_walk_pin_simple_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
              hQSlLo hMomMicro hMomBdy L a ha P_L ∅ reg_L (fun i hi hNP => by
                refine hLive' ⟨i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp hi).2.1, by dsimp; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
                rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
                exact hNP ⟨⟨j.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by dsimp [midSlot]; omega)⟩) (fun _ => a)
            simpa only [Finset.card_empty, pow_zero, mul_one, div_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] using hS
          have hPartL : (F.card : ℝ) ≤ ∑ g ∈ F_L, ((F.filter fun f => prefL f = g).card : ℝ) := by
            have hSub : F ⊆ F_L.biUnion fun g => F.filter fun f => prefL f = g := by
              intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
              rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hf0, _, hReg, hTrip, hDist⟩
              refine Finset.mem_biUnion.mpr ⟨prefL f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun x₁ x₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp at this; omega),
                by dsimp only [prefL]; convert hf0 using 2; exact Fin.ext rfl,
                fun i hi0 => hReg ⟨i.1, by have := i.2; omega⟩ hi0 (by dsimp; have := i.2; omega),
                fun j => hTrip ⟨j.1, by have := j.2; omega⟩,
                fun j₁ j₂ hne => hDist ⟨j₁.1, by have := j₁.2; omega⟩ ⟨j₂.1, by have := j₂.2; omega⟩
                  (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩, fun i hi => ?_⟩,
                Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
              have hA := hfAct ⟨i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hi).2.1, by dsimp; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
              have hIff : (∃ j ∈ P_L, i = midSlot j) ↔ (∃ j ∈ P', (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = midSlot j) := by
                constructor
                · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
                · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
                  exact ⟨⟨j.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
              exact isSlotActiveAt_of_iff hIff hA
            exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
          -- For each fixed `g ∈ F_L`, `w_fix := g iA` is FIXED! Reverse `[L, m')` (length `mR ≥ 3 L + 4`) and pin `iB_rev` via `card_geoSeg_left_tripPred_le`!
          have hFibL : ∀ g ∈ F_L, ((F.filter fun f => prefL f = g).card : ℝ) ≤
              (27 * (RB2 : ℝ) ^ 2 * C_w ^ (mR - 1)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
                (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mR / ((n : ℝ) ^ 2)) *
                ∏ i ∈ segFreeSlots (∅ : Finset (Fin mR)), slotWtAt hn M_dir RB2 k m_micro D₀ mR P_R reg_R i := fun g hg => by
            set xL := g (spineSlot (Fin.last L))
            set wFix := g ⟨iA.1, by omega⟩
            have hxLNP : xL ∉ st.placed := by
              have hL1 : 1 ≤ L := by omega
              have hA := (Finset.mem_filter.mp hg).2 (spineSlot (Fin.last L))
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
              exact Finset.disjoint_left.mp hDisj ((isSlotActiveAt_spineSlot st P_L _ _).mp hA)
            let revR : Fin (2 * mR + 1) → Fin (2 * m' + 1) := fun i => ⟨2 * m' - i.1, by have := i.2; omega⟩
            let P_RR : Finset (Fin mR) := Finset.univ.filter fun j => (⟨m' - 1 - j.1, by have := j.2; omega⟩ : Fin m') ∈ P'
            let reg_RR : Fin (2 * mR + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg' (revR i)
            let iBRev : Fin (2 * mR + 1) := ⟨2 * m' - iB.1, by omega⟩
            have hiBRev0 : iBRev.1 ≠ 0 := by dsimp [iBRev]; omega
            have hiBRevL : iBRev.1 ≠ 2 * mR := by dsimp [iBRev]; omega
            have hiBRevLeft : (iBRev.1 - 1) / 2 + L < mR := by dsimp [iBRev, mR]; omega
            have hInjRR : Set.InjOn (fun (f : Fin (2 * m' + 1) → Fin n × Fin n) (i : Fin (2 * mR + 1)) => f (revR i))
                ((F.filter fun f => prefL f = g) : Set _) := by
              intro f₁ hf₁ f₂ hf₂ hEq
              have h1 := (Finset.mem_filter.mp hf₁).2; have h2 := (Finset.mem_filter.mp hf₂).2
              funext i
              by_cases hLt : i.1 < 2 * L + 1
              · have := congrFun (h1.trans h2.symm) ⟨i.1, hLt⟩; simpa [prefL] using this
              · have := congrFun hEq ⟨2 * m' - i.1, by have := i.2; omega⟩
                dsimp only at this
                have hIdx : revR ⟨2 * m' - i.1, by have := i.2; omega⟩ = i := Fin.ext (by dsimp [revR]; have := i.2; omega)
                rwa [hIdx] at this
            have hSubRR : (F.filter fun f => prefL f = g).image (fun f i => f (revR i)) ⊆
                DirB2.biUnion fun d =>
                  (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ mR b xL reg_RR).filter fun h =>
                    (∀ i ∈ segFreeSlots (∅ : Finset (Fin mR)), IsSlotActiveAt st P_RR i (h i)) ∧
                    (h iBRev ≠ wFix ∧ det2 d (((h iBRev).1.1 : ℤ) - (wFix.1.1 : ℤ), ((h iBRev).2.1 : ℤ) - (wFix.2.1 : ℤ)) = 0) := by
              intro h hh; rcases Finset.mem_image.mp hh with ⟨f, hf, rfl⟩
              rcases Finset.mem_filter.mp hf with ⟨hfF, hfg⟩
              rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, hLow⟩
              rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hfEnd, hReg, hTrip, hDist⟩
              have hfw : f iA = wFix := by have := congrFun hfg ⟨iA.1, by omega⟩; simpa [prefL, wFix] using this
              have hfxL : f ⟨2 * L, by omega⟩ = xL := by have := congrFun hfg (spineSlot (Fin.last L)); simpa [prefL, xL, spineSlot] using this
              have hfiB : f (revR iBRev) = f iB := by congr 1; exact Fin.ext (by dsimp [revR, iBRev]; omega)
              have hNe : f (revR iBRev) ≠ wFix := by rw [hfiB, ← hfw]; exact fun hc => by have := congrArg Fin.val (hInj hc); omega
              set v := (((f (revR iBRev)).1.1 : ℤ) - (wFix.1.1 : ℤ), ((f (revR iBRev)).2.1 : ℤ) - (wFix.2.1 : ℤ))
              have hvNe : v ≠ (0, 0) := fun h0 => hNe (by
                have hx := congrArg Prod.fst h0; have hy := congrArg Prod.snd h0; dsimp [v] at hx hy
                exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
              set d := primVec v
              have hdRInf : rInfVec d ≤ RB2 := by dsimp only [d, v]; rw [hfiB, ← hfw]; exact hLow
              have hdMem : d ∈ DirB2 := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_Icc.mpr (by unfold rInfVec at hdRInf; have := le_trans (le_max_left _ _) hdRInf; omega),
                 Finset.mem_Icc.mpr (by unfold rInfVec at hdRInf; have := le_trans (le_max_right _ _) hdRInf; omega)⟩, primVec_ne_zero hvNe⟩
              refine Finset.mem_biUnion.mpr ⟨d, hdMem, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun x₁ x₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [revR] at this; have := x₁.2; have := x₂.2; omega),
                by dsimp only; rw [show revR (spineSlot (0 : Fin (mR + 1))) = spineSlot (Fin.last m') from Fin.ext (by dsimp [revR, spineSlot])]; exact hfEnd,
                by dsimp only; rw [show revR (spineSlot (Fin.last mR)) = ⟨2 * L, by omega⟩ from Fin.ext (by dsimp [revR, spineSlot, mR]; omega)]; exact hfxL,
                fun i hi0 hiL => hReg (revR i) (by dsimp [revR]; have := i.2; omega) (by dsimp [revR]; have := i.2; omega),
                fun j => by
                  have hT := hTrip ⟨m' - 1 - j.1, by have := j.2; omega⟩
                  have h1 : revR (spineSlot j.castSucc) = spineSlot (⟨m' - 1 - j.1, by have := j.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [revR, spineSlot]; have := j.2; omega)
                  have h2 : revR (midSlot j) = midSlot ⟨m' - 1 - j.1, by have := j.2; omega⟩ := Fin.ext (by dsimp [revR, midSlot]; have := j.2; omega)
                  have h3 : revR (spineSlot j.succ) = spineSlot (⟨m' - 1 - j.1, by have := j.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [revR, spineSlot]; have := j.2; omega)
                  dsimp only; rw [h1, h2, h3]; refine ⟨(collinear_symm_123 hT.1).2.2.1, ?_⟩; rw [bdyLineHeight_symm]; exact hT.2,
                fun j₁ j₂ hne => by
                  have hD := hDist ⟨m' - 1 - j₁.1, by have := j₁.2; omega⟩ ⟨m' - 1 - j₂.1, by have := j₂.2; omega⟩
                    (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := j₁.2; have := j₂.2; omega)))
                  have h1 : revR (spineSlot j₁.castSucc) = spineSlot (⟨m' - 1 - j₁.1, by have := j₁.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [revR, spineSlot]; have := j₁.2; omega)
                  have h2 : revR (spineSlot j₁.succ) = spineSlot (⟨m' - 1 - j₁.1, by have := j₁.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [revR, spineSlot]; have := j₁.2; omega)
                  have h3 : revR (spineSlot j₂.castSucc) = spineSlot (⟨m' - 1 - j₂.1, by have := j₂.2; omega⟩ : Fin m').succ := Fin.ext (by dsimp [revR, spineSlot]; have := j₂.2; omega)
                  have h4 : revR (spineSlot j₂.succ) = spineSlot (⟨m' - 1 - j₂.1, by have := j₂.2; omega⟩ : Fin m').castSucc := Fin.ext (by dsimp [revR, spineSlot]; have := j₂.2; omega)
                  dsimp only; rw [h1, h2, h3, h4]
                  rcases hD with hN | hN; exact Or.inr fun hc => hN (collinear_symm_123 hc).1; exact Or.inl fun hc => hN (collinear_symm_123 hc).1⟩,
                fun i hi => by
                  have hA := hfAct (revR i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by dsimp [revR]; have := (Finset.mem_filter.mp hi).2.2.1; have := i.2; omega,
                    by dsimp [revR]; have := (Finset.mem_filter.mp hi).2.1; have := i.2; omega,
                    fun _ h => (Finset.notMem_empty _ h).elim⟩)
                  have hIff : (∃ j ∈ P_RR, i = midSlot j) ↔ (∃ j ∈ P', revR i = midSlot j) := by
                    constructor
                    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [revR, midSlot]; have := j.2; omega)⟩
                    · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [revR, midSlot] at this
                      exact ⟨⟨m' - 1 - j.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        by convert hj using 1; exact Fin.ext (by dsimp; have := i.2; omega)⟩, Fin.ext (by dsimp [midSlot]; have := i.2; omega)⟩
                  exact isSlotActiveAt_of_iff hIff hA,
                hNe, primVec_det2_self v⟩⟩
            have hPerD : ∀ d ∈ DirB2,
                (((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ mR b xL reg_RR).filter fun h =>
                    (∀ i ∈ segFreeSlots (∅ : Finset (Fin mR)), IsSlotActiveAt st P_RR i (h i)) ∧
                    (h iBRev ≠ wFix ∧ det2 d (((h iBRev).1.1 : ℤ) - (wFix.1.1 : ℤ), ((h iBRev).2.1 : ℤ) - (wFix.2.1 : ℤ)) = 0)).card : ℝ) ≤
                (3 * C_w ^ (mR - 1)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
                  (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mR / ((n : ℝ) ^ 2)) *
                  ∏ i ∈ segFreeSlots (∅ : Finset (Fin mR)), slotWtAt hn M_dir RB2 k m_micro D₀ mR P_RR reg_RR i := fun d hd => by
              have hdNe : d ≠ (0, 0) := (Finset.mem_filter.mp hd).2
              have hdLe : rInfVec d ≤ RB2 := by
                rcases Finset.mem_product.mp (Finset.mem_filter.mp hd).1 with ⟨h1, h2⟩
                rcases Finset.mem_Icc.mp h1 with ⟨a1, a2⟩; rcases Finset.mem_Icc.mp h2 with ⟨b1, b2⟩
                unfold rInfVec; exact max_le (by omega) (by omega)
              have hLiveRR : ∀ i ∈ segFreeSlots (∅ : Finset (Fin mR)), ¬ (∃ j ∈ P_RR, i = midSlot j) →
                  paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_RR i)) ∧
                  k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_RR i)) := fun i hi hNP => by
                refine hLive' (revR i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by dsimp [revR]; have := (Finset.mem_filter.mp hi).2.2.1; have := i.2; omega,
                  by dsimp [revR]; have := (Finset.mem_filter.mp hi).2.1; have := i.2; omega,
                  fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
                rintro ⟨j, hj, hEq⟩; apply hNP
                have := congrArg Fin.val hEq; dsimp [revR, midSlot] at this
                exact ⟨⟨m' - 1 - j.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by convert hj using 1; exact Fin.ext (by dsimp; have := i.2; omega)⟩, Fin.ext (by dsimp [midSlot]; have := i.2; omega)⟩
              have hiBRevOpen : ¬ (∃ j ∈ P_RR, iBRev = midSlot j) := by
                rintro ⟨j, hj, hEq⟩; apply hiBOpen hiBEnd
                have := congrArg Fin.val hEq; dsimp [iBRev, midSlot] at this
                exact ⟨⟨m' - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot]; omega)⟩
              have hMain := card_geoSeg_left_tripPred_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (le_trans (Nat.sub_le _ _) hm'Hi) hCstk1
                (by norm_num : (0 : ℝ) ≤ 3) (Real.rpow_nonneg hnPos.le (-(955 / 1000 : ℝ) * certEps0)) hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy
                hb hxLNP P_RR reg_RR iBRev hiBRev0 hiBRevL hiBRevLeft hiBRevOpen hLiveRR
                (fun _ x => x ≠ wFix ∧ det2 d ((x.1.1 : ℤ) - (wFix.1.1 : ℤ), (x.2.1 : ℤ) - (wFix.2.1 : ℤ)) = 0)
                (fun g' _ _ _ => by
                  let jR := (iBRev.1 - 1) / 2
                  have hLP := hLiveRR iBRev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiBRev0, hiBRevL, fun _ h => (Finset.notMem_empty _ h).elim⟩) hiBRevOpen
                  have hLO : (if decide (iBRev.1 % 2 = 1) then false else decide ((⟨jR, by omega⟩ : Fin mR) ∈ P_RR)) = false →
                      paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_RR (if decide (iBRev.1 % 2 = 1) then spineSlot ⟨jR + 1, by omega⟩ else midSlot ⟨jR, by omega⟩))) ∧
                      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_RR (if decide (iBRev.1 % 2 = 1) then spineSlot ⟨jR + 1, by omega⟩ else midSlot ⟨jR, by omega⟩))) := by
                    intro hF; split_ifs with hM
                    · exact hLiveRR (spineSlot ⟨jR + 1, by omega⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot], by simp [spineSlot]; omega,
                        fun _ h => (Finset.notMem_empty _ h).elim⟩) (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
                    · rw [if_neg hM] at hF; have hNP : (⟨jR, by omega⟩ : Fin mR) ∉ P_RR := of_decide_eq_false hF
                      exact hLiveRR (midSlot ⟨jR, by omega⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], by simp [midSlot]; omega,
                        fun _ h => (Finset.notMem_empty _ h).elim⟩) (by rintro ⟨j, hj, hEq⟩; apply hNP; convert hj using 1; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this; dsimp; omega))
                  have hDir := hDirLineTrip (g' (spineSlot (Fin.last jR))) wFix d hdNe hdLe
                    (if decide (iBRev.1 % 2 = 1) then false else decide ((⟨jR, by omega⟩ : Fin mR) ∈ P_RR))
                    (reg_RR iBRev) (reg_RR (if decide (iBRev.1 % 2 = 1) then spineSlot ⟨jR + 1, by omega⟩ else midSlot ⟨jR, by omega⟩)) hLP hLO
                  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hDir
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpr ⊢; exact hpr)
              have hExpEq : (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) =
                  (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
              dsimp only at hMain; rw [hExpEq] at hMain
              refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => ?_)) hMain
              simp only [Finset.mem_filter] at hf ⊢; exact hf
            have hProdR : ∏ i ∈ segFreeSlots (∅ : Finset (Fin mR)), slotWtAt hn M_dir RB2 k m_micro D₀ mR P_RR reg_RR i =
                ∏ i ∈ segFreeSlots (∅ : Finset (Fin mR)), slotWtAt hn M_dir RB2 k m_micro D₀ mR P_R reg_R i := by
              refine Finset.prod_bij (fun i _ => ⟨2 * mR - i.1, by have := i.2; omega⟩)
                (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by dsimp; have := (Finset.mem_filter.mp hi).2.2.1; have := i.2; omega,
                  by dsimp; have := (Finset.mem_filter.mp hi).2.1; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                (fun i₁ _ i₂ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; have := i₁.2; have := i₂.2; omega))
                (fun j hj => ⟨⟨2 * mR - j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by dsimp; have := (Finset.mem_filter.mp hj).2.2.1; have := j.2; omega,
                  by dsimp; have := (Finset.mem_filter.mp hj).2.1; have := j.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩,
                  Fin.ext (by dsimp; have := j.2; omega)⟩)
                (fun i _ => by
                  unfold slotWtAt; dsimp only [reg_RR, reg_R, revR]
                  have hIdx : (⟨2 * m' - i.1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = ⟨2 * mR - i.1 + 2 * L, by have := i.2; omega⟩ :=
                    Fin.ext (by dsimp [mR]; omega)
                  rw [hIdx]; refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
                  constructor
                  · rintro ⟨j, hj, rfl⟩; exact ⟨⟨mR - 1 - j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      by convert (Finset.mem_filter.mp hj).2 using 1; exact Fin.ext (by dsimp [mR]; have := j.2; omega)⟩,
                      Fin.ext (by dsimp [midSlot]; have := j.2; omega)⟩
                  · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
                    exact ⟨⟨mR - 1 - j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      by convert (Finset.mem_filter.mp hj).2 using 1; exact Fin.ext (by dsimp [mR]; have := j.2; omega)⟩,
                      Fin.ext (by dsimp [midSlot]; have := i.2; have := j.2; omega)⟩)
            have hCardSub : ((F.filter fun f => prefL f = g).card : ℝ) ≤ (DirB2.card : ℝ) *
                ((3 * C_w ^ (mR - 1)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
                  (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mR / ((n : ℝ) ^ 2)) *
                  ∏ i ∈ segFreeSlots (∅ : Finset (Fin mR)), slotWtAt hn M_dir RB2 k m_micro D₀ mR P_R reg_R i) := by
              rw [← hProdR]
              have h1 : ((F.filter fun f => prefL f = g).card : ℝ) ≤ ∑ d ∈ DirB2,
                  (((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ mR b xL reg_RR).filter fun h =>
                    (∀ i ∈ segFreeSlots (∅ : Finset (Fin mR)), IsSlotActiveAt st P_RR i (h i)) ∧
                    (h iBRev ≠ wFix ∧ det2 d (((h iBRev).1.1 : ℤ) - (wFix.1.1 : ℤ), ((h iBRev).2.1 : ℤ) - (wFix.2.1 : ℤ)) = 0)).card : ℝ) := by
                exact_mod_cast le_trans ((Finset.card_image_of_injOn hInjRR).symm.trans_le (Finset.card_le_card hSubRR)) Finset.card_biUnion_le
              exact le_trans (le_trans h1 (Finset.sum_le_sum hPerD)) (by rw [Finset.sum_const, nsmul_eq_mul])
            have hWNN : 0 ≤ ∏ i ∈ segFreeSlots (∅ : Finset (Fin mR)), slotWtAt hn M_dir RB2 k m_micro D₀ mR P_R reg_R i :=
              Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
            have hM := mul_le_mul_of_nonneg_right hDirCard (mul_nonneg
              (show 0 ≤ (3 * C_w ^ (mR - 1)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mR / ((n : ℝ) ^ 2)) by positivity)
              hWNN)
            linarith
          -- Combine `F_L` and `hFibL`!
          have hProdLR : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 k m_micro D₀ L P_L reg_L i) *
              (∏ i ∈ segFreeSlots (∅ : Finset (Fin mR)), slotWtAt hn M_dir RB2 k m_micro D₀ mR P_R reg_R i) =
              ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
            let eb1 : Fin (2 * L + 1) ↪ Fin (2 * m' + 1) :=
              ⟨fun i => ⟨i.1, by have := i.2; omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; exact this)⟩
            let eb2 : Fin (2 * mR + 1) ↪ Fin (2 * m' + 1) :=
              ⟨fun i => ⟨i.1 + 2 * L, by have := i.2; omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
            have heb1 : ∀ i, eb1 i = ⟨i.1, by have := i.2; omega⟩ := fun _ => rfl
            have heb2 : ∀ i, eb2 i = ⟨i.1 + 2 * L, by have := i.2; omega⟩ := fun _ => rfl
            have heb1v : ∀ i, (eb1 i).1 = i.1 := fun _ => rfl
            have heb2v : ∀ i, (eb2 i).1 = i.1 + 2 * L := fun _ => rfl
            let B1 : Finset (Fin (2 * m' + 1)) := (walkFreeSlots (∅ : Finset (Fin L))).map eb1
            let B2 : Finset (Fin (2 * m' + 1)) := (segFreeSlots (∅ : Finset (Fin mR))).map eb2
            have hE1 : ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 k m_micro D₀ L P_L reg_L i =
                ∏ i ∈ B1, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
              rw [Finset.prod_map]; refine Finset.prod_congr rfl fun i _ => ?_
              rw [heb1]; unfold slotWtAt; dsimp only [reg_L]; refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
              constructor
              · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
              · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
                exact ⟨⟨j.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
            have hE2 : ∏ i ∈ segFreeSlots (∅ : Finset (Fin mR)), slotWtAt hn M_dir RB2 k m_micro D₀ mR P_R reg_R i =
                ∏ i ∈ B2, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
              rw [Finset.prod_map]; refine Finset.prod_congr rfl fun i _ => ?_
              rw [heb2]; unfold slotWtAt; dsimp only [reg_R]; refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
              constructor
              · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + L, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot]; omega)⟩
              · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
                exact ⟨⟨j.1 - L, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
            have hD : Disjoint B1 B2 := Finset.disjoint_left.mpr fun x h1 h2 => by
              rcases Finset.mem_map.mp h1 with ⟨a', _, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨b', hb', hEq⟩
              have := congrArg Fin.val hEq; rw [heb1v, heb2v] at this; have := (Finset.mem_filter.mp hb').2.1; have := a'.2; omega
            have hU : B1 ∪ B2 = segFreeSlots (∅ : Finset (Fin m')) := by
              ext x; simp only [B1, B2, Finset.mem_union, Finset.mem_map, walkFreeSlots, segFreeSlots,
                Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, false_and,
                false_implies, not_false_eq_true, implies_true, and_true]
              constructor
              · rintro (⟨a', ha', rfl⟩ | ⟨b', ⟨hb0, hbL⟩, rfl⟩)
                · exact ⟨by rw [heb1v]; exact ha', by rw [heb1v]; have := a'.2; omega⟩
                · exact ⟨by rw [heb2v]; omega, by rw [heb2v]; omega⟩
              · rintro ⟨hx0, hxL⟩
                by_cases h1 : x.1 ≤ 2 * L
                · exact Or.inl ⟨⟨x.1, by omega⟩, hx0, Fin.ext (by rw [heb1v])⟩
                · exact Or.inr ⟨⟨x.1 - 2 * L, by have := x.2; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, Fin.ext (by rw [heb2v]; dsimp; omega)⟩
            rw [hE1, hE2, ← Finset.prod_union hD, hU]
          have hStep := le_trans (le_trans hPartL (Finset.sum_le_sum hFibL)) (by rw [Finset.sum_const, nsmul_eq_mul])
          have hMul := mul_le_mul_of_nonneg_right hFLBd (mul_nonneg
            (show 0 ≤ (27 * (RB2 : ℝ) ^ 2 * C_w ^ (mR - 1)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mR / ((n : ℝ) ^ 2)) by positivity)
            (Finset.prod_nonneg fun i (_ : i ∈ segFreeSlots (∅ : Finset (Fin mR))) => (slotWtAt_pos hn M_dir RB2 k m_micro D₀ mR P_R reg_R i).le))
          have hmRSum : L + mR = m' := by omega
          have hmR1 : L + (mR - 1) = m' - 1 := by omega
          calc (F.card : ℝ) ≤ _ := le_trans hStep hMul
            _ = (27 * (RB2 : ℝ) ^ 2 * (C_w ^ L * C_w ^ (mR - 1))) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
                  ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mR) / ((n : ℝ) ^ 2)) *
                  ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 k m_micro D₀ L P_L reg_L i) *
                   (∏ i ∈ segFreeSlots (∅ : Finset (Fin mR)), slotWtAt hn M_dir RB2 k m_micro D₀ mR P_R reg_R i)) := by ring
            _ = _ := by rw [← pow_add C_w, hmR1, ← pow_add ((n : ℝ) ^ 2 * Real.log (n : ℝ)), hmRSum, hProdLR]
  -- Now lift `hSegB2Pair` across ALL 3 tiers (`tier0`, `tier1`, `tier2`) — with the 1-point intersection bound when `i₁ = 0 ∧ i₂ = 2(M-2)` in `tier2`!
  have hBdyCard192 : ∀ (L₀ : Band3BdyLineIdx n) (hVal : IsValidBdyLine RB2 R_bdy L₀)
      (reg₀ : Band3RegionRes p.R0 M_dir m_micro D₀),
      paperRefinedCellIsLive p.R0 (band3RegionResCell reg₀) →
      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg₀) →
      (((st.openSet ∩ bdyLinePts L₀ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₀).card : ℝ)) ≤
        192 * ((n : ℝ) / ((bdyLineHeight L₀ : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) := fun _L₀ hVal reg₀ hL1 hL2 =>
    open_bdyLinePts_inter_region_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy hVal reg₀ hL1 hL2
  have hSave57 : (RB2 : ℝ) ^ 2 * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) ≤ (n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) := by
    calc (RB2 : ℝ) ^ 2 * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0))
        ≤ ((n : ℝ) ^ ((19 / 100 : ℝ) * certEps0)) ^ 2 * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hRB2Pos.le hRB2Bound 2) (by positivity)
      _ = (n : ℝ) ^ (-(57 / 100 : ℝ) * certEps0) := by
          rw [sq, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) := Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
  set F_top := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ bdyLineHeight (f i₁, f i₂) ≤ RB2
  by_cases hFEmp : F_top = ∅
  · rw [hFEmp, Finset.card_empty, Nat.cast_zero]
    have hFl := (conResGeoFloor_pos (by omega) r).le
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFEmp
  have hNEGeo : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).Nonempty := ⟨f₀, (Finset.mem_filter.mp hf₀).1⟩
  have hValBdy := conResGeo_nonempty_validBdy hn hm r hNEGeo
  cases r with
  | tier0 v z T =>
    have hi₁0 : i₁.1 ≠ 0 := by
      have := (Finset.mem_filter.mp hi₁Free).2.1; dsimp only [ConResIdx.isPinnedSlot] at this; exact fun h => this (Or.inl h)
    have hi₂L : i₂.1 ≠ 2 * M := by
      have := (Finset.mem_filter.mp hi₂Free).2.1; dsimp only [ConResIdx.isPinnedSlot] at this; exact fun h => this (Or.inr h)
    have hSub : F_top ⊆ (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ M v z T.region).filter fun f =>
        (∀ i ∈ segFreeSlots (∅ : Finset (Fin M)), IsSlotActiveAt st P_old i (f i)) ∧ bdyLineHeight (f i₁, f i₂) ≤ RB2 := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hLow⟩
      unfold conResGeo band3GeoRealizationsRes at hfG; rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, hf0, hfEnd⟩, hReg, _, hTrip, hDist⟩
      refine Finset.mem_filter.mpr ⟨?_, fun i hi => hfAct i ?_, hLow⟩
      · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, hInj, hf0, hfEnd,
          fun i h0 hL => hReg i (by dsimp only [ConResIdx.isPinnedSlot]; exact not_or.mpr ⟨h0, hL⟩), hTrip, hDist⟩
      · rcases (mem_filter_mp_any _ hi).2 with ⟨h0, hL, _⟩
        exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp only [ConResIdx.isPinnedSlot]; exact not_or.mpr ⟨h0, hL⟩, fun _ h => (Finset.notMem_empty _ h).elim⟩
    have hSeg := hSegB2Pair M (by omega) hMHi v z hBdyLive.1 hBdyLive.2 P_old T.region i₁ i₂ h12Lt
      (fun h => hi₁0 h.1) (fun _ => hi₁Open) (fun _ => hi₂Open)
      (fun i hi hNP => hLive i (by rcases (mem_filter_mp_any _ hi).2 with ⟨h0, hL, _⟩; exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp only [ConResIdx.isPinnedSlot]; exact not_or.mpr ⟨h0, hL⟩, fun _ h => (Finset.notMem_empty _ h).elim⟩) hNP)
    have hSegEq : segFreeSlots (∅ : Finset (Fin M)) = conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅ := by
      ext i; constructor
      · intro hi; rcases (mem_filter_mp_any _ hi).2 with ⟨h0, hL, _⟩
        exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp only [ConResIdx.isPinnedSlot]; exact not_or.mpr ⟨h0, hL⟩, fun _ h => (Finset.notMem_empty _ h).elim⟩
      · intro hi; rcases (mem_filter_mp_any _ hi).2 with ⟨hNP, _⟩
        dsimp only [ConResIdx.isPinnedSlot] at hNP
        exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, (not_or.mp hNP).1, (not_or.mp hNP).2, fun _ h => (Finset.notMem_empty _ h).elim⟩
    have hFlCmp : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ M / ((n : ℝ) ^ 2) ≤ conResGeoFloor (ConResIdx.tier0 (n := n) v z T) := by
      dsimp only [conResGeoFloor]
      have hAlg : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ M / ((n : ℝ) ^ 2) =
          (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) := by
        conv_lhs => rw [show M = (M - 2) + 2 by omega, pow_add]
        field_simp [hnPos.ne'] <;> ring
      rw [hAlg]
      have : 0 ≤ (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) := by positivity
      nlinarith
    have hCwP : C_w ^ (M - 1) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
    have hWNN : 0 ≤ ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i :=
      Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
    have hSub' := le_trans ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hSub)) hSeg
    rw [hSegEq] at hSub'
    refine le_trans hSub' ?_
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hCwP (by norm_num : (0 : ℝ) ≤ 27)) hSave57 (by positivity) (by positivity))
        hFlCmp (by positivity) (by positivity)) hWNN
    have hFlNN := (conResGeoFloor_pos (by omega) (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) v z T)).le
    have hNN : 0 ≤ (n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * conResGeoFloor (ConResIdx.tier0 (n := n) v z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by positivity
    calc (27 * (RB2 : ℝ) ^ 2 * C_w ^ (M - 1)) * (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ M / (n : ℝ) ^ 2) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i
        = 27 * C_w ^ (M - 1) * ((RB2 : ℝ) ^ 2 * (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ M / (n : ℝ) ^ 2) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by ring
      _ ≤ (27 * C_w ^ M) * (n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * conResGeoFloor (ConResIdx.tier0 (n := n) v z T) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := h1
      _ = (27 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * conResGeoFloor (ConResIdx.tier0 (n := n) v z T) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i) := by ring
      _ ≤ (500000 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * conResGeoFloor (ConResIdx.tier0 (n := n) v z T) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i) :=
          mul_le_mul_of_nonneg_right (by linarith [pow_nonneg (by linarith : 0 ≤ C_w) M]) hNN
      _ = (500000 * C_w ^ M) * (n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * conResGeoFloor (ConResIdx.tier0 (n := n) v z T) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by ring
  | tier1 L₁ z T =>
    have hi₂L : i₂.1 ≠ 2 * (M - 1) := by
      have := (Finset.mem_filter.mp hi₂Free).2.1; simp [ConResIdx.isPinnedSlot] at this; exact this
    set S₀ := st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot (0 : Fin ((M - 1) + 1))))
    have hL0 := hLive (spineSlot (0 : Fin ((M - 1) + 1))) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [ConResIdx.isPinnedSlot, spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
      (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
    have hPart0 : (F_top.card : ℝ) ≤ ∑ a ∈ S₀, ((F_top.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a).card : ℝ) := by
      have hSub : F_top ⊆ S₀.biUnion fun a => F_top.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨_, ⟨_, h0L1, _, _⟩, hReg, _, _, _⟩
        have h0Op : f (spineSlot (0 : Fin ((M - 1) + 1))) ∈ st.openSet :=
          (isSlotActiveAt_spineSlot st P_old _ _).mp (hfAct _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp [ConResIdx.isPinnedSlot, spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩))
        have h0Reg := hReg (spineSlot (0 : Fin ((M - 1) + 1))) (by simp [ConResIdx.isPinnedSlot, spineSlot]; omega)
        exact Finset.mem_biUnion.mpr ⟨f (spineSlot (0 : Fin ((M - 1) + 1))),
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h0Op, h0L1⟩, h0Reg⟩, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hFibA : ∀ a ∈ S₀, ((F_top.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a).card : ℝ) ≤
        (27 * (RB2 : ℝ) ^ 2 * C_w ^ (M - 2)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2)) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := fun a ha => by
      have haNP : a ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1
      have hSub : (F_top.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a) ⊆
          (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ (M - 1) a z T.region).filter fun f =>
            (∀ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), IsSlotActiveAt st P_old i (f i)) ∧ bdyLineHeight (f i₁, f i₂) ≤ RB2 := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfT, hfa⟩
        rcases Finset.mem_filter.mp hfT with ⟨hfG, hfAct, hLow⟩
        unfold conResGeo band3GeoRealizationsRes at hfG; rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, _, hfEnd, _⟩, hReg, _, hTrip, hDist⟩
        refine Finset.mem_filter.mpr ⟨?_, fun i hi => hfAct i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp only [ConResIdx.isPinnedSlot]; exact (Finset.mem_filter.mp hi).2.2.1, fun _ h => (Finset.notMem_empty _ h).elim⟩), hLow⟩
        exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, hInj, hfa, hfEnd, fun i _ hL => hReg i (by dsimp only [ConResIdx.isPinnedSlot]; exact hL), hTrip, hDist⟩
      have hSeg := hSegB2Pair (M - 1) (by omega) (le_trans (Nat.sub_le _ _) hMHi) a z haNP hBdyLive.2 P_old T.region i₁ i₂ h12Lt
        (fun h => hi₂L h.2) (fun _ => hi₁Open) (fun _ => hi₂Open)
        (fun i hi hNP => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp only [ConResIdx.isPinnedSlot]; exact (Finset.mem_filter.mp hi).2.2.1, fun _ h => (Finset.notMem_empty _ h).elim⟩) hNP)
      rw [show M - 1 - 1 = M - 2 by omega] at hSeg
      exact le_trans ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hSub)) hSeg
    have hProdEq : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) *
        (∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) =
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
      have hIns : insert (spineSlot (0 : Fin ((M - 1) + 1))) (segFreeSlots (∅ : Finset (Fin (M - 1)))) =
          conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅ := by
        ext i; constructor
        · intro hi; rcases Finset.mem_insert.mp hi with rfl | hS
          · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp only [ConResIdx.isPinnedSlot, spineSlot, Fin.val_zero]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
          · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, (mem_filter_mp_any _ hS).2.2.1, fun _ h => (Finset.notMem_empty _ h).elim⟩
        · intro hi; have hL := (mem_filter_mp_any _ hi).2.1; dsimp only [ConResIdx.isPinnedSlot] at hL
          by_cases h0 : i.1 = 0
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp [spineSlot]; omega)))
          · exact Finset.mem_insert.mpr (Or.inr (mem_filter_mpr_any _ ⟨Finset.mem_univ _, h0, hL, fun _ h => (Finset.notMem_empty _ h).elim⟩))
      have hNM : spineSlot (0 : Fin ((M - 1) + 1)) ∉ segFreeSlots (∅ : Finset (Fin (M - 1))) := by
        simp [segFreeSlots, spineSlot]
      rw [← hIns, ← slotWtAt_spineSlot hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region (0 : Fin ((M - 1) + 1))]
      exact (Finset.prod_insert hNM).symm
    have hFlCmp : ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2)) ≤
        conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) := by
      dsimp only [conResGeoFloor]
      have hAlg : ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2)) =
          ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 3)) := by
        rw [show M - 1 = (M - 3) + 2 by omega, pow_add]; field_simp [hnPos.ne']
      rw [hAlg, mul_div_assoc]
      have : 0 ≤ ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 3)) := by positivity
      nlinarith
    have hS0 := hBdyCard192 L₁ hValBdy (T.region (spineSlot (0 : Fin ((M - 1) + 1)))) hL0.1 hL0.2
    have hStep := le_trans (le_trans hPart0 (Finset.sum_le_sum hFibA)) (by rw [Finset.sum_const, nsmul_eq_mul])
    have hMul := mul_le_mul_of_nonneg_right hS0 (mul_nonneg
      (show 0 ≤ (27 * (RB2 : ℝ) ^ 2 * C_w ^ (M - 2)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2)) by positivity)
      (Finset.prod_nonneg fun i (_ : i ∈ segFreeSlots (∅ : Finset (Fin (M - 1)))) => (slotWtAt_pos hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i).le))
    have hCwP : C_w ^ (M - 2) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
    have hWNN : 0 ≤ ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i :=
      Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
    have hEq1 : 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) *
        ((27 * (RB2 : ℝ) ^ 2 * C_w ^ (M - 2)) * (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) =
        (5184 * C_w ^ (M - 2)) * ((RB2 : ℝ) ^ 2 * (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
          (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2)) *
          (∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) := by
      rw [← hProdEq]; ring
    have hFinal1 := le_trans (le_trans hStep hMul) (le_of_eq hEq1)
    have hFinal2 : (5184 * C_w ^ (M - 2)) * ((RB2 : ℝ) ^ 2 * (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
        (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2)) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i ≤
        (5184 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) * conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hCwP (by norm_num)) hSave57 (by positivity) (by positivity))
        hFlCmp (by positivity) (by positivity)) hWNN
    have hFlNN := (conResGeoFloor_pos (by omega) (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ z T)).le
    have hNN : 0 ≤ (n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by positivity
    calc (F_top.card : ℝ)
        ≤ (5184 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) * conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := le_trans hFinal1 hFinal2
      _ = (5184 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) := by ring
      _ ≤ (500000 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) :=
            mul_le_mul_of_nonneg_right (by linarith [pow_nonneg (by linarith : 0 ≤ C_w) M]) hNN
      _ = (500000 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) * conResGeoFloor (ConResIdx.tier1 (n := n) L₁ z T) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by ring
  | tier2 L₁ L₂ T =>
    set S₀ := st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot (0 : Fin ((M - 2) + 1))))
    set S_end := st.openSet ∩ bdyLinePts L₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot (Fin.last (M - 2))))
    have hL0 := hLive (spineSlot (0 : Fin ((M - 2) + 1))) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩)
      (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
    have hLEnd := hLive (spineSlot (Fin.last (M - 2))) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩)
      (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
    have hProdEq : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1))))) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))) *
        (∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) =
        ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
      have hNe0E : spineSlot (0 : Fin ((M - 2) + 1)) ≠ spineSlot (Fin.last (M - 2)) := fun h => by
        have := congrArg Fin.val h; dsimp [spineSlot] at this; omega
      have hIns : insert (spineSlot (0 : Fin ((M - 2) + 1))) (insert (spineSlot (Fin.last (M - 2))) (segFreeSlots (∅ : Finset (Fin (M - 2))))) =
          conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅ := by
        ext i; constructor
        · intro _; exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp only [ConResIdx.isPinnedSlot]; exact not_false, fun _ h => (Finset.notMem_empty _ h).elim⟩
        · intro _
          by_cases h0 : i.1 = 0
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp [spineSlot]; omega)))
          · by_cases hL : i.1 = 2 * (M - 2)
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp [spineSlot]; omega)))))
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (mem_filter_mpr_any _ ⟨Finset.mem_univ _, h0, hL, fun _ h => (Finset.notMem_empty _ h).elim⟩))))
      have hNM1 : spineSlot (Fin.last (M - 2)) ∉ segFreeSlots (∅ : Finset (Fin (M - 2))) := by simp [segFreeSlots, spineSlot]
      have hNM0 : spineSlot (0 : Fin ((M - 2) + 1)) ∉ insert (spineSlot (Fin.last (M - 2))) (segFreeSlots (∅ : Finset (Fin (M - 2)))) := by
        intro h; rcases Finset.mem_insert.mp h with h1 | h2
        · exact hNe0E h1
        · exact (by simp [segFreeSlots, spineSlot] : spineSlot (0 : Fin ((M - 2) + 1)) ∉ segFreeSlots (∅ : Finset (Fin (M - 2)))) h2
      rw [← hIns, ← slotWtAt_spineSlot hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region (0 : Fin ((M - 2) + 1)),
        ← slotWtAt_spineSlot hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region (Fin.last (M - 2)), mul_assoc]
      calc _ = slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region (spineSlot (0 : Fin ((M - 2) + 1))) *
              ∏ i ∈ insert (spineSlot (Fin.last (M - 2))) (segFreeSlots (∅ : Finset (Fin (M - 2)))),
                slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by rw [Finset.prod_insert hNM1]
        _ = _ := (Finset.prod_insert hNM0).symm
    have hFlCmp : 10 * (((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2))) ≤
        conResGeoFloor (ConResIdx.tier2 (n := n) L₁ L₂ T) := by
      dsimp only [conResGeoFloor]
      have hAlg : ((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) =
          ((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
            ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 4)) := by
        rw [show M - 2 = (M - 4) + 2 by omega, pow_add]; field_simp [hnPos.ne']
      rw [hAlg, mul_div_assoc]
      have : 0 ≤ ((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
          ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 4)) := by positivity
      nlinarith
    have hWNN : 0 ≤ ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i :=
      Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
    have hCwP : C_w ^ (M - 3) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
    have hCwP2 : C_w ^ (M - 2) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
    by_cases hBothEnd : i₁.1 = 0 ∧ i₂.1 = 2 * (M - 2)
    · -- `i₁ = 0 ∈ L₁` AND `i₂ = 2(M-2) ∈ L₂`: for each fixed `a ∈ S₀` and `d ∈ DirB2`, `L(a, d)` meets `L₂` in ≤ 1 point!
      -- Use `card_conSeg_pin_any_le` (`n^{+0.005 ε₀}`) on `[0, M - 2]`!
      -- Saving: `9 RB2^2 * (h(L₂) + 1) / (n * q_end) * n^{+0.005 ε₀} ≤ 18 n^{0.38 ε₀} * n^{0.20 ε₀} * n^{-0.96 ε₀} * n^{+0.005 ε₀} = 18 n^{-0.375 ε₀} ≤ 18 n^{-0.37 ε₀}`!
      have hPartPair : (F_top.card : ℝ) ≤ ∑ a ∈ S₀, ∑ b ∈ S_end.filter (fun b => a ≠ b ∧ bdyLineHeight (a, b) ≤ RB2),
          ((F_top.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b).card : ℝ) := by
        have hSub : F_top ⊆ S₀.biUnion fun a => (S_end.filter fun b => a ≠ b ∧ bdyLineHeight (a, b) ≤ RB2).biUnion fun b =>
            F_top.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hLow⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, _, h0L1, hEL2, _⟩, hReg, _, _, _⟩
          have haS : f (spineSlot (0 : Fin ((M - 2) + 1))) ∈ S₀ :=
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(isSlotActiveAt_spineSlot st P_old _ _).mp
              (hfAct _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩)), h0L1⟩, hReg _ id⟩
          have hbS : f (spineSlot (Fin.last (M - 2))) ∈ S_end :=
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(isSlotActiveAt_spineSlot st P_old _ _).mp
              (hfAct _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩)), hEL2⟩, hReg _ id⟩
          have h1E : i₁ = spineSlot (0 : Fin ((M - 2) + 1)) := Fin.ext hBothEnd.1
          have h2E : i₂ = spineSlot (Fin.last (M - 2)) := Fin.ext (by dsimp [spineSlot]; exact hBothEnd.2)
          rw [h1E, h2E] at hLow
          have habNe : f (spineSlot (0 : Fin ((M - 2) + 1))) ≠ f (spineSlot (Fin.last (M - 2))) := fun h => by
            have := congrArg Fin.val (hInj h); dsimp [spineSlot] at this; omega
          exact Finset.mem_biUnion.mpr ⟨_, haS, Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨hbS, habNe, hLow⟩,
            Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩⟩
        have hU1 : (F_top.card : ℝ) ≤ ∑ a ∈ S₀, (((S_end.filter fun b => a ≠ b ∧ bdyLineHeight (a, b) ≤ RB2).biUnion fun b =>
            F_top.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
        exact le_trans hU1 (Finset.sum_le_sum fun a _ => by exact_mod_cast Finset.card_biUnion_le)
      -- For fixed `a`, `|(S_end.filter fun b => a ≠ b ∧ bdyLineHeight (a, b) ≤ RB2)| ≤ |DirB2| ≤ 9 * RB2^2` (each low-slope line meets `L₂` in ≤ 1 pt)!
      have hBCard : ∀ a : Fin n × Fin n, ((S_end.filter fun b => a ≠ b ∧ bdyLineHeight (a, b) ≤ RB2).card : ℝ) ≤ 9 * (RB2 : ℝ) ^ 2 := fun a => by
        have hInjB : Set.InjOn (fun (b : Fin n × Fin n) => primVec (((b.1.1 : ℤ) - (a.1.1 : ℤ)), ((b.2.1 : ℤ) - (a.2.1 : ℤ))))
            ((S_end.filter fun b => a ≠ b ∧ bdyLineHeight (a, b) ≤ RB2) : Set (Fin n × Fin n)) := by
          intro b₁ hb₁ b₂ hb₂ hEq
          by_contra hne
          rcases Finset.mem_filter.mp hb₁ with ⟨hb₁S, hab₁, hLow₁⟩
          rcases Finset.mem_filter.mp hb₂ with ⟨hb₂S, hab₂, _⟩
          have h1L2 : b₁ ∈ bdyLinePts L₂ := (Finset.mem_inter.mp (Finset.mem_inter.mp hb₁S).1).2
          have h2L2 : b₂ ∈ bdyLinePts L₂ := (Finset.mem_inter.mp (Finset.mem_inter.mp hb₂S).1).2
          have hDet : Collinear (Process.toZ a) (Process.toZ b₁) (Process.toZ b₂) := by
            -- `primVec (b₁ - a) = primVec (b₂ - a)` ⇒ `det2 (b₁ - a) (b₂ - a) = 0`!
            have hv1 : (((b₁.1.1 : ℤ) - (a.1.1 : ℤ)), ((b₁.2.1 : ℤ) - (a.2.1 : ℤ))) ≠ (0, 0) := fun h => hab₁ (by
              have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h; dsimp at hx hy
              exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
            have hD1 := primVec_det2_self (((b₁.1.1 : ℤ) - (a.1.1 : ℤ)), ((b₁.2.1 : ℤ) - (a.2.1 : ℤ)))
            have hD2 := primVec_det2_self (((b₂.1.1 : ℤ) - (a.1.1 : ℤ)), ((b₂.2.1 : ℤ) - (a.2.1 : ℤ)))
            dsimp only at hEq; rw [← hEq] at hD2
            set d := primVec (((b₁.1.1 : ℤ) - (a.1.1 : ℤ)), ((b₁.2.1 : ℤ) - (a.2.1 : ℤ)))
            have hd0 : d ≠ (0, 0) := primVec_ne_zero hv1
            unfold Collinear Process.toZ; unfold det2 at hD1 hD2; dsimp only at hD1 hD2 ⊢
            by_cases hd1 : d.1 ≠ 0
            · have : d.1 * (((b₁.1.1 : ℤ) - (a.1.1 : ℤ)) * ((b₂.2.1 : ℤ) - (a.2.1 : ℤ)) -
                  ((b₁.2.1 : ℤ) - (a.2.1 : ℤ)) * ((b₂.1.1 : ℤ) - (a.1.1 : ℤ))) = 0 := by
                linear_combination ((b₁.1.1 : ℤ) - (a.1.1 : ℤ)) * hD2 - ((b₂.1.1 : ℤ) - (a.1.1 : ℤ)) * hD1
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd1)
            · push Not at hd1; have hd2 : d.2 ≠ 0 := fun h => hd0 (Prod.ext hd1 h)
              have : d.2 * (((b₁.1.1 : ℤ) - (a.1.1 : ℤ)) * ((b₂.2.1 : ℤ) - (a.2.1 : ℤ)) -
                  ((b₁.2.1 : ℤ) - (a.2.1 : ℤ)) * ((b₂.1.1 : ℤ) - (a.1.1 : ℤ))) = 0 := by
                linear_combination ((b₁.2.1 : ℤ) - (a.2.1 : ℤ)) * hD2 - ((b₂.2.1 : ℤ) - (a.2.1 : ℤ)) * hD1
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd2)
          have hEqH : bdyLineHeight (a, b₁) = bdyLineHeight (b₁, b₂) := by
            rw [bdyLineHeight_symm a b₁]
            exact bdyLineHeight_eq_of_collinear_ne hab₁.symm hne (collinear_symm_123 hDet).1
          have hL2H : bdyLineHeight (b₁, b₂) = bdyLineHeight L₂ := bdyLineHeight_eq_of_two_on_primLinePts hValBdy.2.1 hne h1L2 h2L2
          have hGt := hValBdy.2.2.1
          omega
        have hImgSub : (S_end.filter fun b => a ≠ b ∧ bdyLineHeight (a, b) ≤ RB2).image
            (fun b => primVec (((b.1.1 : ℤ) - (a.1.1 : ℤ)), ((b.2.1 : ℤ) - (a.2.1 : ℤ)))) ⊆ DirB2 := by
          intro d hd; rcases Finset.mem_image.mp hd with ⟨b, hb, rfl⟩
          rcases Finset.mem_filter.mp hb with ⟨_, hab, hLow⟩
          have hvNe : (((b.1.1 : ℤ) - (a.1.1 : ℤ)), ((b.2.1 : ℤ) - (a.2.1 : ℤ))) ≠ (0, 0) := fun h => hab (by
            have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h; dsimp at hx hy
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
          have hR : rInfVec (primVec (((b.1.1 : ℤ) - (a.1.1 : ℤ)), ((b.2.1 : ℤ) - (a.2.1 : ℤ)))) ≤ RB2 := hLow
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr (by unfold rInfVec at hR; have := le_trans (le_max_left _ _) hR; omega),
             Finset.mem_Icc.mpr (by unfold rInfVec at hR; have := le_trans (le_max_right _ _) hR; omega)⟩, primVec_ne_zero hvNe⟩
        calc ((S_end.filter fun b => a ≠ b ∧ bdyLineHeight (a, b) ≤ RB2).card : ℝ)
            ≤ (DirB2.card : ℝ) := by exact_mod_cast (by rw [← Finset.card_image_of_injOn hInjB]; exact Finset.card_le_card hImgSub)
          _ ≤ 9 * (RB2 : ℝ) ^ 2 := hDirCard
      -- Bound each `(a, b)` fiber by `card_conSeg_pin_any_le` (`S = ∅`, `n^{+0.005 ε₀}`)!
      have hFibAB : ∀ a ∈ S₀, ∀ b ∈ S_end.filter (fun b => a ≠ b ∧ bdyLineHeight (a, b) ≤ RB2),
          ((F_top.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b).card : ℝ) ≤
          (C_w ^ (M - 2)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := fun a ha b hb => by
        have haNP : a ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1
        have hbNP : b ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hb).1).1).1
        have habNe : a ≠ b := (Finset.mem_filter.mp hb).2.1
        have hSub : (F_top.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b) ⊆
            (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ (M - 2) a b T.region).filter fun f =>
              (∀ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), IsSlotActiveAt st P_old i (f i)) ∧ True := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfT, hfa, hfb⟩
          rcases Finset.mem_filter.mp hfT with ⟨hfG, hfAct, _⟩
          unfold conResGeo band3GeoRealizationsRes at hfG; rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, _, hTrip, hDist⟩
          refine Finset.mem_filter.mpr ⟨?_,
            fun i _ => hfAct i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩), trivial⟩
          exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, hInj, hfa, hfb, fun i _ _ => hReg i id, hTrip, hDist⟩
        have hSeg := card_conSeg_pin_any_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt
          hQSlLo hMomMicro hMomBdy (by omega) (le_trans (Nat.sub_le _ _) hMHi) habNe haNP hbNP P_old ∅ T.region
          (fun i _ hNP => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩) hNP) (fun _ => a)
        simp only [Finset.card_empty, pow_zero, div_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true] at hSeg
        exact le_trans (by exact_mod_cast Finset.card_le_card hSub) hSeg
      -- Compare `9 * RB2^2 * n^{+0.005 ε₀}` to `18 * n^{-0.37 ε₀} * (n / (h(L₂) + 1)) * q_end`!
      have hB2Save : 9 * (RB2 : ℝ) ^ 2 * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) ≤
          18 * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))) := by
        have hQ := hQSlLo _ hLEnd.1 hLEnd.2
        have hHL2 : (bdyLineHeight L₂ : ℝ) + 1 ≤ 2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := by
          have h1 : (bdyLineHeight L₂ : ℝ) ≤ (R_bdy : ℝ) := by exact_mod_cast hValBdy.2.2.2
          have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := Real.one_le_rpow hn1 (by unfold certEps0; positivity)
          linarith
        have hHPos : (0 : ℝ) < (bdyLineHeight L₂ : ℝ) + 1 := by positivity
        rw [show 18 * (n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))) =
          (18 * (n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * (n : ℝ) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2)))))) / ((bdyLineHeight L₂ : ℝ) + 1) by ring,
          le_div_iff₀ hHPos]
        calc 9 * (RB2 : ℝ) ^ 2 * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * ((bdyLineHeight L₂ : ℝ) + 1)
            ≤ 9 * ((n : ℝ) ^ ((19 / 100 : ℝ) * certEps0)) ^ 2 * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) *
                (2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0)) := by
              have h1 := pow_le_pow_left₀ hRB2Pos.le hRB2Bound 2
              have hP5 : (0 : ℝ) ≤ (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) := (Real.rpow_pos_of_pos hnPos _).le
              have hP19 : (0 : ℝ) ≤ ((n : ℝ) ^ ((19 / 100 : ℝ) * certEps0)) ^ 2 := sq_nonneg _
              exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 9)) hP5)
                hHL2 hHPos.le (mul_nonneg (mul_nonneg (by norm_num) hP19) hP5)
          _ = 18 * (n : ℝ) ^ ((585 / 1000 : ℝ) * certEps0) := by
              have hPow : (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) *
                  (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) =
                  (n : ℝ) ^ ((585 / 1000 : ℝ) * certEps0) := by
                rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
              rw [sq]; linear_combination 18 * hPow
          _ ≤ 18 * (n : ℝ) ^ ((59 / 100 : ℝ) * certEps0) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)) (by norm_num)
          _ = 18 * (n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
              rw [show (18 : ℝ) * (n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) =
                18 * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))) by
                  rw [Real.rpow_one]; ring,
                ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 2; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by positivity)
      have hS0 := hBdyCard192 L₁ hValBdy.1 (T.region (spineSlot (0 : Fin ((M - 2) + 1)))) hL0.1 hL0.2
      have hBaseNN : 0 ≤ (C_w ^ (M - 2)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) := by positivity
      have hSum1 : (F_top.card : ℝ) ≤ (S₀.card : ℝ) * ((9 * (RB2 : ℝ) ^ 2) *
          ((C_w ^ (M - 2)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i)) := by
        refine le_trans hPartPair (le_trans (Finset.sum_le_sum fun a ha => ?_) (by rw [Finset.sum_const, nsmul_eq_mul]))
        refine le_trans (le_trans (Finset.sum_le_sum fun b hb => hFibAB a ha b hb) (by rw [Finset.sum_const, nsmul_eq_mul])) ?_
        exact mul_le_mul_of_nonneg_right (hBCard a) (mul_nonneg hBaseNN (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
      have hMul := mul_le_mul_of_nonneg_right hS0 (mul_nonneg (show 0 ≤ 9 * (RB2 : ℝ) ^ 2 by positivity) (mul_nonneg hBaseNN
        (Finset.prod_nonneg fun i (_ : i ∈ segFreeSlots (∅ : Finset (Fin (M - 2)))) => (slotWtAt_pos hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i).le)))
      have hStep2 := le_trans hSum1 hMul
      have hStep3 : 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1))))) *
          (9 * (RB2 : ℝ) ^ 2 * (C_w ^ (M - 2) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i)) ≤
          ((3456 / 10 : ℝ) * C_w ^ (M - 2)) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) *
            (10 * (((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2))) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
        have hQ0NN : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1))))) := (Real.exp_pos _).le
        have hM2 := mul_le_mul_of_nonneg_left hB2Save (show 0 ≤ 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1))))) *
            C_w ^ (M - 2) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i from
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hQ0NN) (by positivity)) (by positivity))
            (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
        rw [← hProdEq]
        have hD1 : ((bdyLineHeight L₁ : ℝ) + 1) ≠ 0 := by positivity
        have hD2 : ((bdyLineHeight L₂ : ℝ) + 1) ≠ 0 := by positivity
        exact le_trans (le_of_eq (by ring)) (le_trans hM2 (le_of_eq (by field_simp [hD1, hD2] <;> ring)))
      have hStep4 : ((3456 / 10 : ℝ) * C_w ^ (M - 2)) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) *
          (10 * (((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2))) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i ≤
          (3456 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) * conResGeoFloor (ConResIdx.tier2 (n := n) L₁ L₂ T) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
          (by linarith [mul_le_mul_of_nonneg_left hCwP2 (by norm_num : (0 : ℝ) ≤ 3456 / 10), pow_nonneg (by linarith : 0 ≤ C_w) M]) (by positivity))
          hFlCmp (by positivity) (by positivity)) hWNN
      have hFlNN := (conResGeoFloor_pos (by omega) (ConResIdx.tier2 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ L₂ T)).le
      have hNN : 0 ≤ (n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * conResGeoFloor (ConResIdx.tier2 (n := n) L₁ L₂ T) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by positivity
      calc (F_top.card : ℝ)
          ≤ (3456 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) * conResGeoFloor (ConResIdx.tier2 (n := n) L₁ L₂ T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i :=
              le_trans hStep2 (le_trans hStep3 hStep4)
        _ = (3456 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * conResGeoFloor (ConResIdx.tier2 (n := n) L₁ L₂ T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) := by ring
        _ ≤ (500000 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * conResGeoFloor (ConResIdx.tier2 (n := n) L₁ L₂ T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) :=
              mul_le_mul_of_nonneg_right (by linarith [pow_nonneg (by linarith : 0 ≤ C_w) M]) hNN
        _ = (500000 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) * conResGeoFloor (ConResIdx.tier2 (n := n) L₁ L₂ T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by ring
    · -- At least one of `i₁, i₂` is strictly interior → sum over `(a, b) ∈ S₀ × S_end` + `hSegB2Pair`!
      have hPart2 : (F_top.card : ℝ) ≤ ∑ a ∈ S₀, ∑ b ∈ S_end,
          ((F_top.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b).card : ℝ) := by
        have hSub : F_top ⊆ S₀.biUnion fun a => S_end.biUnion fun b =>
            F_top.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨_, ⟨_, _, h0L1, hEL2, _⟩, hReg, _, _, _⟩
          have haS : f (spineSlot (0 : Fin ((M - 2) + 1))) ∈ S₀ :=
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(isSlotActiveAt_spineSlot st P_old _ _).mp
              (hfAct _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩)), h0L1⟩, hReg _ id⟩
          have hbS : f (spineSlot (Fin.last (M - 2))) ∈ S_end :=
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(isSlotActiveAt_spineSlot st P_old _ _).mp
              (hfAct _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩)), hEL2⟩, hReg _ id⟩
          exact Finset.mem_biUnion.mpr ⟨_, haS, Finset.mem_biUnion.mpr ⟨_, hbS, Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩⟩
        have hU1 : (F_top.card : ℝ) ≤ ∑ a ∈ S₀, ((S_end.biUnion fun b =>
            F_top.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
        exact le_trans hU1 (Finset.sum_le_sum fun a _ => by exact_mod_cast Finset.card_biUnion_le)
      have hFib2 : ∀ a ∈ S₀, ∀ b ∈ S_end,
          ((F_top.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b).card : ℝ) ≤
          (27 * (RB2 : ℝ) ^ 2 * C_w ^ (M - 3)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := fun a ha b hb => by
        have haNP : a ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1
        have hbNP : b ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).1
        have hSub : (F_top.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = a ∧ f (spineSlot (Fin.last (M - 2))) = b) ⊆
            (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ (M - 2) a b T.region).filter fun f =>
              (∀ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), IsSlotActiveAt st P_old i (f i)) ∧ bdyLineHeight (f i₁, f i₂) ≤ RB2 := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfT, hfa, hfb⟩
          rcases Finset.mem_filter.mp hfT with ⟨hfG, hfAct, hLow⟩
          unfold conResGeo band3GeoRealizationsRes at hfG; rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, _, hTrip, hDist⟩
          refine Finset.mem_filter.mpr ⟨?_,
            fun i _ => hfAct i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩), hLow⟩
          exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, hInj, hfa, hfb, fun i _ _ => hReg i id, hTrip, hDist⟩
        have hSeg := hSegB2Pair (M - 2) (by omega) (le_trans (Nat.sub_le _ _) hMHi) a b haNP hbNP P_old T.region i₁ i₂ h12Lt hBothEnd
          (fun _ => hi₁Open) (fun _ => hi₂Open)
          (fun i _ hNP => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, id, fun _ h => (Finset.notMem_empty _ h).elim⟩) hNP)
        rw [show M - 2 - 1 = M - 3 by omega] at hSeg
        exact le_trans ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hSub)) hSeg
      have hS0 := hBdyCard192 L₁ hValBdy.1 (T.region (spineSlot (0 : Fin ((M - 2) + 1)))) hL0.1 hL0.2
      have hSE := hBdyCard192 L₂ hValBdy.2 (T.region (spineSlot (Fin.last (M - 2)))) hLEnd.1 hLEnd.2
      have hSumAll : (F_top.card : ℝ) ≤ (S₀.card : ℝ) * (S_end.card : ℝ) *
          ((27 * (RB2 : ℝ) ^ 2 * C_w ^ (M - 3)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) := by
        refine le_trans hPart2 (le_trans (Finset.sum_le_sum fun a ha => ?_) (by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]))
        exact le_trans (Finset.sum_le_sum fun b hb => hFib2 a ha b hb) (by rw [Finset.sum_const, nsmul_eq_mul])
      have hMul := mul_le_mul_of_nonneg_right
        (mul_le_mul hS0 hSE (Nat.cast_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le))
        (mul_nonneg (show 0 ≤ (27 * (RB2 : ℝ) ^ 2 * C_w ^ (M - 3)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) by positivity)
          (Finset.prod_nonneg fun i (_ : i ∈ segFreeSlots (∅ : Finset (Fin (M - 2)))) => (slotWtAt_pos hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i).le))
      have hEq1 : (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1))))) *
          (192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))))) *
          ((27 * (RB2 : ℝ) ^ 2 * C_w ^ (M - 3)) * ((n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) *
            ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) =
          ((995328 / 10 : ℝ) * C_w ^ (M - 3)) * ((RB2 : ℝ) ^ 2 * (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
            (10 * (((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)))) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
        rw [← hProdEq]
        have hD1 : ((bdyLineHeight L₁ : ℝ) + 1) ≠ 0 := by positivity
        have hD2 : ((bdyLineHeight L₂ : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hD1, hD2] <;> ring
      have hStep1 := le_trans (le_trans hSumAll hMul) (le_of_eq hEq1)
      have hStep2 : ((995328 / 10 : ℝ) * C_w ^ (M - 3)) * ((RB2 : ℝ) ^ 2 * (n : ℝ) ^ (-(95 / 100 : ℝ) * certEps0)) *
          (10 * (((n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)))) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i ≤
          (442368 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) * conResGeoFloor (ConResIdx.tier2 (n := n) L₁ L₂ T) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
          (by linarith [mul_le_mul_of_nonneg_left hCwP (by norm_num : (0 : ℝ) ≤ 995328 / 10), pow_nonneg (by linarith : 0 ≤ C_w) M])
          hSave57 (by positivity) (by positivity))
          hFlCmp (by positivity) (by positivity)) hWNN
      have hFlNN := (conResGeoFloor_pos (by omega) (ConResIdx.tier2 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ L₂ T)).le
      have hNN : 0 ≤ (n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * conResGeoFloor (ConResIdx.tier2 (n := n) L₁ L₂ T) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by positivity
      calc (F_top.card : ℝ)
          ≤ (442368 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) * conResGeoFloor (ConResIdx.tier2 (n := n) L₁ L₂ T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i :=
              le_trans hStep1 hStep2
        _ = (442368 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * conResGeoFloor (ConResIdx.tier2 (n := n) L₁ L₂ T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) := by ring
        _ ≤ (500000 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0) * conResGeoFloor (ConResIdx.tier2 (n := n) L₁ L₂ T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) :=
              mul_le_mul_of_nonneg_right (by linarith [pow_nonneg (by linarith : 0 ≤ C_w) M]) hNN
        _ = (500000 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) * conResGeoFloor (ConResIdx.tier2 (n := n) L₁ L₂ T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by ring

set_option maxHeartbeats 2400000 in
/-- Helper: `tier0 v z` collinear first-triple peel (`f 0 = v, f 1, f 2 ∈ primLinePts v w₁`) into
    **same-`M` `ConResIdx.tier1 (v, w₁) z`** (when `h(v, w₁) ≤ R_bdy`) or `card_conSeg_pin_any_le` (when `h(v, w₁) > R_bdy`)! -/
lemma card_tier0_colFirst_sameM_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hConSame : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (v z : Fin n × Fin n) (T : Band3PathTemplateRes certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hzNP : z ∉ st.placed)
    (P_old : Finset (Fin M))
    (hLive : ∀ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (T.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (T.region i)))
    (w₁ : Fin n × Fin n) (hvw : v ≠ w₁) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_w : ℝ := max 64 C_stk1
    let C_same : ℝ := (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1)
    let r := ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) v z T
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f (spineSlot (⟨1, by have := le_trans certScheduleBaseActual.Maux_ge_60 hMLo; omega⟩ : Fin (M + 1))) ∈ primLinePts v w₁ ∧
        f (midSlot (⟨0, by have := le_trans certScheduleBaseActual.Maux_ge_60 hMLo; omega⟩ : Fin M)) ∈ primLinePts v w₁).card : ℝ) ≤
      (4096 * (C_same + C_w ^ M)) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
  intro hn p D C_w C_same r
  have hM60 : 60 ≤ M := le_trans p.Maux_ge_60 hMLo
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hRPos : (0 : ℝ) < (R_bdy : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hRB2 hRB2LeR)
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hTau1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := one_le_tauMax_of_pos (by nlinarith)
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  set F := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
    f (spineSlot (⟨1, by omega⟩ : Fin (M + 1))) ∈ primLinePts v w₁ ∧
    f (midSlot (⟨0, by omega⟩ : Fin M)) ∈ primLinePts v w₁
  by_cases hFEmp : F = ∅
  · rw [hFEmp, Finset.card_empty, Nat.cast_zero]
    have hFl := (conResGeoFloor_pos (by omega) r).le
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFEmp
  -- From `f₀ ∈ F`, `f₀ (spineSlot 1) ∈ st.openSet ∩ primLinePts v w₁` AND `RB2 < bdyLineHeight (v, w₁)`!
  have hHgt : RB2 < bdyLineHeight (v, w₁) := by
    rcases Finset.mem_filter.mp hf₀ with ⟨hfG, _, hf2On, _⟩
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, hf0v, _⟩, _, _, hTrip, _⟩
    have hT0 : RB2 < bdyLineHeight (f₀ (spineSlot (0 : Fin (M + 1))), f₀ (spineSlot (⟨1, by omega⟩ : Fin (M + 1)))) :=
      (hTrip ⟨0, by dsimp [r, ConResIdx.pathLen]; omega⟩).2
    have hNe : f₀ (spineSlot (0 : Fin (M + 1))) ≠ f₀ (spineSlot (⟨1, by omega⟩ : Fin (M + 1))) := fun h => by
      have := congrArg Fin.val (hInj h); dsimp [spineSlot] at this; omega
    have hvOn : v ∈ primLinePts v w₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold Collinear; ring⟩
    rw [hf0v] at hNe hT0
    have hEq := bdyLineHeight_eq_of_two_on_primLinePts hvw hNe hvOn hf2On
    omega
  have hNotClosed : (st.placed ∩ bdyLinePts (v, w₁)).card < 2 := by
    by_contra hGe
    have h2 : 2 ≤ (st.placed ∩ bdyLinePts (v, w₁)).card := not_lt.mp hGe
    have hEmp := openSet_inter_bdyLinePts_empty_of_closed hInv hvw h2
    rcases Finset.mem_filter.mp hf₀ with ⟨_, hfAct, hf2On, _⟩
    have hf2Op : f₀ (spineSlot (⟨1, by omega⟩ : Fin (M + 1))) ∈ st.openSet :=
      (isSlotActiveAt_spineSlot st P_old _ _).mp (hfAct _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [r, ConResIdx.isPinnedSlot, spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩))
    have hMem : f₀ (spineSlot (⟨1, by omega⟩ : Fin (M + 1))) ∈ st.openSet ∩ bdyLinePts (v, w₁) :=
      Finset.mem_inter.mpr ⟨hf2Op, hf2On⟩
    rw [hEmp] at hMem; exact Finset.notMem_empty _ hMem
  -- Partition `F` by `u₁ = f (midSlot 0)`!
  let i1 : Fin (2 * M + 1) := midSlot ⟨0, by omega⟩
  let i2 : Fin (2 * M + 1) := spineSlot ⟨1, by omega⟩
  let U1 : Finset (Fin n × Fin n) :=
    if (⟨0, by omega⟩ : Fin M) ∈ P_old then st.placed ∩ primLinePts v w₁
    else st.openSet ∩ primLinePts v w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region i1)
  have hU1Card : (U1.card : ℝ) ≤
      (if (⟨0, by omega⟩ : Fin M) ∈ P_old then 1
       else 96 * ((n : ℝ) / ((min R_bdy (bdyLineHeight (v, w₁)) : ℕ) : ℝ)) *
         concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i1))) := by
    dsimp only [U1]; split_ifs with hP
    · have : (st.placed ∩ primLinePts v w₁).card ≤ 1 := by
        rw [← bdyLinePts_eq_primLinePts (v, w₁)]; omega
      exact_mod_cast this
    · have hL1 := hLive i1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r, ConResIdx.isPinnedSlot, i1, midSlot]; omega,
        fun _ h => (Finset.notMem_empty _ h).elim⟩) (by rintro ⟨j, hj, hEq⟩; apply hP; convert hj using 1; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp [i1, midSlot] at this; dsimp; omega))
      have hB := (open_primLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
        hvw hHgt (T.region i1) hL1.1 hL1.2).2
      exact hB
  have hPartU1 : (F.card : ℝ) ≤ ∑ u₁ ∈ U1, ((F.filter fun f => f i1 = u₁).card : ℝ) := by
    have hSub : F ⊆ U1.biUnion fun u₁ => F.filter fun f => f i1 = u₁ := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _, hf1On⟩
      have hReg := (Finset.mem_filter.mp hfG).2.2.2.1 i1 (by simp [r, ConResIdx.isPinnedSlot, i1, midSlot]; omega)
      have hA := (isSlotActiveAt_midSlot st P_old ⟨0, by omega⟩ _).mp
        (hfAct i1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r, ConResIdx.isPinnedSlot, i1, midSlot]; omega,
          fun _ h => (Finset.notMem_empty _ h).elim⟩))
      refine Finset.mem_biUnion.mpr ⟨f i1, ?_, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
      dsimp only [U1]; split_ifs with hP
      · rw [if_pos hP] at hA; exact Finset.mem_inter.mpr ⟨hA, hf1On⟩
      · rw [if_neg hP] at hA; exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hA, hf1On⟩, hReg⟩
    exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
  -- Split by `bdyLineHeight (v, w₁) ≤ R_bdy` vs `R_bdy < bdyLineHeight (v, w₁)`!
  by_cases hLeRbdy : bdyLineHeight (v, w₁) ≤ R_bdy
  · -- SAME-`M` `ConResIdx.tier1 (v, w₁) z` peel via `hConSame`!
    have hValL : IsValidBdyLine RB2 R_bdy (v, w₁) := ⟨hvw, hHgt, hLeRbdy⟩
    let P_suf : Finset (Fin (M - 1)) := Finset.univ.filter fun j => (⟨j.1 + 1, by have := j.2; omega⟩ : Fin M) ∈ P_old
    let reg_suf : Fin (2 * (M - 1) + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => T.region ⟨i.1 + 2, by have := i.2; omega⟩
    let sufOf : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → (Fin (2 * (M - 1) + 1) → Fin n × Fin n) :=
      fun f i => f ⟨i.1 + 2, by dsimp [r, ConResIdx.pathLen]; have := i.2; omega⟩
    let SigAssign := Fin (2 * (M - 1) + 1) → Band1StateSig p.R0
    let mkR1 : SigAssign → ConResIdx n p.R0 M_dir m_micro D₀ M := fun τ =>
      ConResIdx.tier1 (v, w₁) z { midPlaced := fun j => decide (j ∈ P_suf), region := reg_suf, sig := τ }
    have hFibU1 : ∀ u₁ ∈ U1, ((F.filter fun f => f i1 = u₁).card : ℝ) ≤
        C_same * conResGeoFloor (mkR1 (fun _ _ => false)) *
          ∏ i ∈ conFreeSlots (mkR1 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i := fun u₁ _ => by
      have hInjS : Set.InjOn sufOf ((F.filter fun f => f i1 = u₁) : Set _) := by
        intro f₁ hf₁ f₂ hf₂ hEq
        have h1 := Finset.mem_filter.mp hf₁; have h2 := Finset.mem_filter.mp hf₂
        have h1v := (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).2.2.1.2.1
        have h2v := (Finset.mem_filter.mp (Finset.mem_filter.mp h2.1).1).2.2.1.2.1
        dsimp only [r, ConResIdx.pathLen] at h1v h2v
        funext i
        by_cases h0 : i.1 = 0
        · have hiE : i = spineSlot (0 : Fin (M + 1)) := Fin.ext h0; rw [hiE, h1v, h2v]
        · by_cases h1i : i.1 = 1
          · have hiE : i = i1 := Fin.ext h1i; rw [hiE, h1.2, h2.2]
          · have hT := congrFun hEq ⟨i.1 - 2, by have := i.2; dsimp [r, ConResIdx.pathLen] at this; omega⟩
            dsimp only [sufOf] at hT
            have hIdx : (⟨i.1 - 2 + 2, by dsimp [r, ConResIdx.pathLen]; have := i.2; dsimp [r, ConResIdx.pathLen] at this; omega⟩ : Fin (2 * r.pathLen + 1)) = i := Fin.ext (by dsimp; omega)
            rwa [hIdx] at hT
      have hSubS : (F.filter fun f => f i1 = u₁).image sufOf ⊆
          (Finset.univ : Finset SigAssign).biUnion fun τ =>
            (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (mkR1 τ)).filter
              (IsBand3StateValidRes (mkR1 τ).template (mkR1 τ).isPinnedSlot st) := by
        intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hf).1 with ⟨hfG, hfAct, hf2On, _⟩
        unfold conResGeo at hfG
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, hf0v, hfEnd⟩, hReg, hR0Pair, hTrip, hDist⟩
        let τ₀ : SigAssign := fun i => siteStateSig st (sufOf f i)
        refine Finset.mem_biUnion.mpr ⟨τ₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · refine mem_filter_mpr_any _ ⟨Finset.mem_univ _, fun x₁ x₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [sufOf] at this; omega),
            ⟨hValL,
             by rw [bdyLinePts_eq_primLinePts]; dsimp only [sufOf, mkR1, r, ConResIdx.pathLen]
                exact (congrArg f (Fin.ext (by dsimp [spineSlot]))).symm ▸ hf2On,
             by dsimp only [sufOf, mkR1, r, ConResIdx.pathLen]
                exact (congrArg f (Fin.ext (by dsimp [spineSlot]; omega))).trans hfEnd,
             fun j => by
              have hj2 : j.1 < M - 1 := j.2
              rintro ⟨h1L, h2L⟩
              rw [bdyLinePts_eq_primLinePts] at h1L h2L
              have hD0 := hDist ⟨0, by dsimp [r, ConResIdx.pathLen]; omega⟩ ⟨j.1 + 1, by dsimp [r, ConResIdx.pathLen]; omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              have hColFrom : ∀ x : Fin n × Fin n, x ∈ primLinePts v w₁ →
                  Collinear (Process.toZ (f (spineSlot (0 : Fin (M + 1))))) (Process.toZ (f (spineSlot (⟨1, by omega⟩ : Fin (M + 1))))) (Process.toZ x) := fun x hx => by
                have hf0v' : f (spineSlot (0 : Fin (M + 1))) = v := hf0v
                rw [hf0v']
                have h2 := (Finset.mem_filter.mp hf2On).2; have h3 := (Finset.mem_filter.mp hx).2
                have hvwZ : Process.toZ v ≠ Process.toZ w₁ := fun h => hvw (toZ_injective h)
                exact collinear_trans_of_ne hvwZ h2 h3
              have hs0 : spineSlot (⟨0, by dsimp [r, ConResIdx.pathLen]; omega⟩ : Fin r.pathLen).castSucc = spineSlot (0 : Fin (M + 1)) := Fin.ext (by dsimp [spineSlot])
              have hs1 : spineSlot (⟨0, by dsimp [r, ConResIdx.pathLen]; omega⟩ : Fin r.pathLen).succ = spineSlot (⟨1, by omega⟩ : Fin (M + 1)) := Fin.ext (by dsimp [spineSlot])
              have hs2 : spineSlot (⟨j.1 + 1, by dsimp [r, ConResIdx.pathLen]; omega⟩ : Fin r.pathLen).castSucc = ⟨(spineSlot j.castSucc).1 + 2, by dsimp [r, ConResIdx.pathLen]; omega⟩ := Fin.ext (by dsimp [spineSlot]; omega)
              have hs3 : spineSlot (⟨j.1 + 1, by dsimp [r, ConResIdx.pathLen]; omega⟩ : Fin r.pathLen).succ = ⟨(spineSlot j.succ).1 + 2, by dsimp [r, ConResIdx.pathLen]; omega⟩ := Fin.ext (by dsimp [spineSlot]; omega)
              rw [hs0, hs1, hs2, hs3] at hD0
              rcases hD0 with hN | hN
              · exact hN (hColFrom _ h1L)
              · exact hN (hColFrom _ h2L)⟩,
            fun i hiNP => by
              have hi2 : i.1 < 2 * (M - 1) + 1 := i.2
              exact hReg ⟨i.1 + 2, by dsimp [r, ConResIdx.pathLen]; omega⟩ (by dsimp only [r, mkR1, ConResIdx.isPinnedSlot] at hiNP ⊢; omega),
            fun x₁ x₂ hne _ => by
              have hx1 : x₁.1 < 2 * (M - 1) + 1 := x₁.2
              have hx2 : x₂.1 < 2 * (M - 1) + 1 := x₂.2
              exact hR0Pair ⟨x₁.1 + 2, by dsimp [r, ConResIdx.pathLen]; omega⟩ ⟨x₂.1 + 2, by dsimp [r, ConResIdx.pathLen]; omega⟩
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                (by dsimp only [r, ConResIdx.isPinnedSlot]; omega),
            fun j => by
              have hj2 : j.1 < M - 1 := j.2
              have hT := hTrip ⟨j.1 + 1, by dsimp [r, ConResIdx.pathLen]; omega⟩
              have e1 : spineSlot (⟨j.1 + 1, by dsimp [r, ConResIdx.pathLen]; omega⟩ : Fin r.pathLen).castSucc = ⟨(spineSlot j.castSucc).1 + 2, by change 2 * j.1 + 2 < 2 * M + 1; omega⟩ := Fin.ext (by change 2 * (j.1 + 1) = 2 * j.1 + 2; omega)
              have e2 : midSlot (⟨j.1 + 1, by dsimp [r, ConResIdx.pathLen]; omega⟩ : Fin r.pathLen) = ⟨(midSlot j).1 + 2, by change 2 * j.1 + 1 + 2 < 2 * M + 1; omega⟩ := Fin.ext (by change 2 * (j.1 + 1) + 1 = 2 * j.1 + 1 + 2; omega)
              have e3 : spineSlot (⟨j.1 + 1, by dsimp [r, ConResIdx.pathLen]; omega⟩ : Fin r.pathLen).succ = ⟨(spineSlot j.succ).1 + 2, by change 2 * (j.1 + 1) + 2 < 2 * M + 1; omega⟩ := Fin.ext (by change 2 * (j.1 + 1 + 1) = 2 * (j.1 + 1) + 2; omega)
              dsimp only [sufOf]; rw [e1, e2, e3] at hT; exact hT,
            fun j₁ j₂ hne => by
              have hj1 : j₁.1 < M - 1 := j₁.2
              have hj2 : j₂.1 < M - 1 := j₂.2
              have hD := hDist ⟨j₁.1 + 1, by dsimp [r, ConResIdx.pathLen]; omega⟩ ⟨j₂.1 + 1, by dsimp [r, ConResIdx.pathLen]; omega⟩
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              have e1 : spineSlot (⟨j₁.1 + 1, by dsimp [r, ConResIdx.pathLen]; omega⟩ : Fin r.pathLen).castSucc = ⟨(spineSlot j₁.castSucc).1 + 2, by change 2 * j₁.1 + 2 < 2 * M + 1; omega⟩ := Fin.ext (by change 2 * (j₁.1 + 1) = 2 * j₁.1 + 2; omega)
              have e2 : spineSlot (⟨j₁.1 + 1, by dsimp [r, ConResIdx.pathLen]; omega⟩ : Fin r.pathLen).succ = ⟨(spineSlot j₁.succ).1 + 2, by change 2 * (j₁.1 + 1) + 2 < 2 * M + 1; omega⟩ := Fin.ext (by change 2 * (j₁.1 + 1 + 1) = 2 * (j₁.1 + 1) + 2; omega)
              have e3 : spineSlot (⟨j₂.1 + 1, by dsimp [r, ConResIdx.pathLen]; omega⟩ : Fin r.pathLen).castSucc = ⟨(spineSlot j₂.castSucc).1 + 2, by change 2 * j₂.1 + 2 < 2 * M + 1; omega⟩ := Fin.ext (by change 2 * (j₂.1 + 1) = 2 * j₂.1 + 2; omega)
              have e4 : spineSlot (⟨j₂.1 + 1, by dsimp [r, ConResIdx.pathLen]; omega⟩ : Fin r.pathLen).succ = ⟨(spineSlot j₂.succ).1 + 2, by change 2 * (j₂.1 + 1) + 2 < 2 * M + 1; omega⟩ := Fin.ext (by change 2 * (j₂.1 + 1 + 1) = 2 * (j₂.1 + 1) + 2; omega)
              dsimp only [sufOf]; rw [e1, e2, e3, e4] at hD; exact hD⟩
        · refine ⟨fun i hiNP hPl => by
            have hi2 : i.1 < 2 * (M - 1) + 1 := i.2
            have hA := hfAct ⟨i.1 + 2, by dsimp [r, ConResIdx.pathLen]; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp only [r, mkR1, ConResIdx.isPinnedSlot] at hiNP ⊢; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            dsimp only [r, ConResIdx.pathLen] at hA
            unfold Band3PathTemplateRes.isPlaced at hPl; split_ifs at hPl with hOdd
            have hjM : (⟨i.1 / 2 + 1, by omega⟩ : Fin M) ∈ P_old := by
              dsimp only [mkR1, ConResIdx.template] at hPl
              have := of_decide_eq_true_any _ hPl; exact (Finset.mem_filter.mp this).2
            unfold IsSlotActiveAt at hA
            rwa [if_pos ⟨⟨i.1 / 2 + 1, by omega⟩, hjM, Fin.ext (by dsimp [midSlot]; omega)⟩] at hA,
           fun i hiNP hOp => by
            have hi2 : i.1 < 2 * (M - 1) + 1 := i.2
            have hA := hfAct ⟨i.1 + 2, by dsimp [r, ConResIdx.pathLen]; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp only [r, mkR1, ConResIdx.isPinnedSlot] at hiNP ⊢; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            dsimp only [r, ConResIdx.pathLen] at hA
            have hNO : ¬ ∃ j ∈ P_old, (⟨i.1 + 2, by omega⟩ : Fin (2 * M + 1)) = midSlot j := by
              rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
              unfold Band3PathTemplateRes.isPlaced at hOp; rw [dif_pos (by omega)] at hOp
              have hjS : (⟨i.1 / 2, by omega⟩ : Fin (M - 1)) ∈ P_suf :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩
              dsimp only [mkR1, ConResIdx.template] at hOp; exact (fun {P : Prop} (inst : Decidable P) (h : @decide P inst = false) => @of_decide_eq_false P inst h) _ hOp hjS
            unfold IsSlotActiveAt at hA; rw [if_neg hNO] at hA; exact ⟨hA, rfl⟩⟩
      have hPerTau : ∀ τ : SigAssign,
          (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (mkR1 τ)).filter
              (IsBand3StateValidRes (mkR1 τ).template (mkR1 τ).isPinnedSlot st)).card : ℝ) ≤
          C_con * (600 * (24 : ℝ) ^ M + 1) * conResGeoFloor (mkR1 (fun _ _ => false)) *
            ∏ i ∈ conFreeSlots (mkR1 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i := fun τ => by
        have hCnt : (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (mkR1 τ)).filter
              (IsBand3StateValidRes (mkR1 τ).template (mkR1 τ).isPinnedSlot st)).card : ℝ) =
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (mkR1 τ) st := by
          unfold conResRawCount band3PathCountRes conResGeo
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hCnt]
        have hLive1 : ∀ i ∈ (mkR1 τ).freeOpenSlots,
            paperRefinedCellIsLive p.R0 (band3RegionResCell ((mkR1 τ).template.region i)) ∧
            k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell ((mkR1 τ).template.region i)) := fun i hi => by
          have hi2 : i.1 < 2 * (M - 1) + 1 := i.2
          rcases Finset.mem_filter.mp hi with ⟨hiO, hiNP⟩
          have hF := (Finset.mem_filter.mp hiO).2
          refine hLive ⟨i.1 + 2, by dsimp [r, ConResIdx.pathLen]; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp only [r, mkR1, ConResIdx.isPinnedSlot] at hiNP ⊢; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
          rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
          unfold Band3PathTemplateRes.isPlaced at hF; rw [dif_pos (by omega)] at hF
          have hjS : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin (M - 1)) ∈ P_suf :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩
          dsimp only [mkR1, ConResIdx.template] at hF; exact (fun {P : Prop} (inst : Decidable P) (h : @decide P inst = false) => @of_decide_eq_false P inst h) _ hF hjS
        have hCon1 := hConSame (mkR1 τ) hLive1 ⟨hNotClosed, hzNP⟩
        have hGeoLe := (card_conResGeo_bounds hn8 p.R0 M_dir RB2 R_bdy hRB2 (le_trans hRB2LeR hRLeN) hm D₀ M (by omega) (mkR1 τ)).1
        have hScLe : conResVScale hn M_dir RB2 R_bdy hm D₀ (mkR1 τ) k ≤
            (600 * (24 : ℝ) ^ M + 1) * conResGeoFloor (mkR1 (fun _ _ => false)) *
              ∏ i ∈ conFreeSlots (mkR1 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i := by
          have hFlEq : conResGeoFloor (mkR1 τ) = conResGeoFloor (mkR1 (fun _ _ => false)) := rfl
          have hProd1 : (∏ _i ∈ (mkR1 τ).template.placedSlots, (1 : ℝ) / (n : ℝ)) *
              (∏ i ∈ (mkR1 τ).freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell ((mkR1 τ).template.region i))) =
              ∏ i ∈ conFreeSlots (mkR1 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i := by
            have hPart : conFreeSlots (mkR1 τ) ∅ = (mkR1 τ).template.placedSlots ∪ (mkR1 τ).freeOpenSlots := by
              ext i; simp only [conFreeSlots, ConResIdx.freeOpenSlots, Band3PathTemplateRes.placedSlots,
                Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.notMem_empty, false_implies, implies_true, and_true]
              constructor
              · intro hNP; cases hP' : (mkR1 τ).template.isPlaced i
                · exact Or.inr ⟨rfl, hNP⟩
                · exact Or.inl rfl
              · rintro (hP' | ⟨_, hNP⟩)
                · dsimp only [mkR1, ConResIdx.isPinnedSlot]
                  unfold Band3PathTemplateRes.isPlaced at hP'; split_ifs at hP' with hOdd
                  omega
                · exact hNP
            have hD : Disjoint (mkR1 τ).template.placedSlots (mkR1 τ).freeOpenSlots := by
              rw [Finset.disjoint_left]; intro i h1 h2
              have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
              rw [a1] at a2; exact Bool.noConfusion a2
            have hCfEq : conFreeSlots (mkR1 τ) ∅ = conFreeSlots (mkR1 (fun _ _ => false)) ∅ := rfl
            rw [← hCfEq, hPart]
            calc (∏ _i ∈ (mkR1 τ).template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                    (∏ i ∈ (mkR1 τ).freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell ((mkR1 τ).template.region i)))
                = (∏ i ∈ (mkR1 τ).template.placedSlots, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i) *
                  (∏ i ∈ (mkR1 τ).freeOpenSlots, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i) := by
                    congr 1
                    · refine Finset.prod_congr rfl fun i hi => ?_
                      have hi2 : i.1 < 2 * (M - 1) + 1 := i.2
                      have hPl := (Finset.mem_filter.mp hi).2; unfold slotWtAt
                      unfold Band3PathTemplateRes.isPlaced at hPl; split_ifs at hPl with hOdd
                      dsimp only [mkR1, ConResIdx.template] at hPl
                      have hMem : (⟨i.1 / 2, by omega⟩ : Fin (M - 1)) ∈ P_suf := of_decide_eq_true_any _ hPl
                      rw [if_pos ⟨⟨i.1 / 2, by omega⟩, hMem, Fin.ext (by dsimp [midSlot]; omega)⟩]
                    · refine Finset.prod_congr rfl fun i hi => ?_
                      have hOp := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2; unfold slotWtAt
                      rw [if_neg (by
                        rintro ⟨j, hj, rfl⟩
                        dsimp only [mkR1, ConResIdx.template] at hOp
                        unfold Band3PathTemplateRes.isPlaced at hOp
                        rw [dif_pos (by dsimp [midSlot]; omega)] at hOp
                        have hj' : (⟨(midSlot j).1 / 2, by have := j.2; dsimp [midSlot]; omega⟩ : Fin (M - 1)) ∈ P_suf := by
                          convert hj using 1; exact Fin.ext (by dsimp [midSlot]; omega)
                        exact of_decide_eq_false_any _ hOp hj')]; rfl
              _ = ∏ i ∈ (mkR1 τ).template.placedSlots ∪ (mkR1 τ).freeOpenSlots,
                    slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i :=
                    (Finset.prod_union hD).symm.trans (Finset.prod_congr (by ext x; simp only [Finset.mem_union]) fun _ _ => rfl)
          rw [hFlEq] at hGeoLe
          unfold conResVScale; rw [mul_assoc, hProd1]
          exact mul_le_mul_of_nonneg_right (by linarith) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
        have hM := mul_le_mul_of_nonneg_left hScLe hCcon
        linarith
      have hCardSig : (Fintype.card SigAssign : ℝ) ≤ (2 : ℝ) ^ (D * (2 * M + 1)) := by
        have h1 : Fintype.card SigAssign = (2 ^ D) ^ (2 * (M - 1) + 1) := by
          dsimp only [SigAssign, Band1StateSig, D]
          rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [h1, ← pow_mul]; push_cast
        exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by omega))
      have hU : ((F.filter fun f => f i1 = u₁).card : ℝ) ≤
          (Fintype.card SigAssign : ℝ) * (C_con * (600 * (24 : ℝ) ^ M + 1) * conResGeoFloor (mkR1 (fun _ _ => false)) *
            ∏ i ∈ conFreeSlots (mkR1 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i) := by
        have h0 : ((F.filter fun f => f i1 = u₁).card : ℝ) ≤ ∑ τ : SigAssign,
            (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (mkR1 τ)).filter
              (IsBand3StateValidRes (mkR1 τ).template (mkR1 τ).isPinnedSlot st)).card : ℝ) := by
          have := le_trans ((Finset.card_image_of_injOn hInjS).symm.trans_le (Finset.card_le_card hSubS)) Finset.card_biUnion_le
          exact_mod_cast this
        exact le_trans (le_trans h0 (Finset.sum_le_sum fun τ _ => hPerTau τ)) (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
      have hM := mul_le_mul_of_nonneg_right hCardSig (mul_nonneg (mul_nonneg (show 0 ≤ C_con * (600 * (24 : ℝ) ^ M + 1) by positivity)
        (conResGeoFloor_pos (by omega) (mkR1 (fun _ _ => false))).le)
        (Finset.prod_nonneg fun i (_ : i ∈ conFreeSlots (mkR1 (fun _ _ => false)) ∅) => (slotWtAt_pos hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i).le))
      exact le_trans (le_trans hU hM) (le_of_eq (by dsimp only [C_same]; ring))
    -- Product of `slotWtAt` on `i1` and `mkR1` = `∏ conFreeSlots r ∅`!
    have hProdEq : slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i1 *
        (∏ i ∈ conFreeSlots (mkR1 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i) =
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
      let eSuf : Fin (2 * (M - 1) + 1) ↪ Fin (2 * M + 1) :=
        ⟨fun i => ⟨i.1 + 2, by have := i.2; omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have heSuf : ∀ i, eSuf i = ⟨i.1 + 2, by have := i.2; omega⟩ := fun _ => rfl
      have heSufv : ∀ i, (eSuf i).1 = i.1 + 2 := fun _ => rfl
      let S_suf : Finset (Fin (2 * M + 1)) := (conFreeSlots (mkR1 (fun _ _ => false)) ∅).map eSuf
      have hES : ∏ i ∈ conFreeSlots (mkR1 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i =
          ∏ i ∈ S_suf, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
        have hPM : ∏ i ∈ S_suf, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i =
            ∏ i ∈ conFreeSlots (mkR1 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region (eSuf i) :=
          Finset.prod_map _ eSuf _
        rw [hPM]; refine Finset.prod_congr rfl fun i _ => ?_
        have hi2 : i.1 < 2 * (M - 1) + 1 := i.2
        change slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i =
          slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region ⟨i.1 + 2, by omega⟩
        unfold slotWtAt; dsimp only [reg_suf]; refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + 1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot]; omega)⟩
        · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
          exact ⟨⟨j.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
      have hNM : i1 ∉ S_suf := fun h => by
        rcases Finset.mem_map.mp h with ⟨a, _, hEq⟩; have hv := congrArg Fin.val hEq; rw [heSufv] at hv; dsimp [i1, midSlot] at hv; omega
      have hIns : insert i1 S_suf = conFreeSlots r ∅ := by
        ext x; constructor
        · intro hx; rcases Finset.mem_insert.mp hx with rfl | hS
          · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp only [r, ConResIdx.isPinnedSlot, i1, midSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
          · rcases Finset.mem_map.mp hS with ⟨a, ha, rfl⟩
            have haL : a.1 ≠ 2 * (M - 1) := (mem_filter_mp_any _ ha).2.1
            exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp only [r, ConResIdx.isPinnedSlot]; rw [heSufv]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
        · intro hx; have hxNP := (mem_filter_mp_any _ hx).2.1; dsimp only [r, ConResIdx.isPinnedSlot] at hxNP
          have hx0 : x.1 ≠ 0 := (not_or.mp hxNP).1; have hxL : x.1 ≠ 2 * M := (not_or.mp hxNP).2
          by_cases h1 : x.1 = 1
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp [i1, midSlot]; exact h1)))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_map.mpr ⟨⟨x.1 - 2, by have := x.2; omega⟩,
              mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp only [mkR1, ConResIdx.isPinnedSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩,
              Fin.ext (by rw [heSufv]; dsimp; omega)⟩))
      rw [hES, ← hIns]; exact (Finset.prod_insert hNM).symm
    -- Compare `(U1.card : ℝ) * conResGeoFloor (mkR1)` to `128 * (1 / RB2) * conResGeoFloor r * slotWtAt i1`!
    have hFlRel : (U1.card : ℝ) * conResGeoFloor (mkR1 (fun _ _ => false)) ≤
        256 * (1 / (RB2 : ℝ)) * conResGeoFloor r * slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i1 := by
      have hFl0Eq : conResGeoFloor (mkR1 (fun _ _ => false)) =
          (2 * (n : ℝ) / ((bdyLineHeight (v, w₁) : ℝ) + 1)) * (conResGeoFloor r / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) := by
        dsimp only [conResGeoFloor, mkR1, r]
        have hM2 : M - 2 = (M - 3) + 1 := by omega
        rw [hM2, pow_succ]
        have hDen : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≠ 0 := by positivity
        have hDenB : ((bdyLineHeight (v, w₁) : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hDen, hDenB] <;> ring
      rw [hFl0Eq]
      have hHGe : (RB2 : ℝ) ≤ (bdyLineHeight (v, w₁) : ℝ) := by exact_mod_cast hHgt.le
      have hH1Ge : (RB2 : ℝ) ≤ (bdyLineHeight (v, w₁) : ℝ) + 1 := by linarith
      have hFlNN := (conResGeoFloor_pos (by omega) r).le
      rw [slotWtAt_midSlot]
      split_ifs at hU1Card with hP
      · rw [if_pos hP]
        have h1 : (2 * (n : ℝ) / ((bdyLineHeight (v, w₁) : ℝ) + 1)) * (conResGeoFloor r / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) ≤
            2 * (1 / (RB2 : ℝ)) * conResGeoFloor r * (1 / (n : ℝ)) := by
          have hDen1 : (RB2 : ℝ) * (n : ℝ) ≤ ((bdyLineHeight (v, w₁) : ℝ) + 1) * ((n : ℝ) * Real.log (n : ℝ)) :=
            mul_le_mul hH1Ge (by nlinarith) hnPos.le (by positivity)
          have hDiv := div_le_div_of_nonneg_left (show 0 ≤ 2 * conResGeoFloor r by positivity)
            (mul_pos hRB2Pos hnPos) hDen1
          have hL : (2 * (n : ℝ) / ((bdyLineHeight (v, w₁) : ℝ) + 1)) * (conResGeoFloor r / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) =
              (2 * conResGeoFloor r) / (((bdyLineHeight (v, w₁) : ℝ) + 1) * ((n : ℝ) * Real.log (n : ℝ))) := by
            field_simp [hnPos.ne', (by linarith : Real.log (n : ℝ) ≠ 0), (show (bdyLineHeight (v, w₁) : ℝ) + 1 ≠ 0 by positivity)] <;> ring
          have hR : 2 * (1 / (RB2 : ℝ)) * conResGeoFloor r * (1 / (n : ℝ)) = (2 * conResGeoFloor r) / ((RB2 : ℝ) * (n : ℝ)) := by ring
          rw [hL, hR]; exact hDiv
        have hM := mul_le_mul_of_nonneg_right hU1Card (by positivity : 0 ≤ (2 * (n : ℝ) / ((bdyLineHeight (v, w₁) : ℝ) + 1)) * (conResGeoFloor r / ((n : ℝ) ^ 2 * Real.log (n : ℝ))))
        linarith [show 0 ≤ (1 / (RB2 : ℝ)) * conResGeoFloor r * (1 / (n : ℝ)) by positivity]
      · rw [if_neg hP]; rw [Nat.min_eq_right hLeRbdy] at hU1Card
        have hQNN : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i1)) := (Real.exp_pos _).le
        have hDiv : (96 * ((n : ℝ) / (bdyLineHeight (v, w₁) : ℝ))) * (2 * (n : ℝ) / ((bdyLineHeight (v, w₁) : ℝ) + 1)) / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
            192 * (1 / (RB2 : ℝ)) := by
          have hDen : (RB2 : ℝ) * (n : ℝ) ^ 2 ≤ (bdyLineHeight (v, w₁) : ℝ) * ((bdyLineHeight (v, w₁) : ℝ) + 1) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
            have h1 : (RB2 : ℝ) ≤ (bdyLineHeight (v, w₁) : ℝ) * ((bdyLineHeight (v, w₁) : ℝ) + 1) := by
              have hB1 : (1 : ℝ) ≤ (bdyLineHeight (v, w₁) : ℝ) + 1 := by linarith
              nlinarith
            exact mul_le_mul h1 (by nlinarith [sq_nonneg (n : ℝ)]) (sq_nonneg _) (by positivity)
          have hEqL : (96 * ((n : ℝ) / (bdyLineHeight (v, w₁) : ℝ))) * (2 * (n : ℝ) / ((bdyLineHeight (v, w₁) : ℝ) + 1)) / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) =
              (192 * (n : ℝ) ^ 2) / ((bdyLineHeight (v, w₁) : ℝ) * ((bdyLineHeight (v, w₁) : ℝ) + 1) * ((n : ℝ) ^ 2 * Real.log (n : ℝ))) := by
            field_simp [(by linarith : (bdyLineHeight (v, w₁) : ℝ) ≠ 0), (show (bdyLineHeight (v, w₁) : ℝ) + 1 ≠ 0 by positivity), hnPos.ne', (by linarith : Real.log (n : ℝ) ≠ 0)] <;> ring
          have hEqR : 192 * (1 / (RB2 : ℝ)) = (192 * (n : ℝ) ^ 2) / ((RB2 : ℝ) * (n : ℝ) ^ 2) := by field_simp [hnPos.ne', hRB2Pos.ne']
          rw [hEqL, hEqR]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
        have hM := mul_le_mul_of_nonneg_right hU1Card (by positivity : 0 ≤ (2 * (n : ℝ) / ((bdyLineHeight (v, w₁) : ℝ) + 1)) * (conResGeoFloor r / ((n : ℝ) ^ 2 * Real.log (n : ℝ))))
        have hM2 := mul_le_mul_of_nonneg_right hDiv (mul_nonneg hFlNN hQNN)
        have hEqA : 96 * ((n : ℝ) / (bdyLineHeight (v, w₁) : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i1)) *
            ((2 * (n : ℝ) / ((bdyLineHeight (v, w₁) : ℝ) + 1)) * (conResGeoFloor r / ((n : ℝ) ^ 2 * Real.log (n : ℝ)))) =
            ((96 * ((n : ℝ) / (bdyLineHeight (v, w₁) : ℝ))) * (2 * (n : ℝ) / ((bdyLineHeight (v, w₁) : ℝ) + 1)) / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) *
              (conResGeoFloor r * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i1))) := by ring
        linarith [mul_nonneg (show 0 ≤ (1 / (RB2 : ℝ)) * conResGeoFloor r by positivity) hQNN]
    have hStep := le_trans (le_trans hPartU1 (Finset.sum_le_sum hFibU1)) (by rw [Finset.sum_const, nsmul_eq_mul])
    have hWNN := Finset.prod_nonneg fun i (_ : i ∈ conFreeSlots (mkR1 (fun _ _ => false)) ∅) =>
      (slotWtAt_pos hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i).le
    have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFlRel (show 0 ≤ C_same by dsimp [C_same]; positivity)) hWNN
    have hEqP : C_same * (256 * (1 / (RB2 : ℝ)) * conResGeoFloor r * slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i1) *
        (∏ i ∈ conFreeSlots (mkR1 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i) =
        (256 * C_same) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by rw [← hProdEq]; ring
    have hC0 : 0 ≤ C_same := by dsimp [C_same]; positivity
    have hFlNN := (conResGeoFloor_pos (by omega) r).le
    have hWAll := Finset.prod_nonneg fun i (_ : i ∈ conFreeSlots r ∅) => (slotWtAt_pos hn M_dir RB2 k m_micro D₀ M P_old T.region i).le
    have hRem : 0 ≤ (3840 * C_same + 4096 * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by positivity
    have hSplit : (4096 * (C_same + C_w ^ M)) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i =
      (256 * C_same) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i +
      (3840 * C_same + 4096 * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by ring
    linarith [show (U1.card : ℝ) * (C_same * conResGeoFloor (mkR1 (fun _ _ => false)) *
        ∏ i ∈ conFreeSlots (mkR1 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i) =
      C_same * ((U1.card : ℝ) * conResGeoFloor (mkR1 (fun _ _ => false))) *
        ∏ i ∈ conFreeSlots (mkR1 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i by ring]
  · -- `R_bdy < bdyLineHeight (v, w₁)`: `min R_bdy h = R_bdy ≥ (1/2) n^{0.20 ε₀}`, crushes `n^{+0.005 ε₀}` from `card_conSeg_pin_any_le`!
    push Not at hLeRbdy
    set U2 := st.openSet ∩ primLinePts v w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region i2)
    have hL2 := hLive i2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r, ConResIdx.isPinnedSlot, i2, spineSlot]; omega,
      fun _ h => (Finset.notMem_empty _ h).elim⟩) (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [i2, spineSlot, midSlot] at this; omega)
    have hU2Card : (U2.card : ℝ) ≤ 96 * ((n : ℝ) / (R_bdy : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2)) := by
      have h := (open_primLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
        hvw hHgt (T.region i2) hL2.1 hL2.2).2
      change _ ≤ 96 * ((n : ℝ) / ((min R_bdy (bdyLineHeight (v, w₁)) : ℕ) : ℝ)) * _ at h
      rwa [Nat.min_eq_left hLeRbdy.le] at h
    let P_suf : Finset (Fin (M - 1)) := Finset.univ.filter fun j => (⟨j.1 + 1, by have := j.2; omega⟩ : Fin M) ∈ P_old
    let reg_suf : Fin (2 * (M - 1) + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => T.region ⟨i.1 + 2, by have := i.2; omega⟩
    have hPart2 : (F.card : ℝ) ≤ ∑ u₁ ∈ U1, ∑ u₂ ∈ U2.filter (fun u₂ => u₂ ≠ z),
        ((F.filter fun f => f i1 = u₁ ∧ f i2 = u₂).card : ℝ) := by
      have hSub : F ⊆ U1.biUnion fun u₁ => (U2.filter fun u₂ => u₂ ≠ z).biUnion fun u₂ => F.filter fun f => f i1 = u₁ ∧ f i2 = u₂ := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hf2On, hf1On⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, _, hfEnd⟩, hReg, _, _, _⟩
        have hu1 : f i1 ∈ U1 := by
          have hA := (isSlotActiveAt_midSlot st P_old ⟨0, by omega⟩ _).mp
            (hfAct i1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r, ConResIdx.isPinnedSlot, i1, midSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩))
          dsimp only [U1]; split_ifs with hP
          · rw [if_pos hP] at hA; exact Finset.mem_inter.mpr ⟨hA, hf1On⟩
          · rw [if_neg hP] at hA; exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hA, hf1On⟩, hReg i1 (by simp [r, ConResIdx.isPinnedSlot, i1, midSlot]; omega)⟩
        have hu2 : f i2 ∈ U2 :=
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(isSlotActiveAt_spineSlot st P_old _ _).mp
            (hfAct i2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r, ConResIdx.isPinnedSlot, i2, spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)), hf2On⟩,
            hReg i2 (by simp [r, ConResIdx.isPinnedSlot, i2, spineSlot]; omega)⟩
        have hNeZ : f i2 ≠ z := fun h => by have := congrArg Fin.val (hInj (h.trans hfEnd.symm)); dsimp [i2, spineSlot] at this; omega
        exact Finset.mem_biUnion.mpr ⟨_, hu1, Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨hu2, hNeZ⟩, Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩⟩
      have h1 : (F.card : ℝ) ≤ ∑ u₁ ∈ U1, (((U2.filter fun u₂ => u₂ ≠ z).biUnion fun u₂ => F.filter fun f => f i1 = u₁ ∧ f i2 = u₂).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      exact le_trans h1 (Finset.sum_le_sum fun _ _ => by exact_mod_cast Finset.card_biUnion_le)
    have hFib12 : ∀ u₁ ∈ U1, ∀ u₂ ∈ U2.filter (fun u₂ => u₂ ≠ z),
        ((F.filter fun f => f i1 = u₁ ∧ f i2 = u₂).card : ℝ) ≤
        (C_w ^ (M - 1)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2)) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i := fun u₁ _ u₂ hu₂ => by
      have hu2NP : u₂ ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hu₂).1).1).1
      have hu2Ne : u₂ ≠ z := (Finset.mem_filter.mp hu₂).2
      let sufOf : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → (Fin (2 * (M - 1) + 1) → Fin n × Fin n) :=
        fun f i => f ⟨i.1 + 2, by dsimp [r, ConResIdx.pathLen]; have := i.2; omega⟩
      have hInjS : Set.InjOn sufOf ((F.filter fun f => f i1 = u₁ ∧ f i2 = u₂) : Set _) := by
        intro f₁ hf₁ f₂ hf₂ hEq
        have h1 := Finset.mem_filter.mp hf₁; have h2 := Finset.mem_filter.mp hf₂
        have h1v := (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).2.2.1.2.1
        have h2v := (Finset.mem_filter.mp (Finset.mem_filter.mp h2.1).1).2.2.1.2.1
        dsimp only [r, ConResIdx.pathLen] at h1v h2v
        funext i
        by_cases h0 : i.1 = 0
        · have hiE : i = spineSlot (0 : Fin (M + 1)) := Fin.ext h0; rw [hiE, h1v, h2v]
        · by_cases h1i : i.1 = 1
          · have hiE : i = i1 := Fin.ext h1i; rw [hiE, h1.2.1, h2.2.1]
          · have hT := congrFun hEq ⟨i.1 - 2, by have := i.2; dsimp [r, ConResIdx.pathLen] at this; omega⟩; dsimp [sufOf] at hT
            have hIdx : (⟨i.1 - 2 + 2, by dsimp [r, ConResIdx.pathLen]; have := i.2; dsimp [r, ConResIdx.pathLen] at this; omega⟩ : Fin (2 * r.pathLen + 1)) = i := Fin.ext (by dsimp; omega)
            rwa [hIdx] at hT
      have hSubS : (F.filter fun f => f i1 = u₁ ∧ f i2 = u₂).image sufOf ⊆
          (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ (M - 1) u₂ z reg_suf).filter fun g =>
            (∀ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), IsSlotActiveAt st P_suf i (g i)) ∧ True := by
        intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfF, _, hf2⟩
        rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, _, _⟩
        unfold conResGeo at hfG
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, _, hfEnd⟩, hReg, _, hTrip, hDist⟩
        simp only [Finset.mem_filter]; refine ⟨?_, fun i hi => ?_, trivial⟩
        · unfold geoSegResFamily; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun x₁ x₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [sufOf] at this; omega),
            by dsimp only [sufOf, r, ConResIdx.pathLen]
               exact (congrArg f (Fin.ext (by dsimp [i2, spineSlot]))).trans hf2,
            by dsimp only [sufOf, r, ConResIdx.pathLen]
               exact (congrArg f (Fin.ext (by dsimp [spineSlot]; omega))).trans hfEnd,
            fun i _ hiL => hReg ⟨i.1 + 2, by dsimp [r, ConResIdx.pathLen]; have := i.2; omega⟩ (by dsimp only [r, ConResIdx.isPinnedSlot]; have := i.2; omega),
            fun j => by
              have hT := hTrip ⟨j.1 + 1, by dsimp [r, ConResIdx.pathLen]; have := j.2; omega⟩
              have e1 : spineSlot (⟨j.1 + 1, by dsimp [r, ConResIdx.pathLen]; have := j.2; omega⟩ : Fin r.pathLen).castSucc = ⟨(spineSlot j.castSucc).1 + 2, by dsimp [r, ConResIdx.pathLen]; have := j.2; change 2 * j.1 + 2 < 2 * M + 1; omega⟩ := Fin.ext (by change 2 * (j.1 + 1) = 2 * j.1 + 2; omega)
              have e2 : midSlot (⟨j.1 + 1, by dsimp [r, ConResIdx.pathLen]; have := j.2; omega⟩ : Fin r.pathLen) = ⟨(midSlot j).1 + 2, by dsimp [r, ConResIdx.pathLen]; have := j.2; change 2 * j.1 + 1 + 2 < 2 * M + 1; omega⟩ := Fin.ext (by change 2 * (j.1 + 1) + 1 = 2 * j.1 + 1 + 2; omega)
              have e3 : spineSlot (⟨j.1 + 1, by dsimp [r, ConResIdx.pathLen]; have := j.2; omega⟩ : Fin r.pathLen).succ = ⟨(spineSlot j.succ).1 + 2, by dsimp [r, ConResIdx.pathLen]; have := j.2; change 2 * (j.1 + 1) + 2 < 2 * M + 1; omega⟩ := Fin.ext (by change 2 * (j.1 + 1 + 1) = 2 * (j.1 + 1) + 2; omega)
              dsimp only [sufOf]; rw [e1, e2, e3] at hT; exact hT,
            fun j₁ j₂ hne => by
              have hD := hDist ⟨j₁.1 + 1, by dsimp [r, ConResIdx.pathLen]; have := j₁.2; omega⟩ ⟨j₂.1 + 1, by dsimp [r, ConResIdx.pathLen]; have := j₂.2; omega⟩
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              have e1 : spineSlot (⟨j₁.1 + 1, by dsimp [r, ConResIdx.pathLen]; have := j₁.2; omega⟩ : Fin r.pathLen).castSucc = ⟨(spineSlot j₁.castSucc).1 + 2, by dsimp [r, ConResIdx.pathLen]; have := j₁.2; change 2 * j₁.1 + 2 < 2 * M + 1; omega⟩ := Fin.ext (by change 2 * (j₁.1 + 1) = 2 * j₁.1 + 2; omega)
              have e2 : spineSlot (⟨j₁.1 + 1, by dsimp [r, ConResIdx.pathLen]; have := j₁.2; omega⟩ : Fin r.pathLen).succ = ⟨(spineSlot j₁.succ).1 + 2, by dsimp [r, ConResIdx.pathLen]; have := j₁.2; change 2 * (j₁.1 + 1) + 2 < 2 * M + 1; omega⟩ := Fin.ext (by change 2 * (j₁.1 + 1 + 1) = 2 * (j₁.1 + 1) + 2; omega)
              have e3 : spineSlot (⟨j₂.1 + 1, by dsimp [r, ConResIdx.pathLen]; have := j₂.2; omega⟩ : Fin r.pathLen).castSucc = ⟨(spineSlot j₂.castSucc).1 + 2, by dsimp [r, ConResIdx.pathLen]; have := j₂.2; change 2 * j₂.1 + 2 < 2 * M + 1; omega⟩ := Fin.ext (by change 2 * (j₂.1 + 1) = 2 * j₂.1 + 2; omega)
              have e4 : spineSlot (⟨j₂.1 + 1, by dsimp [r, ConResIdx.pathLen]; have := j₂.2; omega⟩ : Fin r.pathLen).succ = ⟨(spineSlot j₂.succ).1 + 2, by dsimp [r, ConResIdx.pathLen]; have := j₂.2; change 2 * (j₂.1 + 1) + 2 < 2 * M + 1; omega⟩ := Fin.ext (by change 2 * (j₂.1 + 1 + 1) = 2 * (j₂.1 + 1) + 2; omega)
              dsimp only [sufOf]; rw [e1, e2, e3, e4] at hD; exact hD⟩
        have hA := hfAct ⟨i.1 + 2, by dsimp [r, ConResIdx.pathLen]; have := i.2; omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
          by dsimp only [r, ConResIdx.isPinnedSlot]; have := (mem_filter_mp_any _ hi).2.2.1; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        have hIff : (∃ j ∈ P_suf, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1 + 2, by have := i.2; omega⟩ : Fin (2 * M + 1)) = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + 1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot]; omega)⟩
          · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
            exact ⟨⟨j.1 - 1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
        exact isSlotActiveAt_of_iff hIff hA
      have hSeg := card_conSeg_pin_any_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt
        hQSlLo hMomMicro hMomBdy (by omega) (le_trans (Nat.sub_le _ _) hMHi) hu2Ne hu2NP hzNP P_suf ∅ reg_suf
        (fun i hi hNP => by
          refine hLive ⟨i.1 + 2, by dsimp [r, ConResIdx.pathLen]; have := i.2; omega⟩ (mem_filter_mpr_any _ ⟨Finset.mem_univ _,
            by dsimp only [r, ConResIdx.isPinnedSlot]; have := (mem_filter_mp_any _ hi).2.2.1; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
          rintro ⟨j, hj, hEq⟩; apply hNP; have := congrArg Fin.val hEq; dsimp [midSlot] at this
          exact ⟨⟨j.1 - 1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩, Fin.ext (by dsimp [midSlot]; omega)⟩) (fun _ => u₂)
      simp only [Finset.card_empty, pow_zero, div_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true] at hSeg
      have hCLe := (Finset.card_image_of_injOn hInjS).symm.trans_le (Finset.card_le_card hSubS)
      exact le_trans (by exact_mod_cast hCLe) hSeg
    -- Product `(U1.card) * (U2.card) * n^{+0.005 ε₀} * ((n^2 ln n)^{M-1}/n^2) ≤ 4096 * (1 / RB2) * conResGeoFloor r * slotWt i1 * slotWt i2`!
    have hSaveR : ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) / (R_bdy : ℝ) ≤ 2 * (1 / (RB2 : ℝ)) := by
      rw [div_le_iff₀ hRPos]
      calc (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)
          = (n : ℝ) ^ (-(19 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((195 / 1000 : ℝ) * certEps0) := by
              rw [← Real.rpow_add hnPos]; congr 1; ring
        _ ≤ (1 / (RB2 : ℝ)) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := by
              have h1 : (n : ℝ) ^ (-(19 / 100 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
                rw [le_div_iff₀ hRB2Pos]
                calc (n : ℝ) ^ (-(19 / 100 : ℝ) * certEps0) * (RB2 : ℝ)
                    ≤ (n : ℝ) ^ (-(19 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) :=
                      mul_le_mul_of_nonneg_left hRB2Bound (by positivity)
                  _ = 1 := by rw [← Real.rpow_add hnPos]; simp
              exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)) (by positivity) (by positivity)
        _ ≤ 2 * (1 / (RB2 : ℝ)) * (R_bdy : ℝ) := by
              have h2R : (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ 2 * (R_bdy : ℝ) := by linarith [hRbdyLo]
              have hM := mul_le_mul_of_nonneg_left h2R (by positivity : (0 : ℝ) ≤ 1 / (RB2 : ℝ))
              linarith
    have hProdAll : slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i1 *
        slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i2 *
        (∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i) =
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
      let eSuf : Fin (2 * (M - 1) + 1) ↪ Fin (2 * M + 1) :=
        ⟨fun i => ⟨i.1 + 2, by have := i.2; omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have heSuf : ∀ i, eSuf i = ⟨i.1 + 2, by have := i.2; omega⟩ := fun _ => rfl
      have heSufv : ∀ i, (eSuf i).1 = i.1 + 2 := fun _ => rfl
      let S_suf : Finset (Fin (2 * M + 1)) := (segFreeSlots (∅ : Finset (Fin (M - 1)))).map eSuf
      have hES : ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i =
          ∏ i ∈ S_suf, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
        dsimp only [S_suf]; rw [Finset.prod_map]; refine Finset.prod_congr rfl fun i _ => ?_
        have hi2 : i.1 < 2 * (M - 1) + 1 := i.2
        change slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i =
          slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region ⟨i.1 + 2, by omega⟩
        unfold slotWtAt; dsimp only [reg_suf]; refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + 1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot]; omega)⟩
        · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
          exact ⟨⟨j.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
      have hNe12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2, midSlot, spineSlot] at this; omega
      have hNM2 : i2 ∉ S_suf := fun h => by
        rcases Finset.mem_map.mp h with ⟨a, ha, hEq⟩; have hv := congrArg Fin.val hEq; rw [heSufv] at hv; dsimp [i2, spineSlot] at hv; have ha0 := (Finset.mem_filter.mp ha).2.1; omega
      have hNM1 : i1 ∉ insert i2 S_suf := fun h => by
        rcases Finset.mem_insert.mp h with h12 | hS
        · exact hNe12 h12
        · rcases Finset.mem_map.mp hS with ⟨a, _, hEq⟩; have hv := congrArg Fin.val hEq; rw [heSufv] at hv; dsimp [i1, midSlot] at hv; omega
      have hIns : insert i1 (insert i2 S_suf) = conFreeSlots r ∅ := by
        ext x; constructor
        · intro hx; rcases Finset.mem_insert.mp hx with rfl | h2S
          · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp only [r, ConResIdx.isPinnedSlot, i1, midSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
          · rcases Finset.mem_insert.mp h2S with rfl | hS
            · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp only [r, ConResIdx.isPinnedSlot, i2, spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
            · rcases Finset.mem_map.mp hS with ⟨a, ha, rfl⟩
              have haL : a.1 ≠ 2 * (M - 1) := (mem_filter_mp_any _ ha).2.2.1
              exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp only [r, ConResIdx.isPinnedSlot]; rw [heSufv]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
        · intro hx; have hxNP := (mem_filter_mp_any _ hx).2.1; dsimp only [r, ConResIdx.isPinnedSlot] at hxNP
          have hx0 : x.1 ≠ 0 := (not_or.mp hxNP).1; have hxL : x.1 ≠ 2 * M := (not_or.mp hxNP).2
          by_cases h1 : x.1 = 1
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp [i1, midSlot]; exact h1)))
          · by_cases h2 : x.1 = 2
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp [i2, spineSlot]; exact h2)))))
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_map.mpr ⟨⟨x.1 - 2, by have := x.2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩,
                Fin.ext (by rw [heSufv]; dsimp; omega)⟩))))
      rw [hES, mul_assoc, ← hIns]
      calc _ = slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i1 *
              ∏ i ∈ insert i2 S_suf, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by rw [Finset.prod_insert hNM2]
        _ = _ := (Finset.prod_insert hNM1).symm
    have hU12Mul : (U1.card : ℝ) * (U2.card : ℝ) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) ≤
        9216 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i1 *
          slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i2 := by
      have hWt2 : slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i2 =
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2)) := slotWtAt_spineSlot _ _ _ _ _ _ _ _ _ _
      rw [hWt2, slotWtAt_midSlot]
      have hQ2NN : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2)) := (Real.exp_pos _).le
      split_ifs at hU1Card with hP
      · rw [if_pos hP]
        have h1 : (U1.card : ℝ) * (U2.card : ℝ) ≤ 96 * ((n : ℝ) / (R_bdy : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2)) := by
          have := mul_le_mul hU1Card hU2Card (Nat.cast_nonneg _) (by norm_num); linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hnPos ((5 / 1000 : ℝ) * certEps0)).le
        have h3 := mul_le_mul_of_nonneg_left hSaveR (mul_nonneg (show 0 ≤ 96 * (n : ℝ) by positivity) hQ2NN)
        have hEqL : 96 * ((n : ℝ) / (R_bdy : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2)) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) =
            96 * (n : ℝ) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) / (R_bdy : ℝ)) := by ring
        have hEqR : 96 * (n : ℝ) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2)) * (2 * (1 / (RB2 : ℝ))) =
            192 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2) * (1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2)) := by
          field_simp [hnPos.ne'] <;> ring
        have hLog1 : ((n : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) := by nlinarith [sq_nonneg (n : ℝ)]
        have hStep4 : 192 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2) * (1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2)) ≤
            9216 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2)) := by
          have hMul1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLog1 (show 0 ≤ 192 * (1 / (RB2 : ℝ)) by positivity)) (mul_nonneg (show 0 ≤ (1 : ℝ) / (n : ℝ) by positivity) hQ2NN)
          have hMulA : 192 * (1 / (RB2 : ℝ)) * (n : ℝ) ^ 2 * ((1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2))) =
              192 * (1 / (RB2 : ℝ)) * (n : ℝ) ^ 2 * (1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2)) := by ring
          have hMulB : 192 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2))) =
              192 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2)) := by ring
          have hPos : 0 ≤ (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2)) :=
            mul_nonneg (by positivity) hQ2NN
          linarith
        linarith
      · rw [if_neg hP]; rw [Nat.min_eq_left hLeRbdy.le] at hU1Card
        have hQ1NN : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i1)) := (Real.exp_pos _).le
        have hR1 : (1 : ℝ) ≤ (R_bdy : ℝ) := by exact_mod_cast (le_trans hRB2 hRB2LeR)
        have h1 := mul_le_mul hU1Card hU2Card (Nat.cast_nonneg _) (mul_nonneg (show 0 ≤ 96 * ((n : ℝ) / (R_bdy : ℝ)) by positivity) hQ1NN)
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hnPos ((5 / 1000 : ℝ) * certEps0)).le
        have hLog2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
          have hE2 : Real.exp 2 ≤ (n : ℝ) := by
            have h1 : Real.exp 1 ≤ (2.72 : ℝ) := le_trans Real.exp_one_lt_d9.le (by norm_num)
            have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            have h8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
            nlinarith [Real.exp_pos 1]
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hE2
        have hRGe1 : (n : ℝ) / (R_bdy : ℝ) * ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) ≤
            (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
          have h1 : (n : ℝ) / (R_bdy : ℝ) ≤ (n : ℝ) := div_le_self hnPos.le hR1
          have h2 : (n : ℝ) / (R_bdy : ℝ) * ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) =
              ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) / (R_bdy : ℝ)) := by ring
          rw [h2]
          calc ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) / (R_bdy : ℝ))
              ≤ (n : ℝ) * (n : ℝ) * (2 * (1 / (RB2 : ℝ))) :=
                mul_le_mul (mul_le_mul_of_nonneg_right h1 hnPos.le) hSaveR (by positivity) (by positivity)
            _ = (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * 2) := by ring
            _ ≤ (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLog2 (sq_nonneg _)) (by positivity)
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRGe1 (by norm_num : (0 : ℝ) ≤ 9216)) (mul_nonneg hQ1NN hQ2NN)
        have hEqL : 96 * ((n : ℝ) / (R_bdy : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i1)) *
            (96 * ((n : ℝ) / (R_bdy : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2))) *
            (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) =
            9216 * ((n : ℝ) / (R_bdy : ℝ) * ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
              (concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i1)) *
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2))) := by ring
        have hEqR : 9216 * ((1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ))) *
            (concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i1)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2))) =
            9216 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i1)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region i2)) := by ring
        linarith
    have hFlCmp : 10 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2))) ≤ conResGeoFloor r := by
      dsimp only [conResGeoFloor, r]
      have hAlg : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2)) =
          (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) := by
        conv_lhs => rw [← mul_div_assoc, ← pow_succ', show M - 1 + 1 = M by omega, show M = (M - 2) + 2 by omega, pow_add]
        field_simp [hnPos.ne'] <;> ring
      have hRHS : 500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
          (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 2) =
          (500 * (tauMax (4 * n ^ 2) : ℝ)) * ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2)) := by ring
      rw [hAlg, hRHS]
      exact mul_le_mul_of_nonneg_right (by linarith [hTau1]) (by positivity)
    have hSum : (F.card : ℝ) ≤ (U1.card : ℝ) * (U2.card : ℝ) *
        ((C_w ^ (M - 1)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2)) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i) := by
      refine le_trans hPart2 (le_trans (Finset.sum_le_sum fun u₁ hu₁ => ?_) (by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]))
      have hIn := le_trans (Finset.sum_le_sum fun u₂ hu₂ => hFib12 u₁ hu₁ u₂ hu₂) (by rw [Finset.sum_const, nsmul_eq_mul])
      exact le_trans hIn (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
        (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_pos_of_pos hnPos _).le) (by positivity))
          (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)))
    have hCwP : C_w ^ (M - 1) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
    have hWNN := Finset.prod_nonneg fun i (_ : i ∈ segFreeSlots (∅ : Finset (Fin (M - 1)))) =>
      (slotWtAt_pos hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i).le
    have hStep1 := mul_le_mul_of_nonneg_right hU12Mul
      (mul_nonneg (show 0 ≤ C_w ^ (M - 1) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) by positivity) hWNN)
    have hEqA : (U1.card : ℝ) * (U2.card : ℝ) *
        (C_w ^ (M - 1) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i) =
        ((U1.card : ℝ) * (U2.card : ℝ) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
        (C_w ^ (M - 1) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i) := by ring
    have hEqB : (9216 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i1 *
          slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i2) *
        (C_w ^ (M - 1) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf reg_suf i) =
        ((9216 / 10 : ℝ) * C_w ^ (M - 1)) * (1 / (RB2 : ℝ)) *
          (10 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2))) *
          ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by rw [← hProdAll]; ring
    have hC9 : (9216 / 10 : ℝ) * C_w ^ (M - 1) ≤ 4096 * C_w ^ M := by
      linarith [mul_le_mul_of_nonneg_left hCwP (by norm_num : (0 : ℝ) ≤ 9216 / 10), pow_nonneg (by linarith : 0 ≤ C_w) M]
    have hStep2 : ((9216 / 10 : ℝ) * C_w ^ (M - 1)) * (1 / (RB2 : ℝ)) *
        (10 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / (n : ℝ) ^ 2))) *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i ≤
        (4096 * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hC9 (by positivity))
        hFlCmp (by positivity) (by positivity)) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
    have hC0 : 0 ≤ C_same := by dsimp [C_same]; positivity
    have hFlNN := (conResGeoFloor_pos (by omega) r).le
    have hWAll := Finset.prod_nonneg fun i (_ : i ∈ conFreeSlots r ∅) => (slotWtAt_pos hn M_dir RB2 k m_micro D₀ M P_old T.region i).le
    rw [hEqA] at hSum; rw [hEqB] at hStep1
    have hRem : 0 ≤ (4096 * C_same) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by positivity
    have hSplit : (4096 * (C_same + C_w ^ M)) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i =
      (4096 * C_same) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i +
      (4096 * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by ring
    linarith

set_option maxHeartbeats 2400000 in
/-- Helper: `tier1 L₁ z` collinear last-triple peel (`f (2M-4), f (2M-3) ∈ primLinePts z w₁`) into
    **same-`M` `ConResIdx.tier2 L₁ (z, w₁)`** (when `h(z, w₁) ≤ R_bdy`) or `card_conSeg_pin_any_le` (when `h(z, w₁) > R_bdy`)! -/
lemma card_tier1_colLast_sameM_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hConSame : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (L₁ : Band3BdyLineIdx n) (z : Fin n × Fin n)
    (T : Band3PathTemplateRes certScheduleBaseActual.R0 M_dir m_micro D₀ (M - 1))
    (hL1Live : (st.placed ∩ bdyLinePts L₁).card < 2)
    (P_old : Finset (Fin (M - 1)))
    (hLive : ∀ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) L₁ z T) ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (T.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (T.region i)))
    (w₁ : Fin n × Fin n) (hzw : z ≠ w₁) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_w : ℝ := max 64 C_stk1
    let C_same : ℝ := (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1)
    let r := ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ z T
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f (spineSlot (⟨M - 2, by have := le_trans certScheduleBaseActual.Maux_ge_60 hMLo; omega⟩ : Fin ((M - 1) + 1))) ∈ primLinePts z w₁ ∧
        f (midSlot (⟨M - 2, by have := le_trans certScheduleBaseActual.Maux_ge_60 hMLo; omega⟩ : Fin (M - 1))) ∈ primLinePts z w₁).card : ℝ) ≤
      (600000 * (C_same + C_w ^ M)) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
  intro hn p D C_w C_same r
  have hM60 : 60 ≤ M := le_trans p.Maux_ge_60 hMLo
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hRPos : (0 : ℝ) < (R_bdy : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hRB2 hRB2LeR)
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLog2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE2 : Real.exp 2 ≤ (n : ℝ) := by
      have h1 : Real.exp 1 ≤ (2.72 : ℝ) := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
      nlinarith [Real.exp_pos 1]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hE2
  have hTau1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := one_le_tauMax_of_pos (by nlinarith)
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  let iEnd2 : Fin (2 * (M - 1) + 1) := spineSlot ⟨M - 2, by omega⟩
  let iMidL : Fin (2 * (M - 1) + 1) := midSlot ⟨M - 2, by omega⟩
  set F := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
    f iEnd2 ∈ primLinePts z w₁ ∧ f iMidL ∈ primLinePts z w₁
  change (F.card : ℝ) ≤ _
  by_cases hFEmp : F = ∅
  · rw [hFEmp, Finset.card_empty, Nat.cast_zero]
    have hFl := (conResGeoFloor_pos (by omega) r).le
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFEmp
  have hValL1 : IsValidBdyLine RB2 R_bdy L₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.1.1
  have hHgt : RB2 < bdyLineHeight (z, w₁) := by
    rcases Finset.mem_filter.mp hf₀ with ⟨hfG, _, hfEOn, _⟩
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, _, hfEnd, _⟩, _, _, hTrip, _⟩
    have hTL := (hTrip ⟨M - 2, by dsimp [r, ConResIdx.pathLen]; omega⟩).2
    dsimp only [r, ConResIdx.pathLen] at hTL hfEnd
    have hSpLast : spineSlot (⟨M - 2, by omega⟩ : Fin (M - 1)).succ = spineSlot (Fin.last (M - 1)) :=
      Fin.ext (by simp [spineSlot]; omega)
    have hSpC : spineSlot (⟨M - 2, by omega⟩ : Fin (M - 1)).castSucc = iEnd2 :=
      Fin.ext (by dsimp [iEnd2, spineSlot])
    rw [hSpC, hSpLast, hfEnd] at hTL
    have hNe : z ≠ f₀ iEnd2 := fun h => by
      have := congrArg Fin.val (hInj (hfEnd.trans h)); dsimp [iEnd2, spineSlot] at this; omega
    have hzOn : z ∈ primLinePts z w₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold Collinear; ring⟩
    have hEq := bdyLineHeight_eq_of_two_on_primLinePts hzw hNe hzOn hfEOn
    rw [bdyLineHeight_symm] at hTL; omega
  have hNotClosed : (st.placed ∩ bdyLinePts (z, w₁)).card < 2 := by
    by_contra hGe
    have h2 : 2 ≤ (st.placed ∩ bdyLinePts (z, w₁)).card := not_lt.mp hGe
    have hEmp := openSet_inter_bdyLinePts_empty_of_closed hInv hzw h2
    rcases Finset.mem_filter.mp hf₀ with ⟨_, hfAct, hfEOn, _⟩
    have hfEOp : f₀ iEnd2 ∈ st.openSet :=
      (isSlotActiveAt_spineSlot st P_old _ _).mp (hfAct iEnd2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [r, ConResIdx.isPinnedSlot, iEnd2, spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩))
    have hMem : f₀ iEnd2 ∈ st.openSet ∩ bdyLinePts (z, w₁) := Finset.mem_inter.mpr ⟨hfEOp, hfEOn⟩
    rw [hEmp] at hMem; exact Finset.notMem_empty _ hMem
  let U1 : Finset (Fin n × Fin n) :=
    if (⟨M - 2, by omega⟩ : Fin (M - 1)) ∈ P_old then st.placed ∩ primLinePts z w₁
    else st.openSet ∩ primLinePts z w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region iMidL)
  have hU1Card : (U1.card : ℝ) ≤
      (if (⟨M - 2, by omega⟩ : Fin (M - 1)) ∈ P_old then 1
       else 96 * ((n : ℝ) / ((min R_bdy (bdyLineHeight (z, w₁)) : ℕ) : ℝ)) *
         concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iMidL))) := by
    dsimp only [U1]; split_ifs with hP
    · have : (st.placed ∩ primLinePts z w₁).card ≤ 1 := by rw [← bdyLinePts_eq_primLinePts (z, w₁)]; omega
      exact_mod_cast this
    · have hLM := hLive iMidL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r, ConResIdx.isPinnedSlot, iMidL, midSlot]; omega,
        fun _ h => (Finset.notMem_empty _ h).elim⟩) (by rintro ⟨j, hj, hEq⟩; apply hP; convert hj using 1; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp [iMidL, midSlot] at this; dsimp; omega))
      exact (open_primLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
        hzw hHgt (T.region iMidL) hLM.1 hLM.2).2
  have hPartU1 : (F.card : ℝ) ≤ ∑ u₁ ∈ U1, ((F.filter fun f => f iMidL = u₁).card : ℝ) := by
    have hSub : F ⊆ U1.biUnion fun u₁ => F.filter fun f => f iMidL = u₁ := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _, hfMOn⟩
      have hReg := (Finset.mem_filter.mp hfG).2.2.2.1 iMidL (by simp [r, ConResIdx.isPinnedSlot, iMidL, midSlot]; omega)
      have hA := (isSlotActiveAt_midSlot st P_old ⟨M - 2, by omega⟩ _).mp
        (hfAct iMidL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r, ConResIdx.isPinnedSlot, iMidL, midSlot]; omega,
          fun _ h => (Finset.notMem_empty _ h).elim⟩))
      refine Finset.mem_biUnion.mpr ⟨f iMidL, ?_, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
      dsimp only [U1]; split_ifs with hP
      · rw [if_pos hP] at hA; exact Finset.mem_inter.mpr ⟨hA, hfMOn⟩
      · rw [if_neg hP] at hA; exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hA, hfMOn⟩, hReg⟩
    exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
  by_cases hLeRbdy : bdyLineHeight (z, w₁) ≤ R_bdy
  · -- SAME-`M` `ConResIdx.tier2 L₁ (z, w₁)` peel via `hConSame`!
    have hValL2 : IsValidBdyLine RB2 R_bdy (z, w₁) := ⟨hzw, hHgt, hLeRbdy⟩
    let P_pre : Finset (Fin (M - 2)) := Finset.univ.filter fun j => (⟨j.1, by have := j.2; omega⟩ : Fin (M - 1)) ∈ P_old
    let reg_pre : Fin (2 * (M - 2) + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => T.region ⟨i.1, by have := i.2; omega⟩
    let preOf : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → (Fin (2 * (M - 2) + 1) → Fin n × Fin n) :=
      fun f i => f ⟨i.1, by dsimp [r, ConResIdx.pathLen]; have := i.2; omega⟩
    let SigAssign := Fin (2 * (M - 2) + 1) → Band1StateSig p.R0
    let mkR2 : SigAssign → ConResIdx n p.R0 M_dir m_micro D₀ M := fun τ =>
      ConResIdx.tier2 L₁ (z, w₁) { midPlaced := fun j => decide (j ∈ P_pre), region := reg_pre, sig := τ }
    have hFibU1 : ∀ u₁ ∈ U1, ((F.filter fun f => f iMidL = u₁).card : ℝ) ≤
        C_same * conResGeoFloor (mkR2 (fun _ _ => false)) *
          ∏ i ∈ conFreeSlots (mkR2 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i := fun u₁ _ => by
      have hInjP : Set.InjOn preOf ((F.filter fun f => f iMidL = u₁) : Set _) := by
        intro f₁ hf₁ f₂ hf₂ hEq
        have h1 := Finset.mem_filter.mp hf₁; have h2 := Finset.mem_filter.mp hf₂
        have h1z := (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).2.2.1.2.2.1
        have h2z := (Finset.mem_filter.mp (Finset.mem_filter.mp h2.1).1).2.2.1.2.2.1
        dsimp only [r, ConResIdx.pathLen] at h1z h2z
        funext i
        by_cases hLt : i.1 < 2 * (M - 2) + 1
        · have := congrFun hEq ⟨i.1, hLt⟩; simpa [preOf] using this
        · by_cases hM : i.1 = 2 * (M - 2) + 1
          · have hiE : i = iMidL := Fin.ext (by dsimp [iMidL, midSlot]; omega); rw [hiE, h1.2, h2.2]
          · have hiE : i = spineSlot (Fin.last (M - 1)) := Fin.ext (by dsimp [spineSlot]; have := i.2; dsimp [r, ConResIdx.pathLen] at this; omega); rw [hiE, h1z, h2z]
      have hSubP : (F.filter fun f => f iMidL = u₁).image preOf ⊆
          (Finset.univ : Finset SigAssign).biUnion fun τ =>
            (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (mkR2 τ)).filter
              (IsBand3StateValidRes (mkR2 τ).template (mkR2 τ).isPinnedSlot st) := by
        intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hf).1 with ⟨hfG, hfAct, hfEOn, _⟩
        unfold conResGeo at hfG
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, h0L1, hfEnd, hNoL1⟩, hReg, hR0Pair, hTrip, hDist⟩
        let τ₀ : SigAssign := fun i => siteStateSig st (preOf f i)
        refine Finset.mem_biUnion.mpr ⟨τ₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · refine mem_filter_mpr_any _ ⟨Finset.mem_univ _, fun x₁ x₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [preOf] at this; omega),
            ⟨hValL1, hValL2,
             by dsimp only [preOf, mkR2, r, ConResIdx.pathLen]
                exact (congrArg f (Fin.ext (by dsimp [spineSlot]))).symm ▸ h0L1,
             by rw [bdyLinePts_eq_primLinePts]; dsimp only [preOf, mkR2, r, ConResIdx.pathLen]
                exact (congrArg f (Fin.ext (by dsimp [iEnd2, spineSlot]))).symm ▸ hfEOn,
             fun j => ⟨by
              have hj2 : j.1 < M - 2 := j.2
              have hN := hNoL1 ⟨j.1, by omega⟩
              have e1 : spineSlot (⟨j.1, by omega⟩ : Fin (M - 1)).castSucc = ⟨(spineSlot j.castSucc).1, by dsimp [spineSlot]; omega⟩ := Fin.ext (by dsimp [spineSlot])
              have e2 : spineSlot (⟨j.1, by omega⟩ : Fin (M - 1)).succ = ⟨(spineSlot j.succ).1, by dsimp [spineSlot]; omega⟩ := Fin.ext (by dsimp [spineSlot])
              dsimp only [preOf]; dsimp only [r, ConResIdx.pathLen] at hN ⊢; rw [e1, e2] at hN; exact hN,
              by
              have hj2 : j.1 < M - 2 := j.2
              rintro ⟨h1L, h2L⟩
              rw [bdyLinePts_eq_primLinePts] at h1L h2L
              have hDL := hDist ⟨M - 2, by dsimp [r, ConResIdx.pathLen]; omega⟩ ⟨j.1, by dsimp [r, ConResIdx.pathLen]; omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              have hSpL : spineSlot (⟨M - 2, by omega⟩ : Fin (M - 1)).succ = spineSlot (Fin.last (M - 1)) := Fin.ext (by dsimp [spineSlot]; omega)
              have hSpC : spineSlot (⟨M - 2, by omega⟩ : Fin (M - 1)).castSucc = iEnd2 := Fin.ext (by dsimp [iEnd2, spineSlot])
              have hzwZ : Process.toZ z ≠ Process.toZ w₁ := fun h => hzw (toZ_injective h)
              have hColFrom : ∀ x : Fin n × Fin n, x ∈ primLinePts z w₁ →
                  Collinear (Process.toZ (f iEnd2)) (Process.toZ z) (Process.toZ x) := fun x hx => by
                have h1 := (Finset.mem_filter.mp hfEOn).2; have h2 := (Finset.mem_filter.mp hx).2
                exact (collinear_symm_123 (collinear_trans_of_ne hzwZ h1 h2)).1
              dsimp only [r, ConResIdx.pathLen] at hDL hfEnd
              have ej1 : spineSlot (⟨j.1, by omega⟩ : Fin (M - 1)).castSucc = ⟨(spineSlot j.castSucc).1, by omega⟩ := Fin.ext (by dsimp [spineSlot])
              have ej2 : spineSlot (⟨j.1, by omega⟩ : Fin (M - 1)).succ = ⟨(spineSlot j.succ).1, by omega⟩ := Fin.ext (by dsimp [spineSlot])
              rw [hSpC, hSpL, hfEnd, ej1, ej2] at hDL
              rcases hDL with hN | hN
              · exact hN (hColFrom _ h1L)
              · exact hN (hColFrom _ h2L)⟩⟩,
            fun i _ => by
              have hi2 : i.1 < 2 * (M - 2) + 1 := i.2
              exact hReg ⟨i.1, by dsimp [r, ConResIdx.pathLen]; omega⟩ (by dsimp only [r, ConResIdx.isPinnedSlot]; omega),
            fun x₁ x₂ hne _ => by
              have hx1 : x₁.1 < 2 * (M - 2) + 1 := x₁.2
              have hx2 : x₂.1 < 2 * (M - 2) + 1 := x₂.2
              exact hR0Pair ⟨x₁.1, by dsimp [r, ConResIdx.pathLen]; omega⟩ ⟨x₂.1, by dsimp [r, ConResIdx.pathLen]; omega⟩
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                (by dsimp only [r, ConResIdx.isPinnedSlot]; omega),
            fun j => by
              have hj2 : j.1 < M - 2 := j.2
              have hT := hTrip ⟨j.1, by dsimp [r, ConResIdx.pathLen]; omega⟩
              have e1 : spineSlot (⟨j.1, by dsimp [r, ConResIdx.pathLen]; omega⟩ : Fin r.pathLen).castSucc = ⟨(spineSlot j.castSucc).1, by change 2 * j.1 < 2 * (M - 1) + 1; omega⟩ := Fin.ext rfl
              have e2 : midSlot (⟨j.1, by dsimp [r, ConResIdx.pathLen]; omega⟩ : Fin r.pathLen) = ⟨(midSlot j).1, by change 2 * j.1 + 1 < 2 * (M - 1) + 1; omega⟩ := Fin.ext rfl
              have e3 : spineSlot (⟨j.1, by dsimp [r, ConResIdx.pathLen]; omega⟩ : Fin r.pathLen).succ = ⟨(spineSlot j.succ).1, by change 2 * (j.1 + 1) < 2 * (M - 1) + 1; omega⟩ := Fin.ext rfl
              dsimp only [preOf]; rw [e1, e2, e3] at hT; exact hT,
            fun j₁ j₂ hne => by
              have hj1 : j₁.1 < M - 2 := j₁.2
              have hj2 : j₂.1 < M - 2 := j₂.2
              have hD := hDist ⟨j₁.1, by dsimp [r, ConResIdx.pathLen]; omega⟩ ⟨j₂.1, by dsimp [r, ConResIdx.pathLen]; omega⟩
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              have e1 : spineSlot (⟨j₁.1, by dsimp [r, ConResIdx.pathLen]; omega⟩ : Fin r.pathLen).castSucc = ⟨(spineSlot j₁.castSucc).1, by change 2 * j₁.1 < 2 * (M - 1) + 1; omega⟩ := Fin.ext rfl
              have e2 : spineSlot (⟨j₁.1, by dsimp [r, ConResIdx.pathLen]; omega⟩ : Fin r.pathLen).succ = ⟨(spineSlot j₁.succ).1, by change 2 * (j₁.1 + 1) < 2 * (M - 1) + 1; omega⟩ := Fin.ext rfl
              have e3 : spineSlot (⟨j₂.1, by dsimp [r, ConResIdx.pathLen]; omega⟩ : Fin r.pathLen).castSucc = ⟨(spineSlot j₂.castSucc).1, by change 2 * j₂.1 < 2 * (M - 1) + 1; omega⟩ := Fin.ext rfl
              have e4 : spineSlot (⟨j₂.1, by dsimp [r, ConResIdx.pathLen]; omega⟩ : Fin r.pathLen).succ = ⟨(spineSlot j₂.succ).1, by change 2 * (j₂.1 + 1) < 2 * (M - 1) + 1; omega⟩ := Fin.ext rfl
              dsimp only [preOf]; rw [e1, e2, e3, e4] at hD; exact hD⟩
        · refine ⟨fun i _ hPl => by
            have hi2 : i.1 < 2 * (M - 2) + 1 := i.2
            have hA := hfAct ⟨i.1, by dsimp [r, ConResIdx.pathLen]; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp only [r, ConResIdx.isPinnedSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            dsimp only [r, ConResIdx.pathLen] at hA
            unfold Band3PathTemplateRes.isPlaced at hPl; split_ifs at hPl with hOdd
            have hjM : (⟨i.1 / 2, by omega⟩ : Fin (M - 1)) ∈ P_old := by
              dsimp only [mkR2, ConResIdx.template] at hPl
              exact (Finset.mem_filter.mp (of_decide_eq_true_any _ hPl)).2
            unfold IsSlotActiveAt at hA
            rwa [if_pos ⟨⟨i.1 / 2, by omega⟩, hjM, Fin.ext (by dsimp [midSlot]; omega)⟩] at hA,
           fun i _ hOp => by
            have hi2 : i.1 < 2 * (M - 2) + 1 := i.2
            have hA := hfAct ⟨i.1, by dsimp [r, ConResIdx.pathLen]; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp only [r, ConResIdx.isPinnedSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            dsimp only [r, ConResIdx.pathLen] at hA
            have hNO : ¬ ∃ j ∈ P_old, (⟨i.1, by omega⟩ : Fin (2 * (M - 1) + 1)) = midSlot j := by
              rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
              unfold Band3PathTemplateRes.isPlaced at hOp; rw [dif_pos (by omega)] at hOp
              have hjS : (⟨i.1 / 2, by omega⟩ : Fin (M - 2)) ∈ P_pre :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩
              dsimp only [mkR2, ConResIdx.template] at hOp; exact (fun {P : Prop} (inst : Decidable P) (h : @decide P inst = false) => @of_decide_eq_false P inst h) _ hOp hjS
            unfold IsSlotActiveAt at hA; rw [if_neg hNO] at hA; exact ⟨hA, rfl⟩⟩
      have hPerTau : ∀ τ : SigAssign,
          (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (mkR2 τ)).filter
              (IsBand3StateValidRes (mkR2 τ).template (mkR2 τ).isPinnedSlot st)).card : ℝ) ≤
          C_con * (600 * (24 : ℝ) ^ M + 1) * conResGeoFloor (mkR2 (fun _ _ => false)) *
            ∏ i ∈ conFreeSlots (mkR2 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i := fun τ => by
        have hCnt : (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (mkR2 τ)).filter
              (IsBand3StateValidRes (mkR2 τ).template (mkR2 τ).isPinnedSlot st)).card : ℝ) =
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (mkR2 τ) st := by
          unfold conResRawCount band3PathCountRes conResGeo
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hCnt]
        have hLive2 : ∀ i ∈ (mkR2 τ).freeOpenSlots,
            paperRefinedCellIsLive p.R0 (band3RegionResCell ((mkR2 τ).template.region i)) ∧
            k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell ((mkR2 τ).template.region i)) := fun i hi => by
          have hi2 : i.1 < 2 * (M - 2) + 1 := i.2
          have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          refine hLive ⟨i.1, by dsimp [r, ConResIdx.pathLen]; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp only [r, ConResIdx.isPinnedSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
          rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
          unfold Band3PathTemplateRes.isPlaced at hF; rw [dif_pos (by omega)] at hF
          have hjS : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin (M - 2)) ∈ P_pre :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hj using 1; exact Fin.ext (by dsimp; omega)⟩
          dsimp only [mkR2, ConResIdx.template] at hF; exact (fun {P : Prop} (inst : Decidable P) (h : @decide P inst = false) => @of_decide_eq_false P inst h) _ hF hjS
        have hCon2 := hConSame (mkR2 τ) hLive2 ⟨hL1Live, hNotClosed⟩
        have hGeoLe := (card_conResGeo_bounds hn8 p.R0 M_dir RB2 R_bdy hRB2 (le_trans hRB2LeR hRLeN) hm D₀ M (by omega) (mkR2 τ)).1
        have hProd2 : (∏ _i ∈ (mkR2 τ).template.placedSlots, (1 : ℝ) / (n : ℝ)) *
            (∏ i ∈ (mkR2 τ).freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell ((mkR2 τ).template.region i))) =
            ∏ i ∈ conFreeSlots (mkR2 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i := by
          have hPart : conFreeSlots (mkR2 τ) ∅ = (mkR2 τ).template.placedSlots ∪ (mkR2 τ).freeOpenSlots := by
            ext i; simp only [conFreeSlots, ConResIdx.freeOpenSlots, Band3PathTemplateRes.placedSlots,
              Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.notMem_empty, false_implies, implies_true, and_true]
            dsimp only [mkR2, ConResIdx.isPinnedSlot]
            cases hP' : (mkR2 τ).template.isPlaced i <;> simp
          have hD : Disjoint (mkR2 τ).template.placedSlots (mkR2 τ).freeOpenSlots := by
            rw [Finset.disjoint_left]; intro i h1 h2
            have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
            rw [a1] at a2; exact Bool.noConfusion a2
          have hCfEq : conFreeSlots (mkR2 τ) ∅ = conFreeSlots (mkR2 (fun _ _ => false)) ∅ := rfl
          rw [← hCfEq, hPart]
          calc (∏ _i ∈ (mkR2 τ).template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                  (∏ i ∈ (mkR2 τ).freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell ((mkR2 τ).template.region i)))
              = (∏ i ∈ (mkR2 τ).template.placedSlots, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i) *
                (∏ i ∈ (mkR2 τ).freeOpenSlots, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i) := by
                  congr 1
                  · refine Finset.prod_congr rfl fun i hi => ?_
                    have hi2 : i.1 < 2 * (M - 2) + 1 := i.2
                    have hPl := (Finset.mem_filter.mp hi).2; unfold slotWtAt
                    unfold Band3PathTemplateRes.isPlaced at hPl; split_ifs at hPl with hOdd
                    dsimp only [mkR2, ConResIdx.template] at hPl
                    have hMem : (⟨i.1 / 2, by omega⟩ : Fin (M - 2)) ∈ P_pre := (fun {P : Prop} (inst : Decidable P) (h : @decide P inst = true) => @of_decide_eq_true P inst h) _ hPl
                    rw [if_pos ⟨⟨i.1 / 2, by omega⟩, hMem, Fin.ext (by dsimp [midSlot]; omega)⟩]
                  · refine Finset.prod_congr rfl fun i hi => ?_
                    have hOp := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2; unfold slotWtAt
                    rw [if_neg (by
                      rintro ⟨j, hj, rfl⟩
                      dsimp only [mkR2, ConResIdx.template] at hOp
                      unfold Band3PathTemplateRes.isPlaced at hOp
                      rw [dif_pos (by dsimp [midSlot]; omega)] at hOp
                      have hj' : (⟨(midSlot j).1 / 2, by have := j.2; dsimp [midSlot]; omega⟩ : Fin (M - 2)) ∈ P_pre := by
                        convert hj using 1; exact Fin.ext (by dsimp [midSlot]; omega)
                      exact of_decide_eq_false_any _ hOp hj')]; rfl
            _ = ∏ i ∈ (mkR2 τ).template.placedSlots ∪ (mkR2 τ).freeOpenSlots,
                  slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i :=
                  (Finset.prod_union hD).symm.trans (Finset.prod_congr (by ext x; simp only [Finset.mem_union]) fun _ _ => rfl)
        have hScLe : conResVScale hn M_dir RB2 R_bdy hm D₀ (mkR2 τ) k ≤
            (600 * (24 : ℝ) ^ M + 1) * conResGeoFloor (mkR2 (fun _ _ => false)) *
              ∏ i ∈ conFreeSlots (mkR2 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i := by
          have hFlEq : conResGeoFloor (mkR2 τ) = conResGeoFloor (mkR2 (fun _ _ => false)) := rfl
          rw [hFlEq] at hGeoLe
          unfold conResVScale; rw [mul_assoc, hProd2]
          exact mul_le_mul_of_nonneg_right (by linarith) (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
        have hM := mul_le_mul_of_nonneg_left hScLe hCcon; linarith
      have hCardSig : (Fintype.card SigAssign : ℝ) ≤ (2 : ℝ) ^ (D * (2 * M + 1)) := by
        have h1 : Fintype.card SigAssign = (2 ^ D) ^ (2 * (M - 2) + 1) := by
          dsimp only [SigAssign, Band1StateSig, D]; rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [h1, ← pow_mul]; push_cast; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by omega))
      have hU : ((F.filter fun f => f iMidL = u₁).card : ℝ) ≤
          (Fintype.card SigAssign : ℝ) * (C_con * (600 * (24 : ℝ) ^ M + 1) * conResGeoFloor (mkR2 (fun _ _ => false)) *
            ∏ i ∈ conFreeSlots (mkR2 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i) := by
        have h0 : ((F.filter fun f => f iMidL = u₁).card : ℝ) ≤ ∑ τ : SigAssign,
            (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (mkR2 τ)).filter
              (IsBand3StateValidRes (mkR2 τ).template (mkR2 τ).isPinnedSlot st)).card : ℝ) := by
          have := le_trans ((Finset.card_image_of_injOn hInjP).symm.trans_le (Finset.card_le_card hSubP)) Finset.card_biUnion_le
          exact_mod_cast this
        exact le_trans (le_trans h0 (Finset.sum_le_sum fun τ _ => hPerTau τ)) (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
      have hM := mul_le_mul_of_nonneg_right hCardSig (mul_nonneg (mul_nonneg (show 0 ≤ C_con * (600 * (24 : ℝ) ^ M + 1) by positivity)
        (conResGeoFloor_pos (by omega) (mkR2 (fun _ _ => false))).le)
        (Finset.prod_nonneg fun i (_ : i ∈ conFreeSlots (mkR2 (fun _ _ => false)) ∅) => (slotWtAt_pos hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i).le))
      exact le_trans (le_trans hU hM) (le_of_eq (by dsimp only [C_same]; ring))
    have hProdEq : slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region iMidL *
        (∏ i ∈ conFreeSlots (mkR2 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i) =
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
      let ePre : Fin (2 * (M - 2) + 1) ↪ Fin (2 * (M - 1) + 1) :=
        ⟨fun i => ⟨i.1, by have := i.2; omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; exact this)⟩
      have hePre : ∀ i, ePre i = ⟨i.1, by have := i.2; omega⟩ := fun _ => rfl
      have hePrev : ∀ i, (ePre i).1 = i.1 := fun _ => rfl
      let S_pre : Finset (Fin (2 * (M - 1) + 1)) := (conFreeSlots (mkR2 (fun _ _ => false)) ∅).map ePre
      have hEP : ∏ i ∈ conFreeSlots (mkR2 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i =
          ∏ i ∈ S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
        have hPM : ∏ i ∈ S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i =
            ∏ i ∈ conFreeSlots (mkR2 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region (ePre i) :=
          Finset.prod_map _ ePre _
        rw [hPM]; refine Finset.prod_congr rfl fun i _ => ?_
        have hi2 : i.1 < 2 * (M - 2) + 1 := i.2
        change slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i =
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region ⟨i.1, by omega⟩
        unfold slotWtAt; dsimp only [reg_pre]; refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot])⟩
        · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
          exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
      have hNM : iMidL ∉ S_pre := fun h => by
        rcases Finset.mem_map.mp h with ⟨a, _, hEq⟩; have hv := congrArg Fin.val hEq; rw [hePrev] at hv; dsimp [iMidL, midSlot] at hv; have ha2 := a.2; omega
      have hIns : insert iMidL S_pre = conFreeSlots r ∅ := by
        ext x; constructor
        · intro hx; rcases Finset.mem_insert.mp hx with rfl | hS
          · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp only [r, ConResIdx.isPinnedSlot, iMidL, midSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
          · rcases Finset.mem_map.mp hS with ⟨a, _, rfl⟩
            exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp only [r, ConResIdx.isPinnedSlot]; rw [hePrev]; have ha2 := a.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
        · intro hx; have hxL := (mem_filter_mp_any _ hx).2.1; dsimp only [r, ConResIdx.isPinnedSlot] at hxL
          by_cases hM : x.1 = 2 * (M - 2) + 1
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp [iMidL, midSlot]; exact hM)))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_map.mpr ⟨⟨x.1, by have := x.2; omega⟩,
              mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp only [mkR2, ConResIdx.isPinnedSlot]; exact not_false, fun _ h => (Finset.notMem_empty _ h).elim⟩,
              Fin.ext (by rw [hePrev])⟩))
      rw [hEP, ← hIns]; exact (Finset.prod_insert hNM).symm
    have hFlRel : (U1.card : ℝ) * conResGeoFloor (mkR2 (fun _ _ => false)) ≤
        256 * (1 / (RB2 : ℝ)) * conResGeoFloor r * slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region iMidL := by
      have hFlEq : conResGeoFloor (mkR2 (fun _ _ => false)) =
          ((n : ℝ) / ((bdyLineHeight (z, w₁) : ℝ) + 1)) * (conResGeoFloor r / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) := by
        dsimp only [conResGeoFloor, mkR2, r]
        have hM3 : M - 3 = (M - 4) + 1 := by omega
        rw [hM3, pow_succ]
        have hD1 : ((bdyLineHeight L₁ : ℝ) + 1) ≠ 0 := by positivity
        have hD2 : ((bdyLineHeight (z, w₁) : ℝ) + 1) ≠ 0 := by positivity
        have hD3 : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≠ 0 := by positivity
        field_simp [hD1, hD2, hD3] <;> ring
      rw [hFlEq]
      have hHGe : (RB2 : ℝ) ≤ (bdyLineHeight (z, w₁) : ℝ) := by exact_mod_cast hHgt.le
      have hH1Ge : (RB2 : ℝ) ≤ (bdyLineHeight (z, w₁) : ℝ) + 1 := by linarith
      have hFlNN := (conResGeoFloor_pos (by omega) r).le
      rw [slotWtAt_midSlot]
      split_ifs at hU1Card with hP
      · rw [if_pos hP]
        have h1 : ((n : ℝ) / ((bdyLineHeight (z, w₁) : ℝ) + 1)) * (conResGeoFloor r / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) ≤
            (1 / (RB2 : ℝ)) * conResGeoFloor r * (1 / (n : ℝ)) := by
          have hDen : (RB2 : ℝ) * (n : ℝ) ≤ ((bdyLineHeight (z, w₁) : ℝ) + 1) * ((n : ℝ) * Real.log (n : ℝ)) :=
            mul_le_mul hH1Ge (by nlinarith) hnPos.le (by positivity)
          have hDiv := div_le_div_of_nonneg_left hFlNN (mul_pos hRB2Pos hnPos) hDen
          have hL : ((n : ℝ) / ((bdyLineHeight (z, w₁) : ℝ) + 1)) * (conResGeoFloor r / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) =
              conResGeoFloor r / (((bdyLineHeight (z, w₁) : ℝ) + 1) * ((n : ℝ) * Real.log (n : ℝ))) := by
            field_simp [hnPos.ne', (by linarith : Real.log (n : ℝ) ≠ 0), (show (bdyLineHeight (z, w₁) : ℝ) + 1 ≠ 0 by positivity)] <;> ring
          have hR : (1 / (RB2 : ℝ)) * conResGeoFloor r * (1 / (n : ℝ)) = conResGeoFloor r / ((RB2 : ℝ) * (n : ℝ)) := by ring
          rw [hL, hR]; exact hDiv
        have hM := mul_le_mul_of_nonneg_right hU1Card (by positivity : 0 ≤ ((n : ℝ) / ((bdyLineHeight (z, w₁) : ℝ) + 1)) * (conResGeoFloor r / ((n : ℝ) ^ 2 * Real.log (n : ℝ))))
        linarith [show 0 ≤ (1 / (RB2 : ℝ)) * conResGeoFloor r * (1 / (n : ℝ)) by positivity]
      · rw [if_neg hP]; rw [Nat.min_eq_right hLeRbdy] at hU1Card
        have hQNN : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iMidL)) := (Real.exp_pos _).le
        have hDiv : (96 * ((n : ℝ) / (bdyLineHeight (z, w₁) : ℝ))) * ((n : ℝ) / ((bdyLineHeight (z, w₁) : ℝ) + 1)) / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
            96 * (1 / (RB2 : ℝ)) := by
          have hDen : (RB2 : ℝ) * (n : ℝ) ^ 2 ≤ (bdyLineHeight (z, w₁) : ℝ) * ((bdyLineHeight (z, w₁) : ℝ) + 1) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) :=
            mul_le_mul (by have : (1 : ℝ) ≤ (bdyLineHeight (z, w₁) : ℝ) + 1 := (by linarith); nlinarith) (by nlinarith [sq_nonneg (n : ℝ)]) (sq_nonneg _) (by positivity)
          have hL : (96 * ((n : ℝ) / (bdyLineHeight (z, w₁) : ℝ))) * ((n : ℝ) / ((bdyLineHeight (z, w₁) : ℝ) + 1)) / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) =
              (96 * (n : ℝ) ^ 2) / ((bdyLineHeight (z, w₁) : ℝ) * ((bdyLineHeight (z, w₁) : ℝ) + 1) * ((n : ℝ) ^ 2 * Real.log (n : ℝ))) := by
            field_simp [(by linarith : (bdyLineHeight (z, w₁) : ℝ) ≠ 0), (show (bdyLineHeight (z, w₁) : ℝ) + 1 ≠ 0 by positivity), hnPos.ne', (by linarith : Real.log (n : ℝ) ≠ 0)] <;> ring
          have hR : 96 * (1 / (RB2 : ℝ)) = (96 * (n : ℝ) ^ 2) / ((RB2 : ℝ) * (n : ℝ) ^ 2) := by field_simp [hnPos.ne', hRB2Pos.ne']
          rw [hL, hR]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
        have hM := mul_le_mul_of_nonneg_right hU1Card (by positivity : 0 ≤ ((n : ℝ) / ((bdyLineHeight (z, w₁) : ℝ) + 1)) * (conResGeoFloor r / ((n : ℝ) ^ 2 * Real.log (n : ℝ))))
        have hM2 := mul_le_mul_of_nonneg_right hDiv (mul_nonneg hFlNN hQNN)
        have hEqA : 96 * ((n : ℝ) / (bdyLineHeight (z, w₁) : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iMidL)) *
            (((n : ℝ) / ((bdyLineHeight (z, w₁) : ℝ) + 1)) * (conResGeoFloor r / ((n : ℝ) ^ 2 * Real.log (n : ℝ)))) =
            ((96 * ((n : ℝ) / (bdyLineHeight (z, w₁) : ℝ))) * ((n : ℝ) / ((bdyLineHeight (z, w₁) : ℝ) + 1)) / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) *
              (conResGeoFloor r * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iMidL))) := by ring
        linarith [show 0 ≤ (1 / (RB2 : ℝ)) * conResGeoFloor r * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iMidL)) by positivity]
    have hStep := le_trans (le_trans hPartU1 (Finset.sum_le_sum hFibU1)) (by rw [Finset.sum_const, nsmul_eq_mul])
    have hWNN := Finset.prod_nonneg fun i (_ : i ∈ conFreeSlots (mkR2 (fun _ _ => false)) ∅) =>
      (slotWtAt_pos hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i).le
    have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFlRel (show 0 ≤ C_same by dsimp [C_same]; positivity)) hWNN
    have hEqP : C_same * (256 * (1 / (RB2 : ℝ)) * conResGeoFloor r * slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region iMidL) *
        (∏ i ∈ conFreeSlots (mkR2 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i) =
        (256 * C_same) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by rw [← hProdEq]; ring
    have hC0 : 0 ≤ C_same := by dsimp [C_same]; positivity
    have hFlNN := (conResGeoFloor_pos (by omega) r).le
    have hWAll := Finset.prod_nonneg fun i (_ : i ∈ conFreeSlots r ∅) => (slotWtAt_pos hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i).le
    have hRem : 0 ≤ (599744 * C_same + 600000 * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by positivity
    linarith [show (U1.card : ℝ) * (C_same * conResGeoFloor (mkR2 (fun _ _ => false)) *
        ∏ i ∈ conFreeSlots (mkR2 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i) =
      C_same * ((U1.card : ℝ) * conResGeoFloor (mkR2 (fun _ _ => false))) *
        ∏ i ∈ conFreeSlots (mkR2 (fun _ _ => false)) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i by ring]
  · -- `R_bdy < bdyLineHeight (z, w₁)`: sum over `a ∈ L₁`, `u₁ ∈ U1`, `u₂ ∈ U2` + `card_conSeg_pin_any_le` on `[0, M - 2]`!
    push Not at hLeRbdy
    set S₀ := st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot (0 : Fin ((M - 1) + 1))))
    set U2 := st.openSet ∩ primLinePts z w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region iEnd2)
    have hL0 := hLive (spineSlot (0 : Fin ((M - 1) + 1))) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [r, ConResIdx.isPinnedSlot, spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
      (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
    have hLE := hLive iEnd2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r, ConResIdx.isPinnedSlot, iEnd2, spineSlot]; omega,
      fun _ h => (Finset.notMem_empty _ h).elim⟩) (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [iEnd2, spineSlot, midSlot] at this; omega)
    have hS0Card : (S₀.card : ℝ) ≤ 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) :=
      open_bdyLinePts_inter_region_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy hValL1 _ hL0.1 hL0.2
    have hU2Card : (U2.card : ℝ) ≤ 96 * ((n : ℝ) / (R_bdy : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2)) := by
      have h := (open_primLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
        hzw hHgt (T.region iEnd2) hLE.1 hLE.2).2
      change _ ≤ 96 * ((n : ℝ) / ((min R_bdy (bdyLineHeight (z, w₁)) : ℕ) : ℝ)) * _ at h
      rwa [Nat.min_eq_left hLeRbdy.le] at h
    let P_pre : Finset (Fin (M - 2)) := Finset.univ.filter fun j => (⟨j.1, by have := j.2; omega⟩ : Fin (M - 1)) ∈ P_old
    let reg_pre : Fin (2 * (M - 2) + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => T.region ⟨i.1, by have := i.2; omega⟩
    have hPart3 : (F.card : ℝ) ≤ ∑ a ∈ S₀, ∑ u₁ ∈ U1, ∑ u₂ ∈ U2.filter (fun u₂ => a ≠ u₂),
        ((F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a ∧ f iMidL = u₁ ∧ f iEnd2 = u₂).card : ℝ) := by
      have hSub : F ⊆ S₀.biUnion fun a => U1.biUnion fun u₁ => (U2.filter fun u₂ => a ≠ u₂).biUnion fun u₂ =>
          F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a ∧ f iMidL = u₁ ∧ f iEnd2 = u₂ := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfEOn, hfMOn⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, h0L1, _, _⟩, hReg, _, _, _⟩
        have haS : f (spineSlot (0 : Fin ((M - 1) + 1))) ∈ S₀ :=
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(isSlotActiveAt_spineSlot st P_old _ _).mp
            (hfAct _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r, ConResIdx.isPinnedSlot, spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)), h0L1⟩,
            hReg _ (by simp [r, ConResIdx.isPinnedSlot, spineSlot]; omega)⟩
        have hu1 : f iMidL ∈ U1 := by
          have hA := (isSlotActiveAt_midSlot st P_old ⟨M - 2, by omega⟩ _).mp
            (hfAct iMidL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r, ConResIdx.isPinnedSlot, iMidL, midSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩))
          dsimp only [U1]; split_ifs with hP
          · rw [if_pos hP] at hA; exact Finset.mem_inter.mpr ⟨hA, hfMOn⟩
          · rw [if_neg hP] at hA; exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hA, hfMOn⟩, hReg iMidL (by simp [r, ConResIdx.isPinnedSlot, iMidL, midSlot]; omega)⟩
        have hu2 : f iEnd2 ∈ U2 :=
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(isSlotActiveAt_spineSlot st P_old _ _).mp
            (hfAct iEnd2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r, ConResIdx.isPinnedSlot, iEnd2, spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)), hfEOn⟩,
            hReg iEnd2 (by simp [r, ConResIdx.isPinnedSlot, iEnd2, spineSlot]; omega)⟩
        have haNe : f (spineSlot (0 : Fin ((M - 1) + 1))) ≠ f iEnd2 := fun h => by
          have := congrArg Fin.val (hInj h); dsimp [iEnd2, spineSlot] at this; omega
        exact Finset.mem_biUnion.mpr ⟨_, haS, Finset.mem_biUnion.mpr ⟨_, hu1,
          Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨hu2, haNe⟩, Finset.mem_filter.mpr ⟨hf, rfl, rfl, rfl⟩⟩⟩⟩
      have h1 : (F.card : ℝ) ≤ ∑ a ∈ S₀, (((U1.biUnion fun u₁ => (U2.filter fun u₂ => a ≠ u₂).biUnion fun u₂ =>
          F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a ∧ f iMidL = u₁ ∧ f iEnd2 = u₂).card : ℕ) : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      refine le_trans h1 (Finset.sum_le_sum fun a _ => ?_)
      have h2 : (((U1.biUnion fun u₁ => (U2.filter fun u₂ => a ≠ u₂).biUnion fun u₂ =>
          F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a ∧ f iMidL = u₁ ∧ f iEnd2 = u₂).card : ℕ) : ℝ) ≤
          ∑ u₁ ∈ U1, ((((U2.filter fun u₂ => a ≠ u₂).biUnion fun u₂ =>
            F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a ∧ f iMidL = u₁ ∧ f iEnd2 = u₂).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      exact le_trans h2 (Finset.sum_le_sum fun u₁ _ => by exact_mod_cast Finset.card_biUnion_le)
    have hFib3 : ∀ a ∈ S₀, ∀ u₁ ∈ U1, ∀ u₂ ∈ U2.filter (fun u₂ => a ≠ u₂),
        ((F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a ∧ f iMidL = u₁ ∧ f iEnd2 = u₂).card : ℝ) ≤
        (C_w ^ (M - 2)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i := fun a ha u₁ _ u₂ hu₂ => by
      have haNP : a ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1
      have hu2NP : u₂ ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hu₂).1).1).1
      have haNe : a ≠ u₂ := (Finset.mem_filter.mp hu₂).2
      let preOf : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → (Fin (2 * (M - 2) + 1) → Fin n × Fin n) :=
        fun f i => f ⟨i.1, by dsimp [r, ConResIdx.pathLen]; have := i.2; omega⟩
      have hInjP : Set.InjOn preOf ((F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a ∧ f iMidL = u₁ ∧ f iEnd2 = u₂) : Set _) := by
        intro f₁ hf₁ f₂ hf₂ hEq
        have h1 := Finset.mem_filter.mp hf₁; have h2 := Finset.mem_filter.mp hf₂
        have h1z := (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).2.2.1.2.2.1
        have h2z := (Finset.mem_filter.mp (Finset.mem_filter.mp h2.1).1).2.2.1.2.2.1
        dsimp only [r, ConResIdx.pathLen] at h1z h2z
        funext i
        by_cases hLt : i.1 < 2 * (M - 2) + 1
        · have := congrFun hEq ⟨i.1, hLt⟩; simpa [preOf] using this
        · by_cases hM : i.1 = 2 * (M - 2) + 1
          · have hiE : i = iMidL := Fin.ext (by dsimp [iMidL, midSlot]; omega); rw [hiE, h1.2.2.1, h2.2.2.1]
          · have hiE : i = spineSlot (Fin.last (M - 1)) := Fin.ext (by dsimp [spineSlot]; have := i.2; dsimp [r, ConResIdx.pathLen] at this; omega); rw [hiE, h1z, h2z]
      have hSubP : (F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = a ∧ f iMidL = u₁ ∧ f iEnd2 = u₂).image preOf ⊆
          (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ (M - 2) a u₂ reg_pre).filter fun g =>
            (∀ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), IsSlotActiveAt st P_pre i (g i)) ∧ True := by
        intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfF, hfa, _, hf2⟩
        rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, _, _⟩
        unfold conResGeo at hfG
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, _, hTrip, hDist⟩
        simp only [Finset.mem_filter]; refine ⟨?_, fun i hi => ?_, trivial⟩
        · unfold geoSegResFamily; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun x₁ x₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [preOf] at this; omega),
            by dsimp only [preOf, r, ConResIdx.pathLen]
               exact (congrArg f (Fin.ext (by dsimp [spineSlot]))).trans hfa,
            by dsimp only [preOf, r, ConResIdx.pathLen]
               exact (congrArg f (Fin.ext (by dsimp [iEnd2, spineSlot]))).trans hf2,
            fun i _ _ => hReg ⟨i.1, by dsimp [r, ConResIdx.pathLen]; have := i.2; omega⟩ (by dsimp only [r, ConResIdx.isPinnedSlot]; have := i.2; omega),
            fun j => by
              have hT := hTrip ⟨j.1, by dsimp [r, ConResIdx.pathLen]; have := j.2; omega⟩
              have e1 : spineSlot (⟨j.1, by dsimp [r, ConResIdx.pathLen]; have := j.2; omega⟩ : Fin r.pathLen).castSucc = ⟨(spineSlot j.castSucc).1, by dsimp [r, ConResIdx.pathLen]; have := j.2; omega⟩ := Fin.ext (by dsimp [spineSlot])
              have e2 : midSlot (⟨j.1, by dsimp [r, ConResIdx.pathLen]; have := j.2; omega⟩ : Fin r.pathLen) = ⟨(midSlot j).1, by dsimp [r, ConResIdx.pathLen]; have := j.2; omega⟩ := Fin.ext (by dsimp [midSlot])
              have e3 : spineSlot (⟨j.1, by dsimp [r, ConResIdx.pathLen]; have := j.2; omega⟩ : Fin r.pathLen).succ = ⟨(spineSlot j.succ).1, by dsimp [r, ConResIdx.pathLen]; have := j.2; omega⟩ := Fin.ext (by dsimp [spineSlot])
              dsimp only [preOf]; rw [e1, e2, e3] at hT; exact hT,
            fun j₁ j₂ hne => by
              have hD := hDist ⟨j₁.1, by dsimp [r, ConResIdx.pathLen]; have := j₁.2; omega⟩ ⟨j₂.1, by dsimp [r, ConResIdx.pathLen]; have := j₂.2; omega⟩
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              have e1 : spineSlot (⟨j₁.1, by dsimp [r, ConResIdx.pathLen]; have := j₁.2; omega⟩ : Fin r.pathLen).castSucc = ⟨(spineSlot j₁.castSucc).1, by dsimp [r, ConResIdx.pathLen]; have := j₁.2; omega⟩ := Fin.ext (by dsimp [spineSlot])
              have e2 : spineSlot (⟨j₁.1, by dsimp [r, ConResIdx.pathLen]; have := j₁.2; omega⟩ : Fin r.pathLen).succ = ⟨(spineSlot j₁.succ).1, by dsimp [r, ConResIdx.pathLen]; have := j₁.2; omega⟩ := Fin.ext (by dsimp [spineSlot])
              have e3 : spineSlot (⟨j₂.1, by dsimp [r, ConResIdx.pathLen]; have := j₂.2; omega⟩ : Fin r.pathLen).castSucc = ⟨(spineSlot j₂.castSucc).1, by dsimp [r, ConResIdx.pathLen]; have := j₂.2; omega⟩ := Fin.ext (by dsimp [spineSlot])
              have e4 : spineSlot (⟨j₂.1, by dsimp [r, ConResIdx.pathLen]; have := j₂.2; omega⟩ : Fin r.pathLen).succ = ⟨(spineSlot j₂.succ).1, by dsimp [r, ConResIdx.pathLen]; have := j₂.2; omega⟩ := Fin.ext (by dsimp [spineSlot])
              dsimp only [preOf]; rw [e1, e2, e3, e4] at hD; exact hD⟩
        have hA := hfAct ⟨i.1, by dsimp [r, ConResIdx.pathLen]; have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp [r, ConResIdx.isPinnedSlot]; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        have hIff : (∃ j ∈ P_pre, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (M - 1) + 1)) = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
          · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
            exact ⟨⟨j.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
        exact isSlotActiveAt_of_iff hIff hA
      have hSeg := card_conSeg_pin_any_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hPreExt
        hQSlLo hMomMicro hMomBdy (by omega) (le_trans (Nat.sub_le _ _) hMHi) haNe haNP hu2NP P_pre ∅ reg_pre
        (fun i _ hNP => by
          refine hLive ⟨i.1, by dsimp [r, ConResIdx.pathLen]; have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp [r, ConResIdx.isPinnedSlot]; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
          rintro ⟨j, hj, hEq⟩; apply hNP; have := congrArg Fin.val hEq; dsimp [midSlot] at this
          exact ⟨⟨j.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by dsimp [midSlot]; omega)⟩) (fun _ => a)
      simp only [Finset.card_empty, pow_zero, div_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true] at hSeg
      have hCLe := (Finset.card_image_of_injOn hInjP).symm.trans_le (Finset.card_le_card hSubP)
      exact le_trans (by exact_mod_cast hCLe) hSeg
    have hSaveR : ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) / (R_bdy : ℝ) ≤ 2 * (1 / (RB2 : ℝ)) := by
      rw [div_le_iff₀ hRPos]
      calc (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)
          = (n : ℝ) ^ (-(19 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((195 / 1000 : ℝ) * certEps0) := by
              rw [← Real.rpow_add hnPos]; congr 1; ring
        _ ≤ (1 / (RB2 : ℝ)) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := by
              have h1 : (n : ℝ) ^ (-(19 / 100 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
                rw [le_div_iff₀ hRB2Pos]
                calc (n : ℝ) ^ (-(19 / 100 : ℝ) * certEps0) * (RB2 : ℝ)
                    ≤ (n : ℝ) ^ (-(19 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) :=
                      mul_le_mul_of_nonneg_left hRB2Bound (by positivity)
                  _ = 1 := by rw [← Real.rpow_add hnPos]; simp
              exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)) (by positivity) (by positivity)
        _ ≤ 2 * (1 / (RB2 : ℝ)) * (R_bdy : ℝ) := by
              have h2R : (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ 2 * (R_bdy : ℝ) := by linarith [hRbdyLo]
              have hM := mul_le_mul_of_nonneg_left h2R (by positivity : (0 : ℝ) ≤ 1 / (RB2 : ℝ))
              linarith
    have hU12Mul : (U1.card : ℝ) * (U2.card : ℝ) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) ≤
        9216 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region iMidL *
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region iEnd2 := by
      have hWtE : slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region iEnd2 =
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2)) := slotWtAt_spineSlot _ _ _ _ _ _ _ _ _ _
      rw [hWtE, slotWtAt_midSlot]
      have hQ2NN : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2)) := (Real.exp_pos _).le
      split_ifs at hU1Card with hP
      · rw [if_pos hP]
        have h1 : (U1.card : ℝ) * (U2.card : ℝ) ≤ 96 * ((n : ℝ) / (R_bdy : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2)) := by
          have := mul_le_mul hU1Card hU2Card (Nat.cast_nonneg _) (by norm_num); linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hnPos ((5 / 1000 : ℝ) * certEps0)).le
        have h3 := mul_le_mul_of_nonneg_left hSaveR (mul_nonneg (show 0 ≤ 96 * (n : ℝ) by positivity) hQ2NN)
        have hEqL : 96 * ((n : ℝ) / (R_bdy : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2)) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) =
            96 * (n : ℝ) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) / (R_bdy : ℝ)) := by ring
        have hEqR : 96 * (n : ℝ) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2)) * (2 * (1 / (RB2 : ℝ))) =
            192 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2) * (1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2)) := by
          field_simp [hnPos.ne'] <;> ring
        have hLog1 : ((n : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) := by nlinarith [sq_nonneg (n : ℝ)]
        have hStep4 : 192 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2) * (1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2)) ≤
            9216 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2)) := by
          have hMul1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLog1 (show 0 ≤ 192 * (1 / (RB2 : ℝ)) by positivity)) (mul_nonneg (show 0 ≤ (1 : ℝ) / (n : ℝ) by positivity) hQ2NN)
          have hMulA : 192 * (1 / (RB2 : ℝ)) * (n : ℝ) ^ 2 * ((1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2))) =
              192 * (1 / (RB2 : ℝ)) * (n : ℝ) ^ 2 * (1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2)) := by ring
          have hMulB : 192 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2))) =
              192 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2)) := by ring
          have hPos : 0 ≤ (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2)) :=
            mul_nonneg (by positivity) hQ2NN
          linarith
        linarith
      · rw [if_neg hP]; rw [Nat.min_eq_left hLeRbdy.le] at hU1Card
        have hQ1NN : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iMidL)) := (Real.exp_pos _).le
        have hR1 : (1 : ℝ) ≤ (R_bdy : ℝ) := by exact_mod_cast (le_trans hRB2 hRB2LeR)
        have hRGe1 : (n : ℝ) / (R_bdy : ℝ) * ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) ≤
            (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
          have h1 : (n : ℝ) / (R_bdy : ℝ) ≤ (n : ℝ) := div_le_self hnPos.le hR1
          have h2 : (n : ℝ) / (R_bdy : ℝ) * ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) =
              ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) / (R_bdy : ℝ)) := by ring
          rw [h2]
          calc ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) / (R_bdy : ℝ))
              ≤ (n : ℝ) * (n : ℝ) * (2 * (1 / (RB2 : ℝ))) :=
                mul_le_mul (mul_le_mul_of_nonneg_right h1 hnPos.le) hSaveR (by positivity) (by positivity)
            _ = (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * 2) := by ring
            _ ≤ (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLog2 (sq_nonneg _)) (by positivity)
        have h1 := mul_le_mul hU1Card hU2Card (Nat.cast_nonneg _) (mul_nonneg (show 0 ≤ 96 * ((n : ℝ) / (R_bdy : ℝ)) by positivity) hQ1NN)
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hnPos ((5 / 1000 : ℝ) * certEps0)).le
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRGe1 (by norm_num : (0 : ℝ) ≤ 9216)) (mul_nonneg hQ1NN hQ2NN)
        have hEqL : 96 * ((n : ℝ) / (R_bdy : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iMidL)) *
            (96 * ((n : ℝ) / (R_bdy : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2))) *
            (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) =
            9216 * ((n : ℝ) / (R_bdy : ℝ) * ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
              (concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iMidL)) *
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2))) := by ring
        have hEqR : 9216 * ((1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ))) *
            (concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iMidL)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2))) =
            9216 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iMidL)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region iEnd2)) := by ring
        linarith
    have hProdAll : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) *
        slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region iMidL *
        slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region iEnd2 *
        (∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i) =
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
      let ePre : Fin (2 * (M - 2) + 1) ↪ Fin (2 * (M - 1) + 1) :=
        ⟨fun i => ⟨i.1, by have := i.2; omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; exact this)⟩
      have hePre : ∀ i, ePre i = ⟨i.1, by have := i.2; omega⟩ := fun _ => rfl
      have hePrev : ∀ i, (ePre i).1 = i.1 := fun _ => rfl
      let S_pre : Finset (Fin (2 * (M - 1) + 1)) := (segFreeSlots (∅ : Finset (Fin (M - 2)))).map ePre
      have hEP : ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i =
          ∏ i ∈ S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
        dsimp only [S_pre]; rw [Finset.prod_map]; refine Finset.prod_congr rfl fun i _ => ?_
        have hi2 : i.1 < 2 * (M - 2) + 1 := i.2
        change slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i =
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region ⟨i.1, by omega⟩
        unfold slotWtAt; dsimp only [reg_pre]; refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot])⟩
        · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
          exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
      let i0 : Fin (2 * (M - 1) + 1) := spineSlot (0 : Fin ((M - 1) + 1))
      have hIns : insert i0 (insert iMidL (insert iEnd2 S_pre)) = conFreeSlots r ∅ := by
        ext x; constructor
        · intro hx; rcases Finset.mem_insert.mp hx with rfl | h1
          · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by simp only [r, ConResIdx.isPinnedSlot, i0, spineSlot, Fin.val_zero]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp only [r, ConResIdx.isPinnedSlot, iMidL, midSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
            · rcases Finset.mem_insert.mp h2 with rfl | hS
              · exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp only [r, ConResIdx.isPinnedSlot, iEnd2, spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
              · rcases Finset.mem_map.mp hS with ⟨a, _, rfl⟩
                exact mem_filter_mpr_any _ ⟨Finset.mem_univ _, by dsimp only [r, ConResIdx.isPinnedSlot]; rw [hePrev]; have ha2 := a.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
        · intro hx; have hxL := (mem_filter_mp_any _ hx).2.1; dsimp only [r, ConResIdx.isPinnedSlot] at hxL
          by_cases h0 : x.1 = 0
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp [i0, spineSlot]; exact h0)))
          · by_cases hM : x.1 = 2 * (M - 2) + 1
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp [iMidL, midSlot]; exact hM)))))
            · by_cases hE : x.1 = 2 * (M - 2)
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp [iEnd2, spineSlot]; exact hE)))))))
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_map.mpr ⟨⟨x.1, by have := x.2; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, by dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩,
                  Fin.ext (by rw [hePrev])⟩))))))
      have hNM3 : iEnd2 ∉ S_pre := by
        intro h; rcases Finset.mem_map.mp h with ⟨a, ha, hEq⟩; have hv := congrArg Fin.val hEq; rw [hePrev] at hv; dsimp [iEnd2, spineSlot] at hv; have haL := (Finset.mem_filter.mp ha).2.2.1; omega
      have hNM2 : iMidL ∉ insert iEnd2 S_pre := by
        intro h; rcases Finset.mem_insert.mp h with h1 | h2
        · have hv := congrArg Fin.val h1; dsimp [iMidL, iEnd2, midSlot, spineSlot] at hv; omega
        · rcases Finset.mem_map.mp h2 with ⟨a, _, hEq⟩; have hv := congrArg Fin.val hEq; rw [hePrev] at hv; dsimp [iMidL, midSlot] at hv; have ha2 := a.2; omega
      have hNM1 : i0 ∉ insert iMidL (insert iEnd2 S_pre) := by
        intro h; rcases Finset.mem_insert.mp h with h1 | h2
        · have hv := congrArg Fin.val h1; dsimp [i0, iMidL, spineSlot, midSlot] at hv; omega
        · rcases Finset.mem_insert.mp h2 with h21 | h22
          · have hv := congrArg Fin.val h21; dsimp [i0, iEnd2, spineSlot] at hv; omega
          · rcases Finset.mem_map.mp h22 with ⟨a, ha, hEq⟩; have hv := congrArg Fin.val hEq; rw [hePrev] at hv; dsimp [i0, spineSlot] at hv; have ha0 := (Finset.mem_filter.mp ha).2.1; omega
      rw [hEP, ← slotWtAt_spineSlot hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region (0 : Fin ((M - 1) + 1)),
          mul_assoc, mul_assoc, ← hIns]
      calc _ = slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i0 *
              (slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region iMidL *
                ∏ i ∈ insert iEnd2 S_pre, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) := by rw [Finset.prod_insert hNM3]
        _ = slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i0 *
              ∏ i ∈ insert iMidL (insert iEnd2 S_pre), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by rw [Finset.prod_insert hNM2]
        _ = _ := (Finset.prod_insert hNM1).symm
    have hFlCmp : 10 * (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2))) ≤ conResGeoFloor r := by
      dsimp only [conResGeoFloor, r]
      have hAlg : ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) =
          ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 3)) := by
        conv_lhs => rw [mul_assoc, ← mul_div_assoc, ← pow_succ', show M - 2 + 1 = M - 1 by omega, show M - 1 = (M - 3) + 2 by omega, pow_add]
        field_simp [hnPos.ne'] <;> ring
      have hRHS : (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) *
          (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 3) =
          (1000 * (tauMax (4 * n ^ 2) : ℝ)) * (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
            ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 3))) := by ring
      rw [hAlg, hRHS]
      exact mul_le_mul_of_nonneg_right (by linarith [hTau1]) (by positivity)
    have hSum : (F.card : ℝ) ≤ (S₀.card : ℝ) * (U1.card : ℝ) * (U2.card : ℝ) *
        ((C_w ^ (M - 2)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i) := by
      refine le_trans hPart3 (le_trans (Finset.sum_le_sum fun a ha => ?_) (by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]))
      refine le_trans (Finset.sum_le_sum fun u₁ hu₁ => ?_) (by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc])
      have hIn := le_trans (Finset.sum_le_sum fun u₂ hu₂ => hFib3 a ha u₁ hu₁ u₂ hu₂) (by rw [Finset.sum_const, nsmul_eq_mul])
      exact le_trans hIn (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
        (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_pos_of_pos hnPos _).le) (by positivity))
          (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)))
    -- Note `192 * 9216 / 10 = 176947.2 ≤ 524288 ≤ 600000`!
    have hWNN := Finset.prod_nonneg fun i (_ : i ∈ segFreeSlots (∅ : Finset (Fin (M - 2)))) =>
      (slotWtAt_pos hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i).le
    have hCwP : C_w ^ (M - 2) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
    have hQ0NN : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) := (Real.exp_pos _).le
    have hProd012 : (S₀.card : ℝ) * ((U1.card : ℝ) * (U2.card : ℝ) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
        (C_w ^ (M - 2) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i) ≤
        (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1)))))) *
        (9216 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region iMidL *
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region iEnd2) *
        (C_w ^ (M - 2) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hS0Card hU12Mul
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.rpow_pos_of_pos hnPos _).le)
          (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hnPos.le (add_nonneg (Nat.cast_nonneg _) zero_le_one))) hQ0NN))
        (mul_nonneg (show 0 ≤ C_w ^ (M - 2) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) by positivity) hWNN)
    have hEqL : (S₀.card : ℝ) * (U1.card : ℝ) * (U2.card : ℝ) *
        (C_w ^ (M - 2) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i) =
        (S₀.card : ℝ) * ((U1.card : ℝ) * (U2.card : ℝ) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
        (C_w ^ (M - 2) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i) := by ring
    have hStep1 := le_trans (by rwa [hEqL] at hSum) hProd012
    have hEqR : 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) *
        (9216 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region iMidL *
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region iEnd2) *
        (C_w ^ (M - 2) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_pre reg_pre i) =
        ((1769472 / 10 : ℝ) * C_w ^ (M - 2)) * (1 / (RB2 : ℝ)) *
          (10 * (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2))) *
          ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
      rw [← hProdAll]; ring
    rw [hEqR] at hStep1
    have hC17 : (1769472 / 10 : ℝ) * C_w ^ (M - 2) ≤ 524288 * C_w ^ M := by
      linarith [mul_le_mul_of_nonneg_left hCwP (by norm_num : (0 : ℝ) ≤ 1769472 / 10), pow_nonneg (by linarith : 0 ≤ C_w) M]
    have hWAll := Finset.prod_nonneg fun i (_ : i ∈ conFreeSlots r ∅) => (slotWtAt_pos hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i).le
    have hStep2 : ((1769472 / 10 : ℝ) * C_w ^ (M - 2)) * (1 / (RB2 : ℝ)) *
        (10 * (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / (n : ℝ) ^ 2))) *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i ≤
        (524288 * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hC17 (by positivity))
        hFlCmp (by positivity) (by positivity)) hWAll
    have hC0 : 0 ≤ C_same := by dsimp [C_same]; positivity
    have hFlNN := (conResGeoFloor_pos (by omega) r).le
    have hRem : 0 ≤ (600000 * C_same + 75712 * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by positivity
    have hSplit : (600000 * (C_same + C_w ^ M)) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i =
      (524288 * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i +
      (600000 * C_same + 75712 * C_w ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by ring
    linarith

end NoThreeInLine.Closure
