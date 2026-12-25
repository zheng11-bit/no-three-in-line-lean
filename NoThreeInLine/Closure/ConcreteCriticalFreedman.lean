import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteConStkTails

/-!
# Critical-Window Excursion Freedman Inequality with Global Bad-Step Truncation (`ConcreteCriticalFreedman`)

Provides the exact reusable **critical-window excursion Freedman inequality** (Theorem 7.1 +
Corollary 8.2 / Theorem 8.3 of the manuscript) on finite probability spaces `FinProbSpace Ω` and
specifically on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`:

1. **`stopped_criticalWindow_trunc_freedman_single`**:
   For any adapted process `Z : ℕ → Ω → ℝ` starting below `-W_crit k_act` at activation `k_act`,
   assuming supermartingale drift `E[ΔZ_j | ℱ_j] ≤ 0` **ONLY inside the critical window**
   `-W_crit j < Z j ω ∧ Z j ω < 0` (and `j < τ_stop ω`), upward jump cap `ΔZ_j ≤ B k'` on
   `¬ bad j ω`, and predictable second-moment bound `≤ ν k'` on active critical-window steps,
   proves via entry-time decomposition (`k' ∈ [k_act, N)`) and `FinProbSpace.freedman_supermartingale`:
   ```
     P((∀ i < N, i < τ_stop → ¬ bad i) ∧ ∃ k ≤ N, k_act < k ∧ k ≤ τ_stop ∧ 0 ≤ Z k)
       ≤ ∑ k' ∈ Ico k_act N, exp(-(W_crit k' - B k')² / (2 (ν k' + (W_crit k' - B k') B k' / 3)))
   ```
2. **`stopped_criticalWindow_trunc_freedman_family`**:
   Union-bounds over a finite family `r : ι` while charging the global bad-step event
   `P(∃ i < N, i < τ_stop ∧ bad i)` **ONCE** (not multiplied by `|ι| * N`)!
3. **`stopped_criticalWindow_failureRule_tail`**:
   Direct specialization to `FailureRule` / `prefixStop` on `Fin (N + 1) → S`, ready for
   `ConcreteGloRSDischarge`, `ConcreteConFinalDischarge`, and `ConcreteStkFinalDischarge`!

**ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`!**
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

private lemma min_sq_le_sq_of_pos {x B : ℝ} (hB : 0 < B) : (min x B) ^ 2 ≤ x ^ 2 := by
  by_cases h : x ≤ B
  · rw [min_eq_left h]
  · push Not at h
    rw [min_eq_right h.le]
    nlinarith

/-- **SINGLE-PROCESS CRITICAL-WINDOW EXCURSION FREEDMAN WITH BAD-STEP TRUNCATION**:
    Requires supermartingale drift `E[ΔZ_j | ℱ_j] ≤ 0` **ONLY inside the critical window**
    `-W_crit j < Z j ω ∧ Z j ω < 0` (prior to `τ_stop`). Uses upward jump truncation
    `min (ΔZ_j) (B k')` so the excursion process is an exact global supermartingale with
    deterministic jump cap `B k'` and `(min (ΔZ_j) (B k'))² ≤ (ΔZ_j)²`! -/
theorem stopped_criticalWindow_trunc_freedman_single {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (N : ℕ)
    (τ_stop : Ω → ℕ)
    (hτ : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (j < τ_stop ω)))
    (Z : ℕ → Ω → ℝ)
    (hAdapt : ∀ k ≤ N, IsMeasurable ℱ k (Z k))
    (k_act : ℕ) (hkAct : k_act ≤ N)
    (W_crit : ℕ → ℝ)
    (bad : ℕ → Ω → Prop)
    (hInit : ∀ ω, k_act < τ_stop ω → Z k_act ω ≤ -W_crit k_act)
    (B ν : ℕ → ℝ)
    (hBPos : ∀ k' ∈ Finset.Ico k_act N, 0 < B k')
    (hνPos : ∀ k' ∈ Finset.Ico k_act N, 0 < ν k')
    (hMargin : ∀ k' ∈ Finset.Ico k_act N, 0 < W_crit k' - B k')
    (hSuperCrit : ∀ j < N, k_act < j → ∀ ω, j < τ_stop ω → -W_crit j < Z j ω → Z j ω < 0 →
      μ.condExp ℱ j (fun ω' => Z (j + 1) ω' - Z j ω') ω ≤ 0)
    (hJumpGood : ∀ k' ∈ Finset.Ico k_act N, ∀ j < N, k' ≤ j → ∀ ω,
      j < τ_stop ω → ¬ bad j ω → Z (j + 1) ω - Z j ω ≤ B k')
    (hQuad : ∀ k' ∈ Finset.Ico k_act N, ∀ k ≤ N, ∀ ω,
      (∑ j ∈ Finset.range k,
        if k' + 1 ≤ j ∧ j < τ_stop ω ∧ (∀ m ∈ Finset.Icc (k' + 1) j, -W_crit m < Z m ω ∧ Z m ω < 0) then
          μ.condExp ℱ j (fun ω' => (Z (j + 1) ω' - Z j ω') ^ 2) ω
        else 0) ≤ ν k') :
    μ.probOf (fun ω =>
        (∀ i < N, i < τ_stop ω → ¬ bad i ω) ∧
        ∃ k ≤ N, k_act < k ∧ k ≤ τ_stop ω ∧ 0 ≤ Z k ω) ≤
      ∑ k' ∈ Finset.Ico k_act N,
        Real.exp (-((W_crit k' - B k') ^ 2 / (2 * (ν k' + (W_crit k' - B k') * B k' / 3)))) := by
  -- For each candidate last-entry time `k' ∈ Ico k_act N`, define the excursion-frozen
  -- truncated supermartingale `X k'` starting at `k' + 1`!
  let active (k' j : ℕ) (ω : Ω) : Prop :=
    k' + 1 ≤ j ∧ j < τ_stop ω ∧ ∀ m ∈ Finset.Icc (k' + 1) j, -W_crit m < Z m ω ∧ Z m ω < 0
  let dX (k' j : ℕ) (ω : Ω) : ℝ :=
    if active k' j ω then min (Z (j + 1) ω - Z j ω) (B k') else 0
  let X (k' k : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range k, dX k' j ω
  have hActiveMeas : ∀ k' ∈ Finset.Ico k_act N, ∀ j < N,
      IsMeasurable ℱ j (fun ω => decide (active k' j ω)) := by
    intro k' _ j hj ω₁ ω₂ hEq
    have hτEq : decide (j < τ_stop ω₁) = decide (j < τ_stop ω₂) := hτ j hj ω₁ ω₂ hEq
    have hτIff : j < τ_stop ω₁ ↔ j < τ_stop ω₂ := decide_eq_decide.mp hτEq
    have hZeq : ∀ m ∈ Finset.Icc (k' + 1) j, Z m ω₁ = Z m ω₂ := fun m hm =>
      isMeasurable_mono (Finset.mem_Icc.mp hm).2 (hAdapt m (le_trans (Finset.mem_Icc.mp hm).2 hj.le)) ω₁ ω₂ hEq
    have hIff : active k' j ω₁ ↔ active k' j ω₂ := by
      unfold active
      refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, hτIff.mp h2, fun m hm => by rw [← hZeq m hm]; exact h3 m hm⟩,
              fun ⟨h1, h2, h3⟩ => ⟨h1, hτIff.mpr h2, fun m hm => by rw [hZeq m hm]; exact h3 m hm⟩⟩
    exact decide_eq_decide.mpr hIff
  -- Deterministic inclusion: any good crossing path triggers `X k' kStar ≥ W_crit k' - B k'`
  -- for the LAST `k' ∈ [k_act, kStar)` where `Z k' ≤ -W_crit k'`!
  let excEvent (k' : ℕ) (ω : Ω) : Prop :=
    ∃ k ≤ N, W_crit k' - B k' ≤ X k' k ω ∧
      ∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (X k' (j + 1) ω' - X k' j ω') ^ 2) ω ≤ ν k'
  have hCover : ∀ ω,
      ((∀ i < N, i < τ_stop ω → ¬ bad i ω) ∧ ∃ k ≤ N, k_act < k ∧ k ≤ τ_stop ω ∧ 0 ≤ Z k ω) →
      ∃ k' ∈ Finset.Ico k_act N, excEvent k' ω := by
    intro ω ⟨hGood, hExK⟩
    -- Take the FIRST crossing time `kStar`!
    have hExNat : ∃ k, k ≤ N ∧ k_act < k ∧ k ≤ τ_stop ω ∧ 0 ≤ Z k ω := hExK
    let kStar := Nat.find hExNat
    have hkStarSpec : kStar ≤ N ∧ k_act < kStar ∧ kStar ≤ τ_stop ω ∧ 0 ≤ Z kStar ω := Nat.find_spec hExNat
    have hkStarLt : ∀ m, k_act < m → m < kStar → Z m ω < 0 := by
      intro m hm1 hm2
      by_contra hGe
      push Not at hGe
      exact Nat.find_min hExNat hm2
        ⟨le_trans hm2.le hkStarSpec.1, hm1, le_trans hm2.le hkStarSpec.2.2.1, hGe⟩
    -- Consider the nonempty finite set of below-window indices `S = {m ∈ Ico k_act kStar | Z m ω ≤ -W_crit m}`!
    let S : Finset ℕ := (Finset.Ico k_act kStar).filter fun m => Z m ω ≤ -W_crit m
    have hkActMem : k_act ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hkStarSpec.2.1⟩, ?_⟩
      exact hInit ω (lt_of_lt_of_le hkStarSpec.2.1 hkStarSpec.2.2.1)
    let k' := S.max' ⟨k_act, hkActMem⟩
    have hk'Mem : k' ∈ S := Finset.max'_mem S ⟨k_act, hkActMem⟩
    have hk'Ico : k' ∈ Finset.Ico k_act kStar := (Finset.mem_filter.mp hk'Mem).1
    have hk'Below : Z k' ω ≤ -W_crit k' := (Finset.mem_filter.mp hk'Mem).2
    have hk'IcoN : k' ∈ Finset.Ico k_act N :=
      Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk'Ico).1, lt_of_lt_of_le (Finset.mem_Ico.mp hk'Ico).2 hkStarSpec.1⟩
    have hk'LtN : k' < N := (Finset.mem_Ico.mp hk'IcoN).2
    have hk'LtStop : k' < τ_stop ω := lt_of_lt_of_le (Finset.mem_Ico.mp hk'Ico).2 hkStarSpec.2.2.1
    -- Every `m ∈ (k', kStar)` lies strictly inside the critical window `(-W_crit m, 0)`!
    have hInWin : ∀ m, k' + 1 ≤ m → m < kStar → -W_crit m < Z m ω ∧ Z m ω < 0 := by
      intro m hm1 hm2
      have hmGtAct : k_act < m := by
        have := (Finset.mem_Ico.mp hk'Ico).1; omega
      refine ⟨?_, hkStarLt m hmGtAct hm2⟩
      by_contra hLe
      push Not at hLe
      have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hmGtAct.le, hm2⟩, hLe⟩
      have hMax := Finset.le_max' S m hmS
      omega
    -- Moreover `k' + 1 < kStar` (since a single good step at `k'` moves by `≤ B k' < W_crit k'`).
    have hEntryJump : Z (k' + 1) ω - Z k' ω ≤ B k' :=
      hJumpGood k' hk'IcoN k' hk'LtN le_rfl ω hk'LtStop (hGood k' hk'LtN hk'LtStop)
    have hZk'1Le : Z (k' + 1) ω ≤ -W_crit k' + B k' := by linarith
    have hk'1Lt : k' + 1 < kStar := by
      by_contra hGe
      have hEq : k' + 1 = kStar := by
        have := (Finset.mem_Ico.mp hk'Ico).2; omega
      rw [hEq] at hZk'1Le
      have hMarg := hMargin k' hk'IcoN
      linarith [hkStarSpec.2.2.2]
    -- Show `X k' kStar ω = Z kStar ω - Z (k' + 1) ω ≥ W_crit k' - B k'`!
    have hXEq : X k' kStar ω = Z kStar ω - Z (k' + 1) ω := by
      dsimp only [X]
      rw [← Finset.sum_range_add_sum_Ico _ hk'1Lt.le]
      have hHead0 : ∑ j ∈ Finset.range (k' + 1), dX k' j ω = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hjLt : j < k' + 1 := Finset.mem_range.mp hj
          dsimp only [dX, active]; rw [if_neg (by omega)]
      have hTailEq : ∑ j ∈ Finset.Ico (k' + 1) kStar, dX k' j ω =
          ∑ j ∈ Finset.Ico (k' + 1) kStar, (Z (j + 1) ω - Z j ω) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj1 : k' + 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hj2 : j < kStar := (Finset.mem_Ico.mp hj).2
        have hjN : j < N := lt_of_lt_of_le hj2 hkStarSpec.1
        have hjStop : j < τ_stop ω := lt_of_lt_of_le hj2 hkStarSpec.2.2.1
        have hAct : active k' j ω :=
          ⟨hj1, hjStop, fun m hm => hInWin m (Finset.mem_Icc.mp hm).1 (lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hj2)⟩
        have hJmp : Z (j + 1) ω - Z j ω ≤ B k' :=
          hJumpGood k' hk'IcoN j hjN (by omega) ω hjStop (hGood j hjN hjStop)
        dsimp only [dX]
        rw [if_pos hAct, min_eq_left hJmp]
      have hTele : ∑ j ∈ Finset.Ico (k' + 1) kStar, (Z (j + 1) ω - Z j ω) =
          Z kStar ω - Z (k' + 1) ω := by
        have hSplit := Finset.sum_range_add_sum_Ico (fun j => Z (j + 1) ω - Z j ω) hk'1Lt.le
        rw [Finset.sum_range_sub (fun j => Z j ω) (k' + 1),
            Finset.sum_range_sub (fun j => Z j ω) kStar] at hSplit
        linarith
      rw [hHead0, zero_add, hTailEq, hTele]
    -- Show quadratic variation of `X k'` up to `kStar` is `≤ ν k'`!
    have hQuadX : ∑ j ∈ Finset.range kStar,
        μ.condExp ℱ j (fun ω' => (X k' (j + 1) ω' - X k' j ω') ^ 2) ω ≤ ν k' := by
      have hTermLe : ∀ j ∈ Finset.range kStar,
          μ.condExp ℱ j (fun ω' => (X k' (j + 1) ω' - X k' j ω') ^ 2) ω ≤
          if active k' j ω then μ.condExp ℱ j (fun ω' => (Z (j + 1) ω' - Z j ω') ^ 2) ω else 0 := by
        intro j hj
        have hjLtN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hkStarSpec.1
        have hDiffEq : (fun ω' => (X k' (j + 1) ω' - X k' j ω') ^ 2) =
            fun ω' => (if active k' j ω' then (1 : ℝ) else 0) * (min (Z (j + 1) ω' - Z j ω') (B k')) ^ 2 := by
          ext ω'
          dsimp only [X]
          rw [Finset.sum_range_succ, add_sub_cancel_left]
          dsimp only [dX]; split_ifs <;> ring
        have hIndMeas : IsMeasurable ℱ j (fun ω' => if active k' j ω' then (1 : ℝ) else 0) := by
          intro ω₁ ω₂ hEq
          have hDec := hActiveMeas k' hk'IcoN j hjLtN ω₁ ω₂ hEq
          have hIff : active k' j ω₁ ↔ active k' j ω₂ := decide_eq_decide.mp hDec
          simp only [hIff]
        rw [hDiffEq, μ.condExp_mul_of_measurable ℱ j hIndMeas]
        split_ifs
        · rw [one_mul]
          exact μ.condExp_mono ℱ j (fun ω' => min_sq_le_sq_of_pos (hBPos k' hk'IcoN)) ω
        · simp
      have hQuadEq : (∑ j ∈ Finset.range kStar,
          if active k' j ω then μ.condExp ℱ j (fun ω' => (Z (j + 1) ω' - Z j ω') ^ 2) ω else 0) =
          ∑ j ∈ Finset.range kStar,
          if k' + 1 ≤ j ∧ j < τ_stop ω ∧ (∀ m ∈ Finset.Icc (k' + 1) j, -W_crit m < Z m ω ∧ Z m ω < 0) then
            μ.condExp ℱ j (fun ω' => (Z (j + 1) ω' - Z j ω') ^ 2) ω
          else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [active]; split_ifs <;> rfl
      exact le_trans (Finset.sum_le_sum hTermLe) (hQuadEq ▸ hQuad k' hk'IcoN kStar hkStarSpec.1 ω)
    exact ⟨k', hk'IcoN, kStar, hkStarSpec.1, by linarith [hkStarSpec.2.2.2], hQuadX⟩
  -- Apply union bound over `k' ∈ Ico k_act N` + `FinProbSpace.freedman_supermartingale` to each `X k'`!
  calc μ.probOf (fun ω =>
          (∀ i < N, i < τ_stop ω → ¬ bad i ω) ∧
          ∃ k ≤ N, k_act < k ∧ k ≤ τ_stop ω ∧ 0 ≤ Z k ω)
      ≤ μ.probOf (fun ω => ∃ k' ∈ Finset.Ico k_act N, excEvent k' ω) := μ.probOf_mono hCover
    _ ≤ ∑ k' ∈ Finset.Ico k_act N, μ.probOf (excEvent k') := μ.probOf_exists_le _ _
    _ ≤ ∑ k' ∈ Finset.Ico k_act N,
          Real.exp (-((W_crit k' - B k') ^ 2 / (2 * (ν k' + (W_crit k' - B k') * B k' / 3)))) := by
        refine Finset.sum_le_sum fun k' hk' => ?_
        have hX0 : ∀ ω, X k' 0 ω = 0 := fun ω => by simp [X]
        have hXAdapt : ∀ k ≤ N, IsMeasurable ℱ k (X k' k) := by
          intro k hk ω₁ ω₂ hEq
          dsimp only [X]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j < k := Finset.mem_range.mp hj
          have hjN : j < N := lt_of_lt_of_le hjk hk
          have hHistJ : ℱ.hist j ω₁ = ℱ.hist j ω₂ :=
            isMeasurable_mono hjk.le (fun _ _ h => h) ω₁ ω₂ hEq
          have hActIff : active k' j ω₁ ↔ active k' j ω₂ :=
            decide_eq_decide.mp (hActiveMeas k' hk' j hjN ω₁ ω₂ hHistJ)
          have hZj := isMeasurable_mono hjk.le (hAdapt j hjN.le) ω₁ ω₂ hEq
          have hZj1 := isMeasurable_mono hjk (hAdapt (j + 1) (le_trans hjk hk)) ω₁ ω₂ hEq
          dsimp only [dX]; simp only [hActIff, hZj, hZj1]
        have hXJump : ∀ j < N, ∀ ω, X k' (j + 1) ω - X k' j ω ≤ B k' := by
          intro j _ ω
          dsimp only [X]
          rw [Finset.sum_range_succ, add_sub_cancel_left]
          dsimp only [dX]; split_ifs
          · exact min_le_right _ _
          · exact (hBPos k' hk').le
        have hXSuper : ∀ j < N, ∀ ω, μ.condExp ℱ j (fun ω' => X k' (j + 1) ω' - X k' j ω') ω ≤ 0 := by
          intro j hj ω
          have hDiffEq : (fun ω' => X k' (j + 1) ω' - X k' j ω') =
              fun ω' => (if active k' j ω' then (1 : ℝ) else 0) * min (Z (j + 1) ω' - Z j ω') (B k') := by
            ext ω'; dsimp only [X]; rw [Finset.sum_range_succ, add_sub_cancel_left]
            dsimp only [dX]; split_ifs <;> ring
          have hIndMeas : IsMeasurable ℱ j (fun ω' => if active k' j ω' then (1 : ℝ) else 0) := by
            intro ω₁ ω₂ hEq
            have hIff : active k' j ω₁ ↔ active k' j ω₂ :=
              decide_eq_decide.mp (hActiveMeas k' hk' j hj ω₁ ω₂ hEq)
            simp only [hIff]
          rw [hDiffEq, μ.condExp_mul_of_measurable ℱ j hIndMeas]
          split_ifs with hAct
          · rw [one_mul]
            have hMono := μ.condExp_mono ℱ j
              (X := fun ω' => min (Z (j + 1) ω' - Z j ω') (B k'))
              (Y := fun ω' => Z (j + 1) ω' - Z j ω')
              (fun ω' => min_le_left _ _) ω
            have hGtAct : k_act < j := by
              have h1 := (Finset.mem_Ico.mp hk').1
              have h2 := hAct.1
              omega
            have hWinJ := hAct.2.2 j (Finset.mem_Icc.mpr ⟨hAct.1, le_rfl⟩)
            exact le_trans hMono (hSuperCrit j hj hGtAct ω hAct.2.1 hWinJ.1 hWinJ.2)
          · simp
        exact μ.freedman_supermartingale ℱ N (X k') hX0 hXAdapt (hBPos k' hk') hXJump hXSuper
          (hMargin k' hk') (hνPos k' hk')

/-- **FAMILY CRITICAL-WINDOW EXCURSION FREEDMAN WITH SINGLE GLOBAL BAD-STEP CHARGE**:
    Applies `stopped_criticalWindow_trunc_freedman_single` across a finite family `r : ι` while
    charging the global bad-step event `∃ i < N, i < τ_stop ω ∧ bad i ω` **ONCE**! -/
theorem stopped_criticalWindow_trunc_freedman_family {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (N : ℕ)
    (τ_stop : Ω → ℕ)
    (hτ : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (j < τ_stop ω)))
    (Z : ι → ℕ → Ω → ℝ)
    (hAdapt : ∀ r k, k ≤ N → IsMeasurable ℱ k (Z r k))
    (k_act : ι → ℕ) (hkAct : ∀ r, k_act r ≤ N)
    (W_crit : ι → ℕ → ℝ)
    (bad : ℕ → Ω → Prop)
    (hInit : ∀ r ω, k_act r < τ_stop ω → Z r (k_act r) ω ≤ -W_crit r (k_act r))
    (B ν : ι → ℕ → ℝ)
    (hBPos : ∀ r, ∀ k' ∈ Finset.Ico (k_act r) N, 0 < B r k')
    (hνPos : ∀ r, ∀ k' ∈ Finset.Ico (k_act r) N, 0 < ν r k')
    (hMargin : ∀ r, ∀ k' ∈ Finset.Ico (k_act r) N, 0 < W_crit r k' - B r k')
    (hSuperCrit : ∀ r, ∀ j < N, k_act r < j → ∀ ω,
      j < τ_stop ω → -W_crit r j < Z r j ω → Z r j ω < 0 →
      μ.condExp ℱ j (fun ω' => Z r (j + 1) ω' - Z r j ω') ω ≤ 0)
    (hJumpGood : ∀ r, ∀ k' ∈ Finset.Ico (k_act r) N, ∀ j < N, k' ≤ j → ∀ ω,
      j < τ_stop ω → ¬ bad j ω → Z r (j + 1) ω - Z r j ω ≤ B r k')
    (hQuad : ∀ r, ∀ k' ∈ Finset.Ico (k_act r) N, ∀ k ≤ N, ∀ ω,
      (∑ j ∈ Finset.range k,
        if k' + 1 ≤ j ∧ j < τ_stop ω ∧
            (∀ m ∈ Finset.Icc (k' + 1) j, -W_crit r m < Z r m ω ∧ Z r m ω < 0) then
          μ.condExp ℱ j (fun ω' => (Z r (j + 1) ω' - Z r j ω') ^ 2) ω
        else 0) ≤ ν r k') :
    μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k_act r < k ∧ k ≤ τ_stop ω ∧ 0 ≤ Z r k ω) ≤
      μ.probOf (fun ω => ∃ i < N, i < τ_stop ω ∧ bad i ω) +
      ∑ r : ι, ∑ k' ∈ Finset.Ico (k_act r) N,
        Real.exp (-((W_crit r k' - B r k') ^ 2 / (2 * (ν r k' + (W_crit r k' - B r k') * B r k' / 3)))) := by
  have hSplit : ∀ ω,
      (∃ r : ι, ∃ k ≤ N, k_act r < k ∧ k ≤ τ_stop ω ∧ 0 ≤ Z r k ω) →
      (∃ i < N, i < τ_stop ω ∧ bad i ω) ∨
      (∃ r : ι, (∀ i < N, i < τ_stop ω → ¬ bad i ω) ∧
        ∃ k ≤ N, k_act r < k ∧ k ≤ τ_stop ω ∧ 0 ≤ Z r k ω) := by
    intro ω hEx
    by_cases hBad : ∃ i < N, i < τ_stop ω ∧ bad i ω
    · exact Or.inl hBad
    · right
      push Not at hBad
      rcases hEx with ⟨r, hr⟩
      exact ⟨r, hBad, hr⟩
  calc μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k_act r < k ∧ k ≤ τ_stop ω ∧ 0 ≤ Z r k ω)
      ≤ μ.probOf (fun ω =>
          (∃ i < N, i < τ_stop ω ∧ bad i ω) ∨
          (∃ r : ι, (∀ i < N, i < τ_stop ω → ¬ bad i ω) ∧
            ∃ k ≤ N, k_act r < k ∧ k ≤ τ_stop ω ∧ 0 ≤ Z r k ω)) := μ.probOf_mono hSplit
    _ ≤ μ.probOf (fun ω => ∃ i < N, i < τ_stop ω ∧ bad i ω) +
        μ.probOf (fun ω => ∃ r : ι, (∀ i < N, i < τ_stop ω → ¬ bad i ω) ∧
          ∃ k ≤ N, k_act r < k ∧ k ≤ τ_stop ω ∧ 0 ≤ Z r k ω) := μ.probOf_or_le _ _
    _ ≤ μ.probOf (fun ω => ∃ i < N, i < τ_stop ω ∧ bad i ω) +
        ∑ r : ι, μ.probOf (fun ω => (∀ i < N, i < τ_stop ω → ¬ bad i ω) ∧
          ∃ k ≤ N, k_act r < k ∧ k ≤ τ_stop ω ∧ 0 ≤ Z r k ω) :=
        add_le_add le_rfl (μ.probOf_exists_univ_le _)
    _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun r _ =>
        stopped_criticalWindow_trunc_freedman_single μ ℱ N τ_stop hτ (Z r) (hAdapt r)
          (k_act r) (hkAct r) (W_crit r) bad (hInit r) (B r) (ν r)
          (hBPos r) (hνPos r) (hMargin r) (hSuperCrit r) (hJumpGood r) (hQuad r))

/-- **UNIFORM EXPONENT COROLLARY FOR `FailureRule` ON `Fin (N + 1) → S`**:
    If `rFail` triggers only when `∃ r : ι, k_act r < k.1 ∧ 0 ≤ Z_pref r k pref`, and every
    `(r, k')` has Freedman ratio `≥ R_F` (`R_F * 2 (ν + a B / 3) ≤ a²`), then
    `P(prefixStop rFail ≤ N ∧ prefixStop rFail ≤ prefixStop rStop) ≤ P(global bad) + |ι| * N * exp(-R_F)`! -/
theorem stopped_criticalWindow_failureRule_tail {S ι : Type*} [Fintype S] [Fintype ι] {N : ℕ}
    (μ : FinProbSpace (Fin (N + 1) → S))
    (rStop rFail : FailureRule S N)
    (Z_pref : ι → (k : Fin (N + 1)) → (Fin (k.1 + 1) → S) → ℝ)
    (k_act : ι → ℕ) (hkAct : ∀ r, k_act r ≤ N)
    (hFailImp : ∀ k pref, rFail k pref → ∃ r : ι, k_act r < k.1 ∧ 0 ≤ Z_pref r k pref)
    (W_crit : ι → ℕ → ℝ)
    (bad : ℕ → (Fin (N + 1) → S) → Prop)
    (hInit : ∀ r ω, k_act r < prefixStop rStop ω →
      liftPrefixProc Z_pref r (k_act r) ω ≤ -W_crit r (k_act r))
    (B ν : ι → ℕ → ℝ)
    (hBPos : ∀ r, ∀ k' ∈ Finset.Ico (k_act r) N, 0 < B r k')
    (hνPos : ∀ r, ∀ k' ∈ Finset.Ico (k_act r) N, 0 < ν r k')
    (hMargin : ∀ r, ∀ k' ∈ Finset.Ico (k_act r) N, 0 < W_crit r k' - B r k')
    {R_F : ℝ}
    (hRatio : ∀ r, ∀ k' ∈ Finset.Ico (k_act r) N,
      R_F * (2 * (ν r k' + (W_crit r k' - B r k') * B r k' / 3)) ≤ (W_crit r k' - B r k') ^ 2)
    (hSuperCrit : ∀ r, ∀ j < N, k_act r < j → ∀ ω,
      j < prefixStop rStop ω → -W_crit r j < liftPrefixProc Z_pref r j ω →
      liftPrefixProc Z_pref r j ω < 0 →
      μ.condExp (pathFiltration S N) j
        (fun ω' => liftPrefixProc Z_pref r (j + 1) ω' - liftPrefixProc Z_pref r j ω') ω ≤ 0)
    (hJumpGood : ∀ r, ∀ k' ∈ Finset.Ico (k_act r) N, ∀ j < N, k' ≤ j → ∀ ω,
      j < prefixStop rStop ω → ¬ bad j ω →
      liftPrefixProc Z_pref r (j + 1) ω - liftPrefixProc Z_pref r j ω ≤ B r k')
    (hQuad : ∀ r, ∀ k' ∈ Finset.Ico (k_act r) N, ∀ k ≤ N, ∀ ω,
      (∑ j ∈ Finset.range k,
        if k' + 1 ≤ j ∧ j < prefixStop rStop ω ∧
            (∀ m ∈ Finset.Icc (k' + 1) j,
              -W_crit r m < liftPrefixProc Z_pref r m ω ∧ liftPrefixProc Z_pref r m ω < 0) then
          μ.condExp (pathFiltration S N) j
            (fun ω' => (liftPrefixProc Z_pref r (j + 1) ω' - liftPrefixProc Z_pref r j ω') ^ 2) ω
        else 0) ≤ ν r k') :
    μ.probOf (fun ω => prefixStop rFail ω ≤ N ∧ prefixStop rFail ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => ∃ i < N, i < prefixStop rStop ω ∧ bad i ω) +
      (Fintype.card ι : ℝ) * (N : ℝ) * Real.exp (-R_F) := by
  have hImp : ∀ ω, (prefixStop rFail ω ≤ N ∧ prefixStop rFail ω ≤ prefixStop rStop ω) →
      ∃ r : ι, ∃ k ≤ N, k_act r < k ∧ k ≤ prefixStop rStop ω ∧ 0 ≤ liftPrefixProc Z_pref r k ω := by
    intro ω ⟨hLeN, hLeStop⟩
    have hTrig : rFail ⟨prefixStop rFail ω, Nat.lt_succ_of_le hLeN⟩
        (pathPrefix ω ⟨prefixStop rFail ω, Nat.lt_succ_of_le hLeN⟩) :=
      ((firstFailure_eq_iff (fun t => rFail t (pathPrefix ω t))
        ⟨prefixStop rFail ω, Nat.lt_succ_of_le hLeN⟩).mp rfl).1
    rcases hFailImp ⟨prefixStop rFail ω, Nat.lt_succ_of_le hLeN⟩ _ hTrig with ⟨r, hGt, hGe0⟩
    refine ⟨r, prefixStop rFail ω, hLeN, hGt, hLeStop, ?_⟩
    unfold liftPrefixProc
    rw [dif_pos hLeN]
    exact hGe0
  have hFam := stopped_criticalWindow_trunc_freedman_family μ (pathFiltration S N) N
    (prefixStop rStop) (fun j hj => prefixStop_gt_isMeasurable hj.le rStop)
    (liftPrefixProc Z_pref) (fun r k hk => liftPrefixProc_isMeasurable Z_pref r k hk)
    k_act hkAct W_crit bad hInit B ν hBPos hνPos hMargin hSuperCrit hJumpGood hQuad
  have hSumLe :
      (∑ r : ι, ∑ k' ∈ Finset.Ico (k_act r) N,
        Real.exp (-((W_crit r k' - B r k') ^ 2 / (2 * (ν r k' + (W_crit r k' - B r k') * B r k' / 3))))) ≤
      (Fintype.card ι : ℝ) * (N : ℝ) * Real.exp (-R_F) := by
    calc _ ≤ ∑ r : ι, ∑ _k' ∈ Finset.Ico (k_act r) N, Real.exp (-R_F) := by
            refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun k' hk' => ?_
            apply Real.exp_le_exp.mpr
            have hDen : 0 < 2 * (ν r k' + (W_crit r k' - B r k') * B r k' / 3) := by
              have h1 := hνPos r k' hk'
              have h2 := hMargin r k' hk'
              have h3 := hBPos r k' hk'
              positivity
            have hDiv : R_F ≤ (W_crit r k' - B r k') ^ 2 / (2 * (ν r k' + (W_crit r k' - B r k') * B r k' / 3)) :=
              (le_div_iff₀ hDen).mpr (hRatio r k' hk')
            linarith
      _ = ∑ r : ι, ((Finset.Ico (k_act r) N).card : ℝ) * Real.exp (-R_F) := by
            refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _r : ι, (N : ℝ) * Real.exp (-R_F) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hCard : ((Finset.Ico (k_act r) N).card : ℝ) ≤ (N : ℝ) := by
              rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le N (k_act r)
            exact mul_le_mul_of_nonneg_right hCard (Real.exp_pos _).le
      _ = (Fintype.card ι : ℝ) * (N : ℝ) * Real.exp (-R_F) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact le_trans (le_trans (μ.probOf_mono hImp) hFam) (add_le_add le_rfl hSumLe)

/-- **TOWER-PROPERTY GLOBAL BAD-STEP PROBABILITY BOUND**:
    If `P(bad j | ℱ_j) ≤ p_bad` on every good trajectory step `j < prefixStop rStop ω`, then
    `P(∃ i < N, i < prefixStop rStop ω ∧ bad i ω) ≤ N * p_bad`! -/
theorem probOf_exists_prefixStop_bad_le {S : Type*} [Fintype S] {N : ℕ}
    (μ : FinProbSpace (Fin (N + 1) → S))
    (rStop : FailureRule S N)
    (bad : ℕ → (Fin (N + 1) → S) → Prop)
    {p_bad : ℝ} (hp0 : 0 ≤ p_bad)
    (hCondBad : ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      μ.condExp (pathFiltration S N) j (fun ω' => if bad j ω' then (1 : ℝ) else 0) ω ≤ p_bad) :
    μ.probOf (fun ω => ∃ i < N, i < prefixStop rStop ω ∧ bad i ω) ≤ (N : ℝ) * p_bad := by
  have hExEq : (fun ω => ∃ i < N, i < prefixStop rStop ω ∧ bad i ω) =
      fun ω => ∃ i ∈ Finset.range N, i < prefixStop rStop ω ∧ bad i ω := by
    funext ω; exact propext ⟨fun ⟨i, hi, h⟩ => ⟨i, Finset.mem_range.mpr hi, h⟩,
      fun ⟨i, hi, h⟩ => ⟨i, Finset.mem_range.mp hi, h⟩⟩
  rw [hExEq]
  calc μ.probOf (fun ω => ∃ i ∈ Finset.range N, i < prefixStop rStop ω ∧ bad i ω)
      ≤ ∑ j ∈ Finset.range N, μ.probOf (fun ω => j < prefixStop rStop ω ∧ bad j ω) :=
          μ.probOf_exists_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, p_bad := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjN : j < N := Finset.mem_range.mp hj
          have hProbEq : μ.probOf (fun ω => j < prefixStop rStop ω ∧ bad j ω) =
              μ.expect (fun ω => (if j < prefixStop rStop ω then (1 : ℝ) else 0) *
                (if bad j ω then (1 : ℝ) else 0)) := by
            unfold FinProbSpace.probOf FinProbSpace.expect
            refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases h1 : j < prefixStop rStop ω <;> by_cases h2 : bad j ω <;> simp [h1, h2]
          have hIndMeas : IsMeasurable (pathFiltration S N) j
              (fun ω => if j < prefixStop rStop ω then (1 : ℝ) else 0) := by
            intro ω₁ ω₂ hEq
            have hIff : j < prefixStop rStop ω₁ ↔ j < prefixStop rStop ω₂ :=
              decide_eq_decide.mp (prefixStop_gt_isMeasurable hjN.le rStop ω₁ ω₂ hEq)
            simp only [hIff]
          rw [hProbEq, ← μ.expect_mul_condExp (pathFiltration S N) j hIndMeas]
          calc μ.expect (fun ω => (if j < prefixStop rStop ω then (1 : ℝ) else 0) *
                  μ.condExp (pathFiltration S N) j (fun ω' => if bad j ω' then (1 : ℝ) else 0) ω)
              ≤ μ.expect (fun _ => p_bad) := by
                  refine μ.expect_mono fun ω => ?_
                  split_ifs with hStop
                  · rw [one_mul]; exact hCondBad j hjN ω hStop
                  · rw [zero_mul]; exact hp0
            _ = p_bad := μ.expect_const p_bad
    _ = (N : ℝ) * p_bad := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end NoThreeInLine.Closure
