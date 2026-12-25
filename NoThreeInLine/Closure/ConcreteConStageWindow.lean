import NoThreeInLine.Closure.ConcreteStoppingRules
import NoThreeInLine.Closure.ConcretePaperProcessWindow
import NoThreeInLine.Continuum.CertM400ValPos

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine.Continuum

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private lemma certTick_monotone (n : ℕ) : Monotone fun a => certTick a n := by
  intro a b h; unfold certTick
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right n h) _) _)

private lemma certStage_tick_unique {n j : ℕ} {s₁ s₂ : Fin 10594}
    (h₁ : certTick (unifiedCumMassNum s₁.castSucc) n ≤ j ∧ j < certTick (unifiedCumMassNum s₁.succ) n)
    (h₂ : certTick (unifiedCumMassNum s₂.castSucc) n ≤ j ∧ j < certTick (unifiedCumMassNum s₂.succ) n) : s₁ = s₂ := by
  have disj {s t : Fin 10594} (h : s < t)
      (a : j < certTick (unifiedCumMassNum s.succ) n) (b : certTick (unifiedCumMassNum t.castSucc) n ≤ j) : False := by
    have hm : s.succ ≤ t.castSucc := Fin.le_iff_val_le_val.mpr (by
      have := Fin.lt_iff_val_lt_val.mp h; change s.1 + 1 ≤ t.1; omega)
    exact (Nat.not_lt_of_ge ((certTick_monotone n (unifiedCumMassNum_strictMono.monotone hm)).trans b)) a
  rcases lt_trichotomy s₁ s₂ with h | h | h
  · exact (disj h h₁.2 h₂.1).elim
  · exact h
  · exact (disj h h₂.2 h₁.1).elim

private theorem certStageOfStep_eq_iff_window {n j : ℕ} (hj : j < Nat.floor (certMass * (n : ℝ)))
    (st : Fin 10594) : certStageOfStep n j = st ↔
      certTick (unifiedCumMassNum st.castSucc) n ≤ j ∧ j < certTick (unifiedCumMassNum st.succ) n := by
  have h := certStageOfStep_window hj
  exact ⟨fun hEq => hEq ▸ h, fun hSt => certStage_tick_unique h hSt⟩

/-- Every unified stage `st : Fin 10594` spans at least `n / certMassDen` integer ticks! -/
private theorem certStage_tick_gap_ge (st : Fin 10594) (n : ℕ) :
    certTick (unifiedCumMassNum st.castSucc) n + n / certMassDen ≤
      certTick (unifiedCumMassNum st.succ) n := by
  have hMass1 : 1 ≤ unifiedStageMassNum st := unifiedStageMassNum_pos st
  have hDenPos : 0 < certMassDen := by unfold certMassDen; omega
  have hSucc : unifiedCumMassNum st.castSucc + 1 ≤ unifiedCumMassNum st.succ := by
    rw [unifiedCumMassNum_succ st]; omega
  have hDivMul : (n / certMassDen) * certMassDen ≤ n := Nat.div_mul_le_self n certMassDen
  unfold certTick
  have h1 : (unifiedCumMassNum st.castSucc * n + certMassDen - 1) + (n / certMassDen) * certMassDen ≤
      unifiedCumMassNum st.succ * n + certMassDen - 1 := by
    have hMul := Nat.mul_le_mul_right n hSucc
    rw [Nat.add_mul, Nat.one_mul] at hMul
    omega
  have h2 := Nat.div_le_div_right (c := certMassDen) h1
  rwa [Nat.add_mul_div_right _ _ hDenPos] at h2

/-- Any short window `[k₀, k₀ + m₁)` starting at stage entry tick `k₀ = certTick (unifiedCumMassNum st.castSucc) n`
    with `m₁ ≤ n / certMassDen` and `k₀ + m₁ ≤ ⌊certMass * n⌋` stays strictly inside stage `st`! -/
private theorem certStageOfStep_eq_of_short_window {n : ℕ} (st : Fin 10594) {m₁ : ℕ}
    (hm₁ : m₁ ≤ n / certMassDen)
    (hEnd : certTick (unifiedCumMassNum st.castSucc) n + m₁ ≤ Nat.floor (certMass * (n : ℝ)))
    (t : Fin m₁) :
    certStageOfStep n (certTick (unifiedCumMassNum st.castSucc) n + t.1) = st := by
  have hkLtN : certTick (unifiedCumMassNum st.castSucc) n + t.1 < Nat.floor (certMass * (n : ℝ)) := by
    have := t.2; omega
  rw [certStageOfStep_eq_iff_window hkLtN]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have hGap := certStage_tick_gap_ge st n
  have := t.2; omega

private theorem existsUniformPositiveOnStages {I C : Type*}
    (stages : Finset I) (active : I → Finset C) (weight : I → C → ℝ)
    (hPos : ∀ s ∈ stages, ∀ c ∈ active s, 0 < weight s c) :
    ∃ p : ℝ, 0 < p ∧ ∀ s ∈ stages, ∀ c ∈ active s, p ≤ weight s c := by
  let cells := fun s => (active s).image (fun c => (s, c))
  let S := stages.biUnion cells
  have hMem (s : I) (hs : s ∈ stages) (c : C) (hc : c ∈ active s) : (s, c) ∈ S :=
    Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image_of_mem _ hc⟩
  by_cases hEmpty : S = ∅
  · refine ⟨1, zero_lt_one, fun s hs c hc => ?_⟩
    have h := hMem s hs c hc
    rw [hEmpty] at h
    exact (Finset.notMem_empty _ h).elim
  · let f := fun x : I × C => weight x.1 x.2
    have hEach : ∀ x ∈ S, 0 < f x := by
      intro x hx
      obtain ⟨s, hs, hc⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨c, hca, rfl⟩ := Finset.mem_image.mp hc
      exact hPos s hs c hca
    obtain ⟨x, hx, hLeast⟩ := S.exists_min_image f (Finset.nonempty_iff_ne_empty.mpr hEmpty)
    exact ⟨f x, hEach x hx, fun s hs c hc => hLeast (s, c) (hMem s hs c hc)⟩

private theorem unifiedStagePCellGen_pos_of_active (stageFn valFn : ℕ → ℕ → ℕ)
    (massFn : ℕ → ℕ) (hMass : ∀ j < 594, 0 < massFn j)
    (hVal : ∀ u < 400, ∀ v < 400, 0 < stageFn u v → 0 < valFn u v)
    {R0 M_dir : ℕ} (st : Fin 10594) (c : PaperRefinedCell R0)
    (hc : c ∈ unifiedStageActiveCellsGen stageFn R0 M_dir st) :
    0 < unifiedStagePCellGen valFn massFn R0 M_dir st c := by
  unfold unifiedStageActiveCellsGen at hc
  by_cases hPhase : st.val < 10000
  · rw [dif_pos hPhase] at hc
    have hArea := (Finset.mem_filter.mp hc).2
    unfold unifiedStagePCellGen
    rw [if_pos hPhase]
    positivity
  · rw [dif_neg hPhase] at hc
    rcases Finset.mem_filter.mp hc with ⟨_, hArea, _, hBatch⟩
    have hMassPos := hMass (st.val - 10000) (by omega)
    have hValPos := hVal _ c.coarseCell.2.2 _ c.coarseCell.1.2 (by omega)
    unfold unifiedStagePCellGen
    rw [if_neg hPhase]
    positivity

/-- A single positive lower bound for the probabilities of all active stage cells. -/
private theorem exists_pCell_pos_lower (R0 M_dir : ℕ) :
    ∃ p_min : ℝ, 0 < p_min ∧ ∀ (st : Fin 10594) (c : PaperRefinedCell R0),
      c ∈ unifiedStageActiveCells R0 M_dir st → p_min ≤ unifiedStagePCell R0 M_dir st c := by
  let active := unifiedStageActiveCells R0 M_dir
  let weight := unifiedStagePCell R0 M_dir
  have hPos (st : Fin 10594) (c : PaperRefinedCell R0) (hc : c ∈ active st) : 0 < weight st c :=
    unifiedStagePCellGen_pos_of_active (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass certStageMass_pos
      (fun u hu v hv => certValGrid_pos_of_stage_pos u v hu hv) st c hc
  obtain ⟨p, hp, hMin⟩ :=
    existsUniformPositiveOnStages (Finset.univ : Finset (Fin 10594)) active weight
      (fun s _ c hc => hPos s c hc)
  exact ⟨p, hp, fun s c hc => hMin s (Finset.mem_univ _) c hc⟩


/-- A single constant controls all actual short activation windows in the schedule. -/
theorem exists_concretePaperSpecFull_shortWindow_cellMeans (R₀ M_dir : ℕ) :
    ∃ p_min : ℝ, 0 < p_min ∧
      ∀ {n m : ℕ} (hn : 0 < n) (RB2 : ℕ) (C₀ uMax eta1 : ℝ) (stage : Fin 10594),
        m ≤ n / certMassDen →
        certTick (unifiedCumMassNum stage.castSucc) n + m ≤ Nat.floor (certMass * (n : ℝ)) →
        let k₀ := certTick (unifiedCumMassNum stage.castSucc) n
        let spec := concretePaperSpecFull hn R₀ M_dir RB2 C₀ uMax eta1
        let A := unifiedStageActiveCells R₀ M_dir stage
        (∀ t : Fin m, spec.A_cur (k₀ + t.1) = A) ∧
          ∀ c ∈ A,
            let μ := ∑ t : Fin m, if c ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c else 0
            (m : ℝ) * p_min ≤ μ ∧ μ ≤ (m : ℝ) := by
  obtain ⟨p_min, hp, hP⟩ := exists_pCell_pos_lower R₀ M_dir
  refine ⟨p_min, hp, ?_⟩
  intro n m hn RB2 C₀ uMax eta1 stage hm hEnd k₀ spec A
  have hStage (t : Fin m) : certStageOfStep n (k₀ + t.1) = stage :=
    certStageOfStep_eq_of_short_window stage hm hEnd t
  constructor
  · intro t
    change unifiedStageActiveCells R₀ M_dir (certStageOfStep n (k₀ + t.1)) = A
    rw [hStage t]
  · intro c hc
    exact concretePaperSpecFull_stageWindow_cellExpect_bounds hn R₀ M_dir RB2 C₀ uMax eta1
      stage hStage c hc (hP stage c hc)

/-- The actual stage supplies the deterministic inputs to the SeqGrid window bound. -/
theorem exists_concretePaperSpecFull_shortWindow_seqGridParameters (R₀ M_dir : ℕ) :
    ∃ p_min : ℝ, 0 < p_min ∧
      ∀ {n m : ℕ} (hn : 0 < n) (RB2 : ℕ) (C₀ uMax eta1 : ℝ) (stage : Fin 10594),
        0 < m →
        m ≤ n / certMassDen →
        certTick (unifiedCumMassNum stage.castSucc) n + m ≤ Nat.floor (certMass * (n : ℝ)) →
        ∀ (st₀ : NoThreeInLine.Process.FullProcessState n (PaperBand1LineIdx n R₀)) (ε : ℝ),
          let k₀ := certTick (unifiedCumMassNum stage.castSucc) n
          let spec := concretePaperSpecFull hn R₀ M_dir RB2 C₀ uMax eta1
          let A := unifiedStageActiveCells R₀ M_dir stage
          let μ := fun c => ∑ t : Fin m,
            if c ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c else 0
          let F := fun c => st₀.openSet ∩ spec.cellPts c
          (∀ c ∈ A, (m : ℝ) ≤ (ε / 4) * ((F c).card : ℝ)) →
          (∀ t : Fin m, spec.A_cur (k₀ + t.1) ⊆ A) ∧
          (∀ c ∈ A, (F c).Nonempty) ∧
          (∀ c : {c // c ∈ A}, (m : ℝ) * p_min ≤ μ c.1) ∧
          (∀ c : {c // c ∈ A}, μ c.1 ≤ (m : ℝ)) ∧
          (∀ c : {c // c ∈ A}, μ c.1 / ((F c.1).card : ℝ) ≤ ε / 4) := by
  obtain ⟨p_min, hp, hMeans⟩ := exists_concretePaperSpecFull_shortWindow_cellMeans R₀ M_dir
  refine ⟨p_min, hp, ?_⟩
  intro n m hn RB2 C₀ uMax eta1 stage hmPos hShort hEnd st₀ ε k₀ spec A μ F hLength
  obtain ⟨hActive, hBounds⟩ := hMeans hn RB2 C₀ uMax eta1 stage hShort hEnd
  have hCard (c : PaperRefinedCell R₀) (hc : c ∈ A) : 0 < (F c).card := by
    apply Nat.pos_of_ne_zero
    intro hZero
    have h := hLength c hc
    rw [hZero, Nat.cast_zero, mul_zero] at h
    exact (not_le_of_gt (Nat.cast_pos.mpr hmPos)) h
  refine ⟨fun t => (hActive t).le, fun c hc => Finset.card_pos.mp (hCard c hc),
    fun c => (hBounds c.1 c.2).1, fun c => (hBounds c.1 c.2).2, ?_⟩
  intro c
  exact (div_le_iff₀ (Nat.cast_pos.mpr (hCard c.1 c.2))).mpr
    ((hBounds c.1 c.2).2.trans (hLength c.1 c.2))

/-- The least window length meeting the lower expected-visit budget. -/
noncomputable def seqGridMinWindow (ε p_min : ℝ) : ℕ :=
  Nat.ceil (8 / (ε * p_min))

theorem seqGridMinWindow_le_iff {ε p_min : ℝ} (hε : 0 < ε) (hp : 0 < p_min) (m : ℕ) :
    seqGridMinWindow ε p_min ≤ m ↔ 8 ≤ ε * ((m : ℝ) * p_min) := by
  rw [seqGridMinWindow, Nat.ceil_le, div_le_iff₀ (mul_pos hε hp)]
  rw [mul_left_comm (m : ℝ) ε p_min]

theorem seqGridMinWindow_budget {ε p_min : ℝ} (hε : 0 < ε) (hp : 0 < p_min) :
    0 < (seqGridMinWindow ε p_min : ℝ) * p_min ∧
      8 ≤ ε * ((seqGridMinWindow ε p_min : ℝ) * p_min) := by
  have h := (seqGridMinWindow_le_iff hε hp _).mp le_rfl
  refine ⟨?_, h⟩
  by_contra! hNonpos
  have hMul := mul_nonpos_of_nonneg_of_nonpos hε.le hNonpos
  linarith

/-- Reserving one extra tick absorbs the rounding at the end of the schedule. -/
theorem certStage_shortWindow_end_le_horizon (stage : Fin 10594) {n m : ℕ}
    (hRoom : m + 1 ≤ n / certMassDen) :
    certTick (unifiedCumMassNum stage.castSucc) n + m ≤ Nat.floor (certMass * (n : ℝ)) := by
  let last : Fin 10595 := ⟨10594, by decide⟩
  let horizon := Nat.floor (certMass * (n : ℝ))
  have hLast : stage.succ ≤ last := by
    apply Fin.le_iff_val_le_val.mpr
    change stage.val + 1 ≤ 10594
    omega
  have hTickLe : certTick (unifiedCumMassNum stage.succ) n ≤
      certTick (unifiedCumMassNum last) n :=
    certTick_monotone n (unifiedCumMassNum_strictMono.monotone hLast)
  have hFinal : certTick (unifiedCumMassNum last) n ≤ horizon + 1 := by
    apply Nat.le_of_not_gt
    intro hBad
    have hCross : (((horizon + 1 : ℕ) : ℝ)) * (certMassDen : ℝ) <
        (unifiedCumMassNum last : ℝ) * (n : ℝ) := by
      exact_mod_cast (lt_certTick_iff.mp hBad)
    have hDen : (0 : ℝ) < certMassDen := by norm_num [certMassDen]
    rw [← lt_div_iff₀ hDen, mul_div_right_comm,
      show (unifiedCumMassNum last : ℝ) / (certMassDen : ℝ) = certMass from
        unifiedCumMassNum_final_div_eq_certMass] at hCross
    simp only [Nat.cast_add, Nat.cast_one] at hCross
    exact (not_lt_of_ge (Nat.lt_floor_add_one (certMass * (n : ℝ))).le) hCross
  have hGap := certStage_tick_gap_ge stage n
  change certTick (unifiedCumMassNum stage.castSucc) n + m ≤ horizon
  omega

theorem seqGridMinWindow_schedule_conditions (ε p_min : ℝ) (n : ℕ) (stage : Fin 10594)
    (hn : certMassDen * (seqGridMinWindow ε p_min + 1) ≤ n) :
    seqGridMinWindow ε p_min ≤ n / certMassDen ∧
      certTick (unifiedCumMassNum stage.castSucc) n + seqGridMinWindow ε p_min ≤
        Nat.floor (certMass * (n : ℝ)) := by
  have hDen : 0 < certMassDen := by norm_num [certMassDen]
  have hRoom : seqGridMinWindow ε p_min + 1 ≤ n / certMassDen :=
    (Nat.le_div_iff_mul_le hDen).mpr (by simpa only [Nat.mul_comm] using hn)
  exact ⟨(Nat.le_succ _).trans hRoom, certStage_shortWindow_end_le_horizon stage hRoom⟩

/-- Open-set tracking transfers its quantitative lower bound to the window budget. -/
theorem seqGridWindow_openBudget_of_not_ruleGloOpenLower {n N m : ℕ} {C L : Type*} [Fintype L]
    (spec : NoThreeInLine.Process.ThreeBandSpec n C L) (q_lo : ℕ → C → ℝ)
    (k : Fin (N + 1)) (hk : k.val < N)
    (pref : Fin (k.val + 1) → NoThreeInLine.Process.FullProcessState n L)
    (A : Finset C) (hActive : A ⊆ spec.A_cur k.val)
    {a : ℝ} (ha : 0 ≤ a) (hBudget : ∀ c ∈ A, (m : ℝ) ≤ a * q_lo k.val c)
    (hGood : ¬ ruleGloOpenLower spec q_lo k pref) :
    ∀ c ∈ A, (m : ℝ) ≤ a * (((pref (Fin.last k.val)).openSet ∩ spec.cellPts c).card : ℝ) := by
  intro c hc
  have hBound : q_lo k.val c ≤ (((pref (Fin.last k.val)).openSet ∩ spec.cellPts c).card : ℝ) :=
    le_of_not_gt (fun hBad => hGood ⟨hk, c, hActive hc, hBad⟩)
  exact (hBudget c hc).trans (mul_le_mul_of_nonneg_left hBound ha)

/-- The tracked relative error preserves the window budget at an open cell. -/
theorem seqGridWindow_openBudget_of_relativeTracking {m openCount : ℕ} {ε tol qRef : ℝ}
    (hε : 0 ≤ ε) (hTrack : |(openCount : ℝ) - qRef| ≤ tol * qRef)
    (hBudget : (m : ℝ) ≤ (ε / 4) * ((1 - tol) * qRef)) :
    (m : ℝ) ≤ (ε / 4) * (openCount : ℝ) := by
  have hOpen : (1 - tol) * qRef ≤ (openCount : ℝ) := by
    rw [sub_mul, one_mul]
    linarith only [(abs_le.mp hTrack).1]
  exact hBudget.trans (mul_le_mul_of_nonneg_left hOpen (div_nonneg hε (by norm_num)))

end NoThreeInLine.Closure
