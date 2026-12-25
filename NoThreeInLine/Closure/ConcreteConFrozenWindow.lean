import NoThreeInLine.Closure.ConcreteConPowerWindow
import NoThreeInLine.Closure.ConcreteConWindowReference

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process
open Filter

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- An initial polynomial lower bound and relative tracking on a short window
    give both the initial open-set budget and the retention of those sites. -/
theorem exists_concreteQRef_frozenWindow_openBounds (R₀ M_dir : ℕ)
    {C₀ uMax eta1 cOpen C_tol b γ σ δ : ℝ}
    (hC : 0 ≤ C₀) (hU : 0 ≤ uMax) (hEta : 0 ≤ eta1)
    (hOpenConst : 0 < cOpen) (hTolConst : 0 ≤ C_tol)
    (hδ : 0 < δ) (hγ : δ < γ) (hσ : δ < σ) :
    ∃ N : ℕ, 100 ≤ N ∧ ∀ n ≥ N, ∀ (hn : 0 < n) (RB2 k m : ℕ),
      (m : ℝ) ≤ (n : ℝ) ^ (1 - γ) → k + m ≤ Nat.floor (certMass * (n : ℝ)) →
      ∀ (c : PaperRefinedCell R₀) (count : ℕ → ℕ),
        let qRef := fun t => concreteQRef hn R₀ M_dir RB2 C₀ uMax eta1 (k + t) c
        let tol := C_tol * (n : ℝ) ^ (-σ)
        let ε := (n : ℝ) ^ (-δ)
        cOpen * (n : ℝ) ^ (1 + b) ≤ qRef 0 →
        (∀ t ≤ m, |(count t : ℝ) - qRef t| ≤ tol * qRef t) →
        (∀ t ≤ k + m, ∀ d : PaperBand1DirIdx R₀,
          band1CumLoadStep M_dir n t d.1 (c.band1Band d) ≤ 2 - 0.45 * certEpsDir) →
        0 < ε ∧ ε ≤ 1 / 16 ∧
        (cOpen / 2) * (n : ℝ) ^ (1 + b) ≤ (count 0 : ℝ) ∧
        ∀ t ≤ m, count t ≠ 0 ∧ (1 - ε / 8) * (count 0 : ℝ) ≤ (count t : ℝ) := by
  let D := (Fintype.card (PaperBand1DirIdx R₀) : ℝ)
  let β_min := 0.225 * certEpsDir
  let A := 20 * C₀ * uMax * eta1 + certAlphaDiscDerivMax
  let C := (D + 1) * certMaxStageRate / β_min + A + certAlphaDiscStepLip / 2
  have hC0 : 0 ≤ C := (concreteQRef_window_loss_le (by decide : 3 ≤ 3) R₀ 0 hC hU hEta).1
  obtain ⟨N, hN, hBudget⟩ := exists_seqGridWindow_retentionBudget (C_tol := C_tol) hC0 hδ hγ hσ
  refine ⟨N, hN, ?_⟩
  intro n hnGe hn RB2 k m hm hEnd c count qRef tol ε hQ0 hTrack hCap
  have hn3 : 3 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hTol0 : 0 ≤ tol := mul_nonneg hTolConst (Real.rpow_nonneg hnPos.le _)
  have hRPos : 0 < qRef 0 := (mul_pos hOpenConst (Real.rpow_pos_of_pos hnPos _)).trans_le hQ0
  obtain ⟨hε0, hε16, hTolSmall⟩ := hBudget n hnGe hm (tol := tol) (loss := 0) le_rfl (by
    exact mul_nonneg (mul_nonneg hC0 (by positivity))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))))
  have hTolHalf : tol ≤ 1 / 2 := by linarith only [hTolSmall, hε16]
  have hInitial := seqGridOpen_powerLower_of_relativeTracking hTolHalf hQ0 hRPos.le (hTrack 0 (Nat.zero_le m))
  have hInitialPos : 0 < count 0 := Nat.cast_pos.mp
    ((mul_pos (half_pos hOpenConst) (Real.rpow_pos_of_pos hnPos _)).trans_le hInitial)
  refine ⟨hε0, hε16, hInitial, fun t ht => ?_⟩
  let loss := (t : ℝ) * (certMaxStageRate / (n : ℝ)) / β_min
  let E := (t : ℝ) * ((A + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)))
  obtain ⟨_, hE0, hLoss0, hRaw⟩ := concreteQRef_window_loss_le hn3 R₀ t hC hU hEta
  change 0 ≤ E at hE0
  change 0 ≤ loss at hLoss0
  change (D + 1) * loss + E ≤ C * ((t : ℝ) / (n : ℝ)) * Real.log (n : ℝ) at hRaw
  have htReal : (t : ℝ) ≤ (n : ℝ) ^ (1 - γ) := (Nat.cast_le.mpr ht).trans hm
  have hAll := (hBudget n hnGe htReal (tol := tol) le_rfl hRaw).2.2
  have hBand0 : 0 ≤ D * loss := mul_nonneg (Nat.cast_nonneg _) hLoss0
  have hLossOne : loss ≤ 1 := by linarith only [hAll, hε16, hTol0, hBand0, hE0]
  have hRefBudget : 2 * tol + (D * loss + E) ≤ ε / 8 := by linarith only [hAll, hLoss0]
  have hRefLe : D * loss + E ≤ 1 := by linarith only [hRefBudget, hTol0, hε16]
  have hRef := concreteQRef_window_linearLower hn3 R₀ M_dir RB2 C₀ uMax eta1 k t
    (by omega) c (fun j hj => hCap j (by omega)) hLossOne hE0 hRefLe
  exact seqGridRetention_of_reference_window hInitialPos hRPos.le hTol0 (by linarith only [hTolHalf])
    (add_nonneg hBand0 hE0) hε0.le (by linarith only [hε16]) hRefBudget
    (by simpa only [qRef, Nat.add_zero] using hRef) (hTrack 0 (Nat.zero_le m)) (hTrack t ht)

/-- The polynomial upper bound on activation length leaves a spare tick in
    every stage, uniformly at all sufficiently large grid sizes. -/
theorem exists_certStage_shortWindow_room {γ : ℝ} (hγ : 0 < γ) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, ∀ m : ℕ,
      (m : ℝ) ≤ (n : ℝ) ^ (1 - γ) → m + 1 ≤ n / certMassDen := by
  have hDenNat : 0 < certMassDen := by norm_num [certMassDen]
  have hDen : (0 : ℝ) < certMassDen := Nat.cast_pos.mpr hDenNat
  have hPow : Tendsto (fun n : ℕ => (n : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hPow (2 * (certMassDen : ℝ))
  refine ⟨max 3 (max (2 * certMassDen) N), le_max_left 3 _, ?_⟩
  intro n hn m hm
  have hnNat : 2 * certMassDen ≤ n := by omega
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hLarge : 2 * (certMassDen : ℝ) ≤ (n : ℝ) ^ γ := hN n (by omega)
  have hSmall : (m : ℝ) ≤ (n : ℝ) / (2 * (certMassDen : ℝ)) := calc
    _ ≤ (n : ℝ) ^ (1 - γ) := hm
    _ = (n : ℝ) / (n : ℝ) ^ γ := by rw [Real.rpow_sub hnPos, Real.rpow_one]
    _ ≤ _ := div_le_div_of_nonneg_left hnPos.le (by positivity) hLarge
  have hMul := (le_div_iff₀ (show 0 < 2 * (certMassDen : ℝ) by positivity)).mp hSmall
  have hHalf : 2 * (certMassDen : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnNat
  have hAll : ((m : ℝ) + 1) * (certMassDen : ℝ) ≤ n := by nlinarith only [hMul, hHalf]
  exact (Nat.le_div_iff_mul_le hDenNat).mpr (by exact_mod_cast hAll)

/-- Every late window of the paper lies in one stage, has the desired power
    lower bound, and ends within the discrete horizon. -/
theorem exists_certStage_lateWindow_geometry {aLate aFull γ : ℝ}
    (hExp : aLate < aFull) (hγ : 0 < γ) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, ∀ (stage : Fin 10594) (k_act : ℕ),
      let k₀ := certTick (unifiedCumMassNum stage.castSucc) n
      let k₁ := k₀ + Nat.ceil ((↑(k_act - k₀) : ℝ) / Real.log n)
      (n : ℝ) ^ aFull ≤ (↑(k_act - k₀) : ℝ) →
      (↑(k_act - k₀) : ℝ) ≤ (n : ℝ) ^ (1 - γ) →
      k₀ < k₁ ∧ k₁ ≤ k_act ∧ ∀ k, k₁ ≤ k → k ≤ k_act →
        let m := k - k₀
        0 < m ∧ (n : ℝ) ^ aLate ≤ (m : ℝ) ∧ (m : ℝ) ≤ (n : ℝ) ^ (1 - γ) ∧
        m + 1 ≤ n / certMassDen ∧ k ≤ Nat.floor (certMass * (n : ℝ)) := by
  obtain ⟨N_late, hN, hLate⟩ := exists_seqGridLateWindow_length hExp
  obtain ⟨N_room, _, hRoom⟩ := exists_certStage_shortWindow_room hγ
  refine ⟨max N_late N_room, hN.trans (le_max_left _ _), ?_⟩
  intro n hn stage k_act k₀ k₁ hLo hHi
  have hnLate : N_late ≤ n := (le_max_left _ _).trans hn
  have hnRoom : N_room ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hSplit, hLen⟩ := hLate n hnLate (k₀ := k₀) (k_act := k_act) hLo
  have hn3 : 3 ≤ n := hN.trans hnLate
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hDistance : 0 < k₁ - k₀ := Nat.cast_pos.mp
    ((Real.rpow_pos_of_pos hnPos _).trans_le (hLen k₁ le_rfl))
  have hk₁ : k₀ < k₁ := by omega
  refine ⟨hk₁, hSplit, ?_⟩
  intro k hk₁k hkAct m
  have hmPos : 0 < m := by dsimp only [m]; omega
  have hmHi : (m : ℝ) ≤ (n : ℝ) ^ (1 - γ) := (Nat.cast_le.mpr (Nat.sub_le_sub_right hkAct _)).trans hHi
  have hmRoom := hRoom n hnRoom m hmHi
  have hEnd := certStage_shortWindow_end_le_horizon stage hmRoom
  exact ⟨hmPos, hLen k hk₁k, hmHi, hmRoom, by dsimp only [m] at hEnd; omega⟩

/-- The directional capacity of the certified density bounds the Band-1
    loads at every time of every window. -/
theorem exists_frozenWindow_band1_loadCap {R₀ M_dir : ℕ}
    (hM : 0 < M_dir) (hDiv : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hDir : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, ∀ t ≤ Nat.floor (certMass * (n : ℝ)),
      ∀ (d : PaperBand1DirIdx R₀) (b : ℤ),
        band1CumLoadStep M_dir n t d.1 b ≤ 2 - 0.45 * certEpsDir := by
  let B : ℝ := (3 / 100 : ℝ) * certEpsDir
  have hB : 0 < B := by dsimp only [B]; unfold certEpsDir; norm_num
  let cut := Nat.ceil (((10594 : ℝ) * certMaxStageRate) / B)
  refine ⟨max 3 cut, le_max_left _ _, ?_⟩
  intro n hn t ht d b
  have hn3 : 3 ≤ n := (le_max_left 3 cut).trans hn
  have hcut : cut ≤ n := (le_max_right 3 cut).trans hn
  have hSize : (10594 : ℝ) * certMaxStageRate ≤ B * (n : ℝ) := by
    have hCeil : ((10594 : ℝ) * certMaxStageRate) / B ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hcut)
    simpa only [mul_comm (n : ℝ) B] using (div_le_iff₀ hB).mp hCeil
  have hCap := band1CumLoadStep_le_cap_of_dirCap (by omega : 0 < n) hM hDiv hDir hMSize hSize d b
  rw [show (45 / 100 : ℝ) = 0.45 by norm_num] at hCap
  refine le_trans ?_ hCap
  unfold band1CumLoadStep band1CumLoadStepGen
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
      (fun j _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le)) (by positivity)

end NoThreeInLine.Closure
