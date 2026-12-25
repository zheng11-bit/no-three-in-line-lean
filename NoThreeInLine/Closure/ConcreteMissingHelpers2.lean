import NoThreeInLine.Closure.ConcreteGloBaseTails
import NoThreeInLine.Closure.ConcreteExtFamilyInst
import NoThreeInLine.Closure.ConcreteMissingHelpers

/-!
# Wrapper lemmas referenced by `ConcreteExtHighSlopeRes` / `ConcreteExtPreExtCore` (`ConcreteMissingHelpers2`)

* `exists_N_ext_pairPerStep_le_one` — explicit-argument form of `exists_N_sharp_pairOverlap_le_one`;
* `exists_N_concreteQRef_sharp_lower` — the active-cell triple (cell-β lower bound, sharp `Q_ref`
  lower bound, `2 ≤ Q_ref`) extracted from `exists_N_band2_base_invariants`.
-/

namespace NoThreeInLine.Closure

open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process

theorem exists_N_ext_pairPerStep_le_one (eta1 : ℝ) (hEta : 0 < eta1) (c_cell c_qRef : ℝ)
    (hcCell : 0 < c_cell) (hcQ : 0 < c_qRef) (m_tot : ℕ) :
    ∃ N_pair : ℕ, 3 ≤ N_pair ∧ ∀ n ≥ N_pair,
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ eta1)
      let Q_min : ℝ := c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
      let p_col_max : ℝ :=
        (64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) +
        (64 / 3) * (extMomentOrder n : ℝ) / Q_min
      let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
      0 < RB2 ∧
      ((Nat.floor (certMass * (n : ℝ)) : ℝ) *
        ((((extMomentOrder n * m_tot : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ 1 :=
  exists_N_sharp_pairOverlap_le_one hEta hcCell hcQ m_tot

theorem exists_N_concreteQRef_sharp_lower (R0 M_dir : ℕ) (C0 uMax eta1 : ℝ)
    (hR0 : 0 < R0) (hC0 : 0 ≤ C0) (hEta : 0 ≤ eta1) (huMax : uMax = 165000)
    (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    {N_qSl : ℕ} (hNqSl3 : 3 ≤ N_qSl)
    (hQSlLive : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ eta1)
      ∀ c : PaperRefinedCell R0, paperRefinedCellIsLive R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n R0 c →
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) :
    ∃ c_cell : ℝ, 0 < c_cell ∧ ∃ N_q : ℕ, 3 ≤ N_q ∧ ∀ n ≥ N_q, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ eta1)
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ c ∈ spec.A_cur k,
        c_cell * ((n : ℝ) ^ 2) ≤
          ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) *
          ∏ d : PaperBand1DirIdx R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d.1 (c.band1Band d) ∧
        c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c ∧
        2 ≤ concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c := by
  subst huMax
  obtain ⟨c_cell, hcCellPos, N_base, hNbase3, hBase⟩ :=
    exists_N_band2_base_invariants R0 M_dir hR0 hM hDiv80k hMSize hC0 hEta hNqSl3 hQSlLive
  exact ⟨c_cell, hcCellPos, N_base, hNbase3, fun n hn hnPos k hk c hc => (hBase n hn hnPos).2.1 k hk c hc⟩

/-- Upper bound `egloMicroGridM p n ≤ 2 * n ^ (p.eta1 / 3)` for `n ≥ 3`. -/
theorem egloMicroGridM_le_two_rpow (p : ScheduleBase) {n : ℕ} (hn3 : 3 ≤ n) :
    (egloMicroGridM p n : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hPow1 : (1 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 3) :=
    Real.one_le_rpow hn1 (by linarith [p.eta1_pos])
  unfold egloMicroGridM
  rw [Nat.cast_max, Nat.cast_one]
  refine max_le (by linarith) ?_
  have hCeil : (Nat.ceil ((n : ℝ) ^ (p.eta1 / 3)) : ℝ) < (n : ℝ) ^ (p.eta1 / 3) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  linarith

end NoThreeInLine.Closure
