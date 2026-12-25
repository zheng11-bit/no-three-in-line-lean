import Mathlib.Tactic
import NoThreeInLine.Continuum.PureBradyCore

namespace NoThreeInLine.Continuum.PureBradyCore

theorem bOffQ32_bounds {q : ℕ} (hq : q < 32) :
    400 * q + 32 + 420 ≤ bOffQ32 q ∧
      5110 * bOffQ32 q + 14540 ≤ 100000000 ∧ bOffQ32 q < 2 ^ 16 := by
  unfold bOffQ32
  omega

theorem nbQ32_bounds {q : ℕ} (hq : q < 32) :
    400 * 32 + (32 + q + 6) + bOffQ32 q ≤ nbQ32 q ∧ nbQ32 q < 2 ^ 16 := by
  unfold nbQ32 bOffQ32
  omega

theorem shiftQ32_bounds (q : ℕ) : 19 ≤ shiftQ32 q ∧ shiftQ32 q ≤ 25 := by
  unfold shiftQ32
  split_ifs <;> decide

set_option maxRecDepth 4096 in
theorem mulQ32_sound_fin : ∀ q : Fin 32,
    2 ^ (2 * shiftQ32 q.1) * 65536 ≤ mulQ32 q.1 * (2555 * (2 * q.1 + 1)) ^ 2 := by
  decide

theorem mulQ32_sound {q : ℕ} (hq : q < 32) :
    2 ^ (2 * shiftQ32 q) * 65536 ≤ mulQ32 q * (2555 * (2 * q + 1)) ^ 2 :=
  mulQ32_sound_fin ⟨q, hq⟩

private theorem roundCapQ32_lt_fin : ∀ q : Fin 32,
    (400 * (4 * 42731 * (2555 * (2 * q.1 + 1))) + (2 ^ shiftQ32 q.1 - 1)) /
      2 ^ shiftQ32 q.1 < 2 ^ (20 : ℕ) := by
  decide

/-- The rounded witness fits in 20 bits on every grid with entries bounded by 42731. -/
theorem roundCapQ32_lt {q : ℕ} (hq : q < 32) :
    (400 * (4 * 42731 * (2555 * (2 * q + 1))) + (2 ^ shiftQ32 q - 1)) /
      2 ^ shiftQ32 q < 2 ^ (20 : ℕ) :=
  roundCapQ32_lt_fin ⟨q, hq⟩

theorem adjSpanQ32_le_69 {qsub ia q r : ℕ} (hsub : 0 < qsub)
    (hi : ia < qsub) (hq : q < 32) (hr : r < 512) :
    adjSpan 32 qsub ia q r ≤ 69 := by
  have hDen : 0 < 511 * qsub := by omega
  have hNeg : adjNegLo qsub ia q r ≤ 35 := by
    have hProd : (ia + 1) * (q * 511 + r + 1) ≤ 16353 * qsub := by
      rw [Nat.mul_comm 16353 qsub]
      exact Nat.mul_le_mul hi (by omega)
    unfold adjNegLo
    apply Nat.lt_succ_iff.mp
    exact (Nat.div_lt_iff_lt_mul hDen).mpr (by omega)
  have hHi : adjHiPlus1 32 qsub ia q r ≤ 71 := by
    have hBase : (32 + 5 + 32 / qsub) * (511 * qsub) ≤ 69 * (511 * qsub) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.div_le_self 32 qsub) 37)
    unfold adjHiPlus1
    apply Nat.lt_succ_iff.mp
    exact (Nat.div_lt_iff_lt_mul hDen).mpr (by omega)
  unfold adjSpan adjLo
  omega

theorem adjSpanQ32_coarse_last : adjSpan 32 1 0 31 510 = 69 := by decide

set_option maxRecDepth 4096 in
example : slideMaxFast 16 (repLanesGen 8 16 8 69) (repLanesGen 7 16 8 69) 8
    (16 ^ 33) 0 69 % 16 = 1 := by decide

end NoThreeInLine.Continuum.PureBradyCore
