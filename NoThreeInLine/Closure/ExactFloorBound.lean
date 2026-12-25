import NoThreeInLine.Closure.ConcreteConStkTails

/-! Recover the exact cardinality before rounding the density in Theorem 1.1. -/

namespace NoThreeInLine.Closure

open Classical NoThreeInLine.Process NoThreeInLine.Prob

theorem exactFloorPointCount_of_fourTails (W : ConcretePaperFullFourTails) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ S : Finset (Fin n × Fin n),
      GeneralPosition S ∧ S.card = Nat.floor (certMass * (n : ℝ)) := by
  obtain ⟨N, hN⟩ := concretePaperSpecFull_thm14_prob_one W 1 zero_lt_one
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnPos : 0 < n := le_trans (le_max_right N 1) hn
  let k := Nat.floor (certMass * (n : ℝ))
  let spec := concretePaperSpecFull hnPos W.R0 W.M_dir (W.RB2 n) W.C0 W.uMax W.eta1
  have hp := hN n (le_trans (le_max_left N 1) hn) hnPos
  have ha : (markovPathSpace (fullThreeBandKernel spec)
      (initFullState n (PaperBand1LineIdx n W.R0)) k).probOf
      (fun ω => (ω (Fin.last k)).aborted = true) < 1 := by
    dsimp only at hp
    linarith
  exact f2_ge_of_fullThreeBandKernel_abort_lt_one spec ha

/-- Every fixed real coefficient strictly smaller than the certified mass works. -/
theorem f2_gt_coeff_of_fourTails (W : ConcretePaperFullFourTails)
    (c : ℝ) (hc : c < certMass) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c * (n : ℝ) < (f2 n : ℝ) := by
  obtain ⟨N, hN⟩ := exactFloorPointCount_of_fourTails W
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (certMass - c))
  refine ⟨max N m, fun n hn => ?_⟩
  obtain ⟨S, hS, hs⟩ := hN n ((le_max_left N m).trans hn)
  have hnm : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N m).trans hn
  have hgap := (div_lt_iff₀ (sub_pos.mpr hc)).mp (hm.trans_le hnm)
  have hle : (S.card : ℝ) ≤ (f2 n : ℝ) := by
    exact_mod_cast le_f2_of_generalPosition hS
  rw [hs] at hle
  refine lt_of_lt_of_le ?_ hle
  linarith only [hgap, Nat.sub_one_lt_floor (certMass * (n : ℝ))]

theorem f2_strict_of_fourTails (W : ConcretePaperFullFourTails) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 150003017 * n < 100000000 * f2 n := by
  obtain ⟨N, hN⟩ := f2_gt_coeff_of_fourTails W (150003017 / 100000000)
    (by unfold certMass; norm_num)
  refine ⟨N, fun n hn => ?_⟩
  have h : (150003017 : ℝ) * n < 100000000 * (f2 n : ℝ) := by
    linarith only [hN n hn]
  exact_mod_cast h

end NoThreeInLine.Closure
