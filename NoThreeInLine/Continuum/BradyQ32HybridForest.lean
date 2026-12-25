import NoThreeInLine.Continuum.BradyQ32ScalarQuadtree
import NoThreeInLine.Continuum.CertM400PureTightestLeaf

namespace NoThreeInLine.Continuum

open NoThreeInLineCert

/-- The grid entry fixes the stage of the previously verified tight leaf. -/
theorem certStageGrid_tightestLeaf_stage : gridTreeGet certStageGrid 371 364 = 371 := by
  decide +kernel

/-- The four refined children of the tight leaf inherit the existing exact
    certificate for its closed parent. -/
theorem alphaRho_stage370_refinedTightestLeaf {ia ib : ℕ} {x y : ℝ}
    (hia : ia < 2) (hibLo : 2 ≤ ib) (hibHi : ib < 4)
    (hxLo : ((371 * 4 + ia : ℕ) : ℝ) / ((400 * 4 : ℕ) : ℝ) ≤ x)
    (hxHi : x < ((371 * 4 + ia + 1 : ℕ) : ℝ) / ((400 * 4 : ℕ) : ℝ))
    (hyLo : ((364 * 4 + ib : ℕ) : ℝ) / ((400 * 4 : ℕ) : ℝ) ≤ y)
    (hyHi : y < ((364 * 4 + ib + 1 : ℕ) : ℝ) / ((400 * 4 : ℕ) : ℝ)) :
    alphaRho rhoTildeStage370Actual x y < 1 - certEps0 := by
  apply certM400_stage370_tightest_leaf_subcritical_pure
  unfold InRealDyadicBox
  interval_cases ia <;> interval_cases ib <;>
    norm_num at hxLo hxHi hyLo hyHi ⊢ <;>
    exact ⟨by linarith only [hxLo], by linarith only [hxHi],
      by linarith only [hyLo], by linarith only [hyHi]⟩

/-- The Phase-2 premise follows from scalar checks outside the already
    verified tight parent. Its four refined children need no new check. -/
theorem alphaRho_phase2_lt_of_bradyQ32HybridForest
    (hLeaves : ∀ s < 594, ∀ u < 400, ∀ v < 400,
      150 ≤ u → gridTreeGet certStageGrid u v = s + 1 →
      ∀ c ∈ bradyQ32QuadLeaves 1 0 0 (bradyQ32CandidateShape u v),
      ¬ (u = 371 ∧ v = 364 ∧ c.1 = 4 ∧ c.2.1 < 2 ∧ 2 ≤ c.2.2) →
      ∃ upper : ℕ → Fin 4 → ℕ,
        (∀ band < 32, ∀ d, bradyQ32StageScalarSlopes s c.1 u v c.2.1 c.2.2 band d 0 512 ≤
          upper band d) ∧ bradyQ32ScalarBoundsCheck upper = true)
    (s : ℕ) (hs : s < 594) (u : ℕ) (hu : u < 400) (v : ℕ) (hv : v < 400)
    (hPhase : 150 ≤ u) (hStage : gridTreeGet certStageGrid u v = s + 1)
    (x y : ℝ)
    (hxLo : (u : ℝ) / 400 ≤ x) (hxHi : x < ((u : ℝ) + 1) / 400)
    (hyLo : (v : ℝ) / 400 ≤ y) (hyHi : y < ((v : ℝ) + 1) / 400) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y <
        1 - certEps0 := by
  obtain ⟨q, ia, ib, hLeaf, hq, hia, hib, hX, hY⟩ := exists_bradyQ32QuadLeaf_contains
    (bradyQ32CandidateShape u v) (q := 1) (ia := 0) (ib := 0) (u := u) (v := v)
    (by decide) (by decide) (by decide)
    (by simpa only [Nat.mul_one, Nat.add_zero, Nat.cast_ofNat] using hxLo)
    (by simpa only [Nat.mul_one, Nat.add_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hxHi)
    (by simpa only [Nat.mul_one, Nat.add_zero, Nat.cast_ofNat] using hyLo)
    (by simpa only [Nat.mul_one, Nat.add_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hyHi)
  by_cases hVerified : u = 371 ∧ v = 364 ∧ q = 4 ∧ ia < 2 ∧ 2 ≤ ib
  · obtain ⟨rfl, rfl, rfl, hia', hib'⟩ := hVerified
    have hs' : s = 370 := by rw [certStageGrid_tightestLeaf_stage] at hStage; omega
    subst s
    exact alphaRho_stage370_refinedTightestLeaf hia' hib' hib hX.1 hX.2 hY.1 hY.2
  · obtain ⟨upper, hBands, hCheck⟩ := hLeaves s hs u hu v hv hPhase hStage (q, ia, ib) hLeaf hVerified
    exact alphaRho_scaled_stage_lt_of_bradyQ32ScalarBounds le_rfl hq
      (bradyQ32CandidateLeaf_divides hPhase hu hv hLeaf) hu hv hia hib hBands hCheck hX.1 hX.2 hY.1 hY.2

end NoThreeInLine.Continuum
