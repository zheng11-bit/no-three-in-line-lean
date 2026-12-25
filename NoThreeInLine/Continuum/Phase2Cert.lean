import NoThreeInLine.Continuum.Phase2Cert.GridBridge
import NoThreeInLine.Continuum.Phase2Cert.Chunk00
import NoThreeInLine.Continuum.Phase2Cert.Chunk01
import NoThreeInLine.Continuum.Phase2Cert.Chunk02
import NoThreeInLine.Continuum.Phase2Cert.Chunk03
import NoThreeInLine.Continuum.Phase2Cert.Chunk04
import NoThreeInLine.Continuum.Phase2Cert.Chunk05
import NoThreeInLine.Continuum.Phase2Cert.Chunk06
import NoThreeInLine.Continuum.Phase2Cert.Chunk07
import NoThreeInLine.Continuum.Phase2Cert.Chunk08
import NoThreeInLine.Continuum.Phase2Cert.Chunk09
import NoThreeInLine.Continuum.Phase2Cert.Chunk10
import NoThreeInLine.Continuum.Phase2Cert.Chunk11
import NoThreeInLine.Continuum.Phase2Cert.Chunk12
import NoThreeInLine.Continuum.Phase2Cert.Chunk13
import NoThreeInLine.Continuum.Phase2Cert.Chunk14
import NoThreeInLine.Continuum.Phase2Cert.Chunk15
import NoThreeInLine.Continuum.Phase2Cert.Chunk16
import NoThreeInLine.Continuum.Phase2Cert.Chunk17
import NoThreeInLine.Continuum.Phase2Cert.Chunk18
import NoThreeInLine.Continuum.Phase2Cert.Chunk19
import NoThreeInLine.Continuum.Phase2Cert.Chunk20
import NoThreeInLine.Continuum.Phase2Cert.Chunk21
import NoThreeInLine.Continuum.Phase2Cert.Chunk22
import NoThreeInLine.Continuum.Phase2Cert.Chunk23
import NoThreeInLine.Continuum.Phase2Cert.Chunk24
import NoThreeInLine.Continuum.Phase2Cert.Chunk25
import NoThreeInLine.Continuum.Phase2Cert.Chunk26
import NoThreeInLine.Continuum.Phase2Cert.Chunk27
import NoThreeInLine.Continuum.Phase2Cert.Chunk28
import NoThreeInLine.Continuum.Phase2Cert.Chunk29
import NoThreeInLine.Continuum.Phase2Cert.Chunk30
import NoThreeInLine.Continuum.Phase2Cert.Chunk31

/-!
# Complete 594-Stage Phase-2 Continuum Subcriticality Certificate (`Phase2Cert`)

Eliminates `hPhase2Cert` across ALL 594 Phase-2 stages (ALL 99,624 active cells of
`data/cert_M400_g2.5.txt`, ZERO mirror-symmetry assumption, ZERO skipped cells!).

**Explicit Trust Boundary**:
- `QuadtreeFast.lean` (soundness bridge from `fastCheckStageRangeArr` + `fastCheckRangeCoverArr`
  to `alphaRho (rhoTildeStageActual s) x y < 1 - certEps0`) is **100% pure-kernel**
  (`[propext, Classical.choice, Quot.sound]`, ZERO `native_decide`).
- `Phase2Cert/GridBridge.lean` and `Phase2Cert/Chunk00..Chunk{N-1}.lean` evaluate exact
  arbitrary-precision integer checks via `native_decide` (`Lean.ofReduceBool`) on
  native-compiled `QuadtreeFastKernel`.
-/

namespace NoThreeInLine.Continuum

open NoThreeInLine.Continuum.Phase2Cert QuadtreeFastKernel

/-- **COMPLETE 594-STAGE PHASE-2 SUBCRITICALITY CERTIFICATE (`phase2Cert_proved`)**:
    Matches the exact `hPhase2Cert` hypothesis of
    `ConcreteFourRulesDef.exists_params_and_N_concreteQRef_lower`! -/
theorem phase2Cert_proved :
    ∀ s < 594, ∀ u < 400, ∀ v < 400,
      150 ≤ u → gridTreeGet certStageGrid u v = s + 1 →
      ∀ x y : ℝ, (u : ℝ) / 400 ≤ x → x < ((u : ℝ) + 1) / 400 →
                 (v : ℝ) / 400 ≤ y → y < ((v : ℝ) + 1) / 400 →
        alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
          gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y <
            1 - certEps0 := by
  intro s hs u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h0 : s < 31
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 0 31 planChunk00
      chunk00_cover_ok chunk00_stages_ok s (by omega) h0 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h1 : s < 71
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 31 71 planChunk01
      chunk01_cover_ok chunk01_stages_ok s (by omega) h1 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h2 : s < 125
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 71 125 planChunk02
      chunk02_cover_ok chunk02_stages_ok s (by omega) h2 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h3 : s < 171
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 125 171 planChunk03
      chunk03_cover_ok chunk03_stages_ok s (by omega) h3 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h4 : s < 215
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 171 215 planChunk04
      chunk04_cover_ok chunk04_stages_ok s (by omega) h4 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h5 : s < 261
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 215 261 planChunk05
      chunk05_cover_ok chunk05_stages_ok s (by omega) h5 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h6 : s < 291
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 261 291 planChunk06
      chunk06_cover_ok chunk06_stages_ok s (by omega) h6 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h7 : s < 314
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 291 314 planChunk07
      chunk07_cover_ok chunk07_stages_ok s (by omega) h7 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h8 : s < 329
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 314 329 planChunk08
      chunk08_cover_ok chunk08_stages_ok s (by omega) h8 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h9 : s < 343
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 329 343 planChunk09
      chunk09_cover_ok chunk09_stages_ok s (by omega) h9 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h10 : s < 356
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 343 356 planChunk10
      chunk10_cover_ok chunk10_stages_ok s (by omega) h10 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h11 : s < 371
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 356 371 planChunk11
      chunk11_cover_ok chunk11_stages_ok s (by omega) h11 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h12 : s < 383
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 371 383 planChunk12
      chunk12_cover_ok chunk12_stages_ok s (by omega) h12 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h13 : s < 409
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 383 409 planChunk13
      chunk13_cover_ok chunk13_stages_ok s (by omega) h13 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h14 : s < 431
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 409 431 planChunk14
      chunk14_cover_ok chunk14_stages_ok s (by omega) h14 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h15 : s < 450
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 431 450 planChunk15
      chunk15_cover_ok chunk15_stages_ok s (by omega) h15 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h16 : s < 468
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 450 468 planChunk16
      chunk16_cover_ok chunk16_stages_ok s (by omega) h16 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h17 : s < 485
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 468 485 planChunk17
      chunk17_cover_ok chunk17_stages_ok s (by omega) h17 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h18 : s < 500
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 485 500 planChunk18
      chunk18_cover_ok chunk18_stages_ok s (by omega) h18 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h19 : s < 513
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 500 513 planChunk19
      chunk19_cover_ok chunk19_stages_ok s (by omega) h19 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h20 : s < 526
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 513 526 planChunk20
      chunk20_cover_ok chunk20_stages_ok s (by omega) h20 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h21 : s < 537
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 526 537 planChunk21
      chunk21_cover_ok chunk21_stages_ok s (by omega) h21 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h22 : s < 547
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 537 547 planChunk22
      chunk22_cover_ok chunk22_stages_ok s (by omega) h22 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h23 : s < 556
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 547 556 planChunk23
      chunk23_cover_ok chunk23_stages_ok s (by omega) h23 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h24 : s < 564
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 556 564 planChunk24
      chunk24_cover_ok chunk24_stages_ok s (by omega) h24 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h25 : s < 572
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 564 572 planChunk25
      chunk25_cover_ok chunk25_stages_ok s (by omega) h25 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h26 : s < 578
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 572 578 planChunk26
      chunk26_cover_ok chunk26_stages_ok s (by omega) h26 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h27 : s < 583
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 578 583 planChunk27
      chunk27_cover_ok chunk27_stages_ok s (by omega) h27 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h28 : s < 588
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 583 588 planChunk28
      chunk28_cover_ok chunk28_stages_ok s (by omega) h28 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h29 : s < 591
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 588 591 planChunk29
      chunk29_cover_ok chunk29_stages_ok s (by omega) h29 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  by_cases h30 : s < 593
  · exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
      certStageArr_eq certValArr_eq 591 593 planChunk30
      chunk30_cover_ok chunk30_stages_ok s (by omega) h30 u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi
  exact alphaRho_phase2_range_lt_of_fastQuadArr certStageArr certValArr
    certStageArr_eq certValArr_eq 593 594 planChunk31
    chunk31_cover_ok chunk31_stages_ok s (by omega) hs u hu v hv h150 hSt x y hxLo hxHi hyLo hyHi

end NoThreeInLine.Continuum
