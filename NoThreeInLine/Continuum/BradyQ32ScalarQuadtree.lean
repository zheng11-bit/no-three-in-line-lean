import NoThreeInLine.Continuum.BradyQ32Scalar
import NoThreeInLine.Continuum.M400CandidateForestShapes

namespace NoThreeInLine.Continuum

open NoThreeInLineCert

private def InHalfOpenSubcell (u q i : ℕ) (x : ℝ) : Prop :=
  ((u * q + i : ℕ) : ℝ) / ((400 * q : ℕ) : ℝ) ≤ x ∧
    x < ((u * q + i + 1 : ℕ) : ℝ) / ((400 * q : ℕ) : ℝ)

private theorem halfOpenSubcell_split {u q i : ℕ} {x : ℝ} (hq : 0 < q)
    (hx : InHalfOpenSubcell u q i x) :
    InHalfOpenSubcell u (2 * q) (2 * i) x ∨ InHalfOpenSubcell u (2 * q) (2 * i + 1) x := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hLeft : ((u * (2 * q) + 2 * i : ℕ) : ℝ) / ((400 * (2 * q) : ℕ) : ℝ) =
      ((u * q + i : ℕ) : ℝ) / ((400 * q : ℕ) : ℝ) := by
    push_cast
    field_simp [hqR.ne']
  have hRight : ((u * (2 * q) + (2 * i + 1) + 1 : ℕ) : ℝ) / ((400 * (2 * q) : ℕ) : ℝ) =
      ((u * q + i + 1 : ℕ) : ℝ) / ((400 * q : ℕ) : ℝ) := by
    push_cast
    field_simp [hqR.ne']
    ring
  let mid : ℝ := ((u * (2 * q) + 2 * i + 1 : ℕ) : ℝ) / ((400 * (2 * q) : ℕ) : ℝ)
  by_cases hMid : x < mid
  · exact Or.inl ⟨hLeft ▸ hx.1, hMid⟩
  · have hMid' : ((u * (2 * q) + (2 * i + 1) : ℕ) : ℝ) / ((400 * (2 * q) : ℕ) : ℝ) ≤ x := by
      rw [← Nat.add_assoc]
      exact le_of_not_gt hMid
    exact Or.inr ⟨hMid', hRight ▸ hx.2⟩

/-- Verify an adaptive square subdivision using the scalar Q32 bounds on its leaves. -/
def BradyQ32ScalarQuadVerified (s u v : ℕ) : ℕ → ℕ → ℕ → QuadCert → Prop
  | q, ia, ib, .leaf _ =>
    0 < q ∧ q ∣ 32 ∧ ∃ upper : ℕ → Fin 4 → ℕ,
      (∀ band < 32, ∀ d, bradyQ32StageScalarSlopes s q u v ia ib band d 0 512 ≤ upper band d) ∧
      bradyQ32ScalarBoundsCheck upper = true
  | q, ia, ib, .split c00 c01 c10 c11 =>
    0 < q ∧
    BradyQ32ScalarQuadVerified s u v (2 * q) (2 * ia) (2 * ib) c00 ∧
    BradyQ32ScalarQuadVerified s u v (2 * q) (2 * ia) (2 * ib + 1) c01 ∧
    BradyQ32ScalarQuadVerified s u v (2 * q) (2 * ia + 1) (2 * ib) c10 ∧
    BradyQ32ScalarQuadVerified s u v (2 * q) (2 * ia + 1) (2 * ib + 1) c11

/-- The subdivision size and two local indices of each leaf of the quadtree. -/
def bradyQ32QuadLeaves : ℕ → ℕ → ℕ → QuadCert → List (ℕ × ℕ × ℕ)
  | q, ia, ib, .leaf _ => [(q, ia, ib)]
  | q, ia, ib, .split c00 c01 c10 c11 =>
    bradyQ32QuadLeaves (2 * q) (2 * ia) (2 * ib) c00 ++
    bradyQ32QuadLeaves (2 * q) (2 * ia) (2 * ib + 1) c01 ++
    bradyQ32QuadLeaves (2 * q) (2 * ia + 1) (2 * ib) c10 ++
    bradyQ32QuadLeaves (2 * q) (2 * ia + 1) (2 * ib + 1) c11

/-- Each point in a half-open square belongs to a half-open leaf of any
    subdivision of that square. The leaf can use its own proof of subcriticality. -/
theorem exists_bradyQ32QuadLeaf_contains (cert : QuadCert) {u v q ia ib : ℕ} {x y : ℝ}
    (hq : 0 < q) (hia : ia < q) (hib : ib < q)
    (hxLo : ((u * q + ia : ℕ) : ℝ) / ((400 * q : ℕ) : ℝ) ≤ x)
    (hxHi : x < ((u * q + ia + 1 : ℕ) : ℝ) / ((400 * q : ℕ) : ℝ))
    (hyLo : ((v * q + ib : ℕ) : ℝ) / ((400 * q : ℕ) : ℝ) ≤ y)
    (hyHi : y < ((v * q + ib + 1 : ℕ) : ℝ) / ((400 * q : ℕ) : ℝ)) :
    ∃ q' ia' ib', (q', ia', ib') ∈ bradyQ32QuadLeaves q ia ib cert ∧
      0 < q' ∧ ia' < q' ∧ ib' < q' ∧
      (((u * q' + ia' : ℕ) : ℝ) / ((400 * q' : ℕ) : ℝ) ≤ x ∧
        x < ((u * q' + ia' + 1 : ℕ) : ℝ) / ((400 * q' : ℕ) : ℝ)) ∧
      (((v * q' + ib' : ℕ) : ℝ) / ((400 * q' : ℕ) : ℝ) ≤ y ∧
        y < ((v * q' + ib' + 1 : ℕ) : ℝ) / ((400 * q' : ℕ) : ℝ)) := by
  induction cert generalizing q ia ib with
  | leaf _ => exact ⟨q, ia, ib, List.mem_cons_self .., hq, hia, hib, ⟨hxLo, hxHi⟩, ⟨hyLo, hyHi⟩⟩
  | split c00 c01 c10 c11 ih00 ih01 ih10 ih11 =>
    have hx : InHalfOpenSubcell u q ia x := ⟨hxLo, hxHi⟩
    have hy : InHalfOpenSubcell v q ib y := ⟨hyLo, hyHi⟩
    have hTwo : 0 < 2 * q := by omega
    rcases halfOpenSubcell_split hq hx with hxl | hxr <;>
      rcases halfOpenSubcell_split hq hy with hyl | hyr
    · obtain ⟨a, b, c, hc, hBounds⟩ := ih00 hTwo (by omega) (by omega) hxl.1 hxl.2 hyl.1 hyl.2
      exact ⟨a, b, c, by simp only [bradyQ32QuadLeaves, List.mem_append, hc, true_or], hBounds⟩
    · obtain ⟨a, b, c, hc, hBounds⟩ := ih01 hTwo (by omega) (by omega) hxl.1 hxl.2 hyr.1 hyr.2
      exact ⟨a, b, c, by simp only [bradyQ32QuadLeaves, List.mem_append, hc, true_or, or_true], hBounds⟩
    · obtain ⟨a, b, c, hc, hBounds⟩ := ih10 hTwo (by omega) (by omega) hxr.1 hxr.2 hyl.1 hyl.2
      exact ⟨a, b, c, by simp only [bradyQ32QuadLeaves, List.mem_append, hc, true_or, or_true], hBounds⟩
    · obtain ⟨a, b, c, hc, hBounds⟩ := ih11 hTwo (by omega) (by omega) hxr.1 hxr.2 hyr.1 hyr.2
      exact ⟨a, b, c, by simp only [bradyQ32QuadLeaves, List.mem_append, hc, or_true], hBounds⟩

theorem bradyQ32ScalarQuadVerified_of_leaves {s u v q ia ib : ℕ} (hq : 0 < q)
    (cert : QuadCert)
    (hLeaves : ∀ c ∈ bradyQ32QuadLeaves q ia ib cert, c.1 ∣ 32 ∧
      ∃ upper : ℕ → Fin 4 → ℕ,
        (∀ band < 32, ∀ d, bradyQ32StageScalarSlopes s c.1 u v c.2.1 c.2.2 band d 0 512 ≤
          upper band d) ∧ bradyQ32ScalarBoundsCheck upper = true) :
    BradyQ32ScalarQuadVerified s u v q ia ib cert := by
  induction cert generalizing q ia ib with
  | leaf n =>
    exact ⟨hq, hLeaves (q, ia, ib) (List.mem_cons_self ..)⟩
  | split c00 c01 c10 c11 ih00 ih01 ih10 ih11 =>
    have hDouble : 0 < 2 * q := by omega
    simp only [bradyQ32QuadLeaves, List.mem_append, or_assoc] at hLeaves
    exact ⟨hq, ih00 hDouble (fun c h => hLeaves c (Or.inl h)),
      ih01 hDouble (fun c h => hLeaves c (Or.inr (Or.inl h))),
      ih10 hDouble (fun c h => hLeaves c (Or.inr (Or.inr (Or.inl h)))),
      ih11 hDouble (fun c h => hLeaves c (Or.inr (Or.inr (Or.inr h))))⟩

set_option maxRecDepth 4096 in
private theorem alphaRho_scaled_stage_lt_of_scalarQuadAux
    {s sHi u v : ℕ} (hs : s ≤ sHi) (hu : u < 400) (hv : v < 400) {x y : ℝ}
    (cert : QuadCert) {q ia ib : ℕ}
    (hia : ia < q) (hib : ib < q)
    (h : BradyQ32ScalarQuadVerified sHi u v q ia ib cert)
    (hx : InHalfOpenSubcell u q ia x) (hy : InHalfOpenSubcell v q ib y) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y <
        1 - certEps0 := by
  induction cert generalizing q ia ib with
  | leaf _ =>
    obtain ⟨hq, hDiv, upper, hBands, hTotal⟩ := h
    exact alphaRho_scaled_stage_lt_of_bradyQ32ScalarBounds hs hq hDiv hu hv hia hib
      hBands hTotal hx.1 hx.2 hy.1 hy.2
  | split c00 c01 c10 c11 ih00 ih01 ih10 ih11 =>
    obtain ⟨hq, h00, h01, h10, h11⟩ := h
    rcases halfOpenSubcell_split hq hx with hxl | hxr <;>
      rcases halfOpenSubcell_split hq hy with hyl | hyr
    · exact ih00 (by omega) (by omega) h00 hxl hyl
    · exact ih01 (by omega) (by omega) h01 hxl hyr
    · exact ih10 (by omega) (by omega) h10 hxr hyl
    · exact ih11 (by omega) (by omega) h11 hxr hyr

/-- An adaptive certificate for each active coarse cell gives Phase-2 subcriticality. -/
theorem alphaRho_phase2_lt_of_bradyQ32ScalarQuads
    (cert : ℕ → ℕ → QuadCert)
    (hCells : ∀ s < 594, ∀ u < 400, ∀ v < 400,
      150 ≤ u → gridTreeGet certStageGrid u v = s + 1 →
      BradyQ32ScalarQuadVerified s u v 1 0 0 (cert u v))
    (s : ℕ) (hs : s < 594) (u : ℕ) (hu : u < 400) (v : ℕ) (hv : v < 400)
    (hPhase : 150 ≤ u) (hStage : gridTreeGet certStageGrid u v = s + 1)
    (x y : ℝ)
    (hxLo : (u : ℝ) / 400 ≤ x) (hxHi : x < ((u : ℝ) + 1) / 400)
    (hyLo : (v : ℝ) / 400 ≤ y) (hyHi : y < ((v : ℝ) + 1) / 400) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y <
        1 - certEps0 := by
  have hx : InHalfOpenSubcell u 1 0 x := by
    simp only [InHalfOpenSubcell, Nat.mul_one, Nat.add_zero, Nat.cast_add, Nat.cast_one]
    exact ⟨hxLo, hxHi⟩
  have hy : InHalfOpenSubcell v 1 0 y := by
    simp only [InHalfOpenSubcell, Nat.mul_one, Nat.add_zero, Nat.cast_add, Nat.cast_one]
    exact ⟨hyLo, hyHi⟩
  exact alphaRho_scaled_stage_lt_of_scalarQuadAux le_rfl hu hv (cert u v) (by decide) (by decide)
    (hCells s hs u hu v hv hPhase hStage) hx hy

set_option maxRecDepth 4096 in
private theorem candidateLeaves_divide32 : ∀ i : Fin 65,
    (bradyQ32QuadLeaves 1 0 0 (CandidateForest.candidateShape i.val)).all
      (fun c => decide (c.1 ∣ 32)) = true := by
  decide

/-- The M400 forest with one further split at the tight stage-370 leaf. -/
def bradyQ32CandidateShape (u v : ℕ) : QuadCert :=
  let shape := CandidateForest.candidateShape (gridTreeGet CandidateForest.patternGrid u v)
  if u = 371 ∧ v = 364 then
    match shape with
    | .split c00 (.leaf n) c10 c11 => .split c00
        (.split (.leaf n) (.leaf n) (.leaf n) (.leaf n)) c10 c11
    | _ => shape
  else shape

set_option maxRecDepth 4096 in
theorem bradyQ32Stage370CandidateLeaves :
    bradyQ32QuadLeaves 1 0 0 (bradyQ32CandidateShape 371 364) =
      [(2, 0, 0), (4, 0, 2), (4, 0, 3), (4, 1, 2), (4, 1, 3), (2, 1, 0), (2, 1, 1)] := by
  decide +kernel

private theorem stage370CandidateLeaves_divide32 :
    (bradyQ32QuadLeaves 1 0 0 (bradyQ32CandidateShape 371 364)).all
      (fun c => decide (c.1 ∣ 32)) = true := by
  rw [bradyQ32Stage370CandidateLeaves] <;> decide

theorem bradyQ32CandidateLeaf_divides {u v : ℕ} (hPhase : 150 ≤ u)
    (hu : u < 400) (hv : v < 400)
    {leaf : ℕ × ℕ × ℕ} (hLeaf : leaf ∈ bradyQ32QuadLeaves 1 0 0 (bradyQ32CandidateShape u v)) :
    leaf.1 ∣ 32 := by
  by_cases hRefine : u = 371 ∧ v = 364
  · obtain ⟨rfl, rfl⟩ := hRefine
    exact of_decide_eq_true (List.all_eq_true.mp stage370CandidateLeaves_divide32 leaf hLeaf)
  · simp only [bradyQ32CandidateShape, hRefine, ↓reduceIte] at hLeaf
    have hIndex := (CandidateForest.pattern_support u v hPhase hu hv).2
    have h := candidateLeaves_divide32 ⟨gridTreeGet CandidateForest.patternGrid u v, by omega⟩
    exact of_decide_eq_true (List.all_eq_true.mp h leaf hLeaf)

/-- Numerical leaf bounds on the existing adaptive forest imply the exact Phase-2 premise. -/
theorem alphaRho_phase2_lt_of_bradyQ32ScalarCandidateForest
    (hLeaves : ∀ s < 594, ∀ u < 400, ∀ v < 400,
      150 ≤ u → gridTreeGet certStageGrid u v = s + 1 →
      ∀ c ∈ bradyQ32QuadLeaves 1 0 0 (bradyQ32CandidateShape u v),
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
  refine alphaRho_phase2_lt_of_bradyQ32ScalarQuads bradyQ32CandidateShape ?_
    s hs u hu v hv hPhase hStage x y hxLo hxHi hyLo hyHi
  intro t ht a ha b hb hPa hSt
  exact bradyQ32ScalarQuadVerified_of_leaves (by decide) (bradyQ32CandidateShape a b)
    (fun c hc => ⟨bradyQ32CandidateLeaf_divides hPa ha hb hc, hLeaves t ht a ha b hb hPa hSt c hc⟩)

end NoThreeInLine.Continuum
