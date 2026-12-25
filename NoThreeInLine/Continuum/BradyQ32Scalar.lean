import NoThreeInLine.Continuum.BradyQ32Certificate

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert PureBradyCore PureBradyRadon

private def sumOffsets (f : ℕ → ℕ) (start length : ℕ) : ℕ :=
  ((List.range length).map (fun i => f (start + i))).sum

private theorem sumOffsets_eq (f : ℕ → ℕ) (start : ℕ) : ∀ length,
    sumOffsets f start length = ∑ i ∈ Finset.range length, f (start + i)
  | 0 => by simp [sumOffsets]
  | n + 1 => by simp [sumOffsets, List.range_succ, Finset.sum_range_succ, ← sumOffsets_eq f start n]

private def overlapRow (rows : ℕ → ℕ) (M stride yLo yHi v : ℕ) : ℕ :=
  let g := rows v
  let below := if v > 0 then rows (v - 1) else 0
  let above := if v + 1 < M then rows (v + 1) else 0
  let bottom := 100000000 + v * stride
  let top := bottom + stride
  g * natInterLen yLo yHi bottom top +
    (if below > g then below - g else 0) * natInterLen yLo yHi bottom (bottom + 14540) +
    (if above > g then above - g else 0) * natInterLen yLo yHi (top - 14540) top +
    (if v = 0 then g * natInterLen yLo yHi (bottom - 14540) bottom else 0) +
    (if v + 1 = M then g * natInterLen yLo yHi top (top + 14540) else 0)

set_option maxRecDepth 4096 in
private theorem overlapRow_eq_zero (rows : ℕ → ℕ) (M stride yLo yHi v : ℕ)
    (h : yHi ≤ 100000000 + v * stride - 14540 ∨
      100000000 + v * stride + stride + 14540 ≤ yLo) :
    overlapRow rows M stride yLo yHi v = 0 := by
  have intervalZero (a b : ℕ) (hab : yHi ≤ a ∨ b ≤ yLo) :
      natInterLen yLo yHi a b = 0 := by
    unfold natInterLen
    dsimp only
    split_ifs <;> omega
  let bottom := 100000000 + v * stride
  let top := bottom + stride
  change yHi ≤ bottom - 14540 ∨ top + 14540 ≤ yLo at h
  have hOrd : bottom ≤ top := Nat.le_add_right _ _
  have noOverlap {a b : ℕ} (ha : bottom - 14540 ≤ a) (hb : b ≤ top + 14540) :
      natInterLen yLo yHi a b = 0 :=
    intervalZero a b (h.imp (·.trans ha) (hb.trans ·))
  have hMain : natInterLen yLo yHi bottom top = 0 := noOverlap (Nat.sub_le ..) (Nat.le_add_right ..)
  have hPrev : natInterLen yLo yHi bottom (bottom + 14540) = 0 :=
    noOverlap (Nat.sub_le ..) (Nat.add_le_add_right hOrd _)
  have hNext : natInterLen yLo yHi (top - 14540) top = 0 :=
    noOverlap (Nat.sub_le_sub_right hOrd _) (Nat.le_add_right ..)
  have hBottom : natInterLen yLo yHi (bottom - 14540) bottom = 0 :=
    noOverlap le_rfl (hOrd.trans (Nat.le_add_right ..))
  have hTop : natInterLen yLo yHi top (top + 14540) = 0 :=
    noOverlap ((Nat.sub_le ..).trans hOrd) le_rfl
  simp [overlapRow, bottom, top, hMain, hPrev, hNext, hBottom, hTop]

/-- Exact column overlap evaluated only on rows that can intersect the search interval. -/
def bradyColumnOverlap (rows : ℕ → ℕ) (M Bsub q offset sample : ℕ) : ℕ :=
  let stride := 5110 * Bsub
  let yLo := 100000000 + 5110 * sample - 5110 * offset + 4599
  let yHi := yLo + 2555 * (2 * q + 1)
  let lo := (yLo - 100014540) / stride
  let hi := min M ((yHi + 14540 - 100000000) / stride + 1)
  sumOffsets (overlapRow rows M stride yLo yHi) lo (hi - lo)

theorem bradyColumnOverlap_eq_colRawSum (rows : ℕ → ℕ) (M Bsub q offset sample : ℕ)
    (hBsub : 0 < Bsub) :
    bradyColumnOverlap rows M Bsub q offset sample = colRawSum rows M Bsub q offset sample := by
  let stride := 5110 * Bsub
  let yLo := 100000000 + 5110 * sample - 5110 * offset + 4599
  let yHi := yLo + 2555 * (2 * q + 1)
  let lo := (yLo - 100014540) / stride
  let hi := min M ((yHi + 14540 - 100000000) / stride + 1)
  let term := overlapRow rows M stride yLo yHi
  change sumOffsets term lo (hi - lo) = ∑ v ∈ Finset.range M, term v
  have hStride : 0 < stride := by dsimp only [stride]; omega
  have hHi : hi ≤ M := min_le_left _ _
  have hOutside (v : ℕ) (hv : v < M) (hOut : v < lo ∨ hi ≤ v) : term v = 0 := by
    apply overlapRow_eq_zero
    rcases hOut with hLow | hHigh
    · right
      have hMul : (v + 1) * stride ≤ yLo - 100014540 :=
        (Nat.le_div_iff_mul_le hStride).mp hLow
      have hPos : 0 < (v + 1) * stride := Nat.mul_pos (by omega) hStride
      rw [Nat.add_mul, Nat.one_mul] at hMul
      omega
    · left
      have hHigh' : (yHi + 14540 - 100000000) / stride < v := by
        dsimp only [hi] at hHigh
        omega
      have hMul := (Nat.div_lt_iff_lt_mul hStride).mp hHigh'
      omega
  have hMap : (Finset.range (hi - lo)).image (fun i => lo + i) =
      (Finset.range M).filter (fun v => lo ≤ v ∧ v < hi) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi', rfl⟩
      exact ⟨by omega, by omega, by omega⟩
    · rintro ⟨_, hLow, hHigh⟩
      exact ⟨v - lo, by omega, by omega⟩
  rw [sumOffsets_eq, ← Finset.sum_image (f := term) (fun a _ b _ h => by omega), hMap]
  refine Finset.sum_subset (Finset.filter_subset _ _) (fun v hv hNot => ?_)
  have hv' := Finset.mem_range.mp hv
  simp only [Finset.mem_filter, hv, true_and] at hNot
  exact hOutside v hv' (by omega)

/-- The overlap depends only on the entries inside the column. -/
theorem bradyColumnOverlap_congr {rows₁ rows₂ : ℕ → ℕ} {M Bsub q offset sample : ℕ}
    (hSub : 0 < Bsub) (hRows : ∀ v < M, rows₁ v = rows₂ v) :
    bradyColumnOverlap rows₁ M Bsub q offset sample =
      bradyColumnOverlap rows₂ M Bsub q offset sample := by
  rw [bradyColumnOverlap_eq_colRawSum _ _ _ _ _ _ hSub,
    bradyColumnOverlap_eq_colRawSum _ _ _ _ _ _ hSub]
  unfold colRawSum
  dsimp only
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvM := Finset.mem_range.mp hv
  have hPrev : (if v > 0 then rows₁ (v - 1) else 0) =
      (if v > 0 then rows₂ (v - 1) else 0) := by
    split_ifs
    · exact hRows _ (by omega)
    · rfl
  have hNext : (if v + 1 < M then rows₁ (v + 1) else 0) =
      (if v + 1 < M then rows₂ (v + 1) else 0) := by
    split_ifs with h
    · exact hRows _ h
    · rfl
  rw [hPrev, hNext, hRows v hvM]

/-- The maximum over a finite window of consecutive intercept indices. -/
def bradyQ32MaxOffsets (f : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => max (bradyQ32MaxOffsets f start n) (f (start + n))

private theorem le_bradyQ32MaxOffsets (f : ℕ → ℕ) (start : ℕ) : ∀ {length i}, i < length →
    f (start + i) ≤ bradyQ32MaxOffsets f start length
  | n + 1, i, hi => by
    simp only [bradyQ32MaxOffsets]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact (le_bradyQ32MaxOffsets f start h).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- The unrounded integer chord sum for one slope and one intercept. -/
def bradyQ32ScalarChord (cells : ℕ → ℕ → ℕ) (q r sample : ℕ) : ℕ :=
  sumOffsets (fun u => bradyColumnOverlap (cells u) 400 32 q (bOffQ32 q)
    (sample + bradyOff 9 r u + q * u)) 0 400

theorem bradyQ32ScalarChord_eq_sum (cells : ℕ → ℕ → ℕ) (q r sample : ℕ) :
    bradyQ32ScalarChord cells q r sample = ∑ u ∈ Finset.range 400,
      bradyColumnOverlap (cells u) 400 32 q (bOffQ32 q) (sample + bradyOff 9 r u + q * u) := by
  simp only [bradyQ32ScalarChord, sumOffsets_eq, Nat.zero_add]

/-- The rounded maximum of the chords whose intercepts meet the subcell. -/
def bradyQ32ScalarWitness (cells : ℕ → ℕ → ℕ) (qsub u v ia ib q r : ℕ) : ℕ :=
  let yAdj := v * 32 + ib * (32 / qsub) + bOffQ32 q - q * u - (32 + 5)
  let lo := yAdj - bradyOff 9 r u + adjLo 32 qsub ia q r
  let span := adjSpan 32 qsub ia q r
  ceilDiv (bradyQ32MaxOffsets (bradyQ32ScalarChord cells q r) lo span) (2 ^ shiftQ32 q)

/-- A literal grid and the canonical grid give identical witnesses when their entries agree. -/
theorem bradyQ32ScalarWitness_congr {cells₁ cells₂ : ℕ → ℕ → ℕ}
    (hCells : ∀ u < 400, ∀ v < 400, cells₁ u v = cells₂ u v)
    (qsub u v ia ib q r : ℕ) :
    bradyQ32ScalarWitness cells₁ qsub u v ia ib q r =
      bradyQ32ScalarWitness cells₂ qsub u v ia ib q r := by
  have hChord : bradyQ32ScalarChord cells₁ q r = bradyQ32ScalarChord cells₂ q r := by
    funext j
    rw [bradyQ32ScalarChord_eq_sum, bradyQ32ScalarChord_eq_sum]
    exact Finset.sum_congr rfl fun c hc => bradyColumnOverlap_congr (by decide)
      (hCells c (Finset.mem_range.mp hc))
  unfold bradyQ32ScalarWitness
  rw [hChord]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem pH_le_bradyQ32ScalarWitness
    (grid : Array ℕ) (cells : ℕ → ℕ → ℕ)
    (hCells : ∀ u < 400, ∀ v < 400, grid[u * 400 + v]! = cells u v)
    {qsub u v ia ib q r : ℕ} (hSub : 0 < qsub) (hDiv : qsub ∣ 32)
    (hu : u < 400) (hv : v < 400) (hia : ia < qsub) (hib : ib < qsub)
    (hq : q < 32) (hr : r < 511) {x y s : ℝ}
    (hxLo : ((u * qsub + ia : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ x)
    (hxHi : x < ((u * qsub + ia + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ))
    (hyLo : ((v * qsub + ib : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ y)
    (hyHi : y < ((v * qsub + ib + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ))
    (hsLo : ((q * 511 + r : ℕ) : ℝ) / ((511 * 32 : ℕ) : ℝ) ≤ s)
    (hsHi : s ≤ ((q * 511 + r + 1 : ℕ) : ℝ) / ((511 * 32 : ℕ) : ℝ)) :
    pH (gridDensity 400 10000 grid) x y s ≤
      ((bradyQ32ScalarWitness cells qsub u v ia ib q r * 2 ^ shiftQ32 q : ℕ) : ℝ) /
        ((400 * 10000 * (2555 * (2 * q + 1)) : ℕ) : ℝ) := by
  let j₀ : ℤ := Int.floor ((y - s * x) * ((400 * 32 : ℕ) : ℝ))
  let j : ℕ := (j₀ + (bOffQ32 q : ℤ)).toNat
  let yAdj := v * 32 + ib * (32 / qsub) + bOffQ32 q - q * u - (32 + 5)
  let lo := yAdj - bradyOff 9 r u + adjLo 32 qsub ia q r
  let span := adjSpan 32 qsub ia q r
  let den : ℝ := ((400 * 10000 * (2555 * (2 * q + 1)) : ℕ) : ℝ)
  have hWin := adjWindow_contains_jsino_gen (by decide : 4 ≤ 32) (by decide : 32 ≤ 300)
    hSub hDiv (bOffQ32_bounds hq).1 hu hv hia hib hq hr hxLo hxHi hyLo hyHi hsLo hsHi
  have hjEq : (j : ℤ) = j₀ + (bOffQ32 q : ℤ) := Int.toNat_of_nonneg hWin.1
  have hjLo : lo ≤ j := hWin.2.2.1
  have hjHi : j < lo + span := hWin.2.2.2
  have hWindow : bradyQ32ScalarChord cells q r j ≤
      bradyQ32MaxOffsets (bradyQ32ScalarChord cells q r) lo span := by
    have h := le_bradyQ32MaxOffsets (bradyQ32ScalarChord cells q r) lo (length := span)
      (i := j - lo) (by omega)
    simpa only [Nat.add_sub_of_le hjLo] using h
  have hRound : bradyQ32ScalarChord cells q r j ≤ bradyQ32ScalarWitness cells qsub u v ia ib q r *
      2 ^ shiftQ32 q :=
    hWindow.trans (ceilDiv_sound _ _ (Nat.two_pow_pos _))
  have hSplit : pH (gridDensity 400 10000 grid) x y s =
      ∑ c ∈ Finset.range 400,
        ∫ x' in ((c : ℝ) / ((400 : ℕ) : ℝ))..(((c + 1 : ℕ) : ℝ) / ((400 : ℕ) : ℝ)),
          extendZero (gridDensity 400 10000 grid) (x', y + s * (x' - x)) := by
    unfold pH
    have hAdj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun x' => extendZero (gridDensity 400 10000 grid) (x', y + s * (x' - x)))
      (a := fun c : ℕ => (c : ℝ) / ((400 : ℕ) : ℝ)) (n := 400)
      (fun _ _ => intervalIntegrable_gridDensity_lineH (by decide) 10000 grid x y s _ _)
    rw [show ((0 : ℕ) : ℝ) / ((400 : ℕ) : ℝ) = 0 by simp,
      show ((400 : ℕ) : ℝ) / ((400 : ℕ) : ℝ) = 1 by norm_num] at hAdj
    exact hAdj.symm
  have hColumn (c : ℕ) (hc : c ∈ Finset.range 400) :
      (∫ x' in ((c : ℝ) / ((400 : ℕ) : ℝ))..(((c + 1 : ℕ) : ℝ) / ((400 : ℕ) : ℝ)),
          extendZero (gridDensity 400 10000 grid) (x', y + s * (x' - x))) ≤
        (bradyColumnOverlap (cells c) 400 32 q (bOffQ32 q) (j + bradyOff 9 r c + q * c) : ℝ) /
          den := by
    have hc' := Finset.mem_range.mp hc
    rw [bradyColumnOverlap_eq_colRawSum _ _ _ _ _ _ (by decide)]
    exact col_integral_le_colRawSum (x := x) (y := y) (s := s) (j₀ := j₀)
      (by decide) le_rfl (by decide) (by decide) hq hr hc' (bOffQ32_bounds hq).2.1 grid
      (cells c) (hCells c hc') hsLo hsHi (Int.floor_le _) (Int.lt_floor_add_one _)
      (j := j + bradyOff 9 r c + q * c) (by push_cast; rw [hjEq]; ring)
  change _ ≤ ((_ : ℕ) : ℝ) / den
  rw [hSplit]
  refine (Finset.sum_le_sum hColumn).trans ?_
  rw [← Finset.sum_div, ← Nat.cast_sum]
  rw [← bradyQ32ScalarChord_eq_sum cells q r j]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hRound) (by dsimp only [den]; positivity)

/-- The scalar witness in one of the four orientations of the actual stage grid. -/
def bradyQ32StageScalarWitness (s qsub u v ia ib q : ℕ) (direction : Fin 4) (r : ℕ) : ℕ :=
  let cells := CanonicalPhase2Grid.stageCell s
  match direction.val with
  | 0 => bradyQ32ScalarWitness cells qsub u v ia ib q r
  | 1 => bradyQ32ScalarWitness (fun c d => cells c (399 - d))
      qsub u (399 - v) ia (qsub - 1 - ib) q r
  | 2 => bradyQ32ScalarWitness (fun c d => cells d c) qsub v u ib ia q r
  | _ => bradyQ32ScalarWitness (fun c d => cells (399 - d) c)
      qsub v (399 - u) ib (qsub - 1 - ia) q r

/-- One slope's squared contribution to the stage certificate. -/
def bradyQ32StageScalarSlope (s qsub u v ia ib q : ℕ) (direction : Fin 4) (r : ℕ) : ℕ :=
  bradyQ32StageScalarWitness s qsub u v ia ib q direction r ^ 2

def bradyQ32StageScalarSlopes (s qsub u v ia ib q : ℕ) (direction : Fin 4)
    (start count : ℕ) : ℕ :=
  sumOffsets (bradyQ32StageScalarSlope s qsub u v ia ib q direction) start count

theorem bradyQ32StageScalarSlopes_eq_sum (s qsub u v ia ib q : ℕ) (direction : Fin 4)
    (start count : ℕ) :
    bradyQ32StageScalarSlopes s qsub u v ia ib q direction start count =
      ∑ r ∈ Finset.range count, bradyQ32StageScalarSlope s qsub u v ia ib q direction (start + r) :=
  sumOffsets_eq _ _ _

theorem bradyQ32StageScalarSlopes_add (s qsub u v ia ib q : ℕ) (direction : Fin 4)
    (start first second : ℕ) :
    bradyQ32StageScalarSlopes s qsub u v ia ib q direction start (first + second) =
      bradyQ32StageScalarSlopes s qsub u v ia ib q direction start first +
      bradyQ32StageScalarSlopes s qsub u v ia ib q direction (start + first) second := by
  simp only [bradyQ32StageScalarSlopes, sumOffsets_eq, Finset.sum_range_add, Nat.add_assoc]

theorem bradyQ32StageScalarSlopes_le_of_chunks (s qsub u v ia ib q : ℕ)
    (direction : Fin 4) (length : ℕ) (bounds : ℕ → ℕ) :
    ∀ chunks, (∀ k < chunks, bradyQ32StageScalarSlopes s qsub u v ia ib q direction
      (k * length) length ≤ bounds k) →
    bradyQ32StageScalarSlopes s qsub u v ia ib q direction 0 (chunks * length) ≤
      ∑ k ∈ Finset.range chunks, bounds k
  | 0, _ => by simp [bradyQ32StageScalarSlopes, sumOffsets]
  | chunks + 1, h => by
    rw [Nat.succ_mul, bradyQ32StageScalarSlopes_add, Nat.zero_add, Finset.sum_range_succ]
    exact Nat.add_le_add
      (bradyQ32StageScalarSlopes_le_of_chunks s qsub u v ia ib q direction length bounds chunks
        (fun k hk => h k (by omega)))
      (h chunks (Nat.lt_succ_self _))

private theorem reflectedSubcell {qsub u i : ℕ} {x : ℝ} (hSub : 0 < qsub)
    (hu : u < 400) (hi : i < qsub)
    (hxLo : ((u * qsub + i : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ x)
    (hxHi : x < ((u * qsub + i + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ)) :
    let a := (399 - u) * qsub + (qsub - 1 - i)
    let den := ((400 * qsub : ℕ) : ℝ)
    (a : ℝ) / den < ((a + 1 : ℕ) : ℝ) / den ∧
      (a : ℝ) / den ≤ 1 - x ∧ 1 - x ≤ ((a + 1 : ℕ) : ℝ) / den := by
  intro a den
  have hDen : 0 < den := by dsimp only [den]; positivity
  have hSum : a + (u * qsub + i + 1) = 400 * qsub := by
    calc a + (u * qsub + i + 1) =
        ((399 - u) + u) * qsub + ((qsub - 1 - i) + i + 1) := by dsimp only [a]; ring
      _ = 400 * qsub := by rw [Nat.sub_add_cancel (by omega : u ≤ 399)]; omega
  have hLow : (a : ℝ) / den + ((u * qsub + i + 1 : ℕ) : ℝ) / den = 1 := by
    rw [← add_div, ← Nat.cast_add, hSum]
    exact div_self hDen.ne'
  have hHigh : ((a + 1 : ℕ) : ℝ) / den + ((u * qsub + i : ℕ) : ℝ) / den = 1 := by
    rw [← add_div, ← Nat.cast_add, show (a + 1) + (u * qsub + i) = 400 * qsub by omega]
    exact div_self hDen.ne'
  refine ⟨div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self a) hDen, ?_, ?_⟩
  · linarith only [hxHi, hLow]
  · linarith only [hxLo, hHigh]

/-- Integer comparison for the weighted sum of certified band and orientation bounds. -/
def bradyQ32ScalarBoundsCheck (upper : ℕ → Fin 4 → ℕ) : Bool :=
  decide (3 * 1000000000 * sumOffsets (fun q =>
    mulQ32 q * (upper q 0 + upper q 1 + upper q 2 + upper q 3)) 0 32 <
      9869604401 * (511 * 32) * (400 * 10000) ^ 2 * 65536)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem alphaRho_scaled_stage_lt_of_bradyQ32ScalarBounds
    {s sHi qsub u v ia ib : ℕ} (hs : s ≤ sHi)
    (hSub : 0 < qsub) (hDiv : qsub ∣ 32)
    (hu : u < 400) (hv : v < 400) (hia : ia < qsub) (hib : ib < qsub)
    {upper : ℕ → Fin 4 → ℕ}
    (hBands : ∀ q < 32, ∀ d, bradyQ32StageScalarSlopes sHi qsub u v ia ib q d 0 512 ≤ upper q d)
    (hTotal : bradyQ32ScalarBoundsCheck upper = true)
    {x y : ℝ}
    (hxLo : ((u * qsub + ia : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ x)
    (hxHi : x < ((u * qsub + ia + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ))
    (hyLo : ((v * qsub + ib : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ y)
    (hyHi : y < ((v * qsub + ib + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ)) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y <
        1 - certEps0 := by
  apply alphaRho_scaled_stage_lt_one_sub_certEps0_of_checkpoint hs
  let G := gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid sHi)
  let Gt := gridTreeToArray 400 (CanonicalPhase2Grid.stageGridT sHi)
  let cells := CanonicalPhase2Grid.stageCell sHi
  let w := fun (d : Fin 4) q r => bradyQ32StageScalarWitness sHi qsub u v ia ib q d r
  have hG (a : ℕ) (ha : a < 400) (b : ℕ) (hb : b < 400) :
      G[a * 400 + b]! = cells a b := by
    rw [gridTreeToArray_get _ ha hb, CanonicalPhase2Grid.stageGrid_get _ _ _ (by omega) (by omega)]
  have hGt (a : ℕ) (ha : a < 400) (b : ℕ) (hb : b < 400) :
      Gt[a * 400 + b]! = cells b a := by
    rw [gridTreeToArray_get _ ha hb, CanonicalPhase2Grid.stageGridT_get _ _ _ (by omega) (by omega)]
  have hGm (a : ℕ) (ha : a < 400) (b : ℕ) (hb : b < 400) :
      (mirrorYGrid 400 G)[a * 400 + b]! = cells a (399 - b) := by
    rw [mirrorYGrid_get (by decide) _ ha hb]
    exact hG a ha (399 - b) (by omega)
  have hGtm (a : ℕ) (ha : a < 400) (b : ℕ) (hb : b < 400) :
      (mirrorYGrid 400 Gt)[a * 400 + b]! = cells (399 - b) a := by
    rw [mirrorYGrid_get (by decide) _ ha hb]
    exact hGt a ha (399 - b) (by omega)
  have hX := reflectedSubcell hSub hu hia hxLo hxHi
  have hY := reflectedSubcell hSub hv hib hyLo hyHi
  refine alphaRho_gridDensity_lt_one_of_weightedBradyQuad (Bsub := 32) (by decide)
    G Gt (CanonicalPhase2Grid.stageGrid_transpose sHi) shiftQ32 mulQ32 (fun _ hq => mulQ32_sound hq)
    (w 0) (w 1) (w 2) (w 3) ?_ ?_ ?_ ?_ ?_
  · intro q hq r hr t hl hh
    exact pH_le_bradyQ32ScalarWitness G cells hG hSub hDiv hu hv hia hib hq hr
      hxLo hxHi hyLo hyHi hl.le hh.le
  · intro q hq r hr t hl hh
    have ht : 0 < t := lt_of_le_of_lt (by positivity) hl
    refine pH_gridDensity400_le_of_open_y (mirrorYGrid 400 G) x _ _ (1 - y) t _
      hY.1 hY.2.1 hY.2.2 ht.ne' (fun y' hya hyb => ?_)
    exact pH_le_bradyQ32ScalarWitness (mirrorYGrid 400 G) (fun a b => cells a (399 - b)) hGm
      hSub hDiv hu (by omega) hia (by omega) hq hr hxLo hxHi hya.le hyb hl.le hh.le
  · intro q hq r hr t hl hh
    exact pH_le_bradyQ32ScalarWitness Gt (fun a b => cells b a) hGt hSub hDiv hv hu hib hia hq hr
      hyLo hyHi hxLo hxHi hl.le hh.le
  · intro q hq r hr t hl hh
    have ht : 0 < t := lt_of_le_of_lt (by positivity) hl
    refine pH_gridDensity400_le_of_open_y (mirrorYGrid 400 Gt) y _ _ (1 - x) t _
      hX.1 hX.2.1 hX.2.2 ht.ne' (fun x' hxa hxb => ?_)
    exact pH_le_bradyQ32ScalarWitness (mirrorYGrid 400 Gt) (fun a b => cells (399 - b) a) hGtm
      hSub hDiv hv (by omega) hib (by omega) hq hr hyLo hyHi hxa.le hxb hl.le hh.le
  · have hBound (q : ℕ) (hq : q < 32) (d : Fin 4) :
        (∑ r ∈ Finset.range 511, w d q r ^ 2) ≤ upper q d := by
      have h := hBands q hq d
      simp only [bradyQ32StageScalarSlopes, sumOffsets_eq, Nat.zero_add,
        bradyQ32StageScalarSlope] at h
      exact (Finset.sum_le_sum_of_subset (Finset.range_mono (by decide : 511 ≤ 512))).trans h
    have hBoundSum :
        (∑ q ∈ Finset.range 32, mulQ32 q * ∑ r ∈ Finset.range 511,
          (w 0 q r ^ 2 + w 1 q r ^ 2 + w 2 q r ^ 2 + w 3 q r ^ 2)) ≤
        ∑ q ∈ Finset.range 32, mulQ32 q * (upper q 0 + upper q 1 + upper q 2 + upper q 3) := by
      apply Finset.sum_le_sum
      intro q hq
      have hq' := Finset.mem_range.mp hq
      apply Nat.mul_le_mul_left
      simp only [Finset.sum_add_distrib]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (hBound q hq' 0) (hBound q hq' 1)) (hBound q hq' 2)) (hBound q hq' 3)
    simp only [bradyQ32ScalarBoundsCheck, sumOffsets_eq, Nat.zero_add, decide_eq_true_eq] at hTotal
    exact (Nat.mul_le_mul_left _ hBoundSum).trans_lt hTotal

/-- Numerical obligations for the subcells of one active stage cell. -/
def BradyQ32ScalarCellVerified (s u v qsub : ℕ) : Prop :=
  0 < qsub ∧ qsub ∣ 32 ∧
    ∀ ia < qsub, ∀ ib < qsub, ∃ upper : ℕ → Fin 4 → ℕ,
      (∀ q < 32, ∀ d, bradyQ32StageScalarSlopes s qsub u v ia ib q d 0 512 ≤ upper q d) ∧
        bradyQ32ScalarBoundsCheck upper = true

/-- Scalar checks on the active stage cells establish the full Phase-2 subcriticality statement. -/
theorem alphaRho_phase2_lt_of_bradyQ32ScalarCells
    (hCells : ∀ s < 594, ∀ u < 400, ∀ v < 400,
      150 ≤ u → gridTreeGet certStageGrid u v = s + 1 →
      ∃ qsub, BradyQ32ScalarCellVerified s u v qsub)
    (s : ℕ) (hs : s < 594) (u : ℕ) (hu : u < 400) (v : ℕ) (hv : v < 400)
    (hPhase : 150 ≤ u) (hStage : gridTreeGet certStageGrid u v = s + 1)
    (x y : ℝ)
    (hxLo : (u : ℝ) / 400 ≤ x) (hxHi : x < ((u : ℝ) + 1) / 400)
    (hyLo : (v : ℝ) / 400 ≤ y) (hyHi : y < ((v : ℝ) + 1) / 400) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y <
        1 - certEps0 := by
  obtain ⟨qsub, hSub, hDiv, hWitness⟩ := hCells s hs u hu v hv hPhase hStage
  obtain ⟨ia, hia, hxa, hxb⟩ := exists_bradyQ32_subcell_coordinate hSub hxLo hxHi
  obtain ⟨ib, hib, hya, hyb⟩ := exists_bradyQ32_subcell_coordinate hSub hyLo hyHi
  obtain ⟨upper, hBands, hTotal⟩ := hWitness ia hia ib hib
  exact alphaRho_scaled_stage_lt_of_bradyQ32ScalarBounds le_rfl hSub hDiv hu hv hia hib
    hBands hTotal hxa hxb hya hyb

end NoThreeInLine.Continuum
