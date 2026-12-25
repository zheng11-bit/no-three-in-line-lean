import NoThreeInLine.Continuum.BradyQ32Scalar

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert PureBradyCore PureBradyRadon

private theorem natInterLen_split {a b c d e : ℕ} (hcd : c ≤ d) (hde : d ≤ e) :
    natInterLen a b c d + natInterLen a b d e = natInterLen a b c e := by
  unfold natInterLen
  dsimp only
  split_ifs <;> omega

private theorem sum_natInterLen (a b : ℕ) (X : ℕ → ℕ) (M : ℕ)
    (hX : ∀ i < M, X i ≤ X (i + 1)) :
    (∑ i ∈ Finset.range M, natInterLen a b (X i) (X (i + 1))) = natInterLen a b (X 0) (X M) := by
  induction M with
  | zero => simp [natInterLen]; split_ifs <;> omega
  | succ M ih =>
    have h0 : ∀ i ≤ M, X 0 ≤ X i := by
      intro i hi
      induction i with
      | zero => exact le_rfl
      | succ i ih' => exact (ih' (by omega)).trans (hX i (by omega))
    rw [Finset.sum_range_succ, ih (fun i hi => hX i (by omega))]
    exact natInterLen_split (h0 M le_rfl) (hX M (by omega))

/-- Exact column overlap for a constant column as one padded strip. -/
def bradyFlatColumnOverlap (g M Bsub q offset sample : ℕ) : ℕ :=
  let yLo := 100000000 + 5110 * sample - 5110 * offset + 4599
  let yHi := yLo + 2555 * (2 * q + 1)
  g * natInterLen yLo yHi (100000000 - 14540) (100000000 + M * (5110 * Bsub) + 14540)

theorem bradyColumnOverlap_const (g M Bsub q offset sample : ℕ) (hM : 0 < M) (hBsub : 0 < Bsub) :
    bradyColumnOverlap (fun _ => g) M Bsub q offset sample = bradyFlatColumnOverlap g M Bsub q offset sample := by
  rw [bradyColumnOverlap_eq_colRawSum _ _ _ _ _ _ hBsub]
  let D := 5110 * Bsub
  let a := 100000000 + 5110 * sample - 5110 * offset + 4599
  let b := a + 2555 * (2 * q + 1)
  let T := fun i => 100000000 + i * D
  let X := fun i => if i = 0 then 100000000 - 14540 else if i = M then T i + 14540 else T i
  have hLeft (i : ℕ) (hi : i < M) : X i ≤ T i := by
    by_cases h : i = 0
    · subst i; simp [X, T]
    · simp [X, h, hi.ne]
  have hRight (i : ℕ) : T (i + 1) ≤ X (i + 1) := by
    have hM0 : M ≠ 0 := Nat.ne_of_gt hM
    by_cases h : i + 1 = M <;> simp [X, h, hM0]
  have hMon (i : ℕ) : T i ≤ T (i + 1) := by simp [T, Nat.add_mul]
  have hX (i : ℕ) (hi : i < M) : X i ≤ X (i + 1) :=
    (hLeft i hi).trans ((hMon i).trans (hRight i))
  have hRows : colRawSum (fun _ => g) M Bsub q offset sample =
      ∑ i ∈ Finset.range M, g * natInterLen a b (X i) (X (i + 1)) := by
    unfold colRawSum
    dsimp only
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hNoBelow : (if 0 < i then g else 0) ≤ g := by split_ifs <;> omega
    have hNoAbove : (if i + 1 < M then g else 0) ≤ g := by split_ifs <;> omega
    rw [ite_eq_right (not_lt.mpr hNoBelow), ite_eq_right (not_lt.mpr hNoAbove)]
    simp only [zero_mul, add_zero]
    have hNext : T i + D = T (i + 1) := by simp [T, Nat.add_mul, Nat.add_assoc]
    change g * natInterLen a b (T i) (T i + D) +
      (if i = 0 then g * natInterLen a b (T i - 14540) (T i) else 0) +
      (if i + 1 = M then g * natInterLen a b (T i + D) (T i + D + 14540) else 0) = _
    rw [hNext]
    have hOuterLeft : X i = if i = 0 then T i - 14540 else T i := by
      by_cases h : i = 0
      · subst i; simp [X, T]
      · simp [X, h, hi'.ne]
    have hOuterRight : X (i + 1) = if i + 1 = M then T (i + 1) + 14540 else T (i + 1) := by
      simp [X]
    rw [hOuterLeft, hOuterRight]
    by_cases hLo : i = 0 <;> by_cases hHi : i + 1 = M
    · simp only [ite_eq_left hLo, ite_eq_left hHi, ← Nat.mul_add]
      rw [Nat.add_comm (natInterLen a b (T i) (T (i + 1))),
        natInterLen_split (Nat.sub_le ..) (hMon i), natInterLen_split ((Nat.sub_le ..).trans (hMon i)) (Nat.le_add_right ..)]
    · simp only [ite_eq_left hLo, ite_eq_right hHi, add_zero, ← Nat.mul_add]
      rw [Nat.add_comm (natInterLen a b (T i) (T (i + 1))), natInterLen_split (Nat.sub_le ..) (hMon i)]
    · simp only [ite_eq_right hLo, ite_eq_left hHi, add_zero, ← Nat.mul_add]
      rw [natInterLen_split (hMon i) (Nat.le_add_right ..)]
    · simp [hLo, hHi]
  rw [hRows, ← Finset.mul_sum, sum_natInterLen a b X M hX]
  have hM0 : M ≠ 0 := Nat.ne_of_gt hM
  simp [X, T, hM0, a, b, D, bradyFlatColumnOverlap]

/-- Evaluate the horizontal chord with the first 150 uniform columns reduced
    to single padded strips, using the scalar overlap for the other columns. -/
def bradyQ32HorizontalStageChord (s q r sample : ℕ) : ℕ :=
  ((List.range 400).map (fun u =>
    let j := sample + bradyOff 9 r u + q * u
    if u < 150 then bradyFlatColumnOverlap 19960 400 32 q (bOffQ32 q) j
    else bradyColumnOverlap (CanonicalPhase2Grid.stageCell s u) 400 32 q (bOffQ32 q) j)).sum

private theorem sum_map_range (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem bradyQ32HorizontalStageChord_eq (s q r sample : ℕ) :
    bradyQ32HorizontalStageChord s q r sample = bradyQ32ScalarChord (CanonicalPhase2Grid.stageCell s) q r sample := by
  rw [bradyQ32HorizontalStageChord, sum_map_range, bradyQ32ScalarChord_eq_sum]
  apply Finset.sum_congr rfl
  intro u hu
  dsimp only
  split_ifs with h
  · rw [← bradyColumnOverlap_const _ _ _ _ _ _ (by decide) (by decide)]
    apply bradyColumnOverlap_congr (by decide)
    intro v hv
    have hu' := Finset.mem_range.mp hu
    simp only [CanonicalPhase2Grid.stageCell, hu', hv, and_self, ↓reduceIte, h]
  · rfl

/-- The horizontal scalar witness evaluated using collapsed constant columns. -/
def bradyQ32HorizontalStageWitness (s qsub u v ia ib q r : ℕ) : ℕ :=
  let yAdj := v * 32 + ib * (32 / qsub) + bOffQ32 q - q * u - (32 + 5)
  let lo := yAdj - bradyOff 9 r u + adjLo 32 qsub ia q r
  let span := adjSpan 32 qsub ia q r
  ceilDiv (bradyQ32MaxOffsets (bradyQ32HorizontalStageChord s q r) lo span) (2 ^ shiftQ32 q)

theorem bradyQ32HorizontalStageWitness_eq (s qsub u v ia ib q r : ℕ) :
    bradyQ32HorizontalStageWitness s qsub u v ia ib q r = bradyQ32StageScalarWitness s qsub u v ia ib q 0 r := by
  have hChord := funext (bradyQ32HorizontalStageChord_eq s q r)
  unfold bradyQ32HorizontalStageWitness bradyQ32StageScalarWitness bradyQ32ScalarWitness
  simp only [Fin.val_zero]
  rw [hChord]

end NoThreeInLine.Continuum
