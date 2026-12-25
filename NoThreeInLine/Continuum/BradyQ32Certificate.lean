import NoThreeInLine.Continuum.PureBradyRadon
import NoThreeInLine.Continuum.PureBradyQ32Params

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert PureBradyCore PureBradyRadon

private def q32Column (q : ℕ) : (ℕ → ℕ) → ℕ → ℕ :=
  let radix := 2 ^ 64
  let stride := radix ^ 32
  let taps := 32 + q + 6
  let strideTop := PureBradyCore.powBin stride 9 399
  let main := packKernel radix (convKernelMain 32 q) taps
  let previous := packKernel radix (convKernelE1m 32 q) taps
  let next := packKernel radix (convKernelE1p 32 q) taps
  let bottom := packKernel radix (convKernelBot q) taps
  let top := packKernel radix (convKernelTop 32 q) taps
  fun rows u => buildConvCol radix strideTop 400 32 q (bOffQ32 q) u
    main previous next bottom top (mkPackedColData stride 400 rows)

private def q32ColumnsOf (cells : ℕ → ℕ → ℕ) (q : ℕ) : BTree :=
  let column := q32Column q
  BTree.ofFn (fun u => column (cells u) u) 9 0

def bradyQ32Columns (grid : Array ℕ) (q : ℕ) : BTree :=
  q32ColumnsOf (fun u v => grid[u * 400 + v]!) q

private theorem mkPackedColData_congr {M stride : ℕ} {f g : ℕ → ℕ}
    (h : ∀ v < M, f v = g v) :
    mkPackedColData stride M f = mkPackedColData stride M g := by
  have hMain : (fun v => if v < M then f v else 0) =
      (fun v => if v < M then g v else 0) := by
    funext v
    by_cases hv : v < M
    · simp only [if_pos hv, h v hv]
    · simp only [if_neg hv]
  have hPrev : (fun v => if v < M then
      if (if v > 0 then f (v - 1) else 0) > f v then
        (if v > 0 then f (v - 1) else 0) - f v else 0 else 0) =
      (fun v => if v < M then
        if (if v > 0 then g (v - 1) else 0) > g v then
          (if v > 0 then g (v - 1) else 0) - g v else 0 else 0) := by
    funext v
    by_cases hv : v < M
    · by_cases h0 : v > 0
      · simp only [if_pos hv, if_pos h0, h v hv, h (v - 1) (by omega)]
      · simp only [if_pos hv, if_neg h0, h v hv]
    · simp only [if_neg hv]
  have hNext : (fun v => if v < M then
      if (if v + 1 < M then f (v + 1) else 0) > f v then
        (if v + 1 < M then f (v + 1) else 0) - f v else 0 else 0) =
      (fun v => if v < M then
        if (if v + 1 < M then g (v + 1) else 0) > g v then
          (if v + 1 < M then g (v + 1) else 0) - g v else 0 else 0) := by
    funext v
    by_cases hv : v < M
    · by_cases h1 : v + 1 < M
      · simp only [if_pos hv, if_pos h1, h v hv, h (v + 1) h1]
      · simp only [if_pos hv, if_neg h1, h v hv]
    · simp only [if_neg hv]
  unfold mkPackedColData
  dsimp only
  rw [hMain, hPrev, hNext, congrFun hMain 0, congrFun hMain (M - 1)]

private theorem q32ColumnsOf_congr {f g : ℕ → ℕ → ℕ} (q : ℕ)
    (h : ∀ u < 400, ∀ v < 400, f u v = g u v) : q32ColumnsOf f q = q32ColumnsOf g q := by
  unfold q32ColumnsOf
  apply congrArg (fun columns => BTree.ofFn columns 9 0)
  funext u
  by_cases hu : u < 400
  · simp only [q32Column, mkPackedColData_congr (h u hu)]
  · simp only [q32Column, buildConvCol, if_neg hu]

private theorem bradyQ32Columns_sound (grid : Array ℕ) (q : ℕ) :
    (∀ u < 400, (bradyQ32Columns grid q).get 9 u =
      buildConvCol (2 ^ 64) (((2 ^ 64) ^ 32) ^ 399) 400 32 q (bOffQ32 q) u
        (packKernel (2 ^ 64) (convKernelMain 32 q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelE1m 32 q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelE1p 32 q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelBot q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelTop 32 q) (32 + q + 6))
        (mkPackedColData ((2 ^ 64) ^ 32) 400 fun v => grid[u * 400 + v]!)) ∧
    (∀ u, 400 ≤ u → u < 512 → (bradyQ32Columns grid q).get 9 u = 0) := by
  constructor
  · intro u hu
    unfold bradyQ32Columns q32ColumnsOf
    rw [BTree.get_ofFn _ 9 0 u (by omega), Nat.zero_add]
    simp only [q32Column]
    rw [core_powBin_eq_pow _ 9 399 (by decide)]
  · intro u hu hu512
    unfold bradyQ32Columns q32ColumnsOf
    rw [BTree.get_ofFn _ 9 0 u hu512, Nat.zero_add]
    simp only [q32Column, buildConvCol, if_neg (Nat.not_lt.mpr hu)]

private def bradyMergePow2 (width : ℕ) : ℕ → ℕ → BTree → BTree → BTree
  | 0, shift, .leaf l, .leaf r =>
    .node (.leaf (l + (r >>> (width * shift))))
      (.leaf (l + (r >>> (width * (shift + 1)))))
  | d + 1, shift, .node ll lr, .node rl rr =>
    .node (bradyMergePow2 width d shift ll rl)
      (bradyMergePow2 width d (shift + 2 ^ d) lr rr)
  | _, _, _, _ => .leaf 0

private theorem bradyMergePow2_eq (width d shift : ℕ) (l r : BTree) :
    bradyMergePow2 width d shift l r = mergeBrady (2 ^ width) d ((2 ^ width) ^ shift) l r := by
  induction d generalizing shift l r with
  | zero =>
    cases l <;> cases r <;>
      simp [bradyMergePow2, mergeBrady, Nat.shiftRight_eq_div_pow, pow_mul, pow_succ]
  | succ d ih =>
    cases l <;> cases r <;>
      simp [bradyMergePow2, mergeBrady, ih, core_powBase2_eq, pow_add]

private def bradyForwardPow2 (width : ℕ) : ℕ → BTree → BTree
  | 0, t => t
  | d + 1, .node l r => bradyMergePow2 width d 0 (bradyForwardPow2 width d l) (bradyForwardPow2 width d r)
  | _, t => t

private theorem bradyForwardPow2_eq (width d : ℕ) (t : BTree) :
    bradyForwardPow2 width d t = runBrady (2 ^ width) d t := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    cases t <;> simp [bradyForwardPow2, runBrady, ih, bradyMergePow2_eq]

private def bradySplitPow2 (width : ℕ) : ℕ → ℕ → BTree → BTree × BTree
  | 0, shift, .node (.leaf l) (.leaf r) =>
    (.leaf (l + r), .leaf ((l <<< (width * shift)) + (r <<< (width * (shift + 1)))))
  | d + 1, shift, .node l r =>
    let (ll, lr) := bradySplitPow2 width d shift l
    let (rl, rr) := bradySplitPow2 width d (shift + 2 ^ d) r
    (.node ll rl, .node lr rr)
  | _, _, _ => (.leaf 0, .leaf 0)

private theorem bradySplitPow2_eq (width d shift : ℕ) (t : BTree) :
    bradySplitPow2 width d shift t = splitAdjoint (2 ^ width) d ((2 ^ width) ^ shift) t := by
  induction d generalizing shift t with
  | zero =>
    cases t with
    | leaf _ => rfl
    | node l r =>
      cases l <;> cases r <;>
        simp [bradySplitPow2, splitAdjoint, Nat.shiftLeft_eq, pow_mul, pow_succ]
  | succ d ih =>
    cases t <;> simp [bradySplitPow2, splitAdjoint, ih, core_powBase2_eq, pow_add]

private def bradyAdjointPow2 (width : ℕ) : ℕ → BTree → BTree
  | 0, t => t
  | d + 1, t =>
    let (l, r) := bradySplitPow2 width d 0 t
    .node (bradyAdjointPow2 width d l) (bradyAdjointPow2 width d r)

private theorem bradyAdjointPow2_eq (width d : ℕ) (t : BTree) :
    bradyAdjointPow2 width d t = runAdjointBrady (2 ^ width) d t := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih => simp [bradyAdjointPow2, runAdjointBrady, bradySplitPow2_eq, ih]

private def q32Witness (columns : BTree) (qsub ia q : ℕ) : BTree :=
  let lanes := nbQ32 q
  let S := shiftQ32 q
  let radix := 2 ^ 64
  sinoToWitTree radix (repLanesGen (2 ^ 63) radix 16 lanes)
    (repLanesGen (2 ^ 63 - 1) radix 16 lanes) (2 ^ 63)
    (repLanesGen (2 ^ S - 1) radix 16 lanes) (repLanesGen (2 ^ (64 - S) - 1) radix 16 lanes)
    (2 ^ S) (adjLo 32 qsub ia q) (adjSpan 32 qsub ia q) 9 0 (bradyForwardPow2 64 9 columns)

private theorem q32Witness_eq (columns : BTree) (qsub ia q : ℕ) (hq : q < 32) :
    q32Witness columns qsub ia q =
      sinoToWitTree (2 ^ 64) (PureGmpSimd.simdMaskHi 64 (nbQ32 q)) (simdMaskLow 64 (nbQ32 q)) (2 ^ 63)
        (simdMaskRound 64 (shiftQ32 q) (nbQ32 q)) (simdMaskKeep 64 (shiftQ32 q) (nbQ32 q))
        (2 ^ shiftQ32 q) (adjLo 32 qsub ia q) (adjSpan 32 qsub ia q) 9 0 (runBrady (2 ^ 64) 9 columns) := by
  simp only [q32Witness, bradyForwardPow2_eq]
  rw [repLanesGen_eq_simdMaskHi 64 _ (nbQ32_bounds hq).2,
    repLanesGen_eq_simdMaskLow 64 _ (nbQ32_bounds hq).2,
    repLanesGen_eq_simdMaskKeep 64 _ _ (nbQ32_bounds hq).2,
    repLanesGen_eq_simdMaskRound 64 _ _ (nbQ32_bounds hq).2]

private structure Q32BandData where
  hp : BTree
  hm : BTree
  vp : BTree
  vm : BTree

private def q32BandData (colHP colHM colVP colVM : BTree) (qsub ia ib q : ℕ) : Q32BandData :=
  let lanes := nbQ32 q
  let radix := 2 ^ 64
  let square := simdSqFast 20 (2 ^ 20 - 1) (repLanesGen 1 radix 16 lanes)
  let hp := q32Witness colHP qsub ia q
  let hm := q32Witness colHM qsub ia q
  let vp := q32Witness colVP qsub ib q
  let vm := q32Witness colVM qsub ib q
  ⟨bradyAdjointPow2 64 9 (hp.map square), bradyAdjointPow2 64 9 (hm.map square),
    bradyAdjointPow2 64 9 (vp.map square), bradyAdjointPow2 64 9 (vm.map square)⟩

private def q32Lane (packed index : ℕ) : ℕ :=
  (packed >>> (64 * index)) % 2 ^ 64

private theorem q32Lane_eq (packed index : ℕ) :
    q32Lane packed index = PureGmpSimd.lane 64 packed index := by
  rw [q32Lane, Nat.shiftRight_eq_div_pow, PureGmpSimd.lane]

private def q32BandComponent (band : Q32BandData) (qsub u v ia ib q : ℕ) (direction : Fin 4) : ℕ :=
  let raw (t : BTree) (column row subrow : ℕ) :=
    q32Lane (t.get 9 column)
      (row * 32 + subrow * (32 / qsub) + bOffQ32 q - q * column - (32 + 5))
  match direction.val with
  | 0 => raw band.hp u v ib
  | 1 => raw band.hm u (399 - v) (qsub - 1 - ib)
  | 2 => raw band.vp v u ia
  | _ => raw band.vm v (399 - u) (qsub - 1 - ia)

private def q32BandSum (band : Q32BandData) (qsub u v ia ib q : ℕ) : ℕ :=
  let component := q32BandComponent band qsub u v ia ib q
  mulQ32 q * (component 0 + component 1 + component 2 + component 3)

private def q32BandFromColumns (colHP colHM colVP colVM : BTree) (qsub u v ia ib q : ℕ) : ℕ :=
  q32BandSum (q32BandData colHP colHM colVP colVM qsub ia ib q) qsub u v ia ib q

private def q32Band (grid gridT : Array ℕ) (qsub u v ia ib q : ℕ) : ℕ :=
  q32BandFromColumns (bradyQ32Columns grid q) (bradyQ32Columns (mirrorYGrid 400 grid) q)
    (bradyQ32Columns gridT q) (bradyQ32Columns (mirrorYGrid 400 gridT) q) qsub u v ia ib q

private def q32ScoreBelowThreshold (score : ℕ) : Bool :=
  decide (3 * 1000000000 * score < 9869604401 * (511 * 32) * (400 * 10000) ^ 2 * 65536)

private def bradyQ32CheckBands (band : ℕ → ℕ) : Bool :=
  q32ScoreBelowThreshold ((List.range 32).map band).sum

def bradyQ32SubcellCheck (grid gridT : Array ℕ) (qsub u v ia ib : ℕ) : Bool :=
  bradyQ32CheckBands (q32Band grid gridT qsub u v ia ib)

private theorem list_sum_range_eq_finset (f : ℕ → ℕ) : ∀ n : ℕ,
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by simp [List.range_succ, Finset.sum_range_succ, list_sum_range_eq_finset f n]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem alphaRho_lt_one_of_bradyQ32SubcellCheck
    {grid gridT : Array ℕ} {qsub u v ia ib : ℕ}
    (hT : IsTranspose 400 grid gridT)
    (hGrid : ∀ x < 400, ∀ y < 400, grid[x * 400 + y]! ≤ 42731)
    (hqsub : 0 < qsub) (hqDiv : qsub ∣ 32)
    (hu : u < 400) (hv : v < 400) (hia : ia < qsub) (hib : ib < qsub)
    (hCheck : bradyQ32SubcellCheck grid gridT qsub u v ia ib = true)
    (x y : ℝ)
    (hxLo : ((u * qsub + ia : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ x)
    (hxHi : x < ((u * qsub + ia + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ))
    (hyLo : ((v * qsub + ib : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ y)
    (hyHi : y < ((v * qsub + ib + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ)) :
    alphaRho (gridDensity 400 10000 grid) x y < 1 := by
  simp only [bradyQ32SubcellCheck, bradyQ32CheckBands, q32ScoreBelowThreshold] at hCheck
  have hSumLt : 3 * 1000000000 * (∑ q ∈ Finset.range 32, q32Band grid gridT qsub u v ia ib q)
      < 9869604401 * (511 * 32) * (400 * 10000) ^ 2 * 65536 := by
    simpa only [list_sum_range_eq_finset] using (of_decide_eq_true hCheck)
  refine alphaRho_lt_one_of_pow2Brady_subcell (Bsub := 32) (W := 64) (K := 20) (maxG := 42731)
    (by decide) (by decide) hqsub hqDiv (by decide) (by decide) (by decide) (by decide)
    hu hv hia hib bOffQ32 nbQ32 shiftQ32 mulQ32
    (fun _ hq => (bOffQ32_bounds hq).1) (fun _ hq => (bOffQ32_bounds hq).2.1)
    (fun _ hq => (bOffQ32_bounds hq).2.2) (fun _ hq => (nbQ32_bounds hq).1)
    (fun _ hq => (nbQ32_bounds hq).2) (fun q _ => by have := shiftQ32_bounds q; omega)
    (fun _ hq => mulQ32_sound hq)
    (fun _ hq _ hr => ⟨(adjSpanQ32_le_69 hqsub hia hq hr).trans (by decide),
      (adjSpanQ32_le_69 hqsub hib hq hr).trans (by decide)⟩)
    grid gridT hT hGrid (by decide)
    (bradyQ32Columns grid) (bradyQ32Columns (mirrorYGrid 400 grid))
    (bradyQ32Columns gridT) (bradyQ32Columns (mirrorYGrid 400 gridT))
    (fun _ _ => ⟨BTree.ofFn_hasDepth _ _ _, BTree.ofFn_hasDepth _ _ _, BTree.ofFn_hasDepth _ _ _,
      BTree.ofFn_hasDepth _ _ _⟩)
    (fun q _ => bradyQ32Columns_sound _ q) (fun q _ => bradyQ32Columns_sound _ q)
    (fun q _ => bradyQ32Columns_sound _ q) (fun q _ => bradyQ32Columns_sound _ q)
    (fun _ hq => Or.inl (roundCapQ32_lt hq)) ?_ x y hxLo hxHi hyLo hyHi
  refine lt_of_le_of_lt (Nat.mul_le_mul_left (3 * 1000000000) ?_) hSumLt
  apply le_of_eq
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqLt := Finset.mem_range.mp hq
  simp only [q32Band, q32BandFromColumns, q32BandData, q32BandSum, q32BandComponent,
    q32Lane_eq, bradyAdjointPow2_eq,
    repLanesGen_eq_simdMaskOne 64 _ (nbQ32_bounds hqLt).2, q32Witness_eq _ _ _ _ hqLt]
  rfl

private def q32StageBandData (s qsub ia ib q : ℕ) : Q32BandData :=
  q32BandData (q32ColumnsOf (CanonicalPhase2Grid.stageCell s) q)
    (q32ColumnsOf (fun i j => CanonicalPhase2Grid.stageCell s i (399 - j)) q)
    (q32ColumnsOf (fun i j => CanonicalPhase2Grid.stageCell s j i) q)
    (q32ColumnsOf (fun i j => CanonicalPhase2Grid.stageCell s (399 - j) i) q)
    qsub ia ib q

/-- Run the Q32 verifier on the actual continuum grid at the end of stage `s`. -/
def bradyQ32StageSubcellCheck (s qsub u v ia ib : ℕ) : Bool :=
  bradyQ32CheckBands fun q =>
    q32BandSum (q32StageBandData s qsub ia ib q) qsub u v ia ib q

/-- Check a claimed score bound for an individual slope band. -/
def bradyQ32StageBandCheck (s qsub u v ia ib q bound : ℕ) : Bool :=
  decide (q32BandSum (q32StageBandData s qsub ia ib q) qsub u v ia ib q ≤ bound)

/-- Bound the unweighted contribution of a single orientation within a slope band. -/
def bradyQ32StageOrientationCheck (s qsub u v ia ib q : ℕ) (direction : Fin 4) (bound : ℕ) : Bool :=
  decide (q32BandComponent (q32StageBandData s qsub ia ib q) qsub u v ia ib q direction ≤ bound)

theorem bradyQ32StageBandCheck_of_orientationChecks {s qsub u v ia ib q bound : ℕ}
    {bounds : Fin 4 → ℕ}
    (checks : ∀ direction,
      bradyQ32StageOrientationCheck s qsub u v ia ib q direction (bounds direction) = true)
    (hBound : mulQ32 q * (bounds 0 + bounds 1 + bounds 2 + bounds 3) ≤ bound) :
    bradyQ32StageBandCheck s qsub u v ia ib q bound = true := by
  simp only [bradyQ32StageOrientationCheck, decide_eq_true_eq] at checks
  simp only [bradyQ32StageBandCheck, q32BandSum]
  exact decide_eq_true ((Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (checks 0) (checks 1)) (checks 2)) (checks 3))).trans hBound)

/-- Check the sum of separately certified band bounds. -/
def bradyQ32BandBoundsCheck (bounds : ℕ → ℕ) : Bool :=
  bradyQ32CheckBands bounds

theorem bradyQ32StageSubcellCheck_of_bandChecks {s qsub u v ia ib : ℕ} {bounds : ℕ → ℕ}
    (hBands : ∀ q < 32, bradyQ32StageBandCheck s qsub u v ia ib q (bounds q) = true)
    (hTotal : bradyQ32BandBoundsCheck bounds = true) :
    bradyQ32StageSubcellCheck s qsub u v ia ib = true := by
  simp only [bradyQ32StageBandCheck, decide_eq_true_eq] at hBands
  simp only [bradyQ32StageSubcellCheck, bradyQ32CheckBands, q32ScoreBelowThreshold,
    decide_eq_true_eq, list_sum_range_eq_finset]
  simp only [bradyQ32BandBoundsCheck, bradyQ32CheckBands, q32ScoreBelowThreshold,
    decide_eq_true_eq, list_sum_range_eq_finset] at hTotal
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun q hq =>
    hBands q (Finset.mem_range.mp hq))) hTotal

private theorem bradyQ32StageSubcellCheck_eq (s qsub u v ia ib : ℕ) :
    bradyQ32StageSubcellCheck s qsub u v ia ib =
      bradyQ32SubcellCheck (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s))
        (gridTreeToArray 400 (CanonicalPhase2Grid.stageGridT s)) qsub u v ia ib := by
  unfold bradyQ32StageSubcellCheck bradyQ32SubcellCheck
  apply congrArg bradyQ32CheckBands
  funext q
  unfold q32Band bradyQ32Columns q32BandFromColumns q32StageBandData
  have hp : q32ColumnsOf (CanonicalPhase2Grid.stageCell s) q =
      q32ColumnsOf (fun i j =>
        (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s))[i * 400 + j]!) q := by
    apply q32ColumnsOf_congr
    intro i hi j hj
    rw [gridTreeToArray_get _ hi hj, CanonicalPhase2Grid.stageGrid_get s i j (by omega) (by omega)]
  have hm : q32ColumnsOf (fun i j => CanonicalPhase2Grid.stageCell s i (399 - j)) q =
      q32ColumnsOf (fun i j =>
        (mirrorYGrid 400 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)))[i * 400 + j]!) q := by
    apply q32ColumnsOf_congr
    intro i hi j hj
    rw [mirrorYGrid_get (by decide) _ hi hj, gridTreeToArray_get _ hi (by omega : 399 - j < 400),
      CanonicalPhase2Grid.stageGrid_get s i (399 - j) (by omega) (by omega)]
  have vp : q32ColumnsOf (fun i j => CanonicalPhase2Grid.stageCell s j i) q =
      q32ColumnsOf (fun i j =>
        (gridTreeToArray 400 (CanonicalPhase2Grid.stageGridT s))[i * 400 + j]!) q := by
    apply q32ColumnsOf_congr
    intro i hi j hj
    rw [gridTreeToArray_get _ hi hj, CanonicalPhase2Grid.stageGridT_get s i j (by omega) (by omega)]
  have vm : q32ColumnsOf (fun i j => CanonicalPhase2Grid.stageCell s (399 - j) i) q =
      q32ColumnsOf (fun i j =>
        (mirrorYGrid 400 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGridT s)))[i * 400 + j]!) q := by
    apply q32ColumnsOf_congr
    intro i hi j hj
    rw [mirrorYGrid_get (by decide) _ hi hj, gridTreeToArray_get _ hi (by omega : 399 - j < 400),
      CanonicalPhase2Grid.stageGridT_get s i (399 - j) (by omega) (by omega)]
  simp only [hp, hm, vp, vm]

/-- Verify subcells at fixed offsets while sharing the 32 bands across all listed parent cells. -/
def bradyQ32StageSubcellBatchCheck (s qsub ia ib : ℕ) (cells : List (ℕ × ℕ)) : Bool :=
  let bands := (List.range 32).map fun q => (q, q32StageBandData s qsub ia ib q)
  cells.all fun (u, v) =>
    q32ScoreBelowThreshold
      (bands.map (fun (q, band) => q32BandSum band qsub u v ia ib q)).sum

theorem bradyQ32StageSubcellCheck_of_mem_batch {s qsub u v ia ib : ℕ} {cells : List (ℕ × ℕ)}
    (hCheck : bradyQ32StageSubcellBatchCheck s qsub ia ib cells = true)
    (hMem : (u, v) ∈ cells) : bradyQ32StageSubcellCheck s qsub u v ia ib = true := by
  simp only [bradyQ32StageSubcellBatchCheck, List.map_map, Function.comp_def] at hCheck
  exact List.all_eq_true.mp hCheck (u, v) hMem

private theorem bradyQ32Stage_grid_cap (s : ℕ) (u : ℕ) (hu : u < 400) (v : ℕ) (hv : v < 400) :
    (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s))[u * 400 + v]! ≤ 42731 := by
  rw [gridTreeToArray_get _ hu hv, CanonicalPhase2Grid.stageGrid_get s _ _ (by omega) (by omega)]
  unfold CanonicalPhase2Grid.stageCell
  rw [if_pos ⟨hu, hv⟩]
  by_cases hEarly : u < 150
  · rw [if_pos hEarly]
    decide
  · rw [if_neg hEarly]
    dsimp only
    split
    · simpa only [certValArray, gridTreeToArray_get _ hu hv] using certValArray_maxCell_pure u hu v hv
    · exact Nat.zero_le _

theorem alphaRho_scaled_stage_lt_of_bradyQ32StageSubcellCheck
    {s sHi qsub u v ia ib : ℕ} (hs : s ≤ sHi)
    (hqsub : 0 < qsub) (hqDiv : qsub ∣ 32)
    (hu : u < 400) (hv : v < 400) (hia : ia < qsub) (hib : ib < qsub)
    (hCheck : bradyQ32StageSubcellCheck sHi qsub u v ia ib = true)
    (x y : ℝ)
    (hxLo : ((u * qsub + ia : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ x)
    (hxHi : x < ((u * qsub + ia + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ))
    (hyLo : ((v * qsub + ib : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ y)
    (hyHi : y < ((v * qsub + ib + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ)) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y < 1 - certEps0 := by
  rw [bradyQ32StageSubcellCheck_eq] at hCheck
  exact alphaRho_scaled_stage_lt_one_sub_certEps0_of_checkpoint hs
    (alphaRho_lt_one_of_bradyQ32SubcellCheck (CanonicalPhase2Grid.stageGrid_transpose sHi)
      (bradyQ32Stage_grid_cap sHi) hqsub hqDiv hu hv hia hib hCheck x y hxLo hxHi hyLo hyHi)

/-- A successful cell check covers all of its `qsub × qsub` half-open subcells. -/
def bradyQ32StageCellCheck (s u v qsub : ℕ) : Bool :=
  decide (0 < qsub ∧ qsub ∣ 32 ∧ u < 400 ∧ v < 400) &&
    (List.range qsub).all fun ia =>
      (List.range qsub).all fun ib => bradyQ32StageSubcellCheck s qsub u v ia ib

/-- Verify all subdivisions of a nonempty list of cells using the batched subcell verifier. -/
def bradyQ32StageCellBatchCheck (s qsub : ℕ) (cells : List (ℕ × ℕ)) : Bool :=
  match cells with
  | [] => true
  | _ :: _ => (decide (0 < qsub ∧ qsub ∣ 32) &&
      (cells.all fun (u, v) => decide (u < 400 ∧ v < 400))) &&
      (List.range qsub).all fun ia =>
        (List.range qsub).all fun ib => bradyQ32StageSubcellBatchCheck s qsub ia ib cells

theorem bradyQ32StageCellCheck_of_mem_batch {s qsub u v : ℕ} {cells : List (ℕ × ℕ)}
    (hCheck : bradyQ32StageCellBatchCheck s qsub cells = true)
    (hMem : (u, v) ∈ cells) : bradyQ32StageCellCheck s u v qsub = true := by
  cases cells with
  | nil => simp at hMem
  | cons head tail =>
    simp only [bradyQ32StageCellBatchCheck, Bool.and_eq_true, decide_eq_true_eq] at hCheck
    obtain ⟨⟨⟨hq, hd⟩, hCoords⟩, hSubcells⟩ := hCheck
    have hCoord : u < 400 ∧ v < 400 :=
      of_decide_eq_true (List.all_eq_true.mp hCoords (u, v) hMem)
    simp only [bradyQ32StageCellCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨hq, hd, hCoord⟩, fun ia hia ib hib => ?_⟩
    exact bradyQ32StageSubcellCheck_of_mem_batch
      (List.all_eq_true.mp (List.all_eq_true.mp hSubcells ia hia) ib hib) hMem

/-- Every point in a coarse half-open coordinate interval lies in a subcell. -/
theorem exists_bradyQ32_subcell_coordinate {u qsub : ℕ} {t : ℝ} (hq : 0 < qsub)
    (hlo : (u : ℝ) / 400 ≤ t) (hhi : t < ((u : ℝ) + 1) / 400) :
    ∃ i < qsub, ((u * qsub + i : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) ≤ t ∧
      t < ((u * qsub + i + 1 : ℕ) : ℝ) / ((400 * qsub : ℕ) : ℝ) := by
  have ht0 : 0 ≤ t := (div_nonneg (Nat.cast_nonneg u) (by norm_num)).trans hlo
  let D : ℝ := ((400 * qsub : ℕ) : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr (Nat.mul_pos (by decide) hq)
  have hqR : (0 : ℝ) < qsub := Nat.cast_pos.mpr hq
  have hlo' := (div_le_iff₀ (by norm_num : (0 : ℝ) < 400)).mp hlo
  have hhi' := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 400)).mp hhi
  have hLoD : ((u * qsub : ℕ) : ℝ) ≤ t * D := by
    simpa only [D, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
      mul_le_mul_of_nonneg_right hlo' hqR.le
  have hHiD : t * D < ((u * qsub + qsub : ℕ) : ℝ) := by
    simpa only [D, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_assoc, add_mul, one_mul] using
      mul_lt_mul_of_pos_right hhi' hqR
  let k := Nat.floor (t * D)
  have hkLo : u * qsub ≤ k := Nat.le_floor hLoD
  have hkHi : k < u * qsub + qsub := (Nat.floor_lt (mul_nonneg ht0 hD.le)).mpr hHiD
  let i := k - u * qsub
  have hi : i < qsub := by dsimp only [i]; omega
  have hEq : u * qsub + i = k := Nat.add_sub_of_le hkLo
  refine ⟨i, hi, ?_, ?_⟩
  · rw [hEq]
    exact (div_le_iff₀ hD).mpr (Nat.floor_le (mul_nonneg ht0 hD.le))
  · rw [hEq]
    apply (lt_div_iff₀ hD).mpr
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t * D)

theorem alphaRho_scaled_stage_lt_of_bradyQ32StageCellCheck
    {s sHi u v qsub : ℕ} (hs : s ≤ sHi)
    (hCheck : bradyQ32StageCellCheck sHi u v qsub = true)
    (x y : ℝ)
    (hxLo : (u : ℝ) / 400 ≤ x) (hxHi : x < ((u : ℝ) + 1) / 400)
    (hyLo : (v : ℝ) / 400 ≤ y) (hyHi : y < ((v : ℝ) + 1) / 400) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y < 1 - certEps0 := by
  simp only [bradyQ32StageCellCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCheck
  rcases hCheck with ⟨⟨hq, hDiv, hu, hv⟩, hCheck⟩
  obtain ⟨ia, hia, hxa, hxb⟩ := exists_bradyQ32_subcell_coordinate hq hxLo hxHi
  obtain ⟨ib, hib, hya, hyb⟩ := exists_bradyQ32_subcell_coordinate hq hyLo hyHi
  exact alphaRho_scaled_stage_lt_of_bradyQ32StageSubcellCheck hs hq hDiv hu hv hia hib
    (hCheck ia (List.mem_range.mpr hia) ib (List.mem_range.mpr hib)) x y hxa hxb hya hyb

/-- Verify the recorded subdivisions of every active Phase-2 coarse cell at its exit stage. -/
def bradyQ32Phase2Check (subdivision : ℕ → ℕ → ℕ) : Bool :=
  (List.range 250).all fun i =>
    (List.range 400).all fun v =>
      let u := 150 + i
      let batch := gridTreeGet certStageGrid u v
      if batch = 0 then true
      else decide (batch ≤ 594) && bradyQ32StageCellCheck (batch - 1) u v (subdivision u v)

theorem alphaRho_phase2_lt_of_bradyQ32Phase2Check
    {subdivision : ℕ → ℕ → ℕ} (hCheck : bradyQ32Phase2Check subdivision = true)
    (s : ℕ) (_hs : s < 594) (u : ℕ) (hu : u < 400) (v : ℕ) (hv : v < 400)
    (hPhase : 150 ≤ u) (hStage : gridTreeGet certStageGrid u v = s + 1)
    (x y : ℝ)
    (hxLo : (u : ℝ) / 400 ≤ x) (hxHi : x < ((u : ℝ) + 1) / 400)
    (hyLo : (v : ℝ) / 400 ≤ y) (hyHi : y < ((v : ℝ) + 1) / 400) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y < 1 - certEps0 := by
  simp only [bradyQ32Phase2Check, List.all_eq_true] at hCheck
  have hCell := hCheck (u - 150) (List.mem_range.mpr (by omega)) v (List.mem_range.mpr hv)
  simp only [Nat.add_sub_of_le hPhase, hStage, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel,
    Bool.and_eq_true] at hCell
  exact alphaRho_scaled_stage_lt_of_bradyQ32StageCellCheck le_rfl hCell.2 x y hxLo hxHi hyLo hyHi

private def q32Subdivisions : List ℕ := [1, 2, 4, 8, 16, 32]

/-- Check every numerical batch of one stage. The indices are the stage and the subdivision size. -/
def bradyQ32Phase2StageCheck (cells : ℕ → ℕ → List (ℕ × ℕ)) (s : ℕ) : Bool :=
  q32Subdivisions.all fun qsub => bradyQ32StageCellBatchCheck s qsub (cells s qsub)

/-- Check coverage of the actual schedule in one Phase-2 row. -/
def bradyQ32Phase2IndexRowCheck (cells : ℕ → ℕ → List (ℕ × ℕ)) (u : ℕ) : Bool :=
  (List.range 400).all fun v =>
    let batch := gridTreeGet certStageGrid u v
    if batch = 0 then true else
      decide (batch ≤ 594) &&
        q32Subdivisions.any fun qsub => decide ((u, v) ∈ cells (batch - 1) qsub)

/-- Assemble independent numerical stage checks and schedule-coverage row checks. -/
theorem alphaRho_phase2_lt_of_bradyQ32Phase2BatchChecks
    {cells : ℕ → ℕ → List (ℕ × ℕ)}
    (hStages : ∀ s < 594, bradyQ32Phase2StageCheck cells s = true)
    (hRows : ∀ u < 400, 150 ≤ u → bradyQ32Phase2IndexRowCheck cells u = true)
    (s : ℕ) (hs : s < 594) (u : ℕ) (hu : u < 400) (v : ℕ) (hv : v < 400)
    (hPhase : 150 ≤ u) (hStage : gridTreeGet certStageGrid u v = s + 1)
    (x y : ℝ)
    (hxLo : (u : ℝ) / 400 ≤ x) (hxHi : x < ((u : ℝ) + 1) / 400)
    (hyLo : (v : ℝ) / 400 ≤ y) (hyHi : y < ((v : ℝ) + 1) / 400) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y < 1 - certEps0 := by
  have hRow := hRows u hu hPhase
  unfold bradyQ32Phase2IndexRowCheck at hRow
  have hCell := List.all_eq_true.mp hRow v (List.mem_range.mpr hv)
  simp only [hStage, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Bool.and_eq_true] at hCell
  obtain ⟨qsub, hq, hMember⟩ := List.any_eq_true.mp hCell.2
  have hNumerical := List.all_eq_true.mp (hStages s hs) qsub hq
  have hChecked := bradyQ32StageCellCheck_of_mem_batch hNumerical (of_decide_eq_true hMember)
  exact alphaRho_scaled_stage_lt_of_bradyQ32StageCellCheck le_rfl hChecked x y hxLo hxHi hyLo hyHi

/-- Group the actual active cells by stage and one of the six supported subdivision sizes. -/
def bradyQ32CanonicalBatches (choose : ℕ → ℕ → Fin 6) (s qsub : ℕ) : List (ℕ × ℕ) :=
  (List.range 250).flatMap fun i =>
    let u := 150 + i
    ((List.range 400).filter fun v =>
      decide (gridTreeGet certStageGrid u v = s + 1 ∧ q32Subdivisions.get (choose u v) = qsub)).map
      (fun v => (u, v))

/-- The canonical groups cover the full schedule by construction. Only the numeric checks remain. -/
theorem alphaRho_phase2_lt_of_bradyQ32CanonicalStageChecks
    {choose : ℕ → ℕ → Fin 6}
    (hStages : ∀ s < 594, bradyQ32Phase2StageCheck (bradyQ32CanonicalBatches choose) s = true)
    (s : ℕ) (hs : s < 594) (u : ℕ) (hu : u < 400) (v : ℕ) (hv : v < 400)
    (hPhase : 150 ≤ u) (hStage : gridTreeGet certStageGrid u v = s + 1)
    (x y : ℝ)
    (hxLo : (u : ℝ) / 400 ≤ x) (hxHi : x < ((u : ℝ) + 1) / 400)
    (hyLo : (v : ℝ) / 400 ≤ y) (hyHi : y < ((v : ℝ) + 1) / 400) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y < 1 - certEps0 := by
  let qsub := q32Subdivisions.get (choose u v)
  have hNumerical := List.all_eq_true.mp (hStages s hs) qsub (List.get_mem _ _)
  have hCell : (u, v) ∈ bradyQ32CanonicalBatches choose s qsub := by
    unfold bradyQ32CanonicalBatches
    apply List.mem_flatMap.mpr
    refine ⟨u - 150, List.mem_range.mpr (by omega), ?_⟩
    simp only [Nat.add_sub_of_le hPhase]
    apply List.mem_map.mpr
    exact ⟨v, List.mem_filter.mpr ⟨List.mem_range.mpr hv, decide_eq_true ⟨hStage, rfl⟩⟩, rfl⟩
  exact alphaRho_scaled_stage_lt_of_bradyQ32StageCellCheck le_rfl
    (bradyQ32StageCellCheck_of_mem_batch hNumerical hCell) x y hxLo hxHi hyLo hyHi

end NoThreeInLine.Continuum
