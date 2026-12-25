import NoThreeInLine.Continuum.PureBradyRadon
import NoThreeInLine.Continuum.PureBradyQ32Params

/-!
# Single-Pass Batched Q32 Brady Verifier (`BradyQ32Fast`)

Pure-kernel soundness bridge (**ZERO `sorry`, ZERO `native_decide`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`**) for a single-pass, memory-optimal Q32 Brady
stage verifier that eliminates the four redundant-work bottlenecks of `BradyQ32Certificate`:

1. Materializes the stage `400 × 400` grid into a flat `Array ℕ` **once per stage** (`160,000`
   tree lookups instead of `61,440,000 × qsub²`);
2. Pre-packs the `400` columns `mkPackedColData` for each of the 4 orientations **once per stage**
   (reused across all 32 slope bands `q = 0..31` and all subdivisions `qsub`);
3. Runs the 9-level forward Brady transform `bradyForwardPow2` **once per `(band, orientation)`**
   (shared across all `qsub`, `ia`, `ib`, and all cells of the stage);
4. Runs `sinoToWitTree` + `simdSqFast` + `bradyAdjointPow2` only **`qsub` times** per
   `(band, orientation)` (not `qsub²`), exploiting that `HP/HM` depend only on `ia` and
   `VP/VM` depend only on `ib`, streaming one band at a time so peak RAM stays `O(1)` bands!
-/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert PureBradyCore PureBradyRadon

private def fastRepLanesPow2 (val width : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n =>
    if n = 0 then 0
    else
      let half := n / 2
      let sHalf := fastRepLanesPow2 val width f half
      let evenSum := sHalf + (sHalf <<< (width * half))
      if n % 2 = 1 then (evenSum <<< width) + val else evenSum

private theorem fastRepLanesPow2_eq (val width : ℕ) :
    ∀ f n, n < 2 ^ f → fastRepLanesPow2 val width f n = repLanesGen val (2 ^ width) f n
  | 0, n, hn => by simp [fastRepLanesPow2, repLanesGen]
  | f + 1, n, hn => by
    unfold fastRepLanesPow2 repLanesGen
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hHalfLt : n / 2 < 2 ^ f := by
        rw [Nat.pow_succ] at hn; omega
      have hPow : powBin (2 ^ width) (f + 1) (n / 2) = (2 ^ width) ^ (n / 2) :=
        core_powBin_eq_pow _ (f + 1) (n / 2) (by omega)
      rw [fastRepLanesPow2_eq val width f (n / 2) hHalfLt, hPow]
      simp only [Nat.shiftLeft_eq, pow_mul]

private def fastPackStridePow2 (bitStep : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, base => f base
  | d + 1, base =>
    fastPackStridePow2 bitStep f d base +
      (fastPackStridePow2 bitStep f d (base + 2 ^ d) <<< (bitStep * 2 ^ d))

private theorem fastPackStridePow2_eq (bitStep : ℕ) (f : ℕ → ℕ) :
    ∀ d base, fastPackStridePow2 bitStep f d base = packStride (2 ^ bitStep) f d base
  | 0, base => rfl
  | d + 1, base => by
    simp only [fastPackStridePow2, packStride, fastPackStridePow2_eq,
      Nat.shiftLeft_eq, core_powBase2_eq, pow_mul]

private def fastMkPackedColData (M : ℕ) (rowVal : ℕ → ℕ) : PackedColData :=
  let gFn : ℕ → ℕ := fun v => if v < M then rowVal v else 0
  let e1mFn : ℕ → ℕ := fun v =>
    if v < M then
      let g := rowVal v
      let gm1 := if v > 0 then rowVal (v - 1) else 0
      if gm1 > g then gm1 - g else 0
    else 0
  let e1pFn : ℕ → ℕ := fun v =>
    if v < M then
      let g := rowVal v
      let gp1 := if v + 1 < M then rowVal (v + 1) else 0
      if gp1 > g then gp1 - g else 0
    else 0
  { pg := fastPackStridePow2 2048 gFn 9 0
    pe1m := fastPackStridePow2 2048 e1mFn 9 0
    pe1p := fastPackStridePow2 2048 e1pFn 9 0
    g0 := gFn 0
    gLast := gFn (M - 1) }

private theorem fastMkPackedColData_eq (M : ℕ) (rowVal : ℕ → ℕ) :
    fastMkPackedColData M rowVal = mkPackedColData ((2 ^ 64) ^ 32) M rowVal := by
  have hStr : (2 ^ 64 : ℕ) ^ 32 = 2 ^ 2048 := by rw [← pow_mul]
  rw [hStr]
  unfold fastMkPackedColData mkPackedColData
  simp only [fastPackStridePow2_eq]

private def fastPackKernelAux (width : ℕ) (w : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | rem + 1, d => w d + (fastPackKernelAux width w rem (d + 1) <<< width)

private theorem fastPackKernelAux_eq (width : ℕ) (w : ℕ → ℕ) :
    ∀ rem d pCur, fastPackKernelAux width w rem d * pCur = packKernelAux (2 ^ width) w rem d pCur
  | 0, _, _ => by simp [fastPackKernelAux, packKernelAux]
  | rem + 1, d, pCur => by
    simp only [fastPackKernelAux, packKernelAux, Nat.add_mul, Nat.shiftLeft_eq]
    rw [mul_assoc, mul_comm (2 ^ width) pCur, fastPackKernelAux_eq width w rem (d + 1) (pCur * 2 ^ width)]

private def fastPackKernel (w : ℕ → ℕ) (K_len : ℕ) : ℕ :=
  fastPackKernelAux 64 w K_len 0

private theorem fastPackKernel_eq (w : ℕ → ℕ) (K_len : ℕ) :
    fastPackKernel w K_len = packKernel (2 ^ 64) w K_len := by
  unfold fastPackKernel packKernel
  simpa only [mul_one] using fastPackKernelAux_eq 64 w K_len 0 1

private def fastBuildConvCol (q u : ℕ) (kMain kE1m kE1p kBot kTop : ℕ) (col : PackedColData) : ℕ :=
  if u < 400 then
    let raw := col.pg * kMain + col.pe1m * kE1m + col.pe1p * kE1p +
               col.g0 * kBot + ((col.gLast * kTop) <<< (2048 * 399))
    raw <<< (64 * (bOffQ32 q - (q * u + (q + 4))))
  else 0

private theorem fastBuildConvCol_eq (q u : ℕ) (hq : q < 32)
    (kMain kE1m kE1p kBot kTop : ℕ) (col : PackedColData) :
    fastBuildConvCol q u kMain kE1m kE1p kBot kTop col =
      buildConvCol (2 ^ 64) (((2 ^ 64) ^ 32) ^ 399) 400 32 q (bOffQ32 q) u
        kMain kE1m kE1p kBot kTop col := by
  unfold fastBuildConvCol buildConvCol
  by_cases hu : u < 400
  · simp only [hu, ↓reduceIte]
    have hOffLt : bOffQ32 q - (q * u + (q + 4)) < 2 ^ 16 := by
      unfold bOffQ32; omega
    have hPow1 : powBin (2 ^ 64) 16 (bOffQ32 q - (q * u + (q + 4))) =
        (2 ^ 64) ^ (bOffQ32 q - (q * u + (q + 4))) :=
      core_powBin_eq_pow _ 16 _ hOffLt
    have hStr : (((2 ^ 64 : ℕ) ^ 32) ^ 399) = 2 ^ (2048 * 399) := by
      rw [← pow_mul, ← pow_mul]
    rw [hPow1, hStr, Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_mul 2 64]
  · simp only [hu, ↓reduceIte]

private def fastSimdMax (M_hi M_low A B : ℕ) : ℕ :=
  let D := (A + M_hi) - B
  let S := Nat.land D M_hi
  let Mask := S - (S >>> 63)
  Nat.land A Mask + Nat.land B (M_low - Mask)

private theorem fastSimdMax_eq (M_hi M_low A B : ℕ) :
    fastSimdMax M_hi M_low A B = simdMax M_hi M_low (2 ^ 63) A B := by
  simp only [fastSimdMax, simdMax, Nat.shiftRight_eq_div_pow]

private def fastDblMax (M_hi M_low : ℕ) : ℕ → ℕ → ℕ
  | 0, X => X
  | d + 1, X =>
    let prev := fastDblMax M_hi M_low d X
    fastSimdMax M_hi M_low prev (prev >>> (64 * 2 ^ d))

private theorem fastDblMax_eq (M_hi M_low : ℕ) :
    ∀ d X, fastDblMax M_hi M_low d X = dblMax (2 ^ 64) M_hi M_low (2 ^ 63) d X
  | 0, _ => rfl
  | d + 1, X => by
    simp only [fastDblMax, dblMax, fastDblMax_eq, fastSimdMax_eq,
      Nat.shiftRight_eq_div_pow, core_powBase2_eq, pow_mul]

private def fastSlideMaxFast (M_hi M_low X lo span : ℕ) : ℕ :=
  let X0 := X >>> (64 * lo)
  if span ≤ 1 then X0
  else if span ≤ 2 then
    fastDblMax M_hi M_low 1 X0
  else if span ≤ 4 then
    let M := fastDblMax M_hi M_low 1 X0
    fastSimdMax M_hi M_low M (M >>> (64 * (span - 2)))
  else if span ≤ 8 then
    let M := fastDblMax M_hi M_low 2 X0
    fastSimdMax M_hi M_low M (M >>> (64 * (span - 4)))
  else if span ≤ 16 then
    let M := fastDblMax M_hi M_low 3 X0
    fastSimdMax M_hi M_low M (M >>> (64 * (span - 8)))
  else if span ≤ 32 then
    let M := fastDblMax M_hi M_low 4 X0
    fastSimdMax M_hi M_low M (M >>> (64 * (span - 16)))
  else if span ≤ 64 then
    let M := fastDblMax M_hi M_low 5 X0
    fastSimdMax M_hi M_low M (M >>> (64 * (span - 32)))
  else
    let M := fastDblMax M_hi M_low 6 X0
    fastSimdMax M_hi M_low M (M >>> (64 * (span - 64)))

private theorem fastSlideMaxFast_eq (M_hi M_low X lo span : ℕ)
    (hlo : lo < 2 ^ 16) (hspan : span ≤ 128) :
    fastSlideMaxFast M_hi M_low X lo span = slideMaxFast (2 ^ 64) M_hi M_low (2 ^ 63) X lo span := by
  unfold fastSlideMaxFast slideMaxFast
  have hX0 : X >>> (64 * lo) = X / powBin (2 ^ 64) 16 lo := by
    rw [Nat.shiftRight_eq_div_pow, core_powBin_eq_pow _ 16 lo hlo, pow_mul]
  rw [hX0]
  have hShift : ∀ k, k < 2 ^ 8 → ∀ M, M >>> (64 * k) = M / powBin (2 ^ 64) 8 k := fun k hk M => by
    rw [Nat.shiftRight_eq_div_pow, core_powBin_eq_pow _ 8 k hk, pow_mul]
  split_ifs with h1 h2 h4 h8 h16 h32 h64
  · rfl
  · exact fastDblMax_eq _ _ _ _
  · simp only [fastDblMax_eq, fastSimdMax_eq, hShift (span - 2) (by omega)]
  · simp only [fastDblMax_eq, fastSimdMax_eq, hShift (span - 4) (by omega)]
  · simp only [fastDblMax_eq, fastSimdMax_eq, hShift (span - 8) (by omega)]
  · simp only [fastDblMax_eq, fastSimdMax_eq, hShift (span - 16) (by omega)]
  · simp only [fastDblMax_eq, fastSimdMax_eq, hShift (span - 32) (by omega)]
  · simp only [fastDblMax_eq, fastSimdMax_eq, hShift (span - 64) (by omega)]

private def fastSimdCeilShift (M_round M_keep S X : ℕ) : ℕ :=
  Nat.land ((X + M_round) >>> S) M_keep

private theorem fastSimdCeilShift_eq (M_round M_keep S X : ℕ) :
    fastSimdCeilShift M_round M_keep S X = simdCeilShift M_round M_keep (2 ^ S) X := by
  simp only [fastSimdCeilShift, simdCeilShift, Nat.shiftRight_eq_div_pow]

private def fastSinoToWitTree (M_hi M_low M_round M_keep S : ℕ) (loFn spanFn : ℕ → ℕ) :
    ℕ → ℕ → BTree → BTree
  | 0, r, .leaf sino =>
    .leaf (fastSimdCeilShift M_round M_keep S (fastSlideMaxFast M_hi M_low sino (loFn r) (spanFn r)))
  | d + 1, base, .node sL sR =>
    .node (fastSinoToWitTree M_hi M_low M_round M_keep S loFn spanFn d base sL)
          (fastSinoToWitTree M_hi M_low M_round M_keep S loFn spanFn d (base + 2 ^ d) sR)
  | _, _, _ => .leaf 0

private theorem fastSinoToWitTree_eq (M_hi M_low M_round M_keep S : ℕ) (loFn spanFn : ℕ → ℕ) :
    ∀ d base t,
      (∀ r, base ≤ r → r < base + 2 ^ d → loFn r < 2 ^ 16 ∧ spanFn r ≤ 128) →
      fastSinoToWitTree M_hi M_low M_round M_keep S loFn spanFn d base t =
        sinoToWitTree (2 ^ 64) M_hi M_low (2 ^ 63) M_round M_keep (2 ^ S) loFn spanFn d base t
  | 0, r, .leaf sino, hB => by
    have h := hB r le_rfl (by omega)
    simp only [fastSinoToWitTree, sinoToWitTree, fastSimdCeilShift_eq, fastSlideMaxFast_eq _ _ _ _ _ h.1 h.2]
  | 0, _, .node _ _, _ => rfl
  | d + 1, _, .leaf _, _ => rfl
  | d + 1, base, .node sL sR, hB => by
    have hL : ∀ r, base ≤ r → r < base + 2 ^ d → loFn r < 2 ^ 16 ∧ spanFn r ≤ 128 :=
      fun r h1 h2 => hB r h1 (by rw [Nat.pow_succ]; omega)
    have hR : ∀ r, base + 2 ^ d ≤ r → r < base + 2 ^ d + 2 ^ d → loFn r < 2 ^ 16 ∧ spanFn r ≤ 128 :=
      fun r h1 h2 => hB r (by omega) (by rw [Nat.pow_succ]; omega)
    simp only [fastSinoToWitTree, sinoToWitTree,
      fastSinoToWitTree_eq _ _ _ _ _ _ _ d base sL hL,
      fastSinoToWitTree_eq _ _ _ _ _ _ _ d (base + 2 ^ d) sR hR]

/-- Zero-multiplication bit-sliced squarer for `K = 20`: replaces `* (2^20 - 1)` with `(a <<< 20) - a`,
    `X / 2^b` with `X >>> b`, and `2^b * ...` with `... <<< b`! -/
private def fastSimdSqAux (M_one X : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | rem + 1, bit, acc =>
    let masked := Nat.land (X >>> bit) M_one
    let rep := (masked <<< 20) - masked
    let term := (Nat.land X rep) <<< bit
    fastSimdSqAux M_one X rem (bit + 1) (acc + term)

private theorem fastSimdSqAux_eq (M_one X : ℕ) :
    ∀ rem bit acc,
      fastSimdSqAux M_one X rem bit acc = simdSqAux (2 ^ 20 - 1) M_one X rem (2 ^ bit) acc
  | 0, _, _ => rfl
  | rem + 1, bit, acc => by
    unfold fastSimdSqAux simdSqAux
    dsimp only
    have hRep : (Nat.land (X >>> bit) M_one <<< 20) - Nat.land (X >>> bit) M_one =
        Nat.land (X / 2 ^ bit) M_one * (2 ^ 20 - 1) := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_sub, Nat.mul_one]
    have hTerm : (Nat.land X ((Nat.land (X >>> bit) M_one <<< 20) - Nat.land (X >>> bit) M_one)) <<< bit =
        2 ^ bit * Nat.land X (Nat.land (X / 2 ^ bit) M_one * (2 ^ 20 - 1)) := by
      rw [hRep, Nat.shiftLeft_eq, mul_comm]
    rw [hTerm, fastSimdSqAux_eq M_one X rem (bit + 1), pow_succ 2 bit]

private def fastSimdSq20 (M_one X : ℕ) : ℕ :=
  fastSimdSqAux M_one X 20 0 0

private theorem fastSimdSq20_eq (M_one X : ℕ) :
    fastSimdSq20 M_one X = simdSqFast 20 (2 ^ 20 - 1) M_one X := by
  simpa only [fastSimdSq20, simdSqFast, pow_zero] using fastSimdSqAux_eq M_one X 20 0 0

private def fastBradyMergePow2 (width : ℕ) : ℕ → ℕ → BTree → BTree → BTree
  | 0, shift, .leaf l, .leaf r =>
    .node (.leaf (l + (r >>> (width * shift))))
      (.leaf (l + (r >>> (width * (shift + 1)))))
  | d + 1, shift, .node ll lr, .node rl rr =>
    .node (fastBradyMergePow2 width d shift ll rl)
      (fastBradyMergePow2 width d (shift + 2 ^ d) lr rr)
  | _, _, _, _ => .leaf 0

private theorem fastBradyMergePow2_eq (width d shift : ℕ) (l r : BTree) :
    fastBradyMergePow2 width d shift l r = mergeBrady (2 ^ width) d ((2 ^ width) ^ shift) l r := by
  induction d generalizing shift l r with
  | zero =>
    cases l <;> cases r <;>
      simp [fastBradyMergePow2, mergeBrady, Nat.shiftRight_eq_div_pow, pow_mul, pow_succ]
  | succ d ih =>
    cases l <;> cases r <;>
      simp [fastBradyMergePow2, mergeBrady, ih, core_powBase2_eq, pow_add]

private def fastBradyForwardPow2 (width : ℕ) : ℕ → BTree → BTree
  | 0, t => t
  | d + 1, .node l r => fastBradyMergePow2 width d 0 (fastBradyForwardPow2 width d l) (fastBradyForwardPow2 width d r)
  | _, t => t

private theorem fastBradyForwardPow2_eq (width d : ℕ) (t : BTree) :
    fastBradyForwardPow2 width d t = runBrady (2 ^ width) d t := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    cases t <;> simp [fastBradyForwardPow2, runBrady, ih, fastBradyMergePow2_eq]

private def fastBradySplitPow2 (width : ℕ) : ℕ → ℕ → BTree → BTree × BTree
  | 0, shift, .node (.leaf l) (.leaf r) =>
    (.leaf (l + r), .leaf ((l <<< (width * shift)) + (r <<< (width * (shift + 1)))))
  | d + 1, shift, .node l r =>
    let (ll, lr) := fastBradySplitPow2 width d shift l
    let (rl, rr) := fastBradySplitPow2 width d (shift + 2 ^ d) r
    (.node ll rl, .node lr rr)
  | _, _, _ => (.leaf 0, .leaf 0)

private theorem fastBradySplitPow2_eq (width d shift : ℕ) (t : BTree) :
    fastBradySplitPow2 width d shift t = splitAdjoint (2 ^ width) d ((2 ^ width) ^ shift) t := by
  induction d generalizing shift t with
  | zero =>
    cases t with
    | leaf _ => rfl
    | node l r =>
      cases l <;> cases r <;>
        simp [fastBradySplitPow2, splitAdjoint, Nat.shiftLeft_eq, pow_mul, pow_succ]
  | succ d ih =>
    cases t <;> simp [fastBradySplitPow2, splitAdjoint, ih, core_powBase2_eq, pow_add]

private def fastBradyAdjointPow2 (width : ℕ) : ℕ → BTree → BTree
  | 0, t => t
  | d + 1, t =>
    let (l, r) := fastBradySplitPow2 width d 0 t
    .node (fastBradyAdjointPow2 width d l) (fastBradyAdjointPow2 width d r)

private theorem fastBradyAdjointPow2_eq (width d : ℕ) (t : BTree) :
    fastBradyAdjointPow2 width d t = runAdjointBrady (2 ^ width) d t := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih => simp [fastBradyAdjointPow2, runAdjointBrady, fastBradySplitPow2_eq, ih]

private def fastQ32Lane (packed index : ℕ) : ℕ :=
  (packed >>> (64 * index)) % 2 ^ 64

private theorem fastQ32Lane_eq (packed index : ℕ) :
    fastQ32Lane packed index = PureGmpSimd.lane 64 packed index := by
  rw [fastQ32Lane, Nat.shiftRight_eq_div_pow, PureGmpSimd.lane]

private def fastQ32ScoreOk (score : ℕ) : Bool :=
  decide (3 * 1000000000 * score < 9869604401 * (511 * 32) * (400 * 10000) ^ 2 * 65536)

/-- Shared pre-packed `PackedColData` arrays for all 4 orientations of a grid (independent of `q`, `qsub`). -/
structure FastQ32PackedStage where
  hp : Array PackedColData
  hm : Array PackedColData
  vp : Array PackedColData
  vm : Array PackedColData

private def emptyPackedCol : PackedColData :=
  { pg := 0, pe1m := 0, pe1p := 0, g0 := 0, gLast := 0 }

instance : Inhabited PackedColData := ⟨emptyPackedCol⟩
instance : Inhabited BTree := ⟨.leaf 0⟩

/-- Build the flat `400 × 400` stage grid array once from `CanonicalPhase2Grid.stageCell s`. -/
def fastStageArray (s : ℕ) : Array ℕ :=
  Array.ofFn (n := 400 * 400) fun idx =>
    CanonicalPhase2Grid.stageCell s (idx.1 / 400) (idx.1 % 400)

private lemma array_ofFn_getElem! {α : Type*} [Inhabited α] {n : ℕ} (f : Fin n → α)
    {i : ℕ} (hi : i < n) : (Array.ofFn f)[i]! = f ⟨i, hi⟩ := by
  have hSz : i < (Array.ofFn f).size := by simp [hi]
  rw [getElem!_pos (Array.ofFn f) i hSz, Array.getElem_ofFn]

private theorem fastStageArray_get (s u v : ℕ) (hu : u < 400) (hv : v < 400) :
    (fastStageArray s)[u * 400 + v]! = CanonicalPhase2Grid.stageCell s u v := by
  unfold fastStageArray
  rw [array_ofFn_getElem! _ (by omega : u * 400 + v < 400 * 400)]
  have hDiv : (u * 400 + v) / 400 = u := by omega
  have hMod : (u * 400 + v) % 400 = v := by omega
  rw [hDiv, hMod]

private theorem fastStageArray_eq_gridTreeToArray (s : ℕ) (u v : ℕ) (hu : u < 400) (hv : v < 400) :
    (fastStageArray s)[u * 400 + v]! =
      (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s))[u * 400 + v]! := by
  rw [fastStageArray_get s u v hu hv, gridTreeToArray_get _ hu hv,
    CanonicalPhase2Grid.stageGrid_get s u v (by omega) (by omega)]

/-- Pre-pack all `400` columns for each of the 4 orientations ONCE per stage using 100% bit-shifts! -/
def fastPackStage (grid : Array ℕ) : FastQ32PackedStage :=
  { hp := Array.ofFn (n := 400) fun u => fastMkPackedColData 400 (fun v => grid[u.1 * 400 + v]!)
    hm := Array.ofFn (n := 400) fun u => fastMkPackedColData 400 (fun v => grid[u.1 * 400 + (399 - v)]!)
    vp := Array.ofFn (n := 400) fun u => fastMkPackedColData 400 (fun v => grid[v * 400 + u.1]!)
    vm := Array.ofFn (n := 400) fun u => fastMkPackedColData 400 (fun v => grid[(399 - v) * 400 + u.1]!) }

private theorem mkPackedColData_congr_fast {M stride : ℕ} {f g : ℕ → ℕ}
    (h : ∀ v < M, f v = g v) :
    mkPackedColData stride M f = mkPackedColData stride M g := by
  have hMain : (fun v => if v < M then f v else 0) =
      (fun v => if v < M then g v else 0) := by
    funext v; by_cases hv : v < M <;> simp [hv, h]
  have hPrev : (fun v => if v < M then
      if (if v > 0 then f (v - 1) else 0) > f v then
        (if v > 0 then f (v - 1) else 0) - f v else 0 else 0) =
      (fun v => if v < M then
        if (if v > 0 then g (v - 1) else 0) > g v then
          (if v > 0 then g (v - 1) else 0) - g v else 0 else 0) := by
    funext v
    by_cases hv : v < M
    · by_cases h0 : v > 0
      · simp only [hv, h0, ↓reduceIte, h v hv, h (v - 1) (by omega)]
      · simp only [hv, h0, ↓reduceIte, h v hv]
    · simp only [hv, ↓reduceIte]
  have hNext : (fun v => if v < M then
      if (if v + 1 < M then f (v + 1) else 0) > f v then
        (if v + 1 < M then f (v + 1) else 0) - f v else 0 else 0) =
      (fun v => if v < M then
        if (if v + 1 < M then g (v + 1) else 0) > g v then
          (if v + 1 < M then g (v + 1) else 0) - g v else 0 else 0) := by
    funext v
    by_cases hv : v < M
    · by_cases h1 : v + 1 < M
      · simp only [hv, h1, ↓reduceIte, h v hv, h (v + 1) h1]
      · simp only [hv, h1, ↓reduceIte, h v hv]
    · simp only [hv, ↓reduceIte]
  unfold mkPackedColData; dsimp only
  rw [hMain, hPrev, hNext, congrFun hMain 0, congrFun hMain (M - 1)]

/-- Build the 512-column `BTree` for band `q` from pre-packed `Array PackedColData` using bit-shifts. -/
def fastBandColumns (packed : Array PackedColData) (q : ℕ) : BTree :=
  let taps := 32 + q + 6
  let kMain := fastPackKernel (convKernelMain 32 q) taps
  let kE1m := fastPackKernel (convKernelE1m 32 q) taps
  let kE1p := fastPackKernel (convKernelE1p 32 q) taps
  let kBot := fastPackKernel (convKernelBot q) taps
  let kTop := fastPackKernel (convKernelTop 32 q) taps
  BTree.ofFn (fun u =>
    if u < 400 then
      fastBuildConvCol q u kMain kE1m kE1p kBot kTop packed[u]!
    else 0) 9 0

private theorem fastBandColumns_hasDepth (packed : Array PackedColData) (q : ℕ) :
    (fastBandColumns packed q).HasDepth 9 := by
  unfold fastBandColumns
  exact BTree.ofFn_hasDepth _ 9 0

/-- Given a precomputed forward sinogram `sino` for band `q`, compute the adjoint squared-witness `BTree`
    for fixed `(qsub, offset)` (`offset = ia` for `HP/HM`, `offset = ib` for `VP/VM`) using 100% bit-shifts! -/
def fastAdjointFromSino (sino : BTree) (qsub offset q : ℕ) : BTree :=
  let lanes := nbQ32 q
  let S := shiftQ32 q
  let mHi := fastRepLanesPow2 (2 ^ 63) 64 16 lanes
  let mLow := fastRepLanesPow2 (2 ^ 63 - 1) 64 16 lanes
  let mRound := fastRepLanesPow2 (2 ^ S - 1) 64 16 lanes
  let mKeep := fastRepLanesPow2 (2 ^ (64 - S) - 1) 64 16 lanes
  let mOne := fastRepLanesPow2 1 64 16 lanes
  let wit := fastSinoToWitTree mHi mLow mRound mKeep S
    (adjLo 32 qsub offset q) (adjSpan 32 qsub offset q) 9 0 sino
  fastBradyAdjointPow2 64 9 (wit.map (fastSimdSq20 mOne))

/-- Compute the band-`q` contribution for a single `(qsub, cells)` batch using precomputed forward
    sinograms `sinoHP, sinoHM, sinoVP, sinoVM` — running only `qsub` adjoint transforms per orientation!
    Output order matches `cells.flatMap (fun (u, v) => (List.range qsub).flatMap (fun ia => (List.range qsub).map (fun ib => ...)))`. -/
def fastBandBatchScores (sinoHP sinoHM sinoVP sinoVM : BTree) (q qsub : ℕ)
    (cells : List (ℕ × ℕ)) : List ℕ :=
  if cells.isEmpty then []
  else
    let adjHP := Array.ofFn (n := qsub) fun i => fastAdjointFromSino sinoHP qsub i.1 q
    let adjHM := Array.ofFn (n := qsub) fun i => fastAdjointFromSino sinoHM qsub i.1 q
    let adjVP := Array.ofFn (n := qsub) fun i => fastAdjointFromSino sinoVP qsub i.1 q
    let adjVM := Array.ofFn (n := qsub) fun i => fastAdjointFromSino sinoVM qsub i.1 q
    let step := 32 / qsub
    let boff := bOffQ32 q
    let m := mulQ32 q
    cells.flatMap fun (u, v) =>
      (List.range qsub).flatMap fun ia =>
        let colHP := adjHP[ia]!.get 9 u
        let colHM := adjHM[ia]!.get 9 u
        let baseHP := boff - q * u - (32 + 5)
        let baseVP := u * 32 + ia * step + boff - q * v - (32 + 5)
        let baseVM := (399 - u) * 32 + (qsub - 1 - ia) * step + boff - q * v - (32 + 5)
        (List.range qsub).map fun ib =>
          let hp := fastQ32Lane colHP (v * 32 + ib * step + baseHP)
          let hm := fastQ32Lane colHM ((399 - v) * 32 + (qsub - 1 - ib) * step + baseHP)
          let vp := fastQ32Lane (adjVP[ib]!.get 9 v) baseVP
          let vm := fastQ32Lane (adjVM[ib]!.get 9 v) baseVM
          m * (hp + hm + vp + vm)

/-- Direct single-query band-`q` score from packed stage (exact algebraic normal form for proofs). -/
def fastSingleQueryBand (packed : FastQ32PackedStage) (qsub u v ia ib q : ℕ) : ℕ :=
  let sinoHP := fastBradyForwardPow2 64 9 (fastBandColumns packed.hp q)
  let sinoHM := fastBradyForwardPow2 64 9 (fastBandColumns packed.hm q)
  let sinoVP := fastBradyForwardPow2 64 9 (fastBandColumns packed.vp q)
  let sinoVM := fastBradyForwardPow2 64 9 (fastBandColumns packed.vm q)
  let step := 32 / qsub
  let boff := bOffQ32 q
  let hp := fastQ32Lane ((fastAdjointFromSino sinoHP qsub ia q).get 9 u)
    (v * 32 + ib * step + boff - q * u - (32 + 5))
  let hm := fastQ32Lane ((fastAdjointFromSino sinoHM qsub ia q).get 9 u)
    ((399 - v) * 32 + (qsub - 1 - ib) * step + boff - q * u - (32 + 5))
  let vp := fastQ32Lane ((fastAdjointFromSino sinoVP qsub ib q).get 9 v)
    (u * 32 + ia * step + boff - q * v - (32 + 5))
  let vm := fastQ32Lane ((fastAdjointFromSino sinoVM qsub ib q).get 9 v)
    ((399 - u) * 32 + (qsub - 1 - ia) * step + boff - q * v - (32 + 5))
  mulQ32 q * (hp + hm + vp + vm)

/-- Flatten all `(qsub, u, v, ia, ib)` queries of a stage's `(qsub, cells)` batches in exact canonical order. -/
def fastStageQueries (batches : List (ℕ × List (ℕ × ℕ))) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  batches.flatMap fun (qsub, cells) =>
    if cells.isEmpty then []
    else
      cells.flatMap fun (u, v) =>
        (List.range qsub).flatMap fun ia =>
          (List.range qsub).map fun ib => (qsub, u, v, ia, ib)

/-- Compute band-`q` scores across ALL `(qsub, cells)` batches of a stage sharing the 4 forward sinograms! -/
def fastStageBandScores (packed : FastQ32PackedStage) (batches : List (ℕ × List (ℕ × ℕ))) (q : ℕ) : List ℕ :=
  let sinoHP := fastBradyForwardPow2 64 9 (fastBandColumns packed.hp q)
  let sinoHM := fastBradyForwardPow2 64 9 (fastBandColumns packed.hm q)
  let sinoVP := fastBradyForwardPow2 64 9 (fastBandColumns packed.vp q)
  let sinoVM := fastBradyForwardPow2 64 9 (fastBandColumns packed.vm q)
  batches.flatMap fun (qsub, cells) =>
    fastBandBatchScores sinoHP sinoHM sinoVP sinoVM q qsub cells

/-- Stream all 32 slope bands one at a time, accumulating total scores via `List.zipWith (· + ·)`. -/
def fastStageTotalScores (packed : FastQ32PackedStage) (batches : List (ℕ × List (ℕ × ℕ))) : List ℕ :=
  let init := (fastStageQueries batches).map (fun _ => 0)
  (List.range 32).foldl (fun acc q => List.zipWith (· + ·) acc (fastStageBandScores packed batches q)) init

/-- **SINGLE-PASS BATCHED Q32 STAGE VERIFIER (`bradyQ32FastStageCheck`)**:
    Verifies all `(qsub, cells)` batches of stage `s` in ONE forward-Brady pass per `(band, orientation)`
    and `qsub` adjoint passes per `(band, orientation, qsub)`! -/
def bradyQ32FastStageCheck (s : ℕ) (batches : List (ℕ × List (ℕ × ℕ))) : Bool :=
  (batches.all fun (qsub, cells) =>
    cells.isEmpty || (decide (0 < qsub ∧ qsub ∣ 32) &&
      cells.all fun (u, v) => decide (u < 400 ∧ v < 400))) &&
  (fastStageTotalScores (fastPackStage (fastStageArray s)) batches).all fastQ32ScoreOk

/-! ### Exact Pure-Kernel Soundness Proof (Zero `sorry`, Zero `native_decide`) -/

private lemma fastBandBatchScores_eq_map (sinoHP sinoHM sinoVP sinoVM : BTree) (q qsub : ℕ)
    (cells : List (ℕ × ℕ)) (hMeta : cells.isEmpty = true ∨ (0 < qsub ∧ ∀ p ∈ cells, p.1 < 400 ∧ p.2 < 400))
    (f : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ)
    (hf : ∀ u v ia ib, u < 400 → v < 400 → ia < qsub → ib < qsub →
      f (qsub, u, v, ia, ib) =
        let step := 32 / qsub
        let boff := bOffQ32 q
        mulQ32 q *
          (fastQ32Lane ((fastAdjointFromSino sinoHP qsub ia q).get 9 u) (v * 32 + ib * step + boff - q * u - (32 + 5)) +
           fastQ32Lane ((fastAdjointFromSino sinoHM qsub ia q).get 9 u) ((399 - v) * 32 + (qsub - 1 - ib) * step + boff - q * u - (32 + 5)) +
           fastQ32Lane ((fastAdjointFromSino sinoVP qsub ib q).get 9 v) (u * 32 + ia * step + boff - q * v - (32 + 5)) +
           fastQ32Lane ((fastAdjointFromSino sinoVM qsub ib q).get 9 v) ((399 - u) * 32 + (qsub - 1 - ia) * step + boff - q * v - (32 + 5))))
    (hq : q < 32) :
    fastBandBatchScores sinoHP sinoHM sinoVP sinoVM q qsub cells =
      (if cells.isEmpty then [] else
        cells.flatMap fun (u, v) =>
          (List.range qsub).flatMap fun ia =>
            (List.range qsub).map fun ib => (qsub, u, v, ia, ib)).map f := by
  unfold fastBandBatchScores
  by_cases hEmp : cells.isEmpty
  · simp [hEmp]
  · simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
    have hM := hMeta.resolve_left (by simp [hEmp])
    rw [List.map_flatMap]
    refine List.flatMap_congr fun p hp => ?_
    rcases p with ⟨u, v⟩
    have huv := hM.2 (u, v) hp
    dsimp only at huv
    rw [List.map_flatMap]
    refine List.flatMap_congr fun ia hia => ?_
    have hiaLt : ia < qsub := List.mem_range.mp hia
    rw [List.map_map]
    refine List.map_congr_left fun ib hib => ?_
    have hibLt : ib < qsub := List.mem_range.mp hib
    dsimp only [Function.comp_apply]
    rw [hf u v ia ib huv.1 huv.2 hiaLt hibLt]
    have hGet : ∀ (t : BTree) (i : ℕ) (hi : i < qsub),
        (Array.ofFn (n := qsub) fun k => fastAdjointFromSino t qsub k.1 q)[i]! =
          fastAdjointFromSino t qsub i q := fun t i hi =>
      array_ofFn_getElem! _ hi
    rw [hGet sinoHP ia hiaLt, hGet sinoHM ia hiaLt, hGet sinoVP ib hibLt, hGet sinoVM ib hibLt]
    -- Reassociate `(v * 32 + ib * step) + (boff - q * u - 37) = v * 32 + ib * step + boff - q * u - 37`:
    have hBoffGe : 400 * q + 37 ≤ bOffQ32 q := by have := (bOffQ32_bounds hq).1; omega
    have hqu : q * u ≤ 400 * q := by rw [Nat.mul_comm 400 q]; exact Nat.mul_le_mul_left q huv.1.le
    have hSub1 : v * 32 + ib * (32 / qsub) + (bOffQ32 q - q * u - (32 + 5)) =
        v * 32 + ib * (32 / qsub) + bOffQ32 q - q * u - (32 + 5) := by omega
    have hSub2 : (399 - v) * 32 + (qsub - 1 - ib) * (32 / qsub) + (bOffQ32 q - q * u - (32 + 5)) =
        (399 - v) * 32 + (qsub - 1 - ib) * (32 / qsub) + bOffQ32 q - q * u - (32 + 5) := by omega
    rw [hSub1, hSub2]

private lemma fastStageBandScores_eq_map (packed : FastQ32PackedStage)
    (batches : List (ℕ × List (ℕ × ℕ)))
    (hMeta : ∀ bc ∈ batches, bc.2.isEmpty = true ∨ (0 < bc.1 ∧ ∀ p ∈ bc.2, p.1 < 400 ∧ p.2 < 400))
    {q : ℕ} (hq : q < 32) :
    fastStageBandScores packed batches q =
      (fastStageQueries batches).map (fun t => fastSingleQueryBand packed t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 q) := by
  unfold fastStageBandScores fastStageQueries
  rw [List.map_flatMap]
  refine List.flatMap_congr fun bc hbc => ?_
  exact fastBandBatchScores_eq_map _ _ _ _ q bc.1 bc.2 (hMeta bc hbc) _
    (fun u v ia ib _ _ _ _ => rfl) hq

private lemma foldl_zipWith_add_map {α : Type*} (xs : List α) (g : ℕ → α → ℕ) :
    ∀ (qs : List ℕ) (acc : α → ℕ),
      qs.foldl (fun a q => List.zipWith (· + ·) a (xs.map (g q))) (xs.map acc) =
        xs.map (fun x => acc x + (qs.map (fun q => g q x)).sum)
  | [], acc => by simp
  | q :: qs, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hZip : List.zipWith (· + ·) (xs.map acc) (xs.map (g q)) =
        xs.map (fun x => acc x + g q x) := by
      induction xs with
      | nil => rfl
      | cons a l ih => simp [ih]
    rw [hZip, foldl_zipWith_add_map xs g qs (fun x => acc x + g q x)]
    refine List.map_congr_left fun x _ => by omega

private lemma list_sum_range_eq_finset_fast (f : ℕ → ℕ) : ∀ n : ℕ,
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by simp [List.range_succ, Finset.sum_range_succ, list_sum_range_eq_finset_fast f n]

private lemma fastPackStage_hp_get (grid : Array ℕ) {u : ℕ} (hu : u < 400) :
    (fastPackStage grid).hp[u]! =
      mkPackedColData ((2 ^ 64) ^ 32) 400 (fun v => grid[u * 400 + v]!) := by
  unfold fastPackStage; dsimp only
  rw [array_ofFn_getElem! _ hu, fastMkPackedColData_eq]

private lemma fastPackStage_hm_get (grid : Array ℕ) {u : ℕ} (hu : u < 400) :
    (fastPackStage grid).hm[u]! =
      mkPackedColData ((2 ^ 64) ^ 32) 400 (fun v => grid[u * 400 + (399 - v)]!) := by
  unfold fastPackStage; dsimp only
  rw [array_ofFn_getElem! _ hu, fastMkPackedColData_eq]

private lemma fastPackStage_vp_get (grid : Array ℕ) {u : ℕ} (hu : u < 400) :
    (fastPackStage grid).vp[u]! =
      mkPackedColData ((2 ^ 64) ^ 32) 400 (fun v => grid[v * 400 + u]!) := by
  unfold fastPackStage; dsimp only
  rw [array_ofFn_getElem! _ hu, fastMkPackedColData_eq]

private lemma fastPackStage_vm_get (grid : Array ℕ) {u : ℕ} (hu : u < 400) :
    (fastPackStage grid).vm[u]! =
      mkPackedColData ((2 ^ 64) ^ 32) 400 (fun v => grid[(399 - v) * 400 + u]!) := by
  unfold fastPackStage; dsimp only
  rw [array_ofFn_getElem! _ hu, fastMkPackedColData_eq]

private theorem fastBandColumns_sound_hp (s q : ℕ) (hq : q < 32) :
    (∀ u < 400, (fastBandColumns (fastPackStage (fastStageArray s)).hp q).get 9 u =
      buildConvCol (2 ^ 64) (((2 ^ 64) ^ 32) ^ 399) 400 32 q (bOffQ32 q) u
        (packKernel (2 ^ 64) (convKernelMain 32 q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelE1m 32 q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelE1p 32 q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelBot q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelTop 32 q) (32 + q + 6))
        (mkPackedColData ((2 ^ 64) ^ 32) 400 fun v => (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s))[u * 400 + v]!)) ∧
    (∀ u, 400 ≤ u → u < 512 → (fastBandColumns (fastPackStage (fastStageArray s)).hp q).get 9 u = 0) := by
  constructor
  · intro u hu
    unfold fastBandColumns
    rw [BTree.get_ofFn _ 9 0 u (by omega), Nat.zero_add, if_pos hu,
      fastBuildConvCol_eq q u hq, fastPackKernel_eq, fastPackKernel_eq, fastPackKernel_eq,
      fastPackKernel_eq, fastPackKernel_eq, fastPackStage_hp_get _ hu,
      mkPackedColData_congr_fast (g := fun v => (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s))[u * 400 + v]!)
        fun v hv => fastStageArray_eq_gridTreeToArray s u v hu hv]
  · intro u hu hu512
    unfold fastBandColumns
    rw [BTree.get_ofFn _ 9 0 u hu512, Nat.zero_add, if_neg (by omega)]

private theorem fastBandColumns_sound_hm (s q : ℕ) (hq : q < 32) :
    (∀ u < 400, (fastBandColumns (fastPackStage (fastStageArray s)).hm q).get 9 u =
      buildConvCol (2 ^ 64) (((2 ^ 64) ^ 32) ^ 399) 400 32 q (bOffQ32 q) u
        (packKernel (2 ^ 64) (convKernelMain 32 q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelE1m 32 q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelE1p 32 q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelBot q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelTop 32 q) (32 + q + 6))
        (mkPackedColData ((2 ^ 64) ^ 32) 400 fun v => (mirrorYGrid 400 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)))[u * 400 + v]!)) ∧
    (∀ u, 400 ≤ u → u < 512 → (fastBandColumns (fastPackStage (fastStageArray s)).hm q).get 9 u = 0) := by
  constructor
  · intro u hu
    unfold fastBandColumns
    rw [BTree.get_ofFn _ 9 0 u (by omega), Nat.zero_add, if_pos hu,
      fastBuildConvCol_eq q u hq, fastPackKernel_eq, fastPackKernel_eq, fastPackKernel_eq,
      fastPackKernel_eq, fastPackKernel_eq, fastPackStage_hm_get _ hu,
      mkPackedColData_congr_fast (g := fun v => (mirrorYGrid 400 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)))[u * 400 + v]!)
        fun v hv => by
          rw [mirrorYGrid_get (by decide) _ hu hv]
          exact fastStageArray_eq_gridTreeToArray s u (399 - v) hu (by omega)]
  · intro u hu hu512
    unfold fastBandColumns
    rw [BTree.get_ofFn _ 9 0 u hu512, Nat.zero_add, if_neg (by omega)]

private theorem fastBandColumns_sound_vp (s q : ℕ) (hq : q < 32) :
    (∀ u < 400, (fastBandColumns (fastPackStage (fastStageArray s)).vp q).get 9 u =
      buildConvCol (2 ^ 64) (((2 ^ 64) ^ 32) ^ 399) 400 32 q (bOffQ32 q) u
        (packKernel (2 ^ 64) (convKernelMain 32 q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelE1m 32 q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelE1p 32 q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelBot q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelTop 32 q) (32 + q + 6))
        (mkPackedColData ((2 ^ 64) ^ 32) 400 fun v => (gridTreeToArray 400 (CanonicalPhase2Grid.stageGridT s))[u * 400 + v]!)) ∧
    (∀ u, 400 ≤ u → u < 512 → (fastBandColumns (fastPackStage (fastStageArray s)).vp q).get 9 u = 0) := by
  constructor
  · intro u hu
    unfold fastBandColumns
    rw [BTree.get_ofFn _ 9 0 u (by omega), Nat.zero_add, if_pos hu,
      fastBuildConvCol_eq q u hq, fastPackKernel_eq, fastPackKernel_eq, fastPackKernel_eq,
      fastPackKernel_eq, fastPackKernel_eq, fastPackStage_vp_get _ hu,
      mkPackedColData_congr_fast (g := fun v => (gridTreeToArray 400 (CanonicalPhase2Grid.stageGridT s))[u * 400 + v]!)
        fun v hv => by
          rw [fastStageArray_get s v u hv hu, gridTreeToArray_get _ hu hv,
            CanonicalPhase2Grid.stageGridT_get s u v (by omega) (by omega)]]
  · intro u hu hu512
    unfold fastBandColumns
    rw [BTree.get_ofFn _ 9 0 u hu512, Nat.zero_add, if_neg (by omega)]

private theorem fastBandColumns_sound_vm (s q : ℕ) (hq : q < 32) :
    (∀ u < 400, (fastBandColumns (fastPackStage (fastStageArray s)).vm q).get 9 u =
      buildConvCol (2 ^ 64) (((2 ^ 64) ^ 32) ^ 399) 400 32 q (bOffQ32 q) u
        (packKernel (2 ^ 64) (convKernelMain 32 q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelE1m 32 q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelE1p 32 q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelBot q) (32 + q + 6))
        (packKernel (2 ^ 64) (convKernelTop 32 q) (32 + q + 6))
        (mkPackedColData ((2 ^ 64) ^ 32) 400 fun v => (mirrorYGrid 400 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGridT s)))[u * 400 + v]!)) ∧
    (∀ u, 400 ≤ u → u < 512 → (fastBandColumns (fastPackStage (fastStageArray s)).vm q).get 9 u = 0) := by
  constructor
  · intro u hu
    unfold fastBandColumns
    rw [BTree.get_ofFn _ 9 0 u (by omega), Nat.zero_add, if_pos hu,
      fastBuildConvCol_eq q u hq, fastPackKernel_eq, fastPackKernel_eq, fastPackKernel_eq,
      fastPackKernel_eq, fastPackKernel_eq, fastPackStage_vm_get _ hu,
      mkPackedColData_congr_fast (g := fun v => (mirrorYGrid 400 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGridT s)))[u * 400 + v]!)
        fun v hv => by
          rw [mirrorYGrid_get (by decide) _ hu hv, fastStageArray_get s (399 - v) u (by omega) hu,
            gridTreeToArray_get _ hu (by omega : 399 - v < 400),
            CanonicalPhase2Grid.stageGridT_get s u (399 - v) (by omega) (by omega)]]
  · intro u hu hu512
    unfold fastBandColumns
    rw [BTree.get_ofFn _ 9 0 u hu512, Nat.zero_add, if_neg (by omega)]

private theorem fastStage_grid_cap (s u : ℕ) (hu : u < 400) (v : ℕ) (hv : v < 400) :
    (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s))[u * 400 + v]! ≤ 42731 := by
  rw [gridTreeToArray_get _ hu hv, CanonicalPhase2Grid.stageGrid_get s _ _ (by omega) (by omega)]
  unfold CanonicalPhase2Grid.stageCell
  rw [if_pos ⟨hu, hv⟩]
  by_cases hEarly : u < 150
  · rw [if_pos hEarly]; decide
  · rw [if_neg hEarly]; dsimp only
    split
    · simpa only [certValArray, gridTreeToArray_get _ hu hv] using certValArray_maxCell_pure u hu v hv
    · exact Nat.zero_le _

private theorem exists_fast_subcell_coord {u qsub : ℕ} {t : ℝ} (hq : 0 < qsub)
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
    simpa only [D, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using mul_le_mul_of_nonneg_right hlo' hqR.le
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
  · rw [hEq]; exact (div_le_iff₀ hD).mpr (Nat.floor_le (mul_nonneg ht0 hD.le))
  · rw [hEq]; apply (lt_div_iff₀ hD).mpr
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t * D)

private lemma fastStageTotalScores_eq_map (packed : FastQ32PackedStage)
    (batches : List (ℕ × List (ℕ × ℕ)))
    (hMeta : ∀ bc ∈ batches, bc.2.isEmpty = true ∨ (0 < bc.1 ∧ ∀ p ∈ bc.2, p.1 < 400 ∧ p.2 < 400)) :
    fastStageTotalScores packed batches =
      (fastStageQueries batches).map (fun t =>
        ((List.range 32).map (fun q => fastSingleQueryBand packed t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 q)).sum) := by
  unfold fastStageTotalScores
  have hStep : ∀ qs : List ℕ, (∀ q ∈ qs, q < 32) → ∀ acc : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ,
      qs.foldl (fun a q => List.zipWith (· + ·) a (fastStageBandScores packed batches q))
        ((fastStageQueries batches).map acc) =
      (fastStageQueries batches).map (fun t => acc t + (qs.map (fun q =>
        fastSingleQueryBand packed t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 q)).sum) := by
    intro qs
    induction qs with
    | nil => intro _ acc; simp
    | cons q qs ih =>
      intro hqs acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hqLt : q < 32 := hqs q (List.mem_cons_self ..)
      rw [fastStageBandScores_eq_map packed batches hMeta hqLt]
      have hZip : List.zipWith (· + ·) ((fastStageQueries batches).map acc)
          ((fastStageQueries batches).map (fun t => fastSingleQueryBand packed t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 q)) =
          (fastStageQueries batches).map (fun t => acc t + fastSingleQueryBand packed t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 q) := by
        generalize fastStageQueries batches = xs
        induction xs with
        | nil => rfl
        | cons a l ihL => simp [ihL]
      rw [hZip, ih (fun q' hq' => hqs q' (List.mem_cons_of_mem q hq'))]
      refine List.map_congr_left fun t _ => by omega
  have h32 := hStep (List.range 32) (fun q hq => List.mem_range.mp hq) (fun _ => 0)
  dsimp only at h32 ⊢
  rw [h32]
  refine List.map_congr_left fun _ _ => Nat.zero_add _

private lemma fastAdjointFromSino_eq (col : BTree) (qsub offset q : ℕ)
    (hqPos : 0 < qsub) (hoff : offset < qsub) (hq : q < 32) :
    fastAdjointFromSino (fastBradyForwardPow2 64 9 col) qsub offset q =
      runAdjointBrady (2 ^ 64) 9
        ((sinoToWitTree (2 ^ 64) (PureGmpSimd.simdMaskHi 64 (nbQ32 q)) (simdMaskLow 64 (nbQ32 q)) (2 ^ 63)
          (simdMaskRound 64 (shiftQ32 q) (nbQ32 q)) (simdMaskKeep 64 (shiftQ32 q) (nbQ32 q))
          (2 ^ shiftQ32 q) (adjLo 32 qsub offset q) (adjSpan 32 qsub offset q) 9 0
          (runBrady (2 ^ 64) 9 col)).map
          (simdSqFast 20 (2 ^ 20 - 1) (PureGmpSimd.simdMaskOne 64 (nbQ32 q)))) := by
  unfold fastAdjointFromSino
  dsimp only
  have hLanesLt : nbQ32 q < 2 ^ 16 := (nbQ32_bounds hq).2
  have hMapEq : ∀ t : BTree,
      t.map (fastSimdSq20 (fastRepLanesPow2 1 64 16 (nbQ32 q))) =
      t.map (simdSqFast 20 (2 ^ 20 - 1) (PureGmpSimd.simdMaskOne 64 (nbQ32 q))) := fun t =>
    congrArg (fun f => t.map f) (funext fun x => by
      rw [fastSimdSq20_eq, fastRepLanesPow2_eq 1 64 16 (nbQ32 q) hLanesLt,
        repLanesGen_eq_simdMaskOne 64 _ hLanesLt])
  rw [fastBradyForwardPow2_eq, fastBradyAdjointPow2_eq, hMapEq,
    fastSinoToWitTree_eq _ _ _ _ _ _ _ 9 0 _ (fun r _ hr => by
      refine ⟨?_, (adjSpanQ32_le_69 hqPos hoff hq (by omega : r < 512)).trans (by decide)⟩
      unfold adjLo; omega),
    fastRepLanesPow2_eq _ _ _ _ hLanesLt,
    fastRepLanesPow2_eq _ _ _ _ hLanesLt,
    fastRepLanesPow2_eq _ _ _ _ hLanesLt,
    fastRepLanesPow2_eq _ _ _ _ hLanesLt,
    repLanesGen_eq_simdMaskHi 64 _ hLanesLt,
    repLanesGen_eq_simdMaskLow 64 _ hLanesLt,
    repLanesGen_eq_simdMaskKeep 64 _ _ hLanesLt,
    repLanesGen_eq_simdMaskRound 64 _ _ hLanesLt]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- **EXACT PURE-KERNEL SOUNDNESS OF `bradyQ32FastStageCheck`**:
    If `bradyQ32FastStageCheck sHi batches = true` and `(u, v) ∈ cells` for some `(qsub, cells) ∈ batches`,
    then for EVERY `s ≤ sHi` and EVERY `(x, y)` in coarse cell `[u/400, (u+1)/400) × [v/400, (v+1)/400)`,
    `alphaRho (rhoTildeStageActual s) x y < 1 - certEps0`! -/
theorem alphaRho_scaled_stage_lt_of_bradyQ32FastStageCheck
    {s sHi qsub u v : ℕ} {cells : List (ℕ × ℕ)} {batches : List (ℕ × List (ℕ × ℕ))}
    (hs : s ≤ sHi)
    (hCheck : bradyQ32FastStageCheck sHi batches = true)
    (hBatch : (qsub, cells) ∈ batches) (hMem : (u, v) ∈ cells)
    (x y : ℝ)
    (hxLo : (u : ℝ) / 400 ≤ x) (hxHi : x < ((u : ℝ) + 1) / 400)
    (hyLo : (v : ℝ) / 400 ≤ y) (hyHi : y < ((v : ℝ) + 1) / 400) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y < 1 - certEps0 := by
  unfold bradyQ32FastStageCheck at hCheck
  rcases Bool.and_eq_true _ _ |>.mp hCheck with ⟨hValid, hCheck⟩
  have hMetaAll : ∀ bc ∈ batches, bc.2.isEmpty = true ∨ (0 < bc.1 ∧ ∀ p ∈ bc.2, p.1 < 400 ∧ p.2 < 400) := by
    intro bc hbc
    have h := List.all_eq_true.mp hValid bc hbc
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    rcases h with hEmp | ⟨⟨hq0, _⟩, hC⟩
    · exact Or.inl hEmp
    · exact Or.inr ⟨hq0, fun p hp => hC p hp⟩
  have hBatchValid := List.all_eq_true.mp hValid (qsub, cells) hBatch
  have hCellsNotEmpty : cells.isEmpty = false := by
    cases cells with
    | nil => simp at hMem
    | cons _ _ => rfl
  simp only [hCellsNotEmpty, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hBatchValid
  rcases hBatchValid with ⟨⟨hqPos, hqDiv⟩, hCoords⟩
  rcases hCoords (u, v) hMem with ⟨hu, hv⟩
  obtain ⟨ia, hia, hxLo', hxHi'⟩ := exists_fast_subcell_coord hqPos hxLo hxHi
  obtain ⟨ib, hib, hyLo', hyHi'⟩ := exists_fast_subcell_coord hqPos hyLo hyHi
  -- Show `(qsub, u, v, ia, ib) ∈ fastStageQueries batches`!
  have hQMem : (qsub, u, v, ia, ib) ∈ fastStageQueries batches := by
    unfold fastStageQueries
    refine List.mem_flatMap.mpr ⟨(qsub, cells), hBatch, ?_⟩
    simp only [hCellsNotEmpty, Bool.false_eq_true, ↓reduceIte]
    refine List.mem_flatMap.mpr ⟨(u, v), hMem, ?_⟩
    refine List.mem_flatMap.mpr ⟨ia, List.mem_range.mpr hia, ?_⟩
    exact List.mem_map.mpr ⟨ib, List.mem_range.mpr hib, rfl⟩
  -- Express `fastStageTotalScores` as `map (fun t => ∑ q < 32, fastSingleQueryBand ... t q)`:
  rw [fastStageTotalScores_eq_map _ batches hMetaAll] at hCheck
  have hOk := List.all_eq_true.mp hCheck _ (List.mem_map_of_mem hQMem)
  simp only [fastQ32ScoreOk, decide_eq_true_eq, list_sum_range_eq_finset_fast] at hOk
  refine alphaRho_scaled_stage_lt_one_sub_certEps0_of_checkpoint hs ?_
  refine alphaRho_lt_one_of_pow2Brady_subcell (Bsub := 32) (W := 64) (K := 20) (maxG := 42731)
    (by decide) (by decide) hqPos hqDiv (by decide) (by decide) (by decide) (by decide)
    hu hv hia hib bOffQ32 nbQ32 shiftQ32 mulQ32
    (fun _ hq => (bOffQ32_bounds hq).1) (fun _ hq => (bOffQ32_bounds hq).2.1)
    (fun _ hq => (bOffQ32_bounds hq).2.2) (fun _ hq => (nbQ32_bounds hq).1)
    (fun _ hq => (nbQ32_bounds hq).2) (fun q _ => by have := shiftQ32_bounds q; omega)
    (fun _ hq => mulQ32_sound hq)
    (fun _ hq _ hr => ⟨(adjSpanQ32_le_69 hqPos hia hq hr).trans (by decide),
      (adjSpanQ32_le_69 hqPos hib hq hr).trans (by decide)⟩)
    (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid sHi))
    (gridTreeToArray 400 (CanonicalPhase2Grid.stageGridT sHi))
    (CanonicalPhase2Grid.stageGrid_transpose sHi) (fastStage_grid_cap sHi) (by decide)
    (fastBandColumns (fastPackStage (fastStageArray sHi)).hp)
    (fastBandColumns (fastPackStage (fastStageArray sHi)).hm)
    (fastBandColumns (fastPackStage (fastStageArray sHi)).vp)
    (fastBandColumns (fastPackStage (fastStageArray sHi)).vm)
    (fun q _ => ⟨fastBandColumns_hasDepth _ q, fastBandColumns_hasDepth _ q,
      fastBandColumns_hasDepth _ q, fastBandColumns_hasDepth _ q⟩)
    (fun q hq => fastBandColumns_sound_hp sHi q hq) (fun q hq => fastBandColumns_sound_hm sHi q hq)
    (fun q hq => fastBandColumns_sound_vp sHi q hq) (fun q hq => fastBandColumns_sound_vm sHi q hq)
    (fun _ hq => Or.inl (roundCapQ32_lt hq)) ?_ x y hxLo' hxHi' hyLo' hyHi'
  refine lt_of_le_of_lt (Nat.mul_le_mul_left (3 * 1000000000) ?_) hOk
  apply le_of_eq
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqLt := Finset.mem_range.mp hq
  unfold fastSingleQueryBand
  dsimp only
  rw [fastAdjointFromSino_eq _ _ _ _ hqPos hia hqLt, fastAdjointFromSino_eq _ _ _ _ hqPos hia hqLt,
    fastAdjointFromSino_eq _ _ _ _ hqPos hib hqLt, fastAdjointFromSino_eq _ _ _ _ hqPos hib hqLt,
    fastQ32Lane_eq, fastQ32Lane_eq, fastQ32Lane_eq, fastQ32Lane_eq]

/-- Canonical per-stage batch builder for `bradyQ32FastStageCheck`: groups active cells of stage `s`
    by subdivision `qsub ∈ [1, 2, 4, 8, 16, 32]` given `choose : ℕ → ℕ → Fin 6`. -/
def fastQ32CanonicalBatches (choose : ℕ → ℕ → Fin 6) (s : ℕ) : List (ℕ × List (ℕ × ℕ)) :=
  ([1, 2, 4, 8, 16, 32] : List ℕ).map fun qsub =>
    (qsub,
      (List.range 250).flatMap fun i =>
        let u := 150 + i
        ((List.range 400).filter fun v =>
          decide (gridTreeGet certStageGrid u v = s + 1 ∧
            ([1, 2, 4, 8, 16, 32] : List ℕ).get (choose u v) = qsub)).map (fun v => (u, v)))

/-- **ALL-594-STAGE PHASE-2 SOUNDNESS THEOREM FOR `bradyQ32FastStageCheck`**:
    Directly supplies `hPhase2Cert` from `∀ s < 594, bradyQ32FastStageCheck s (fastQ32CanonicalBatches choose s) = true`
    (with strictly standard axioms `[propext, Classical.choice, Quot.sound]` in the soundness theorem)! -/
theorem alphaRho_phase2_lt_of_bradyQ32FastStageChecks
    {choose : ℕ → ℕ → Fin 6}
    (hStages : ∀ s < 594, bradyQ32FastStageCheck s (fastQ32CanonicalBatches choose s) = true)
    (s : ℕ) (hs : s < 594) (u : ℕ) (hu : u < 400) (v : ℕ) (hv : v < 400)
    (hPhase : 150 ≤ u) (hStage : gridTreeGet certStageGrid u v = s + 1)
    (x y : ℝ)
    (hxLo : (u : ℝ) / 400 ≤ x) (hxHi : x < ((u : ℝ) + 1) / 400)
    (hyLo : (v : ℝ) / 400 ≤ y) (hyHi : y < ((v : ℝ) + 1) / 400) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y < 1 - certEps0 := by
  let qsub := ([1, 2, 4, 8, 16, 32] : List ℕ).get (choose u v)
  let cells := (List.range 250).flatMap fun i =>
    let u' := 150 + i
    ((List.range 400).filter fun v' =>
      decide (gridTreeGet certStageGrid u' v' = s + 1 ∧
        ([1, 2, 4, 8, 16, 32] : List ℕ).get (choose u' v') = qsub)).map (fun v' => (u', v'))
  have hBatch : (qsub, cells) ∈ fastQ32CanonicalBatches choose s := by
    unfold fastQ32CanonicalBatches
    exact List.mem_map.mpr ⟨qsub, List.get_mem _ _, rfl⟩
  have hCell : (u, v) ∈ cells := by
    dsimp only [cells]
    refine List.mem_flatMap.mpr ⟨u - 150, List.mem_range.mpr (by omega), ?_⟩
    simp only [Nat.add_sub_of_le hPhase]
    exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_range.mpr hv, decide_eq_true ⟨hStage, rfl⟩⟩, rfl⟩
  exact alphaRho_scaled_stage_lt_of_bradyQ32FastStageCheck le_rfl (hStages s hs) hBatch hCell
    x y hxLo hxHi hyLo hyHi

end NoThreeInLine.Continuum
