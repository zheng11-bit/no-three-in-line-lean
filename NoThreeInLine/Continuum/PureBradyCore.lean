/-!
# Init-Only Pure-`Nat` GMP-SIMD Brady Transform & SWAR Verifier Core (`PureBradyCore`)

**ZERO Mathlib imports, ZERO `Int`, ZERO `native_decide`, ZERO `Lean.ofReduceBool`!**
All generated 594-stage Phase-2 pure-kernel certificate chunks import ONLY this tiny `Init`-only
module (plus `Vec8Tree` when needed), enabling sub-second pure-kernel reduction via Lean 4's
trusted GMP `Nat` arithmetic (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.land`).

Implements:
1. `powBin`, `powBase2`, `repLanes`: `Nat.mul`-only powers & broadcasters (no `exponentiation.threshold`);
2. `BTree` + `bradyOff`: exact 9-level (`N_PAD = 512`) binary Brady offset table;
3. `mergeBrady`, `runBrady`: exact forward GMP-SIMD Brady Radon transform (lane-shift by `Nat.div`);
4. `splitAdjoint`, `runAdjointBrady`: exact transpose adjoint GMP-SIMD Brady back-projection
   (lane-shift by `Nat.mul`, summing all `511` slopes across all `400` columns simultaneously);
5. `simdLeCheck` & `simdSqFast`: SWAR parallel `≤` verification and bit-sliced parallel squaring.
-/

namespace NoThreeInLine.Continuum.PureBradyCore

/-! ### 1. Fast GMP `Nat` Helpers (Zero `exponentiation.threshold`) -/

def powBin (b : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | f + 1, e =>
    if e = 0 then 1
    else
      let h := powBin b f (e / 2)
      let sq := h * h
      if e % 2 = 1 then sq * b else sq

def powBase2 (base : Nat) : Nat → Nat
  | 0 => base
  | k + 1 => let x := powBase2 base k; x * x

def repLanes (val base : Nat) : Nat → Nat
  | 0 => val
  | k + 1 =>
    let half := repLanes val base k
    half + half * powBase2 base k

/-- Build `∑_{i < n} val * base^i` in `O(log n)` GMP ops for arbitrary `n` (via binary recursion). -/
def repLanesGen (val base : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n =>
    if n = 0 then 0
    else
      let half := n / 2
      let sHalf := repLanesGen val base f half
      let pHalf := powBin base (f + 1) half
      let evenSum := sHalf + sHalf * pHalf
      if n % 2 = 1 then evenSum * base + val else evenSum

/-! ### 2. Binary Tree (`BTree`) & Exact Brady Offset Table -/

inductive BTree
  | leaf (v : Nat)
  | node (l r : BTree)

/-- Lookup leaf `i < 2^d` in a complete depth-`d` `BTree`. -/
def BTree.get : Nat → Nat → BTree → Nat
  | 0, _, .leaf v => v
  | d + 1, i, .node l r =>
    let half := 2 ^ d
    if i < half then l.get d i else r.get d (i - half)
  | _, _, _ => 0

/-- Complete-depth structural predicate for a `BTree`. -/
def BTree.HasDepth : Nat → BTree → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.HasDepth d ∧ r.HasDepth d
  | _, _ => False

/-- Build a depth-`d` `BTree` from `f : Nat → Nat` on `[base, base + 2^d)`. -/
def BTree.ofFn (f : Nat → Nat) : Nat → Nat → BTree
  | 0, base => .leaf (f base)
  | d + 1, base => .node (BTree.ofFn f d base) (BTree.ofFn f d (base + 2 ^ d))

/-- Pointwise map over all leaves of a `BTree`. -/
def BTree.map (f : Nat → Nat) : BTree → BTree
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)

/-- Pointwise zip-add of two `BTree`s of equal shape. -/
def BTree.add : BTree → BTree → BTree
  | .leaf a, .leaf b => .leaf (a + b)
  | .node al ar, .node bl br => .node (al.add bl) (ar.add br)
  | _, _ => .leaf 0

/-- Exact standard Brady vertical shift offset `bradyOff d r u` for depth `d`,
    slope index `r < 2^d`, and column `u < 2^d`. -/
def bradyOff : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, r, u =>
    let half := 2 ^ d
    let dp := r / 2
    let b := r % 2
    if u < half then bradyOff d dp u
    else dp + b + bradyOff d dp (u - half)

/-! ### 3. Forward GMP-SIMD Brady Transform (`runBrady`) -/

/-- One merge pass of forward Brady at depth `d`: combines left-half sinogram `L` (`2^d` slopes)
    and right-half sinogram `R` (`2^d` slopes) into `2^{d+1}` slopes, where leaf `2*dp + b` equals
    `L[dp] + R[dp] / (bW ^ (dp + b))`. -/
def mergeBrady (bW : Nat) : Nat → Nat → BTree → BTree → BTree
  | 0, p, .leaf l, .leaf r =>
    .node (.leaf (l + r / p)) (.leaf (l + r / (p * bW)))
  | d + 1, p, .node ll lr, .node rl rr =>
    let pHalf := p * powBase2 bW d
    .node (mergeBrady bW d p ll rl) (mergeBrady bW d pHalf lr rr)
  | _, _, _, _ => .leaf 0

/-- Complete depth-`d` forward GMP-SIMD Brady Radon transform on `2^d` packed column `Nat`s! -/
def runBrady (bW : Nat) : Nat → BTree → BTree
  | 0, t => t
  | d + 1, .node l r => mergeBrady bW d 1 (runBrady bW d l) (runBrady bW d r)
  | _, t => t

/-! ### 4. Adjoint GMP-SIMD Brady Back-Projection (`runAdjointBrady`) -/

/-- One split pass of adjoint Brady at depth `d`: splits a depth-`(d+1)` sinogram tree `S`
    (indexed by `r = 2*dp + b`) into left-half and right-half depth-`d` trees:
    - `tL[dp] = S[2*dp] + S[2*dp + 1]`
    - `tR[dp] = S[2*dp] * (bW ^ dp) + S[2*dp + 1] * (bW ^ (dp + 1))`! -/
def splitAdjoint (bW : Nat) : Nat → Nat → BTree → BTree × BTree
  | 0, p, .node (.leaf s0) (.leaf s1) =>
    (.leaf (s0 + s1), .leaf (s0 * p + s1 * (p * bW)))
  | d + 1, p, .node l r =>
    let pHalf := p * powBase2 bW d
    let (ll, lr) := splitAdjoint bW d p l
    let (rl, rr) := splitAdjoint bW d pHalf r
    (.node ll rl, .node lr rr)
  | _, _, _ => (.leaf 0, .leaf 0)

/-- Complete depth-`d` adjoint GMP-SIMD Brady back-projection on `2^d` packed sinogram `Nat`s!
    Leaf `u < 2^d` of `runAdjointBrady (2^W) d S` holds in lane `y` the exact sum
    `∑_{r < 2^d, bradyOff d r u ≤ y} lane W (S.get d r) (y - bradyOff d r u)`! -/
def runAdjointBrady (bW : Nat) : Nat → BTree → BTree
  | 0, t => t
  | d + 1, t =>
    let (tL, tR) := splitAdjoint bW d 1 t
    .node (runAdjointBrady bW d tL) (runAdjointBrady bW d tR)

/-! ### 5. Fast SWAR `≤` Check & Bit-Sliced Parallel Squarer (Zero Mathlib!) -/

/-- Single-op SWAR check certifying `∀ i < n, lane W A i ≤ lane W B i` (when every lane `< 2^(W-1)`). -/
def simdLeCheck (M_hi A B : Nat) : Bool :=
  decide (Nat.land ((B + M_hi) - A) M_hi = M_hi)

/-- Single-op SWAR range check certifying `∀ i < n, lane W X i < 2^(W-1)`. -/
def simdHalfCheck (M_hi X : Nat) : Bool :=
  decide (Nat.land X M_hi = 0)

/-- Parallel bit-sliced squarer `simdSqFast K maskK M_one X` computing `(lane W X i)^2` across ALL
    lanes simultaneously in `K` GMP bitwise ops (`maskK = 2^K - 1`). -/
def simdSqAux (maskK M_one X : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | b + 1, powB, acc =>
    let term := powB * Nat.land X ((Nat.land (X / powB) M_one) * maskK)
    simdSqAux maskK M_one X b (powB * 2) (acc + term)

def simdSqFast (K maskK M_one X : Nat) : Nat :=
  simdSqAux maskK M_one X K 1 0

/-- Check `sino / bW^δ ≤ bound * scale` across all `δ ∈ [lo, lo + span)` via SWAR `simdLeCheck`! -/
def checkSlideWindowAux (bW M_hi sino boundScaled : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, pShift =>
    simdLeCheck M_hi (sino / pShift) boundScaled &&
    checkSlideWindowAux bW M_hi sino boundScaled k (pShift * bW)

/-- Certify that `∀ δ < span, ∀ j, lane W sino (j + lo + δ) ≤ lane W boundScaled j` in `span` GMP ops! -/
def checkSlideWindow (bW M_hi sino boundScaled lo span : Nat) : Bool :=
  checkSlideWindowAux bW M_hi sino boundScaled span (powBin bW 16 lo)

/-- Check `boundScaled` against every leaf of a depth-`d` Brady sinogram tree `sinoTree`,
    using per-slope `(lo, span)` parameters `loFn, spanFn : Nat → Nat` and witness tree `witTree`! -/
def checkSinoTreeAux (bW M_hi maxPack scale : Nat) (loFn spanFn : Nat → Nat) :
    Nat → Nat → BTree → BTree → Bool
  | 0, r, .leaf sino, .leaf wit =>
    let scaled := wit * scale
    decide (sino < maxPack) &&
    decide (scaled < maxPack) &&
    simdHalfCheck M_hi sino &&
    simdHalfCheck M_hi scaled &&
    checkSlideWindow bW M_hi sino scaled (loFn r) (spanFn r)
  | d + 1, base, .node sL sR, .node wL wR =>
    checkSinoTreeAux bW M_hi maxPack scale loFn spanFn d base sL wL &&
    checkSinoTreeAux bW M_hi maxPack scale loFn spanFn d (base + 2 ^ d) sR wR
  | _, _, _, _ => false

/-! ### 6. Exact Pure-`Nat` Dilated Column Integrator (Zero `Int`, Zero `Float`) -/

/-- Exact overlap length `|[a, b] ∩ [c, d]|` for natural numbers. -/
def natInterLen (a b c d : Nat) : Nat :=
  let lo := if a ≥ c then a else c
  let hi := if b ≤ d then b else d
  if hi > lo then hi - lo else 0

/-- Pure-`Nat` dilated column integral at column `u` for band `q_idx < Bsub` and shifted intercept
    index `j` (representing `y_base = j - B_off`, `y_nom(θ) = (y_base + 9/10)/Bsub + ((2*q_idx + 1)/(2*Bsub))*θ`):
    All coordinates are scaled by `D_y = 10 * 511 * Bsub` so every pixel boundary `vv * D_y`,
    dilation radius `d_rad = 10 * 1454 = 14540`, and segment `[Y0, Y1]` are EXACT natural numbers!
    Dividing by `den = 5110 * (2 * q_idx + 1)` with `ceilDiv` returns an exact integer `colVal`
    such that `∫_{u/400}^{(u+1)/400} extendZero (gridDensity 400 B G) (x', y + s*(x' - x)) dx' ≤ colVal / (400 * B)`! -/
def colDilatedVal (rowVal : Nat → Nat) (M Bsub q_idx B_off j : Nat) : Nat :=
  let D_y : Nat := 5110 * Bsub
  let shift : Nat := 100000000 -- safe nonnegative offset `> B_off * 5110 + 14540`
  let y_base_sh : Nat := shift + 5110 * j - 5110 * B_off
  let Y0 : Nat := y_base_sh + 4599 -- `+ (9/10) * 5110 = 4599`
  let lenY : Nat := 2555 * (2 * q_idx + 1) -- `((2*q_idx + 1) / (2 * Bsub)) * (5110 * Bsub)`
  let Y1 : Nat := Y0 + lenY
  let d_rad : Nat := 14540 -- `10 * 1454` (`1454 / (511 * Bsub) ≈ 2.8454 / Bsub`)
  -- Only pixels `vv` whose dilated interval `[shift + vv*D_y - d_rad, shift + (vv+1)*D_y + d_rad]`
  -- can overlap `[Y0, Y1]` contribute!
  if Y1 ≤ shift - d_rad ∨ Y0 ≥ shift + M * D_y + d_rad then 0
  else
    let lo_v := if Y0 ≤ shift + d_rad then 0 else (Y0 - shift - d_rad) / D_y
    let hi_v_raw := (Y1 + d_rad - shift) / D_y
    let hi_v := if hi_v_raw < M then hi_v_raw else M - 1
    let rec loop (vv rem acc : Nat) : Nat :=
      match rem with
      | 0 => acc
      | k + 1 =>
        let g := rowVal vv
        let gm1 := if vv > 0 then rowVal (vv - 1) else 0
        let gp1 := if vv + 1 < M then rowVal (vv + 1) else 0
        let e1m := if gm1 > g then gm1 - g else 0
        let e1p := if gp1 > g then gp1 - g else 0
        let pLo := shift + vv * D_y
        let pHi := pLo + D_y
        let ov0 := natInterLen Y0 Y1 pLo pHi
        let ov1m := natInterLen Y0 Y1 pLo (pLo + d_rad)
        let ov1p := natInterLen Y0 Y1 (pHi - d_rad) pHi
        let extraL := if vv = 0 then g * natInterLen Y0 Y1 (pLo - d_rad) pLo else 0
        let extraR := if vv + 1 = M then g * natInterLen Y0 Y1 pHi (pHi + d_rad) else 0
        let contrib := g * ov0 + e1m * ov1m + e1p * ov1p + extraL + extraR
        loop (vv + 1) k (acc + contrib)
    let rawSum := if lo_v ≤ hi_v then loop lo_v (hi_v - lo_v + 1) 0 else 0
    -- Exact ceilDiv by `lenY` (`lenY = 2555 * (2 * q_idx + 1) > 0`):
    (rawSum + lenY - 1) / lenY

/-! ### 7. O(1)-Mul Exact Convolution Column Builder & Pure-`Nat` Adjoint Subcell Windows -/

/-- Pack `2^d` entries `f (base + v)` at lane stride `bStep` (`= bW^Bsub`) in `O(2^d)` GMP ops! -/
def packStride (bStep : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, base => f base
  | d + 1, base =>
    packStride bStep f d base + packStride bStep f d (base + 2 ^ d) * powBase2 bStep d

/-- Pack `K_len` sequential kernel taps `w 0, ..., w (K_len - 1)` at base `bW`. -/
def packKernelAux (bW : Nat) (w : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | rem + 1, d, pCur => w d * pCur + packKernelAux bW w rem (d + 1) (pCur * bW)

def packKernel (bW : Nat) (w : Nat → Nat) (K_len : Nat) : Nat :=
  packKernelAux bW w K_len 0 1

/-- Exact 5-tuple of pure-`Nat` unnormalized convolution kernels `(K_main, K_e1m, K_e1p, K_bot, K_top)`
    for band `(Bsub, q_idx)` (ZERO per-column `ceilDiv` loss; exact `natInterLen` taps!). -/
def convKernelMain (Bsub q_idx d : Nat) : Nat :=
  let D_y := 5110 * Bsub
  let lenY := 2555 * (2 * q_idx + 1)
  let pad_sh := 5110 * (q_idx + 4) + 14540
  let y0 := 19139 + 5110 * d
  natInterLen y0 (y0 + lenY) pad_sh (pad_sh + D_y)

def convKernelE1m (Bsub q_idx d : Nat) : Nat :=
  let lenY := 2555 * (2 * q_idx + 1)
  let pad_sh := 5110 * (q_idx + 4) + 14540
  let y0 := 19139 + 5110 * d
  natInterLen y0 (y0 + lenY) pad_sh (pad_sh + 14540)

def convKernelE1p (Bsub q_idx d : Nat) : Nat :=
  let D_y := 5110 * Bsub
  let lenY := 2555 * (2 * q_idx + 1)
  let pad_sh := 5110 * (q_idx + 4) + 14540
  let y0 := 19139 + 5110 * d
  natInterLen y0 (y0 + lenY) (pad_sh + D_y - 14540) (pad_sh + D_y)

def convKernelBot (q_idx d : Nat) : Nat :=
  let lenY := 2555 * (2 * q_idx + 1)
  let pad_sh := 5110 * (q_idx + 4) + 14540
  let y0 := 19139 + 5110 * d
  natInterLen y0 (y0 + lenY) (pad_sh - 14540) pad_sh

def convKernelTop (Bsub q_idx d : Nat) : Nat :=
  let D_y := 5110 * Bsub
  let lenY := 2555 * (2 * q_idx + 1)
  let pad_sh := 5110 * (q_idx + 4) + 14540
  let y0 := 19139 + 5110 * d
  natInterLen y0 (y0 + lenY) (pad_sh + D_y) (pad_sh + D_y + 14540)

/-- Pre-packed single column `(P_g, P_e1m, P_e1p, g_0, g_{M-1})` independent of `q_idx`! -/
structure PackedColData where
  pg   : Nat
  pe1m : Nat
  pe1p : Nat
  g0   : Nat
  gLast : Nat

/-- Pack one column `rowVal : Nat → Nat` (`v < M`, `0` for `v ≥ M`) with stride `bStep = bW^Bsub`. -/
def mkPackedColData (bStep M : Nat) (rowVal : Nat → Nat) : PackedColData :=
  let gFn : Nat → Nat := fun v => if v < M then rowVal v else 0
  let e1mFn : Nat → Nat := fun v =>
    if v < M then
      let g := rowVal v
      let gm1 := if v > 0 then rowVal (v - 1) else 0
      if gm1 > g then gm1 - g else 0
    else 0
  let e1pFn : Nat → Nat := fun v =>
    if v < M then
      let g := rowVal v
      let gp1 := if v + 1 < M then rowVal (v + 1) else 0
      if gp1 > g then gp1 - g else 0
    else 0
  { pg := packStride bStep gFn 9 0
    pe1m := packStride bStep e1mFn 9 0
    pe1p := packStride bStep e1pFn 9 0
    g0 := gFn 0
    gLast := gFn (M - 1) }

/-- Build one sheared dilated column `Nat` via 5 GMP multiplications! -/
def buildConvCol (bW bStepTop M Bsub q_idx B_off u : Nat)
    (kMain kE1m kE1p kBot kTop : Nat) (col : PackedColData) : Nat :=
  if u < M then
    let pad := q_idx + 4
    let raw := col.pg * kMain + col.pe1m * kE1m + col.pe1p * kE1p +
               col.g0 * kBot + col.gLast * kTop * bStepTop
    raw * powBin bW 16 (B_off - (q_idx * u + pad))
  else 0

/-- Pure-`Nat` Adjoint Brady sliding window parameters (shifted by `C_pad = Bsub + 5`, ZERO `Int`!). -/
def adjNegLo (qsub ia q_idx r : Nat) : Nat :=
  let den := 511 * qsub
  (1137 * qsub + (ia + 1) * (q_idx * 511 + r + 1) + den - 1) / den

def adjLo (Bsub qsub ia q_idx r : Nat) : Nat :=
  (Bsub + 5) - adjNegLo qsub ia q_idx r

def adjHiPlus1 (Bsub qsub ia q_idx r : Nat) : Nat :=
  let den := 511 * qsub
  let numHi := (Bsub + 5 + Bsub / qsub) * den + 738 * qsub - ia * (q_idx * 511 + r)
  (numHi + den - 1) / den

def adjSpan (Bsub qsub ia q_idx r : Nat) : Nat :=
  adjHiPlus1 Bsub qsub ia q_idx r - adjLo Bsub qsub ia q_idx r

/-! ### 8. Zero-Witness SWAR `simdMax`, Doubling Window Max, and Power-of-2 `simdCeilShift` -/

/-- Branchless 8-op SWAR lane-wise maximum (`ZERO` `Nat.xor`, uses only `add/sub/div/land`!):
    given `M_hi = packLanes W NB (2^(W-1))`, `M_low = packLanes W NB (2^(W-1) - 1)`,
    `halfBase = 2^(W-1)`, and `A, B < (2^W)^NB` with every lane `< 2^(W-1)`, computes
    `packLanes W NB (fun i => max (lane W A i) (lane W B i))`! -/
def simdMax (M_hi M_low halfBase A B : Nat) : Nat :=
  let D := (A + M_hi) - B
  let S := Nat.land D M_hi
  let Mask := S - S / halfBase
  Nat.land A Mask + Nat.land B (M_low - Mask)

/-- Doubling-window lane max: `dblMax bW M_hi M_low halfBase X d` computes
    `max_{δ < 2^d} lane W X (j + δ)` in every lane `j < NB` in `d` calls to `simdMax`! -/
def dblMax (bW M_hi M_low halfBase : Nat) : Nat → Nat → Nat
  | 0, X => X
  | d + 1, X =>
    let prev := dblMax bW M_hi M_low halfBase d X
    simdMax M_hi M_low halfBase prev (prev / powBase2 bW d)

/-- Exact `O(log span)` SWAR sliding-window maximum over `δ ∈ [lo, lo + span)` (`span ≤ 128`, `lo < 2^16`):
    shifts `X` right by `lo` lanes, builds power-of-2 window `2^k ≤ span ≤ 2^(k+1)` via `dblMax`,
    and combines with shifted copy at `span - 2^k` in `≤ 7` calls to `simdMax`. -/
def slideMaxFast (bW M_hi M_low halfBase X lo span : Nat) : Nat :=
  let X0 := X / powBin bW 16 lo
  if span ≤ 1 then X0
  else if span ≤ 2 then
    dblMax bW M_hi M_low halfBase 1 X0
  else if span ≤ 4 then
    let M := dblMax bW M_hi M_low halfBase 1 X0
    simdMax M_hi M_low halfBase M (M / powBin bW 8 (span - 2))
  else if span ≤ 8 then
    let M := dblMax bW M_hi M_low halfBase 2 X0
    simdMax M_hi M_low halfBase M (M / powBin bW 8 (span - 4))
  else if span ≤ 16 then
    let M := dblMax bW M_hi M_low halfBase 3 X0
    simdMax M_hi M_low halfBase M (M / powBin bW 8 (span - 8))
  else if span ≤ 32 then
    let M := dblMax bW M_hi M_low halfBase 4 X0
    simdMax M_hi M_low halfBase M (M / powBin bW 8 (span - 16))
  else if span ≤ 64 then
    let M := dblMax bW M_hi M_low halfBase 5 X0
    simdMax M_hi M_low halfBase M (M / powBin bW 8 (span - 32))
  else
    let M := dblMax bW M_hi M_low halfBase 6 X0
    simdMax M_hi M_low halfBase M (M / powBin bW 8 (span - 64))

/-- 3-op SWAR lane-wise ceiling right-shift by `powS = 2^S`:
    given `M_round = packLanes W NB (2^S - 1)`, `M_keep = packLanes W NB (2^(W-S) - 1)`,
    computes `(lane W X i + (2^S - 1)) / 2^S` across ALL `NB` lanes simultaneously! -/
def simdCeilShift (M_round M_keep powS X : Nat) : Nat :=
  Nat.land ((X + M_round) / powS) M_keep

/-- Map a depth-`d` Brady sinogram tree directly into its quantized witness tree via
    `slideMaxFast` + `simdCeilShift` (ZERO external witness literals!). -/
def sinoToWitTree (bW M_hi M_low halfBase M_round M_keep powS : Nat) (loFn spanFn : Nat → Nat) :
    Nat → Nat → BTree → BTree
  | 0, r, .leaf sino =>
    .leaf (simdCeilShift M_round M_keep powS
      (slideMaxFast bW M_hi M_low halfBase sino (loFn r) (spanFn r)))
  | d + 1, base, .node sL sR =>
    .node (sinoToWitTree bW M_hi M_low halfBase M_round M_keep powS loFn spanFn d base sL)
          (sinoToWitTree bW M_hi M_low halfBase M_round M_keep powS loFn spanFn d (base + 2 ^ d) sR)
  | _, _, _ => .leaf 0

/-- Single-pass SWAR check certifying every leaf `w` satisfies `Nat.land w M_overK = 0`
    (i.e. `lane W w j < 2^K` for ALL `j < NB` and all `512` slopes)! -/
def checkWitCapTree (M_overK : Nat) : BTree → Bool
  | .leaf w => decide (Nat.land w M_overK = 0)
  | .node l r => checkWitCapTree M_overK l && checkWitCapTree M_overK r

/-- Optimal per-band shift `shiftQ32 q` (`128 * 2555 * (2*q + 1) ≤ 2^S < 256 * 2555 * (2*q + 1)`). -/
def shiftQ32 (q : Nat) : Nat :=
  if q = 0 then 19
  else if q ≤ 1 then 20
  else if q ≤ 2 then 21
  else if q ≤ 5 then 22
  else if q ≤ 12 then 23
  else if q ≤ 25 then 24
  else 25

/-- Exact `Q_PREC = 65536` weight `mulQ32 q = ceil(2^(2*S) * 65536 / (2555 * (2*q + 1))^2)`. -/
def mulQ32 (q : Nat) : Nat :=
  let lenY := 2555 * (2 * q + 1)
  let den := lenY * lenY
  let num := powBin 2 7 (2 * shiftQ32 q) * 65536
  (num + den - 1) / den

/-- Safe per-band vertical offset `B_off(q) = 400 * q + 452` (`Bsub = 32`, `j₀ + B_off ≥ 0` always!). -/
def bOffQ32 (q : Nat) : Nat := 400 * q + 452

/-- Safe per-band lane count `NB(q) = 400 * 32 + bOffQ32 q + 200` (`≤ 25852 < 2^16`). -/
def nbQ32 (q : Nat) : Nat := 400 * 32 + bOffQ32 q + 200

end NoThreeInLine.Continuum.PureBradyCore
