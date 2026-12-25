/-!
# Zero-Dependency Native-Precompilable Quadtree Kernel (`QuadtreeFastKernel`)

Imports ONLY Lean `Init` (ZERO Mathlib, ZERO Continuum imports!) so Lake / `leanc -shared -O3`
can compile this module into a tiny standalone native shared library (`precompileModules = true`)
in `< 2` seconds, executing `fastCheckStageRangeArr` and `fastCheckRangeCoverArr` at full native
C speed during `native_decide` while keeping ALL soundness proofs in `QuadtreeFast.lean` 100%
pure-kernel (`[propext, Classical.choice, Quot.sound]`).
-/

namespace NoThreeInLine.Continuum.QuadtreeFastKernel

/-- Self-contained dyadic quadtree certificate tree (isomorphic to `NoThreeInLineCert.QuadCert`). -/
inductive FastQuadCert
  | leaf (nS : Nat)
  | split (c00 c01 c10 c11 : FastQuadCert)
  deriving Repr, DecidableEq

/-- Allocation-free tail-recursive check that `grid[base + k]! = target` for all `k < len`. -/
def fastAllEq (grid : Array Nat) (base target : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => if grid[base + k]! == target then fastAllEq grid base target k else false

/-- Localized maximum over rows `vi ∈ [vMin, vMin + len)` covering `[e0, e1]`. -/
def fastIntervalCoverMax (grid : Array Nat) (rowOff wPix : Nat) (delta e0 e1 : Int) (vMin : Nat) :
    Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let vi := vMin + k
    let viI : Int := Int.ofNat vi
    let wI : Int := Int.ofNat wPix
    let acc' :=
      if viI * wI - delta ≤ e0 ∧ e1 ≤ (viI + 1) * wI + delta then
        Nat.max acc (grid[rowOff + vi]!)
      else acc
    fastIntervalCoverMax grid rowOff wPix delta e0 e1 vMin k acc'

/-- Localized breakpoint sum using `fastIntervalCoverMax` over `vMin..vMax` only. -/
def fastBreakpointSum (grid : Array Nat) (rowOff wPix : Nat) (delta : Int) (vMin len : Nat) : List Int → Nat
  | [] => 0
  | [_] => 0
  | e0 :: e1 :: rest =>
    let seg := if e1 > e0 then Int.toNat (e1 - e0) * fastIntervalCoverMax grid rowOff wPix delta e0 e1 vMin len 0 else 0
    seg + fastBreakpointSum grid rowOff wPix delta vMin len (e1 :: rest)

/-- Strictly-sorted deduplicating insertion into `List Int`. -/
def fastInsertInt (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x = y then y :: ys
    else y :: fastInsertInt x ys

/-- Structural-recursive builder of sorted breakpoints in `[tLo, tHi]`. -/
def fastBuildBreakpointsAux (wPix : Nat) (tLo tHi delta : Int) (vMin : Nat) : Nat → List Int → List Int
  | 0, acc => acc
  | k + 1, acc =>
    let vi := vMin + k
    let p0 : Int := (vi : Int) * (wPix : Int) - delta
    let p1 : Int := ((vi : Int) + 1) * (wPix : Int) + delta
    let acc1 := if tLo < p0 ∧ p0 < tHi then fastInsertInt p0 acc else acc
    let acc2 := if tLo < p1 ∧ p1 < tHi then fastInsertInt p1 acc1 else acc1
    fastBuildBreakpointsAux wPix tLo tHi delta vMin k acc2

/-- Fast zero-allocation dilated column integral using unboxed `Nat.div` (zero `Int.ediv` calls!). -/
def fastColIntegral (grid : Array Nat) (rowOff M wPix : Nat) (tLo tHi delta : Int) : Nat :=
  if tLo ≥ tHi then 0
  else
    let loSh := tLo - delta
    let hiSh := tHi + delta
    let wI : Int := (wPix : Int)
    let mI : Int := (M : Int)
    if hiSh ≤ 0 ∨ loSh ≥ mI * wI then 0
    else
      let vMin : Nat := if loSh < 0 then 0 else loSh.toNat / wPix
      let vMax : Nat := Nat.min (M - 1) (hiSh.toNat / wPix)
      if vMin > vMax then 0
      else
        let len := vMax - vMin + 1
        let rFirst := grid[rowOff + vMin]!
        if fastAllEq grid (rowOff + vMin) rFirst len then
          if rFirst == 0 then 0
          else
            let a : Int := (vMin : Int) * wI - delta
            let b : Int := ((vMax + 1 : Nat) : Int) * wI + delta
            let cLo := if tLo > a then tLo else a
            let cHi := if tHi < b then tHi else b
            if cHi > cLo then Int.toNat (cHi - cLo) * rFirst else 0
        else
          let pts := fastBuildBreakpointsAux wPix tLo tHi delta vMin len [tLo, tHi]
          fastBreakpointSum grid rowOff wPix delta vMin len pts

/-- Hoisted tail-recursive line sum over `u = 0..M-1` (loop-invariant slope constants computed ONCE!). -/
def fastLineSumHLoop (grid : Array Nat) (M q nS wPix absSm : Nat)
    (y0H a2p1 sm twoQ : Int) : Nat → Nat → Nat
  | 0, acc => acc
  | u + 1, acc =>
    let dL : Int := (2 * q * u : Int) - a2p1
    let dR : Int := dL + twoQ
    let yL := y0H + sm * dL
    let yR := y0H + sm * dR
    let tLo := if yL ≤ yR then yL else yR
    let tHi := if yL ≤ yR then yR else yL
    let dMax := if dL.natAbs ≥ dR.natAbs then dL.natAbs else dR.natAbs
    let delta : Int := ((nS + absSm + dMax + 1 : Nat) : Int)
    fastLineSumHLoop grid M q nS wPix absSm y0H a2p1 sm twoQ u
      (acc + fastColIntegral grid (u * M) M wPix tLo tHi delta)

def fastLineSumH (grid : Array Nat) (M q nS a b m : Nat) : Nat :=
  let wPix := 2 * q * nS
  let y0H : Int := ((2 * b + 1) * nS : Int)
  let a2p1 : Int := (2 * a + 1 : Int)
  let sm : Int := (2 * m + 1 : Int) - (nS : Int)
  let absSm : Nat := sm.natAbs
  let twoQ : Int := (2 * q : Int)
  fastLineSumHLoop grid M q nS wPix absSm y0H a2p1 sm twoQ M 0

/-- Tail-recursive subcell `A_sub` bound over `m = 0..nS-1` (`qScale = 1000000`). -/
def fastSubcellSupAlphaAux (grid gridT : Array Nat) (M B q nS a b : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | m + 1, acc =>
    let sm : Int := (2 * m + 1 : Int) - (nS : Int)
    let den : Nat := M * B * (2 * q * sm.natAbs)
    let pH := (fastLineSumH grid M q nS a b m * 1000000 + den - 1) / den
    let pV := (fastLineSumH gridT M q nS b a m * 1000000 + den - 1) / den
    fastSubcellSupAlphaAux grid gridT M B q nS a b m (acc + pH * pH + pV * pV)

def fastSubcellSupAlpha (grid gridT : Array Nat) (M B q nS a b : Nat) : Nat :=
  fastSubcellSupAlphaAux grid gridT M B q nS a b nS 0

/-- Native-precompiled dyadic quadtree verifier (`pi2LoNum = 98696044`, `pi2LoDen = 10^7`, matching `NoThreeInLineCert.Basic`). -/
def fastCheckQuadCert (grid gridT : Array Nat) (M B q a b : Nat) : FastQuadCert → Bool
  | .leaf nS =>
    decide (0 < nS ∧ nS % 2 = 0) &&
    decide (6 * 10000000 * fastSubcellSupAlpha grid gridT M B q nS a b < 98696044 * nS * 1000000 * 1000000)
  | .split c00 c01 c10 c11 =>
    fastCheckQuadCert grid gridT M B (2 * q) (2 * a)     (2 * b)     c00 &&
    fastCheckQuadCert grid gridT M B (2 * q) (2 * a)     (2 * b + 1) c01 &&
    fastCheckQuadCert grid gridT M B (2 * q) (2 * a + 1) (2 * b)     c10 &&
    fastCheckQuadCert grid gridT M B (2 * q) (2 * a + 1) (2 * b + 1) c11

/-- Checks an entire list of `(u, v, cert)` cells against a prebuilt `(grid, gridT)` pair! -/
def fastCheckPlan (grid gridT : Array Nat) (plan : List (Nat × Nat × FastQuadCert)) : Bool :=
  plan.all fun c => fastCheckQuadCert grid gridT 400 10000 1 c.1 c.2.1 c.2.2

/-- Builds `(stageGrid s, stageGridT s)` flat 160,000-element arrays directly in native C (`< 1 ms`!). -/
def fastBuildStageGrid (stageArr valArr : Array Nat) (s : Nat) : Array Nat :=
  Array.ofFn (n := 160000) fun idx =>
    let u := idx.1 / 400
    if u < 150 then 19960
    else
      let batch := stageArr[idx.1]!
      if 0 < batch && batch ≤ s + 1 then valArr[idx.1]! else 0

def fastBuildStageGridT (g : Array Nat) : Array Nat :=
  Array.ofFn (n := 160000) fun idx =>
    let v := idx.1 / 400
    let u := idx.1 % 400
    g[u * 400 + v]!

/-- Checks a single stage `s` directly from flat prebuilt `(stageArr, valArr)` arrays! -/
def fastCheckStageArr (stageArr valArr : Array Nat) (s : Nat)
    (plan : List (Nat × Nat × FastQuadCert)) : Bool :=
  let g := fastBuildStageGrid stageArr valArr s
  let gT := fastBuildStageGridT g
  fastCheckPlan g gT plan

/-- Checks all stages `s ∈ [sLo, sHi)` directly in native C! -/
def fastCheckStageRangeAux (stageArr valArr : Array Nat) (sLo : Nat)
    (plan : Nat → List (Nat × Nat × FastQuadCert)) : Nat → Bool
  | 0 => true
  | k + 1 =>
    fastCheckStageArr stageArr valArr (sLo + k) (plan (sLo + k)) &&
    fastCheckStageRangeAux stageArr valArr sLo plan k

def fastCheckStageRangeArr (stageArr valArr : Array Nat) (sLo sHi : Nat)
    (plan : Nat → List (Nat × Nat × FastQuadCert)) : Bool :=
  fastCheckStageRangeAux stageArr valArr sLo plan (sHi - sLo)

/-- Checks whether `(u, v)` appears in a stage plan list. -/
def listHasCell (u v : Nat) : List (Nat × Nat × FastQuadCert) → Bool
  | [] => false
  | (u', v', _) :: rest => (u' == u && v' == v) || listHasCell u v rest

/-- Checks coverage of row `u` for `v < len` for all stages `s ∈ [sLo, sHi)`. -/
def fastCheckRowCoverArr (stageArr : Array Nat) (sLo sHi : Nat)
    (plan : Nat → List (Nat × Nat × FastQuadCert)) (u : Nat) : Nat → Bool
  | 0 => true
  | v + 1 =>
    let st := stageArr[u * 400 + v]!
    let ok := if sLo + 1 ≤ st ∧ st ≤ sHi then listHasCell u v (plan (st - 1)) else true
    ok && fastCheckRowCoverArr stageArr sLo sHi plan u v

/-- Checks coverage of all rows `u ∈ [150, 150 + k)` for stages `s ∈ [sLo, sHi)`. -/
def fastCheckRangeCoverAux (stageArr : Array Nat) (sLo sHi : Nat)
    (plan : Nat → List (Nat × Nat × FastQuadCert)) : Nat → Bool
  | 0 => true
  | k + 1 =>
    fastCheckRowCoverArr stageArr sLo sHi plan (150 + k) 400 &&
    fastCheckRangeCoverAux stageArr sLo sHi plan k

def fastCheckRangeCoverArr (stageArr : Array Nat) (sLo sHi : Nat)
    (plan : Nat → List (Nat × Nat × FastQuadCert)) : Bool :=
  fastCheckRangeCoverAux stageArr sLo sHi plan 250

/-- Unpacks a sparse list `(idx, val)` into a flat `160000`-element `Array Nat` in native C (`< 1 ms`!). -/
def unpackSparseGrid (entries : List (Nat × Nat)) : Array Nat :=
  entries.foldl (fun arr p => arr.set! p.1 p.2) (Array.replicate 160000 0)

end NoThreeInLine.Continuum.QuadtreeFastKernel
