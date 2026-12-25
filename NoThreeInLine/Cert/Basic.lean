/-
  NoThreeInLineCert/Basic.lean
  100% Zero-Floating-Point Exact Integer Rational Interval-Arithmetic Verifier
  for the Zero-Algebra No-Three-in-Line Density Gain (f_2(n) > (3/2 + d) n).

  All arithmetic is strictly over exact arbitrary-precision `Nat` / `Int`.
  Zero floating-point operations anywhere in the module.
-/

namespace NoThreeInLineCert

/-- Exact rational lower bound on pi^2:
    pi^2 = 9.8696044010893586... > 98696044 / 10000000. -/
def pi2LoNum : Nat := 98696044
def pi2LoDen : Nat := 10000000

/-- Fixed-point integer precision scale (10^6). -/
def qScale : Nat := 1000000

/-- Exact integer ceiling division `ceil(n / d)` for `d > 0`. -/
@[inline] def ceilDiv (n d : Nat) : Nat :=
  (n + d - 1) / d

/-- Exact integer floor division for `Int` by positive `Int` (matching Python `//`). -/
@[inline] def floorDivInt (a b : Int) : Int :=
  Int.fdiv a b

/-- Exact integer integral of the Delta-dilated 1D step function `f_u^{↑Δ}`
    over `T ∈ [tLo, tHi]`, where `grid` is stored flat row-major (`M * M`) and
    column `u` occupies indices `[u * M, u * M + M)`.
    Zero floating-point operations! -/
def exactDilatedColIntegral (grid : Array Nat) (rowOff M wPix : Nat) (tLo tHi delta : Int) : Nat := Id.run do
  let loSh := tLo - delta
  let hiSh := tHi + delta
  let wI : Int := Int.ofNat wPix
  let mI : Int := Int.ofNat M
  if hiSh ≤ 0 ∨ loSh ≥ mI * wI then
    return 0
  let vMin : Nat := if loSh < 0 then 0 else Int.toNat (floorDivInt loSh wI)
  let vMaxRaw : Int := floorDivInt hiSh wI
  if vMaxRaw < 0 then
    return 0
  let vMax : Nat := Nat.min (M - 1) (Int.toNat vMaxRaw)
  if vMin > vMax then
    return 0

  -- Fast path 1 & 2: zero column segment or constant column segment (exact mathematical identity!)
  let rFirst := grid[rowOff + vMin]!
  let mut allEq : Bool := true
  let mut anyNz : Bool := decide (rFirst > 0)
  for vi in [vMin + 1 : vMax + 1] do
    let rv := grid[rowOff + vi]!
    if rv != rFirst then allEq := false
    if rv > 0 then anyNz := true
  if !anyNz then
    return 0
  if allEq then
    let a : Int := Int.ofNat vMin * wI - delta
    let b : Int := Int.ofNat (vMax + 1) * wI + delta
    let cLo := if tLo > a then tLo else a
    let cHi := if tHi < b then tHi else b
    if cHi > cLo then
      return Int.toNat (cHi - cLo) * rFirst
    else
      return 0

  -- General exact breakpoint integration over [tLo, tHi]
  let mut pts : Array Int := Array.mkEmpty (2 * (vMax - vMin + 1) + 2)
  pts := pts.push tLo
  pts := pts.push tHi
  for vi in [vMin : vMax + 1] do
    let viI : Int := Int.ofNat vi
    let p0 := viI * wI - delta
    let p1 := (viI + 1) * wI + delta
    if tLo < p0 ∧ p0 < tHi then pts := pts.push p0
    if tLo < p1 ∧ p1 < tHi then pts := pts.push p1

  -- Insertion sort (exact, optimal for small breakpoint arrays)
  let cnt := pts.size
  for i in [1 : cnt] do
    let key := pts[i]!
    let mut j := i
    while j > 0 do
      if pts[j - 1]! > key then
        pts := pts.set! j pts[j - 1]!
        j := j - 1
      else
        break
    pts := pts.set! j key

  let mut total : Nat := 0
  for i in [0 : cnt - 1] do
    let e0 := pts[i]!
    let e1 := pts[i + 1]!
    if e1 > e0 then
      let mut mx : Nat := 0
      for vi in [vMin : vMax + 1] do
        let viI : Int := Int.ofNat vi
        let p0 := viI * wI - delta
        let p1 := (viI + 1) * wI + delta
        if p0 ≤ e0 ∧ e1 ≤ p1 then
          let rv := grid[rowOff + vi]!
          if rv > mx then mx := rv
      total := total + Int.toNat (e1 - e0) * mx
  return total

/-- Exact integer upper bound `A_sub` on a single dyadic subcell
    `[a/(qM), (a+1)/(qM)] × [b/(qM), (b+1)/(qM)]` at slope partition size `nS` (even).
    Matches `exact_int_sup_alpha_subcells` and `verify_subcell_pure_python_int` bit-for-bit! -/
def exactSubcellSupAlphaInt (grid gridT : Array Nat) (M B q nS a b : Nat) : Nat := Id.run do
  let wPix := 2 * q * nS
  let mut aSub : Nat := 0

  -- Orientation H: y' = y + s*(x' - x), x' in [u/M, (u+1)/M]
  let y0H : Int := Int.ofNat ((2 * b + 1) * nS)
  let a2p1 : Int := Int.ofNat (2 * a + 1)
  for m in [0 : nS] do
    let sm : Int := Int.ofNat (2 * m + 1) - Int.ofNat nS
    let absSm : Nat := Int.natAbs sm
    let span : Nat := 2 * q * absSm
    let den : Nat := M * B * span
    let mut lineSum : Nat := 0
    for u in [0 : M] do
      let dL : Int := Int.ofNat (2 * q * u) - a2p1
      let dR : Int := dL + Int.ofNat (2 * q)
      let yL := y0H + sm * dL
      let yR := y0H + sm * dR
      let tLo := if yL < yR then yL else yR
      let tHi := if yL < yR then yR else yL
      let dMax : Nat := Nat.max (Int.natAbs dL) (Int.natAbs dR)
      let delta : Int := Int.ofNat (nS + absSm + dMax + 1)
      lineSum := lineSum + exactDilatedColIntegral grid (u * M) M wPix tLo tHi delta
    let pInt := ceilDiv (lineSum * qScale) den
    aSub := aSub + pInt * pInt

  -- Orientation V: x' = x + s*(y' - y), y' in [u/M, (u+1)/M] (swap a <-> b, use gridT)
  let y0V : Int := Int.ofNat ((2 * a + 1) * nS)
  let b2p1 : Int := Int.ofNat (2 * b + 1)
  for m in [0 : nS] do
    let sm : Int := Int.ofNat (2 * m + 1) - Int.ofNat nS
    let absSm : Nat := Int.natAbs sm
    let span : Nat := 2 * q * absSm
    let den : Nat := M * B * span
    let mut lineSum : Nat := 0
    for u in [0 : M] do
      let dL : Int := Int.ofNat (2 * q * u) - b2p1
      let dR : Int := dL + Int.ofNat (2 * q)
      let yL := y0V + sm * dL
      let yR := y0V + sm * dR
      let tLo := if yL < yR then yL else yR
      let tHi := if yL < yR then yR else yL
      let dMax : Nat := Nat.max (Int.natAbs dL) (Int.natAbs dR)
      let delta : Int := Int.ofNat (nS + absSm + dMax + 1)
      lineSum := lineSum + exactDilatedColIntegral gridT (u * M) M wPix tLo tHi delta
    let pInt := ceilDiv (lineSum * qScale) den
    aSub := aSub + pInt * pInt

  return aSub

/-- Strict `< 1` check in pure arbitrary-precision `Nat`. -/
@[inline] def checkAlphaStrictLT1 (aMax nS : Nat) : Bool :=
  decide (6 * pi2LoDen * aMax < pi2LoNum * nS * qScale * qScale)

/-- Exact pure-integer Phase-1 Thin-Slice check on `[0, r0/M]` with `K1 = 10000` slices.
    Uses `e^10 > 7^5 = 16807 > 10000 = K1`, hence `ln(K1) < 10`, proving
    `sup alpha <= (6 d1^2 / pi^2) * (r0 / M) * (1 + 13 / K1) < 1`. -/
def checkPhase1ThinSlice (M B r0 d1Int : Nat) : Bool :=
  let k1 : Nat := 10000
  decide (6 * pi2LoDen * d1Int * d1Int * r0 * (k1 + 13) < pi2LoNum * B * B * M * k1)

/-- Exact integer mass `> 3/2` and row/column `< 2` check on flat `M * M` grid. -/
def checkMassAndRC (grid : Array Nat) (M B : Nat) : Bool × Nat × Nat := Id.run do
  let mut totalSum : Nat := 0
  let mut maxRC : Nat := 0
  for r in [0 : M] do
    let mut rs : Nat := 0
    for c in [0 : M] do
      let v := grid[r * M + c]!
      rs := rs + v
      totalSum := totalSum + v
    if rs > maxRC then maxRC := rs
  for c in [0 : M] do
    let mut cs : Nat := 0
    for r in [0 : M] do
      cs := cs + grid[r * M + c]!
    if cs > maxRC then maxRC := cs
  let ok := decide (2 * totalSum > 3 * M * M * B) && decide (maxRC < 2 * M * B)
  return (ok, totalSum, maxRC)

/-- Exact zero-float integer directional capacity check for low-height rational directions
    (`r_inf = 1`: diagonals ±1; `r_inf = 2`: slopes ±1/2 and ±2) plus exact peak density
    `maxCell = max_{r,c} R[r,c]`, which uniformly bounds ALL primitive heights `r_inf >= 3`.
    Because the chord integral `g(xi)` is continuous and piecewise-linear with breakpoints
    strictly in `{k / (q * M)}`, and every breakpoint line stays inside a single grid pixel
    per column for `q in {1, 2}`, these exact integer sums equal the exact continuum suprema! -/
def checkDirectionalCapacities (grid gridT : Array Nat) (M B : Nat) :
    Bool × Nat × Nat × Nat × Nat := Id.run do
  let mut maxCell : Nat := 0
  for idx in [0 : M * M] do
    let v := grid[idx]!
    if v > maxCell then maxCell := v

  let mI : Int := Int.ofNat M
  -- r_inf = 1, slopes +1 and -1 (checked on both grid and gridT)
  let mut maxDiag : Nat := 0
  for g in #[grid, gridT] do
    -- slope +1: v = k + u for k in [-M, M]
    for kOff in [0 : 2 * M + 1] do
      let k : Int := Int.ofNat kOff - mI
      let mut s : Nat := 0
      for u in [0 : M] do
        let v : Int := k + Int.ofNat u
        if 0 ≤ v ∧ v < mI then
          s := s + g[Int.toNat v * M + u]!
      if s > maxDiag then maxDiag := s
    -- slope -1: v = k - u - 1 for k in [0, 2*M]
    for kNat in [0 : 2 * M + 1] do
      let k : Int := Int.ofNat kNat
      let mut s : Nat := 0
      for u in [0 : M] do
        let v : Int := k - Int.ofNat u - 1
        if 0 ≤ v ∧ v < mI then
          s := s + g[Int.toNat v * M + u]!
      if s > maxDiag then maxDiag := s

  -- r_inf = 2, slopes ±1/2 on grid (H) and ±2 on gridT (V)
  let halfMax (g : Array Nat) : Nat := Id.run do
    let mut best : Nat := 0
    for kOff in [0 : 3 * M + 1] do
      let k : Int := Int.ofNat kOff - mI
      let mut s : Nat := 0
      for u in [0 : M] do
        let v : Int := floorDivInt (k + Int.ofNat u) 2
        if 0 ≤ v ∧ v < mI then
          s := s + g[Int.toNat v * M + u]!
      if s > best then best := s
    for kNat in [0 : 3 * M + 1] do
      let k : Int := Int.ofNat kNat
      let mut s : Nat := 0
      for u in [0 : M] do
        let v : Int := floorDivInt (k - Int.ofNat u - 1) 2
        if 0 ≤ v ∧ v < mI then
          s := s + g[Int.toNat v * M + u]!
      if s > best then best := s
    return best

  let maxHalfH := halfMax grid
  let maxHalfV := halfMax gridT
  -- Check strict < 2 capacity for r_inf = 1 (diag), r_inf = 2 (±1/2, ±2), and all r_inf >= 3
  let ok :=
    decide (maxDiag < 2 * M * B) &&
    decide (maxHalfH < 4 * M * B) &&
    decide (maxHalfV < 4 * M * B) &&
    decide (maxCell < 6 * B)
  return (ok, maxCell, maxDiag, maxHalfH, maxHalfV)

/-- Adaptive dyadic quadtree certificate covering `[a/(qM), (a+1)/(qM)] × [b/(qM), (b+1)/(qM)]`. -/
inductive QuadCert where
  | leaf (nS : Nat)
  | split (c00 c01 c10 c11 : QuadCert)
  deriving Repr

/-- Checks a `QuadCert` certificate tree over dyadic box `(q, a, b)`. -/
def checkQuadCert (grid gridT : Array Nat) (M B q a b : Nat) : QuadCert → Bool
  | .leaf nS =>
    checkAlphaStrictLT1 (exactSubcellSupAlphaInt grid gridT M B q nS a b) nS
  | .split c00 c01 c10 c11 =>
    checkQuadCert grid gridT M B (2 * q) (2 * a)     (2 * b)     c00 &&
    checkQuadCert grid gridT M B (2 * q) (2 * a)     (2 * b + 1) c01 &&
    checkQuadCert grid gridT M B (2 * q) (2 * a + 1) (2 * b)     c10 &&
    checkQuadCert grid gridT M B (2 * q) (2 * a + 1) (2 * b + 1) c11

end NoThreeInLineCert
