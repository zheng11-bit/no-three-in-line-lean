/-
  Main.lean
  End-to-End 32-Core Native Compiled Lean 4.36.0 Verifier for `cert_M400_g2.5.txt`!
  Verifies:
    - Check 1 (Mass > 3/2) & Check 2 (Row/Col < 2) in arbitrary-precision `Nat`
    - Check 3 (Phase-1 Thin-Slice K1=10000) in arbitrary-precision `Nat`
    - Bit-for-bit identity of `exactSubcellSupAlphaI64` vs arbitrary-precision `exactSubcellSupAlphaInt`
      across ALL 6 quadtree depths (up to `q=16, N_s=16384`) AND on the globally tightest leaf!
    - Check 4 (Adaptive 6-level QuadCert across ALL 99,624 active cells / 283,803 dyadic leaves)
      using 32-core `Task.spawn` parallelism with real-time flushed progress!
-/
import NoThreeInLine.Cert.Basic
import NoThreeInLine.Cert.FastInt64
import NoThreeInLine.Cert.Soundness
import NoThreeInLine.Cert.AnalyticSoundness

open NoThreeInLineCert

def printlnFlush (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def verifyCellAdaptiveI64 (grid gridT : Array Int64) (M B r0 c0 : Nat)
    (levels : Array (Nat × Nat)) : Bool × Array Nat × Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut cur : Array (Nat × Nat) := #[(r0, c0)]
  let mut counts : Array Nat := Array.replicate levels.size 0
  let mut worstNum : Nat := 0
  let mut worstDen : Nat := 1
  let mut worstA : Nat := 0
  let mut worstNs : Nat := 1
  let mut worstQ : Nat := 1
  let mut worstCa : Nat := 0
  let mut worstCb : Nat := 0
  let mut failed : Nat := 0

  for li in [0 : levels.size] do
    if cur.isEmpty then break
    let (q, nS) := levels[li]!
    let rhs := pi2LoNum * nS * qScale * qScale
    let mut next : Array (Nat × Nat) := #[]
    for (a, b) in cur do
      let aVal := exactSubcellSupAlphaI64 grid gridT M B q nS a b
      let lhs := 6 * pi2LoDen * aVal
      if lhs < rhs then
        counts := counts.set! li (counts[li]! + 1)
        if lhs * worstDen > worstNum * rhs then
          worstNum := lhs; worstDen := rhs
          worstA := aVal; worstNs := nS; worstQ := q; worstCa := a; worstCb := b
      else
        if li + 1 < levels.size then
          let qNext := levels[li + 1]!.1
          let mult := qNext / q
          for da in [0 : mult] do
            for db in [0 : mult] do
              next := next.push (a * mult + da, b * mult + db)
        else
          failed := failed + 1
          if lhs * worstDen > worstNum * rhs then
            worstNum := lhs; worstDen := rhs
            worstA := aVal; worstNs := nS; worstQ := q; worstCa := a; worstCb := b
    cur := next
  return (failed == 0, counts, worstA, worstNs, worstQ, worstCa, worstCb)

def loadCertificate (path : System.FilePath) : IO (Nat × Nat × Nat × Nat × Array (Array (Nat × Nat))) := do
  let content ← IO.FS.readFile path
  let clean := content.replace "\r" ""
  let toks := (clean.splitOn "\n").filter (· != "")
  let hdr := ((toks[0]!.splitOn " ").filter (· != "")).map String.toNat!
  let M := hdr[0]!
  let B := hdr[1]!
  let r0 := hdr[2]!
  let d1 := hdr[3]!
  let K := hdr[4]!
  let mut stages : Array (Array (Nat × Nat)) := Array.mkEmpty K
  let mut lineIdx : Nat := 1
  for _ in [0 : K] do
    let cnt := toks[lineIdx]!.toNat!
    lineIdx := lineIdx + 1
    if cnt == 0 then
      stages := stages.push #[]
    else
      let nums := (toks[lineIdx]!.splitOn " ").filter (· != "")
      lineIdx := lineIdx + 1
      let mut arr : Array (Nat × Nat) := Array.mkEmpty cnt
      for i in [0 : cnt] do
        let flat := nums[2 * i]!.toNat!
        let iv := nums[2 * i + 1]!.toNat!
        arr := arr.push (flat, iv)
      stages := stages.push arr
  return (M, B, r0, d1, stages)

def transposeFlatNat (grid : Array Nat) (M : Nat) : Array Nat := Id.run do
  let mut gT : Array Nat := Array.replicate (M * M) 0
  for r in [0 : M] do
    for c in [0 : M] do
      gT := gT.set! (c * M + r) grid[r * M + c]!
  return gT

def toI64Pair (grid : Array Nat) (M : Nat) : Array Int64 × Array Int64 := Id.run do
  let mut g : Array Int64 := Array.replicate (M * M) 0
  let mut gT : Array Int64 := Array.replicate (M * M) 0
  for r in [0 : M] do
    for c in [0 : M] do
      let v := Int64.ofNat grid[r * M + c]!
      g := g.set! (r * M + c) v
      gT := gT.set! (c * M + r) v
  return (g, gT)

def main (args : List String) : IO UInt32 := do
  let certPath : System.FilePath := match args with
    | p :: _ => p
    | [] => "cert_M400_g2.5.txt"
  let mode := match args with
    | _ :: m :: _ => m
    | _ => "full"

  printlnFlush s!"=== NATIVE 32-CORE COMPILED LEAN 4.36.0 ZERO-FLOAT VERIFIER (mode={mode}) ==="
  let (M, B, r0, d1, stages) ← loadCertificate certPath
  let K := stages.size
  printlnFlush s!"  Loaded {certPath}: M={M}, B={B}, r0={r0}, d1={d1}/{B}, K={K} stages"

  let mut rFinal : Array Nat := Array.replicate (M * M) 0
  for r in [0 : r0] do
    for c in [0 : M] do
      rFinal := rFinal.set! (r * M + c) d1

  let mut sLast : Array Int := Array.replicate (M * M) (-1)
  for s in [0 : K] do
    for (flat, iv) in stages[s]! do
      if iv > 0 then
        rFinal := rFinal.set! flat (rFinal[flat]! + iv)
        sLast := sLast.set! flat (Int.ofNat s)

  let (massRcOk, totalSum, maxRC) := checkMassAndRC rFinal M B
  let rFinalT := transposeFlatNat rFinal M
  let (dirOk, maxCell, maxDiag, maxHalfH, maxHalfV) := checkDirectionalCapacities rFinal rFinalT M B
  let p1Ok := checkPhase1ThinSlice M B r0 d1
  printlnFlush s!"  [LEAN4 CHECK 1 (MASS > 3/2)] 2*sum(R)={2 * totalSum} vs 3*M^2*B={3 * M * M * B} | PASS={decide (2 * totalSum > 3 * M * M * B)}"
  printlnFlush s!"  [LEAN4 CHECK 2 (RC < 2)    ] max_rc={maxRC} vs 2*M*B={2 * M * B} | PASS={decide (maxRC < 2 * M * B)}"
  printlnFlush s!"  [LEAN4 CHECK 2b (ALL DIRS) ] maxCell={maxCell}, maxDiag={maxDiag}, maxHalfH={maxHalfH}, maxHalfV={maxHalfV} | PASS={dirOk}"
  printlnFlush s!"  [LEAN4 CHECK 3 (PHASE-1)   ] K1=10000 slices on [0, {r0}/{M}] | PASS={p1Ok}"

  -- Verify FastInt64 == Arbitrary-Precision Nat/Int == Python/Numba BIT-FOR-BIT across ALL 6 depths!
  let (rFinalI, rFinalTI) := toI64Pair rFinal M
  let auditPts : Array (Nat × Nat × Nat × Nat × Nat) := #[
    (1, 512, 200, 200, 1741014401343354),
    (2, 1024, 742, 729, 2591454651605504),
    (4, 2048, 1590, 800, 3143622650024597),
    (4, 4096, 1595, 799, 6126683846155701),
    (8, 8192, 3190, 1600, 12217034243638770),
    (16, 16384, 6380, 3200, 24398170587563249)
  ]
  let mut auditOk := true
  let tA0 ← IO.monoMsNow
  for (q, nS, a, b, expected) in auditPts do
    let gotI64 := exactSubcellSupAlphaI64 rFinalI rFinalTI M B q nS a b
    let gotNat := exactSubcellSupAlphaInt rFinal rFinalT M B q nS a b
    let eq := (gotI64 == expected) && (gotNat == expected)
    if !eq then auditOk := false
    printlnFlush s!"  [LEAN4 3-WAY BIT-EXACT (q={q}, N_s={nS})] I64={gotI64} == Nat={gotNat} == Py={expected} | MATCH={eq}"
  let tA1 ← IO.monoMsNow
  printlnFlush s!"  (6-level 3-way audit completed in {tA1 - tA0} ms)"

  if mode == "audit" then
    return if massRcOk && dirOk && p1Ok && auditOk then 0 else 1

  -- Group cells by exact exit stage s_last(j)
  let mut exitGroups : Array (Array Nat) := Array.replicate K #[]
  let mut nActive : Nat := 0
  for flat in [0 : M * M] do
    let sl := sLast[flat]!
    if sl ≥ 0 then
      let si := Int.toNat sl
      exitGroups := exitGroups.set! si (exitGroups[si]!.push flat)
      nActive := nActive + 1

  let levels : Array (Nat × Nat) := #[(1, 512), (2, 1024), (4, 2048), (4, 4096), (8, 8192), (16, 16384)]
  printlnFlush s!"  Verifying ALL {nActive} unique active cells across {K} stages using 32-core unboxed Int64 Lean 4..."

  let mut rCur : Array Nat := Array.replicate (M * M) 0
  for r in [0 : r0] do
    for c in [0 : M] do
      rCur := rCur.set! (r * M + c) d1

  let mut totalLeaves : Array Nat := Array.replicate levels.size 0
  let mut failedCells : Nat := 0
  let mut checkedCells : Nat := 0
  let mut gWorstNum : Nat := 0
  let mut gWorstDen : Nat := 1
  let mut gWorstStage : Nat := 0
  let mut gWorstQ : Nat := 1
  let mut gWorstNs : Nat := 1
  let mut gWorstCa : Nat := 0
  let mut gWorstCb : Nat := 0
  let mut gWorstA : Nat := 0
  let mut gWorstGridSnap : Array Nat := #[]

  let tStart ← IO.monoMsNow
  for s in [0 : K] do
    for (flat, iv) in stages[s]! do
      if iv > 0 then
        rCur := rCur.set! flat (rCur[flat]! + iv)
    let eg := exitGroups[s]!
    if eg.isEmpty then continue

    let (gI, gTI) := toI64Pair rCur M
    -- Spawn up to 32 parallel worker tasks (using all 32 logical cores!)
    let nWorkers := Nat.min 32 eg.size
    let chunk := (eg.size + nWorkers - 1) / nWorkers
    let mut tasks : Array (Task (Nat × Array Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := Array.mkEmpty nWorkers
    for wi in [0 : nWorkers] do
      let i0 := wi * chunk
      let i1 := Nat.min eg.size (i0 + chunk)
      if i0 < i1 then
        let t := Task.spawn fun _ => Id.run do
          let mut fCnt : Nat := 0
          let mut lCnt : Array Nat := Array.replicate levels.size 0
          let mut wNum : Nat := 0
          let mut wDen : Nat := 1
          let mut wA : Nat := 0; let mut wNs : Nat := 1; let mut wQ : Nat := 1
          let mut wCa : Nat := 0; let mut wCb : Nat := 0
          for idx in [i0 : i1] do
            let flat := eg[idx]!
            let (ok, cts, wa, wns, wq, ca, cb) := verifyCellAdaptiveI64 gI gTI M B (flat / M) (flat % M) levels
            if !ok then fCnt := fCnt + 1
            for li in [0 : levels.size] do
              lCnt := lCnt.set! li (lCnt[li]! + cts[li]!)
            let lhs := 6 * pi2LoDen * wa
            let rhs := pi2LoNum * wns * qScale * qScale
            if lhs * wDen > wNum * rhs then
              wNum := lhs; wDen := rhs; wA := wa; wNs := wns; wQ := wq; wCa := ca; wCb := cb
          return (fCnt, lCnt, wA, wNs, wQ, wCa, wCb, i1 - i0)
        tasks := tasks.push t

    for t in tasks do
      let (fCnt, lCnt, wA, wNs, wQ, wCa, wCb, nDone) := t.get
      failedCells := failedCells + fCnt
      checkedCells := checkedCells + nDone
      for li in [0 : levels.size] do
        totalLeaves := totalLeaves.set! li (totalLeaves[li]! + lCnt[li]!)
      let lhs := 6 * pi2LoDen * wA
      let rhs := pi2LoNum * wNs * qScale * qScale
      if lhs * gWorstDen > gWorstNum * rhs then
        gWorstNum := lhs; gWorstDen := rhs
        gWorstStage := s; gWorstQ := wQ; gWorstNs := wNs
        gWorstCa := wCa; gWorstCb := wCb; gWorstA := wA
        gWorstGridSnap := rCur

    if (s + 1) % 60 == 0 || s + 1 == K then
      let now ← IO.monoMsNow
      let sec := (now - tStart) / 1000
      printlnFlush s!"    [LEAN4] stage {s + 1}/{K} (cells {checkedCells}/{nActive}): failed={failedCells}, leaves={totalLeaves.toList} ({sec}s)"

  -- Cross-check globally tightest leaf in arbitrary-precision `Nat`/`Int` `exactSubcellSupAlphaInt`!
  let wSnapT := transposeFlatNat gWorstGridSnap M
  let wNat := exactSubcellSupAlphaInt gWorstGridSnap wSnapT M B gWorstQ gWorstNs gWorstCa gWorstCb
  let wMatch := (wNat == gWorstA) && checkAlphaStrictLT1 wNat gWorstNs
  printlnFlush s!"  [LEAN4 ARBITRARY-PRECISION WORST-LEAF CROSS-CHECK] stage={gWorstStage}, q={gWorstQ}, N_s={gWorstNs}, ({gWorstCa},{gWorstCb}):"
  printlnFlush s!"    A_I64={gWorstA} == A_Nat={wNat} (lhs={6 * pi2LoDen * wNat} < rhs={pi2LoNum * gWorstNs * qScale * qScale}) | PASS={wMatch}"

  let allOk := massRcOk && dirOk && p1Ok && auditOk && (failedCells == 0) && wMatch
  let tEnd ← IO.monoMsNow
  printlnFlush s!">>> FINAL NATIVE LEAN 4.36.0 VERDICT: ALL_PASS={allOk} | cells={checkedCells}/{nActive}, failed={failedCells}, leaves={totalLeaves.toList} ({(tEnd - tStart) / 1000}s)"
  return if allOk then 0 else 1
