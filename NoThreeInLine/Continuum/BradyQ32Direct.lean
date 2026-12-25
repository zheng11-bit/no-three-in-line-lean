import NoThreeInLine.Continuum.BradyQ32Scalar
import NoThreeInLine.Continuum.QuadtreeBridge

/-!
# Direct-Sinogram Adaptive Hybrid Q32 Brady + Quadtree Phase-2 Verifier (`BradyQ32Direct`)

**100% pure-kernel soundness bridge (`[propext, Classical.choice, Quot.sound]`, ZERO `sorry`,
ZERO `native_decide`!)** combining:

1. **Single-Pass Direct-Sinogram `ArrTree` Forward Brady (`directForward`)**:
   Computes the 9-level forward Brady sinogram ONCE per `(band, orientation)` directly in
   unboxed 64-bit `Array ℕ` (values `< 2^44 ≪ 2^63`, ZERO GMP allocation, ZERO `runAdjointBrady`),
   and evaluates arbitrary mixed-depth adaptive quadtree leaves (`qsub ∈ {1, 2, 4, 8, 16, 32}`)
   simultaneously via direct `bradyOff 9 r col` sinogram lookup — proved identically equal to
   `BradyQ32Scalar.bradyQ32StageScalarSlopes`!
2. **Exact `QuadtreeBridge` Fallback (`HybridQuadCert.pureLeaf nS`)**:
   For the tiny fraction (`< 0.1%`) of `qsub = 32` corner subcells where Q32 Brady's `±1.44`-bin
   discretization slack slightly exceeds `1.0`, falls back seamlessly to
   `QuadtreeBridge.pureCheckQuadCert` (exact column integral, zero Brady slack)!
3. **Checkpoint Stage Monotonicity (`alphaRho_phase2_lt_of_directHybridCheckpoints`)**:
   Allows multiple stages `s ≤ sHi` to share a single checkpoint forward Brady pass, proving
   the exact Phase-2 subcriticality hypothesis `hPhase2Cert` required by `ConcreteFourRulesDef`!
-/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert PureBradyCore PureBradyRadon

/-! ### 1. Exact `ArrTree` Forward Brady Transform & Sinogram Identity -/

/-- Complete binary tree storing one `Array ℕ` row per leaf (zero outer array copies during merge). -/
inductive ArrTree
  | leaf (row : Array ℕ)
  | node (l r : ArrTree)

def ArrTree.HasDepth : ℕ → ArrTree → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.HasDepth d ∧ r.HasDepth d
  | _, _ => False

def ArrTree.get : ℕ → ℕ → ArrTree → Array ℕ
  | 0, _, .leaf row => row
  | d + 1, i, .node l r =>
    let half := 2 ^ d
    if i < half then l.get d i else r.get d (i - half)
  | _, _, _ => #[]

def ArrTree.ofFn (f : ℕ → Array ℕ) : ℕ → ℕ → ArrTree
  | 0, base => .leaf (f base)
  | d + 1, base => .node (ArrTree.ofFn f d base) (ArrTree.ofFn f d (base + 2 ^ d))

private lemma ArrTree.ofFn_hasDepth (f : ℕ → Array ℕ) : ∀ d base, (ArrTree.ofFn f d base).HasDepth d
  | 0, _ => trivial
  | d + 1, base => ⟨ArrTree.ofFn_hasDepth f d base, ArrTree.ofFn_hasDepth f d (base + 2 ^ d)⟩

private lemma ArrTree.get_ofFn (f : ℕ → Array ℕ) : ∀ d base i, i < 2 ^ d →
    (ArrTree.ofFn f d base).get d i = f (base + i)
  | 0, base, i, hi => by
    have h0 : i = 0 := by omega
    subst h0; simp [ArrTree.ofFn, ArrTree.get]
  | d + 1, base, i, hi => by
    unfold ArrTree.ofFn ArrTree.get; dsimp only
    have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    split_ifs with hlt
    · exact ArrTree.get_ofFn f d base i hlt
    · rw [ArrTree.get_ofFn f d (base + 2 ^ d) (i - 2 ^ d) (by omega)]; congr 1; omega

private lemma array_getD_ofFn {n : ℕ} (f : Fin n → ℕ) (j : ℕ) :
    (Array.ofFn f).getD j 0 = if h : j < n then f ⟨j, h⟩ else 0 := by
  unfold Array.getD
  simp only [Array.size_ofFn]
  split_ifs with h
  · simp [Array.getElem_ofFn]
  · rfl

/-- One merge pass of direct `Array ℕ` forward Brady at depth `d`. -/
def directMerge (nb : ℕ) : ℕ → ℕ → ArrTree → ArrTree → ArrTree
  | 0, shift, .leaf l, .leaf r =>
    let a0 := Array.ofFn (n := nb) fun j => l.getD j.1 0 + r.getD (j.1 + shift) 0
    let a1 := Array.ofFn (n := nb) fun j => l.getD j.1 0 + r.getD (j.1 + shift + 1) 0
    .node (.leaf a0) (.leaf a1)
  | d + 1, shift, .node ll lr, .node rl rr =>
    .node (directMerge nb d shift ll rl) (directMerge nb d (shift + 2 ^ d) lr rr)
  | _, _, _, _ => .leaf #[]

/-- Complete depth-`d` direct `Array ℕ` forward Brady transform (`d = 9` for 512 slopes). -/
def directForward (nb : ℕ) : ℕ → ArrTree → ArrTree
  | 0, t => t
  | d + 1, .node l r => directMerge nb d 0 (directForward nb d l) (directForward nb d r)
  | _, t => t

private lemma directMerge_spec (nb : ℕ) :
    ∀ (d shift : ℕ) (L R : ArrTree), L.HasDepth d → R.HasDepth d →
      (∀ dp < 2 ^ d, ∀ j, nb ≤ j → (L.get d dp).getD j 0 = 0 ∧ (R.get d dp).getD j 0 = 0) →
      (directMerge nb d shift L R).HasDepth (d + 1) ∧
      (∀ r < 2 ^ (d + 1), ∀ j,
        ((directMerge nb d shift L R).get (d + 1) r).getD j 0 =
          (L.get d (r / 2)).getD j 0 + (R.get d (r / 2)).getD (j + (shift + r / 2 + r % 2)) 0)
  | 0, shift, .leaf l, .leaf r, _, _, hZero => by
    refine ⟨⟨trivial, trivial⟩, fun idx hidx j => ?_⟩
    have h01 : idx = 0 ∨ idx = 1 := by omega
    rcases h01 with rfl | rfl
    · simp only [directMerge, ArrTree.get, show (0 : ℕ) < 2 ^ 0 by decide, ↓reduceIte,
        array_getD_ofFn, Nat.zero_div, Nat.zero_mod, Nat.add_zero]
      split_ifs with hj
      · rfl
      · have hZ := hZero 0 (by decide) j (Nat.le_of_not_lt hj)
        have hZ2 := (hZero 0 (by decide) (j + shift) (by omega)).2
        simp only [ArrTree.get] at hZ hZ2
        omega
    · simp only [directMerge, ArrTree.get, show ¬ ((1 : ℕ) < 2 ^ 0) by decide, ↓reduceIte,
        array_getD_ofFn, show (1 : ℕ) / 2 = 0 by decide, show (1 : ℕ) % 2 = 1 by decide, Nat.add_zero]
      split_ifs with hj
      · rw [Nat.add_assoc]
      · have hZ := hZero 0 (by decide) j (Nat.le_of_not_lt hj)
        have hZ2 := (hZero 0 (by decide) (j + (shift + 1)) (by omega)).2
        simp only [ArrTree.get] at hZ hZ2
        omega
  | d + 1, shift, .node ll lr, .node rl rr, ⟨hll, hlr⟩, ⟨hrl, hrr⟩, hZero => by
    have hPow1 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    have hPow2 : 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) := by rw [pow_succ]; omega
    have hZeroL : ∀ dp < 2 ^ d, ∀ j, nb ≤ j → (ll.get d dp).getD j 0 = 0 ∧ (rl.get d dp).getD j 0 = 0 := by
      intro dp hdp j hj
      have h := hZero dp (by omega) j hj
      simpa [ArrTree.get, hdp] using h
    have hZeroR : ∀ dp < 2 ^ d, ∀ j, nb ≤ j → (lr.get d dp).getD j 0 = 0 ∧ (rr.get d dp).getD j 0 = 0 := by
      intro dp hdp j hj
      have h := hZero (2 ^ d + dp) (by omega) j hj
      have hNot : ¬ (2 ^ d + dp < 2 ^ d) := by omega
      simpa [ArrTree.get, hNot] using h
    have ihL := directMerge_spec nb d shift ll rl hll hrl hZeroL
    have ihR := directMerge_spec nb d (shift + 2 ^ d) lr rr hlr hrr hZeroR
    refine ⟨⟨ihL.1, ihR.1⟩, fun r hr j => ?_⟩
    unfold directMerge ArrTree.get; dsimp only
    by_cases hlt : r < 2 ^ (d + 1)
    · simp only [hlt, ↓reduceIte]
      rw [ihL.2 r hlt j]
      have hDivLt : r / 2 < 2 ^ d := by omega
      simp only [hDivLt, ↓reduceIte]
    · have hrSub : r - 2 ^ (d + 1) < 2 ^ (d + 1) := by omega
      simp only [hlt, ↓reduceIte]
      rw [ihR.2 (r - 2 ^ (d + 1)) hrSub j]
      have hDivGe : ¬ (r / 2 < 2 ^ d) := by omega
      have hDivSub : (r - 2 ^ (d + 1)) / 2 = r / 2 - 2 ^ d := by omega
      have hModSub : (r - 2 ^ (d + 1)) % 2 = r % 2 := by omega
      have hExpEq : shift + 2 ^ d + (r / 2 - 2 ^ d) + r % 2 = shift + r / 2 + r % 2 := by omega
      simp only [hDivGe, ↓reduceIte, hDivSub, hModSub, hExpEq]

/-- **EXACT DIRECT-ARRAY FORWARD BRADY THEOREM (`directForward_spec`)**:
    For every depth `d`, slope `r < 2^d`, and sample `j : ℕ`, entry `j` of leaf `r` equals
    the exact column sum `∑ u < 2^d, (t.get d u).getD (j + bradyOff d r u) 0`! -/
theorem directForward_spec (nb : ℕ) :
    ∀ (d : ℕ) (t : ArrTree), t.HasDepth d →
      (∀ u < 2 ^ d, ∀ j, nb ≤ j → (t.get d u).getD j 0 = 0) →
      (directForward nb d t).HasDepth d ∧
      (∀ r < 2 ^ d, ∀ j, nb ≤ j → ((directForward nb d t).get d r).getD j 0 = 0) ∧
      (∀ r < 2 ^ d, ∀ j,
        ((directForward nb d t).get d r).getD j 0 =
          ∑ u ∈ Finset.range (2 ^ d), (t.get d u).getD (j + bradyOff d r u) 0)
  | 0, .leaf row, _, hZero => by
    refine ⟨trivial, fun r hr j hj => ?_, fun r hr j => ?_⟩
    · simpa [directForward, ArrTree.get] using hZero r hr j hj
    · simp [directForward, ArrTree.get, bradyOff]
  | d + 1, .node l r, ⟨hlD, hrD⟩, hZero => by
    have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    have hGetL : ∀ u < 2 ^ d, (ArrTree.node l r).get (d + 1) u = l.get d u := fun u hu => by
      simp [ArrTree.get, hu]
    have hGetR : ∀ u < 2 ^ d, (ArrTree.node l r).get (d + 1) (2 ^ d + u) = r.get d u := fun u hu => by
      have hNot : ¬ (2 ^ d + u < 2 ^ d) := by omega
      simp [ArrTree.get, hNot]
    have ihL := directForward_spec nb d l hlD fun u hu j hj => by
      rw [← hGetL u hu]; exact hZero u (by omega) j hj
    have ihR := directForward_spec nb d r hrD fun u hu j hj => by
      rw [← hGetR u hu]; exact hZero (2 ^ d + u) (by omega) j hj
    have hMerge := directMerge_spec nb d 0 (directForward nb d l) (directForward nb d r) ihL.1 ihR.1
      (fun dp hdp j hj => ⟨ihL.2.1 dp hdp j hj, ihR.2.1 dp hdp j hj⟩)
    have hSum : ∀ rIdx < 2 ^ (d + 1), ∀ j,
        ((directForward nb (d + 1) (ArrTree.node l r)).get (d + 1) rIdx).getD j 0 =
          ∑ u ∈ Finset.range (2 ^ (d + 1)), ((ArrTree.node l r).get (d + 1) u).getD (j + bradyOff (d + 1) rIdx u) 0 := by
      intro rIdx hrIdx j
      change ((directMerge nb d 0 (directForward nb d l) (directForward nb d r)).get (d + 1) rIdx).getD j 0 = _
      rw [hMerge.2 rIdx hrIdx j, Nat.zero_add]
      set dp := rIdx / 2; set b := rIdx % 2
      have hdp : dp < 2 ^ d := by omega
      rw [ihL.2.2 dp hdp j, ihR.2.2 dp hdp (j + (dp + b)), hPow, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun u hu => ?_
        have huLt : u < 2 ^ d := Finset.mem_range.mp hu
        rw [hGetL u huLt]; simp only [bradyOff, huLt, ↓reduceIte, dp]
      · refine Finset.sum_congr rfl fun u hu => ?_
        have huLt : u < 2 ^ d := Finset.mem_range.mp hu
        rw [hGetR u huLt]
        have hNot : ¬ (2 ^ d + u < 2 ^ d) := by omega
        simp only [bradyOff, hNot, ↓reduceIte, Nat.add_sub_cancel_left]
        congr 1; dsimp only [dp, b]; ring
    refine ⟨hMerge.1, fun rIdx hrIdx j hj => ?_, hSum⟩
    rw [hSum rIdx hrIdx j]
    exact Finset.sum_eq_zero fun u hu => hZero u (Finset.mem_range.mp hu) _ (by omega)

/-! ### 2. Exact Column Array Construction & Sinogram = `bradyQ32ScalarChord` -/

/-- Exact column overlap array for column `u < 400` (`#[]` for `u ≥ 400`), using `Array ℕ` lookup. -/
def directColArr (grid : Array ℕ) (dir : Fin 4) (q u : ℕ) : Array ℕ :=
  if u < 400 then
    let rowFn : ℕ → ℕ := match dir.val with
      | 0 => fun v => grid[u * 400 + v]!
      | 1 => fun v => grid[u * 400 + (399 - v)]!
      | 2 => fun v => grid[v * 400 + u]!
      | _ => fun v => grid[(399 - v) * 400 + u]!
    Array.ofFn (n := nbQ32 q) fun j => bradyColumnOverlap rowFn 400 32 q (bOffQ32 q) (j.1 + q * u)
  else #[]

/-- Exact 4-orientation column tree for band `q`. -/
def directColTree (grid : Array ℕ) (dir : Fin 4) (q : ℕ) : ArrTree :=
  ArrTree.ofFn (directColArr grid dir q) 9 0

/-- Direct forward Brady sinogram for band `q` and orientation `dir`. -/
def directSino (grid : Array ℕ) (dir : Fin 4) (q : ℕ) : ArrTree :=
  directForward (nbQ32 q) 9 (directColTree grid dir q)

private lemma bradyColumnOverlap_eq_zero_of_ge_nbQ32 (rows : ℕ → ℕ) {q u j : ℕ}
    (hq : q < 32) (hj : nbQ32 q ≤ j) :
    bradyColumnOverlap rows 400 32 q (bOffQ32 q) (j + q * u) = 0 := by
  unfold bradyColumnOverlap
  have hNb := (nbQ32_bounds hq).1
  have hBoff := (bOffQ32_bounds hq).2.1
  have hLoGe : 400 ≤ (100000000 + 5110 * (j + q * u) - 5110 * bOffQ32 q + 4599 - 100014540) / (5110 * 32) := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 5110 * 32)]
    omega
  have hSub0 : min 400 ((100000000 + 5110 * (j + q * u) - 5110 * bOffQ32 q + 4599 + 2555 * (2 * q + 1) +
      14540 - 100000000) / (5110 * 32) + 1) -
      (100000000 + 5110 * (j + q * u) - 5110 * bOffQ32 q + 4599 - 100014540) / (5110 * 32) = 0 := by
    have hMinLe : min 400 ((100000000 + 5110 * (j + q * u) - 5110 * bOffQ32 q + 4599 + 2555 * (2 * q + 1) +
        14540 - 100000000) / (5110 * 32) + 1) ≤ 400 := min_le_left _ _
    omega
  dsimp only
  rw [hSub0]
  rfl

/-- Oriented cell function matching `BradyQ32Scalar.bradyQ32StageScalarWitness`. -/
def orientedCells (cells : ℕ → ℕ → ℕ) (dir : Fin 4) : ℕ → ℕ → ℕ :=
  match dir.val with
  | 0 => cells
  | 1 => fun u v => cells u (399 - v)
  | 2 => fun u v => cells v u
  | _ => fun u v => cells (399 - v) u

theorem directSino_getD_eq_scalarChord
    (grid : Array ℕ) (cells : ℕ → ℕ → ℕ)
    (hGrid : ∀ u < 400, ∀ v < 400, grid[u * 400 + v]! = cells u v)
    (dir : Fin 4) {q r : ℕ} (hq : q < 32) (hr : r < 512) (j : ℕ) :
    ((directSino grid dir q).get 9 r).getD j 0 =
      bradyQ32ScalarChord (orientedCells cells dir) q r j := by
  have hDepth : (directColTree grid dir q).HasDepth 9 := ArrTree.ofFn_hasDepth _ 9 0
  have hZero : ∀ u < 2 ^ 9, ∀ k, nbQ32 q ≤ k → ((directColTree grid dir q).get 9 u).getD k 0 = 0 := by
    intro u hu k hk
    unfold directColTree
    rw [ArrTree.get_ofFn _ 9 0 u hu, Nat.zero_add]
    unfold directColArr
    split_ifs with hu400
    · rw [array_getD_ofFn]; simp only [Nat.not_lt.mpr hk, ↓reduceDIte]
    · rfl
  have hFwd := (directForward_spec (nbQ32 q) 9 (directColTree grid dir q) hDepth hZero).2.2 r hr j
  unfold directSino
  rw [hFwd, bradyQ32ScalarChord_eq_sum]
  have hSplit : Finset.range (2 ^ 9) = Finset.range 400 ∪ Finset.Ico 400 512 := by
    ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hDisj : Disjoint (Finset.range 400) (Finset.Ico 400 512) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
  rw [hSplit, Finset.sum_union hDisj]
  have hTail0 : ∑ u ∈ Finset.Ico 400 512,
      ((directColTree grid dir q).get 9 u).getD (j + bradyOff 9 r u) 0 = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    have huGe : 400 ≤ u := (Finset.mem_Ico.mp hu).1
    have huLt : u < 2 ^ 9 := by have := (Finset.mem_Ico.mp hu).2; omega
    unfold directColTree
    rw [ArrTree.get_ofFn _ 9 0 u huLt, Nat.zero_add]
    unfold directColArr
    simp only [Nat.not_lt.mpr huGe, ↓reduceIte]; rfl
  rw [hTail0, Nat.add_zero]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu400 : u < 400 := Finset.mem_range.mp hu
  unfold directColTree
  rw [ArrTree.get_ofFn _ 9 0 u (by omega), Nat.zero_add]
  unfold directColArr
  simp only [hu400, ↓reduceIte, array_getD_ofFn]
  have hRowCongr : ∀ (rowFn : ℕ → ℕ), (∀ v < 400, rowFn v = orientedCells cells dir u v) →
      (if h : j + bradyOff 9 r u < nbQ32 q then
        bradyColumnOverlap rowFn 400 32 q (bOffQ32 q) (j + bradyOff 9 r u + q * u)
      else 0) =
      bradyColumnOverlap (orientedCells cells dir u) 400 32 q (bOffQ32 q) (j + bradyOff 9 r u + q * u) := by
    intro rowFn hEq
    split_ifs with hj
    · exact bradyColumnOverlap_congr (by decide) hEq
    · exact (bradyColumnOverlap_eq_zero_of_ge_nbQ32 _ hq (Nat.le_of_not_lt hj)).symm
  fin_cases dir
  · exact hRowCongr _ fun v hv => hGrid u hu400 v hv
  · exact hRowCongr _ fun v hv => hGrid u hu400 (399 - v) (by omega)
  · exact hRowCongr _ fun v hv => hGrid v hv u hu400
  · exact hRowCongr _ fun v hv => hGrid (399 - v) (by omega) u hu400

/-! ### 3. Direct Sinogram Lookup & Exact Equality to `bradyQ32StageScalarSlopes` -/

/-- Iterative maximum over `[start, start + length)` in `row : Array ℕ`. -/
def directMaxWindow (row : Array ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => max (directMaxWindow row start n) (row.getD (start + n) 0)

private lemma directMaxWindow_eq (row : Array ℕ) (f : ℕ → ℕ) (hf : ∀ j, row.getD j 0 = f j)
    (start : ℕ) : ∀ length, directMaxWindow row start length = bradyQ32MaxOffsets f start length
  | 0 => rfl
  | n + 1 => by
    simp only [directMaxWindow, bradyQ32MaxOffsets, directMaxWindow_eq row f hf start n, hf]

/-- Direct single-slope squared witness lookup from sinogram `sino`. -/
def directLookupSlope (sino : ArrTree) (q qsub offA col yAdj r : ℕ) : ℕ :=
  let lo := yAdj - bradyOff 9 r col + adjLo 32 qsub offA q r
  let span := adjSpan 32 qsub offA q r
  let w := ceilDiv (directMaxWindow (sino.get 9 r) lo span) (2 ^ shiftQ32 q)
  w * w

/-- Direct sum over all 512 slopes `r = 0..511` from sinogram `sino`. -/
def directLookupSlopesAux (sino : ArrTree) (q qsub offA col yAdj : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => directLookupSlopesAux sino q qsub offA col yAdj n
      (acc + directLookupSlope sino q qsub offA col yAdj n)

def directLookupSlopes (sino : ArrTree) (q qsub offA col yAdj : ℕ) : ℕ :=
  directLookupSlopesAux sino q qsub offA col yAdj 512 0

private lemma directLookupSlopesAux_eq (sino : ArrTree) (q qsub offA col yAdj : ℕ) :
    ∀ n acc, directLookupSlopesAux sino q qsub offA col yAdj n acc =
      acc + ∑ r ∈ Finset.range n, directLookupSlope sino q qsub offA col yAdj r
  | 0, acc => by simp [directLookupSlopesAux]
  | n + 1, acc => by
    unfold directLookupSlopesAux
    rw [directLookupSlopesAux_eq sino q qsub offA col yAdj n, Finset.sum_range_succ]
    omega

/-- Exact orientation-dispatched sinogram lookup for subcell `(u, v, qsub, ia, ib)`. -/
def directLeafDirSlopes (sino : ArrTree) (dir : Fin 4) (q qsub u v ia ib : ℕ) : ℕ :=
  match dir.val with
  | 0 =>
    let yAdj := v * 32 + ib * (32 / qsub) + bOffQ32 q - q * u - 37
    directLookupSlopes sino q qsub ia u yAdj
  | 1 =>
    let yAdj := (399 - v) * 32 + (qsub - 1 - ib) * (32 / qsub) + bOffQ32 q - q * u - 37
    directLookupSlopes sino q qsub ia u yAdj
  | 2 =>
    let yAdj := u * 32 + ia * (32 / qsub) + bOffQ32 q - q * v - 37
    directLookupSlopes sino q qsub ib v yAdj
  | _ =>
    let yAdj := (399 - u) * 32 + (qsub - 1 - ia) * (32 / qsub) + bOffQ32 q - q * v - 37
    directLookupSlopes sino q qsub ib v yAdj

theorem directLeafDirSlopes_eq_stageScalarSlopes
    (sHi : ℕ) (grid : Array ℕ)
    (hGrid : ∀ u < 400, ∀ v < 400, grid[u * 400 + v]! = CanonicalPhase2Grid.stageCell sHi u v)
    (dir : Fin 4) {q : ℕ} (hq : q < 32) (qsub u v ia ib : ℕ) :
    directLeafDirSlopes (directSino grid dir q) dir q qsub u v ia ib =
      bradyQ32StageScalarSlopes sHi qsub u v ia ib q dir 0 512 := by
  rw [bradyQ32StageScalarSlopes_eq_sum]
  have hSino : ∀ r < 512, ∀ j,
      ((directSino grid dir q).get 9 r).getD j 0 =
        bradyQ32ScalarChord (orientedCells (CanonicalPhase2Grid.stageCell sHi) dir) q r j :=
    fun r hr j => directSino_getD_eq_scalarChord grid (CanonicalPhase2Grid.stageCell sHi) hGrid dir hq hr j
  have hCore : ∀ offA col yAdj,
      directLookupSlopes (directSino grid dir q) q qsub offA col yAdj =
        ∑ r ∈ Finset.range 512,
          (ceilDiv (bradyQ32MaxOffsets
            (bradyQ32ScalarChord (orientedCells (CanonicalPhase2Grid.stageCell sHi) dir) q r)
            (yAdj - bradyOff 9 r col + adjLo 32 qsub offA q r)
            (adjSpan 32 qsub offA q r)) (2 ^ shiftQ32 q)) ^ 2 := by
    intro offA col yAdj
    unfold directLookupSlopes
    rw [directLookupSlopesAux_eq, Nat.zero_add]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrLt : r < 512 := Finset.mem_range.mp hr
    unfold directLookupSlope
    dsimp only
    rw [directMaxWindow_eq _ _ (hSino r hrLt), sq]
  fin_cases dir
  · simp only [directLeafDirSlopes, hCore, bradyQ32StageScalarSlope, bradyQ32StageScalarWitness,
      bradyQ32ScalarWitness, orientedCells, Nat.zero_add]
  · simp only [directLeafDirSlopes, hCore, bradyQ32StageScalarSlope, bradyQ32StageScalarWitness,
      bradyQ32ScalarWitness, orientedCells, Nat.zero_add]
  · simp only [directLeafDirSlopes, hCore, bradyQ32StageScalarSlope, bradyQ32StageScalarWitness,
      bradyQ32ScalarWitness, orientedCells, Nat.zero_add]
  · simp only [directLeafDirSlopes, hCore, bradyQ32StageScalarSlope, bradyQ32StageScalarWitness,
      bradyQ32ScalarWitness, orientedCells, Nat.zero_add]

/-! ### 4. Adaptive Hybrid Quadtree Certificate (`HybridQuadCert`) & Single-Pass Stage Verifier -/

/-- Adaptive hybrid quadtree certificate for one coarse cell `(u, v)`:
    - `.brady`: certified via single-pass direct-sinogram Q32 Brady at `(qsub, ia, ib)`;
    - `.pureLeaf nS`: certified via exact `QuadtreeBridge.pureCheckQuadCert` at `(qsub, u*qsub+ia, v*qsub+ib, nS)`;
    - `.split c00 c01 c10 c11`: dyadic 2×2 refinement. -/
inductive HybridQuadCert
  | brady
  | pureLeaf (nS : ℕ)
  | split (c00 c01 c10 c11 : HybridQuadCert)
  deriving Repr, DecidableEq

/-- A leaf scheduled for direct Q32 Brady evaluation. -/
structure DirectBradyLeaf where
  u : ℕ
  v : ℕ
  qsub : ℕ
  ia : ℕ
  ib : ℕ
  deriving Repr, DecidableEq

/-- A leaf scheduled for exact `QuadtreeBridge` fallback evaluation. -/
structure DirectPureLeaf where
  u : ℕ
  v : ℕ
  qsub : ℕ
  ia : ℕ
  ib : ℕ
  nS : ℕ
  deriving Repr, DecidableEq

/-- Collect all `.brady` leaves of a `HybridQuadCert`. -/
def HybridQuadCert.bradyLeaves (u v : ℕ) : ℕ → ℕ → ℕ → HybridQuadCert → List DirectBradyLeaf
  | q, ia, ib, .brady => [⟨u, v, q, ia, ib⟩]
  | _, _, _, .pureLeaf _ => []
  | q, ia, ib, .split c00 c01 c10 c11 =>
    c00.bradyLeaves u v (2 * q) (2 * ia) (2 * ib) ++
    c01.bradyLeaves u v (2 * q) (2 * ia) (2 * ib + 1) ++
    c10.bradyLeaves u v (2 * q) (2 * ia + 1) (2 * ib) ++
    c11.bradyLeaves u v (2 * q) (2 * ia + 1) (2 * ib + 1)

/-- Collect all `.pureLeaf` leaves of a `HybridQuadCert`. -/
def HybridQuadCert.pureLeaves (u v : ℕ) : ℕ → ℕ → ℕ → HybridQuadCert → List DirectPureLeaf
  | _, _, _, .brady => []
  | q, ia, ib, .pureLeaf nS => [⟨u, v, q, ia, ib, nS⟩]
  | q, ia, ib, .split c00 c01 c10 c11 =>
    c00.pureLeaves u v (2 * q) (2 * ia) (2 * ib) ++
    c01.pureLeaves u v (2 * q) (2 * ia) (2 * ib + 1) ++
    c10.pureLeaves u v (2 * q) (2 * ia + 1) (2 * ib) ++
    c11.pureLeaves u v (2 * q) (2 * ia + 1) (2 * ib + 1)

/-- Every point in a half-open square falls into either a `.brady` leaf or a `.pureLeaf` leaf! -/
theorem exists_hybridLeaf_contains (cert : HybridQuadCert) {u v q ia ib : ℕ} {x y : ℝ}
    (hq : 0 < q) (hia : ia < q) (hib : ib < q)
    (hxLo : ((u * q + ia : ℕ) : ℝ) / ((400 * q : ℕ) : ℝ) ≤ x)
    (hxHi : x < ((u * q + ia + 1 : ℕ) : ℝ) / ((400 * q : ℕ) : ℝ))
    (hyLo : ((v * q + ib : ℕ) : ℝ) / ((400 * q : ℕ) : ℝ) ≤ y)
    (hyHi : y < ((v * q + ib + 1 : ℕ) : ℝ) / ((400 * q : ℕ) : ℝ)) :
    (∃ lf ∈ cert.bradyLeaves u v q ia ib,
      lf.u = u ∧ lf.v = v ∧ 0 < lf.qsub ∧ lf.ia < lf.qsub ∧ lf.ib < lf.qsub ∧
      (((u * lf.qsub + lf.ia : ℕ) : ℝ) / ((400 * lf.qsub : ℕ) : ℝ) ≤ x ∧
        x < ((u * lf.qsub + lf.ia + 1 : ℕ) : ℝ) / ((400 * lf.qsub : ℕ) : ℝ)) ∧
      (((v * lf.qsub + lf.ib : ℕ) : ℝ) / ((400 * lf.qsub : ℕ) : ℝ) ≤ y ∧
        y < ((v * lf.qsub + lf.ib + 1 : ℕ) : ℝ) / ((400 * lf.qsub : ℕ) : ℝ))) ∨
    (∃ lf ∈ cert.pureLeaves u v q ia ib,
      lf.u = u ∧ lf.v = v ∧ 0 < lf.qsub ∧ lf.ia < lf.qsub ∧ lf.ib < lf.qsub ∧
      InRealDyadicBox 400 lf.qsub (u * lf.qsub + lf.ia) (v * lf.qsub + lf.ib) x y) := by
  induction cert generalizing q ia ib with
  | brady =>
    exact Or.inl ⟨⟨u, v, q, ia, ib⟩, List.mem_cons_self .., rfl, rfl, hq, hia, hib, ⟨hxLo, hxHi⟩, ⟨hyLo, hyHi⟩⟩
  | pureLeaf nS =>
    refine Or.inr ⟨⟨u, v, q, ia, ib, nS⟩, List.mem_cons_self .., rfl, rfl, hq, hia, hib, ?_⟩
    unfold InRealDyadicBox
    have hEq : ((q * 400 : ℕ) : ℝ) = ((400 * q : ℕ) : ℝ) := by rw [Nat.mul_comm]
    rw [hEq]
    exact ⟨hxLo, hxHi.le, hyLo, hyHi.le⟩
  | split c00 c01 c10 c11 ih00 ih01 ih10 ih11 =>
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have splitCoord : ∀ (w i : ℕ) (z : ℝ),
        ((w * q + i : ℕ) : ℝ) / ((400 * q : ℕ) : ℝ) ≤ z →
        z < ((w * q + i + 1 : ℕ) : ℝ) / ((400 * q : ℕ) : ℝ) →
        (((w * (2 * q) + 2 * i : ℕ) : ℝ) / ((400 * (2 * q) : ℕ) : ℝ) ≤ z ∧
          z < ((w * (2 * q) + 2 * i + 1 : ℕ) : ℝ) / ((400 * (2 * q) : ℕ) : ℝ)) ∨
        (((w * (2 * q) + (2 * i + 1) : ℕ) : ℝ) / ((400 * (2 * q) : ℕ) : ℝ) ≤ z ∧
          z < ((w * (2 * q) + (2 * i + 1) + 1 : ℕ) : ℝ) / ((400 * (2 * q) : ℕ) : ℝ)) := by
      intro w i z hzLo hzHi
      have hL : ((w * (2 * q) + 2 * i : ℕ) : ℝ) / ((400 * (2 * q) : ℕ) : ℝ) =
          ((w * q + i : ℕ) : ℝ) / ((400 * q : ℕ) : ℝ) := by push_cast; field_simp [hqR.ne']
      have hR : ((w * (2 * q) + (2 * i + 1) + 1 : ℕ) : ℝ) / ((400 * (2 * q) : ℕ) : ℝ) =
          ((w * q + i + 1 : ℕ) : ℝ) / ((400 * q : ℕ) : ℝ) := by push_cast; field_simp [hqR.ne'] <;> ring
      by_cases hMid : z < ((w * (2 * q) + 2 * i + 1 : ℕ) : ℝ) / ((400 * (2 * q) : ℕ) : ℝ)
      · exact Or.inl ⟨hL ▸ hzLo, hMid⟩
      · have hGe : ((w * (2 * q) + (2 * i + 1) : ℕ) : ℝ) / ((400 * (2 * q) : ℕ) : ℝ) ≤ z := by
          rw [← Nat.add_assoc]; exact le_of_not_gt hMid
        exact Or.inr ⟨hGe, hR ▸ hzHi⟩
    have h2q : 0 < 2 * q := by omega
    rcases splitCoord u ia x hxLo hxHi with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ <;>
      rcases splitCoord v ib y hyLo hyHi with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
    · rcases ih00 h2q (by omega) (by omega) hx0 hx1 hy0 hy1 with ⟨lf, hMem, hRest⟩ | ⟨lf, hMem, hRest⟩
      · exact Or.inl ⟨lf, by simp only [HybridQuadCert.bradyLeaves, List.mem_append, hMem, true_or], hRest⟩
      · exact Or.inr ⟨lf, by simp only [HybridQuadCert.pureLeaves, List.mem_append, hMem, true_or], hRest⟩
    · rcases ih01 h2q (by omega) (by omega) hx0 hx1 hy0 hy1 with ⟨lf, hMem, hRest⟩ | ⟨lf, hMem, hRest⟩
      · exact Or.inl ⟨lf, by simp only [HybridQuadCert.bradyLeaves, List.mem_append, hMem, true_or, or_true], hRest⟩
      · exact Or.inr ⟨lf, by simp only [HybridQuadCert.pureLeaves, List.mem_append, hMem, true_or, or_true], hRest⟩
    · rcases ih10 h2q (by omega) (by omega) hx0 hx1 hy0 hy1 with ⟨lf, hMem, hRest⟩ | ⟨lf, hMem, hRest⟩
      · exact Or.inl ⟨lf, by simp only [HybridQuadCert.bradyLeaves, List.mem_append, hMem, true_or, or_true], hRest⟩
      · exact Or.inr ⟨lf, by simp only [HybridQuadCert.pureLeaves, List.mem_append, hMem, true_or, or_true], hRest⟩
    · rcases ih11 h2q (by omega) (by omega) hx0 hx1 hy0 hy1 with ⟨lf, hMem, hRest⟩ | ⟨lf, hMem, hRest⟩
      · exact Or.inl ⟨lf, by simp only [HybridQuadCert.bradyLeaves, List.mem_append, hMem, or_true], hRest⟩
      · exact Or.inr ⟨lf, by simp only [HybridQuadCert.pureLeaves, List.mem_append, hMem, or_true], hRest⟩

/-- Single-band accumulation over an array of `DirectBradyLeaf`s: runs `directSino` ONCE per orientation! -/
def directAccumBand (grid : Array ℕ) (leaves : Array DirectBradyLeaf) (q : ℕ) (scores : Array ℕ) : Array ℕ :=
  let s0 := directSino grid 0 q
  let s1 := directSino grid 1 q
  let s2 := directSino grid 2 q
  let s3 := directSino grid 3 q
  let m := mulQ32 q
  Array.ofFn (n := leaves.size) fun i =>
    let lf := leaves[i]
    let c0 := directLeafDirSlopes s0 0 q lf.qsub lf.u lf.v lf.ia lf.ib
    let c1 := directLeafDirSlopes s1 1 q lf.qsub lf.u lf.v lf.ia lf.ib
    let c2 := directLeafDirSlopes s2 2 q lf.qsub lf.u lf.v lf.ia lf.ib
    let c3 := directLeafDirSlopes s3 3 q lf.qsub lf.u lf.v lf.ia lf.ib
    scores.getD i.1 0 + m * (c0 + c1 + c2 + c3)

def directTotalScoresAux (grid : Array ℕ) (leaves : Array DirectBradyLeaf) : ℕ → Array ℕ → Array ℕ
  | 0, acc => acc
  | n + 1, acc => directAccumBand grid leaves n (directTotalScoresAux grid leaves n acc)

/-- Single-pass total Q32 Brady score array across ALL 32 bands for an arbitrary array of leaves! -/
def directTotalScores (grid : Array ℕ) (leaves : Array DirectBradyLeaf) : Array ℕ :=
  directTotalScoresAux grid leaves 32 (Array.replicate leaves.size 0)

private lemma directTotalScoresAux_getD (grid : Array ℕ) (leaves : Array DirectBradyLeaf)
    (i : Fin leaves.size) : ∀ n,
    (directTotalScoresAux grid leaves n (Array.replicate leaves.size 0)).getD i.1 0 =
      ∑ q ∈ Finset.range n,
        let lf := leaves[i]
        mulQ32 q *
          (directLeafDirSlopes (directSino grid 0 q) 0 q lf.qsub lf.u lf.v lf.ia lf.ib +
           directLeafDirSlopes (directSino grid 1 q) 1 q lf.qsub lf.u lf.v lf.ia lf.ib +
           directLeafDirSlopes (directSino grid 2 q) 2 q lf.qsub lf.u lf.v lf.ia lf.ib +
           directLeafDirSlopes (directSino grid 3 q) 3 q lf.qsub lf.u lf.v lf.ia lf.ib)
  | 0 => by
    unfold directTotalScoresAux Array.getD
    simp [i.2]
  | n + 1 => by
    unfold directTotalScoresAux directAccumBand
    rw [array_getD_ofFn]
    simp only [i.2, ↓reduceDIte]
    rw [directTotalScoresAux_getD grid leaves i n, Finset.sum_range_succ]

/-- Direct-sinogram Q32 threshold check (identical to `bradyQ32ScalarBoundsCheck`). -/
def directScoreOk (score : ℕ) : Bool :=
  decide (3 * 1000000000 * score < 9869604401 * (511 * 32) * (400 * 10000) ^ 2 * 65536)

/-- Complete hybrid verification for checkpoint stage `sHi` and cell-certificate list `plan`:
    1. Checks `qsub ∣ 32` and `directScoreOk` on ALL `.brady` leaves in a single 32-band forward pass;
    2. Checks `pureCheckQuadCert` on ALL `.pureLeaf` leaves! -/
def directCheckCheckpoint (sHi : ℕ) (plan : List (ℕ × ℕ × HybridQuadCert)) : Bool :=
  let grid := gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid sHi)
  let bradyList := plan.flatMap fun c => c.2.2.bradyLeaves c.1 c.2.1 1 0 0
  let pureList := plan.flatMap fun c => c.2.2.pureLeaves c.1 c.2.1 1 0 0
  let bArr := bradyList.toArray
  let divOk := bArr.all fun lf => decide (lf.qsub ∣ 32)
  if !divOk then false
  else
    let scores := directTotalScores grid bArr
    let bradyOk := (List.range bArr.size).all fun i => directScoreOk (scores.getD i 0)
    if !bradyOk then false
    else
      if pureList.isEmpty then true
      else
        let gridT := gridTreeToArray 400 (CanonicalPhase2Grid.stageGridT sHi)
        pureList.all fun lf =>
          pureCheckQuadCert grid gridT 400 10000 lf.qsub (lf.u * lf.qsub + lf.ia) (lf.v * lf.qsub + lf.ib)
            (.leaf lf.nS)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- **MASTER PURE-KERNEL HYBRID CHECKPOINT SOUNDNESS THEOREM**:
    If `directCheckCheckpoint sHi plan = true`, then for EVERY `(u, v, cert) ∈ plan` (`u, v < 400`)
    and EVERY stage `s ≤ sHi`, EVERY point `(x, y) ∈ [u/400, (u+1)/400) × [v/400, (v+1)/400)`
    satisfies `alphaRho (rhoTildeStageActual s) x y < 1 - certEps0`! -/
theorem alphaRho_scaled_stage_lt_of_directCheckCheckpoint
    {s sHi u v : ℕ} (hs : s ≤ sHi) (hu : u < 400) (hv : v < 400)
    {plan : List (ℕ × ℕ × HybridQuadCert)} {cert : HybridQuadCert}
    (hMem : (u, v, cert) ∈ plan)
    (hOk : directCheckCheckpoint sHi plan = true)
    {x y : ℝ}
    (hxLo : (u : ℝ) / 400 ≤ x) (hxHi : x < ((u : ℝ) + 1) / 400)
    (hyLo : (v : ℝ) / 400 ≤ y) (hyHi : y < ((v : ℝ) + 1) / 400) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y <
        1 - certEps0 := by
  unfold directCheckCheckpoint at hOk
  dsimp only at hOk
  set grid := gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid sHi)
  set bradyList := plan.flatMap fun c => c.2.2.bradyLeaves c.1 c.2.1 1 0 0
  set pureList := plan.flatMap fun c => c.2.2.pureLeaves c.1 c.2.1 1 0 0
  set bArr := bradyList.toArray
  have hDivOk : (bArr.all fun lf => decide (lf.qsub ∣ 32)) = true := by
    cases h : (bArr.all fun lf => decide (lf.qsub ∣ 32))
    · rw [h] at hOk; simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hOk
    · rfl
  rw [hDivOk] at hOk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
  have hBradyOk : ((List.range bArr.size).all fun i => directScoreOk ((directTotalScores grid bArr).getD i 0)) = true := by
    cases h : ((List.range bArr.size).all fun i => directScoreOk ((directTotalScores grid bArr).getD i 0))
    · rw [h] at hOk; simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hOk
    · rfl
  rw [hBradyOk] at hOk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
  have hGrid : ∀ a < 400, ∀ b < 400, grid[a * 400 + b]! = CanonicalPhase2Grid.stageCell sHi a b := by
    intro a ha b hb
    dsimp only [grid]
    rw [gridTreeToArray_get _ ha hb, CanonicalPhase2Grid.stageGrid_get _ _ _ (by omega) (by omega)]
  rcases exists_hybridLeaf_contains cert (q := 1) (ia := 0) (ib := 0) (u := u) (v := v)
      (by decide) (by decide) (by decide)
      (by simpa only [Nat.mul_one, Nat.add_zero, Nat.cast_ofNat] using hxLo)
      (by simpa only [Nat.mul_one, Nat.add_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hxHi)
      (by simpa only [Nat.mul_one, Nat.add_zero, Nat.cast_ofNat] using hyLo)
      (by simpa only [Nat.mul_one, Nat.add_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hyHi)
    with ⟨lf, hLfMem, hU, hV, hqPos, hia, hib, hX, hY⟩ | ⟨lf, hLfMem, hU, hV, hqPos, hia, hib, hBox⟩
  · -- Case 1: Certified via single-pass direct-sinogram Q32 Brady!
    have hInList : lf ∈ bradyList := List.mem_flatMap.mpr ⟨(u, v, cert), hMem, hLfMem⟩
    rcases List.getElem_of_mem hInList with ⟨idx, hIdxLt, hGetEq⟩
    have hIdxArr : idx < bArr.size := by simpa [bArr] using hIdxLt
    have hArrEq : bArr[idx] = lf := by simpa [bArr] using hGetEq
    have hArrEqFin : bArr[(⟨idx, hIdxArr⟩ : Fin bArr.size)] = lf := hArrEq
    have hDiv : lf.qsub ∣ 32 := by
      have hA := Array.all_eq_true.mp hDivOk idx hIdxArr
      rw [hArrEq] at hA; exact of_decide_eq_true hA
    have hScOk : directScoreOk ((directTotalScores grid bArr).getD idx 0) = true :=
      List.all_eq_true.mp hBradyOk idx (List.mem_range.mpr hIdxArr)
    have hScEq : (directTotalScores grid bArr).getD idx 0 =
        ∑ q ∈ Finset.range 32, mulQ32 q *
          (bradyQ32StageScalarSlopes sHi lf.qsub lf.u lf.v lf.ia lf.ib q 0 0 512 +
           bradyQ32StageScalarSlopes sHi lf.qsub lf.u lf.v lf.ia lf.ib q 1 0 512 +
           bradyQ32StageScalarSlopes sHi lf.qsub lf.u lf.v lf.ia lf.ib q 2 0 512 +
           bradyQ32StageScalarSlopes sHi lf.qsub lf.u lf.v lf.ia lf.ib q 3 0 512) := by
      unfold directTotalScores
      rw [directTotalScoresAux_getD grid bArr ⟨idx, hIdxArr⟩ 32]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqLt : q < 32 := Finset.mem_range.mp hq
      dsimp only
      rw [hArrEqFin,
        directLeafDirSlopes_eq_stageScalarSlopes sHi grid hGrid 0 hqLt,
        directLeafDirSlopes_eq_stageScalarSlopes sHi grid hGrid 1 hqLt,
        directLeafDirSlopes_eq_stageScalarSlopes sHi grid hGrid 2 hqLt,
        directLeafDirSlopes_eq_stageScalarSlopes sHi grid hGrid 3 hqLt]
    let upper : ℕ → Fin 4 → ℕ := fun q d => bradyQ32StageScalarSlopes sHi lf.qsub lf.u lf.v lf.ia lf.ib q d 0 512
    have hUpperCheck : bradyQ32ScalarBoundsCheck upper = true := by
      have hListEq : ∀ (f : ℕ → ℕ) (m : ℕ),
          ((List.range m).map (fun i => f (0 + i))).sum = ∑ k ∈ Finset.range m, f k := by
        intro f m; induction m with
        | zero => simp
        | succ m ih =>
            simp only [Nat.zero_add] at ih ⊢
            simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
              List.sum_cons, List.sum_nil, Nat.add_zero, Finset.sum_range_succ, ih]
      change decide (3 * 1000000000 *
        ((List.range 32).map (fun i => mulQ32 (0 + i) *
          (upper (0 + i) 0 + upper (0 + i) 1 + upper (0 + i) 2 + upper (0 + i) 3))).sum <
        9869604401 * (511 * 32) * (400 * 10000) ^ 2 * 65536) = true
      rw [hListEq (fun q => mulQ32 q * (upper q 0 + upper q 1 + upper q 2 + upper q 3)) 32]
      rw [← hScEq]
      exact hScOk
    rw [← hU] at hu hX
    rw [← hV] at hv hY
    exact alphaRho_scaled_stage_lt_of_bradyQ32ScalarBounds hs hqPos hDiv hu hv hia hib
      (fun q _ d => le_rfl) hUpperCheck hX.1 hX.2 hY.1 hY.2
  · -- Case 2: Certified via exact `QuadtreeBridge.pureCheckQuadCert`!
    have hInPure : lf ∈ pureList := List.mem_flatMap.mpr ⟨(u, v, cert), hMem, hLfMem⟩
    have hNotEmpty : pureList.isEmpty = false := by
      cases hp : pureList with
      | nil => rw [hp] at hInPure; simp at hInPure
      | cons _ _ => rfl
    rw [hNotEmpty] at hOk
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    have hPureLeafOk := List.all_eq_true.mp hOk lf hInPure
    apply alphaRho_scaled_stage_lt_one_sub_certEps0_of_checkpoint hs
    rw [← hU, ← hV] at hBox
    exact alphaRho_gridDensity_lt_one_of_pureQuadCert (by decide) (by decide)
      grid (gridTreeToArray 400 (CanonicalPhase2Grid.stageGridT sHi))
      (CanonicalPhase2Grid.stageGrid_transpose sHi) (.leaf lf.nS) lf.qsub
      (lf.u * lf.qsub + lf.ia) (lf.v * lf.qsub + lf.ib) hqPos hPureLeafOk hBox

/-- **MASTER PHASE-2 CLOSURE THEOREM (`alphaRho_phase2_lt_of_directHybridCheckpoints`)**:
    Given a checkpoint assignment `ckpt : ℕ → ℕ` (`s ≤ ckpt s`) and per-checkpoint plans
    `plan : ℕ → List (ℕ × ℕ × HybridQuadCert)` covering all active Phase-2 cells, passing
    `directCheckCheckpoint` on all checkpoints proves `hPhase2Cert` with ZERO extra axioms! -/
theorem alphaRho_phase2_lt_of_directHybridCheckpoints
    (ckpt : ℕ → ℕ) (plan : ℕ → List (ℕ × ℕ × HybridQuadCert))
    (hMono : ∀ s < 594, s ≤ ckpt s)
    (hCover : ∀ s < 594, ∀ u < 400, ∀ v < 400,
      150 ≤ u → gridTreeGet certStageGrid u v = s + 1 →
      ∃ cert, (u, v, cert) ∈ plan (ckpt s))
    (hCheck : ∀ s < 594, directCheckCheckpoint (ckpt s) (plan (ckpt s)) = true)
    (s : ℕ) (hs : s < 594) (u : ℕ) (hu : u < 400) (v : ℕ) (hv : v < 400)
    (hPhase : 150 ≤ u) (hStage : gridTreeGet certStageGrid u v = s + 1)
    (x y : ℝ)
    (hxLo : (u : ℝ) / 400 ≤ x) (hxHi : x < ((u : ℝ) + 1) / 400)
    (hyLo : (v : ℝ) / 400 ≤ y) (hyHi : y < ((v : ℝ) + 1) / 400) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y <
        1 - certEps0 := by
  obtain ⟨cert, hMem⟩ := hCover s hs u hu v hv hPhase hStage
  exact alphaRho_scaled_stage_lt_of_directCheckCheckpoint
    (hMono s hs) hu hv hMem (hCheck s hs) hxLo hxHi hyLo hyHi

end NoThreeInLine.Continuum
