import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Analytic.MobiusSmooth
import NoThreeInLine.Closure.ConcretePaperProcess

/-!
# Concrete Micro-Cell Partition & `D₀`-Character Cancellation (`ConcreteMicroSubcell`)

Constructs the concrete `m × m` micro-square refinement `MicroSubCell R0 m` of every
Section 4.1 `PaperRefinedCell R0` (`h_n = 1 / m ≈ n^{-η₁/3}`), and proves all discrete
geometric and additive-character properties needed by the `E_glo` ensemble (`ConcreteGloEgloInst`):
1. **Exact Disjoint Partition (`biUnion_microSubCellPts_eq_cell`, `sum_microSubCellPts_eq_cell`)**:
   Every refined cell `paperRefinedCellPts hn R0 M_dir c` is partitioned EXACTLY and disjointly
   into `microSubCellPts hn R0 M_dir hm ⟨c, i, j⟩` (`(i, j) : Fin m × Fin m`).
2. **Diameter, Cardinality & Band-1 Line Intersections**:
   - `microSubCellPts_diamSq_le`: `distSq2 (u/n) (v/n) ≤ 2 / m²` (`diam(B) ≤ √2 / m`);
   - `microSubCellPts_card_le`: `|B_pts| ≤ (n / m + 1)²`;
   - `microSubCellPts_band1Line_inter_le`: `|B_pts ∩ L| ≤ n / m + 1` for every primitive Band-1 line `L`.
3. **Exact `D₀`-Character Complete-Block Cancellation (`char_sum_norm_le_boundaryPts`,
   `microSubCell_char_sum_norm_le`)**:
   Using `Analytic.complete_block_char_sum_zero` (`MobiusSmooth.lean`), every complete `D₀ × D₀`
   residue block contained inside `B_pts` sums to `0` for every nontrivial character
   `addChar2D D₀ a` (`¬ (D₀ ∣ a.1 ∧ D₀ ∣ a.2)`), leaving strictly `O((1 + D) * D₀ * (n / m + D₀))`
   boundary lattice points!
4. **Active Micro-Cell Count & Total Area Scale (`card_nonempty_microSubCells_in_cell_le`)**:
   Purely discrete interior + boundary-line counting shows that the number of nonempty micro-cells
   `B ⊆ c` satisfies `#{nonempty B ⊆ c} * (n / m)² ≤ |c_pts| + O((1 + D) * m * (n / m)²)` —
   zero sliver pathology and zero measure-theoretic triangulation needed!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Process NoThreeInLine.Analytic

/-! ### 1. Concrete `m × m` Micro-Square Refinement of `PaperRefinedCell R0` -/

/-- A concrete micro-cell `B = (c, i, j)` inside refined cell `c : PaperRefinedCell R0`
    and `m × m` micro-square `(i, j) : Fin m × Fin m`. -/
@[ext]
structure MicroSubCell (R0 m : ℕ) where
  cell : PaperRefinedCell R0
  ix : Fin m
  iy : Fin m

/-- Exact `m × m` micro-square index `(⌊m u₁ / n⌋, ⌊m u₂ / n⌋) ∈ Fin m × Fin m` of lattice site `u`. -/
def microSquareOfPt {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (u : Fin n × Fin n) : Fin m × Fin m :=
  (⟨(m * u.1.1) / n, (Nat.div_lt_iff_lt_mul hn).mpr (Nat.mul_lt_mul_of_pos_left u.1.2 hm)⟩,
   ⟨(m * u.2.1) / n, (Nat.div_lt_iff_lt_mul hn).mpr (Nat.mul_lt_mul_of_pos_left u.2.2 hm)⟩)

/-- Lattice points belonging to micro-square `(i, j) : Fin m × Fin m`. -/
def microSquarePts {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (i j : Fin m) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun u => microSquareOfPt hn hm u = (i, j)

/-- Exact micro-cell assignment of a lattice point `u ∈ [0, n)²`. -/
noncomputable def microSubCellOfPt {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (u : Fin n × Fin n) : MicroSubCell R0 m :=
  let sq := microSquareOfPt hn hm u
  ⟨paperRefinedCellOfPt hn R0 M_dir u, sq.1, sq.2⟩

/-- Lattice points belonging to concrete micro-cell `B : MicroSubCell R0 m`. -/
noncomputable def microSubCellPts {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (B : MicroSubCell R0 m) : Finset (Fin n × Fin n) :=
  (paperRefinedCellPts hn R0 M_dir B.cell).filter fun u => microSquareOfPt hn hm u = (B.ix, B.iy)

lemma mem_microSubCellPts_iff {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (B : MicroSubCell R0 m) (u : Fin n × Fin n) :
    u ∈ microSubCellPts hn R0 M_dir hm B ↔
      u ∈ paperRefinedCellPts hn R0 M_dir B.cell ∧ microSquareOfPt hn hm u = (B.ix, B.iy) := by
  unfold microSubCellPts; rw [Finset.mem_filter]

lemma mem_microSubCellPts_iff_eq_ofPt {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (B : MicroSubCell R0 m) (u : Fin n × Fin n) :
    u ∈ microSubCellPts hn R0 M_dir hm B ↔ microSubCellOfPt hn R0 M_dir hm u = B := by
  rw [mem_microSubCellPts_iff]
  unfold paperRefinedCellPts microSubCellOfPt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hc, hsq⟩
    ext
    · exact hc
    · exact congrArg (fun p : Fin m × Fin m => p.1.1) hsq
    · exact congrArg (fun p : Fin m × Fin m => p.2.1) hsq
  · intro hB
    rw [← hB]; exact ⟨rfl, rfl⟩

lemma microSubCellPts_subset_cell {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (B : MicroSubCell R0 m) :
    microSubCellPts hn R0 M_dir hm B ⊆ paperRefinedCellPts hn R0 M_dir B.cell :=
  Finset.filter_subset _ _

lemma microSubCellPts_subset_square {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (B : MicroSubCell R0 m) :
    microSubCellPts hn R0 M_dir hm B ⊆ microSquarePts hn hm B.ix B.iy := by
  intro u hu
  rw [mem_microSubCellPts_iff] at hu
  unfold microSquarePts; rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ u, hu.2⟩

lemma microSubCellPts_disjoint {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    {B₁ B₂ : MicroSubCell R0 m} (hNe : B₁ ≠ B₂) :
    Disjoint (microSubCellPts hn R0 M_dir hm B₁) (microSubCellPts hn R0 M_dir hm B₂) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  rw [mem_microSubCellPts_iff_eq_ofPt] at h1 h2
  exact hNe (h1.symm.trans h2)

/-- Exact disjoint union partition of `paperRefinedCellPts hn R0 M_dir c` by `Fin m × Fin m`. -/
theorem biUnion_microSubCellPts_eq_cell {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (c : PaperRefinedCell R0) :
    ((Finset.univ : Finset (Fin m × Fin m)).biUnion fun ij =>
      microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) = paperRefinedCellPts hn R0 M_dir c := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_microSubCellPts_iff]
  exact ⟨fun ⟨_, hc, _⟩ => hc, fun hc => ⟨microSquareOfPt hn hm u, hc, rfl⟩⟩

/-- Exact weighted-sum partition across the `m²` micro-cells inside refined cell `c`. -/
theorem sum_microSubCellPts_eq_cell {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (c : PaperRefinedCell R0) (f : Fin n × Fin n → ℝ) :
    (∑ ij : Fin m × Fin m, ∑ u ∈ microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩, f u) =
      ∑ u ∈ paperRefinedCellPts hn R0 M_dir c, f u := by
  rw [← biUnion_microSubCellPts_eq_cell hn R0 M_dir hm c]
  symm
  refine Finset.sum_biUnion fun ij₁ _ ij₂ _ hNe => microSubCellPts_disjoint hn R0 M_dir hm ?_
  intro hEq; apply hNe
  exact Prod.ext (congrArg MicroSubCell.ix hEq) (congrArg MicroSubCell.iy hEq)

/-- Exact open-set / subset cardinality partition across micro-cells of refined cell `c`. -/
theorem sum_inter_microSubCellPts_card {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (c : PaperRefinedCell R0) (S : Finset (Fin n × Fin n)) :
    (∑ ij : Fin m × Fin m, (S ∩ microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card) =
      (S ∩ paperRefinedCellPts hn R0 M_dir c).card := by
  have hU : (S ∩ paperRefinedCellPts hn R0 M_dir c) =
      (Finset.univ : Finset (Fin m × Fin m)).biUnion fun ij =>
        S ∩ microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩ := by
    rw [← biUnion_microSubCellPts_eq_cell hn R0 M_dir hm c, Finset.inter_biUnion]
  rw [hU, Finset.card_biUnion]
  intro ij₁ _ ij₂ _ hNe
  exact (microSubCellPts_disjoint hn R0 M_dir hm fun hEq =>
    hNe (Prod.ext (congrArg MicroSubCell.ix hEq) (congrArg MicroSubCell.iy hEq))).mono
    Finset.inter_subset_right Finset.inter_subset_right

/-- Finite set of all `MicroSubCell R0 m` whose parent cell belongs to `paperRefinedCellFinset R0 M_dir`. -/
noncomputable def microSubCellFinset (R0 M_dir m : ℕ) : Finset (MicroSubCell R0 m) :=
  (paperRefinedCellFinset R0 M_dir ×ˢ (Finset.univ : Finset (Fin m × Fin m))).image
    fun p => ⟨p.1, p.2.1, p.2.2⟩

lemma card_microSubCellFinset (R0 M_dir m : ℕ) :
    (microSubCellFinset R0 M_dir m).card = (paperRefinedCellFinset R0 M_dir).card * m ^ 2 := by
  unfold microSubCellFinset
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  · rintro ⟨c₁, i₁, j₁⟩ ⟨c₂, i₂, j₂⟩ h
    have hc := congrArg MicroSubCell.cell h
    have hi := congrArg MicroSubCell.ix h
    have hj := congrArg MicroSubCell.iy h
    dsimp only at hc hi hj
    exact Prod.ext hc (Prod.ext hi hj)

/-! ### 2. Exact Coordinate Interval, Diameter, Cardinality & Band-1 Line Bounds -/

/-- Exact 1D lattice interval characterization of `(m * x) / n = i`. -/
lemma microCoord_bounds {n m : ℕ} (hn : 0 < n) (_hm : 0 < m) {x : ℕ} {i : Fin m}
    (hx : (m * x) / n = i.1) :
    i.1 * n ≤ m * x ∧ m * x < (i.1 + 1) * n := by
  have h1 : (m * x) / n * n ≤ m * x := Nat.div_mul_le_self (m * x) n
  have h2 : m * x < ((m * x) / n + 1) * n := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add hn
  rw [hx] at h1 h2; exact ⟨h1, h2⟩

/-- Exact real interval containment: every `u ∈ microSquarePts hn hm i j` has
    `u₁/n ∈ [i/m, (i+1)/m)` and `u₂/n ∈ [j/m, (j+1)/m)`. -/
lemma mem_microSquarePts_real_bounds {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {i j : Fin m} {u : Fin n × Fin n} (hu : u ∈ microSquarePts hn hm i j) :
    ((i.1 : ℝ) / (m : ℝ) ≤ (u.1.1 : ℝ) / (n : ℝ) ∧
     (u.1.1 : ℝ) / (n : ℝ) < ((i.1 : ℝ) + 1) / (m : ℝ)) ∧
    ((j.1 : ℝ) / (m : ℝ) ≤ (u.2.1 : ℝ) / (n : ℝ) ∧
     (u.2.1 : ℝ) / (n : ℝ) < ((j.1 : ℝ) + 1) / (m : ℝ)) := by
  unfold microSquarePts at hu; rw [Finset.mem_filter] at hu
  have h1 := microCoord_bounds hn hm (congrArg (fun p : Fin m × Fin m => p.1.1) hu.2)
  have h2 := microCoord_bounds hn hm (congrArg (fun p : Fin m × Fin m => p.2.1) hu.2)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hStep : ∀ (a k : ℕ), k * n ≤ m * a → m * a < (k + 1) * n →
      (k : ℝ) / (m : ℝ) ≤ (a : ℝ) / (n : ℝ) ∧ (a : ℝ) / (n : ℝ) < ((k : ℝ) + 1) / (m : ℝ) := by
    intro a k hlo hhi
    have hloR : (k : ℝ) * (n : ℝ) ≤ (m : ℝ) * (a : ℝ) := by exact_mod_cast hlo
    have hhiR : (m : ℝ) * (a : ℝ) < ((k : ℝ) + 1) * (n : ℝ) := by exact_mod_cast hhi
    exact ⟨(div_le_div_iff₀ hmPos hnPos).mpr (by linarith only [hloR]),
           (div_lt_div_iff₀ hnPos hmPos).mpr (by linarith only [hhiR])⟩
  exact ⟨hStep u.1.1 i.1 h1.1 h1.2, hStep u.2.1 j.1 h2.1 h2.2⟩

/-- **Exact Micro-Cell Diameter Bound (`diam(B) ≤ √2 / m`)**:
    For every `u, v ∈ microSubCellPts hn R0 M_dir hm B`, the squared rescaled Euclidean distance
    is at most `2 / m²`. -/
theorem microSubCellPts_diamSq_le {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (B : MicroSubCell R0 m) {u v : Fin n × Fin n}
    (hu : u ∈ microSubCellPts hn R0 M_dir hm B) (hv : v ∈ microSubCellPts hn R0 M_dir hm B) :
    ((u.1.1 : ℝ) / (n : ℝ) - (v.1.1 : ℝ) / (n : ℝ)) ^ 2 +
      ((u.2.1 : ℝ) / (n : ℝ) - (v.2.1 : ℝ) / (n : ℝ)) ^ 2 ≤ 2 / ((m : ℝ) ^ 2) := by
  have hU := mem_microSquarePts_real_bounds hn hm (microSubCellPts_subset_square hn R0 M_dir hm B hu)
  have hV := mem_microSquarePts_real_bounds hn hm (microSubCellPts_subset_square hn R0 M_dir hm B hv)
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hDx : |(u.1.1 : ℝ) / (n : ℝ) - (v.1.1 : ℝ) / (n : ℝ)| ≤ 1 / (m : ℝ) := by
    rw [abs_le]; constructor
    · have : ((B.ix.1 : ℝ) + 1) / (m : ℝ) - (B.ix.1 : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by ring
      linarith only [hU.1.1, hV.1.2, this]
    · have : ((B.ix.1 : ℝ) + 1) / (m : ℝ) - (B.ix.1 : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by ring
      linarith only [hU.1.2, hV.1.1, this]
  have hDy : |(u.2.1 : ℝ) / (n : ℝ) - (v.2.1 : ℝ) / (n : ℝ)| ≤ 1 / (m : ℝ) := by
    rw [abs_le]; constructor
    · have : ((B.iy.1 : ℝ) + 1) / (m : ℝ) - (B.iy.1 : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by ring
      linarith only [hU.2.1, hV.2.2, this]
    · have : ((B.iy.1 : ℝ) + 1) / (m : ℝ) - (B.iy.1 : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by ring
      linarith only [hU.2.2, hV.2.1, this]
  have hSx : ((u.1.1 : ℝ) / (n : ℝ) - (v.1.1 : ℝ) / (n : ℝ)) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hDx 2
  have hSy : ((u.2.1 : ℝ) / (n : ℝ) - (v.2.1 : ℝ) / (n : ℝ)) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hDy 2
  have hEq : (1 / (m : ℝ)) ^ 2 + (1 / (m : ℝ)) ^ 2 = 2 / ((m : ℝ) ^ 2) := by ring
  linarith only [hSx, hSy, hEq]

/-- Number of natural integers `x` satisfying `i * n ≤ m * x < (i + 1) * n` is at most `n / m + 1`
    and at least `n / m`. -/
lemma microCoord_card_bounds {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (i : Fin m) :
    let S := (Finset.univ : Finset (Fin n)).filter fun x => (m * x.1) / n = i.1
    n / m ≤ S.card ∧ S.card ≤ n / m + 1 := by
  intro S
  let lo : ℕ := (i.1 * n + m - 1) / m
  let hi : ℕ := ((i.1 + 1) * n + m - 1) / m
  have hMemIff : ∀ x : Fin n, x ∈ S ↔ lo ≤ x.1 ∧ x.1 < hi := fun x => by
    dsimp only [S]; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    constructor
    · intro hEq
      have hb := microCoord_bounds hn hm hEq
      have h1 : lo ≤ x.1 := by
        dsimp only [lo]
        exact (Nat.div_le_iff_le_mul_add_pred hm).mpr (by omega)
      have h2 : x.1 < hi := by
        dsimp only [hi]
        have hLt : (x.1 + 1) * m ≤ (i.1 + 1) * n + m - 1 := by
          have : m * x.1 + 1 ≤ (i.1 + 1) * n := hb.2
          have : (x.1 + 1) * m = m * x.1 + m := by ring
          omega
        exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hm).mpr hLt)
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have hLo : i.1 * n ≤ m * x.1 := by
        have hMul : lo * m ≤ x.1 * m := Nat.mul_le_mul_right m h1
        have hDiv : i.1 * n ≤ lo * m := by
          dsimp only [lo]
          have := Nat.lt_div_mul_add (a := i.1 * n + m - 1) hm
          omega
        rw [Nat.mul_comm x.1 m] at hMul; omega
      have hHi : m * x.1 < (i.1 + 1) * n := by
        have hLt : x.1 + 1 ≤ hi := h2
        have hMul : (x.1 + 1) * m ≤ hi * m := Nat.mul_le_mul_right m hLt
        have hDiv : hi * m ≤ (i.1 + 1) * n + m - 1 := Nat.div_mul_le_self _ m
        have hExp : (x.1 + 1) * m = m * x.1 + m := by ring
        omega
      have hDivLo : i.1 ≤ (m * x.1) / n := (Nat.le_div_iff_mul_le hn).mpr hLo
      have hDivHi : (m * x.1) / n < i.1 + 1 := (Nat.div_lt_iff_lt_mul hn).mpr hHi
      omega
  have hHiLeN : hi ≤ n := by
    dsimp only [hi]
    have hMul : (i.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n i.2
    have hSub : (i.1 + 1) * n + m - 1 = (i.1 + 1) * n + (m - 1) := by omega
    exact (Nat.div_le_iff_le_mul_add_pred hm).mpr (by omega)
  have hLoLeHi : lo ≤ hi := by
    dsimp only [lo, hi]
    exact Nat.div_le_div_right (by have : i.1 * n ≤ (i.1 + 1) * n := Nat.mul_le_mul_right n (Nat.le_succ _); omega)
  have hCardEq : S.card = hi - lo := by
    have hBij : S.card = (Finset.Ico lo hi).card := by
      refine Finset.card_bij (fun x _ => x.1)
        (fun x hx => Finset.mem_Ico.mpr ((hMemIff x).mp hx))
        (fun x₁ _ x₂ _ h => Fin.ext h)
        (fun y hy => ⟨⟨y, lt_of_lt_of_le (Finset.mem_Ico.mp hy).2 hHiLeN⟩,
          (hMemIff _).mpr (Finset.mem_Ico.mp hy), rfl⟩)
    rw [hBij, Nat.card_Ico]
  rw [hCardEq]
  have hNumDiff : ((i.1 + 1) * n + m - 1) = (i.1 * n + m - 1) + n := by
    have : (i.1 + 1) * n = i.1 * n + n := by ring
    omega
  have hDivMod1 := Nat.div_add_mod (i.1 * n + m - 1) m
  have hDivMod2 := Nat.div_add_mod ((i.1 + 1) * n + m - 1) m
  have hDivModN := Nat.div_add_mod n m
  have hMod1 := Nat.mod_lt (i.1 * n + m - 1) hm
  have hMod2 := Nat.mod_lt ((i.1 + 1) * n + m - 1) hm
  have hModN := Nat.mod_lt n hm
  have hEqM : m * hi + ((i.1 + 1) * n + m - 1) % m =
      m * (lo + n / m) + ((i.1 * n + m - 1) % m + n % m) := by
    dsimp only [lo, hi]
    have hExp : m * ((i.1 * n + m - 1) / m + n / m) =
        m * ((i.1 * n + m - 1) / m) + m * (n / m) := by ring
    omega
  have hLoBd : lo + n / m ≤ hi := by
    by_contra hGt; push Not at hGt
    have h1 : m * (hi + 1) ≤ m * (lo + n / m) := Nat.mul_le_mul_left m hGt
    have h2 : m * (hi + 1) = m * hi + m := by ring
    omega
  have hHiBd : hi ≤ lo + n / m + 1 := by
    by_contra hGt; push Not at hGt
    have h1 : m * (lo + n / m + 2) ≤ m * hi := Nat.mul_le_mul_left m hGt
    have h2 : m * (lo + n / m + 2) = m * (lo + n / m) + 2 * m := by ring
    omega
  omega

/-- Exact cardinality bounds for every discrete `m × m` micro-square:
    `(n / m)² ≤ (microSquarePts hn hm i j).card ≤ (n / m + 1)²`. -/
theorem microSquarePts_card_bounds {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (i j : Fin m) :
    (n / m) ^ 2 ≤ (microSquarePts hn hm i j).card ∧
      (microSquarePts hn hm i j).card ≤ (n / m + 1) ^ 2 := by
  let Sx := (Finset.univ : Finset (Fin n)).filter fun x => (m * x.1) / n = i.1
  let Sy := (Finset.univ : Finset (Fin n)).filter fun y => (m * y.1) / n = j.1
  have hEqProd : microSquarePts hn hm i j = Sx ×ˢ Sy := by
    ext ⟨x, y⟩
    simp only [microSquarePts, microSquareOfPt, Sx, Sy, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff]
  rw [hEqProd, Finset.card_product]
  have hx := microCoord_card_bounds hn hm i
  have hy := microCoord_card_bounds hn hm j
  rw [sq, sq]
  exact ⟨Nat.mul_le_mul hx.1 hy.1, Nat.mul_le_mul hx.2 hy.2⟩

/-- **Micro-Cell Cardinality Cap**: `(microSubCellPts hn R0 M_dir hm B).card ≤ (n / m + 1)²`. -/
theorem microSubCellPts_card_le {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (B : MicroSubCell R0 m) :
    (microSubCellPts hn R0 M_dir hm B).card ≤ (n / m + 1) ^ 2 :=
  le_trans (Finset.card_le_card (microSubCellPts_subset_square hn R0 M_dir hm B))
    (microSquarePts_card_bounds hn hm B.ix B.iy).2

/-- **Micro-Cell × Primitive Line Intersection Bound**:
    Any primitive line `latticeLinePts d b` meets `microSquarePts hn hm i j` (hence any
    `microSubCellPts ... B`) in at most `n / m + 1` points! -/
theorem microSquarePts_line_inter_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (i j : Fin m) {d : ℤ × ℤ} (hNe : d ≠ (0, 0)) (b : ℤ) :
    (microSquarePts hn hm i j ∩ latticeLinePts d b).card ≤ n / m + 1 := by
  let Sx := (Finset.univ : Finset (Fin n)).filter fun x => (m * x.1) / n = i.1
  let Sy := (Finset.univ : Finset (Fin n)).filter fun y => (m * y.1) / n = j.1
  by_cases hd1 : d.1 ≠ 0
  · -- Projection onto `x` (`Fin n`) is injective on `latticeLinePts d b`!
    have hInj : Set.InjOn Prod.fst ((microSquarePts hn hm i j ∩ latticeLinePts d b : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
      intro u hu v hv hEqX
      have hLu : d.1 * (u.2.1 : ℤ) - d.2 * (u.1.1 : ℤ) = b := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
      have hLv : d.1 * (v.2.1 : ℤ) - d.2 * (v.1.1 : ℤ) = b := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
      have hxEq : (u.1.1 : ℤ) = (v.1.1 : ℤ) := by exact_mod_cast congrArg Fin.val hEqX
      rw [hxEq] at hLu
      have hMul : d.1 * ((u.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 := by linarith only [hLu, hLv]
      have hyEq : (u.2.1 : ℤ) = (v.2.1 : ℤ) := sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hd1)
      exact Prod.ext hEqX (Fin.ext (by exact_mod_cast hyEq))
    have hSub : (microSquarePts hn hm i j ∩ latticeLinePts d b).image Prod.fst ⊆ Sx := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      have huSq := (Finset.mem_inter.mp hu).1
      unfold microSquarePts at huSq; rw [Finset.mem_filter] at huSq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg (fun p : Fin m × Fin m => p.1.1) huSq.2⟩
    calc (microSquarePts hn hm i j ∩ latticeLinePts d b).card
        = ((microSquarePts hn hm i j ∩ latticeLinePts d b).image Prod.fst).card :=
          (Finset.card_image_of_injOn hInj).symm
      _ ≤ Sx.card := Finset.card_le_card hSub
      _ ≤ n / m + 1 := (microCoord_card_bounds hn hm i).2
  · push Not at hd1
    have hd2 : d.2 ≠ 0 := fun h2 => hNe (Prod.ext hd1 h2)
    have hInj : Set.InjOn Prod.snd ((microSquarePts hn hm i j ∩ latticeLinePts d b : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
      intro u hu v hv hEqY
      have hLu : d.1 * (u.2.1 : ℤ) - d.2 * (u.1.1 : ℤ) = b := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
      have hLv : d.1 * (v.2.1 : ℤ) - d.2 * (v.1.1 : ℤ) = b := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
      have hMul : d.2 * ((u.1.1 : ℤ) - (v.1.1 : ℤ)) = 0 := by rw [hd1] at hLu hLv; linarith only [hLu, hLv]
      have hxEq : (u.1.1 : ℤ) = (v.1.1 : ℤ) := sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hd2)
      exact Prod.ext (Fin.ext (by exact_mod_cast hxEq)) hEqY
    have hSub : (microSquarePts hn hm i j ∩ latticeLinePts d b).image Prod.snd ⊆ Sy := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      have huSq := (Finset.mem_inter.mp hu).1
      unfold microSquarePts at huSq; rw [Finset.mem_filter] at huSq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg (fun p : Fin m × Fin m => p.2.1) huSq.2⟩
    calc (microSquarePts hn hm i j ∩ latticeLinePts d b).card
        = ((microSquarePts hn hm i j ∩ latticeLinePts d b).image Prod.snd).card :=
          (Finset.card_image_of_injOn hInj).symm
      _ ≤ Sy.card := Finset.card_le_card hSub
      _ ≤ n / m + 1 := (microCoord_card_bounds hn hm j).2

theorem microSubCellPts_band1Line_inter_le {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (B : MicroSubCell R0 m) (l : PaperBand1LineIdx n R0) :
    (microSubCellPts hn R0 M_dir hm B ∩ latticeLinePts l.dir l.toLatticeIntercept).card ≤ n / m + 1 :=
  le_trans (Finset.card_le_card (Finset.inter_subset_inter_right (microSubCellPts_subset_square hn R0 M_dir hm B)))
    (microSquarePts_line_inter_le hn hm B.ix B.iy l.dir_ne_zero l.toLatticeIntercept)

/-! ### 3. Exact `D₀`-Character Complete-Block Cancellation on Any Lattice Subset & Micro-Cell -/

/-- A lattice point `u ∈ S` is `D₀`-block-interior to `S` if its entire `D₀ × D₀` aligned tile
    `[bx D₀, (bx+1) D₀) × [by D₀, (by+1) D₀)` lies inside `[0, n)²` and is wholly contained in `S`. -/
def isBlockInterior {n : ℕ} (D₀ : ℕ) (S : Finset (Fin n × Fin n)) (u : Fin n × Fin n) : Prop :=
  let bx := u.1.1 / D₀
  let by_ := u.2.1 / D₀
  (bx + 1) * D₀ ≤ n ∧ (by_ + 1) * D₀ ≤ n ∧
  ∀ dx < D₀, ∀ dy < D₀,
    ∃ h1 : bx * D₀ + dx < n, ∃ h2 : by_ * D₀ + dy < n,
      (⟨bx * D₀ + dx, h1⟩, ⟨by_ * D₀ + dy, h2⟩) ∈ S

/-- Boundary points of `S` relative to the aligned `D₀ × D₀` block tiling. -/
noncomputable def blockBoundaryPts {n : ℕ} (D₀ : ℕ) (S : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  letI := Classical.decPred (isBlockInterior D₀ S)
  S.filter fun u => ¬ isBlockInterior D₀ S u

/-- **Exact `D₀`-Character Complete-Block Cancellation (`char_sum_eq_blockBoundaryPts`)**:
    For ANY `D₀ > 0`, ANY subset `S ⊆ [0, n)²`, and ANY nontrivial 2D additive character
    `a : ℤ × ℤ` (`¬ (D₀ ∣ a.1 ∧ D₀ ∣ a.2)`), the interior `D₀ × D₀` blocks cancel identically to `0`, so
    ```
      ‖∑ u ∈ S, addChar2D D₀ a (Process.toZ u)‖ ≤ (blockBoundaryPts D₀ S).card!
    ``` -/
theorem char_sum_norm_le_blockBoundaryPts {n D₀ : ℕ} (hD₀ : 0 < D₀)
    (a : ℤ × ℤ) (hNonTriv : ¬ ((D₀ : ℤ) ∣ a.1 ∧ (D₀ : ℤ) ∣ a.2))
    (S : Finset (Fin n × Fin n)) :
    ‖∑ u ∈ S, addChar2D D₀ a (Process.toZ u)‖ ≤ ((blockBoundaryPts D₀ S).card : ℝ) := by
  classical
  let S_int := S.filter (isBlockInterior D₀ S)
  let S_bdy := blockBoundaryPts D₀ S
  have hPart : S_int ∪ S_bdy = S := by
    ext u; unfold S_int S_bdy blockBoundaryPts
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hu => by by_cases h : isBlockInterior D₀ S u <;> simp [hu, h]⟩
  have hDisj : Disjoint S_int S_bdy := by
    rw [Finset.disjoint_left]; intro u h1 h2
    dsimp only [S_int] at h1
    dsimp only [S_bdy, blockBoundaryPts] at h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  -- Prove `∑ u ∈ S_int, addChar2D D₀ a (toZ u) = 0` by grouping by `(u.1 / D₀, u.2 / D₀)`!
  have hIntZero : ∑ u ∈ S_int, addChar2D D₀ a (Process.toZ u) = 0 := by
    let Blocks : Finset (ℕ × ℕ) := S_int.image fun u => (u.1.1 / D₀, u.2.1 / D₀)
    have hFib : ∑ u ∈ S_int, addChar2D D₀ a (Process.toZ u) =
        ∑ b ∈ Blocks, ∑ u ∈ S_int.filter (fun u => (u.1.1 / D₀, u.2.1 / D₀) = b),
          addChar2D D₀ a (Process.toZ u) :=
      (Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem _ hu) _).symm
    rw [hFib]
    refine Finset.sum_eq_zero fun b hb => ?_
    rcases Finset.mem_image.mp hb with ⟨u₀, hu₀, rfl⟩
    have hInt0 : isBlockInterior D₀ S u₀ := (Finset.mem_filter.mp hu₀).2
    let bx := u₀.1.1 / D₀
    let by_ := u₀.2.1 / D₀
    have hBxN : (bx + 1) * D₀ ≤ n := hInt0.1
    have hByN : (by_ + 1) * D₀ ≤ n := hInt0.2.1
    -- Biject the fiber with `Finset.range D₀ ×ˢ Finset.range D₀`!
    have hEqSum : (∑ u ∈ S_int.filter (fun u => (u.1.1 / D₀, u.2.1 / D₀) = (bx, by_)),
          addChar2D D₀ a (Process.toZ u)) =
        ∑ dx ∈ Finset.range D₀, ∑ dy ∈ Finset.range D₀,
          addChar2D D₀ a ((bx * D₀ : ℤ) + (dx : ℤ), (by_ * D₀ : ℤ) + (dy : ℤ)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun u _ => (u.1.1 % D₀, u.2.1 % D₀)) ?_ ?_ ?_ ?_
      · intro u _
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hD₀), Finset.mem_range.mpr (Nat.mod_lt _ hD₀)⟩
      · intro u₁ hu₁ u₂ hu₂ hMod
        have hB1 := (Finset.mem_filter.mp hu₁).2
        have hB2 := (Finset.mem_filter.mp hu₂).2
        have hDiv1 : u₁.1.1 / D₀ = u₂.1.1 / D₀ := (congrArg Prod.fst hB1).trans (congrArg Prod.fst hB2).symm
        have hDiv2 : u₁.2.1 / D₀ = u₂.2.1 / D₀ := (congrArg Prod.snd hB1).trans (congrArg Prod.snd hB2).symm
        have hMod1 : u₁.1.1 % D₀ = u₂.1.1 % D₀ := congrArg Prod.fst hMod
        have hMod2 : u₁.2.1 % D₀ = u₂.2.1 % D₀ := congrArg Prod.snd hMod
        have hX : u₁.1.1 = u₂.1.1 := by
          have hA := Nat.div_add_mod u₁.1.1 D₀
          have hB := Nat.div_add_mod u₂.1.1 D₀
          rw [hDiv1, hMod1] at hA; omega
        have hY : u₁.2.1 = u₂.2.1 := by
          have hA := Nat.div_add_mod u₁.2.1 D₀
          have hB := Nat.div_add_mod u₂.2.1 D₀
          rw [hDiv2, hMod2] at hA; omega
        exact Prod.ext (Fin.ext hX) (Fin.ext hY)
      · intro ⟨dx, dy⟩ hd
        have hdx : dx < D₀ := Finset.mem_range.mp (Finset.mem_product.mp hd).1
        have hdy : dy < D₀ := Finset.mem_range.mp (Finset.mem_product.mp hd).2
        rcases hInt0.2.2 dx hdx dy hdy with ⟨h1, h2, hMemS⟩
        let pt : Fin n × Fin n := (⟨bx * D₀ + dx, h1⟩, ⟨by_ * D₀ + dy, h2⟩)
        have hDivX : (bx * D₀ + dx) / D₀ = bx := by
          rw [Nat.mul_comm, Nat.mul_add_div hD₀, Nat.div_eq_of_lt hdx, Nat.add_zero]
        have hDivY : (by_ * D₀ + dy) / D₀ = by_ := by
          rw [Nat.mul_comm, Nat.mul_add_div hD₀, Nat.div_eq_of_lt hdy, Nat.add_zero]
        have hModX : (bx * D₀ + dx) % D₀ = dx := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hdx]
        have hModY : (by_ * D₀ + dy) % D₀ = dy := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hdy]
        refine ⟨pt, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hMemS, ?_⟩, Prod.ext hDivX hDivY⟩,
          Prod.ext hModX hModY⟩
        unfold isBlockInterior; dsimp only [pt]; rw [hDivX, hDivY]; exact hInt0
      · intro u hu
        have hBu := (Finset.mem_filter.mp hu).2
        have hDx : u.1.1 / D₀ = bx := congrArg Prod.fst hBu
        have hDy : u.2.1 / D₀ = by_ := congrArg Prod.snd hBu
        have hEq1 : (u.1.1 : ℤ) = (bx : ℤ) * (D₀ : ℤ) + ((u.1.1 % D₀ : ℕ) : ℤ) := by
          have h1 : bx * D₀ + u.1.1 % D₀ = u.1.1 := by rw [← hDx, Nat.mul_comm]; exact Nat.div_add_mod u.1.1 D₀
          conv_lhs => rw [← h1]
          rw [Nat.cast_add, Nat.cast_mul]
        have hEq2 : (u.2.1 : ℤ) = (by_ : ℤ) * (D₀ : ℤ) + ((u.2.1 % D₀ : ℕ) : ℤ) := by
          have h2 : by_ * D₀ + u.2.1 % D₀ = u.2.1 := by rw [← hDy, Nat.mul_comm]; exact Nat.div_add_mod u.2.1 D₀
          conv_lhs => rw [← h2]
          rw [Nat.cast_add, Nat.cast_mul]
        unfold Process.toZ; dsimp only; rw [hEq1, hEq2]
    rw [hEqSum]
    exact complete_block_char_sum_zero hD₀ a ((bx * D₀ : ℤ), (by_ * D₀ : ℤ)) hNonTriv
  have hSumSplit : (∑ u ∈ S, addChar2D D₀ a (Process.toZ u)) =
      (∑ u ∈ S_int, addChar2D D₀ a (Process.toZ u)) + ∑ u ∈ S_bdy, addChar2D D₀ a (Process.toZ u) := by
    conv_lhs => rw [← hPart]
    exact Finset.sum_union hDisj
  rw [hSumSplit, hIntZero, zero_add]
  calc ‖∑ u ∈ S_bdy, addChar2D D₀ a (Process.toZ u)‖
      ≤ ∑ u ∈ S_bdy, ‖addChar2D D₀ a (Process.toZ u)‖ := norm_sum_le _ _
    _ = ∑ _u ∈ S_bdy, (1 : ℝ) := Finset.sum_congr rfl fun u _ => addChar2D_norm D₀ a (Process.toZ u)
    _ = (S_bdy.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Real & imaginary parts of the character sum on `S` obey the same boundary-point bound. -/
theorem char_sum_re_im_le_blockBoundaryPts {n D₀ : ℕ} (hD₀ : 0 < D₀)
    (a : ℤ × ℤ) (hNonTriv : ¬ ((D₀ : ℤ) ∣ a.1 ∧ (D₀ : ℤ) ∣ a.2))
    (S : Finset (Fin n × Fin n)) :
    |∑ u ∈ S, (addChar2D D₀ a (Process.toZ u)).re| ≤ ((blockBoundaryPts D₀ S).card : ℝ) ∧
    |∑ u ∈ S, (addChar2D D₀ a (Process.toZ u)).im| ≤ ((blockBoundaryPts D₀ S).card : ℝ) := by
  have hNorm := char_sum_norm_le_blockBoundaryPts hD₀ a hNonTriv S
  rw [← Complex.re_sum, ← Complex.im_sum]
  exact ⟨le_trans (Complex.abs_re_le_norm _) hNorm, le_trans (Complex.abs_im_le_norm _) hNorm⟩

/-- Generic counting bound for blocks in a box `BoxX × BoxY` (`|BoxX| ≤ W`, `|BoxY| ≤ H`)
    that fail an integer strip predicate `lo ≤ α * x + β * y < hi` at some offset `(dx, dy) ∈ [0, D₀)²`:
    - If `α ≠ 0`, for each `by ∈ BoxY` at most `2 * (|β| / |α| + 1) + ...` wait:
      EVEN SIMPLER — along any monotone integer linear functional `f(x, y) = α x + β y` with
      `|α| ≤ R` and `|β| ≤ R` (`(α, β) ≠ (0, 0)`), if a block `(bx, by)` contains BOTH a point
      with `f(u) ≥ T` and a point with `f(v) < T`, then `T - 2 R D₀ < f(bx D₀, by D₀) < T + 2 R D₀`!
      And for any fixed `by` (when `α ≠ 0`) or fixed `bx` (when `β ≠ 0`), `bx ↦ α (bx D₀)` is an
      arithmetic progression of step `|α| D₀ ≥ D₀`, so AT MOST `4 R + 1` values of `bx` can fall
      in an interval of width `4 R D₀`!! -/
lemma card_straddling_blocks_linear_le {D₀ : ℕ} (hD₀ : 0 < D₀) (BoxX BoxY : Finset ℕ)
    (α β T : ℤ) (R : ℕ) (hNe : α ≠ 0 ∨ β ≠ 0) (hα : α.natAbs ≤ R) (hβ : β.natAbs ≤ R) :
    ((BoxX ×ˢ BoxY).filter fun b =>
      ∃ dx₁ < D₀, ∃ dy₁ < D₀, ∃ dx₂ < D₀, ∃ dy₂ < D₀,
        α * ((b.1 * D₀ + dx₁ : ℕ) : ℤ) + β * ((b.2 * D₀ + dy₁ : ℕ) : ℤ) < T ∧
        T ≤ α * ((b.1 * D₀ + dx₂ : ℕ) : ℤ) + β * ((b.2 * D₀ + dy₂ : ℕ) : ℤ)).card ≤
      (4 * R + 1) * max BoxX.card BoxY.card := by
  let S := (BoxX ×ˢ BoxY).filter fun b =>
    ∃ dx₁ < D₀, ∃ dy₁ < D₀, ∃ dx₂ < D₀, ∃ dy₂ < D₀,
      α * ((b.1 * D₀ + dx₁ : ℕ) : ℤ) + β * ((b.2 * D₀ + dy₁ : ℕ) : ℤ) < T ∧
      T ≤ α * ((b.1 * D₀ + dx₂ : ℕ) : ℤ) + β * ((b.2 * D₀ + dy₂ : ℕ) : ℤ)
  have hAnchor : ∀ b ∈ S,
      T - 2 * (R : ℤ) * (D₀ : ℤ) < α * ((b.1 * D₀ : ℕ) : ℤ) + β * ((b.2 * D₀ : ℕ) : ℤ) ∧
      α * ((b.1 * D₀ : ℕ) : ℤ) + β * ((b.2 * D₀ : ℕ) : ℤ) < T + 2 * (R : ℤ) * (D₀ : ℤ) := by
    intro b hb
    rcases (Finset.mem_filter.mp hb).2 with ⟨dx₁, hdx1, dy₁, hdy1, dx₂, hdx2, dy₂, hdy2, hLt, hGe⟩
    have hαB : -(R : ℤ) ≤ α ∧ α ≤ (R : ℤ) := by omega
    have hβB : -(R : ℤ) ≤ β ∧ β ≤ (R : ℤ) := by omega
    have hRPos : 1 ≤ (R : ℤ) := by
      rcases hNe with h | h <;> omega
    have hStep : ∀ dx dy : ℕ, dx < D₀ → dy < D₀ →
        |α * (dx : ℤ) + β * (dy : ℤ)| < 2 * (R : ℤ) * (D₀ : ℤ) := by
      intro dx dy hdx hdy
      have h1 : |α * (dx : ℤ)| ≤ (R : ℤ) * ((D₀ : ℤ) - 1) := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg dx)]
        have : |α| ≤ (R : ℤ) := abs_le.mpr hαB
        have : (dx : ℤ) ≤ (D₀ : ℤ) - 1 := by omega
        nlinarith
      have h2 : |β * (dy : ℤ)| ≤ (R : ℤ) * ((D₀ : ℤ) - 1) := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg dy)]
        have : |β| ≤ (R : ℤ) := abs_le.mpr hβB
        have : (dy : ℤ) ≤ (D₀ : ℤ) - 1 := by omega
        nlinarith
      have hT := abs_add_le (α * (dx : ℤ)) (β * (dy : ℤ))
      nlinarith
    have hB1 := abs_lt.mp (hStep dx₁ dy₁ hdx1 hdy1)
    have hB2 := abs_lt.mp (hStep dx₂ dy₂ hdx2 hdy2)
    push_cast at hLt hGe ⊢
    constructor <;> linarith
  -- Split by `α ≠ 0` (group by `by ∈ BoxY`) vs `β ≠ 0` (group by `bx ∈ BoxX`)!
  have hIntervalCard : ∀ (A : Finset ℕ) (step : ℤ) (lo hi : ℤ),
      1 ≤ step →
      (A.filter fun (k : ℕ) => lo < step * (k : ℤ) ∧ step * (k : ℤ) < hi).card ≤
        ((hi - lo) / step).toNat + 1 := by
    intro A step lo hi hStep
    by_cases hEmpty : (A.filter fun (k : ℕ) => lo < step * (k : ℤ) ∧ step * (k : ℤ) < hi).Nonempty
    · let F : Finset ℕ := A.filter fun (k : ℕ) => lo < step * (k : ℤ) ∧ step * (k : ℤ) < hi
      let kMin := F.min' hEmpty
      have hMinMem := F.min'_mem hEmpty
      have hMinB := (Finset.mem_filter.mp hMinMem).2
      have hSub : F ⊆ Finset.Icc kMin (kMin + ((hi - lo) / step).toNat) := by
        intro k hk
        have hGe : kMin ≤ k := F.min'_le k hk
        have hKB := (Finset.mem_filter.mp hk).2
        have hDiff : step * ((k : ℤ) - (kMin : ℤ)) < hi - lo := by linarith
        have hDiv : (k : ℤ) - (kMin : ℤ) ≤ (hi - lo) / step := by
          have h1 : step * ((k : ℤ) - (kMin : ℤ)) ≤ hi - lo := hDiff.le
          exact (Int.le_ediv_iff_mul_le (by omega)).mpr (by rw [Int.mul_comm]; exact h1)
        have hNN : 0 ≤ (hi - lo) / step := Int.ediv_nonneg (by linarith) (by omega)
        have hNat : k - kMin ≤ ((hi - lo) / step).toNat := by omega
        exact Finset.mem_Icc.mpr ⟨hGe, by omega⟩
      calc F.card ≤ (Finset.Icc kMin (kMin + ((hi - lo) / step).toNat)).card := Finset.card_le_card hSub
        _ = ((hi - lo) / step).toNat + 1 := by rw [Nat.card_Icc]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hEmpty; rw [hEmpty, Finset.card_empty]; exact Nat.zero_le _
  have hQLe : ∀ (step : ℤ), (D₀ : ℤ) ≤ step →
      ((4 * (R : ℤ) * (D₀ : ℤ)) / step).toNat + 1 ≤ 4 * R + 1 := fun step hStep => by
    have hDiv : (4 * (R : ℤ) * (D₀ : ℤ)) / step ≤ 4 * (R : ℤ) := by
      refine (Int.ediv_le_iff_le_mul (by omega)).mpr ?_
      have : 4 * (R : ℤ) * (D₀ : ℤ) ≤ 4 * (R : ℤ) * step := by nlinarith
      linarith
    omega
  rcases hNe with hαNe | hβNe
  · -- Group `S` by `b.2 ∈ BoxY`!
    have hFib : S.card = ∑ y ∈ BoxY, (S.filter fun b => b.2 = y).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := S) (t := BoxY)
        (fun b hb => (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).2)
      exact h1
    rw [hFib]
    calc ∑ y ∈ BoxY, (S.filter fun b => b.2 = y).card
        ≤ ∑ _y ∈ BoxY, (4 * R + 1) := by
          refine Finset.sum_le_sum fun y _ => ?_
          let Fx := BoxX.filter fun x => (x, y) ∈ S
          have hEqX : (S.filter fun b => b.2 = y).card = Fx.card := by
            refine Finset.card_bij (fun b _ => b.1)
              (fun b hb => Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).1,
                by rcases b with ⟨bx, by_⟩; dsimp only at hb ⊢; rw [← (Finset.mem_filter.mp hb).2]; exact (Finset.mem_filter.mp hb).1⟩)
              (fun b₁ hb₁ b₂ hb₂ h => Prod.ext h ((Finset.mem_filter.mp hb₁).2.trans (Finset.mem_filter.mp hb₂).2.symm))
              (fun x hx => ⟨(x, y), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩, rfl⟩)
          rw [hEqX]
          let step : ℤ := |α| * (D₀ : ℤ)
          have hStepGe : (D₀ : ℤ) ≤ step := by
            have h1 : 1 ≤ |α| := Int.one_le_abs hαNe
            dsimp only [step]; nlinarith
          have hSubF : Fx ⊆ BoxX.filter fun x =>
              (if 0 < α then T - β * ((y * D₀ : ℕ) : ℤ) - 2 * (R : ℤ) * (D₀ : ℤ)
               else -(T - β * ((y * D₀ : ℕ) : ℤ)) - 2 * (R : ℤ) * (D₀ : ℤ)) < step * (x : ℤ) ∧
              step * (x : ℤ) <
              (if 0 < α then T - β * ((y * D₀ : ℕ) : ℤ) + 2 * (R : ℤ) * (D₀ : ℤ)
               else -(T - β * ((y * D₀ : ℕ) : ℤ)) + 2 * (R : ℤ) * (D₀ : ℤ)) := by
            intro x hx
            have hM := Finset.mem_filter.mp hx
            have hA := hAnchor (x, y) hM.2
            refine Finset.mem_filter.mpr ⟨hM.1, ?_⟩
            by_cases hPos : 0 < α
            · simp only [hPos, ↓reduceIte]
              have hSt : step * (x : ℤ) = α * ((x * D₀ : ℕ) : ℤ) := by
                dsimp only [step]; rw [abs_of_pos hPos]; push_cast; ring
              rw [hSt]; constructor <;> linarith
            · simp only [hPos, ↓reduceIte]
              have hNeg : α < 0 := lt_of_le_of_ne (not_lt.mp hPos) hαNe
              have hSt : step * (x : ℤ) = -(α * ((x * D₀ : ℕ) : ℤ)) := by
                dsimp only [step]; rw [abs_of_neg hNeg]; push_cast; ring
              rw [hSt]; constructor <;> linarith
          have hDiffEq : (if 0 < α then T - β * ((y * D₀ : ℕ) : ℤ) + 2 * (R : ℤ) * (D₀ : ℤ)
                else -(T - β * ((y * D₀ : ℕ) : ℤ)) + 2 * (R : ℤ) * (D₀ : ℤ)) -
              (if 0 < α then T - β * ((y * D₀ : ℕ) : ℤ) - 2 * (R : ℤ) * (D₀ : ℤ)
                else -(T - β * ((y * D₀ : ℕ) : ℤ)) - 2 * (R : ℤ) * (D₀ : ℤ)) =
              4 * (R : ℤ) * (D₀ : ℤ) := by split_ifs <;> ring
          have hBd := le_trans (Finset.card_le_card hSubF) (hIntervalCard BoxX step _ _ (by omega))
          rw [hDiffEq] at hBd
          exact le_trans hBd (hQLe step hStepGe)
      _ = BoxY.card * (4 * R + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (4 * R + 1) * max BoxX.card BoxY.card := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (le_max_right _ _)
  · -- Symmetric: group `S` by `b.1 ∈ BoxX`!
    have hFib : S.card = ∑ x ∈ BoxX, (S.filter fun b => b.1 = x).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S) (t := BoxX)
        (fun b hb => (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1)
    rw [hFib]
    calc ∑ x ∈ BoxX, (S.filter fun b => b.1 = x).card
        ≤ ∑ _x ∈ BoxX, (4 * R + 1) := by
          refine Finset.sum_le_sum fun x _ => ?_
          let Fy := BoxY.filter fun y => (x, y) ∈ S
          have hEqY : (S.filter fun b => b.1 = x).card = Fy.card := by
            refine Finset.card_bij (fun b _ => b.2)
              (fun b hb => Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2,
                by rcases b with ⟨bx, by_⟩; dsimp only at hb ⊢; rw [← (Finset.mem_filter.mp hb).2]; exact (Finset.mem_filter.mp hb).1⟩)
              (fun b₁ hb₁ b₂ hb₂ h => Prod.ext ((Finset.mem_filter.mp hb₁).2.trans (Finset.mem_filter.mp hb₂).2.symm) h)
              (fun y hy => ⟨(x, y), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩, rfl⟩)
          rw [hEqY]
          let step : ℤ := |β| * (D₀ : ℤ)
          have hStepGe : (D₀ : ℤ) ≤ step := by
            have h1 : 1 ≤ |β| := Int.one_le_abs hβNe
            dsimp only [step]; nlinarith
          have hSubF : Fy ⊆ BoxY.filter fun y =>
              (if 0 < β then T - α * ((x * D₀ : ℕ) : ℤ) - 2 * (R : ℤ) * (D₀ : ℤ)
               else -(T - α * ((x * D₀ : ℕ) : ℤ)) - 2 * (R : ℤ) * (D₀ : ℤ)) < step * (y : ℤ) ∧
              step * (y : ℤ) <
              (if 0 < β then T - α * ((x * D₀ : ℕ) : ℤ) + 2 * (R : ℤ) * (D₀ : ℤ)
               else -(T - α * ((x * D₀ : ℕ) : ℤ)) + 2 * (R : ℤ) * (D₀ : ℤ)) := by
            intro y hy
            have hM := Finset.mem_filter.mp hy
            have hA := hAnchor (x, y) hM.2
            refine Finset.mem_filter.mpr ⟨hM.1, ?_⟩
            by_cases hPos : 0 < β
            · simp only [hPos, ↓reduceIte]
              have hSt : step * (y : ℤ) = β * ((y * D₀ : ℕ) : ℤ) := by
                dsimp only [step]; rw [abs_of_pos hPos]; push_cast; ring
              rw [hSt]; constructor <;> linarith
            · simp only [hPos, ↓reduceIte]
              have hNeg : β < 0 := lt_of_le_of_ne (not_lt.mp hPos) hβNe
              have hSt : step * (y : ℤ) = -(β * ((y * D₀ : ℕ) : ℤ)) := by
                dsimp only [step]; rw [abs_of_neg hNeg]; push_cast; ring
              rw [hSt]; constructor <;> linarith
          have hDiffEq : (if 0 < β then T - α * ((x * D₀ : ℕ) : ℤ) + 2 * (R : ℤ) * (D₀ : ℤ)
                else -(T - α * ((x * D₀ : ℕ) : ℤ)) + 2 * (R : ℤ) * (D₀ : ℤ)) -
              (if 0 < β then T - α * ((x * D₀ : ℕ) : ℤ) - 2 * (R : ℤ) * (D₀ : ℤ)
                else -(T - α * ((x * D₀ : ℕ) : ℤ)) - 2 * (R : ℤ) * (D₀ : ℤ)) =
              4 * (R : ℤ) * (D₀ : ℤ) := by split_ifs <;> ring
          have hBd := le_trans (Finset.card_le_card hSubF) (hIntervalCard BoxY step _ _ (by omega))
          rw [hDiffEq] at hBd
          exact le_trans hBd (hQLe step hStepGe)
      _ = BoxX.card * (4 * R + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (4 * R + 1) * max BoxX.card BoxY.card := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (le_max_left _ _)

/-- **Active Micro-Cell Count & Total Area-Scale Bound inside any Refined Cell `c`**:
    Every micro-square `(i, j) : Fin m × Fin m` meeting `paperRefinedCellPts c` is EITHER wholly
    contained in `paperRefinedCellPts c` (contributing `≥ (n / m)²` disjoint points to `c`) OR
    partially intersects `paperRefinedCellPts c` (counted by `bdySq`).
    Hence:
    `#{nonempty B ⊆ c} * (n / m)² ≤ (paperRefinedCellPts c).card + bdySq * (n / m)²`! -/
theorem card_nonempty_microSubCells_in_cell_le {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    {m : ℕ} (hm : 0 < m) (c : PaperRefinedCell R0) :
    let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
    let bdySq := nonEmptySq.filter fun ij =>
      ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c)
    nonEmptySq.card * (n / m) ^ 2 ≤
      (paperRefinedCellPts hn R0 M_dir c).card + bdySq.card * (n / m) ^ 2 := by
  classical
  intro nonEmptySq bdySq
  let intSq := nonEmptySq.filter fun ij => microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c
  have hPart : nonEmptySq.card = intSq.card + bdySq.card :=
    (Finset.card_filter_add_card_filter_not (s := nonEmptySq) (p := fun ij : Fin m × Fin m =>
      microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c)).symm
  have hIntBound : intSq.card * (n / m) ^ 2 ≤ (paperRefinedCellPts hn R0 M_dir c).card := by
    calc intSq.card * (n / m) ^ 2
        = ∑ _ij ∈ intSq, (n / m) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ ij ∈ intSq, (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card := by
          refine Finset.sum_le_sum fun ij hij => ?_
          have hSub : microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c :=
            (Finset.mem_filter.mp hij).2
          have hEq : microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩ = microSquarePts hn hm ij.1 ij.2 := by
            ext u
            rw [mem_microSubCellPts_iff]
            unfold microSquarePts; rw [Finset.mem_filter]
            exact ⟨fun h => ⟨Finset.mem_univ u, h.2⟩, fun h => ⟨hSub (Finset.mem_filter.mpr h), h.2⟩⟩
          rw [hEq]
          exact (microSquarePts_card_bounds hn hm ij.1 ij.2).1
      _ ≤ ∑ ij : Fin m × Fin m, (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = (paperRefinedCellPts hn R0 M_dir c).card := by
          have h := sum_inter_microSubCellPts_card hn R0 M_dir hm c Finset.univ
          simpa only [Finset.univ_inter] using h
  rw [hPart, Nat.add_mul]
  exact Nat.add_le_add_right hIntBound _

/-! ### 4. Explicit `M_dir`-Independent Boundary & Character-Cancellation Bounds on Micro-Cells -/

lemma int_le_mul_iff_ceilDiv_le {M : ℤ} (hM : 0 < M) (T z : ℤ) :
    T ≤ M * z ↔ (T + M - 1) / M ≤ z := by
  have hModNN := Int.emod_nonneg (T + M - 1) hM.ne'
  have hModLt := Int.emod_lt_of_pos (T + M - 1) hM
  have hDiv := Int.mul_ediv_add_emod (T + M - 1) M
  constructor
  · intro hLe
    by_contra hGt; push Not at hGt
    have hMul : M * (z + 1) ≤ M * ((T + M - 1) / M) := by nlinarith
    linarith
  · intro hLe
    have hMul : M * ((T + M - 1) / M) ≤ M * z := by nlinarith
    linarith

lemma int_mul_lt_iff_lt_ceilDiv {M : ℤ} (hM : 0 < M) (T z : ℤ) :
    M * z < T ↔ z < (T + M - 1) / M := by
  have h := int_le_mul_iff_ceilDiv_le hM T z
  omega

/-- Exact integer linear coefficients `(α, β)` of `paperBand1InterceptInt d`. -/
def paperBand1Coeff (d : ℤ × ℤ) : ℤ × ℤ :=
  if d = (1, 0) then (0, 1)
  else if d = (0, 1) then (1, 0)
  else (d.2, -d.1)

lemma paperBand1InterceptInt_eq_coeff (d : ℤ × ℤ) (x y : ℤ) :
    paperBand1InterceptInt d x y = (paperBand1Coeff d).1 * x + (paperBand1Coeff d).2 * y := by
  unfold paperBand1InterceptInt paperBand1Coeff
  split_ifs <;> ring

lemma paperBand1Coeff_props {R0 : ℕ} (d : PaperBand1DirIdx R0) :
    ((paperBand1Coeff d.1).1 ≠ 0 ∨ (paperBand1Coeff d.1).2 ≠ 0) ∧
    (paperBand1Coeff d.1).1.natAbs ≤ max 1 R0 ∧
    (paperBand1Coeff d.1).2.natAbs ≤ max 1 R0 := by
  have hDir : isPaperBand1Dir R0 d.1 := (Finset.mem_filter.mp d.2).2
  unfold paperBand1Coeff
  rcases hDir with ⟨_, h10 | h01⟩ | ⟨hPrim, _, hR, hp, hq⟩
  · rw [h10]; simp only [↓reduceIte]; exact ⟨Or.inr one_ne_zero, by simp, le_max_left 1 R0⟩
  · rw [h01]; simp only [show ((0 : ℤ), (1 : ℤ)) ≠ (1, 0) by decide, ↓reduceIte]
    exact ⟨Or.inl one_ne_zero, le_max_left 1 R0, by simp⟩
  · unfold rInfVec at hR
    have h1 : d.1.1.natAbs ≤ R0 := le_trans (le_max_left _ _) hR
    have h2 : d.1.2.natAbs ≤ R0 := le_trans (le_max_right _ _) hR
    split_ifs with h10 h01
    · exact ⟨Or.inr one_ne_zero, by simp, le_max_left 1 R0⟩
    · exact ⟨Or.inl one_ne_zero, le_max_left 1 R0, by simp⟩
    · refine ⟨Or.inl (by omega), le_trans h2 (le_max_right 1 R0),
        by rw [Int.natAbs_neg]; exact le_trans h1 (le_max_right 1 R0)⟩

/-- Exact linear-threshold separation lemma for `paperRefinedCellPts`:
    if `u ∈ paperRefinedCellPts c` and `v ∉ paperRefinedCellPts c`, then `(u, v)` is separated
    by one of `7` axis-aligned thresholds (coarse `x`/`y` + Phase-1 `y`) or one of `2 * D`
    Band-1 strip thresholds (with `M_dir` divided out via `ceilDiv`)! -/
lemma paperRefinedCellPts_sep_linear {n : ℕ} (hn : 0 < n) (R0 : ℕ) {M_dir : ℕ} (hM : 0 < M_dir)
    (c : PaperRefinedCell R0) {u v : Fin n × Fin n}
    (hu : u ∈ paperRefinedCellPts hn R0 M_dir c)
    (hv : v ∉ paperRefinedCellPts hn R0 M_dir c) :
    let xLoC : ℤ := ((c.coarseCell.1.1 : ℤ) * (n : ℤ) + 399) / 400
    let xHiC : ℤ := (((c.coarseCell.1.1 + 1 : ℕ) : ℤ) * (n : ℤ) + 399) / 400
    let yLoC : ℤ := ((c.coarseCell.2.1 : ℤ) * (n : ℤ) + 399) / 400
    let yHiC : ℤ := (((c.coarseCell.2.1 + 1 : ℕ) : ℤ) * (n : ℤ) + 399) / 400
    let yP1Cut : ℤ := (3 * (n : ℤ) + 7) / 8
    let yP1Lo : ℤ := match c.phase1Slice with
      | some s => ((s.1 : ℤ) * (3 * (n : ℤ)) + 79999) / 80000
      | none => 0
    let yP1Hi : ℤ := match c.phase1Slice with
      | some s => (((s.1 + 1 : ℕ) : ℤ) * (3 * (n : ℤ)) + 79999) / 80000
      | none => 0
    let bLo : PaperBand1DirIdx R0 → ℤ := fun d => (c.band1Band d * (n : ℤ) + (M_dir : ℤ) - 1) / (M_dir : ℤ)
    let bHi : PaperBand1DirIdx R0 → ℤ := fun d => ((c.band1Band d + 1) * (n : ℤ) + (M_dir : ℤ) - 1) / (M_dir : ℤ)
    (((v.1.1 : ℤ) < xLoC ∧ xLoC ≤ (u.1.1 : ℤ)) ∨ ((u.1.1 : ℤ) < xHiC ∧ xHiC ≤ (v.1.1 : ℤ))) ∨
    (((v.2.1 : ℤ) < yLoC ∧ yLoC ≤ (u.2.1 : ℤ)) ∨ ((u.2.1 : ℤ) < yHiC ∧ yHiC ≤ (v.2.1 : ℤ))) ∨
    (((u.2.1 : ℤ) < yP1Cut ∧ yP1Cut ≤ (v.2.1 : ℤ)) ∨ ((v.2.1 : ℤ) < yP1Cut ∧ yP1Cut ≤ (u.2.1 : ℤ))) ∨
    (((v.2.1 : ℤ) < yP1Lo ∧ yP1Lo ≤ (u.2.1 : ℤ)) ∨ ((u.2.1 : ℤ) < yP1Hi ∧ yP1Hi ≤ (v.2.1 : ℤ))) ∨
    (∃ d : PaperBand1DirIdx R0,
      let ab := paperBand1Coeff d.1
      (ab.1 * (v.1.1 : ℤ) + ab.2 * (v.2.1 : ℤ) < bLo d ∧ bLo d ≤ ab.1 * (u.1.1 : ℤ) + ab.2 * (u.2.1 : ℤ)) ∨
      (ab.1 * (u.1.1 : ℤ) + ab.2 * (u.2.1 : ℤ) < bHi d ∧ bHi d ≤ ab.1 * (v.1.1 : ℤ) + ab.2 * (v.2.1 : ℤ))) := by
  intro xLoC xHiC yLoC yHiC yP1Cut yP1Lo yP1Hi bLo bHi
  unfold paperRefinedCellPts at hu hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  have hNe : paperRefinedCellOfPt hn R0 M_dir v ≠ paperRefinedCellOfPt hn R0 M_dir u := by
    rw [hu]; exact hv
  have hNatDivIff : ∀ (A B x q : ℕ), 0 < B → ((A * x) / B = q ↔
      (q : ℤ) * (B : ℤ) ≤ (A : ℤ) * (x : ℤ) ∧ (A : ℤ) * (x : ℤ) < ((q + 1 : ℕ) : ℤ) * (B : ℤ)) := by
    intro A B x q hB
    constructor
    · intro hEq
      have h1 : q * B ≤ A * x := by rw [← hEq]; exact Nat.div_mul_le_self _ _
      have h2 : A * x < (q + 1) * B := by
        rw [← hEq, Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add hB
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · rintro ⟨h1, h2⟩
      have h1N : q * B ≤ A * x := by exact_mod_cast h1
      have h2N : A * x < (q + 1) * B := by exact_mod_cast h2
      have hLo : q ≤ (A * x) / B := (Nat.le_div_iff_mul_le hB).mpr h1N
      have hHi : (A * x) / B < q + 1 := (Nat.div_lt_iff_lt_mul hB).mpr h2N
      omega
  have hIntEdivIff : ∀ (a b q : ℤ), 0 < b → (a / b = q ↔ q * b ≤ a ∧ a < (q + 1) * b) := by
    intro a b q hb
    have hMod0 := Int.emod_nonneg a hb.ne'
    have hModLt := Int.emod_lt_of_pos a hb
    have hDM := Int.mul_ediv_add_emod a b
    constructor
    · intro hEq; rw [hEq] at hDM; constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      by_contra hNeQ
      rcases lt_or_gt_of_ne hNeQ with hLt | hGt
      · have : b * (a / b + 1) ≤ b * q := by nlinarith
        linarith
      · have : b * (q + 1) ≤ b * (a / b) := by nlinarith
        linarith
  have h400 : (0 : ℤ) < 400 := by norm_num
  have h80k : (0 : ℤ) < 80000 := by norm_num
  have h8 : (0 : ℤ) < 8 := by norm_num
  have hMZ : (0 : ℤ) < (M_dir : ℤ) := Int.natCast_pos.mpr hM
  have hnZ : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  -- Compare each field of `PaperRefinedCell`!
  by_cases hCX : (paperRefinedCellOfPt hn R0 M_dir v).coarseCell.1 ≠ c.coarseCell.1
  · left
    have hU := (hNatDivIff 400 n u.1.1 c.coarseCell.1.1 hn).mp (by
      have := congrArg (fun r : PaperRefinedCell R0 => r.coarseCell.1.1) hu; exact this)
    have hV : ¬ ((c.coarseCell.1.1 : ℤ) * (n : ℤ) ≤ 400 * (v.1.1 : ℤ) ∧
        400 * (v.1.1 : ℤ) < ((c.coarseCell.1.1 + 1 : ℕ) : ℤ) * (n : ℤ)) := fun h =>
      hCX (Fin.ext ((hNatDivIff 400 n v.1.1 c.coarseCell.1.1 hn).mpr h))
    have h400Eq : ∀ T : ℤ, (T + 400 - 1) / 400 = (T + 399) / 400 := fun T => by congr 1; omega
    have huLo : xLoC ≤ (u.1.1 : ℤ) := by
      dsimp only [xLoC]; rw [← h400Eq]; exact (int_le_mul_iff_ceilDiv_le h400 ((c.coarseCell.1.1 : ℤ) * (n : ℤ)) (u.1.1 : ℤ)).mp hU.1
    have huHi : (u.1.1 : ℤ) < xHiC := by
      dsimp only [xHiC]; rw [← h400Eq]; exact (int_mul_lt_iff_lt_ceilDiv h400 (((c.coarseCell.1.1 + 1 : ℕ) : ℤ) * (n : ℤ)) (u.1.1 : ℤ)).mp hU.2
    by_cases hv1 : (c.coarseCell.1.1 : ℤ) * (n : ℤ) ≤ 400 * (v.1.1 : ℤ)
    · right
      have hv2 : ((c.coarseCell.1.1 + 1 : ℕ) : ℤ) * (n : ℤ) ≤ 400 * (v.1.1 : ℤ) := by omega
      exact ⟨huHi, by dsimp only [xHiC]; rw [← h400Eq]; exact (int_le_mul_iff_ceilDiv_le h400 (((c.coarseCell.1.1 + 1 : ℕ) : ℤ) * (n : ℤ)) (v.1.1 : ℤ)).mp hv2⟩
    · left
      exact ⟨by dsimp only [xLoC]; rw [← h400Eq]; exact (int_mul_lt_iff_lt_ceilDiv h400 ((c.coarseCell.1.1 : ℤ) * (n : ℤ)) (v.1.1 : ℤ)).mp (by omega), huLo⟩
  · push Not at hCX
    by_cases hCY : (paperRefinedCellOfPt hn R0 M_dir v).coarseCell.2 ≠ c.coarseCell.2
    · right; left
      have hU := (hNatDivIff 400 n u.2.1 c.coarseCell.2.1 hn).mp (by
        have := congrArg (fun r : PaperRefinedCell R0 => r.coarseCell.2.1) hu; exact this)
      have hV : ¬ ((c.coarseCell.2.1 : ℤ) * (n : ℤ) ≤ 400 * (v.2.1 : ℤ) ∧
          400 * (v.2.1 : ℤ) < ((c.coarseCell.2.1 + 1 : ℕ) : ℤ) * (n : ℤ)) := fun h =>
        hCY (Fin.ext ((hNatDivIff 400 n v.2.1 c.coarseCell.2.1 hn).mpr h))
      have h400Eq : ∀ T : ℤ, (T + 400 - 1) / 400 = (T + 399) / 400 := fun T => by congr 1; omega
      have huLo : yLoC ≤ (u.2.1 : ℤ) := by
        dsimp only [yLoC]; rw [← h400Eq]; exact (int_le_mul_iff_ceilDiv_le h400 ((c.coarseCell.2.1 : ℤ) * (n : ℤ)) (u.2.1 : ℤ)).mp hU.1
      have huHi : (u.2.1 : ℤ) < yHiC := by
        dsimp only [yHiC]; rw [← h400Eq]; exact (int_mul_lt_iff_lt_ceilDiv h400 (((c.coarseCell.2.1 + 1 : ℕ) : ℤ) * (n : ℤ)) (u.2.1 : ℤ)).mp hU.2
      by_cases hv1 : (c.coarseCell.2.1 : ℤ) * (n : ℤ) ≤ 400 * (v.2.1 : ℤ)
      · right
        have hv2 : ((c.coarseCell.2.1 + 1 : ℕ) : ℤ) * (n : ℤ) ≤ 400 * (v.2.1 : ℤ) := by omega
        exact ⟨huHi, by dsimp only [yHiC]; rw [← h400Eq]; exact (int_le_mul_iff_ceilDiv_le h400 (((c.coarseCell.2.1 + 1 : ℕ) : ℤ) * (n : ℤ)) (v.2.1 : ℤ)).mp hv2⟩
      · left
        exact ⟨by dsimp only [yLoC]; rw [← h400Eq]; exact (int_mul_lt_iff_lt_ceilDiv h400 ((c.coarseCell.2.1 : ℤ) * (n : ℤ)) (v.2.1 : ℤ)).mp (by omega), huLo⟩
    · push Not at hCY
      by_cases hP1 : (paperRefinedCellOfPt hn R0 M_dir v).phase1Slice ≠ c.phase1Slice
      · have huP1 : phase1HorizSlice hn u = c.phase1Slice :=
          congrArg PaperRefinedCell.phase1Slice hu
        have hvP1 : phase1HorizSlice hn v ≠ c.phase1Slice := hP1
        unfold phase1HorizSlice at huP1 hvP1
        have h8Eq : (3 * (n : ℤ) + 8 - 1) / 8 = yP1Cut := by dsimp only [yP1Cut]; congr 1; omega
        by_cases hu8 : 8 * u.2.1 < 3 * n
        · by_cases hv8 : 8 * v.2.1 < 3 * n
          · right; right; right; left
            simp only [hu8, ↓reduceDIte] at huP1
            simp only [hv8, ↓reduceDIte] at hvP1
            cases hcP : c.phase1Slice with
            | none => rw [hcP] at huP1; cases huP1
            | some s =>
              rw [hcP] at huP1 hvP1
              have hsU : (80000 * u.2.1) / (3 * n) = s.1 := by
                have := Option.some.inj huP1; exact congrArg Fin.val this
              have hsV : (80000 * v.2.1) / (3 * n) ≠ s.1 := fun h =>
                hvP1 (congrArg some (Fin.ext h))
              have hU := (hNatDivIff 80000 (3 * n) u.2.1 s.1 (by omega)).mp hsU
              have hV : ¬ ((s.1 : ℤ) * (3 * (n : ℤ)) ≤ 80000 * (v.2.1 : ℤ) ∧
                  80000 * (v.2.1 : ℤ) < ((s.1 + 1 : ℕ) : ℤ) * (3 * (n : ℤ))) := fun h =>
                hsV ((hNatDivIff 80000 (3 * n) v.2.1 s.1 (by omega)).mpr (by push_cast; exact h))
              have hLoEq : yP1Lo = ((s.1 : ℤ) * (3 * (n : ℤ)) + 79999) / 80000 := by
                dsimp only [yP1Lo]; rw [hcP]
              have hHiEq : yP1Hi = (((s.1 + 1 : ℕ) : ℤ) * (3 * (n : ℤ)) + 79999) / 80000 := by
                dsimp only [yP1Hi]; rw [hcP]
              rw [hLoEq, hHiEq]
              have h80Eq : ∀ T : ℤ, (T + 80000 - 1) / 80000 = (T + 79999) / 80000 := fun T => by congr 1; omega
              have huLo : ((s.1 : ℤ) * (3 * (n : ℤ)) + 79999) / 80000 ≤ (u.2.1 : ℤ) := by
                rw [← h80Eq]; exact (int_le_mul_iff_ceilDiv_le h80k ((s.1 : ℤ) * (3 * (n : ℤ))) (u.2.1 : ℤ)).mp (by push_cast at hU; exact hU.1)
              have huHi : (u.2.1 : ℤ) < (((s.1 + 1 : ℕ) : ℤ) * (3 * (n : ℤ)) + 79999) / 80000 := by
                rw [← h80Eq]; exact (int_mul_lt_iff_lt_ceilDiv h80k (((s.1 + 1 : ℕ) : ℤ) * (3 * (n : ℤ))) (u.2.1 : ℤ)).mp (by push_cast at hU; exact hU.2)
              by_cases hv1 : (s.1 : ℤ) * (3 * (n : ℤ)) ≤ 80000 * (v.2.1 : ℤ)
              · right
                exact ⟨huHi, by rw [← h80Eq]; exact (int_le_mul_iff_ceilDiv_le h80k (((s.1 + 1 : ℕ) : ℤ) * (3 * (n : ℤ))) (v.2.1 : ℤ)).mp (by omega)⟩
              · left
                exact ⟨by rw [← h80Eq]; exact (int_mul_lt_iff_lt_ceilDiv h80k ((s.1 : ℤ) * (3 * (n : ℤ))) (v.2.1 : ℤ)).mp (by omega), huLo⟩
          · right; right; left; left
            exact ⟨by rw [← h8Eq]; exact (int_mul_lt_iff_lt_ceilDiv h8 (3 * (n : ℤ)) (u.2.1 : ℤ)).mp (by omega),
                   by rw [← h8Eq]; exact (int_le_mul_iff_ceilDiv_le h8 (3 * (n : ℤ)) (v.2.1 : ℤ)).mp (by omega)⟩
        · have hv8 : 8 * v.2.1 < 3 * n := by
            by_contra hNot; simp only [hu8, ↓reduceDIte] at huP1; simp only [hNot, ↓reduceDIte] at hvP1
            exact hvP1 huP1
          right; right; left; right
          exact ⟨by rw [← h8Eq]; exact (int_mul_lt_iff_lt_ceilDiv h8 (3 * (n : ℤ)) (v.2.1 : ℤ)).mp (by omega),
                 by rw [← h8Eq]; exact (int_le_mul_iff_ceilDiv_le h8 (3 * (n : ℤ)) (u.2.1 : ℤ)).mp (by omega)⟩
      · push Not at hP1
        right; right; right; right
        have hExD : ∃ d : PaperBand1DirIdx R0, (paperRefinedCellOfPt hn R0 M_dir v).band1Band d ≠ c.band1Band d := by
          by_contra hAll; push Not at hAll
          apply hv
          cases hVC : paperRefinedCellOfPt hn R0 M_dir v with
          | mk v1 v2 v3 =>
            cases c with
            | mk c1 c2 c3 =>
              rw [hVC] at hCX hCY hP1 hAll
              dsimp only at hCX hCY hP1 hAll
              have h1 : v1 = c1 := Prod.ext hCX hCY
              have h3 : v3 = c3 := funext hAll
              rw [h1, hP1, h3]
        rcases hExD with ⟨d, hdNe⟩
        refine ⟨d, ?_⟩
        have huD : Int.ediv (paperBand1InterceptInt d.1 (u.1.1 : ℤ) (u.2.1 : ℤ) * (M_dir : ℤ)) (n : ℤ) = c.band1Band d :=
          congrFun (congrArg PaperRefinedCell.band1Band hu) d
        have hvD : Int.ediv (paperBand1InterceptInt d.1 (v.1.1 : ℤ) (v.2.1 : ℤ) * (M_dir : ℤ)) (n : ℤ) ≠ c.band1Band d := hdNe
        have hU := (hIntEdivIff _ _ _ hnZ).mp huD
        have hV : ¬ (c.band1Band d * (n : ℤ) ≤ paperBand1InterceptInt d.1 (v.1.1 : ℤ) (v.2.1 : ℤ) * (M_dir : ℤ) ∧
            paperBand1InterceptInt d.1 (v.1.1 : ℤ) (v.2.1 : ℤ) * (M_dir : ℤ) < (c.band1Band d + 1) * (n : ℤ)) := fun h =>
          hvD ((hIntEdivIff _ _ _ hnZ).mpr h)
        rw [paperBand1InterceptInt_eq_coeff] at hU hV
        have huLo : bLo d ≤ (paperBand1Coeff d.1).1 * (u.1.1 : ℤ) + (paperBand1Coeff d.1).2 * (u.2.1 : ℤ) :=
          (int_le_mul_iff_ceilDiv_le hMZ _ _).mp (by linarith only [hU.1])
        have huHi : (paperBand1Coeff d.1).1 * (u.1.1 : ℤ) + (paperBand1Coeff d.1).2 * (u.2.1 : ℤ) < bHi d :=
          (int_mul_lt_iff_lt_ceilDiv hMZ _ _).mp (by linarith only [hU.2])
        by_cases hv1 : c.band1Band d * (n : ℤ) ≤
            ((paperBand1Coeff d.1).1 * (v.1.1 : ℤ) + (paperBand1Coeff d.1).2 * (v.2.1 : ℤ)) * (M_dir : ℤ)
        · right
          exact ⟨huHi, (int_le_mul_iff_ceilDiv_le hMZ _ _).mp (by linarith only [not_lt.mp fun h2 => hV ⟨hv1, h2⟩])⟩
        · left
          exact ⟨(int_mul_lt_iff_lt_ceilDiv hMZ _ _).mp (by linarith only [not_le.mp hv1]), huLo⟩

/-- **Explicit `M_dir`-Independent Boundary-Square Count inside any Refined Cell `c`**:
    At most `(35 + 2 * D * (4 * max 1 R0 + 1)) * m` of the `m²` micro-squares can partially
    intersect `paperRefinedCellPts c`! -/
theorem card_bdySq_in_cell_le {n : ℕ} (hn : 0 < n) (R0 : ℕ) {M_dir : ℕ} (hM : 0 < M_dir)
    {m : ℕ} (hm : 0 < m) (c : PaperRefinedCell R0) :
    let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
    let bdySq := nonEmptySq.filter fun ij =>
      ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c)
    bdySq.card ≤ (35 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) * m := by
  classical
  intro nonEmptySq bdySq
  -- Map `(i, j) : Fin m × Fin m` to `(i.1, j.1) ∈ Finset.range m ×ˢ Finset.range m`!
  let Box : Finset ℕ := Finset.range m
  let strad : ℤ → ℤ → ℤ → Finset (ℕ × ℕ) := fun α β T =>
    (Box ×ˢ Box).filter fun b =>
      ∃ dx₁ < n, ∃ dy₁ < n, ∃ dx₂ < n, ∃ dy₂ < n,
        α * ((b.1 * n + dx₁ : ℕ) : ℤ) + β * ((b.2 * n + dy₁ : ℕ) : ℤ) < (m : ℤ) * T ∧
        (m : ℤ) * T ≤ α * ((b.1 * n + dx₂ : ℕ) : ℤ) + β * ((b.2 * n + dy₂ : ℕ) : ℤ)
  have hStradBd : ∀ α β T R, (α ≠ 0 ∨ β ≠ 0) → α.natAbs ≤ R → β.natAbs ≤ R →
      (strad α β T).card ≤ (4 * R + 1) * m := fun α β T R hNe hα hβ => by
    have h := card_straddling_blocks_linear_le hn Box Box α β ((m : ℤ) * T) R hNe hα hβ
    simpa only [Box, Finset.card_range, max_self] using h
  -- Define the `7` axis thresholds and `2 * D` Band-1 thresholds!
  let xLoC : ℤ := ((c.coarseCell.1.1 : ℤ) * (n : ℤ) + 399) / 400
  let xHiC : ℤ := (((c.coarseCell.1.1 + 1 : ℕ) : ℤ) * (n : ℤ) + 399) / 400
  let yLoC : ℤ := ((c.coarseCell.2.1 : ℤ) * (n : ℤ) + 399) / 400
  let yHiC : ℤ := (((c.coarseCell.2.1 + 1 : ℕ) : ℤ) * (n : ℤ) + 399) / 400
  let yP1Cut : ℤ := (3 * (n : ℤ) + 7) / 8
  let yP1Lo : ℤ := match c.phase1Slice with
    | some s => ((s.1 : ℤ) * (3 * (n : ℤ)) + 79999) / 80000
    | none => 0
  let yP1Hi : ℤ := match c.phase1Slice with
    | some s => (((s.1 + 1 : ℕ) : ℤ) * (3 * (n : ℤ)) + 79999) / 80000
    | none => 0
  let bLo : PaperBand1DirIdx R0 → ℤ := fun d => (c.band1Band d * (n : ℤ) + (M_dir : ℤ) - 1) / (M_dir : ℤ)
  let bHi : PaperBand1DirIdx R0 → ℤ := fun d => ((c.band1Band d + 1) * (n : ℤ) + (M_dir : ℤ) - 1) / (M_dir : ℤ)
  let U_axis : Finset (ℕ × ℕ) :=
    strad 1 0 xLoC ∪ strad 1 0 xHiC ∪ strad 0 1 yLoC ∪ strad 0 1 yHiC ∪
    strad 0 1 yP1Cut ∪ strad 0 1 yP1Lo ∪ strad 0 1 yP1Hi
  let U_b1 : Finset (ℕ × ℕ) :=
    (Finset.univ : Finset (PaperBand1DirIdx R0)).biUnion fun d =>
      strad (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bLo d) ∪
      strad (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bHi d)
  have hImgSub : (bdySq.image fun ij => (ij.1.1, ij.2.1)) ⊆ U_axis ∪ U_b1 := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨⟨i, j⟩, hij, rfl⟩
    have hMemB : (i, j) ∈ nonEmptySq ∧ ¬ (microSquarePts hn hm i j ⊆ paperRefinedCellPts hn R0 M_dir c) :=
      Finset.mem_filter.mp hij
    rcases (Finset.mem_filter.mp hMemB.1).2 with ⟨u, huSub⟩
    have huC : u ∈ paperRefinedCellPts hn R0 M_dir c := (mem_microSubCellPts_iff hn R0 M_dir hm _ u).mp huSub |>.1
    have huSq : u ∈ microSquarePts hn hm i j := microSubCellPts_subset_square hn R0 M_dir hm _ huSub
    have hExV : ∃ v ∈ microSquarePts hn hm i j, v ∉ paperRefinedCellPts hn R0 M_dir c := by
      by_contra hAll; push Not at hAll; exact hMemB.2 hAll
    rcases hExV with ⟨v, hvSq, hvNotC⟩
    have hBoxMem : (i.1, j.1) ∈ Box ×ˢ Box :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr i.2, Finset.mem_range.mpr j.2⟩
    have hOff : ∀ pt ∈ microSquarePts hn hm i j,
        ∃ dx < n, ∃ dy < n, m * pt.1.1 = i.1 * n + dx ∧ m * pt.2.1 = j.1 * n + dy := fun pt hpt => by
      unfold microSquarePts at hpt; rw [Finset.mem_filter] at hpt
      have h1 := microCoord_bounds hn hm (congrArg (fun p : Fin m × Fin m => p.1.1) hpt.2)
      have h2 := microCoord_bounds hn hm (congrArg (fun p : Fin m × Fin m => p.2.1) hpt.2)
      dsimp only at h1 h2
      have hE1 : (i.1 + 1) * n = i.1 * n + n := by ring
      have hE2 : (j.1 + 1) * n = j.1 * n + n := by ring
      exact ⟨m * pt.1.1 - i.1 * n, by omega, m * pt.2.1 - j.1 * n, by omega, by omega, by omega⟩
    rcases hOff u huSq with ⟨ux, hux, uy, huy, huxEq, huyEq⟩
    rcases hOff v hvSq with ⟨vx, hvx, vy, hvy, hvxEq, hvyEq⟩
    have hMemStrad : ∀ (α β T : ℤ),
        (α * (v.1.1 : ℤ) + β * (v.2.1 : ℤ) < T ∧ T ≤ α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ)) ∨
        (α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ) < T ∧ T ≤ α * (v.1.1 : ℤ) + β * (v.2.1 : ℤ)) →
        (i.1, j.1) ∈ strad α β T := fun α β T hSep => by
      have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
      have hUVal : α * ((i.1 * n + ux : ℕ) : ℤ) + β * ((j.1 * n + uy : ℕ) : ℤ) =
          (m : ℤ) * (α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ)) := by
        rw [← huxEq, ← huyEq]; push_cast; ring
      have hVVal : α * ((i.1 * n + vx : ℕ) : ℤ) + β * ((j.1 * n + vy : ℕ) : ℤ) =
          (m : ℤ) * (α * (v.1.1 : ℤ) + β * (v.2.1 : ℤ)) := by
        rw [← hvxEq, ← hvyEq]; push_cast; ring
      refine Finset.mem_filter.mpr ⟨hBoxMem, ?_⟩
      rcases hSep with ⟨hLt, hGe⟩ | ⟨hLt, hGe⟩
      · exact ⟨vx, hvx, vy, hvy, ux, hux, uy, huy, by rw [hVVal]; nlinarith, by rw [hUVal]; nlinarith⟩
      · exact ⟨ux, hux, uy, huy, vx, hvx, vy, hvy, by rw [hUVal]; nlinarith, by rw [hVVal]; nlinarith⟩
    have hSep := paperRefinedCellPts_sep_linear hn R0 hM c huC hvNotC
    rcases hSep with (h | h) | (h | h) | (h | h) | (h | h) | ⟨d, hd⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (hMemStrad 1 0 xLoC (Or.inl (by simpa only [one_mul, zero_mul, add_zero] using h)))))))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (hMemStrad 1 0 xHiC (Or.inr (by simpa only [one_mul, zero_mul, add_zero] using h)))))))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (hMemStrad 0 1 yLoC (Or.inl (by simpa only [zero_mul, one_mul, zero_add] using h))))))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _
          (hMemStrad 0 1 yHiC (Or.inr (by simpa only [zero_mul, one_mul, zero_add] using h)))))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _
          (hMemStrad 0 1 yP1Cut (Or.inr (by simpa only [zero_mul, one_mul, zero_add] using h))))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _
          (hMemStrad 0 1 yP1Cut (Or.inl (by simpa only [zero_mul, one_mul, zero_add] using h))))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (hMemStrad 0 1 yP1Lo (Or.inl (by simpa only [zero_mul, one_mul, zero_add] using h)))))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (hMemStrad 0 1 yP1Hi (Or.inr (by simpa only [zero_mul, one_mul, zero_add] using h))))
    · apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, ?_⟩
      rcases hd with h1 | h2
      · exact Finset.mem_union_left _ (hMemStrad _ _ (bLo d) (Or.inl h1))
      · exact Finset.mem_union_right _ (hMemStrad _ _ (bHi d) (Or.inr h2))
  have hCardImg : bdySq.card = (bdySq.image fun ij => (ij.1.1, ij.2.1)).card := by
    symm; refine Finset.card_image_of_injective _ fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h =>
      Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have hUAxis : U_axis.card ≤ 35 * m := by
    have h1 := hStradBd 1 0 xLoC 1 (Or.inl one_ne_zero) (by decide) (by decide)
    have h2 := hStradBd 1 0 xHiC 1 (Or.inl one_ne_zero) (by decide) (by decide)
    have h3 := hStradBd 0 1 yLoC 1 (Or.inr one_ne_zero) (by decide) (by decide)
    have h4 := hStradBd 0 1 yHiC 1 (Or.inr one_ne_zero) (by decide) (by decide)
    have h5 := hStradBd 0 1 yP1Cut 1 (Or.inr one_ne_zero) (by decide) (by decide)
    have h6 := hStradBd 0 1 yP1Lo 1 (Or.inr one_ne_zero) (by decide) (by decide)
    have h7 := hStradBd 0 1 yP1Hi 1 (Or.inr one_ne_zero) (by decide) (by decide)
    have hLe : U_axis.card ≤
        (strad 1 0 xLoC).card + (strad 1 0 xHiC).card + (strad 0 1 yLoC).card +
        (strad 0 1 yHiC).card + (strad 0 1 yP1Cut).card + (strad 0 1 yP1Lo).card +
        (strad 0 1 yP1Hi).card := by
      dsimp only [U_axis]
      have a1 := Finset.card_union_le (strad 1 0 xLoC ∪ strad 1 0 xHiC ∪ strad 0 1 yLoC ∪ strad 0 1 yHiC ∪ strad 0 1 yP1Cut ∪ strad 0 1 yP1Lo) (strad 0 1 yP1Hi)
      have a2 := Finset.card_union_le (strad 1 0 xLoC ∪ strad 1 0 xHiC ∪ strad 0 1 yLoC ∪ strad 0 1 yHiC ∪ strad 0 1 yP1Cut) (strad 0 1 yP1Lo)
      have a3 := Finset.card_union_le (strad 1 0 xLoC ∪ strad 1 0 xHiC ∪ strad 0 1 yLoC ∪ strad 0 1 yHiC) (strad 0 1 yP1Cut)
      have a4 := Finset.card_union_le (strad 1 0 xLoC ∪ strad 1 0 xHiC ∪ strad 0 1 yLoC) (strad 0 1 yHiC)
      have a5 := Finset.card_union_le (strad 1 0 xLoC ∪ strad 1 0 xHiC) (strad 0 1 yLoC)
      have a6 := Finset.card_union_le (strad 1 0 xLoC) (strad 1 0 xHiC)
      omega
    omega
  have hUB1 : U_b1.card ≤ 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1) * m := by
    calc U_b1.card
        ≤ ∑ d : PaperBand1DirIdx R0,
            (strad (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bLo d) ∪
             strad (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bHi d)).card := Finset.card_biUnion_le
      _ ≤ ∑ _d : PaperBand1DirIdx R0, (2 * (4 * max 1 R0 + 1) * m) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have hp := paperBand1Coeff_props d
          have h1 := hStradBd _ _ (bLo d) (max 1 R0) hp.1 hp.2.1 hp.2.2
          have h2 := hStradBd _ _ (bHi d) (max 1 R0) hp.1 hp.2.1 hp.2.2
          have hU := Finset.card_union_le (strad (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bLo d))
            (strad (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bHi d))
          have hMul2 : 2 * (4 * max 1 R0 + 1) * m = (4 * max 1 R0 + 1) * m + (4 * max 1 R0 + 1) * m := by ring
          omega
      _ = Fintype.card (PaperBand1DirIdx R0) * (2 * (4 * max 1 R0 + 1) * m) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1) * m := by ring
  rw [hCardImg]
  have hTot := le_trans (Finset.card_le_card hImgSub) (Finset.card_union_le U_axis U_b1)
  have hDist : (35 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) * m =
      35 * m + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1) * m := by ring
  omega

/-- **Explicit `M_dir`-Independent `D₀`-Character Cancellation Bound on Every Micro-Cell `B`**:
    For ANY `D₀ > 0` and ANY nontrivial 2D additive character `addChar2D D₀ a`
    (`¬ (D₀ ∣ a.1 ∧ D₀ ∣ a.2)`),
    ```
      ‖∑ u ∈ microSubCellPts hn R0 M_dir hm B, addChar2D D₀ a (Process.toZ u)‖
        ≤ (D₀ : ℝ) ^ 2 * ((57 + 2 * D * (4 * max 1 R0 + 1)) : ℝ) * (((n / m + 1) / D₀ + 2 : ℕ) : ℝ)!
    ```
    In particular, for `h_n = 1 / m = n^{-η₁/3}` and fixed `D₀, R0`, this is
    `O(D₀ * (n h_n + D₀)) = o(n² h_n² * e(t)^{1.2})`! -/
theorem microSubCell_char_sum_norm_le {n : ℕ} (hn : 0 < n) (R0 : ℕ) {M_dir : ℕ} (hM : 0 < M_dir)
    {m : ℕ} (hm : 0 < m) (B : MicroSubCell R0 m)
    {D₀ : ℕ} (hD₀ : 0 < D₀) (a : ℤ × ℤ) (hNonTriv : ¬ ((D₀ : ℤ) ∣ a.1 ∧ (D₀ : ℤ) ∣ a.2)) :
    ‖∑ u ∈ microSubCellPts hn R0 M_dir hm B, addChar2D D₀ a (Process.toZ u)‖ ≤
      ((D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) *
        ((n / m + 1) / D₀ + 2)) : ℕ) : ℝ) := by
  classical
  refine le_trans (char_sum_norm_le_blockBoundaryPts hD₀ a hNonTriv _) ?_
  exact_mod_cast (show (blockBoundaryPts D₀ (microSubCellPts hn R0 M_dir hm B)).card ≤
      D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) *
        ((n / m + 1) / D₀ + 2)) by
    let S := microSubCellPts hn R0 M_dir hm B
    let Bdy := blockBoundaryPts D₀ S
    -- Every `u ∈ Bdy` maps to a block `(u.1 / D₀, u.2 / D₀)` in `BoxX ×ˢ BoxY` with
    -- `BoxX.card, BoxY.card ≤ (n / m + 1) / D₀ + 2`, and each block holds at most `D₀²` points!
    let loX : ℕ := (B.ix.1 * n + m - 1) / m
    let hiX : ℕ := ((B.ix.1 + 1) * n + m - 1) / m
    let loY : ℕ := (B.iy.1 * n + m - 1) / m
    let hiY : ℕ := ((B.iy.1 + 1) * n + m - 1) / m
    let BoxX : Finset ℕ := Finset.Icc (loX / D₀) (hiX / D₀)
    let BoxY : Finset ℕ := Finset.Icc (loY / D₀) (hiY / D₀)
    have hSpan : ∀ (idx : Fin m),
        let lo := (idx.1 * n + m - 1) / m
        let hi := ((idx.1 + 1) * n + m - 1) / m
        (Finset.Icc (lo / D₀) (hi / D₀)).card ≤ (n / m + 1) / D₀ + 2 := fun idx => by
      dsimp only
      have hDiff : ((idx.1 + 1) * n + m - 1) / m ≤ (idx.1 * n + m - 1) / m + (n / m + 1) := by
        have hDM1 := Nat.div_add_mod (idx.1 * n + m - 1) m
        have hDM2 := Nat.div_add_mod ((idx.1 + 1) * n + m - 1) m
        have hDMN := Nat.div_add_mod n m
        have hM1 := Nat.mod_lt (idx.1 * n + m - 1) hm
        have hM2 := Nat.mod_lt ((idx.1 + 1) * n + m - 1) hm
        have hMN := Nat.mod_lt n hm
        have hNum : (idx.1 + 1) * n + m - 1 = (idx.1 * n + m - 1) + n := by
          have : (idx.1 + 1) * n = idx.1 * n + n := by ring
          omega
        by_contra hGt; push Not at hGt
        have h1 : m * ((idx.1 * n + m - 1) / m + (n / m + 1) + 1) ≤ m * (((idx.1 + 1) * n + m - 1) / m) :=
          Nat.mul_le_mul_left m hGt
        have h2 : m * ((idx.1 * n + m - 1) / m + (n / m + 1) + 1) =
            m * ((idx.1 * n + m - 1) / m) + m * (n / m) + 2 * m := by ring
        omega
      have hDivAdd : ((idx.1 * n + m - 1) / m + (n / m + 1)) / D₀ ≤
          (idx.1 * n + m - 1) / m / D₀ + (n / m + 1) / D₀ + 1 := by
        have h1 := Nat.div_add_mod ((idx.1 * n + m - 1) / m) D₀
        have h2 := Nat.div_add_mod (n / m + 1) D₀
        have h3 := Nat.div_add_mod ((idx.1 * n + m - 1) / m + (n / m + 1)) D₀
        have hm1 := Nat.mod_lt ((idx.1 * n + m - 1) / m) hD₀
        have hm2 := Nat.mod_lt (n / m + 1) hD₀
        by_contra hGt; push Not at hGt
        have hMul : D₀ * ((idx.1 * n + m - 1) / m / D₀ + (n / m + 1) / D₀ + 1 + 1) ≤
            D₀ * (((idx.1 * n + m - 1) / m + (n / m + 1)) / D₀) := Nat.mul_le_mul_left D₀ hGt
        have hExp : D₀ * ((idx.1 * n + m - 1) / m / D₀ + (n / m + 1) / D₀ + 1 + 1) =
            D₀ * ((idx.1 * n + m - 1) / m / D₀) + D₀ * ((n / m + 1) / D₀) + 2 * D₀ := by ring
        omega
      rw [Nat.card_Icc]
      have hMono : ((idx.1 + 1) * n + m - 1) / m / D₀ ≤
          ((idx.1 * n + m - 1) / m + (n / m + 1)) / D₀ := Nat.div_le_div_right hDiff
      have hComb : ((idx.1 + 1) * n + m - 1) / m / D₀ ≤
          (idx.1 * n + m - 1) / m / D₀ + (n / m + 1) / D₀ + 1 := le_trans hMono hDivAdd
      exact Nat.sub_le_of_le_add (by linarith only [hComb])
    have hBoxXLe : BoxX.card ≤ (n / m + 1) / D₀ + 2 := hSpan B.ix
    have hBoxYLe : BoxY.card ≤ (n / m + 1) / D₀ + 2 := hSpan B.iy
    have hMaxBox : max BoxX.card BoxY.card ≤ (n / m + 1) / D₀ + 2 := max_le hBoxXLe hBoxYLe
    let bdyBlocks : Finset (ℕ × ℕ) := Bdy.image fun u => (u.1.1 / D₀, u.2.1 / D₀)
    have hFib : Bdy.card ≤ bdyBlocks.card * D₀ ^ 2 := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun u : Fin n × Fin n => (u.1.1 / D₀, u.2.1 / D₀))
        (s := Bdy) (t := bdyBlocks) (fun u hu => Finset.mem_image_of_mem _ hu)]
      calc ∑ b ∈ bdyBlocks, (Bdy.filter fun u => (u.1.1 / D₀, u.2.1 / D₀) = b).card
          ≤ ∑ _b ∈ bdyBlocks, D₀ ^ 2 := by
            refine Finset.sum_le_sum fun b _ => ?_
            have hInj : Set.InjOn (fun u : Fin n × Fin n => (u.1.1 % D₀, u.2.1 % D₀))
                ((Bdy.filter fun u => (u.1.1 / D₀, u.2.1 / D₀) = b : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
              intro u₁ hu₁ u₂ hu₂ hEq
              have h1 := (Finset.mem_filter.mp hu₁).2
              have h2 := (Finset.mem_filter.mp hu₂).2
              have hdx : u₁.1.1 / D₀ = u₂.1.1 / D₀ := (congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm
              have hdy : u₁.2.1 / D₀ = u₂.2.1 / D₀ := (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
              have hmx : u₁.1.1 % D₀ = u₂.1.1 % D₀ := congrArg Prod.fst hEq
              have hmy : u₁.2.1 % D₀ = u₂.2.1 % D₀ := congrArg Prod.snd hEq
              have hx : u₁.1.1 = u₂.1.1 := by
                have hA := Nat.div_add_mod u₁.1.1 D₀
                have hB := Nat.div_add_mod u₂.1.1 D₀
                rw [hdx, hmx] at hA; omega
              have hy : u₁.2.1 = u₂.2.1 := by
                have hA := Nat.div_add_mod u₁.2.1 D₀
                have hB := Nat.div_add_mod u₂.2.1 D₀
                rw [hdy, hmy] at hA; omega
              exact Prod.ext (Fin.ext hx) (Fin.ext hy)
            have hSubR : ((Bdy.filter fun u => (u.1.1 / D₀, u.2.1 / D₀) = b).image
                fun u => (u.1.1 % D₀, u.2.1 % D₀)) ⊆ Finset.range D₀ ×ˢ Finset.range D₀ := by
              intro p hp; rcases Finset.mem_image.mp hp with ⟨u, _, rfl⟩
              exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hD₀), Finset.mem_range.mpr (Nat.mod_lt _ hD₀)⟩
            calc (Bdy.filter fun u => (u.1.1 / D₀, u.2.1 / D₀) = b).card
                = ((Bdy.filter fun u => (u.1.1 / D₀, u.2.1 / D₀) = b).image
                    fun u => (u.1.1 % D₀, u.2.1 % D₀)).card := (Finset.card_image_of_injOn hInj).symm
              _ ≤ (Finset.range D₀ ×ˢ Finset.range D₀).card := Finset.card_le_card hSubR
              _ = D₀ ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]
        _ = bdyBlocks.card * D₀ ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
    -- Cover `bdyBlocks` by: `2` grid-edge strips + `11` axis straddling sets + `2 * D` Band-1 straddling sets!
    let strad : ℤ → ℤ → ℤ → Finset (ℕ × ℕ) := fun α β T =>
      (BoxX ×ˢ BoxY).filter fun b =>
        ∃ dx₁ < D₀, ∃ dy₁ < D₀, ∃ dx₂ < D₀, ∃ dy₂ < D₀,
          α * ((b.1 * D₀ + dx₁ : ℕ) : ℤ) + β * ((b.2 * D₀ + dy₁ : ℕ) : ℤ) < T ∧
          T ≤ α * ((b.1 * D₀ + dx₂ : ℕ) : ℤ) + β * ((b.2 * D₀ + dy₂ : ℕ) : ℤ)
    let xLoC : ℤ := ((B.cell.coarseCell.1.1 : ℤ) * (n : ℤ) + 399) / 400
    let xHiC : ℤ := (((B.cell.coarseCell.1.1 + 1 : ℕ) : ℤ) * (n : ℤ) + 399) / 400
    let yLoC : ℤ := ((B.cell.coarseCell.2.1 : ℤ) * (n : ℤ) + 399) / 400
    let yHiC : ℤ := (((B.cell.coarseCell.2.1 + 1 : ℕ) : ℤ) * (n : ℤ) + 399) / 400
    let yP1Cut : ℤ := (3 * (n : ℤ) + 7) / 8
    let yP1Lo : ℤ := match B.cell.phase1Slice with
      | some s => ((s.1 : ℤ) * (3 * (n : ℤ)) + 79999) / 80000
      | none => 0
    let yP1Hi : ℤ := match B.cell.phase1Slice with
      | some s => (((s.1 + 1 : ℕ) : ℤ) * (3 * (n : ℤ)) + 79999) / 80000
      | none => 0
    let bLo : PaperBand1DirIdx R0 → ℤ := fun d => (B.cell.band1Band d * (n : ℤ) + (M_dir : ℤ) - 1) / (M_dir : ℤ)
    let bHi : PaperBand1DirIdx R0 → ℤ := fun d => ((B.cell.band1Band d + 1) * (n : ℤ) + (M_dir : ℤ) - 1) / (M_dir : ℤ)
    let U_edge : Finset (ℕ × ℕ) :=
      ((BoxX ×ˢ BoxY).filter fun b => b.1 = (n - 1) / D₀) ∪
      ((BoxX ×ˢ BoxY).filter fun b => b.2 = (n - 1) / D₀)
    let U_sq : Finset (ℕ × ℕ) :=
      strad 1 0 (loX : ℤ) ∪ strad 1 0 (hiX : ℤ) ∪ strad 0 1 (loY : ℤ) ∪ strad 0 1 (hiY : ℤ)
    let U_axis : Finset (ℕ × ℕ) :=
      strad 1 0 xLoC ∪ strad 1 0 xHiC ∪ strad 0 1 yLoC ∪ strad 0 1 yHiC ∪
      strad 0 1 yP1Cut ∪ strad 0 1 yP1Lo ∪ strad 0 1 yP1Hi
    let U_b1 : Finset (ℕ × ℕ) :=
      (Finset.univ : Finset (PaperBand1DirIdx R0)).biUnion fun d =>
        strad (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bLo d) ∪
        strad (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bHi d)
    have hBdySub : bdyBlocks ⊆ U_edge ∪ U_sq ∪ U_axis ∪ U_b1 := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨u, huBdy, rfl⟩
      have huS : u ∈ S := (Finset.mem_filter.mp huBdy).1
      have hNotInt : ¬ isBlockInterior D₀ S u := (Finset.mem_filter.mp huBdy).2
      have huSq : u ∈ microSquarePts hn hm B.ix B.iy := microSubCellPts_subset_square hn R0 M_dir hm B huS
      have huC : u ∈ paperRefinedCellPts hn R0 M_dir B.cell := microSubCellPts_subset_cell hn R0 M_dir hm B huS
      have hCoordB : ∀ (idx : Fin m) (x : ℕ), (m * x) / n = idx.1 →
          (idx.1 * n + m - 1) / m ≤ x ∧ x < ((idx.1 + 1) * n + m - 1) / m := fun idx x hx => by
        have hb := microCoord_bounds hn hm hx
        have h1 : (idx.1 * n + m - 1) / m ≤ x := (Nat.div_le_iff_le_mul_add_pred hm).mpr (by omega)
        have h2 : x < ((idx.1 + 1) * n + m - 1) / m := by
          have hExp : x.succ * m = m * x + m := by rw [Nat.succ_eq_add_one]; ring
          exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hm).mpr (by omega))
        exact ⟨h1, h2⟩
      unfold microSquarePts at huSq; rw [Finset.mem_filter] at huSq
      have huX := hCoordB B.ix u.1.1 (congrArg (fun p : Fin m × Fin m => p.1.1) huSq.2)
      have huY := hCoordB B.iy u.2.1 (congrArg (fun p : Fin m × Fin m => p.2.1) huSq.2)
      have hBoxMem : (u.1.1 / D₀, u.2.1 / D₀) ∈ BoxX ×ˢ BoxY :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_le_div_right huX.1, Nat.div_le_div_right huX.2.le⟩,
                                Finset.mem_Icc.mpr ⟨Nat.div_le_div_right huY.1, Nat.div_le_div_right huY.2.le⟩⟩
      by_cases hEdgeX : ¬ ((u.1.1 / D₀ + 1) * D₀ ≤ n)
      · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
        apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨hBoxMem, ?_⟩
        have hLe : u.1.1 / D₀ ≤ (n - 1) / D₀ := Nat.div_le_div_right (by omega)
        have hGe : (n - 1) / D₀ ≤ u.1.1 / D₀ := by
          have := Nat.div_mul_le_self (n - 1) D₀
          by_contra hLt; push Not at hLt
          have h1 : (u.1.1 / D₀ + 1) * D₀ ≤ ((n - 1) / D₀) * D₀ := Nat.mul_le_mul_right D₀ hLt
          omega
        omega
      · push Not at hEdgeX
        by_cases hEdgeY : ¬ ((u.2.1 / D₀ + 1) * D₀ ≤ n)
        · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
          apply Finset.mem_union_right
          refine Finset.mem_filter.mpr ⟨hBoxMem, ?_⟩
          have hLe : u.2.1 / D₀ ≤ (n - 1) / D₀ := Nat.div_le_div_right (by omega)
          have hGe : (n - 1) / D₀ ≤ u.2.1 / D₀ := by
            have := Nat.div_mul_le_self (n - 1) D₀
            by_contra hLt; push Not at hLt
            have h1 : (u.2.1 / D₀ + 1) * D₀ ≤ ((n - 1) / D₀) * D₀ := Nat.mul_le_mul_right D₀ hLt
            omega
          omega
        · push Not at hEdgeY
          -- Inside `[0, n)²`, there exists `(vx, vy) < (D₀, D₀)` whose block point `v` is NOT in `S`!
          have hExV : ∃ dx < D₀, ∃ dy < D₀,
              ∃ h1 : u.1.1 / D₀ * D₀ + dx < n, ∃ h2 : u.2.1 / D₀ * D₀ + dy < n,
              (⟨u.1.1 / D₀ * D₀ + dx, h1⟩, ⟨u.2.1 / D₀ * D₀ + dy, h2⟩) ∉ S := by
            by_contra hAll; push Not at hAll
            apply hNotInt
            refine ⟨hEdgeX, hEdgeY, fun dx hdx dy hdy => ?_⟩
            have h1 : u.1.1 / D₀ * D₀ + dx < n := by
              have : (u.1.1 / D₀ + 1) * D₀ = u.1.1 / D₀ * D₀ + D₀ := by ring
              omega
            have h2 : u.2.1 / D₀ * D₀ + dy < n := by
              have : (u.2.1 / D₀ + 1) * D₀ = u.2.1 / D₀ * D₀ + D₀ := by ring
              omega
            exact ⟨h1, h2, hAll dx hdx dy hdy h1 h2⟩
          rcases hExV with ⟨vx, hvx, vy, hvy, hv1, hv2, hvNotS⟩
          let v : Fin n × Fin n := (⟨u.1.1 / D₀ * D₀ + vx, hv1⟩, ⟨u.2.1 / D₀ * D₀ + vy, hv2⟩)
          have hux : u.1.1 % D₀ < D₀ := Nat.mod_lt _ hD₀
          have huy : u.2.1 % D₀ < D₀ := Nat.mod_lt _ hD₀
          have huxEq : u.1.1 / D₀ * D₀ + u.1.1 % D₀ = u.1.1 := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
          have huyEq : u.2.1 / D₀ * D₀ + u.2.1 % D₀ = u.2.1 := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
          have hMemStrad : ∀ (α β T : ℤ),
              (α * (v.1.1 : ℤ) + β * (v.2.1 : ℤ) < T ∧ T ≤ α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ)) ∨
              (α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ) < T ∧ T ≤ α * (v.1.1 : ℤ) + β * (v.2.1 : ℤ)) →
              (u.1.1 / D₀, u.2.1 / D₀) ∈ strad α β T := fun α β T hSep => by
            refine Finset.mem_filter.mpr ⟨hBoxMem, ?_⟩
            rcases hSep with ⟨hLt, hGe⟩ | ⟨hLt, hGe⟩
            · exact ⟨vx, hvx, vy, hvy, u.1.1 % D₀, hux, u.2.1 % D₀, huy, hLt, by rw [huxEq, huyEq]; exact hGe⟩
            · exact ⟨u.1.1 % D₀, hux, u.2.1 % D₀, huy, vx, hvx, vy, hvy, by rw [huxEq, huyEq]; exact hLt, hGe⟩
          by_cases hvInSq : microSquareOfPt hn hm v = (B.ix, B.iy)
          · -- `v` is in the micro-square, so `v ∉ paperRefinedCellPts B.cell`!
            have hvNotC : v ∉ paperRefinedCellPts hn R0 M_dir B.cell := fun hC =>
              hvNotS ((mem_microSubCellPts_iff hn R0 M_dir hm B v).mpr ⟨hC, hvInSq⟩)
            have hSep := paperRefinedCellPts_sep_linear hn R0 hM B.cell huC hvNotC
            rcases hSep with (h | h) | (h | h) | (h | h) | (h | h) | ⟨d, hd⟩
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (hMemStrad 1 0 xLoC (Or.inl (by simpa only [one_mul, zero_mul, add_zero] using h))))))))))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (hMemStrad 1 0 xHiC (Or.inr (by simpa only [one_mul, zero_mul, add_zero] using h))))))))))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (hMemStrad 0 1 yLoC (Or.inl (by simpa only [zero_mul, one_mul, zero_add] using h)))))))))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_right _
                  (hMemStrad 0 1 yHiC (Or.inr (by simpa only [zero_mul, one_mul, zero_add] using h))))))))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _
                  (hMemStrad 0 1 yP1Cut (Or.inr (by simpa only [zero_mul, one_mul, zero_add] using h)))))))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _
                  (hMemStrad 0 1 yP1Cut (Or.inl (by simpa only [zero_mul, one_mul, zero_add] using h)))))))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (hMemStrad 0 1 yP1Lo (Or.inl (by simpa only [zero_mul, one_mul, zero_add] using h))))))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
                (hMemStrad 0 1 yP1Hi (Or.inr (by simpa only [zero_mul, one_mul, zero_add] using h)))))
            · apply Finset.mem_union_right
              refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, ?_⟩
              rcases hd with h1 | h2
              · exact Finset.mem_union_left _ (hMemStrad _ _ (bLo d) (Or.inl h1))
              · exact Finset.mem_union_right _ (hMemStrad _ _ (bHi d) (Or.inr h2))
          · -- `v` escaped the micro-square, so `v` violates `loX ≤ v.1 < hiX` or `loY ≤ v.2 < hiY`!
            have hNotBoth : ¬ ((loX ≤ v.1.1 ∧ v.1.1 < hiX) ∧ (loY ≤ v.2.1 ∧ v.2.1 < hiY)) := by
              rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
              apply hvInSq
              have hEqCoord : ∀ (idx : Fin m) (x : ℕ),
                  (idx.1 * n + m - 1) / m ≤ x → x < ((idx.1 + 1) * n + m - 1) / m → (m * x) / n = idx.1 := by
                intro idx x hlo hhi
                have hLo : idx.1 * n ≤ m * x := by
                  have hMul : ((idx.1 * n + m - 1) / m) * m ≤ x * m := Nat.mul_le_mul_right m hlo
                  have := Nat.lt_div_mul_add (a := idx.1 * n + m - 1) hm
                  rw [Nat.mul_comm x m] at hMul; omega
                have hHi : m * x < (idx.1 + 1) * n := by
                  have hMul : (x + 1) * m ≤ (((idx.1 + 1) * n + m - 1) / m) * m := Nat.mul_le_mul_right m hhi
                  have hDiv := Nat.div_mul_le_self ((idx.1 + 1) * n + m - 1) m
                  have hExp : (x + 1) * m = m * x + m := by ring
                  omega
                have hA := (Nat.le_div_iff_mul_le hn).mpr hLo
                have hB := (Nat.div_lt_iff_lt_mul hn).mpr hHi
                omega
              exact Prod.ext (Fin.ext (hEqCoord B.ix v.1.1 h1 h2)) (Fin.ext (hEqCoord B.iy v.2.1 h3 h4))
            apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
            by_cases h1 : v.1.1 < loX
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (hMemStrad 1 0 (loX : ℤ) (Or.inl ⟨by simp only [one_mul, zero_mul, add_zero]; exact_mod_cast h1,
                  by simp only [one_mul, zero_mul, add_zero]; exact_mod_cast huX.1⟩))))
            · by_cases h2 : hiX ≤ v.1.1
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (hMemStrad 1 0 (hiX : ℤ) (Or.inr ⟨by simp only [one_mul, zero_mul, add_zero]; exact_mod_cast huX.2,
                    by simp only [one_mul, zero_mul, add_zero]; exact_mod_cast h2⟩))))
              · by_cases h3 : v.2.1 < loY
                · exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (hMemStrad 0 1 (loY : ℤ) (Or.inl ⟨by simp only [zero_mul, one_mul, zero_add]; exact_mod_cast h3,
                      by simp only [zero_mul, one_mul, zero_add]; exact_mod_cast huY.1⟩)))
                · have h4 : hiY ≤ v.2.1 := by omega
                  exact Finset.mem_union_right _
                    (hMemStrad 0 1 (hiY : ℤ) (Or.inr ⟨by simp only [zero_mul, one_mul, zero_add]; exact_mod_cast huY.2,
                      by simp only [zero_mul, one_mul, zero_add]; exact_mod_cast h4⟩))
    have hStradBd : ∀ α β T R, (α ≠ 0 ∨ β ≠ 0) → α.natAbs ≤ R → β.natAbs ≤ R →
        (strad α β T).card ≤ (4 * R + 1) * ((n / m + 1) / D₀ + 2) := fun α β T R hNe hα hβ =>
      le_trans (card_straddling_blocks_linear_le hD₀ BoxX BoxY α β T R hNe hα hβ)
        (Nat.mul_le_mul_left _ hMaxBox)
    have hUEdge : U_edge.card ≤ 2 * ((n / m + 1) / D₀ + 2) := by
      have h1 : ((BoxX ×ˢ BoxY).filter fun b => b.1 = (n - 1) / D₀).card ≤ BoxY.card := by
        have hInj : Set.InjOn Prod.snd (((BoxX ×ˢ BoxY).filter fun b => b.1 = (n - 1) / D₀ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
          fun b₁ h₁ b₂ h₂ h => Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) h
        calc _ = (((BoxX ×ˢ BoxY).filter fun b => b.1 = (n - 1) / D₀).image Prod.snd).card :=
              (Finset.card_image_of_injOn hInj).symm
          _ ≤ BoxY.card := Finset.card_le_card fun y hy => by
              rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
              exact (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).2
      have h2 : ((BoxX ×ˢ BoxY).filter fun b => b.2 = (n - 1) / D₀).card ≤ BoxX.card := by
        have hInj : Set.InjOn Prod.fst (((BoxX ×ˢ BoxY).filter fun b => b.2 = (n - 1) / D₀ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
          fun b₁ h₁ b₂ h₂ h => Prod.ext h ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
        calc _ = (((BoxX ×ˢ BoxY).filter fun b => b.2 = (n - 1) / D₀).image Prod.fst).card :=
              (Finset.card_image_of_injOn hInj).symm
          _ ≤ BoxX.card := Finset.card_le_card fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
              exact (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
      have hU := Finset.card_union_le ((BoxX ×ˢ BoxY).filter fun b => b.1 = (n - 1) / D₀)
        ((BoxX ×ˢ BoxY).filter fun b => b.2 = (n - 1) / D₀)
      dsimp only [U_edge]; omega
    have hUSq : U_sq.card ≤ 20 * ((n / m + 1) / D₀ + 2) := by
      have h1 := hStradBd 1 0 (loX : ℤ) 1 (Or.inl one_ne_zero) (by decide) (by decide)
      have h2 := hStradBd 1 0 (hiX : ℤ) 1 (Or.inl one_ne_zero) (by decide) (by decide)
      have h3 := hStradBd 0 1 (loY : ℤ) 1 (Or.inr one_ne_zero) (by decide) (by decide)
      have h4 := hStradBd 0 1 (hiY : ℤ) 1 (Or.inr one_ne_zero) (by decide) (by decide)
      have hU1 := Finset.card_union_le (strad 1 0 (loX : ℤ) ∪ strad 1 0 (hiX : ℤ) ∪ strad 0 1 (loY : ℤ)) (strad 0 1 (hiY : ℤ))
      have hU2 := Finset.card_union_le (strad 1 0 (loX : ℤ) ∪ strad 1 0 (hiX : ℤ)) (strad 0 1 (loY : ℤ))
      have hU3 := Finset.card_union_le (strad 1 0 (loX : ℤ)) (strad 1 0 (hiX : ℤ))
      dsimp only [U_sq]; omega
    have hUAxis : U_axis.card ≤ 35 * ((n / m + 1) / D₀ + 2) := by
      have h1 := hStradBd 1 0 xLoC 1 (Or.inl one_ne_zero) (by decide) (by decide)
      have h2 := hStradBd 1 0 xHiC 1 (Or.inl one_ne_zero) (by decide) (by decide)
      have h3 := hStradBd 0 1 yLoC 1 (Or.inr one_ne_zero) (by decide) (by decide)
      have h4 := hStradBd 0 1 yHiC 1 (Or.inr one_ne_zero) (by decide) (by decide)
      have h5 := hStradBd 0 1 yP1Cut 1 (Or.inr one_ne_zero) (by decide) (by decide)
      have h6 := hStradBd 0 1 yP1Lo 1 (Or.inr one_ne_zero) (by decide) (by decide)
      have h7 := hStradBd 0 1 yP1Hi 1 (Or.inr one_ne_zero) (by decide) (by decide)
      have hU1 := Finset.card_union_le (strad 1 0 xLoC ∪ strad 1 0 xHiC ∪ strad 0 1 yLoC ∪ strad 0 1 yHiC ∪ strad 0 1 yP1Cut ∪ strad 0 1 yP1Lo) (strad 0 1 yP1Hi)
      have hU2 := Finset.card_union_le (strad 1 0 xLoC ∪ strad 1 0 xHiC ∪ strad 0 1 yLoC ∪ strad 0 1 yHiC ∪ strad 0 1 yP1Cut) (strad 0 1 yP1Lo)
      have hU3 := Finset.card_union_le (strad 1 0 xLoC ∪ strad 1 0 xHiC ∪ strad 0 1 yLoC ∪ strad 0 1 yHiC) (strad 0 1 yP1Cut)
      have hU4 := Finset.card_union_le (strad 1 0 xLoC ∪ strad 1 0 xHiC ∪ strad 0 1 yLoC) (strad 0 1 yHiC)
      have hU5 := Finset.card_union_le (strad 1 0 xLoC ∪ strad 1 0 xHiC) (strad 0 1 yLoC)
      have hU6 := Finset.card_union_le (strad 1 0 xLoC) (strad 1 0 xHiC)
      dsimp only [U_axis]; omega
    have hUB1 : U_b1.card ≤ 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1) * ((n / m + 1) / D₀ + 2) := by
      calc U_b1.card
          ≤ ∑ d : PaperBand1DirIdx R0,
              (strad (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bLo d) ∪
               strad (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bHi d)).card := Finset.card_biUnion_le
        _ ≤ ∑ _d : PaperBand1DirIdx R0, (2 * (4 * max 1 R0 + 1) * ((n / m + 1) / D₀ + 2)) := by
            refine Finset.sum_le_sum fun d _ => ?_
            have hp := paperBand1Coeff_props d
            have h1 := hStradBd _ _ (bLo d) (max 1 R0) hp.1 hp.2.1 hp.2.2
            have h2 := hStradBd _ _ (bHi d) (max 1 R0) hp.1 hp.2.1 hp.2.2
            have hU := Finset.card_union_le (strad (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bLo d))
              (strad (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bHi d))
            have hMul2 : 2 * (4 * max 1 R0 + 1) * ((n / m + 1) / D₀ + 2) =
                (4 * max 1 R0 + 1) * ((n / m + 1) / D₀ + 2) +
                (4 * max 1 R0 + 1) * ((n / m + 1) / D₀ + 2) := by ring
            omega
        _ = Fintype.card (PaperBand1DirIdx R0) * (2 * (4 * max 1 R0 + 1) * ((n / m + 1) / D₀ + 2)) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1) * ((n / m + 1) / D₀ + 2) := by ring
    have hBlocksLe : bdyBlocks.card ≤
        (57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) * ((n / m + 1) / D₀ + 2) := by
      have h1 := Finset.card_le_card hBdySub
      have h2 := Finset.card_union_le (U_edge ∪ U_sq ∪ U_axis) U_b1
      have h3 := Finset.card_union_le (U_edge ∪ U_sq) U_axis
      have h4 := Finset.card_union_le U_edge U_sq
      have hDist : (57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) * ((n / m + 1) / D₀ + 2) =
          2 * ((n / m + 1) / D₀ + 2) + 20 * ((n / m + 1) / D₀ + 2) + 35 * ((n / m + 1) / D₀ + 2) +
          2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1) * ((n / m + 1) / D₀ + 2) := by ring
      omega
    calc Bdy.card ≤ bdyBlocks.card * D₀ ^ 2 := hFib
      _ = D₀ ^ 2 * bdyBlocks.card := Nat.mul_comm _ _
      _ ≤ D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) *
            ((n / m + 1) / D₀ + 2)) := Nat.mul_le_mul_left _ hBlocksLe)

/-- Real & imaginary parts of the `D₀`-character sum on any micro-cell `B`. -/
theorem microSubCell_char_re_im_le {n : ℕ} (hn : 0 < n) (R0 : ℕ) {M_dir : ℕ} (hM : 0 < M_dir)
    {m : ℕ} (hm : 0 < m) (B : MicroSubCell R0 m)
    {D₀ : ℕ} (hD₀ : 0 < D₀) (a : ℤ × ℤ) (hNonTriv : ¬ ((D₀ : ℤ) ∣ a.1 ∧ (D₀ : ℤ) ∣ a.2)) :
    |∑ u ∈ microSubCellPts hn R0 M_dir hm B, (addChar2D D₀ a (Process.toZ u)).re| ≤
      ((D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) *
        ((n / m + 1) / D₀ + 2)) : ℕ) : ℝ) ∧
    |∑ u ∈ microSubCellPts hn R0 M_dir hm B, (addChar2D D₀ a (Process.toZ u)).im| ≤
      ((D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) *
        ((n / m + 1) / D₀ + 2)) : ℕ) : ℝ) := by
  have h := microSubCell_char_sum_norm_le hn R0 hM hm B hD₀ a hNonTriv
  rw [← Complex.re_sum, ← Complex.im_sum]
  exact ⟨le_trans (Complex.abs_re_le_norm _) h, le_trans (Complex.abs_im_le_norm _) h⟩

end NoThreeInLine.Closure
