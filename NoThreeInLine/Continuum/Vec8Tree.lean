import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import NoThreeInLine.Cert.Basic
import NoThreeInLine.Continuum.GridDensityInt
import NoThreeInLine.Continuum.DirectionalCap
import NoThreeInLine.Continuum.QuadtreeCore
import NoThreeInLine.Continuum.QuadtreeBridge

/-!
# Depth-3 `8`-ary Tree Representation (`Vec8`) for Pure-Kernel Certificate Verification

Replaces `O(M²)` linked-list `Array.get!` traversal inside the Lean 4 kernel with an `O(1)`
(3-branch) 8-ary tree of capacity `512 ≥ 400`:
- `Vec8.get512`: constant-time 3-step lookup (`< 512`) inside pure kernel WHNF;
- `Vec8.sumNat`, `Vec8.maxNat`, `sumGridTree`, `maxGridTree`: pure structural tree folds;
- `gridTreeToArray`: exact bridge back to `Array ℕ` (`gridDensity`, `DirectionalCap`, `QuadtreeBridge`),
  proving `sumGridTree`, `maxGridTree`, row/col/diag/half-slope sums, and transpose match the
  existing `Array ℕ` continuum soundness theorems with **ZERO `native_decide`** and **ZERO `sorry`**!
-/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert

/-- 8-way selector helper (`0..7`). -/
@[inline] def pick8 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : ℕ → α
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
  | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7

/-- 8-way maximum helper. -/
@[inline] def max8 (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) : ℕ :=
  max (max (max a0 a1) (max a2 a3)) (max (max a4 a5) (max a6 a7))

lemma pick8_map {α β : Type} (f : α → β) (a0 a1 a2 a3 a4 a5 a6 a7 : α) (i : ℕ) :
    pick8 (f a0) (f a1) (f a2) (f a3) (f a4) (f a5) (f a6) (f a7) i =
      f (pick8 a0 a1 a2 a3 a4 a5 a6 a7 i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl

lemma pick8_le_max8 (a0 a1 a2 a3 a4 a5 a6 a7 i : ℕ) :
    pick8 a0 a1 a2 a3 a4 a5 a6 a7 i ≤ max8 a0 a1 a2 a3 a4 a5 a6 a7 := by
  unfold max8
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => simp only [pick8]; omega

lemma sum_range_8_pick8 (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) :
    (∑ i ∈ Finset.range 8, pick8 a0 a1 a2 a3 a4 a5 a6 a7 i) =
      a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 := by
  simp [Finset.sum_range_succ, pick8]

/-- Balanced 8-ary tree (used at depth 3 for capacity `8³ = 512 ≥ 400`). -/
inductive Vec8 (α : Type) where
  | leaf (a0 a1 a2 a3 a4 a5 a6 a7 : α)
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : Vec8 α)

/-- Functorial map over `Vec8`. -/
def Vec8.map {α β : Type} (f : α → β) : Vec8 α → Vec8 β
  | .leaf a0 a1 a2 a3 a4 a5 a6 a7 =>
    .leaf (f a0) (f a1) (f a2) (f a3) (f a4) (f a5) (f a6) (f a7)
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    .node (c0.map f) (c1.map f) (c2.map f) (c3.map f)
          (c4.map f) (c5.map f) (c6.map f) (c7.map f)

/-- Leaf-level 8-way lookup (`0 ≤ i < 8`). -/
@[inline] def Vec8.get8 {α : Type} : Vec8 α → ℕ → α
  | .leaf a0 a1 a2 a3 a4 a5 a6 a7, i => pick8 a0 a1 a2 a3 a4 a5 a6 a7 i
  | .node c0 _ _ _ _ _ _ _, _ => c0.get8 0

/-- Depth-2 (capacity 64) 8-ary lookup. -/
@[inline] def Vec8.get64 {α : Type} : Vec8 α → ℕ → α
  | .node d0 d1 d2 d3 d4 d5 d6 d7, r => (pick8 d0 d1 d2 d3 d4 d5 d6 d7 (r / 8)).get8 (r % 8)
  | .leaf a0 _ _ _ _ _ _ _, _ => a0

/-- Depth-3 (capacity 512) 8-ary lookup (3 pattern matches, zero list traversal!). -/
@[inline] def Vec8.get512 {α : Type} : Vec8 α → ℕ → α
  | .node c0 c1 c2 c3 c4 c5 c6 c7, i => (pick8 c0 c1 c2 c3 c4 c5 c6 c7 (i / 64)).get64 (i % 64)
  | .leaf a0 _ _ _ _ _ _ _, _ => a0

/-- 2D lookup `(u, v) ↦ grid[u, v]` on a `Vec8 (Vec8 ℕ)` grid (`u, v < 512`). -/
@[inline] def gridTreeGet (g : Vec8 (Vec8 ℕ)) (u v : ℕ) : ℕ :=
  (g.get512 u).get512 v

/-- Structural sum of all leaves of a `Vec8 ℕ`. -/
def Vec8.sumNat : Vec8 ℕ → ℕ
  | .leaf a0 a1 a2 a3 a4 a5 a6 a7 => a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    c0.sumNat + c1.sumNat + c2.sumNat + c3.sumNat + c4.sumNat + c5.sumNat + c6.sumNat + c7.sumNat

/-- Structural maximum of all leaves of a `Vec8 ℕ`. -/
def Vec8.maxNat : Vec8 ℕ → ℕ
  | .leaf a0 a1 a2 a3 a4 a5 a6 a7 => max8 a0 a1 a2 a3 a4 a5 a6 a7
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    max8 c0.maxNat c1.maxNat c2.maxNat c3.maxNat c4.maxNat c5.maxNat c6.maxNat c7.maxNat

/-- Structural total sum of a `Vec8 (Vec8 ℕ)` grid. -/
def sumGridTree (g : Vec8 (Vec8 ℕ)) : ℕ := (g.map Vec8.sumNat).sumNat

/-- Structural maximum entry of a `Vec8 (Vec8 ℕ)` grid. -/
def maxGridTree (g : Vec8 (Vec8 ℕ)) : ℕ := (g.map Vec8.maxNat).maxNat

/-- Depth predicate ensuring a `Vec8` has exact depth `d` (`d = 0` leaf, `d = 2` depth-3 capacity 512). -/
def Vec8.HasDepth {α : Type} : ℕ → Vec8 α → Prop
  | 0, .leaf _ _ _ _ _ _ _ _ => True
  | 0, .node _ _ _ _ _ _ _ _ => False
  | _ + 1, .leaf _ _ _ _ _ _ _ _ => False
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    c0.HasDepth d ∧ c1.HasDepth d ∧ c2.HasDepth d ∧ c3.HasDepth d ∧
    c4.HasDepth d ∧ c5.HasDepth d ∧ c6.HasDepth d ∧ c7.HasDepth d

/-- Decidable check for `Vec8.HasDepth d t`. -/
def Vec8.checkDepth {α : Type} : ℕ → Vec8 α → Bool
  | 0, .leaf _ _ _ _ _ _ _ _ => true
  | 0, .node _ _ _ _ _ _ _ _ => false
  | _ + 1, .leaf _ _ _ _ _ _ _ _ => false
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    c0.checkDepth d && c1.checkDepth d && c2.checkDepth d && c3.checkDepth d &&
    c4.checkDepth d && c5.checkDepth d && c6.checkDepth d && c7.checkDepth d

lemma Vec8.hasDepth_of_checkDepth {α : Type} :
    ∀ (d : ℕ) (t : Vec8 α), t.checkDepth d = true → t.HasDepth d
  | 0, .leaf _ _ _ _ _ _ _ _, _ => trivial
  | 0, .node _ _ _ _ _ _ _ _, h => by simp [Vec8.checkDepth] at h
  | _ + 1, .leaf _ _ _ _ _ _ _ _, h => by simp [Vec8.checkDepth] at h
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7, h => by
    simp only [Vec8.checkDepth, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨hasDepth_of_checkDepth d c0 h0, hasDepth_of_checkDepth d c1 h1,
           hasDepth_of_checkDepth d c2 h2, hasDepth_of_checkDepth d c3 h3,
           hasDepth_of_checkDepth d c4 h4, hasDepth_of_checkDepth d c5 h5,
           hasDepth_of_checkDepth d c6 h6, hasDepth_of_checkDepth d c7 h7⟩

lemma Vec8.map_hasDepth {α β : Type} (f : α → β) :
    ∀ (d : ℕ) (t : Vec8 α), t.HasDepth d → (t.map f).HasDepth d
  | 0, .leaf _ _ _ _ _ _ _ _, _ => trivial
  | 0, .node _ _ _ _ _ _ _ _, h => False.elim h
  | _ + 1, .leaf _ _ _ _ _ _ _ _, h => False.elim h
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ =>
    ⟨map_hasDepth f d c0 h0, map_hasDepth f d c1 h1, map_hasDepth f d c2 h2, map_hasDepth f d c3 h3,
     map_hasDepth f d c4 h4, map_hasDepth f d c5 h5, map_hasDepth f d c6 h6, map_hasDepth f d c7 h7⟩

lemma Vec8.get8_map {α β : Type} (f : α → β) (t : Vec8 α) (i : ℕ) :
    (t.map f).get8 i = f (t.get8 i) := by
  induction t generalizing i with
  | leaf a0 a1 a2 a3 a4 a5 a6 a7 => exact pick8_map f a0 a1 a2 a3 a4 a5 a6 a7 i
  | node c0 _ _ _ _ _ _ _ ih0 _ _ _ _ _ _ _ => exact ih0 0

lemma Vec8.get64_map {α β : Type} (f : α → β) (t : Vec8 α) (i : ℕ) :
    (t.map f).get64 i = f (t.get64 i) := by
  cases t with
  | leaf => rfl
  | node d0 d1 d2 d3 d4 d5 d6 d7 =>
    simp only [Vec8.map, Vec8.get64, pick8_map, Vec8.get8_map]

lemma Vec8.get512_map {α β : Type} (f : α → β) (t : Vec8 α) (i : ℕ) :
    (t.map f).get512 i = f (t.get512 i) := by
  cases t with
  | leaf => rfl
  | node c0 c1 c2 c3 c4 c5 c6 c7 =>
    simp only [Vec8.map, Vec8.get512, pick8_map, Vec8.get64_map]

lemma Vec8.get8_le_maxNat {t : Vec8 ℕ} (ht : t.HasDepth 0) (i : ℕ) :
    t.get8 i ≤ t.maxNat := by
  cases t with
  | leaf a0 a1 a2 a3 a4 a5 a6 a7 => exact pick8_le_max8 a0 a1 a2 a3 a4 a5 a6 a7 i
  | node => cases ht

lemma Vec8.get64_le_maxNat {t : Vec8 ℕ} (ht : t.HasDepth 1) (i : ℕ) :
    t.get64 i ≤ t.maxNat := by
  cases t with
  | leaf => cases ht
  | node d0 d1 d2 d3 d4 d5 d6 d7 =>
    rcases ht with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    unfold Vec8.get64 Vec8.maxNat
    have hPick : (pick8 d0 d1 d2 d3 d4 d5 d6 d7 (i / 8)).HasDepth 0 := by
      match i / 8 with
      | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
      | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | _ + 7 => exact h7
    calc (pick8 d0 d1 d2 d3 d4 d5 d6 d7 (i / 8)).get8 (i % 8)
        ≤ (pick8 d0 d1 d2 d3 d4 d5 d6 d7 (i / 8)).maxNat := Vec8.get8_le_maxNat hPick (i % 8)
      _ = pick8 d0.maxNat d1.maxNat d2.maxNat d3.maxNat d4.maxNat d5.maxNat d6.maxNat d7.maxNat (i / 8) :=
          (pick8_map Vec8.maxNat d0 d1 d2 d3 d4 d5 d6 d7 (i / 8)).symm
      _ ≤ max8 d0.maxNat d1.maxNat d2.maxNat d3.maxNat d4.maxNat d5.maxNat d6.maxNat d7.maxNat :=
          pick8_le_max8 _ _ _ _ _ _ _ _ (i / 8)

lemma Vec8.get512_le_maxNat {t : Vec8 ℕ} (ht : t.HasDepth 2) (i : ℕ) :
    t.get512 i ≤ t.maxNat := by
  cases t with
  | leaf => cases ht
  | node c0 c1 c2 c3 c4 c5 c6 c7 =>
    rcases ht with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    unfold Vec8.get512 Vec8.maxNat
    have hPick : (pick8 c0 c1 c2 c3 c4 c5 c6 c7 (i / 64)).HasDepth 1 := by
      match i / 64 with
      | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
      | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | _ + 7 => exact h7
    calc (pick8 c0 c1 c2 c3 c4 c5 c6 c7 (i / 64)).get64 (i % 64)
        ≤ (pick8 c0 c1 c2 c3 c4 c5 c6 c7 (i / 64)).maxNat := Vec8.get64_le_maxNat hPick (i % 64)
      _ = pick8 c0.maxNat c1.maxNat c2.maxNat c3.maxNat c4.maxNat c5.maxNat c6.maxNat c7.maxNat (i / 64) :=
          (pick8_map Vec8.maxNat c0 c1 c2 c3 c4 c5 c6 c7 (i / 64)).symm
      _ ≤ max8 c0.maxNat c1.maxNat c2.maxNat c3.maxNat c4.maxNat c5.maxNat c6.maxNat c7.maxNat :=
          pick8_le_max8 _ _ _ _ _ _ _ _ (i / 64)

lemma Vec8.sumNat_eq_finset_sum_8 {t : Vec8 ℕ} (ht : t.HasDepth 0) :
    t.sumNat = ∑ j ∈ Finset.range 8, t.get8 j := by
  cases t with
  | leaf a0 a1 a2 a3 a4 a5 a6 a7 => exact (sum_range_8_pick8 a0 a1 a2 a3 a4 a5 a6 a7).symm
  | node => cases ht

lemma sum_range_mul_8 (k : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range (8 * k), f i) = ∑ q ∈ Finset.range 8, ∑ r ∈ Finset.range k, f (q * k + r) := by
  have hGen : ∀ m, (∑ i ∈ Finset.range (m * k), f i) =
      ∑ q ∈ Finset.range m, ∑ r ∈ Finset.range k, f (q * k + r) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
  exact hGen 8

lemma sum_range_8_eq (f : ℕ → ℕ) :
    (∑ q ∈ Finset.range 8, f q) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [Finset.sum_range_succ]

lemma Vec8.sumNat_eq_finset_sum_64 {t : Vec8 ℕ} (ht : t.HasDepth 1) :
    t.sumNat = ∑ r ∈ Finset.range 64, t.get64 r := by
  cases t with
  | leaf => cases ht
  | node d0 d1 d2 d3 d4 d5 d6 d7 =>
    rcases ht with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    have h64 : (64 : ℕ) = 8 * 8 := rfl
    rw [h64, sum_range_mul_8 8, sum_range_8_eq]
    unfold Vec8.sumNat
    have hEq : ∀ q < 8, ∀ s < 8,
        (Vec8.node d0 d1 d2 d3 d4 d5 d6 d7).get64 (q * 8 + s) =
          (pick8 d0 d1 d2 d3 d4 d5 d6 d7 q).get8 s := by
      intro q _ s hs
      have hDiv : (q * 8 + s) / 8 = q := by omega
      have hMod : (q * 8 + s) % 8 = s := by omega
      simp only [Vec8.get64, hDiv, hMod]
    have hB : ∀ (q : ℕ) (hq : q < 8) (d : Vec8 ℕ), d = pick8 d0 d1 d2 d3 d4 d5 d6 d7 q → d.HasDepth 0 →
        d.sumNat = ∑ s ∈ Finset.range 8, (Vec8.node d0 d1 d2 d3 d4 d5 d6 d7).get64 (q * 8 + s) := by
      intro q hq d hd hD
      rw [Vec8.sumNat_eq_finset_sum_8 hD]
      exact Finset.sum_congr rfl fun s hs => by rw [hEq q hq s (Finset.mem_range.mp hs), ← hd]
    rw [hB 0 (by omega) d0 rfl h0, hB 1 (by omega) d1 rfl h1,
        hB 2 (by omega) d2 rfl h2, hB 3 (by omega) d3 rfl h3,
        hB 4 (by omega) d4 rfl h4, hB 5 (by omega) d5 rfl h5,
        hB 6 (by omega) d6 rfl h6, hB 7 (by omega) d7 rfl h7]

lemma Vec8.sumNat_eq_finset_sum_512 {t : Vec8 ℕ} (ht : t.HasDepth 2) :
    t.sumNat = ∑ i ∈ Finset.range 512, t.get512 i := by
  cases t with
  | leaf => cases ht
  | node c0 c1 c2 c3 c4 c5 c6 c7 =>
    rcases ht with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    have h512 : (512 : ℕ) = 8 * 64 := rfl
    rw [h512, sum_range_mul_8 64, sum_range_8_eq]
    unfold Vec8.sumNat
    have hEq : ∀ q < 8, ∀ r < 64,
        (Vec8.node c0 c1 c2 c3 c4 c5 c6 c7).get512 (q * 64 + r) =
          (pick8 c0 c1 c2 c3 c4 c5 c6 c7 q).get64 r := by
      intro q _ r hr
      have hDiv : (q * 64 + r) / 64 = q := by omega
      have hMod : (q * 64 + r) % 64 = r := by omega
      simp only [Vec8.get512, hDiv, hMod]
    have hB : ∀ (q : ℕ) (hq : q < 8) (c : Vec8 ℕ), c = pick8 c0 c1 c2 c3 c4 c5 c6 c7 q → c.HasDepth 1 →
        c.sumNat = ∑ r ∈ Finset.range 64, (Vec8.node c0 c1 c2 c3 c4 c5 c6 c7).get512 (q * 64 + r) := by
      intro q hq c hc hD
      rw [Vec8.sumNat_eq_finset_sum_64 hD]
      exact Finset.sum_congr rfl fun r hr => by rw [hEq q hq r (Finset.mem_range.mp hr), ← hc]
    rw [hB 0 (by omega) c0 rfl h0, hB 1 (by omega) c1 rfl h1,
        hB 2 (by omega) c2 rfl h2, hB 3 (by omega) c3 rfl h3,
        hB 4 (by omega) c4 rfl h4, hB 5 (by omega) c5 rfl h5,
        hB 6 (by omega) c6 rfl h6, hB 7 (by omega) c7 rfl h7]

/-- If entries `M ≤ i < 512` are zero, `t.sumNat` equals `∑ i ∈ Finset.range M, t.get512 i`! -/
theorem Vec8.sumNat_eq_finset_sum_M {t : Vec8 ℕ} {M : ℕ} (hM : M ≤ 512)
    (ht : t.HasDepth 2) (hPad : ∀ i, M ≤ i → i < 512 → t.get512 i = 0) :
    t.sumNat = ∑ i ∈ Finset.range M, t.get512 i := by
  rw [Vec8.sumNat_eq_finset_sum_512 ht]
  have h512 : (512 : ℕ) = M + (512 - M) := by omega
  conv_lhs => rw [h512, Finset.sum_range_add]
  have hZero : ∑ x ∈ Finset.range (512 - M), t.get512 (M + x) = 0 :=
    Finset.sum_eq_zero fun x hx => hPad (M + x) (by omega) (by have := Finset.mem_range.mp hx; omega)
  rw [hZero, add_zero]

/-- Convert a `Vec8 (Vec8 ℕ)` grid into a flat `M * M` `Array ℕ` (pure `Array.ofFn`, sound bridge!). -/
def gridTreeToArray (M : ℕ) (g : Vec8 (Vec8 ℕ)) : Array ℕ :=
  Array.ofFn (n := M * M) fun idx => gridTreeGet g (idx.1 / M) (idx.1 % M)

/-- Exact entry-wise bridge: `(gridTreeToArray M g)[u * M + v]! = gridTreeGet g u v` for all `u, v < M`. -/
theorem gridTreeToArray_get {M : ℕ} (g : Vec8 (Vec8 ℕ)) {u v : ℕ} (hu : u < M) (hv : v < M) :
    (gridTreeToArray M g)[u * M + v]! = gridTreeGet g u v := by
  have hLt : u * M + v < M * M := by nlinarith
  have hSz : (gridTreeToArray M g).size = M * M := by simp [gridTreeToArray]
  have hLtSz : u * M + v < (gridTreeToArray M g).size := by omega
  rw [getElem!_pos (gridTreeToArray M g) (u * M + v) hLtSz]
  simp only [gridTreeToArray, Array.getElem_ofFn]
  have hMpos : 0 < M := by omega
  have hDiv : (u * M + v) / M = u := by
    rw [Nat.mul_comm u M, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hv, add_zero]
  have hMod : (u * M + v) % M = v := by
    rw [Nat.mul_comm u M, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  rw [hDiv, hMod]

/-- Exact total-sum bridge: `∑ u < M, ∑ v < M, (gridTreeToArray M g)[u * M + v]! = sumGridTree g`! -/
theorem sumGridTree_eq_array_sum {M : ℕ} (hM : M ≤ 512) (g : Vec8 (Vec8 ℕ))
    (hg : g.HasDepth 2)
    (hRowDepth : ∀ u < M, (g.get512 u).HasDepth 2)
    (hRowPad : ∀ u < M, ∀ v, M ≤ v → v < 512 → (g.get512 u).get512 v = 0)
    (hTailZero : ∀ u, M ≤ u → u < 512 → (g.get512 u).sumNat = 0) :
    (∑ u ∈ Finset.range M, ∑ v ∈ Finset.range M, (gridTreeToArray M g)[u * M + v]!) = sumGridTree g := by
  unfold sumGridTree
  rw [Vec8.sumNat_eq_finset_sum_512 (Vec8.map_hasDepth Vec8.sumNat 2 g hg)]
  have hMapEq : ∑ u ∈ Finset.range 512, (g.map Vec8.sumNat).get512 u =
      ∑ u ∈ Finset.range 512, (g.get512 u).sumNat :=
    Finset.sum_congr rfl fun u _ => Vec8.get512_map Vec8.sumNat g u
  rw [hMapEq]
  have h512 : (512 : ℕ) = M + (512 - M) := by omega
  conv_rhs => rw [h512, Finset.sum_range_add]
  have hTail : ∑ x ∈ Finset.range (512 - M), (g.get512 (M + x)).sumNat = 0 :=
    Finset.sum_eq_zero fun x hx => hTailZero (M + x) (by omega) (by have := Finset.mem_range.mp hx; omega)
  rw [hTail, add_zero]
  apply Finset.sum_congr rfl
  intro u hu
  have huLt : u < M := Finset.mem_range.mp hu
  rw [Vec8.sumNat_eq_finset_sum_M hM (hRowDepth u huLt) (hRowPad u huLt)]
  exact Finset.sum_congr rfl fun v hv => gridTreeToArray_get g huLt (Finset.mem_range.mp hv)

/-- Exact row-sum bridge: `gridRowSum M (gridTreeToArray M g) u = (g.get512 u).sumNat`! -/
theorem gridRowSum_gridTreeToArray {M : ℕ} (hM : M ≤ 512) (g : Vec8 (Vec8 ℕ)) {u : ℕ} (hu : u < M)
    (hRowDepth : (g.get512 u).HasDepth 2)
    (hRowPad : ∀ v, M ≤ v → v < 512 → (g.get512 u).get512 v = 0) :
    gridRowSum M (gridTreeToArray M g) u = (g.get512 u).sumNat := by
  unfold gridRowSum
  rw [Vec8.sumNat_eq_finset_sum_M hM hRowDepth hRowPad]
  exact Finset.sum_congr rfl fun v hv => gridTreeToArray_get g hu (Finset.mem_range.mp hv)

/-- Exact max-entry bridge: every cell `(u, v) < M` of `gridTreeToArray M g` is `≤ maxGridTree g`! -/
theorem gridTreeToArray_le_maxGridTree {M : ℕ} (g : Vec8 (Vec8 ℕ))
    (hg : g.HasDepth 2)
    (hRowDepth : ∀ u < M, (g.get512 u).HasDepth 2)
    {u v : ℕ} (hu : u < M) (hv : v < M) :
    (gridTreeToArray M g)[u * M + v]! ≤ maxGridTree g := by
  rw [gridTreeToArray_get g hu hv]
  unfold maxGridTree
  calc gridTreeGet g u v
      ≤ (g.get512 u).maxNat := Vec8.get512_le_maxNat (hRowDepth u hu) v
    _ = (g.map Vec8.maxNat).get512 u := (Vec8.get512_map Vec8.maxNat g u).symm
    _ ≤ (g.map Vec8.maxNat).maxNat :=
        Vec8.get512_le_maxNat (Vec8.map_hasDepth Vec8.maxNat 2 g hg) u

/-! ### Pure-Kernel Divide-and-Conquer Sums (`depth 9` over `0..M-1`) for Zero-`native_decide` Capacities -/

/-- Binary divide-and-conquer sum `∑ u ∈ [lo, min(lo + 2^d, M)), f u` (recursion depth `d ≤ 9`!). -/
def sumBinNat (M : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, u => if u < M then f u else 0
  | d + 1, lo =>
    if lo ≥ M then 0
    else
      let half := 2 ^ d
      sumBinNat M f d lo + sumBinNat M f d (lo + half)

lemma sumBinNat_eq_finset_sum (M : ℕ) (f : ℕ → ℕ) :
    ∀ (d lo : ℕ),
      sumBinNat M f d lo = ∑ i ∈ Finset.range (2 ^ d), if lo + i < M then f (lo + i) else 0
  | 0, lo => by simp [sumBinNat]
  | d + 1, lo => by
    unfold sumBinNat
    dsimp only
    by_cases hGe : lo ≥ M
    · rw [if_pos hGe]
      symm
      exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
    · rw [if_neg hGe, sumBinNat_eq_finset_sum M f d lo, sumBinNat_eq_finset_sum M f d (lo + 2 ^ d)]
      have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      rw [hPow, Finset.sum_range_add]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc]

theorem sumBinNat_9_eq_finset_sum {M : ℕ} (hM : M ≤ 512) (f : ℕ → ℕ) :
    sumBinNat M f 9 0 = ∑ u ∈ Finset.range M, f u := by
  rw [sumBinNat_eq_finset_sum M f 9 0]
  have h512 : (2 : ℕ) ^ 9 = M + (512 - M) := by norm_num; omega
  rw [h512, Finset.sum_range_add]
  have hTail : ∑ x ∈ Finset.range (512 - M), (if 0 + (M + x) < M then f (0 + (M + x)) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => if_neg (by omega)
  rw [hTail, add_zero]
  exact Finset.sum_congr rfl fun u hu => by simp [Finset.mem_range.mp hu]

/-- Binary divide-and-conquer universal check `∀ k ∈ [lo, min(lo + 2^d, bound)), P k`. -/
def allBinNat (bound : ℕ) (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, k => if k < bound then P k else true
  | d + 1, lo =>
    if lo ≥ bound then true
    else
      let half := 2 ^ d
      allBinNat bound P d lo && allBinNat bound P d (lo + half)

lemma allBinNat_sound (bound : ℕ) (P : ℕ → Bool) :
    ∀ (d lo : ℕ), allBinNat bound P d lo = true →
      ∀ k, lo ≤ k → k < lo + 2 ^ d → k < bound → P k = true
  | 0, lo, h, k, h1, h2, hB => by
    unfold allBinNat at h
    have hEq : k = lo := by simp at h2; omega
    subst hEq
    simpa [hB] using h
  | d + 1, lo, h, k, h1, h2, hB => by
    unfold allBinNat at h
    dsimp only at h
    by_cases hGe : lo ≥ bound
    · omega
    · rw [if_neg hGe, Bool.and_eq_true] at h
      have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      by_cases hMid : k < lo + 2 ^ d
      · exact allBinNat_sound bound P d lo h.1 k h1 hMid hB
      · exact allBinNat_sound bound P d (lo + 2 ^ d) h.2 k (by omega) (by omega) hB

/-- Pure-kernel column/diagonal/half-slope checks on `Vec8 (Vec8 ℕ)` (all `O(1)` lookup, zero `Array.get!`). -/
@[inline] def treeCellZ (M : ℕ) (g : Vec8 (Vec8 ℕ)) (u : ℕ) (v : ℤ) : ℕ :=
  if 0 ≤ v ∧ v < (M : ℤ) then gridTreeGet g u v.toNat else 0

lemma treeCellZ_eq_gridCellZ {M : ℕ} (g : Vec8 (Vec8 ℕ)) {u : ℕ} (hu : u < M) (v : ℤ) :
    treeCellZ M g u v = gridCellZ M (gridTreeToArray M g) u v := by
  unfold treeCellZ gridCellZ
  split_ifs with hv
  · exact (gridTreeToArray_get g hu (by omega)).symm
  · rfl

def treeColSum (M : ℕ) (g : Vec8 (Vec8 ℕ)) (v : ℕ) : ℕ :=
  sumBinNat M (fun u => gridTreeGet g u v) 9 0

def treeDiagPosSum (M : ℕ) (g : Vec8 (Vec8 ℕ)) (k : ℤ) : ℕ :=
  sumBinNat M (fun u => treeCellZ M g u (k + (u : ℤ))) 9 0

def treeDiagNegSum (M : ℕ) (g : Vec8 (Vec8 ℕ)) (k : ℤ) : ℕ :=
  sumBinNat M (fun u => treeCellZ M g u (k - (u : ℤ))) 9 0

def treeHalfPosSum (M : ℕ) (g : Vec8 (Vec8 ℕ)) (k : ℤ) : ℕ :=
  sumBinNat M (fun u => treeCellZ M g u ((k + (u : ℤ)) / 2)) 9 0

def treeHalfNegSum (M : ℕ) (g : Vec8 (Vec8 ℕ)) (k : ℤ) : ℕ :=
  sumBinNat M (fun u => treeCellZ M g u ((k - (u : ℤ)) / 2)) 9 0

theorem treeColSum_eq_gridColSum {M : ℕ} (hM : M ≤ 512) (g : Vec8 (Vec8 ℕ)) {v : ℕ} (hv : v < M) :
    treeColSum M g v = gridColSum M (gridTreeToArray M g) v := by
  unfold treeColSum gridColSum
  rw [sumBinNat_9_eq_finset_sum hM]
  exact Finset.sum_congr rfl fun u hu => (gridTreeToArray_get g (Finset.mem_range.mp hu) hv).symm

theorem treeDiagPosSum_eq {M : ℕ} (hM : M ≤ 512) (g : Vec8 (Vec8 ℕ)) (k : ℤ) :
    treeDiagPosSum M g k = gridDiagPosSum M (gridTreeToArray M g) k := by
  unfold treeDiagPosSum gridDiagPosSum
  rw [sumBinNat_9_eq_finset_sum hM]
  exact Finset.sum_congr rfl fun u hu => treeCellZ_eq_gridCellZ g (Finset.mem_range.mp hu) _

theorem treeDiagNegSum_eq {M : ℕ} (hM : M ≤ 512) (g : Vec8 (Vec8 ℕ)) (k : ℤ) :
    treeDiagNegSum M g k = gridDiagNegSum M (gridTreeToArray M g) k := by
  unfold treeDiagNegSum gridDiagNegSum
  rw [sumBinNat_9_eq_finset_sum hM]
  exact Finset.sum_congr rfl fun u hu => treeCellZ_eq_gridCellZ g (Finset.mem_range.mp hu) _

theorem treeHalfPosSum_eq {M : ℕ} (hM : M ≤ 512) (g : Vec8 (Vec8 ℕ)) (k : ℤ) :
    treeHalfPosSum M g k = gridHalfPosSum M (gridTreeToArray M g) k := by
  unfold treeHalfPosSum gridHalfPosSum
  rw [sumBinNat_9_eq_finset_sum hM]
  exact Finset.sum_congr rfl fun u hu => treeCellZ_eq_gridCellZ g (Finset.mem_range.mp hu) _

theorem treeHalfNegSum_eq {M : ℕ} (hM : M ≤ 512) (g : Vec8 (Vec8 ℕ)) (k : ℤ) :
    treeHalfNegSum M g k = gridHalfNegSum M (gridTreeToArray M g) k := by
  unfold treeHalfNegSum gridHalfNegSum
  rw [sumBinNat_9_eq_finset_sum hM]
  exact Finset.sum_congr rfl fun u hu => treeCellZ_eq_gridCellZ g (Finset.mem_range.mp hu) _

/-- Transpose bridge between two `Vec8 (Vec8 ℕ)` grids: if `gridTreeGet gT v u = gridTreeGet g u v`
    for all `u, v < M`, then `IsTranspose M (gridTreeToArray M g) (gridTreeToArray M gT)`! -/
theorem isTranspose_gridTreeToArray {M : ℕ} (g gT : Vec8 (Vec8 ℕ))
    (hSwap : ∀ u < M, ∀ v < M, gridTreeGet gT v u = gridTreeGet g u v) :
    IsTranspose M (gridTreeToArray M g) (gridTreeToArray M gT) := by
  intro u hu v hv
  rw [gridTreeToArray_get gT hu hv, gridTreeToArray_get g hv hu]
  exact hSwap v hv u hu

end NoThreeInLine.Continuum
