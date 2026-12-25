import NoThreeInLine.Continuum.Vec8Tree
import NoThreeInLine.Continuum.CertM400SparseSchedule

/-!
# Pure-`Nat` Direct-Tree Directional Capacity & Transpose Checkers (ZERO `Int`, ZERO `native_decide`)

Provides zero-`Int`, direct-tree (`Vec8`) pure-kernel evaluators for:
- `isTranspose` (`checkTransposeChunkPure`),
- slope `+1` diagonals (`treeDiagPosNat`),
- slope `-1` anti-diagonals (`treeDiagNegNat`),
- slope `+1/2` / `+2` half-lines (`treeHalfPosNat`),
- slope `-1/2` / `-2` half-lines (`treeHalfNegNat`),

together with exact soundness theorems bridging them directly to `DirectionalCap.lean`'s
`IsTranspose`, `gridDiagPosSum`, `gridDiagNegSum`, `gridHalfPosSum`, and `gridHalfNegSum`!
-/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLine NoThreeInLineCert

/-! ### 1. Zero-`Int` Pure-`Nat` Directional Sums Over `Vec8 (Vec8 ℕ)` -/

/-- Direct depth-0 `Vec8` indexed sum `∑_{j=0}^7 f (base + j) a_j` (zero `get512` overhead). -/
def Vec8.sumIdx8 {α : Type} (f : ℕ → α → ℕ) (base : ℕ) : Vec8 α → ℕ
  | .leaf a0 a1 a2 a3 a4 a5 a6 a7 =>
    f base a0 + f (base + 1) a1 + f (base + 2) a2 + f (base + 3) a3 +
    f (base + 4) a4 + f (base + 5) a5 + f (base + 6) a6 + f (base + 7) a7
  | .node _ _ _ _ _ _ _ _ => 0

def Vec8.sumIdx64 {α : Type} (f : ℕ → α → ℕ) (base : ℕ) : Vec8 α → ℕ
  | .node d0 d1 d2 d3 d4 d5 d6 d7 =>
    d0.sumIdx8 f base + d1.sumIdx8 f (base + 8) + d2.sumIdx8 f (base + 16) + d3.sumIdx8 f (base + 24) +
    d4.sumIdx8 f (base + 32) + d5.sumIdx8 f (base + 40) + d6.sumIdx8 f (base + 48) + d7.sumIdx8 f (base + 56)
  | .leaf _ _ _ _ _ _ _ _ => 0

/-- Direct depth-2 `Vec8` indexed sum over `0..399` (`c0..c5` = `0..383`, plus `d0, d1` of `c6` = `384..399`). -/
def Vec8.sumIdx400 {α : Type} (f : ℕ → α → ℕ) : Vec8 α → ℕ
  | .node c0 c1 c2 c3 c4 c5 c6 _ =>
    c0.sumIdx64 f 0 + c1.sumIdx64 f 64 + c2.sumIdx64 f 128 + c3.sumIdx64 f 192 +
    c4.sumIdx64 f 256 + c5.sumIdx64 f 320 +
    match c6 with
    | .node d0 d1 _ _ _ _ _ _ => d0.sumIdx8 f 384 + d1.sumIdx8 f 392
    | .leaf _ _ _ _ _ _ _ _ => 0
  | .leaf _ _ _ _ _ _ _ _ => 0

private lemma sumIdx8_eq {α : Type} (f : ℕ → α → ℕ) (base : ℕ) {t : Vec8 α} (ht : t.HasDepth 0) :
    t.sumIdx8 f base = ∑ j ∈ Finset.range 8, f (base + j) (t.get8 j) := by
  cases t with
  | leaf a0 a1 a2 a3 a4 a5 a6 a7 =>
    rw [sum_range_8_eq]
    simp [Vec8.sumIdx8, Vec8.get8, pick8]
  | node => cases ht

private lemma sumIdx64_eq {α : Type} (f : ℕ → α → ℕ) (base : ℕ) {t : Vec8 α} (ht : t.HasDepth 1) :
    t.sumIdx64 f base = ∑ r ∈ Finset.range 64, f (base + r) (t.get64 r) := by
  cases t with
  | leaf => cases ht
  | node d0 d1 d2 d3 d4 d5 d6 d7 =>
    rcases ht with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    have h64 : (64 : ℕ) = 8 * 8 := rfl
    rw [h64, sum_range_mul_8 8, sum_range_8_eq]
    dsimp only [Vec8.sumIdx64]
    have hB : ∀ (q : ℕ) (d : Vec8 α), d = pick8 d0 d1 d2 d3 d4 d5 d6 d7 q → d.HasDepth 0 →
        d.sumIdx8 f (base + q * 8) =
          ∑ s ∈ Finset.range 8, f (base + (q * 8 + s)) ((Vec8.node d0 d1 d2 d3 d4 d5 d6 d7).get64 (q * 8 + s)) := by
      intro q d hd hD
      rw [sumIdx8_eq f (base + q * 8) hD]
      apply Finset.sum_congr rfl; intro s hs
      have hs8 : s < 8 := Finset.mem_range.mp hs
      have hDiv : (q * 8 + s) / 8 = q := by omega
      have hMod : (q * 8 + s) % 8 = s := by omega
      simp only [Vec8.get64, hDiv, hMod, ← hd, Nat.add_assoc]
    have h0' : d0.sumIdx8 f base =
        ∑ s ∈ Finset.range 8, f (base + (0 * 8 + s)) ((Vec8.node d0 d1 d2 d3 d4 d5 d6 d7).get64 (0 * 8 + s)) := by
      simpa only [Nat.zero_mul, Nat.add_zero] using hB 0 d0 rfl h0
    rw [h0', hB 1 d1 rfl h1, hB 2 d2 rfl h2, hB 3 d3 rfl h3,
        hB 4 d4 rfl h4, hB 5 d5 rfl h5, hB 6 d6 rfl h6, hB 7 d7 rfl h7]

/-- Exact equivalence: `t.sumIdx400 f = ∑ u ∈ Finset.range 400, f u (t.get512 u)`! -/
theorem Vec8.sumIdx400_eq {α : Type} (f : ℕ → α → ℕ) {t : Vec8 α} (ht : t.HasDepth 2) :
    t.sumIdx400 f = ∑ u ∈ Finset.range 400, f u (t.get512 u) := by
  cases t with
  | leaf => cases ht
  | node c0 c1 c2 c3 c4 c5 c6 c7 =>
    rcases ht with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, _⟩
    cases c6 with
    | leaf => cases hc6
    | node d0 d1 d2 d3 d4 d5 d6 d7 =>
      rcases hc6 with ⟨hd0, hd1, _, _, _, _, _, _⟩
      unfold Vec8.sumIdx400
      have hSplit : (400 : ℕ) = 6 * 64 + 16 := rfl
      rw [hSplit, Finset.sum_range_add]
      have h6 : ∑ i ∈ Finset.range (6 * 64), f i ((Vec8.node c0 c1 c2 c3 c4 c5 (Vec8.node d0 d1 d2 d3 d4 d5 d6 d7) c7).get512 i) =
          c0.sumIdx64 f 0 + c1.sumIdx64 f 64 + c2.sumIdx64 f 128 +
          c3.sumIdx64 f 192 + c4.sumIdx64 f 256 + c5.sumIdx64 f 320 := by
        have hGen : ∀ m, (∑ i ∈ Finset.range (m * 64),
            f i ((Vec8.node c0 c1 c2 c3 c4 c5 (Vec8.node d0 d1 d2 d3 d4 d5 d6 d7) c7).get512 i)) =
            ∑ q ∈ Finset.range m, ∑ r ∈ Finset.range 64,
              f (q * 64 + r) ((Vec8.node c0 c1 c2 c3 c4 c5 (Vec8.node d0 d1 d2 d3 d4 d5 d6 d7) c7).get512 (q * 64 + r)) := by
          intro m; induction m with
          | zero => simp
          | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, ← Finset.sum_range_succ]
        have hSum6 : ∀ F : ℕ → ℕ, (∑ q ∈ Finset.range 6, F q) =
            F 0 + F 1 + F 2 + F 3 + F 4 + F 5 := fun F => by
          simp [Finset.sum_range_succ]
        rw [hGen 6, hSum6]
        have hBlock : ∀ (q : ℕ) (c : Vec8 α),
            c = pick8 c0 c1 c2 c3 c4 c5 (Vec8.node d0 d1 d2 d3 d4 d5 d6 d7) c7 q → c.HasDepth 1 →
            c.sumIdx64 f (q * 64) =
              ∑ r ∈ Finset.range 64, f (q * 64 + r)
                ((Vec8.node c0 c1 c2 c3 c4 c5 (Vec8.node d0 d1 d2 d3 d4 d5 d6 d7) c7).get512 (q * 64 + r)) := by
          intro q c hc hD
          rw [sumIdx64_eq f (q * 64) hD]
          apply Finset.sum_congr rfl; intro r hr
          have hr64 : r < 64 := Finset.mem_range.mp hr
          have hDiv : (q * 64 + r) / 64 = q := by omega
          have hMod : (q * 64 + r) % 64 = r := by omega
          simp only [Vec8.get512, hDiv, hMod, ← hc]
        rw [← hBlock 0 c0 rfl hc0, ← hBlock 1 c1 rfl hc1, ← hBlock 2 c2 rfl hc2,
            ← hBlock 3 c3 rfl hc3, ← hBlock 4 c4 rfl hc4, ← hBlock 5 c5 rfl hc5]
      have hTail : ∑ x ∈ Finset.range 16,
          f (6 * 64 + x) ((Vec8.node c0 c1 c2 c3 c4 c5 (Vec8.node d0 d1 d2 d3 d4 d5 d6 d7) c7).get512 (6 * 64 + x)) =
          d0.sumIdx8 f 384 + d1.sumIdx8 f 392 := by
        have h16 : (16 : ℕ) = 8 + 8 := rfl
        rw [h16, Finset.sum_range_add, sumIdx8_eq f 384 hd0, sumIdx8_eq f 392 hd1]
        refine congrArg₂ (· + ·) ?_ ?_
        · apply Finset.sum_congr rfl; intro j hj
          have hj8 : j < 8 := Finset.mem_range.mp hj
          have hDiv64 : (384 + j) / 64 = 6 := by omega
          have hMod64 : (384 + j) % 64 = j := by omega
          have hDiv8 : j / 8 = 0 := by omega
          have hMod8 : j % 8 = j := by omega
          change f (384 + j) _ = f (384 + j) _
          simp only [Vec8.get512, hDiv64, hMod64, pick8, Vec8.get64, hDiv8, hMod8]
        · apply Finset.sum_congr rfl; intro j hj
          have hj8 : j < 8 := Finset.mem_range.mp hj
          have hEq : 6 * 64 + (8 + j) = 392 + j := by omega
          rw [hEq]
          have hDiv64 : (392 + j) / 64 = 6 := by omega
          have hMod64 : (392 + j) % 64 = 8 + j := by omega
          have hDiv8 : (8 + j) / 8 = 1 := by omega
          have hMod8 : (8 + j) % 8 = j := by omega
          simp only [Vec8.get512, hDiv64, hMod64, pick8, Vec8.get64, hDiv8, hMod8]
      rw [h6, hTail]

/-! ### 2. Pure-`Nat` Diagonal & Half-Slope Evaluators (`M = 400`, Zero `Int`) -/

/-- Shifted pure-`Nat` slope `+1` diagonal sum for `kp = (k + 400).toNat` (`-400 ≤ k ≤ 400`). -/
def fastDiagPos400 (g : Vec8 (Vec8 ℕ)) (kp : ℕ) : ℕ :=
  g.sumIdx400 fun u row =>
    let s := kp + u
    if 400 ≤ s ∧ s < 800 then row.get512 (s - 400) else 0

/-- Shifted pure-`Nat` slope `-1` anti-diagonal sum for `kn = k.toNat` (`0 ≤ k ≤ 800`). -/
def fastDiagNeg400 (g : Vec8 (Vec8 ℕ)) (kn : ℕ) : ℕ :=
  g.sumIdx400 fun u row =>
    if u ≤ kn ∧ kn - u < 400 then row.get512 (kn - u) else 0

/-- Shifted pure-`Nat` slope `+1/2` sum for `kp = (k + 402).toNat` (`-402 ≤ k ≤ 802`). -/
def fastHalfPos400 (g : Vec8 (Vec8 ℕ)) (kp : ℕ) : ℕ :=
  g.sumIdx400 fun u row =>
    let s := kp + u
    if 402 ≤ s ∧ s < 1202 then row.get512 ((s - 402) / 2) else 0

/-- Shifted pure-`Nat` slope `-1/2` sum for `kp = (k + 2).toNat` (`-2 ≤ k ≤ 1202`). -/
def fastHalfNeg400 (g : Vec8 (Vec8 ℕ)) (kp : ℕ) : ℕ :=
  g.sumIdx400 fun u row =>
    if u + 2 ≤ kp ∧ kp - (u + 2) < 800 then row.get512 ((kp - (u + 2)) / 2) else 0

theorem fastDiagPos400_eq {g : Vec8 (Vec8 ℕ)} (hg : g.HasDepth 2) {k : ℤ} (hk1 : -400 ≤ k) (hk2 : k ≤ 400) :
    fastDiagPos400 g (k + 400).toNat = gridDiagPosSum 400 (gridTreeToArray 400 g) k := by
  unfold fastDiagPos400 gridDiagPosSum
  rw [Vec8.sumIdx400_eq _ hg]
  apply Finset.sum_congr rfl; intro u hu
  have huLt : u < 400 := Finset.mem_range.mp hu
  unfold gridCellZ
  by_cases hIn : 0 ≤ k + (u : ℤ) ∧ k + (u : ℤ) < ((400 : ℕ) : ℤ)
  · have hNat : 400 ≤ (k + 400).toNat + u ∧ (k + 400).toNat + u < 800 := by omega
    have hIdx : (k + 400).toNat + u - 400 = (k + (u : ℤ)).toNat := by omega
    have hvLt : (k + (u : ℤ)).toNat < 400 := by omega
    simp only [hNat, hIn, and_self, ↓reduceIte, hIdx]
    exact (gridTreeToArray_get g huLt hvLt).symm
  · have hNotNat : ¬ (400 ≤ (k + 400).toNat + u ∧ (k + 400).toNat + u < 800) := by omega
    simp only [hNotNat, hIn, ↓reduceIte]

theorem fastDiagNeg400_eq {g : Vec8 (Vec8 ℕ)} (hg : g.HasDepth 2) {k : ℤ} (hk1 : 0 ≤ k) (hk2 : k ≤ 800) :
    fastDiagNeg400 g k.toNat = gridDiagNegSum 400 (gridTreeToArray 400 g) k := by
  unfold fastDiagNeg400 gridDiagNegSum
  rw [Vec8.sumIdx400_eq _ hg]
  apply Finset.sum_congr rfl; intro u hu
  have huLt : u < 400 := Finset.mem_range.mp hu
  unfold gridCellZ
  by_cases hIn : 0 ≤ k - (u : ℤ) ∧ k - (u : ℤ) < ((400 : ℕ) : ℤ)
  · have hNat : u ≤ k.toNat ∧ k.toNat - u < 400 := by omega
    have hIdx : k.toNat - u = (k - (u : ℤ)).toNat := by omega
    have hvLt : (k - (u : ℤ)).toNat < 400 := by omega
    simp only [hNat, hIn, and_self, ↓reduceIte]
    rw [hIdx]
    exact (gridTreeToArray_get g huLt hvLt).symm
  · have hNotNat : ¬ (u ≤ k.toNat ∧ k.toNat - u < 400) := by omega
    simp only [hNotNat, hIn, ↓reduceIte]

theorem fastHalfPos400_eq {g : Vec8 (Vec8 ℕ)} (hg : g.HasDepth 2) {k : ℤ} (hk1 : -402 ≤ k) (hk2 : k ≤ 802) :
    fastHalfPos400 g (k + 402).toNat = gridHalfPosSum 400 (gridTreeToArray 400 g) k := by
  unfold fastHalfPos400 gridHalfPosSum
  rw [Vec8.sumIdx400_eq _ hg]
  apply Finset.sum_congr rfl; intro u hu
  have huLt : u < 400 := Finset.mem_range.mp hu
  unfold gridCellZ
  by_cases hIn : 0 ≤ (k + (u : ℤ)) / 2 ∧ (k + (u : ℤ)) / 2 < ((400 : ℕ) : ℤ)
  · have hNat : 402 ≤ (k + 402).toNat + u ∧ (k + 402).toNat + u < 1202 := by omega
    have hIdx : ((k + 402).toNat + u - 402) / 2 = ((k + (u : ℤ)) / 2).toNat := by omega
    have hvLt : ((k + (u : ℤ)) / 2).toNat < 400 := by omega
    simp only [hNat, hIn, and_self, ↓reduceIte, hIdx]
    exact (gridTreeToArray_get g huLt hvLt).symm
  · have hNotNat : ¬ (402 ≤ (k + 402).toNat + u ∧ (k + 402).toNat + u < 1202) := by omega
    simp only [hNotNat, hIn, ↓reduceIte]

theorem fastHalfNeg400_eq {g : Vec8 (Vec8 ℕ)} (hg : g.HasDepth 2) {k : ℤ} (hk1 : -2 ≤ k) (hk2 : k ≤ 1202) :
    fastHalfNeg400 g (k + 2).toNat = gridHalfNegSum 400 (gridTreeToArray 400 g) k := by
  unfold fastHalfNeg400 gridHalfNegSum
  rw [Vec8.sumIdx400_eq _ hg]
  apply Finset.sum_congr rfl; intro u hu
  have huLt : u < 400 := Finset.mem_range.mp hu
  unfold gridCellZ
  by_cases hIn : 0 ≤ (k - (u : ℤ)) / 2 ∧ (k - (u : ℤ)) / 2 < ((400 : ℕ) : ℤ)
  · have hNat : u + 2 ≤ (k + 2).toNat ∧ (k + 2).toNat - (u + 2) < 800 := by omega
    have hIdx : ((k + 2).toNat - (u + 2)) / 2 = ((k - (u : ℤ)) / 2).toNat := by omega
    have hvLt : ((k - (u : ℤ)) / 2).toNat < 400 := by omega
    simp only [hNat, hIn, and_self, ↓reduceIte, hIdx]
    exact (gridTreeToArray_get g huLt hvLt).symm
  · have hNotNat : ¬ (u + 2 ≤ (k + 2).toNat ∧ (k + 2).toNat - (u + 2) < 800) := by omega
    simp only [hNotNat, hIn, ↓reduceIte]

/-- Direct-tree universal row check `∀ v < 400, P v (row.get512 v) = true` (zero `get512` overhead on `v`). -/
def Vec8.allIdx8 {α : Type} (P : ℕ → α → Bool) (base : ℕ) : Vec8 α → Bool
  | .leaf a0 a1 a2 a3 a4 a5 a6 a7 =>
    P base a0 && P (base + 1) a1 && P (base + 2) a2 && P (base + 3) a3 &&
    P (base + 4) a4 && P (base + 5) a5 && P (base + 6) a6 && P (base + 7) a7
  | .node _ _ _ _ _ _ _ _ => false

def Vec8.allIdx64 {α : Type} (P : ℕ → α → Bool) (base : ℕ) : Vec8 α → Bool
  | .node d0 d1 d2 d3 d4 d5 d6 d7 =>
    d0.allIdx8 P base && d1.allIdx8 P (base + 8) && d2.allIdx8 P (base + 16) && d3.allIdx8 P (base + 24) &&
    d4.allIdx8 P (base + 32) && d5.allIdx8 P (base + 40) && d6.allIdx8 P (base + 48) && d7.allIdx8 P (base + 56)
  | .leaf _ _ _ _ _ _ _ _ => false

def Vec8.allIdx400 {α : Type} (P : ℕ → α → Bool) : Vec8 α → Bool
  | .node c0 c1 c2 c3 c4 c5 c6 _ =>
    c0.allIdx64 P 0 && c1.allIdx64 P 64 && c2.allIdx64 P 128 && c3.allIdx64 P 192 &&
    c4.allIdx64 P 256 && c5.allIdx64 P 320 &&
    match c6 with
    | .node d0 d1 _ _ _ _ _ _ => d0.allIdx8 P 384 && d1.allIdx8 P 392
    | .leaf _ _ _ _ _ _ _ _ => false
  | .leaf _ _ _ _ _ _ _ _ => false

private lemma allIdx8_sound {α : Type} (P : ℕ → α → Bool) (base : ℕ) {t : Vec8 α}
    (ht : t.HasDepth 0) (h : t.allIdx8 P base = true) :
    ∀ j < 8, P (base + j) (t.get8 j) = true := by
  cases t with
  | leaf a0 a1 a2 a3 a4 a5 a6 a7 =>
    simp only [Vec8.allIdx8, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    intro j hj
    match j with
    | 0 => simpa [Vec8.get8, pick8] using h0
    | 1 => simpa [Vec8.get8, pick8] using h1
    | 2 => simpa [Vec8.get8, pick8] using h2
    | 3 => simpa [Vec8.get8, pick8] using h3
    | 4 => simpa [Vec8.get8, pick8] using h4
    | 5 => simpa [Vec8.get8, pick8] using h5
    | 6 => simpa [Vec8.get8, pick8] using h6
    | 7 => simpa [Vec8.get8, pick8] using h7
    | _ + 8 => omega
  | node => cases ht

private lemma allIdx64_sound {α : Type} (P : ℕ → α → Bool) (base : ℕ) {t : Vec8 α}
    (ht : t.HasDepth 1) (h : t.allIdx64 P base = true) :
    ∀ r < 64, P (base + r) (t.get64 r) = true := by
  cases t with
  | leaf => cases ht
  | node d0 d1 d2 d3 d4 d5 d6 d7 =>
    rcases ht with ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩
    simp only [Vec8.allIdx64, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    intro r hr
    have hEq : r = (r / 8) * 8 + (r % 8) := (Nat.div_add_mod' r 8).symm
    have hMod8 : r % 8 < 8 := Nat.mod_lt r (by omega)
    have hDiv8 : r / 8 < 8 := by omega
    change P (base + r) ((pick8 d0 d1 d2 d3 d4 d5 d6 d7 (r / 8)).get8 (r % 8)) = true
    have hIdx : base + (r / 8) * 8 + r % 8 = base + r := by omega
    rw [← hIdx]
    match hq : r / 8 with
    | 0 => simpa [hq, pick8] using allIdx8_sound P base t0 h0 (r % 8) hMod8
    | 1 => simpa [hq, pick8] using allIdx8_sound P (base + 8) t1 h1 (r % 8) hMod8
    | 2 => simpa [hq, pick8] using allIdx8_sound P (base + 16) t2 h2 (r % 8) hMod8
    | 3 => simpa [hq, pick8] using allIdx8_sound P (base + 24) t3 h3 (r % 8) hMod8
    | 4 => simpa [hq, pick8] using allIdx8_sound P (base + 32) t4 h4 (r % 8) hMod8
    | 5 => simpa [hq, pick8] using allIdx8_sound P (base + 40) t5 h5 (r % 8) hMod8
    | 6 => simpa [hq, pick8] using allIdx8_sound P (base + 48) t6 h6 (r % 8) hMod8
    | 7 => simpa [hq, pick8] using allIdx8_sound P (base + 56) t7 h7 (r % 8) hMod8
    | _ + 8 => omega

theorem Vec8.allIdx400_sound {α : Type} (P : ℕ → α → Bool) {t : Vec8 α}
    (ht : t.HasDepth 2) (h : t.allIdx400 P = true) :
    ∀ u < 400, P u (t.get512 u) = true := by
  cases t with
  | leaf => cases ht
  | node c0 c1 c2 c3 c4 c5 c6 c7 =>
    rcases ht with ⟨tc0, tc1, tc2, tc3, tc4, tc5, tc6, _⟩
    cases c6 with
    | leaf => cases tc6
    | node d0 d1 d2 d3 d4 d5 d6 d7 =>
      rcases tc6 with ⟨td0, td1, _, _, _, _, _, _⟩
      simp only [Vec8.allIdx400, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h60, h61⟩
      intro u hu
      have hMod64 : u % 64 < 64 := Nat.mod_lt u (by omega)
      change P u ((pick8 c0 c1 c2 c3 c4 c5 (Vec8.node d0 d1 d2 d3 d4 d5 d6 d7) c7 (u / 64)).get64 (u % 64)) = true
      match hq : u / 64 with
      | 0 =>
        have hEq : 0 + u % 64 = u := by omega
        have h0' := allIdx64_sound P 0 tc0 h0 (u % 64) hMod64
        rw [hEq] at h0'; simpa [pick8] using h0'
      | 1 =>
        have hEq : 64 + u % 64 = u := by omega
        have h1' := allIdx64_sound P 64 tc1 h1 (u % 64) hMod64
        rw [hEq] at h1'; simpa [pick8] using h1'
      | 2 =>
        have hEq : 128 + u % 64 = u := by omega
        have h2' := allIdx64_sound P 128 tc2 h2 (u % 64) hMod64
        rw [hEq] at h2'; simpa [pick8] using h2'
      | 3 =>
        have hEq : 192 + u % 64 = u := by omega
        have h3' := allIdx64_sound P 192 tc3 h3 (u % 64) hMod64
        rw [hEq] at h3'; simpa [pick8] using h3'
      | 4 =>
        have hEq : 256 + u % 64 = u := by omega
        have h4' := allIdx64_sound P 256 tc4 h4 (u % 64) hMod64
        rw [hEq] at h4'; simpa [pick8] using h4'
      | 5 =>
        have hEq : 320 + u % 64 = u := by omega
        have h5' := allIdx64_sound P 320 tc5 h5 (u % 64) hMod64
        rw [hEq] at h5'; simpa [pick8] using h5'
      | 6 =>
        have hMod8 : (u % 64) % 8 < 8 := Nat.mod_lt _ (by omega)
        change P u ((pick8 d0 d1 d2 d3 d4 d5 d6 d7 ((u % 64) / 8)).get8 ((u % 64) % 8)) = true
        match hr : (u % 64) / 8 with
        | 0 =>
          have hEqU : 384 + (u % 64) % 8 = u := by omega
          have h60' := allIdx8_sound P 384 td0 h60 ((u % 64) % 8) hMod8
          rw [hEqU] at h60'; simpa [pick8] using h60'
        | 1 =>
          have hEqU : 392 + (u % 64) % 8 = u := by omega
          have h61' := allIdx8_sound P 392 td1 h61 ((u % 64) % 8) hMod8
          rw [hEqU] at h61'; simpa [pick8] using h61'
        | _ + 2 => omega
      | _ + 7 => omega

/-- Check a chunk `[uLo, uLo + len)` of transpose equality `∀ u ∈ chunk, ∀ v < 400, gT[v,u] = g[u,v]`. -/
def checkTransposeRow400 (g gT : Vec8 (Vec8 ℕ)) (u : ℕ) : Bool :=
  (g.get512 u).allIdx400 fun v val => decide (gridTreeGet gT v u = val)

theorem certValGrid_hasDepth2 : certValGrid.HasDepth 2 :=
  Vec8.hasDepth_of_checkDepth 2 certValGrid rfl

theorem certValGridT_hasDepth2 : certValGridT.HasDepth 2 :=
  Vec8.hasDepth_of_checkDepth 2 certValGridT rfl

end NoThreeInLine.Continuum
