import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import NoThreeInLine.Defs
import NoThreeInLine.Geometry.LatticeHeight

/-!
# Affine Breakdown of General Lattice Extensions (Theorem 1.3)

Proves **Theorem 1.3** (`affine_breakdown`) from Section 3.1 of the manuscript:
for any finite integer point-line configuration `F₀ ⊂ [0, B₀]²` containing three
non-collinear points (an affine frame) and any cutoff `R` with `R = o(n)` (in particular
`R = ⌊n^η⌋` for any fixed `η ∈ (0, 1)`), the number of distinct injective high-slope
embeddings of `F₀` into `H_{>R}` on `[0, n)²` is `Ω_{B₀}(n⁶)` for all sufficiently large `n`.

In particular, both the explicit `6`-point, `4`-line **Pasch configuration** and the
explicit `9`-point, `9`-line **Pappus configuration** admit `Ω(n⁶)` injective high-slope
embeddings into `H_{>n^η}` for all sufficiently large `n`.
-/

namespace NoThreeInLine.Geometry

/-- A finite integer point-line configuration inside `[0, B₀]²`. -/
structure IntConfig (B₀ : ℕ) where
  points : Finset (ℤ × ℤ)
  triples : Finset ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ))
  points_bound : ∀ p ∈ points, 0 ≤ p.1 ∧ p.1 ≤ (B₀ : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ (B₀ : ℤ)
  triples_mem : ∀ t ∈ triples, t.1 ∈ points ∧ t.2.1 ∈ points ∧ t.2.2 ∈ points
  triples_distinct : ∀ t ∈ triples, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2
  triples_collinear : ∀ t ∈ triples, Collinear t.1 t.2.1 t.2.2

/-- An integer affine map `T(x, y) = (a x + b y + t₁, c x + d y + t₂)`. -/
def affineMap (a b c d t₁ t₂ : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (a * p.1 + b * p.2 + t₁, c * p.1 + d * p.2 + t₂)

/-- An integer affine map with nonzero determinant `a d - b c ≠ 0` is injective on `ℤ × ℤ`. -/
lemma affineMap_injective {a b c d t₁ t₂ : ℤ} (hDet : a * d - b * c ≠ 0) :
    Function.Injective (affineMap a b c d t₁ t₂) := by
  intro p q hEq
  unfold affineMap at hEq
  have h1 : a * (p.1 - q.1) + b * (p.2 - q.2) = 0 := by
    have := congrArg Prod.fst hEq; linarith
  have h2 : c * (p.1 - q.1) + d * (p.2 - q.2) = 0 := by
    have := congrArg Prod.snd hEq; linarith
  have hx : (a * d - b * c) * (p.1 - q.1) = 0 := by
    calc (a * d - b * c) * (p.1 - q.1)
        = d * (a * (p.1 - q.1) + b * (p.2 - q.2)) - b * (c * (p.1 - q.1) + d * (p.2 - q.2)) := by
            ring
      _ = 0 := by rw [h1, h2]; ring
  have hy : (a * d - b * c) * (p.2 - q.2) = 0 := by
    calc (a * d - b * c) * (p.2 - q.2)
        = a * (c * (p.1 - q.1) + d * (p.2 - q.2)) - c * (a * (p.1 - q.1) + b * (p.2 - q.2)) := by
            ring
      _ = 0 := by rw [h1, h2]; ring
  have hpx : p.1 = q.1 := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hDet)
  have hpy : p.2 = q.2 := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hDet)
  exact Prod.ext hpx hpy

/-- Determinant scaling under integer affine maps: collinear triples map to collinear triples. -/
lemma det2_affineMap (a b c d t₁ t₂ : ℤ) (p₁ p₂ p₃ : ℤ × ℤ) :
    let q₁ := affineMap a b c d t₁ t₂ p₁
    let q₂ := affineMap a b c d t₁ t₂ p₂
    let q₃ := affineMap a b c d t₁ t₂ p₃
    det2 (q₂.1 - q₁.1, q₂.2 - q₁.2) (q₃.1 - q₁.1, q₃.2 - q₁.2) =
      (a * d - b * c) * det2 (p₂.1 - p₁.1, p₂.2 - p₁.2) (p₃.1 - p₁.1, p₃.2 - p₁.2) := by
  dsimp only [affineMap, det2]
  ring

lemma affineMap_preserves_collinear (a b c d t₁ t₂ : ℤ) {p₁ p₂ p₃ : ℤ × ℤ}
    (hCol : Collinear p₁ p₂ p₃) :
    Collinear (affineMap a b c d t₁ t₂ p₁) (affineMap a b c d t₁ t₂ p₂)
      (affineMap a b c d t₁ t₂ p₃) := by
  rw [collinear_iff_det2_eq_zero] at hCol ⊢
  rw [det2_affineMap, hCol, mul_zero]

/-- If three points `p₀, p₁, p₂` are non-collinear, two affine maps agreeing on `{p₀, p₁, p₂}`
    must have identical parameters `(a, b, c, d, t₁, t₂)`. -/
lemma affineMap_params_unique_of_frame {p₀ p₁ p₂ : ℤ × ℤ}
    (hFrame : det2 (p₁.1 - p₀.1, p₁.2 - p₀.2) (p₂.1 - p₀.1, p₂.2 - p₀.2) ≠ 0)
    {a₁ b₁ c₁ d₁ t₁₁ t₂₁ a₂ b₂ c₂ d₂ t₁₂ t₂₂ : ℤ}
    (h0 : affineMap a₁ b₁ c₁ d₁ t₁₁ t₂₁ p₀ = affineMap a₂ b₂ c₂ d₂ t₁₂ t₂₂ p₀)
    (h1 : affineMap a₁ b₁ c₁ d₁ t₁₁ t₂₁ p₁ = affineMap a₂ b₂ c₂ d₂ t₁₂ t₂₂ p₁)
    (h2 : affineMap a₁ b₁ c₁ d₁ t₁₁ t₂₁ p₂ = affineMap a₂ b₂ c₂ d₂ t₁₂ t₂₂ p₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ ∧ t₁₁ = t₁₂ ∧ t₂₁ = t₂₂ := by
  set D := det2 (p₁.1 - p₀.1, p₁.2 - p₀.2) (p₂.1 - p₀.1, p₂.2 - p₀.2)
  have hf0 := congrArg Prod.fst h0
  have hs0 := congrArg Prod.snd h0
  have hf1 := congrArg Prod.fst h1
  have hs1 := congrArg Prod.snd h1
  have hf2 := congrArg Prod.fst h2
  have hs2 := congrArg Prod.snd h2
  simp only [affineMap] at hf0 hs0 hf1 hs1 hf2 hs2
  have hdx1 : (a₁ - a₂) * (p₁.1 - p₀.1) + (b₁ - b₂) * (p₁.2 - p₀.2) = 0 := by linarith
  have hdx2 : (a₁ - a₂) * (p₂.1 - p₀.1) + (b₁ - b₂) * (p₂.2 - p₀.2) = 0 := by linarith
  have hdy1 : (c₁ - c₂) * (p₁.1 - p₀.1) + (d₁ - d₂) * (p₁.2 - p₀.2) = 0 := by linarith
  have hdy2 : (c₁ - c₂) * (p₂.1 - p₀.1) + (d₁ - d₂) * (p₂.2 - p₀.2) = 0 := by linarith
  have ha0 : D * (a₁ - a₂) = 0 := by
    have : D * (a₁ - a₂) =
        (p₂.2 - p₀.2) * ((a₁ - a₂) * (p₁.1 - p₀.1) + (b₁ - b₂) * (p₁.2 - p₀.2)) -
        (p₁.2 - p₀.2) * ((a₁ - a₂) * (p₂.1 - p₀.1) + (b₁ - b₂) * (p₂.2 - p₀.2)) := by
      dsimp only [D, det2]; ring
    rw [this, hdx1, hdx2]; ring
  have hb0 : D * (b₁ - b₂) = 0 := by
    have : D * (b₁ - b₂) =
        (p₁.1 - p₀.1) * ((a₁ - a₂) * (p₂.1 - p₀.1) + (b₁ - b₂) * (p₂.2 - p₀.2)) -
        (p₂.1 - p₀.1) * ((a₁ - a₂) * (p₁.1 - p₀.1) + (b₁ - b₂) * (p₁.2 - p₀.2)) := by
      dsimp only [D, det2]; ring
    rw [this, hdx1, hdx2]; ring
  have hc0 : D * (c₁ - c₂) = 0 := by
    have : D * (c₁ - c₂) =
        (p₂.2 - p₀.2) * ((c₁ - c₂) * (p₁.1 - p₀.1) + (d₁ - d₂) * (p₁.2 - p₀.2)) -
        (p₁.2 - p₀.2) * ((c₁ - c₂) * (p₂.1 - p₀.1) + (d₁ - d₂) * (p₂.2 - p₀.2)) := by
      dsimp only [D, det2]; ring
    rw [this, hdy1, hdy2]; ring
  have hd0 : D * (d₁ - d₂) = 0 := by
    have : D * (d₁ - d₂) =
        (p₁.1 - p₀.1) * ((c₁ - c₂) * (p₂.1 - p₀.1) + (d₁ - d₂) * (p₂.2 - p₀.2)) -
        (p₂.1 - p₀.1) * ((c₁ - c₂) * (p₁.1 - p₀.1) + (d₁ - d₂) * (p₁.2 - p₀.2)) := by
      dsimp only [D, det2]; ring
    rw [this, hdy1, hdy2]; ring
  have ha : a₁ = a₂ := sub_eq_zero.mp ((mul_eq_zero.mp ha0).resolve_left hFrame)
  have hb : b₁ = b₂ := sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_left hFrame)
  have hc : c₁ = c₂ := sub_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_left hFrame)
  have hd : d₁ = d₂ := sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_left hFrame)
  subst ha hb hc hd
  exact ⟨rfl, rfl, rfl, rfl, by linarith, by linarith⟩

/-- Box `[-M, M]²` of integer vectors in `ℤ × ℤ`. -/
def intBox (M : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)

/-- Counting integer vectors `e` with `rInfVec e = k` (`k ≥ 1`): at most `12 * k`. -/
lemma card_rInfVec_eq_le (k : ℕ) (hk : 1 ≤ k) :
    ((intBox k).filter (fun e => rInfVec e = k)).card ≤ 12 * k := by
  -- Every e with max(|e.1|, |e.2|) = k lies in ({-k, k} × [-k, k]) ∪ ([-k, k] × {-k, k})
  let S1 : Finset (ℤ × ℤ) := ({-(k : ℤ), (k : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(k : ℤ)) (k : ℤ)
  let S2 : Finset (ℤ × ℤ) := Finset.Icc (-(k : ℤ)) (k : ℤ) ×ˢ ({-(k : ℤ), (k : ℤ)} : Finset ℤ)
  have hSub : (intBox k).filter (fun e => rInfVec e = k) ⊆ S1 ∪ S2 := by
    intro e he
    simp only [Finset.mem_filter, intBox, Finset.mem_product, Finset.mem_Icc] at he
    rcases he with ⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, hr⟩
    rw [Finset.mem_union]
    unfold rInfVec at hr
    have hcases : e.1.natAbs = k ∨ e.2.natAbs = k := by omega
    rcases hcases with h1 | h2
    · left
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_Icc.mpr ⟨h2l, h2u⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq e.1 with heq | heq <;> omega
    · right
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1l, h1u⟩, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq e.2 with heq | heq <;> omega
  have hCardIcc : (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
    rw [Int.card_Icc]; omega
  have hCardPair : ({-(k : ℤ), (k : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
  calc ((intBox k).filter (fun e => rInfVec e = k)).card
      ≤ (S1 ∪ S2).card := Finset.card_le_card hSub
    _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
    _ ≤ 2 * (2 * k + 1) + (2 * k + 1) * 2 := by
        simp only [S1, S2, Finset.card_product, hCardIcc]
        have h1 : ({-(k : ℤ), (k : ℤ)} : Finset ℤ).card * (2 * k + 1) ≤ 2 * (2 * k + 1) :=
          Nat.mul_le_mul_right _ hCardPair
        have h2 : (2 * k + 1) * ({-(k : ℤ), (k : ℤ)} : Finset ℤ).card ≤ (2 * k + 1) * 2 :=
          Nat.mul_le_mul_left _ hCardPair
        omega
    _ ≤ 12 * k := by omega

/-- Number of nonzero vectors `w ∈ [-n, n]²` with primitive height `rInfVec (primVec w) ≤ R`
    is at most `12 * R * n`. -/
lemma card_low_prim_height_vecs_le (n R : ℕ) :
    ((intBox n).filter (fun w => w ≠ (0, 0) ∧ rInfVec (primVec w) ≤ R)).card ≤ 12 * R * n := by
  -- Partition by k = rInfVec (primVec w) ∈ [1, R]
  set Bad := (intBox n).filter (fun w => w ≠ (0, 0) ∧ rInfVec (primVec w) ≤ R)
  have hPart : Bad = (Finset.Icc 1 R).biUnion
      (fun k => Bad.filter (fun w => rInfVec (primVec w) = k)) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Bad]
    constructor
    · rintro ⟨hwBox, hne, hle⟩
      have hpos : 1 ≤ rInfVec (primVec w) := by
        have hprim := isPrimitiveVec_primVec hne
        unfold IsPrimitiveVec at hprim
        unfold rInfVec
        by_contra h0
        have hmax0 : max (primVec w).1.natAbs (primVec w).2.natAbs = 0 := by omega
        have h1 : (primVec w).1.natAbs = 0 := by omega
        have h2 : (primVec w).2.natAbs = 0 := by omega
        rw [h1, h2] at hprim; simp at hprim
      exact ⟨rInfVec (primVec w), ⟨hpos, hle⟩, ⟨hwBox, hne, hle⟩, rfl⟩
    · rintro ⟨k, _, hw, _⟩
      exact hw
  rw [hPart]
  calc ((Finset.Icc 1 R).biUnion (fun k => Bad.filter (fun w => rInfVec (primVec w) = k))).card
      ≤ ∑ k ∈ Finset.Icc 1 R, (Bad.filter (fun w => rInfVec (primVec w) = k)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.Icc 1 R, 12 * n := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_Icc] at hk
        -- Inject w ↦ (gcdVec w, primVec w) into Icc 1 (n / k) × {e ∈ intBox k | rInfVec e = k}
        let φ : ℤ × ℤ → ℕ × (ℤ × ℤ) := fun w => (gcdVec w, primVec w)
        let Dom := Finset.Icc 1 (n / k) ×ˢ ((intBox k).filter (fun e => rInfVec e = k))
        have hInj : Set.InjOn φ (Bad.filter (fun w => rInfVec (primVec w) = k)) := by
          intro w₁ _ w₂ _ hEq
          have hg : gcdVec w₁ = gcdVec w₂ := congrArg Prod.fst hEq
          have hp : primVec w₁ = primVec w₂ := congrArg Prod.snd hEq
          rw [← mul_primVec_eq w₁, ← mul_primVec_eq w₂, hg, hp]
        have hImg : (Bad.filter (fun w => rInfVec (primVec w) = k)).image φ ⊆ Dom := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
          simp only [Finset.mem_filter, Bad, intBox, Finset.mem_product, Finset.mem_Icc] at hw
          rcases hw with ⟨⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, hne, _⟩, hrk⟩
          refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨gcdVec_pos_of_ne_zero hne, ?_⟩, ?_⟩
          · -- gcdVec w * k = rInfVec w ≤ n
            have hrw : rInfVec w = gcdVec w * rInfVec (primVec w) := by
              have hEq := mul_primVec_eq w
              have h1 : w.1.natAbs = gcdVec w * (primVec w).1.natAbs := by
                have := congrArg (fun p : ℤ × ℤ => p.1.natAbs) hEq.symm
                simpa [Int.natAbs_mul] using this
              have h2 : w.2.natAbs = gcdVec w * (primVec w).2.natAbs := by
                have := congrArg (fun p : ℤ × ℤ => p.2.natAbs) hEq.symm
                simpa [Int.natAbs_mul] using this
              unfold rInfVec
              rw [h1, h2, Nat.mul_max_mul_left]
            have hrw_le : rInfVec w ≤ n := by
              unfold rInfVec; omega
            rw [hrk] at hrw
            have hmul_le : gcdVec w * k ≤ n := by omega
            exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul_le
          · simp only [Finset.mem_filter, intBox, Finset.mem_product, Finset.mem_Icc]
            dsimp only [φ]
            have hp1 : (primVec w).1.natAbs ≤ k := by unfold rInfVec at hrk; omega
            have hp2 : (primVec w).2.natAbs ≤ k := by unfold rInfVec at hrk; omega
            refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hrk⟩
        calc (Bad.filter (fun w => rInfVec (primVec w) = k)).card
            = ((Bad.filter (fun w => rInfVec (primVec w) = k)).image φ).card :=
                (Finset.card_image_of_injOn hInj).symm
          _ ≤ Dom.card := Finset.card_le_card hImg
          _ = (Finset.Icc 1 (n / k)).card * ((intBox k).filter (fun e => rInfVec e = k)).card :=
                Finset.card_product _ _
          _ ≤ (n / k) * (12 * k) := by
                have hc1 : (Finset.Icc 1 (n / k)).card = n / k := by simp
                rw [hc1]
                exact Nat.mul_le_mul_left _ (card_rInfVec_eq_le k hk.1)
          _ = 12 * ((n / k) * k) := by ring
          _ ≤ 12 * n := Nat.mul_le_mul_left 12 (Nat.div_mul_le_self n k)
    _ = (Finset.Icc 1 R).card * (12 * n) := by simp
    _ = 12 * R * n := by simp; ring

/-- Counting singular `2 × 2` matrices in `[1, M₀]⁴`: at most `M₀³`. -/
lemma card_singular_matrices_le (M₀ : ℕ) :
    let S := Finset.Icc (1 : ℤ) M₀
    ((S ×ˢ S ×ˢ S ×ˢ S).filter (fun m => m.1 * m.2.2.2 - m.2.1 * m.2.2.1 = 0)).card ≤ M₀ ^ 3 := by
  intro S
  set Sing := (S ×ˢ S ×ˢ S ×ˢ S).filter (fun m => m.1 * m.2.2.2 - m.2.1 * m.2.2.1 = 0)
  let π : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun m => (m.1, m.2.1, m.2.2.1)
  have hInj : Set.InjOn π Sing := by
    intro m₁ hm₁ m₂ hm₂ hEq
    simp only [Finset.mem_coe, Sing, Finset.mem_filter, Finset.mem_product, S, Finset.mem_Icc] at hm₁ hm₂
    have hTup : m₁.1 = m₂.1 ∧ m₁.2.1 = m₂.2.1 ∧ m₁.2.2.1 = m₂.2.2.1 := by
      simpa [π] using hEq
    rcases hTup with ⟨h1, h2, h3⟩
    have ha_ne : m₁.1 ≠ 0 := by omega
    have h4 : m₁.2.2.2 = m₂.2.2.2 := by
      have : m₁.1 * m₁.2.2.2 = m₁.1 * m₂.2.2.2 := by
        rw [← h1, ← h2, ← h3] at hm₂; linarith [hm₁.2, hm₂.2]
      exact mul_left_cancel₀ ha_ne this
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  have hImg : Sing.image π ⊆ S ×ˢ S ×ˢ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Sing] at hm ⊢
    exact ⟨hm.1.1, hm.1.2.1, hm.1.2.2.1⟩
  have hCardS : S.card = M₀ := by
    simp only [S, Int.card_Icc]
    rw [add_sub_cancel_right, Int.toNat_natCast]
  calc Sing.card
      = (Sing.image π).card := (Finset.card_image_of_injOn hInj).symm
    _ ≤ (S ×ˢ S ×ˢ S).card := Finset.card_le_card hImg
    _ = M₀ ^ 3 := by rw [Finset.card_product, Finset.card_product, hCardS]; ring

/-- For a fixed nonzero displacement `Δ = (dx, dy) ∈ [-B₀, B₀]²`, the number of linear parts
    `(a, b, c, d) ∈ [1, M₀]⁴` with `a d ≠ b c` such that `w = (a dx + b dy, c dx + d dy)` has
    primitive height `≤ R` is at most `12 * R * n * M₀²` (assuming `2 * B₀ * M₀ ≤ n`). -/
lemma card_bad_linear_for_dir_le {B₀ M₀ n R : ℕ} (hBM : 2 * B₀ * M₀ ≤ n)
    (Δ : ℤ × ℤ) (hΔ_ne : Δ ≠ (0, 0))
    (hΔ_bd : Δ.1.natAbs ≤ B₀ ∧ Δ.2.natAbs ≤ B₀) :
    let S := Finset.Icc (1 : ℤ) M₀
    ((S ×ˢ S ×ˢ S ×ˢ S).filter (fun m =>
      m.1 * m.2.2.2 - m.2.1 * m.2.2.1 ≠ 0 ∧
      rInfVec (primVec (m.1 * Δ.1 + m.2.1 * Δ.2, m.2.2.1 * Δ.1 + m.2.2.2 * Δ.2)) ≤ R)).card
      ≤ 12 * R * n * M₀ ^ 2 := by
  intro S
  set BadM := (S ×ˢ S ×ˢ S ×ˢ S).filter (fun m =>
    m.1 * m.2.2.2 - m.2.1 * m.2.2.1 ≠ 0 ∧
    rInfVec (primVec (m.1 * Δ.1 + m.2.1 * Δ.2, m.2.2.1 * Δ.1 + m.2.2.2 * Δ.2)) ≤ R)
  set BadW := (intBox n).filter (fun w => w ≠ (0, 0) ∧ rInfVec (primVec w) ≤ R)
  have hCardS : S.card = M₀ := by simp only [S, Int.card_Icc]; omega
  have hW_mem : ∀ m ∈ BadM,
      (m.1 * Δ.1 + m.2.1 * Δ.2, m.2.2.1 * Δ.1 + m.2.2.2 * Δ.2) ∈ BadW := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_product, S, Finset.mem_Icc, BadM] at hm
    rcases hm with ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, ⟨hd1, hd2⟩⟩, hdet, hle⟩
    simp only [Finset.mem_filter, BadW, intBox, Finset.mem_product, Finset.mem_Icc]
    have h1a : (m.1 * Δ.1).natAbs ≤ M₀ * B₀ := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) hΔ_bd.1
    have h2a : (m.2.1 * Δ.2).natAbs ≤ M₀ * B₀ := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) hΔ_bd.2
    have h3a : (m.2.2.1 * Δ.1).natAbs ≤ M₀ * B₀ := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) hΔ_bd.1
    have h4a : (m.2.2.2 * Δ.2).natAbs ≤ M₀ * B₀ := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) hΔ_bd.2
    have hSum1 : (m.1 * Δ.1 + m.2.1 * Δ.2).natAbs ≤ n := by
      have := Int.natAbs_add_le (m.1 * Δ.1) (m.2.1 * Δ.2)
      have : 2 * (M₀ * B₀) ≤ n := by linarith
      omega
    have hSum2 : (m.2.2.1 * Δ.1 + m.2.2.2 * Δ.2).natAbs ≤ n := by
      have := Int.natAbs_add_le (m.2.2.1 * Δ.1) (m.2.2.2 * Δ.2)
      have : 2 * (M₀ * B₀) ≤ n := by linarith
      omega
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_, hle⟩
    intro h0
    have hInj := affineMap_injective (t₁ := 0) (t₂ := 0) hdet
    have : affineMap m.1 m.2.1 m.2.2.1 m.2.2.2 0 0 Δ =
           affineMap m.1 m.2.1 m.2.2.1 m.2.2.2 0 0 (0, 0) := by
      unfold affineMap; simpa using h0
    exact hΔ_ne (hInj this)
  by_cases hdx : Δ.1 ≠ 0
  · let φ : ℤ × ℤ × ℤ × ℤ → (ℤ × ℤ) × ℤ × ℤ := fun m =>
      ((m.1 * Δ.1 + m.2.1 * Δ.2, m.2.2.1 * Δ.1 + m.2.2.2 * Δ.2), m.2.1, m.2.2.2)
    have hInj : Set.InjOn φ BadM := by
      intro m₁ _ m₂ _ hEq
      have hw1 : m₁.1 * Δ.1 + m₁.2.1 * Δ.2 = m₂.1 * Δ.1 + m₂.2.1 * Δ.2 :=
        congrArg (fun p => p.1.1) hEq
      have hw2 : m₁.2.2.1 * Δ.1 + m₁.2.2.2 * Δ.2 = m₂.2.2.1 * Δ.1 + m₂.2.2.2 * Δ.2 :=
        congrArg (fun p => p.1.2) hEq
      have hb : m₁.2.1 = m₂.2.1 := congrArg (fun p => p.2.1) hEq
      have hd : m₁.2.2.2 = m₂.2.2.2 := congrArg (fun p => p.2.2) hEq
      have ha : m₁.1 = m₂.1 := mul_right_cancel₀ hdx (by rw [hb] at hw1; linarith)
      have hc : m₁.2.2.1 = m₂.2.2.1 := mul_right_cancel₀ hdx (by rw [hd] at hw2; linarith)
      exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))
    have hImg : BadM.image φ ⊆ BadW ×ˢ S ×ˢ S := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
      refine Finset.mem_product.mpr ⟨hW_mem m hm, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_product, BadM] at hm
      exact Finset.mem_product.mpr ⟨hm.1.2.1, hm.1.2.2.2⟩
    calc BadM.card
        = (BadM.image φ).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ (BadW ×ˢ S ×ˢ S).card := Finset.card_le_card hImg
      _ = BadW.card * (M₀ ^ 2) := by
            rw [Finset.card_product, Finset.card_product, hCardS]; ring
      _ ≤ (12 * R * n) * M₀ ^ 2 := Nat.mul_le_mul_right _ (card_low_prim_height_vecs_le n R)
  · have hdy : Δ.2 ≠ 0 := by
      intro h2; apply hΔ_ne; exact Prod.ext (not_ne_iff.mp hdx) h2
    let φ : ℤ × ℤ × ℤ × ℤ → (ℤ × ℤ) × ℤ × ℤ := fun m =>
      ((m.1 * Δ.1 + m.2.1 * Δ.2, m.2.2.1 * Δ.1 + m.2.2.2 * Δ.2), m.1, m.2.2.1)
    have hInj : Set.InjOn φ BadM := by
      intro m₁ _ m₂ _ hEq
      have hw1 : m₁.1 * Δ.1 + m₁.2.1 * Δ.2 = m₂.1 * Δ.1 + m₂.2.1 * Δ.2 :=
        congrArg (fun p => p.1.1) hEq
      have hw2 : m₁.2.2.1 * Δ.1 + m₁.2.2.2 * Δ.2 = m₂.2.2.1 * Δ.1 + m₂.2.2.2 * Δ.2 :=
        congrArg (fun p => p.1.2) hEq
      have ha : m₁.1 = m₂.1 := congrArg (fun p => p.2.1) hEq
      have hc : m₁.2.2.1 = m₂.2.2.1 := congrArg (fun p => p.2.2) hEq
      have hb : m₁.2.1 = m₂.2.1 := mul_right_cancel₀ hdy (by rw [ha] at hw1; linarith)
      have hd : m₁.2.2.2 = m₂.2.2.2 := mul_right_cancel₀ hdy (by rw [hc] at hw2; linarith)
      exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))
    have hImg : BadM.image φ ⊆ BadW ×ˢ S ×ˢ S := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
      refine Finset.mem_product.mpr ⟨hW_mem m hm, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_product, BadM] at hm
      exact Finset.mem_product.mpr ⟨hm.1.1, hm.1.2.2.1⟩
    calc BadM.card
        = (BadM.image φ).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ (BadW ×ˢ S ×ˢ S).card := Finset.card_le_card hImg
      _ = BadW.card * (M₀ ^ 2) := by
            rw [Finset.card_product, Finset.card_product, hCardS]; ring
      _ ≤ (12 * R * n) * M₀ ^ 2 := Nat.mul_le_mul_right _ (card_low_prim_height_vecs_le n R)

/-- An injective high-slope embedding of `F₀` into `[0, n)²` where every collinear triple
    in `F₀.triples` maps to a collinear triple of primitive height strictly greater than `R`. -/
def IsHighSlopeEmbedding {B₀ : ℕ} (F₀ : IntConfig B₀) (n R : ℕ)
    (f : ℤ × ℤ → ℤ × ℤ) : Prop :=
  Set.InjOn f F₀.points ∧
  (∀ p ∈ F₀.points, 0 ≤ (f p).1 ∧ (f p).1 < (n : ℤ) ∧ 0 ≤ (f p).2 ∧ (f p).2 < (n : ℤ)) ∧
  (∀ t ∈ F₀.triples,
    Collinear (f t.1) (f t.2.1) (f t.2.2) ∧
    R < rInfVec (primVec ((f t.2.1).1 - (f t.1).1, (f t.2.1).2 - (f t.1).2)))

/-- **Theorem 1.3 (Affine Breakdown of General Lattice Extensions)**:
    For any finite integer configuration `F₀ ⊂ [0, B₀]²` (`B₀ ≥ 1`) containing three non-collinear
    points, any `n` and slope threshold `R`, setting `M₀ = n / (4 * B₀)`, if
    `2 * (M₀ + 12 * F₀.triples.card * R * n) ≤ M₀²`, then there exists a finite family of at least
    `(M₀⁴ / 2) * (n / 2)²` pairwise distinct (as functions on `F₀.points`) injective high-slope
    embeddings of `F₀` into `H_{>R}` on `[0, n)²`! -/
theorem affine_breakdown_explicit {B₀ : ℕ} (_hB₀ : 1 ≤ B₀) (F₀ : IntConfig B₀)
    (p₀ p₁ p₂ : ℤ × ℤ) (hp₀ : p₀ ∈ F₀.points) (hp₁ : p₁ ∈ F₀.points) (hp₂ : p₂ ∈ F₀.points)
    (hFrame : det2 (p₁.1 - p₀.1, p₁.2 - p₀.2) (p₂.1 - p₀.1, p₂.2 - p₀.2) ≠ 0)
    (n R : ℕ)
    (hThresh : 2 * (n / (4 * B₀) + 12 * F₀.triples.card * R * n) ≤ (n / (4 * B₀)) ^ 2) :
    ∃ (Embeds : Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)),
      (∀ e ∈ Embeds,
        IsHighSlopeEmbedding F₀ n R (affineMap e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2)) ∧
      (∀ e₁ ∈ Embeds, ∀ e₂ ∈ Embeds,
        (∀ p ∈ F₀.points,
          affineMap e₁.1 e₁.2.1 e₁.2.2.1 e₁.2.2.2.1 e₁.2.2.2.2.1 e₁.2.2.2.2.2 p =
          affineMap e₂.1 e₂.2.1 e₂.2.2.1 e₂.2.2.2.1 e₂.2.2.2.2.1 e₂.2.2.2.2.2 p) →
        e₁ = e₂) ∧
      ((n / (4 * B₀)) ^ 4 / 2) * (n / 2) ^ 2 ≤ Embeds.card := by
  set M₀ := n / (4 * B₀)
  have hBM : 2 * B₀ * M₀ ≤ n / 2 := by
    have h1 : 4 * B₀ * M₀ ≤ n := Nat.mul_div_le n (4 * B₀)
    have h2 : 2 * (2 * B₀ * M₀) ≤ n := by linarith
    omega
  have hBM_n : 2 * B₀ * M₀ ≤ n := by omega
  let S : Finset ℤ := Finset.Icc (1 : ℤ) M₀
  let T : Finset ℤ := Finset.Icc (0 : ℤ) ((n / 2 : ℕ) - 1 : ℤ)
  let AllLin := S ×ˢ S ×ˢ S ×ˢ S
  let GoodLin := AllLin.filter (fun m =>
    m.1 * m.2.2.2 - m.2.1 * m.2.2.1 ≠ 0 ∧
    ∀ t ∈ F₀.triples,
      R < rInfVec (primVec (
        m.1 * (t.2.1.1 - t.1.1) + m.2.1 * (t.2.1.2 - t.1.2),
        m.2.2.1 * (t.2.1.1 - t.1.1) + m.2.2.2 * (t.2.1.2 - t.1.2))))
  let Embeds : Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
    (GoodLin ×ˢ (T ×ˢ T)).image (fun x => (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, x.2.1, x.2.2))
  refine ⟨Embeds, ?_, ?_, ?_⟩
  · -- Every element of Embeds is a valid high-slope embedding
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨m, t⟩, hmt, rfl⟩
    rcases Finset.mem_product.mp hmt with ⟨hmGood, ht⟩
    rcases Finset.mem_filter.mp hmGood with ⟨hmAll, hdet, hHigh⟩
    rcases Finset.mem_product.mp hmAll with ⟨ha, hbcd⟩
    rcases Finset.mem_product.mp hbcd with ⟨hb, hcd⟩
    rcases Finset.mem_product.mp hcd with ⟨hc, hd⟩
    rcases Finset.mem_product.mp ht with ⟨ht1, ht2⟩
    simp only [S, T, Finset.mem_Icc] at ha hb hc hd ht1 ht2
    refine ⟨(affineMap_injective hdet).injOn, ?_, ?_⟩
    · intro p hp
      have ⟨hp1l, hp1u, hp2l, hp2u⟩ := F₀.points_bound p hp
      unfold affineMap
      have hProd1 : m.1 * p.1 ≤ (M₀ : ℤ) * (B₀ : ℤ) :=
        mul_le_mul ha.2 hp1u hp1l (by omega)
      have hProd2 : m.2.1 * p.2 ≤ (M₀ : ℤ) * (B₀ : ℤ) :=
        mul_le_mul hb.2 hp2u hp2l (by omega)
      have hProd3 : m.2.2.1 * p.1 ≤ (M₀ : ℤ) * (B₀ : ℤ) :=
        mul_le_mul hc.2 hp1u hp1l (by omega)
      have hProd4 : m.2.2.2 * p.2 ≤ (M₀ : ℤ) * (B₀ : ℤ) :=
        mul_le_mul hd.2 hp2u hp2l (by omega)
      have hNonneg1 : 0 ≤ m.1 * p.1 := mul_nonneg (by omega) hp1l
      have hNonneg2 : 0 ≤ m.2.1 * p.2 := mul_nonneg (by omega) hp2l
      have hNonneg3 : 0 ≤ m.2.2.1 * p.1 := mul_nonneg (by omega) hp1l
      have hNonneg4 : 0 ≤ m.2.2.2 * p.2 := mul_nonneg (by omega) hp2l
      have hMB_int : 2 * ((M₀ : ℤ) * (B₀ : ℤ)) ≤ ((n / 2 : ℕ) : ℤ) := by
        have : 2 * (M₀ * B₀) ≤ n / 2 := by linarith
        exact_mod_cast this
      dsimp only
      refine ⟨by omega, by omega, by omega, by omega⟩
    · intro tr htr
      refine ⟨affineMap_preserves_collinear m.1 m.2.1 m.2.2.1 m.2.2.2 t.1 t.2
                (F₀.triples_collinear tr htr), ?_⟩
      have hDiff :
          ((affineMap m.1 m.2.1 m.2.2.1 m.2.2.2 t.1 t.2 tr.2.1).1 -
            (affineMap m.1 m.2.1 m.2.2.1 m.2.2.2 t.1 t.2 tr.1).1,
           (affineMap m.1 m.2.1 m.2.2.1 m.2.2.2 t.1 t.2 tr.2.1).2 -
            (affineMap m.1 m.2.1 m.2.2.1 m.2.2.2 t.1 t.2 tr.1).2) =
          (m.1 * (tr.2.1.1 - tr.1.1) + m.2.1 * (tr.2.1.2 - tr.1.2),
           m.2.2.1 * (tr.2.1.1 - tr.1.1) + m.2.2.2 * (tr.2.1.2 - tr.1.2)) := by
        unfold affineMap; ext <;> ring
      rw [hDiff]
      exact hHigh tr htr
  · -- Distinct tuples produce distinct functions on F₀.points (via the non-collinear frame)
    intro e₁ _ e₂ _ hEq
    have ⟨ha, hb, hc, hd, ht1, ht2⟩ :=
      affineMap_params_unique_of_frame hFrame (hEq p₀ hp₀) (hEq p₁ hp₁) (hEq p₂ hp₂)
    exact Prod.ext ha (Prod.ext hb (Prod.ext hc (Prod.ext hd (Prod.ext ht1 ht2))))
  · -- Cardinality lower bound
    have hBadCount : (AllLin \ GoodLin).card ≤ M₀ ^ 3 + F₀.triples.card * (12 * R * n * M₀ ^ 2) := by
      let Sing := AllLin.filter (fun m => m.1 * m.2.2.2 - m.2.1 * m.2.2.1 = 0)
      let BadEdge : ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) → Finset (ℤ × ℤ × ℤ × ℤ) := fun t =>
        AllLin.filter (fun m =>
          m.1 * m.2.2.2 - m.2.1 * m.2.2.1 ≠ 0 ∧
          rInfVec (primVec (
            m.1 * (t.2.1.1 - t.1.1) + m.2.1 * (t.2.1.2 - t.1.2),
            m.2.2.1 * (t.2.1.1 - t.1.1) + m.2.2.2 * (t.2.1.2 - t.1.2))) ≤ R)
      have hSub : AllLin \ GoodLin ⊆ Sing ∪ F₀.triples.biUnion BadEdge := by
        intro m hm
        rw [Finset.mem_sdiff] at hm
        rw [Finset.mem_union]
        by_cases hdet : m.1 * m.2.2.2 - m.2.1 * m.2.2.1 = 0
        · left; exact Finset.mem_filter.mpr ⟨hm.1, hdet⟩
        · right
          have hNotGood : ¬ ∀ t ∈ F₀.triples,
              R < rInfVec (primVec (
                m.1 * (t.2.1.1 - t.1.1) + m.2.1 * (t.2.1.2 - t.1.2),
                m.2.2.1 * (t.2.1.1 - t.1.1) + m.2.2.2 * (t.2.1.2 - t.1.2))) := by
            intro hall
            exact hm.2 (Finset.mem_filter.mpr ⟨hm.1, hdet, hall⟩)
          push Not at hNotGood
          rcases hNotGood with ⟨t, ht, hle⟩
          exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hm.1, hdet, hle⟩⟩
      calc (AllLin \ GoodLin).card
          ≤ (Sing ∪ F₀.triples.biUnion BadEdge).card := Finset.card_le_card hSub
        _ ≤ Sing.card + (F₀.triples.biUnion BadEdge).card := Finset.card_union_le _ _
        _ ≤ M₀ ^ 3 + ∑ t ∈ F₀.triples, (BadEdge t).card :=
            Nat.add_le_add (card_singular_matrices_le M₀) Finset.card_biUnion_le
        _ ≤ M₀ ^ 3 + ∑ _t ∈ F₀.triples, (12 * R * n * M₀ ^ 2) := by
            apply Nat.add_le_add_left
            apply Finset.sum_le_sum
            intro t ht
            have hmem := F₀.triples_mem t ht
            have hdist := F₀.triples_distinct t ht
            have hb1 := F₀.points_bound t.1 hmem.1
            have hb2 := F₀.points_bound t.2.1 hmem.2.1
            have hne : (t.2.1.1 - t.1.1, t.2.1.2 - t.1.2) ≠ (0, 0) := by
              intro h0
              apply hdist.1
              have h1 := congrArg Prod.fst h0
              have h2 := congrArg Prod.snd h0
              exact Prod.ext (by linarith) (by linarith)
            exact card_bad_linear_for_dir_le hBM_n (t.2.1.1 - t.1.1, t.2.1.2 - t.1.2) hne
              ⟨by omega, by omega⟩
        _ = M₀ ^ 3 + F₀.triples.card * (12 * R * n * M₀ ^ 2) := by simp
    have hAllCard : AllLin.card = M₀ ^ 4 := by
      have hS : S.card = M₀ := by
        simp only [S, Int.card_Icc]
        rw [add_sub_cancel_right, Int.toNat_natCast]
      simp only [AllLin, Finset.card_product, hS]; ring
    have hGoodSub : GoodLin ⊆ AllLin := Finset.filter_subset _ _
    have hGoodCard : M₀ ^ 4 / 2 ≤ GoodLin.card := by
      have hSplit : (AllLin \ GoodLin).card + GoodLin.card = AllLin.card :=
        Finset.card_sdiff_add_card_eq_card hGoodSub
      have hBadLe : 2 * (M₀ ^ 3 + F₀.triples.card * (12 * R * n * M₀ ^ 2)) ≤ M₀ ^ 4 := by
        have hEq1 : 2 * (M₀ ^ 3 + F₀.triples.card * (12 * R * n * M₀ ^ 2)) =
            2 * (M₀ + 12 * F₀.triples.card * R * n) * M₀ ^ 2 := by ring
        have hEq2 : M₀ ^ 4 = M₀ ^ 2 * M₀ ^ 2 := by ring
        rw [hEq1, hEq2]
        exact Nat.mul_le_mul_right (M₀ ^ 2) hThresh
      omega
    have hCardT : T.card = n / 2 := by
      simp only [T]
      by_cases hn2 : n / 2 = 0
      · rw [hn2]; simp
      · rw [Int.card_Icc]; omega
    have hEmbedInj : Function.Injective
        (fun x : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ) =>
          (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, x.2.1, x.2.2)) := by
      intro x y h
      rcases x with ⟨⟨a1, b1, c1, d1⟩, ⟨t11, t12⟩⟩
      rcases y with ⟨⟨a2, b2, c2, d2⟩, ⟨t21, t22⟩⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl
    have hEmbedCard : Embeds.card = GoodLin.card * (n / 2) ^ 2 := by
      rw [Finset.card_image_of_injective _ hEmbedInj]
      simp only [Finset.card_product, hCardT]; ring
    rw [hEmbedCard]
    exact Nat.mul_le_mul_right _ hGoodCard

/-! ### Explicit Instantiations for the Pasch (`6v, 4L`) and Pappus (`9v, 9L`) Configurations -/

/-- Explicit integer Pasch configuration in `[0, 8]²`:
    `6` points `(0,0), (6,0), (8,0), (0,6), (0,4), (4,2)` and `4` collinear triples. -/
def paschIntConfig : IntConfig 8 where
  points := {(0, 0), (6, 0), (8, 0), (0, 6), (0, 4), (4, 2)}
  triples := {
    ((0, 0), (6, 0), (8, 0)),
    ((0, 0), (0, 4), (0, 6)),
    ((6, 0), (4, 2), (0, 6)),
    ((8, 0), (4, 2), (0, 4))
  }
  points_bound := by decide
  triples_mem := by decide
  triples_distinct := by decide
  triples_collinear := by decide

/-- Explicit integer Pappus configuration in `[0, 18]²`:
    `9` points `(0,0), (6,0), (18,0), (0,6), (12,6), (18,6), (14,4), (9,3), (4,2)` and `9` lines. -/
def pappusIntConfig : IntConfig 18 where
  points := {(0, 0), (6, 0), (18, 0), (0, 6), (12, 6), (18, 6), (14, 4), (9, 3), (4, 2)}
  triples := {
    ((0, 0), (6, 0), (18, 0)),
    ((0, 6), (12, 6), (18, 6)),
    ((4, 2), (9, 3), (14, 4)),
    ((0, 0), (4, 2), (12, 6)),
    ((6, 0), (4, 2), (0, 6)),
    ((0, 0), (9, 3), (18, 6)),
    ((18, 0), (9, 3), (0, 6)),
    ((6, 0), (14, 4), (18, 6)),
    ((18, 0), (14, 4), (12, 6))
  }
  points_bound := by decide
  triples_mem := by decide
  triples_distinct := by decide
  triples_collinear := by decide

/-- **Theorem 1.3 (Pasch instantiation)**: for any `n` and `R` with
    `2 * (n / 32 + 48 * R * n) ≤ (n / 32)²`, there are at least `((n / 32)⁴ / 2) * (n / 2)²`
    distinct injective high-slope copies of Pasch in `H_{>R}`. -/
theorem pasch_affine_breakdown (n R : ℕ)
    (hThresh : 2 * (n / 32 + 48 * R * n) ≤ (n / 32) ^ 2) :
    ∃ (Embeds : Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)),
      (∀ e ∈ Embeds,
        IsHighSlopeEmbedding paschIntConfig n R
          (affineMap e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2)) ∧
      ((n / 32) ^ 4 / 2) * (n / 2) ^ 2 ≤ Embeds.card := by
  have hCard : paschIntConfig.triples.card = 4 := by decide
  have hT : 2 * (n / (4 * 8) + 12 * paschIntConfig.triples.card * R * n) ≤ (n / (4 * 8)) ^ 2 := by
    rw [hCard]; exact hThresh
  obtain ⟨E, hE, _, hC⟩ :=
    affine_breakdown_explicit (by decide : 1 ≤ 8) paschIntConfig (0, 0) (6, 0) (0, 6)
      (by decide) (by decide) (by decide) (by decide) n R hT
  exact ⟨E, hE, hC⟩

/-- **Theorem 1.3 (Pappus instantiation)**: for any `n` and `R` with
    `2 * (n / 72 + 108 * R * n) ≤ (n / 72)²`, there are at least `((n / 72)⁴ / 2) * (n / 2)²`
    distinct injective high-slope copies of Pappus in `H_{>R}`. -/
theorem pappus_affine_breakdown (n R : ℕ)
    (hThresh : 2 * (n / 72 + 108 * R * n) ≤ (n / 72) ^ 2) :
    ∃ (Embeds : Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)),
      (∀ e ∈ Embeds,
        IsHighSlopeEmbedding pappusIntConfig n R
          (affineMap e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2)) ∧
      ((n / 72) ^ 4 / 2) * (n / 2) ^ 2 ≤ Embeds.card := by
  have hCard : pappusIntConfig.triples.card = 9 := by decide
  have hT : 2 * (n / (4 * 18) + 12 * pappusIntConfig.triples.card * R * n) ≤ (n / (4 * 18)) ^ 2 := by
    rw [hCard]; exact hThresh
  obtain ⟨E, hE, _, hC⟩ :=
    affine_breakdown_explicit (by decide : 1 ≤ 18) pappusIntConfig (0, 0) (6, 0) (0, 6)
      (by decide) (by decide) (by decide) (by decide) n R hT
  exact ⟨E, hE, hC⟩

end NoThreeInLine.Geometry
