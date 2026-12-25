import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for the No-Three-in-Line Problem

This file contains the minimal, human-auditable definitions for Theorem 1.1
(collinearity, general position, `f2(n)`) and the continuum Radon-blocking
and rational-direction capacity functionals from Section 1 of the manuscript.
-/

namespace NoThreeInLine

/-- Three integer lattice points are collinear iff their signed area determinant vanishes. -/
def Collinear (p q r : ℤ × ℤ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

instance : DecidableRel fun (p : ℤ × ℤ) (qr : (ℤ × ℤ) × (ℤ × ℤ)) => Collinear p qr.1 qr.2 :=
  fun _ _ => inferInstanceAs (Decidable (_ = _))

lemma collinear_symm_12 (p q r : ℤ × ℤ) : Collinear p q r ↔ Collinear q p r := by
  unfold Collinear; constructor <;> intro h <;> linarith

lemma collinear_symm_23 (p q r : ℤ × ℤ) : Collinear p q r ↔ Collinear p r q := by
  unfold Collinear; constructor <;> intro h <;> linarith

lemma collinear_symm_13 (p q r : ℤ × ℤ) : Collinear p q r ↔ Collinear r q p := by
  unfold Collinear; constructor <;> intro h <;> linarith

/-- A finite subset `S ⊆ [0, n)²` is in *general position* (no three in a line) iff
    no three pairwise-distinct points of `S` are collinear. -/
def GeneralPosition {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S,
    p ≠ q → q ≠ r → p ≠ r →
      ¬ Collinear ((p.1 : ℤ), (p.2 : ℤ)) ((q.1 : ℤ), (q.2 : ℤ)) ((r.1 : ℤ), (r.2 : ℤ))

lemma generalPosition_empty (n : ℕ) : GeneralPosition (∅ : Finset (Fin n × Fin n)) := by
  intro p hp; exact absurd hp (Finset.notMem_empty p)

lemma generalPosition_mono {n : ℕ} {S T : Finset (Fin n × Fin n)}
    (hSub : S ⊆ T) (hT : GeneralPosition T) : GeneralPosition S :=
  fun p hp q hq r hr => hT p (hSub hp) q (hSub hq) r (hSub hr)

/-- The no-three-in-line extremal function `f_2(n)`: maximum size of a general-position
    subset of `[0, n)²`. -/
noncomputable def f2 (n : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ S : Finset (Fin n × Fin n), GeneralPosition S ∧ S.card = k }

lemma le_f2_of_generalPosition {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hGP : GeneralPosition S) : S.card ≤ f2 n := by
  apply le_csSup
  · refine ⟨n * n, ?_⟩
    rintro k ⟨T, _, rfl⟩
    calc T.card ≤ Fintype.card (Fin n × Fin n) := Finset.card_le_univ T
      _ = n * n := by simp
  · exact ⟨S, hGP, rfl⟩

/-! ### Continuum Radon-blocking and rational-direction capacity functionals -/

/-- Zero extension of a density `ρ : ℝ × ℝ → ℝ` outside `[0, 1]²`. -/
noncomputable def extendZero (ρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 then ρ p else 0

/-- Horizontal-sector chord integral `p_H(ρ; x, y, s)` for slope `s ∈ [-1, 1]`. -/
noncomputable def pH (ρ : ℝ × ℝ → ℝ) (x y s : ℝ) : ℝ :=
  ∫ x' in (0 : ℝ)..1, extendZero ρ (x', y + s * (x' - x))

/-- Vertical-sector chord integral `p_V(ρ; x, y, s)` for reciprocal slope `s ∈ [-1, 1]`. -/
noncomputable def pV (ρ : ℝ × ℝ → ℝ) (x y s : ℝ) : ℝ :=
  ∫ y' in (0 : ℝ)..1, extendZero ρ (x + s * (y' - y), y')

/-- Continuum Radon-blocking functional `α_ρ(x, y)`. -/
noncomputable def alphaRho (ρ : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  (3 / Real.pi ^ 2) * ∫ s in (-1 : ℝ)..1, (pH ρ x y s ^ 2 + pV ρ x y s ^ 2)

lemma extendZero_swap (ρ : ℝ × ℝ → ℝ) (x y : ℝ) :
    extendZero (fun q => ρ (q.2, q.1)) (x, y) = extendZero ρ (y, x) := by
  unfold extendZero
  by_cases h : 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1
  · have h' : 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 := ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
    rw [if_pos h, if_pos h']
  · have h' : ¬ (0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1) := fun ⟨a, b, c, d⟩ => h ⟨c, d, a, b⟩
    rw [if_neg h, if_neg h']

lemma pH_swap (ρ : ℝ × ℝ → ℝ) (x y s : ℝ) :
    pH (fun q => ρ (q.2, q.1)) x y s = pV ρ y x s := by
  unfold pH pV
  congr 1 with t
  exact extendZero_swap ρ t (y + s * (t - x))

lemma pV_swap (ρ : ℝ × ℝ → ℝ) (x y s : ℝ) :
    pV (fun q => ρ (q.2, q.1)) x y s = pH ρ y x s := by
  unfold pV pH
  congr 1 with t
  exact extendZero_swap ρ (x + s * (t - y)) t

/-- Coordinate-transpose invariance of `α_ρ` (Section 2.1):
    `α_{ρᵀ}(x, y) = α_ρ(y, x)` identically for every density `ρ` and `(x, y) ∈ ℝ²`. -/
theorem alphaRho_swap (ρ : ℝ × ℝ → ℝ) (x y : ℝ) :
    alphaRho (fun q => ρ (q.2, q.1)) x y = alphaRho ρ y x := by
  unfold alphaRho
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [pH_swap, pV_swap, add_comm]

/-- Primitive `ℓ_∞`-height `r_∞(d) = max(|d_1|, |d_2|)` of an integer direction vector `d`. -/
def rInfVec (d : ℤ × ℤ) : ℕ :=
  max d.1.natAbs d.2.natAbs

/-- An integer direction vector `d = (q, p)` is primitive iff `gcd(|q|, |p|) = 1`. -/
def IsPrimitiveVec (d : ℤ × ℤ) : Prop :=
  Nat.gcd d.1.natAbs d.2.natAbs = 1

/-- Dominant-coordinate chord integral `p_chord(ρ; L)` along the line through `(x, y)`
    with primitive integer direction `d = (q, p)`. -/
noncomputable def pChord (ρ : ℝ × ℝ → ℝ) (d : ℤ × ℤ) (x y : ℝ) : ℝ :=
  if d.2.natAbs ≤ d.1.natAbs then
    pH ρ x y ((d.2 : ℝ) / (d.1 : ℝ))
  else
    pV ρ x y ((d.1 : ℝ) / (d.2 : ℝ))

/-- Expected lattice-line load `Λ_L(ρ) = p_chord(ρ; L) / r_∞(L)`. -/
noncomputable def lambdaLine (ρ : ℝ × ℝ → ℝ) (d : ℤ × ℤ) (x y : ℝ) : ℝ :=
  pChord ρ d x y / (rInfVec d : ℝ)

/-! ### Exact Rational Constants of the `M = 400` Certificate (Theorem 1.2) -/

def certM : ℕ := 400
def certB : ℕ := 10000
def certK1 : ℕ := 10000
def certR0 : ℕ := 150
def certD1Int : ℕ := 19960
def certScaleNum : ℕ := 1999
def certScaleDen : ℕ := 2000

/-- Macroscopic Radon-blocking margin `ε_0 = 3999 / 4,000,000 = 0.00099975`. -/
noncomputable def certEps0 : ℝ := 3999 / 4000000

/-- Macroscopic all-rational-direction capacity margin `ε_dir = 4995 / 1,000,000`. -/
noncomputable def certEpsDir : ℝ := 4995 / 1000000

/-- Exact certified scaled total mass `I_tilde = 4,800,096,573,089 / 3,200,000,000,000 > 1.50003017`. -/
noncomputable def certMass : ℝ := 4800096573089 / 3200000000000

lemma certMass_gt_target : (150003 : ℝ) / 100000 < certMass := by
  unfold certMass; norm_num

end NoThreeInLine
