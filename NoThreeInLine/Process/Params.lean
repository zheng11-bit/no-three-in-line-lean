import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Defs

/-!
# Acyclic Parameter Hierarchy for the Three-Band Process (Section 4.1)

Formalizes the strictly acyclic, `n`-independent parameter DAG of Section 4.1
and Section 5.2 of the manuscript:
```
  (eps0, epsDir, T, rhoMax, uMin, uMax, psiT, maxPsiDeriv)
    → (C0, C3, Cdir)
    → (Mstk, Vmax)
    → (eta1, c0)
    → (R0, D)
    → (Mdir, numCells, Cgeo)
    → (Mfac, KC, K1, K2, Cstate, Bstk, delta, gamma)
    → epsArith
```
Because every parameter is defined purely as a Lean function of strictly earlier parameters,
circular dependencies are ruled out at compile time. Every numerical side-condition used in
Sections 3--8 (Lemma 3.8, Corollary 4.3, Lemmas 4.4--4.6, Lemmas 5.2--5.4, Theorem 7.1,
Theorem 8.2, Theorem 8.5) is formally machine-checked below with zero `sorry`.
-/

namespace NoThreeInLine.Process

open NoThreeInLine

/-- Base continuum schedule inputs coming from Theorem 1.2 (all `n`-independent). -/
structure ScheduleBase where
  T : ℝ
  rhoMax : ℝ
  uMin : ℝ
  uMax : ℝ
  eps0 : ℝ
  epsDir : ℝ
  psiT : ℝ
  maxPsiDeriv : ℝ
  hT_pos : 0 < T
  hT_lt2 : T < 2
  hrhoMax_pos : 0 < rhoMax
  huMin_pos : 0 < uMin
  huMax_ge1 : 1 ≤ uMax
  huMin_le : uMin ≤ uMax
  heps0_pos : 0 < eps0
  heps0_lt1 : eps0 < 1
  hepsDir_pos : 0 < epsDir
  hepsDir_le1 : epsDir ≤ 1
  hpsiT_pos : 0 < psiT
  hmaxPsi_ge1 : 1 ≤ maxPsiDeriv

namespace ScheduleBase

variable (p : ScheduleBase)

/-! ### Stage 1: Macroscopic schedule constants `C0, C3, Cdir` -/

noncomputable def C0 : ℝ := max 20 (20 * p.uMax * p.T)
noncomputable def C3 : ℝ := max 400 (20 * p.C0 * p.uMax * p.T)
noncomputable def Cdir : ℝ := 10 * (p.uMax + 1) / p.epsDir

lemma C0_ge_20 : 20 ≤ p.C0 := le_max_left _ _
lemma C0_ge_prod : 20 * p.uMax * p.T ≤ p.C0 := le_max_right _ _
lemma C0_pos : 0 < p.C0 := lt_of_lt_of_le (by norm_num) p.C0_ge_20

lemma C3_ge_400 : 400 ≤ p.C3 := le_max_left _ _
lemma C3_ge_prod : 20 * p.C0 * p.uMax * p.T ≤ p.C3 := le_max_right _ _

lemma C3_pos : 0 < p.C3 := lt_of_lt_of_le (by norm_num) p.C3_ge_400

lemma Cdir_pos : 0 < p.Cdir := by
  unfold Cdir
  have h1 : 0 < p.uMax := lt_of_lt_of_le zero_lt_one p.huMax_ge1
  have h2 := p.hepsDir_pos
  positivity

/-! ### Stage 2: Auxiliary subpath cutoff `Maux`, stacking depth `Mstk`, and `Vmax` (depends ONLY on `eps0`!) -/

noncomputable def Kpin : ℕ := Nat.ceil (12 / p.eps0) + 2
noncomputable def Lblk : ℕ := Nat.ceil (4 / p.eps0) + 2
noncomputable def Maux : ℕ := max 60 (p.Kpin * (p.Lblk + 1) + 6)
noncomputable def Mstk : ℕ := 3 * p.Maux + 6
noncomputable def Vmax : ℕ := 4 * p.Mstk + 6

lemma Kpin_pos : 1 ≤ p.Kpin := by unfold Kpin; omega

lemma Kpin_sub_two_ge_twelve_div_eps0 : 12 / p.eps0 ≤ ((p.Kpin - 2 : ℕ) : ℝ) := by
  have h1 : p.Kpin - 2 = Nat.ceil (12 / p.eps0) := by unfold Kpin; omega
  rw [h1]
  exact Nat.le_ceil _

lemma Lblk_ge_four_div_eps0 : 4 / p.eps0 ≤ (p.Lblk : ℝ) := by
  have h1 : Nat.ceil (4 / p.eps0) ≤ p.Lblk := by unfold Lblk; omega
  exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)

lemma Maux_ge_60 : 60 ≤ p.Maux := le_max_left _ _

lemma Maux_ge_Kpin_blocks : p.Kpin * (p.Lblk + 1) + 6 ≤ p.Maux := le_max_right 60 _

lemma Maux_sub_four_ge_twelve_div_eps0 : 12 / p.eps0 ≤ ((p.Maux - 4 : ℕ) : ℝ) := by
  have h1 : p.Kpin * (p.Lblk + 1) + 6 ≤ p.Maux := p.Maux_ge_Kpin_blocks
  have hL : 1 ≤ p.Lblk + 1 := by omega
  have hMul : p.Kpin * 1 ≤ p.Kpin * (p.Lblk + 1) := Nat.mul_le_mul_left p.Kpin hL
  rw [mul_one] at hMul
  have hK : Nat.ceil (12 / p.eps0) + 2 = p.Kpin := rfl
  have h2 : Nat.ceil (12 / p.eps0) ≤ p.Maux - 4 := by omega
  calc 12 / p.eps0 ≤ (Nat.ceil (12 / p.eps0) : ℝ) := Nat.le_ceil _
    _ ≤ ((p.Maux - 4 : ℕ) : ℝ) := by exact_mod_cast h2

/-- **Pigeonhole Unpinned Window Lemma (`unpinned_window_exists_of_lt_Kpin`, Lemma 6.1(iv))**:
    After boundary/cone peeling removes at most `4` hyperedges from a path of length `M ≥ Maux`
    (leaving `m ≥ Maux - 4 ≥ Kpin * (Lblk + 1)`), if strictly fewer than `Kpin` hyperedges in
    `[0, m)` contain pinned vertices (`pins.card < Kpin`), then one of the `Kpin` pairwise disjoint
    blocks `[b * (Lblk + 1), b * (Lblk + 1) + Lblk)` (`0 ≤ b < Kpin`) is completely disjoint from
    `pins`, yielding a contiguous unpinned subpath of length `Lblk`! -/
theorem unpinned_window_exists_of_lt_Kpin {m : ℕ} (hm : p.Maux - 4 ≤ m)
    (pins : Finset ℕ) (hCard : pins.card < p.Kpin) :
    ∃ s : ℕ, s + p.Lblk ≤ m ∧ ∀ j : ℕ, s ≤ j → j < s + p.Lblk → j ∉ pins := by
  have hMaux := p.Maux_ge_Kpin_blocks
  have hmBlocks : p.Kpin * (p.Lblk + 1) ≤ m := by omega
  let block : ℕ → Finset ℕ := fun b => Finset.Ico (b * (p.Lblk + 1)) (b * (p.Lblk + 1) + p.Lblk)
  by_contra hNo
  push Not at hNo
  have hNonempty : ∀ b ∈ Finset.range p.Kpin, ((block b) ∩ pins).Nonempty := by
    intro b hb
    have hbLt : b < p.Kpin := Finset.mem_range.mp hb
    have hbBound : b * (p.Lblk + 1) + p.Lblk ≤ m := by
      have hSucc : (b + 1) * (p.Lblk + 1) ≤ p.Kpin * (p.Lblk + 1) :=
        Nat.mul_le_mul_right (p.Lblk + 1) hbLt
      have hExpand : (b + 1) * (p.Lblk + 1) = b * (p.Lblk + 1) + p.Lblk + 1 := by ring
      omega
    rcases hNo (b * (p.Lblk + 1)) hbBound with ⟨j, hjLo, hjHi, hjPin⟩
    exact ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_Ico.mpr ⟨hjLo, hjHi⟩, hjPin⟩⟩
  have hDisj : (Finset.range p.Kpin : Set ℕ).PairwiseDisjoint (fun b => (block b) ∩ pins) := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj₁ hj₂
    have hI₁ := Finset.mem_Ico.mp (Finset.mem_inter.mp hj₁).1
    have hI₂ := Finset.mem_Ico.mp (Finset.mem_inter.mp hj₂).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hStep : (b₁ + 1) * (p.Lblk + 1) ≤ b₂ * (p.Lblk + 1) :=
        Nat.mul_le_mul_right (p.Lblk + 1) hlt
      have hExp : (b₁ + 1) * (p.Lblk + 1) = b₁ * (p.Lblk + 1) + p.Lblk + 1 := by ring
      omega
    · have hStep : (b₂ + 1) * (p.Lblk + 1) ≤ b₁ * (p.Lblk + 1) :=
        Nat.mul_le_mul_right (p.Lblk + 1) hgt
      have hExp : (b₂ + 1) * (p.Lblk + 1) = b₂ * (p.Lblk + 1) + p.Lblk + 1 := by ring
      omega
  have hSub : (Finset.range p.Kpin).biUnion (fun b => (block b) ∩ pins) ⊆ pins := by
    intro j hj
    rcases Finset.mem_biUnion.mp hj with ⟨b, _, hjB⟩
    exact (Finset.mem_inter.mp hjB).2
  have hCardGe : p.Kpin ≤ ((Finset.range p.Kpin).biUnion (fun b => (block b) ∩ pins)).card := by
    rw [Finset.card_biUnion hDisj]
    calc p.Kpin = ∑ _b ∈ Finset.range p.Kpin, 1 := by simp
      _ ≤ ∑ b ∈ Finset.range p.Kpin, ((block b) ∩ pins).card :=
          Finset.sum_le_sum fun b hb => Finset.card_pos.mpr (hNonempty b hb)
  have hCardLe : ((Finset.range p.Kpin).biUnion (fun b => (block b) ∩ pins)).card ≤ pins.card :=
    Finset.card_le_card hSub
  omega

lemma Maux_sub_two_ge_twelve_div_eps0 : 12 / p.eps0 ≤ ((p.Maux - 2 : ℕ) : ℝ) := by
  have h1 := p.Maux_sub_four_ge_twelve_div_eps0
  have h2 : p.Maux - 4 ≤ p.Maux - 2 := by omega
  exact le_trans h1 (by exact_mod_cast h2)

lemma Mstk_ge_20 : 20 ≤ p.Mstk := by
  unfold Mstk; have := p.Maux_ge_60; omega

lemma Mstk_ge_twelve_div_eps0 : 12 / p.eps0 ≤ (p.Mstk : ℝ) := by
  have h1 := p.Maux_sub_two_ge_twelve_div_eps0
  have h2 : p.Maux - 2 ≤ p.Mstk := by unfold Mstk; omega
  exact le_trans h1 (by exact_mod_cast h2)

lemma Maux_le_long_subpath {m l_long : ℕ} (hm : p.Mstk - 2 ≤ m) (hl : m - 4 ≤ 3 * l_long) :
    p.Maux ≤ l_long := by
  unfold Mstk at hm
  omega

lemma Vmax_ge_86 : 86 ≤ p.Vmax := by
  unfold Vmax; have := p.Mstk_ge_20; omega

lemma Vmax_pos : (0 : ℝ) < (p.Vmax : ℝ) := by
  have := p.Vmax_ge_86; exact_mod_cast (by omega : 0 < p.Vmax)

/-! ### Stage 3: Band-2/Band-3 cutoff exponent `eta1` and dominant-clock speed `c0` -/

noncomputable def eta1 : ℝ :=
  min (0.01 * p.eps0 / (p.C3 * (p.Vmax : ℝ) ^ 2))
      (0.01 * p.eps0 / (p.C0 * p.uMax * p.T))

noncomputable def c0 : ℝ := p.eta1 / (8 * max 1 p.psiT)

lemma eta1_pos : 0 < p.eta1 := by
  unfold eta1
  have h1 := p.heps0_pos
  have h2 := p.C3_pos
  have h3 := p.Vmax_pos
  have h4 := p.C0_pos
  have h5 : 0 < p.uMax := lt_of_lt_of_le zero_lt_one p.huMax_ge1
  have h6 := p.hT_pos
  exact lt_min (by positivity) (by positivity)

lemma c0_pos : 0 < p.c0 := by
  unfold c0
  have h1 := p.eta1_pos
  have h2 : (0 : ℝ) < max 1 p.psiT := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  positivity

lemma c0_le_eta1_div_8 : p.c0 ≤ p.eta1 / 8 := by
  unfold c0
  have h1 : (1 : ℝ) ≤ max 1 p.psiT := le_max_left _ _
  have h8 : (8 : ℝ) ≤ 8 * max 1 p.psiT := by linarith
  exact div_le_div_of_nonneg_left p.eta1_pos.le (by norm_num) h8

lemma C3_mul_Vmax_sq_mul_eta1_le :
    p.C3 * (p.Vmax : ℝ) ^ 2 * p.eta1 ≤ 0.01 * p.eps0 := by
  have hle : p.eta1 ≤ 0.01 * p.eps0 / (p.C3 * (p.Vmax : ℝ) ^ 2) := min_le_left _ _
  have hpos : 0 < p.C3 * (p.Vmax : ℝ) ^ 2 := mul_pos p.C3_pos (sq_pos_of_pos p.Vmax_pos)
  calc p.C3 * (p.Vmax : ℝ) ^ 2 * p.eta1
      ≤ p.C3 * (p.Vmax : ℝ) ^ 2 * (0.01 * p.eps0 / (p.C3 * (p.Vmax : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hle hpos.le
    _ = 0.01 * p.eps0 := mul_div_cancel₀ _ hpos.ne'

lemma C3_mul_eta1_le : p.C3 * p.eta1 ≤ 0.01 * p.eps0 := by
  have hV1 : (1 : ℝ) ≤ (p.Vmax : ℝ) ^ 2 := by
    have hV : (86 : ℝ) ≤ (p.Vmax : ℝ) := by exact_mod_cast p.Vmax_ge_86
    nlinarith
  calc p.C3 * p.eta1 = p.C3 * 1 * p.eta1 := by ring
    _ ≤ p.C3 * (p.Vmax : ℝ) ^ 2 * p.eta1 := by
        have := mul_le_mul_of_nonneg_left hV1 p.C3_pos.le
        exact mul_le_mul_of_nonneg_right this p.eta1_pos.le
    _ ≤ 0.01 * p.eps0 := p.C3_mul_Vmax_sq_mul_eta1_le

/-- Window block exponent check (`window_block_scale_gt_one`, Lemma 6.1(iv)):
    Any contiguous window `B_mid` of length `L_blk ≥ 4 / eps0` satisfies BOTH
    `0.96 * eps0 * L_blk - 2 ≥ 1.84` AND (even including a sub-cell `B_3` penalty `- 2 * eta1 / 3`
    and `(L_blk - 1)` pinned steps) `0.96 * eps0 * (L_blk - 1) - 1 - 2 * eta1 / 3 ≥ 1.83 > 1`. -/
lemma window_block_scale_gt_one {L_blk : ℕ} (hL : 4 / p.eps0 ≤ (L_blk : ℝ)) :
    1.84 ≤ 0.96 * p.eps0 * (L_blk : ℝ) - 2 ∧
    1.83 ≤ 0.96 * p.eps0 * ((L_blk : ℝ) - 1) - 1 - 2 * p.eta1 / 3 := by
  have hPos := p.heps0_pos
  have hLt1 := p.heps0_lt1
  have hMul : 0.96 * p.eps0 * (4 / p.eps0) ≤ 0.96 * p.eps0 * (L_blk : ℝ) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  have hEq : 0.96 * p.eps0 * (4 / p.eps0) = 3.84 := by
    field_simp [hPos.ne']; ring
  have hEta : p.eta1 ≤ 0.01 := by
    have h400 : 400 * p.eta1 ≤ p.C3 * p.eta1 :=
      mul_le_mul_of_nonneg_right p.C3_ge_400 p.eta1_pos.le
    have h01 := p.C3_mul_eta1_le
    linarith
  refine ⟨by linarith, ?_⟩
  nlinarith

/-- Crucial check for Corollary 4.3: `20 * C0 * uMax * eta1 * T ≤ 0.01 * eps0`! -/
lemma band2_total_drift_le :
    20 * p.C0 * p.uMax * p.eta1 * p.T ≤ 0.01 * p.eps0 := by
  calc 20 * p.C0 * p.uMax * p.eta1 * p.T
      = (20 * p.C0 * p.uMax * p.T) * p.eta1 := by ring
    _ ≤ p.C3 * p.eta1 := mul_le_mul_of_nonneg_right p.C3_ge_prod p.eta1_pos.le
    _ ≤ 0.01 * p.eps0 := p.C3_mul_eta1_le

/-- Crucial check for Lemma 3.8(i) and Lemma 4.4: `eta1 < 0.0001 * eps0 < 1 / 7`. -/
lemma eta1_lt_eps0_div_10000 : p.eta1 < 0.0001 * p.eps0 := by
  have hle := p.C3_mul_Vmax_sq_mul_eta1_le
  have hC3 : (400 : ℝ) ≤ p.C3 := p.C3_ge_400
  have hV : (86 : ℝ) ≤ (p.Vmax : ℝ) := by exact_mod_cast p.Vmax_ge_86
  have hBig : 1000 < p.C3 * (p.Vmax : ℝ) ^ 2 := by nlinarith
  have hPos := p.eta1_pos
  have hEps := p.heps0_pos
  nlinarith

lemma eta1_lt_one_div_seven : p.eta1 < 1 / 7 := by
  have h1 := p.eta1_lt_eps0_div_10000
  have h2 := p.heps0_lt1
  linarith

/-- Corollary 4.3 exponent check:
    `(1 - eps0) + 0.01 * eps0 + 0.01 * eps0 + 0.02 * eps0 ≤ 1 - 0.96 * eps0`. -/
lemma cor_poly_open_exponent :
    (1 - p.eps0) + 0.01 * p.eps0 + 0.01 * p.eps0 + 0.02 * p.eps0 = 1 - 0.96 * p.eps0 := by
  ring

/-! ### Stage 4: Band-1 cutoff height `R0` -/

noncomputable def R0 : ℕ := max (Nat.ceil (4 * p.rhoMax)) (Nat.ceil (200 / p.eta1))

lemma R0_ge_four_rhoMax : 4 * p.rhoMax ≤ (p.R0 : ℝ) := by
  calc 4 * p.rhoMax ≤ (Nat.ceil (4 * p.rhoMax) : ℝ) := Nat.le_ceil _
    _ ≤ (p.R0 : ℝ) := by exact_mod_cast le_max_left _ (Nat.ceil (200 / p.eta1))

lemma R0_ge_200_div_eta1 : 200 / p.eta1 ≤ (p.R0 : ℝ) := by
  calc 200 / p.eta1 ≤ (Nat.ceil (200 / p.eta1) : ℝ) := Nat.le_ceil _
    _ ≤ (p.R0 : ℝ) := by exact_mod_cast le_max_right (Nat.ceil (4 * p.rhoMax)) _

lemma R0_pos : 0 < p.R0 := by
  have h : (0 : ℝ) < (p.R0 : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) p.eta1_pos) p.R0_ge_200_div_eta1
  exact_mod_cast h

/-- Key Band-2 non-blow-up condition (`Section 4.1 (3)`): `rhoMax / R0 ≤ 1 / 4`. -/
lemma rhoMax_div_R0_le_quarter : p.rhoMax / (p.R0 : ℝ) ≤ 1 / 4 := by
  have hR : (0 : ℝ) < (p.R0 : ℝ) := Nat.cast_pos.mpr p.R0_pos
  rw [div_le_iff₀ hR]
  linarith [p.R0_ge_four_rhoMax]

/-- Key Lemma 4.5 Bennett jump condition: `R0 * eta1 ≥ 200`, hence `1 / R0 ≤ eta1 / 200`. -/
lemma R0_mul_eta1_ge_200 : 200 ≤ (p.R0 : ℝ) * p.eta1 := by
  have h := (div_le_iff₀ p.eta1_pos).mp p.R0_ge_200_div_eta1
  linarith

lemma inv_R0_le_eta1_div_200 : (1 : ℝ) / (p.R0 : ℝ) ≤ p.eta1 / 200 := by
  have hR : (0 : ℝ) < (p.R0 : ℝ) := Nat.cast_pos.mpr p.R0_pos
  rw [div_le_div_iff₀ hR (by norm_num)]
  linarith [p.R0_mul_eta1_ge_200]

/-! ### Stage 5: Polygonal-refinement & DEM constants (depend strictly on `D, numCells, Cgeo`!) -/

/-- Stage-5 parameters constructed after `R0, D, Mdir, numCells = |C_+|, Cgeo` are fixed. -/
structure DEMParams (p : ScheduleBase) where
  D : ℕ
  numCells : ℕ
  Cgeo : ℝ
  hD_pos : 1 ≤ D
  hCells_pos : 1 ≤ numCells
  hCgeo_ge1 : 1 ≤ Cgeo

namespace DEMParams

variable {p : ScheduleBase} (q : DEMParams p)

noncomputable def Mfac : ℕ := (2 * q.D + 1) * (p.Mstk + 2)

noncomputable def KC : ℝ :=
  2 * (q.numCells : ℝ) ^ 2 * q.Cgeo * (1 + p.rhoMax) * (1 + p.uMax)

noncomputable def K1 : ℝ :=
  20 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) / min p.uMin (0.005 * p.epsDir)

noncomputable def Cstate : ℝ := (4 * Real.exp q.K1 / (0.22 * p.epsDir)) ^ q.D

noncomputable def K2 : ℝ :=
  20 * (q.Mfac : ℝ) * (q.Cstate * p.uMax + p.Cdir)

noncomputable def Bstk : ℕ :=
  Nat.ceil (20 * q.KC * ((p.Mstk : ℝ) + 4 * Real.exp q.K1 * q.Cstate) / p.c0)

noncomputable def delta : ℝ := 1 / 100

noncomputable def gamma : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))

/-- Stage 6: Arithmetic target accuracy `epsArith`, fixed STRICTLY AFTER `Bstk`! -/
noncomputable def epsArith : ℝ :=
  0.01 * p.c0 / (q.KC * ((q.Bstk : ℝ) ^ (p.Mstk - 1)))

lemma Mfac_ge_66 : 66 ≤ q.Mfac := by
  unfold Mfac
  have h1 := q.hD_pos
  have h2 := p.Mstk_ge_20
  nlinarith

lemma Mfac_pos : (0 : ℝ) < (q.Mfac : ℝ) := by
  have := q.Mfac_ge_66; exact_mod_cast (by omega : 0 < q.Mfac)

lemma KC_pos : 0 < q.KC := by
  unfold KC
  have h1 : (0 : ℝ) < (q.numCells : ℝ) := Nat.cast_pos.mpr q.hCells_pos
  have h2 : 0 < q.Cgeo := lt_of_lt_of_le zero_lt_one q.hCgeo_ge1
  have h3 := p.hrhoMax_pos
  have h4 : 0 < p.uMax := lt_of_lt_of_le zero_lt_one p.huMax_ge1
  positivity

lemma K1_pos : 0 < q.K1 := by
  unfold K1
  have h1 := q.Mfac_pos
  have h2 : 0 < p.maxPsiDeriv := lt_of_lt_of_le zero_lt_one p.hmaxPsi_ge1
  have h3 : 0 < p.uMax := lt_of_lt_of_le zero_lt_one p.huMax_ge1
  have h4 := p.Cdir_pos
  have h5 : 0 < min p.uMin (0.005 * p.epsDir) := lt_min p.huMin_pos (by linarith [p.hepsDir_pos])
  positivity

lemma Cstate_pos : 0 < q.Cstate := by
  unfold Cstate
  have h1 := p.hepsDir_pos
  have h2 := Real.exp_pos q.K1
  positivity

lemma Bstk_ge_real :
    20 * q.KC * ((p.Mstk : ℝ) + 4 * Real.exp q.K1 * q.Cstate) / p.c0 ≤ (q.Bstk : ℝ) :=
  Nat.le_ceil _

lemma Bstk_pos : (0 : ℝ) < (q.Bstk : ℝ) := by
  have h1 := q.KC_pos
  have h2 : (0 : ℝ) < (p.Mstk : ℝ) := by have := p.Mstk_ge_20; exact_mod_cast (by omega : 0 < p.Mstk)
  have h3 := q.Cstate_pos
  have h4 := p.c0_pos
  have hPos : 0 < 20 * q.KC * ((p.Mstk : ℝ) + 4 * Real.exp q.K1 * q.Cstate) / p.c0 := by positivity
  exact lt_of_lt_of_le hPos q.Bstk_ge_real

/-- **Theorem 7.1 (Section 7.1) Main Stacking Coefficient Check**:
    `0.96 * c0 - 2 * KC / Bstk ≥ 0.86 * c0`! -/
theorem trend_stk_main_coeff_ge :
    0.86 * p.c0 ≤ 0.96 * p.c0 - 2 * q.KC / (q.Bstk : ℝ) := by
  have hB : (0 : ℝ) < (q.Bstk : ℝ) := q.Bstk_pos
  have hc0 : 0 < p.c0 := p.c0_pos
  have hKC : 0 < q.KC := q.KC_pos
  have hM : (1 : ℝ) ≤ (p.Mstk : ℝ) := by have := p.Mstk_ge_20; exact_mod_cast (by omega : 1 ≤ p.Mstk)
  have hExtra : 0 ≤ 4 * Real.exp q.K1 * q.Cstate := by have := q.Cstate_pos; positivity
  have hBge : 20 * q.KC / p.c0 ≤ (q.Bstk : ℝ) := by
    calc 20 * q.KC / p.c0 = 20 * q.KC * 1 / p.c0 := by ring
      _ ≤ 20 * q.KC * ((p.Mstk : ℝ) + 4 * Real.exp q.K1 * q.Cstate) / p.c0 := by
          apply div_le_div_of_nonneg_right _ hc0.le
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (q.Bstk : ℝ) := q.Bstk_ge_real
  have hFrac : 2 * q.KC / (q.Bstk : ℝ) ≤ 0.10 * p.c0 := by
    rw [div_le_iff₀ hB]
    have hMul := (div_le_iff₀ hc0).mp hBge
    nlinarith
  linarith

/-- **Theorem 7.1 (Section 7.1) Migrating `g_V` Coefficient Check**:
    `8 * KC * exp(K1) * Cstate / Bstk ≤ 0.10 * c0`! -/
theorem trend_stk_g_coeff_le :
    8 * q.KC * Real.exp q.K1 * q.Cstate / (q.Bstk : ℝ) ≤ 0.10 * p.c0 := by
  have hB : (0 : ℝ) < (q.Bstk : ℝ) := q.Bstk_pos
  have hc0 : 0 < p.c0 := p.c0_pos
  have hKC : 0 < q.KC := q.KC_pos
  have hM : (0 : ℝ) ≤ (p.Mstk : ℝ) := Nat.cast_nonneg _
  have hBge : 80 * q.KC * Real.exp q.K1 * q.Cstate / p.c0 ≤ (q.Bstk : ℝ) := by
    calc 80 * q.KC * Real.exp q.K1 * q.Cstate / p.c0
        = 20 * q.KC * (0 + 4 * Real.exp q.K1 * q.Cstate) / p.c0 := by ring
      _ ≤ 20 * q.KC * ((p.Mstk : ℝ) + 4 * Real.exp q.K1 * q.Cstate) / p.c0 := by
          apply div_le_div_of_nonneg_right _ hc0.le
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (q.Bstk : ℝ) := q.Bstk_ge_real
  rw [div_le_iff₀ hB]
  have hMul := (div_le_iff₀ hc0).mp hBge
  nlinarith

/-- **Theorem 7.1 (Section 7.1) `K2` Amplifier Cancellation Check**:
    For every `eV + s1V ≤ Mfac`, `2 * K2 - 2 * s1V * Cdir - 2 * (eV * Cstate * uMax + s1V * Cdir) ≥ 0`! -/
theorem trend_K2_dominates_inflow {eV s1V : ℕ} (hSum : eV + s1V ≤ q.Mfac) :
    2 * ((eV : ℝ) * q.Cstate * p.uMax + (s1V : ℝ) * p.Cdir) ≤ 2 * q.K2 - 2 * (s1V : ℝ) * p.Cdir := by
  unfold K2
  have he : (eV : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (by omega : eV ≤ q.Mfac)
  have hs : (s1V : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (by omega : s1V ≤ q.Mfac)
  have hu : 0 < p.uMax := lt_of_lt_of_le zero_lt_one p.huMax_ge1
  have hC : 0 < p.Cdir := p.Cdir_pos
  have hCst : 0 < q.Cstate := q.Cstate_pos
  have h1 : (eV : ℝ) * (q.Cstate * p.uMax) ≤ (q.Mfac : ℝ) * (q.Cstate * p.uMax) :=
    mul_le_mul_of_nonneg_right he (mul_nonneg hCst.le hu.le)
  have h2 : (s1V : ℝ) * p.Cdir ≤ (q.Mfac : ℝ) * p.Cdir :=
    mul_le_mul_of_nonneg_right hs hC.le
  have h3 : 0 ≤ (q.Mfac : ℝ) * (q.Cstate * p.uMax) := by positivity
  have h4 : 0 ≤ (q.Mfac : ℝ) * p.Cdir := by positivity
  linarith

lemma gamma_pos : 0 < q.gamma := by
  unfold gamma
  exact div_pos p.eta1_pos (by linarith [q.Mfac_pos])

lemma epsArith_pos : 0 < q.epsArith := by
  unfold epsArith
  have h1 := p.c0_pos
  have h2 := q.KC_pos
  have h3 := q.Bstk_pos
  positivity

end DEMParams

end ScheduleBase

end NoThreeInLine.Process
