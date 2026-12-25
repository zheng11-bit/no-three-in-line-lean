import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteStkDischarge

/-!
# Concrete `I_glo` Full Algebraic Reference, Parameter & Drift Wiring (`ConcreteGloFullWiring`)

Discharges the remaining concrete algebraic and deterministic-parameter obligations connecting
`ConcreteGloDischarge.concretePaperSpecFull_liveWindow_globalOpen_tracking_tail_of_dirCap` and
`ConcreteStkDischarge.concretePaperSpecFull_oneStep_normDrift_err_le_of_tripleTracking`
(ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Exact Macroscopic Band-3 Triple Reference Identity (`hRefMatch` & `hRefCap`)**:
   - `band3CollinearPairs_symm`: exact bijection `(w, z) ↦ (z, w)` proving
     `band3CollinearPairs RB2 v S₁ S₂ = band3CollinearPairs RB2 v S₂ S₁`.
   - `concreteAlphaDiscDerivGen_mul_log_div_eq`: collapses the symmetric `(u₁ ρ₂ + ρ₁ u₂)` sum into
     `(1 / n³) ∑_{c₁, c₂} u_k(c₁) ρ_k(c₂) band3CollinearPairs RB2 v C₁ C₂`.
   - `unifiedStagePCellGen_eq_vel_mul_polyArea` & `unifiedStageCellVelGen_eq_zero_of_not_active`:
     exact identity `pCell k c₁ = u_k(c₁) * polyArea c₁` on `A_cur k` and `u_k(c₁) = 0` outside `A_cur k`.
   - `concreteBand3TripleRef` & `concreteBand3TripleRef_match_and_cap`: proves BOTH `hRefMatch` and
     `hRefCap` directly from `concreteAlphaDiscDerivGen_le_const` and lattice-area accuracy
     `|polyArea c₁ * n² / |C₁| - 1| ≤ ε_area` (ZERO Möbius approximation error needed!).
2. **Exact Deterministic Parameter & Envelope Bounds for `ConcreteGloDischarge`**:
   - `concreteAlphaTotGen_step_le` (discharging `hΔLe` with `Δ_max = O(ln n / n)`);
   - `concreteAlphaTotGen_le_linear` & `concreteQSlHatGen_ge_exp_neg` (discharging `hQSlLo`);
   - `card_latticeLinePts_le_n`, `maxBand1LineInterCard_le_n`, and `card_band1LinesMeeting_cell_le`
     (proving `|band1LinesMeeting (paperRefinedCellPts c)| ≤ D * (n / M_dir + 2)` so `M_v = O(1)`!).
3. **End-to-End `I_glo` Live-Window Tail with Discharged `hDriftGood` (`concretePaperSpecFull_glo_liveWindow_tail_of_tripleTracking`)**:
   - Eliminates `hDriftGood`, `hQSlLo`, `hRefMatch`, and `hRefCap` completely from
     `concretePaperSpecFull_liveWindow_globalOpen_tracking_tail_of_dirCap` using macroscopic `E_glo`
     open-cell and Band-3 triple tracking!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Process NoThreeInLine.Continuum NoThreeInLine.Geometry

/-! ### 1. Exact Symmetry of `band3CollinearPairs` & Macroscopic `concreteBand3TripleRef` Identity -/

private lemma rInfVec_smul_int_local (k : ℤ) (e : ℤ × ℤ) :
    rInfVec (k * e.1, k * e.2) = k.natAbs * rInfVec e := by
  unfold rInfVec
  simp only [Int.natAbs_mul, Nat.mul_max_mul_left]

lemma primVec_rInf_eq_of_det2_zero {u₁ u₂ : ℤ × ℤ}
    (hu₁ : u₁ ≠ (0, 0)) (hu₂ : u₂ ≠ (0, 0)) (hDet : det2 u₁ u₂ = 0) :
    rInfVec (primVec u₁) = rInfVec (primVec u₂) := by
  have he₁ : IsPrimitiveVec (primVec u₁) := isPrimitiveVec_primVec hu₁
  have he₂ : IsPrimitiveVec (primVec u₂) := isPrimitiveVec_primVec hu₂
  have hDetPrim : det2 (primVec u₁) (primVec u₂) = 0 := by
    have h1 := hDet
    rw [← mul_primVec_eq u₁, ← mul_primVec_eq u₂, det2_smul_left, det2_smul_right] at h1
    have hg1 : ((gcdVec u₁ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (gcdVec_pos_of_ne_zero hu₁).ne'
    have hg2 : ((gcdVec u₂ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (gcdVec_pos_of_ne_zero hu₂).ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hg1)).resolve_left hg2
  have hDetPrim' : det2 (primVec u₂) (primVec u₁) = 0 := by
    unfold det2 at hDetPrim ⊢; linarith
  have ⟨t, ht⟩ : ∃ t : ℤ, primVec u₂ = (t * (primVec u₁).1, t * (primVec u₁).2) :=
    ⟨_, (primitive_det_zero_int_line_param he₁ hDetPrim).symm⟩
  have ⟨s, hs⟩ : ∃ s : ℤ, primVec u₁ = (s * (primVec u₂).1, s * (primVec u₂).2) :=
    ⟨_, (primitive_det_zero_int_line_param he₂ hDetPrim').symm⟩
  have h1 : (primVec u₁).1 = (s * t) * (primVec u₁).1 := by
    have hs1 := congrArg Prod.fst hs; dsimp only at hs1
    have ht1 := congrArg Prod.fst ht; dsimp only at ht1
    rw [ht1] at hs1; linarith
  have h2 : (primVec u₁).2 = (s * t) * (primVec u₁).2 := by
    have hs2 := congrArg Prod.snd hs; dsimp only at hs2
    have ht2 := congrArg Prod.snd ht; dsimp only at ht2
    rw [ht2] at hs2; linarith
  have hNe0 : (primVec u₁).1 ≠ 0 ∨ (primVec u₁).2 ≠ 0 := by
    by_contra hBoth; push Not at hBoth
    have hZero : primVec u₁ = (0, 0) := Prod.ext hBoth.1 hBoth.2
    have hEq := mul_primVec_eq u₁
    rw [hZero] at hEq; simp at hEq; exact hu₁ hEq.symm
  have hST : s * t = 1 := by
    rcases hNe0 with hA | hB
    · have : (1 - s * t) * (primVec u₁).1 = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right hA]
    · have : (1 - s * t) * (primVec u₁).2 = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right hB]
  have htAbs : t.natAbs = 1 := by
    have hMul : s.natAbs * t.natAbs = 1 := by
      have := congrArg Int.natAbs hST; simpa [Int.natAbs_mul] using this
    exact Nat.eq_one_of_mul_eq_one_left hMul
  rw [ht, rInfVec_smul_int_local, htAbs, one_mul]

/-- **EXACT SYMMETRY OF `band3CollinearPairs`**: swapping `(w, z) ↦ (z, w)` is an exact bijection! -/
theorem band3CollinearPairs_symm {n : ℕ} (RB2 : ℕ) (v : Fin n × Fin n)
    (S₁ S₂ : Finset (Fin n × Fin n)) :
    band3CollinearPairs RB2 v S₁ S₂ = band3CollinearPairs RB2 v S₂ S₁ := by
  unfold band3CollinearPairs
  refine Finset.card_bij (fun wz _ => (wz.2, wz.1)) ?_ ?_ ?_
  · intro wz hwz
    rcases Finset.mem_filter.mp hwz with ⟨hProd, hv1, hv2, h12, hCol, hR⟩
    rcases Finset.mem_product.mp hProd with ⟨hw, hz⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hw⟩, hv2, hv1, h12.symm, ?_, ?_⟩
    · rw [collinear_iff_det2_eq_zero] at hCol ⊢
      unfold det2 Process.toZ at hCol ⊢; dsimp only at hCol ⊢; linarith
    · have hu1 : ((wz.1.1 : ℤ) - (v.1 : ℤ), (wz.1.2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := by
        intro h0; apply hv1
        have h1 : (wz.1.1 : ℤ) = (v.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
        have h2 : (wz.1.2 : ℤ) = (v.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
        exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
      have hu2 : ((wz.2.1 : ℤ) - (v.1 : ℤ), (wz.2.2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := by
        intro h0; apply hv2
        have h1 : (wz.2.1 : ℤ) = (v.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
        have h2 : (wz.2.2 : ℤ) = (v.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
        exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
      have hDet := (collinear_iff_det2_eq_zero _ _ _).mp hCol
      have hEqR := primVec_rInf_eq_of_det2_zero hu1 hu2 hDet
      rwa [← hEqR]
  · intro wz₁ _ wz₂ _ hEq
    exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
  · intro wz hwz
    rcases Finset.mem_filter.mp hwz with ⟨hProd, hv1, hv2, h12, hCol, hR⟩
    rcases Finset.mem_product.mp hProd with ⟨hw, hz⟩
    refine ⟨(wz.2, wz.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hw⟩, hv2, hv1, h12.symm, ?_, ?_⟩, rfl⟩
    · rw [collinear_iff_det2_eq_zero] at hCol ⊢
      unfold det2 Process.toZ at hCol ⊢; dsimp only at hCol ⊢; linarith
    · have hu1 : ((wz.1.1 : ℤ) - (v.1 : ℤ), (wz.1.2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := by
        intro h0; apply hv1
        have h1 : (wz.1.1 : ℤ) = (v.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
        have h2 : (wz.1.2 : ℤ) = (v.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
        exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
      have hu2 : ((wz.2.1 : ℤ) - (v.1 : ℤ), (wz.2.2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := by
        intro h0; apply hv2
        have h1 : (wz.2.1 : ℤ) = (v.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
        have h2 : (wz.2.2 : ℤ) = (v.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
        exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
      have hDet := (collinear_iff_det2_eq_zero _ _ _).mp hCol
      have hEqR := primVec_rInf_eq_of_det2_zero hu1 hu2 hDet
      rwa [← hEqR]

/-- **EXACT SINGLE-TERM COLLAPSE OF `concreteAlphaDiscDerivGen * (ln n / n)`**:
    Cancels the factor `2` and `Real.log n` identically using `band3CollinearPairs_symm`! -/
theorem concreteAlphaDiscDerivGen_mul_log_div_eq
    (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ) (stageOfStep : ℕ → Fin 10594)
    {n : ℕ} (hn2 : 2 ≤ n) (R0 M_dir RB2 : ℕ) (k : ℕ) (v : Fin n × Fin n) :
    let hn : 0 < n := by omega
    concreteAlphaDiscDerivGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 k v *
      (Real.log (n : ℝ) / (n : ℝ)) =
    (1 / ((n : ℝ) ^ 3)) *
      ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
          unifiedStageCellVelGen stageFn valFn massFn (stageOfStep k) c₁ *
            unifiedStepCellDensityGen stageFn valFn massFn stageOfStep n k c₂ *
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
              (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) := by
  intro hn
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  unfold concreteAlphaDiscDerivGen
  let u := unifiedStageCellVelGen (R0 := R0) stageFn valFn massFn (stageOfStep k)
  let ρ := unifiedStepCellDensityGen (R0 := R0) stageFn valFn massFn stageOfStep n k
  let B : PaperRefinedCell R0 → PaperRefinedCell R0 → ℝ := fun c₁ c₂ =>
    (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
      (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
  have hSymSum :
      (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
        (u c₁ * ρ c₂ + ρ c₁ * u c₂) * B c₁ c₂) =
      2 * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
        u c₁ * ρ c₂ * B c₁ c₂) := by
    have hSplit :
        (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
          (u c₁ * ρ c₂ + ρ c₁ * u c₂) * B c₁ c₂) =
        (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
          u c₁ * ρ c₂ * B c₁ c₂) +
        (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
          ρ c₁ * u c₂ * B c₁ c₂) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    have hSwap :
        (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
          ρ c₁ * u c₂ * B c₁ c₂) =
        (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
          u c₁ * ρ c₂ * B c₁ c₂) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
      dsimp only [B]
      rw [band3CollinearPairs_symm RB2 v]
      ring
    rw [hSplit, hSwap]; ring
  change (1 / (2 * (n : ℝ) ^ 2 * Real.log (n : ℝ))) *
      (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
        (u c₁ * ρ c₂ + ρ c₁ * u c₂) * B c₁ c₂) * (Real.log (n : ℝ) / (n : ℝ)) =
    (1 / (n : ℝ) ^ 3) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
      u c₁ * ρ c₂ * B c₁ c₂)
  rw [hSymSum]
  field_simp [hnPos.ne', hLogPos.ne']

/-- Exact identity `pCell = vel * polyArea` on every active refined cell `c ∈ unifiedStageActiveCellsGen`. -/
theorem unifiedStagePCellGen_eq_vel_mul_polyArea
    (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ) (R0 M_dir : ℕ)
    (st : Fin 10594) {c : PaperRefinedCell R0}
    (hc : c ∈ unifiedStageActiveCellsGen stageFn R0 M_dir st) :
    unifiedStagePCellGen valFn massFn R0 M_dir st c =
      unifiedStageCellVelGen stageFn valFn massFn st c * polyArea R0 M_dir c := by
  unfold unifiedStageActiveCellsGen at hc
  unfold unifiedStagePCellGen unifiedStageCellVelGen
  by_cases h1 : st.1 < 10000
  · rw [dif_pos h1] at hc
    have hSl : c.phase1Slice = some ⟨st.1, h1⟩ :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
    rw [if_pos h1, dif_pos h1, if_pos hSl]
    ring
  · rw [dif_neg h1] at hc
    rcases (Finset.mem_filter.mp hc).2 with ⟨_, h150, hSt⟩
    rw [if_neg h1, dif_neg h1, if_pos ⟨h150, hSt⟩]
    ring

/-- Outside `unifiedStageActiveCellsGen`, any positive-area cell in `paperRefinedCellFinset` has zero velocity! -/
theorem unifiedStageCellVelGen_eq_zero_of_not_active
    (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ) (R0 M_dir : ℕ)
    (st : Fin 10594) {c : PaperRefinedCell R0}
    (hcMem : c ∈ paperRefinedCellFinset R0 M_dir) (hcArea : 0 < polyArea R0 M_dir c)
    (hcNot : c ∉ unifiedStageActiveCellsGen stageFn R0 M_dir st) :
    unifiedStageCellVelGen stageFn valFn massFn st c = 0 := by
  unfold unifiedStageActiveCellsGen at hcNot
  unfold unifiedStageCellVelGen
  by_cases h1 : st.1 < 10000
  · rw [dif_pos h1] at hcNot ⊢
    split_ifs with hSl
    · exfalso; apply hcNot
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hcMem, hSl⟩, hcArea⟩
    · rfl
  · rw [dif_neg h1] at hcNot ⊢
    dsimp only at hcNot ⊢
    split_ifs with hAct
    · exfalso; apply hcNot
      exact Finset.mem_filter.mpr ⟨hcMem, hcArea, hAct.1, hAct.2⟩
    · rfl

/-- **EXACT MACROSCOPIC BAND-3 COLLINEAR-TRIPLE REFERENCE (`concreteBand3TripleRef`)**:
    Defines the exact deterministic reference `T_ref(S_v, c₁)` matching Section 7.2 Eqs. (28)–(35):
    `q_ref(k, c₁) * (1 / n) * ∑_{v ∈ S_v} ∑_{c₂} ρ_k(c₂) * (band3CollinearPairs RB2 v C₁ C₂ / |C₁|)`. -/
noncomputable def concreteBand3TripleRef {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (k : ℕ) (S_v : Finset (Fin n × Fin n)) (c₁ : PaperRefinedCell R0) : ℝ :=
  concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c₁ *
    (1 / (n : ℝ)) *
    ∑ v ∈ S_v, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
      unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) n k c₂ *
        ((band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
          (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) / ((paperRefinedCellPts hn R0 M_dir c₁).card : ℝ))

lemma concreteBand3TripleRef_nonneg {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (k : ℕ) (S_v : Finset (Fin n × Fin n)) (c₁ : PaperRefinedCell R0) :
    0 ≤ concreteBand3TripleRef hn R0 M_dir RB2 C0 uMax eta1 k S_v c₁ := by
  unfold concreteBand3TripleRef
  have hQ0 : 0 ≤ concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c₁ := by
    unfold concreteQRef concreteQRefGen concreteQHatGen concreteQSlHatGen
    refine mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ?_ (Real.exp_pos _).le)
    exact Finset.prod_nonneg fun d _ => (betaTotOf_band1ParamOfLoad_pos _).le
  refine mul_nonneg (mul_nonneg hQ0 (by positivity)) ?_
  refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun c₂ _ => ?_
  exact mul_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ n k c₂) (by positivity)

/-- **EXACT `hRefMatch` AND `hRefCap` DISCHARGE FROM LATTICE-AREA ACCURACY (ZERO MÖBIUS ERROR!)**:
    Whenever every nonempty refined cell `c₁ ∈ paperRefinedCellFinset R0 M_dir` satisfies
    `0 < polyArea c₁` and `|polyArea c₁ * n² / |C₁| - 1| ≤ ε_area`:
    1. `|(∑ c₁ ∈ A_cur k, (pCell k c₁ / q_ref k c₁) * T_ref S_v c₁) - ∑ v ∈ S_v, α'_disc(k, v) * (ln n / n)| ≤ ε_area * (certAlphaDiscDerivMax * (ln n / n)) * |S_v|`;
    2. `∑ c₁ ∈ A_cur k, (pCell k c₁ / q_ref k c₁) * T_ref S_v c₁ ≤ (1 + ε_area) * (certAlphaDiscDerivMax * (ln n / n)) * |S_v|`! -/
theorem concreteBand3TripleRef_match_and_cap
    {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    {k : ℕ} (hk : k ≤ Nat.floor (certMass * (n : ℝ)))
    (S_v : Finset (Fin n × Fin n)) {ε_area : ℝ} (hε0 : 0 ≤ ε_area)
    (hAreaAcc : ∀ c₁ ∈ paperRefinedCellFinset R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁).card ≠ 0 →
      0 < polyArea R0 M_dir c₁ ∧
      |polyArea R0 M_dir c₁ * ((n : ℝ) ^ 2) /
          ((paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁).card : ℝ) - 1| ≤ ε_area) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let q_ref := concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k
    let T_ref := concreteBand3TripleRef hn R0 M_dir RB2 C0 uMax eta1 k S_v
    let α_ref : ℝ := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))
    |(∑ c₁ ∈ spec.A_cur k, (spec.pCell k c₁ / q_ref c₁) * T_ref c₁) -
      (∑ v ∈ S_v, concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))| ≤
      ε_area * α_ref * (S_v.card : ℝ) ∧
    (∑ c₁ ∈ spec.A_cur k, (spec.pCell k c₁ / q_ref c₁) * T_ref c₁) ≤
      (1 + ε_area) * α_ref * (S_v.card : ℝ) := by
  intro hn spec q_ref T_ref α_ref
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let st := certStageOfStep n k
  let u := unifiedStageCellVelGen (R0 := R0) (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st
  let ρ := unifiedStepCellDensityGen (R0 := R0) (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) n k
  let B : (Fin n × Fin n) → PaperRefinedCell R0 → PaperRefinedCell R0 → ℝ := fun v c₁ c₂ =>
    (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
      (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
  have hBZero : ∀ v c₁ c₂, (paperRefinedCellPts hn R0 M_dir c₁).card = 0 → B v c₁ c₂ = 0 := by
    intro v c₁ c₂ h0
    have hEmp : paperRefinedCellPts hn R0 M_dir c₁ = ∅ := Finset.card_eq_zero.mp h0
    dsimp only [B]; unfold band3CollinearPairs; rw [hEmp, Finset.empty_product]; simp
  -- Step 1: Simplify `(spec.pCell k c₁ / q_ref c₁) * T_ref c₁` by cancelling `q_ref c₁`!
  have hTermSimp : ∀ c₁ ∈ spec.A_cur k,
      (spec.pCell k c₁ / q_ref c₁) * T_ref c₁ =
      (if (paperRefinedCellPts hn R0 M_dir c₁).card = 0 then 0 else
        (polyArea R0 M_dir c₁ * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn R0 M_dir c₁).card : ℝ))) *
      ((1 / ((n : ℝ) ^ 3)) * ∑ v ∈ S_v, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, u c₁ * ρ c₂ * B v c₁ c₂) := by
    intro c₁ hc₁
    have hPCell : spec.pCell k c₁ = u c₁ * polyArea R0 M_dir c₁ :=
      unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ R0 M_dir st hc₁
    by_cases hC0 : (paperRefinedCellPts hn R0 M_dir c₁).card = 0
    · rw [if_pos hC0, zero_mul]
      dsimp only [T_ref, concreteBand3TripleRef]
      have hSum0 : (∑ v ∈ S_v, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
          ρ c₂ * (B v c₁ c₂ / ((paperRefinedCellPts hn R0 M_dir c₁).card : ℝ))) = 0 :=
        Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun c₂ _ => by
          rw [hBZero v c₁ c₂ hC0, zero_div, mul_zero]
      change (spec.pCell k c₁ / q_ref c₁) * (q_ref c₁ * (1 / (n : ℝ)) *
        (∑ v ∈ S_v, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
          ρ c₂ * (B v c₁ c₂ / ((paperRefinedCellPts hn R0 M_dir c₁).card : ℝ)))) = 0
      rw [hSum0, mul_zero, mul_zero]
    · rw [if_neg hC0]
      have hQHatPos : 0 < concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁ := by
        unfold concreteQHatGen concreteQSlHatGen
        exact mul_pos (Finset.prod_pos fun d _ => betaTotOf_band1ParamOfLoad_pos _) (Real.exp_pos _)
      have hCardPos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC0)
      have hQPos : 0 < q_ref c₁ := mul_pos hCardPos hQHatPos
      change (spec.pCell k c₁ / q_ref c₁) * (q_ref c₁ * (1 / (n : ℝ)) *
        (∑ v ∈ S_v, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
          ρ c₂ * (B v c₁ c₂ / ((paperRefinedCellPts hn R0 M_dir c₁).card : ℝ)))) = _
      have hCancel : (spec.pCell k c₁ / q_ref c₁) * (q_ref c₁ * (1 / (n : ℝ))) =
          u c₁ * polyArea R0 M_dir c₁ * (1 / (n : ℝ)) := by
        rw [hPCell]; field_simp [hQPos.ne']
      rw [← mul_assoc, hCancel]
      have hFactor :
          (∑ v ∈ S_v, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
            ρ c₂ * (B v c₁ c₂ / ((paperRefinedCellPts hn R0 M_dir c₁).card : ℝ))) =
          (1 / ((paperRefinedCellPts hn R0 M_dir c₁).card : ℝ)) *
            (∑ v ∈ S_v, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, ρ c₂ * B v c₁ c₂) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₂ _ => by ring
      have hPullU :
          (∑ v ∈ S_v, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, u c₁ * ρ c₂ * B v c₁ c₂) =
          u c₁ * (∑ v ∈ S_v, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, ρ c₂ * B v c₁ c₂) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₂ _ => by ring
      rw [hFactor, hPullU]
      field_simp [hnPos.ne', hCardPos.ne']
  -- Step 2: Expand `∑ v ∈ S_v, α'_disc(k, v) * (ln n / n)` as a sum over `c₁ ∈ spec.A_cur k`!
  have hActSub : spec.A_cur k ⊆ paperRefinedCellFinset R0 M_dir := by
    intro c₁ hc₁
    change c₁ ∈ unifiedStageActiveCellsGen (gridTreeGet certStageGrid) R0 M_dir st at hc₁
    unfold unifiedStageActiveCellsGen at hc₁
    by_cases h1 : st.1 < 10000
    · rw [dif_pos h1] at hc₁
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).1
    · rw [dif_neg h1] at hc₁
      exact (Finset.mem_filter.mp hc₁).1
  have hAlphaEq :
      (∑ v ∈ S_v, concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))) =
      ∑ c₁ ∈ spec.A_cur k,
        (1 / ((n : ℝ) ^ 3)) * ∑ v ∈ S_v, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, u c₁ * ρ c₂ * B v c₁ c₂ := by
    have hPerV : ∀ v ∈ S_v,
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)) =
        (1 / ((n : ℝ) ^ 3)) * ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, u c₁ * ρ c₂ * B v c₁ c₂ := fun v _ =>
      concreteAlphaDiscDerivGen_mul_log_div_eq _ _ _ _ (by omega : 2 ≤ n) R0 M_dir RB2 k v
    rw [Finset.sum_congr rfl hPerV, ← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    symm
    refine Finset.sum_subset hActSub ?_
    intro c₁ hcMem hcNot
    by_cases hC0 : (paperRefinedCellPts hn R0 M_dir c₁).card = 0
    · rw [Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun c₂ _ => by
        rw [hBZero v c₁ c₂ hC0, mul_zero], mul_zero]
    · have hAreaPos : 0 < polyArea R0 M_dir c₁ := (hAreaAcc c₁ hcMem hC0).1
      have hU0 : u c₁ = 0 :=
        unifiedStageCellVelGen_eq_zero_of_not_active _ _ _ R0 M_dir st hcMem hAreaPos hcNot
      rw [Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun c₂ _ => by
        rw [hU0, zero_mul, zero_mul], mul_zero]
  -- Step 3: Subtract term-by-term over `c₁ ∈ spec.A_cur k`!
  have hAlphaSumLe :
      (∑ v ∈ S_v, concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))) ≤
      α_ref * (S_v.card : ℝ) := by
    calc _ ≤ ∑ _v ∈ S_v, α_ref := Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_right
              (concreteAlphaDiscDerivGen_le_const hn3 R0 M_dir RB2 hk v)
              (div_nonneg hLogPos.le hnPos.le)
      _ = α_ref * (S_v.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hMatch :
      |(∑ c₁ ∈ spec.A_cur k, (spec.pCell k c₁ / q_ref c₁) * T_ref c₁) -
        (∑ v ∈ S_v, concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))| ≤
      ε_area * α_ref * (S_v.card : ℝ) := by
    rw [Finset.sum_congr rfl hTermSimp, hAlphaEq, ← Finset.sum_sub_distrib]
    calc |∑ c₁ ∈ spec.A_cur k,
            ((if (paperRefinedCellPts hn R0 M_dir c₁).card = 0 then 0 else
                (polyArea R0 M_dir c₁ * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn R0 M_dir c₁).card : ℝ))) *
              ((1 / ((n : ℝ) ^ 3)) * ∑ v ∈ S_v, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, u c₁ * ρ c₂ * B v c₁ c₂) -
             (1 / ((n : ℝ) ^ 3)) * ∑ v ∈ S_v, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, u c₁ * ρ c₂ * B v c₁ c₂)|
        ≤ ∑ c₁ ∈ spec.A_cur k,
            |((if (paperRefinedCellPts hn R0 M_dir c₁).card = 0 then 0 else
                (polyArea R0 M_dir c₁ * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn R0 M_dir c₁).card : ℝ))) - 1) *
              ((1 / ((n : ℝ) ^ 3)) * ∑ v ∈ S_v, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, u c₁ * ρ c₂ * B v c₁ c₂)| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c₁ _ => le_of_eq ?_)
          congr 1; ring
      _ ≤ ∑ c₁ ∈ spec.A_cur k,
            ε_area * ((1 / ((n : ℝ) ^ 3)) * ∑ v ∈ S_v, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, u c₁ * ρ c₂ * B v c₁ c₂) := by
          refine Finset.sum_le_sum fun c₁ hc₁ => ?_
          have hBaseNN : 0 ≤ (1 / ((n : ℝ) ^ 3)) * ∑ v ∈ S_v, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, u c₁ * ρ c₂ * B v c₁ c₂ :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun c₂ _ =>
              mul_nonneg (mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ c₁)
                (unifiedStepCellDensityGen_nonneg _ _ _ _ n k c₂)) (Nat.cast_nonneg _))
          by_cases hC0 : (paperRefinedCellPts hn R0 M_dir c₁).card = 0
          · have hZ : (1 / ((n : ℝ) ^ 3)) * ∑ v ∈ S_v, ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, u c₁ * ρ c₂ * B v c₁ c₂ = 0 := by
              rw [Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun c₂ _ => by
                rw [hBZero v c₁ c₂ hC0, mul_zero], mul_zero]
            rw [hZ, mul_zero, mul_zero, abs_zero]
          · rw [if_neg hC0, abs_mul, abs_of_nonneg hBaseNN]
            exact mul_le_mul_of_nonneg_right (hAreaAcc c₁ (hActSub hc₁) hC0).2 hBaseNN
      _ = ε_area * (∑ v ∈ S_v, concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))) := by
          rw [← Finset.mul_sum, ← hAlphaEq]
      _ ≤ ε_area * (α_ref * (S_v.card : ℝ)) := mul_le_mul_of_nonneg_left hAlphaSumLe hε0
      _ = ε_area * α_ref * (S_v.card : ℝ) := by ring
  refine ⟨hMatch, ?_⟩
  have hUp := (abs_le.mp hMatch).2
  linarith

/-! ### 2. Exact Deterministic `ConcreteGloDischarge` Parameter & Envelope Bounds -/

/-- **EXACT ONE-STEP `concreteAlphaTotGen` UPPER BOUND (`hΔLe`)**:
    For every `n ≥ 3`, `j ≤ ⌊certMass * n⌋`, and refined cell `c`,
    `(concreteAlphaTotGen (j+1) c - concreteAlphaTotGen j c) * Real.log n ≤
      (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * n)) * (Real.log n / n)`! -/
theorem concreteAlphaTotGen_step_le {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 : ℝ} {j : ℕ} (hj : j ≤ Nat.floor (certMass * (n : ℝ)))
    (c : PaperRefinedCell R0) :
    let hn : 0 < n := by omega
    (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
     concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ) ≤
      (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) *
        (Real.log (n : ℝ) / (n : ℝ)) := by
  intro hn
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hQuad := concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) j c
  have hBarLe : concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c ≤ certAlphaDiscDerivMax := by
    unfold concreteAlphaDiscDerivBarGen finsetMaxReal
    split_ifs with hNe
    · exact Finset.sup'_le hNe _ fun v _ => concreteAlphaDiscDerivGen_le_const hn3 R0 M_dir RB2 hj v
    · unfold certAlphaDiscDerivMax; norm_num
  have hBarMul : concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ)) ≤
      certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hBarLe (div_nonneg hLogNN hnPos.le)
  have hEq : concreteHLowMax C0 uMax eta1 n j + certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) +
      (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) =
      (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) *
        (Real.log (n : ℝ) / (n : ℝ)) := by
    unfold concreteHLowMax; field_simp [hnPos.ne']
  have hQ2 := hQuad.2
  linarith

/-- **EXACT POLYNOMIAL LOWER BOUND ON `concreteQSlHatGen` (`hQSlLo`)**:
    For every `n ≥ 3`, `k ≤ ⌊certMass * n⌋`, and refined cell `c`,
    `concreteQSlHatGen k c ≥ Real.exp (-((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / 2) * certMass * Real.log n))`! -/
theorem concreteQSlHatGen_ge_exp_neg {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    {k : ℕ} (hk : k ≤ Nat.floor (certMass * (n : ℝ))) (c : PaperRefinedCell R0) :
    let hn : 0 < n := by omega
    Real.exp (-((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / 2) *
        certMass * Real.log (n : ℝ))) ≤
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c := by
  intro hn
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  unfold concreteQSlHatGen
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  -- Bound `concreteAlphaTotGen k c * Real.log n` by telescoping from `0` to `k`!
  have h0 : concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
      (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 0 c = 0 := by
    unfold concreteAlphaTotGen; simp
  have hTele : concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
      (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c * Real.log (n : ℝ) =
      ∑ j ∈ Finset.range k,
        (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
         concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ) := by
    rw [← Finset.sum_mul, Finset.sum_range_sub
      (fun j => concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) k, h0, sub_zero]
  rw [hTele]
  have hStepConst : ∀ j ∈ Finset.range k,
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ) ≤
      (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / 2) *
        (Real.log (n : ℝ) / (n : ℝ)) := by
    intro j hj
    have hjLe : j ≤ Nat.floor (certMass * (n : ℝ)) := le_trans (Nat.le_of_lt (Finset.mem_range.mp hj)) hk
    have h1 := concreteAlphaTotGen_step_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) hjLe c
    have hLipPos : (0 : ℝ) ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
    have hDivLe : certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ certAlphaDiscStepLip / 2 := by
      have : (2 : ℝ) ≤ 2 * (n : ℝ) := by linarith
      exact div_le_div_of_nonneg_left hLipPos (by norm_num) this
    exact le_trans h1 (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hLogPos.le hnPos.le))
  have hkLeR : (k : ℝ) ≤ certMass * (n : ℝ) := by
    have h1 : (k : ℝ) ≤ (Nat.floor (certMass * (n : ℝ)) : ℝ) := by exact_mod_cast hk
    have hMassPos : (0 : ℝ) ≤ certMass * (n : ℝ) := by unfold certMass; positivity
    exact le_trans h1 (Nat.floor_le hMassPos)
  have hConstNN : 0 ≤ 20 * C0 * uMax * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / 2 := by
    unfold certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
  calc ∑ j ∈ Finset.range k,
          (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
              (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
           concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
              (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ)
      ≤ ∑ _j ∈ Finset.range k,
          (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / 2) *
            (Real.log (n : ℝ) / (n : ℝ)) := Finset.sum_le_sum hStepConst
    _ = (k : ℝ) * ((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / 2) *
          (Real.log (n : ℝ) / (n : ℝ))) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (certMass * (n : ℝ)) * ((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / 2) *
          (Real.log (n : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hkLeR (mul_nonneg hConstNN (div_nonneg hLogPos.le hnPos.le))
    _ = (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / 2) *
          certMass * Real.log (n : ℝ) := by field_simp [hnPos.ne']

/-- Every nonzero-direction lattice line in `[0, n)²` contains at most `n` points! -/
theorem card_latticeLinePts_le_n {n : ℕ} {d : ℤ × ℤ} (hd : d ≠ (0, 0)) (ξ : ℤ) :
    (latticeLinePts (n := n) d ξ).card ≤ n := by
  by_cases h1 : d.1 ≠ 0
  · -- Inject into `Fin n` via `p ↦ p.1`!
    have hInj : Set.InjOn (fun p : Fin n × Fin n => p.1) (latticeLinePts (n := n) d ξ : Set (Fin n × Fin n)) := by
      intro p hp q hq hEq1
      have hpE : d.1 * (p.2 : ℤ) - d.2 * (p.1 : ℤ) = ξ := (Finset.mem_filter.mp hp).2
      have hqE : d.1 * (q.2 : ℤ) - d.2 * (q.1 : ℤ) = ξ := (Finset.mem_filter.mp hq).2
      have hMul : d.1 * ((p.2 : ℤ) - (q.2 : ℤ)) = 0 := by
        have hEq1' : p.1 = q.1 := hEq1
        rw [hEq1'] at hpE; linarith
      have hSub0 : (p.2 : ℤ) - (q.2 : ℤ) = 0 := (mul_eq_zero.mp hMul).resolve_left h1
      exact Prod.ext hEq1 (Fin.ext (by omega))
    calc (latticeLinePts d ξ).card
        = ((latticeLinePts d ξ).image Prod.fst).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := Fintype.card_fin n
  · push Not at h1
    have h2 : d.2 ≠ 0 := fun h2 => hd (Prod.ext h1 h2)
    have hInj : Set.InjOn (fun p : Fin n × Fin n => p.2) (latticeLinePts (n := n) d ξ : Set (Fin n × Fin n)) := by
      intro p hp q hq hEq2
      have hpE : d.1 * (p.2 : ℤ) - d.2 * (p.1 : ℤ) = ξ := (Finset.mem_filter.mp hp).2
      have hqE : d.1 * (q.2 : ℤ) - d.2 * (q.1 : ℤ) = ξ := (Finset.mem_filter.mp hq).2
      have hMul : d.2 * ((p.1 : ℤ) - (q.1 : ℤ)) = 0 := by
        have hEq2' : p.2 = q.2 := hEq2
        rw [hEq2'] at hpE; linarith
      have hSub0 : (p.1 : ℤ) - (q.1 : ℤ) = 0 := (mul_eq_zero.mp hMul).resolve_left h2
      exact Prod.ext (Fin.ext (by omega)) hEq2
    calc (latticeLinePts d ξ).card
        = ((latticeLinePts d ξ).image Prod.snd).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := Fintype.card_fin n

/-- Every Band-1 line intersects any subset `A ⊆ [0, n)²` in at most `n` points! -/
theorem maxBand1LineInterCard_le_n {n R0 : ℕ} (A : Finset (Fin n × Fin n)) :
    maxBand1LineInterCard (R0 := R0) A ≤ n := by
  unfold maxBand1LineInterCard
  refine Finset.sup_le fun l _ => ?_
  exact le_trans (Finset.card_le_card Finset.inter_subset_left)
    (card_latticeLinePts_le_n l.dir_ne_zero l.toLatticeIntercept)

/-- **EXACT BAND-1 INTERCEPT-BAND COUNT BOUND (`card_band1LinesMeeting_cell_le`)**:
    For every refined cell `c : PaperRefinedCell R0` (`0 < M_dir`, `0 < n`), EVERY Band-1 line
    meeting `paperRefinedCellPts hn R0 M_dir c` in direction `d` has its integer intercept lying in
    the band `[b * n / M_dir, (b + 1) * n / M_dir]`, so at most `n / M_dir + 2` lines per direction
    meet the cell (hence `M_v ≤ D * (1 / M_dir + 2 / n) * certBand1RateConst = O(1)`!)! -/
theorem card_band1LinesMeeting_cell_le {n R0 M_dir : ℕ} (hn : 0 < n) (hM : 0 < M_dir)
    (c : PaperRefinedCell R0) :
    (band1LinesMeeting (R0 := R0) (paperRefinedCellPts hn R0 M_dir c)).card ≤
      Fintype.card (PaperBand1DirIdx R0) * (n / M_dir + 2) := by
  let A := paperRefinedCellPts hn R0 M_dir c
  -- Map each `l ∈ band1LinesMeeting A` into `d : PaperBand1DirIdx R0` and offset `l.paperIntercept - base(d)`.
  let base : PaperBand1DirIdx R0 → ℤ := fun d =>
    (c.band1Band d * (n : ℤ)) / (M_dir : ℤ)
  let target : Finset (PaperBand1DirIdx R0 × ℤ) :=
    (Finset.univ : Finset (PaperBand1DirIdx R0)).biUnion fun d =>
      (Finset.Icc (base d) (base d + ((n / M_dir + 1 : ℕ) : ℤ))).image (fun ξ => (d, ξ))
  have hSub : (band1LinesMeeting (R0 := R0) A).image (fun l => (l.dirIdx, l.paperIntercept)) ⊆ target := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨l, hl, rfl⟩
    rcases (Finset.mem_filter.mp hl).2 with ⟨v, hv⟩
    have hvLine : v ∈ latticeLinePts l.dir l.toLatticeIntercept := (Finset.mem_inter.mp hv).1
    have hvCell : v ∈ A := (Finset.mem_inter.mp hv).2
    have hEqLat : l.dir.1 * (v.2 : ℤ) - l.dir.2 * (v.1 : ℤ) = l.toLatticeIntercept :=
      (Finset.mem_filter.mp hvLine).2
    have hEqPaper : l.paperIntercept = paperBand1InterceptInt l.dir (v.1 : ℤ) (v.2 : ℤ) := by
      unfold PaperBand1LineIdx.toLatticeIntercept at hEqLat
      unfold paperBand1InterceptInt
      split_ifs at hEqLat ⊢ with h10 h01
      · rw [h10] at hEqLat; dsimp only at hEqLat; omega
      · rw [h01] at hEqLat; dsimp only at hEqLat; omega
      · omega
    have hCellEq : paperRefinedCellOfPt hn R0 M_dir v = c := (Finset.mem_filter.mp hvCell).2
    have hBandEq : (l.paperIntercept * (M_dir : ℤ)) / (n : ℤ) = c.band1Band l.dirIdx := by
      have hB := congrArg (fun rc => rc.band1Band l.dirIdx) hCellEq
      rw [hEqPaper]
      exact hB
    have hnZ : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    have hMZ : (0 : ℤ) < (M_dir : ℤ) := Int.natCast_pos.mpr hM
    have hMulLo : c.band1Band l.dirIdx * (n : ℤ) ≤ l.paperIntercept * (M_dir : ℤ) := by
      have h1 := Int.mul_ediv_add_emod (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
      have h2 := Int.emod_nonneg (l.paperIntercept * (M_dir : ℤ)) hnZ.ne'
      rw [hBandEq] at h1; linarith
    have hMulHi : l.paperIntercept * (M_dir : ℤ) < (c.band1Band l.dirIdx + 1) * (n : ℤ) := by
      have h1 := Int.mul_ediv_add_emod (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
      have h2 := Int.emod_lt_of_pos (l.paperIntercept * (M_dir : ℤ)) hnZ
      rw [hBandEq] at h1; linarith
    have hBase1 := Int.mul_ediv_add_emod (c.band1Band l.dirIdx * (n : ℤ)) (M_dir : ℤ)
    have hBaseRem0 := Int.emod_nonneg (c.band1Band l.dirIdx * (n : ℤ)) hMZ.ne'
    have hBaseRemLt := Int.emod_lt_of_pos (c.band1Band l.dirIdx * (n : ℤ)) hMZ
    have hDivNat : (M_dir : ℤ) * ((n / M_dir : ℕ) : ℤ) + ((n % M_dir : ℕ) : ℤ) = (n : ℤ) := by
      exact_mod_cast Nat.div_add_mod n M_dir
    have hModLt : ((n % M_dir : ℕ) : ℤ) < (M_dir : ℤ) := by exact_mod_cast Nat.mod_lt n hM
    have hLo : base l.dirIdx ≤ l.paperIntercept := by
      dsimp only [base]
      by_contra hLt; push Not at hLt
      have h1 : (l.paperIntercept + 1) * (M_dir : ℤ) ≤ ((c.band1Band l.dirIdx * (n : ℤ)) / (M_dir : ℤ)) * (M_dir : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) hMZ.le
      nlinarith
    have hHi : l.paperIntercept ≤ base l.dirIdx + ((n / M_dir + 1 : ℕ) : ℤ) := by
      dsimp only [base]
      by_contra hGt; push Not at hGt
      have h1 : ((c.band1Band l.dirIdx * (n : ℤ)) / (M_dir : ℤ) + ((n / M_dir : ℕ) : ℤ) + 2) * (M_dir : ℤ) ≤
          l.paperIntercept * (M_dir : ℤ) :=
        mul_le_mul_of_nonneg_right (by push_cast at hGt; omega) hMZ.le
      nlinarith
    exact Finset.mem_biUnion.mpr ⟨l.dirIdx, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨l.paperIntercept, Finset.mem_Icc.mpr ⟨hLo, hHi⟩, rfl⟩⟩
  have hInj : Set.InjOn (fun l : PaperBand1LineIdx n R0 => (l.dirIdx, l.paperIntercept))
      (band1LinesMeeting (R0 := R0) A : Set (PaperBand1LineIdx n R0)) := by
    intro l₁ _ l₂ _ hEq
    have hD : l₁.dir = l₂.dir := congrArg (fun p : PaperBand1DirIdx R0 × ℤ => p.1.1) hEq
    have hI : l₁.paperIntercept = l₂.paperIntercept := congrArg (fun p : PaperBand1DirIdx R0 × ℤ => p.2) hEq
    exact Subtype.ext (Prod.ext hD hI)
  have hCardTarget : target.card ≤ Fintype.card (PaperBand1DirIdx R0) * (n / M_dir + 2) := by
    calc target.card
        ≤ ∑ d : PaperBand1DirIdx R0,
            ((Finset.Icc (base d) (base d + ((n / M_dir + 1 : ℕ) : ℤ))).image (fun ξ => (d, ξ))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ d : PaperBand1DirIdx R0, (Finset.Icc (base d) (base d + ((n / M_dir + 1 : ℕ) : ℤ))).card :=
          Finset.sum_le_sum fun d _ => Finset.card_image_le
      _ = ∑ _d : PaperBand1DirIdx R0, (n / M_dir + 2) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Int.card_Icc]
          have hSub : base d + ((n / M_dir + 1 : ℕ) : ℤ) + 1 - base d = ((n / M_dir + 2 : ℕ) : ℤ) := by
            push_cast; ring
          rw [hSub]; exact Int.toNat_natCast _
      _ = Fintype.card (PaperBand1DirIdx R0) * (n / M_dir + 2) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  calc (band1LinesMeeting (R0 := R0) A).card
      = ((band1LinesMeeting (R0 := R0) A).image (fun l => (l.dirIdx, l.paperIntercept))).card :=
        (Finset.card_image_of_injOn hInj).symm
    _ ≤ target.card := Finset.card_le_card hSub
    _ ≤ Fintype.card (PaperBand1DirIdx R0) * (n / M_dir + 2) := hCardTarget

/-! ### 3. End-to-End `I_glo` Live-Window Tail with Discharged `hDriftGood`, `hQSlLo`, `hMv`, `hRefMatch`, `hRefCap` -/

/-- Exact monotonicity `concreteQSlHatGen (j + 1) c ≤ concreteQSlHatGen j c`! -/
theorem concreteQSlHatGen_succ_le {n : ℕ} (hn : 0 < n) (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (j : ℕ) (c : PaperRefinedCell R0) :
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
      (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c ≤
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
      (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c := by
  have hQuad := (concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2
    (C0 := C0) (uMax := uMax) (eta1 := eta1) j c).1
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hLowNN : 0 ≤ concreteHLowMax C0 uMax eta1 n j := by unfold concreteHLowMax; positivity
  have hBarNN : 0 ≤ concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c := by
    unfold concreteAlphaDiscDerivBarGen finsetMaxReal
    split_ifs with hNe
    · rcases hNe with ⟨v, hv⟩
      exact le_trans (concreteAlphaDiscDerivGen_nonneg _ _ _ _ hn R0 M_dir RB2 j v)
        (Finset.le_sup' (f := fun v => concreteAlphaDiscDerivGen (gridTreeGet certStageGrid)
          (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v) hv)
    · exact le_rfl
  have hStepNN : 0 ≤
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ) := by
    have := mul_nonneg hBarNN (div_nonneg hLogNN hnPos.le)
    linarith
  unfold concreteQSlHatGen
  apply Real.exp_le_exp.mpr
  linarith

/-- Strict positivity of `concreteQRef` on every nonempty refined cell! -/
lemma concreteQRef_pos_of_card_ne_zero {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (k : ℕ) (c : PaperRefinedCell R0)
    (hNe : (paperRefinedCellPts hn R0 M_dir c).card ≠ 0) :
    0 < concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c := by
  unfold concreteQRef concreteQRefGen concreteQHatGen concreteQSlHatGen
  refine mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe)) (mul_pos ?_ (Real.exp_pos _))
  exact Finset.prod_pos fun d _ => betaTotOf_band1ParamOfLoad_pos _

/-- **END-TO-END `I_glo` LIVE-WINDOW TRACKING TAIL WITH FULLY DISCHARGED `hDriftGood`, `hQSlLo`,
    `hMv`, `hRefMatch`, AND `hRefCap`**:
    Directly composes:
    - `ConcreteGloDischarge.concretePaperSpecFull_liveWindow_globalOpen_tracking_tail_of_dirCap`,
    - `ConcreteStkDischarge.concretePaperSpecFull_oneStep_normDrift_err_le_of_tripleTracking`,
    - `concreteBand3TripleRef_match_and_cap`,
    - `concreteAlphaTotGen_step_le`, `concreteQSlHatGen_ge_exp_neg`, `concreteQSlHatGen_succ_le`,
    - and `card_band1LinesMeeting_cell_le`,
    eliminating ALL drift, `qSl`-lower, Band-1 line-count, and Band-3 reference hypotheses! -/
theorem concretePaperSpecFull_glo_liveWindow_tail_of_tripleTracking
    {n R0 M_dir RB2 : ℕ} (hn : 0 < n) (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDir : (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    (hDeltaLe1 :
      (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) *
        (Real.log (n : ℝ) / (n : ℝ)) ≤ 1)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {ι : Type*} [Fintype ι]
    (cellOf : ι → PaperRefinedCell R0)
    (hCellLive : ∀ r : ι, paperRefinedCellIsLive R0 (cellOf r))
    {B_geom M_t L_ch B_raw qSl_min A_max B3_rate U_open V_max lam R_F E_drift p_site ε_Q ε_T ε_area : ℝ}
    (hBrawPos : 0 < B_raw) (hqSlPos : 0 < qSl_min) (hB30 : 0 ≤ B3_rate) (hU0 : 0 ≤ U_open)
    (hVpos : 0 < V_max) (hLamPos : 0 < lam)
    (hpSite0 : 0 ≤ p_site) (hεQ0 : 0 ≤ ε_Q) (hεQHalf : ε_Q ≤ 1 / 2)
    (hεArea0 : 0 ≤ ε_area) (hεAreaLe : ε_area ≤ ε_T)
    (hAreaAcc : ∀ c₁ ∈ paperRefinedCellFinset R0 M_dir,
      (paperRefinedCellPts hn R0 M_dir c₁).card ≠ 0 →
      0 < polyArea R0 M_dir c₁ ∧
      |polyArea R0 M_dir c₁ * ((n : ℝ) ^ 2) /
          ((paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) - 1| ≤ ε_area)
    (hQSlLo : ∀ (r : ι), ∀ j < Nat.floor (certMass * (n : ℝ)),
      j + 1 ≤ paperRefinedCellExitTick n R0 (cellOf r) →
      qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r))
    (hRatio : R_F * (2 * (V_max + (2 * B_raw / qSl_min) * lam / 3)) ≤ lam ^ 2)
    (hBrawGe :
      let M_v : ℝ := ((Fintype.card (PaperBand1DirIdx R0) * (n / M_dir + 2) : ℕ) : ℝ) *
        (certBand1RateConst / (n : ℝ))
      ∀ r : ι, B_geom +
        ((Fintype.card (PaperBand1DirIdx R0) : ℝ) *
          (maxBand1LineInterCard (R0 := R0) (paperRefinedCellPts hn R0 M_dir (cellOf r)) : ℝ)) +
        (maxBand1LineInterCard (R0 := R0) (paperRefinedCellPts hn R0 M_dir (cellOf r)) : ℝ) *
          (2 * M_v + L_ch) + (2 * M_t + L_ch) ≤ B_raw)
    (hACard : ∀ r : ι, ((paperRefinedCellPts hn R0 M_dir (cellOf r)).card : ℝ) ≤ A_max)
    (hVarBudget :
      let N := Nat.floor (certMass * (n : ℝ))
      let stepRate : ℝ :=
        (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) +
        (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
      (N : ℝ) * (B_raw * U_open * stepRate / qSl_min) ≤ V_max)
    (hEdriftBudget :
      let N := Nat.floor (certMass * (n : ℝ))
      let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
      let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
      let c_cap : ℝ := (45 / 100 : ℝ) * certEpsDir
      let L_rate : ℝ := certMaxStageRate
      let R1 : ℝ := certBand1RateConst / (n : ℝ)
      let H_low : ℝ := 20 * C0 * uMax * eta1 * (Real.log (n : ℝ) / (n : ℝ))
      let P_sub : ℝ := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))
      let Δ_max : ℝ := (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax +
        certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))
      let α_ref : ℝ := (1 + ε_area) * certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))
      let e1 : ℝ := 4 * (L_rate / (n : ℝ)) ^ 2 / c_cap
      let stepB : ℝ := 2 * L_rate / (c_cap * (n : ℝ)) + e1
      (N : ℝ) * (U_open *
          ((3 * ε_T + 2 * ε_Q) * α_ref +
           detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
           Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
        (4 * Δ_max * (D * R1)) * U_open +
        twoPowD * A_max * (D * e1 + (D * stepB) ^ 2)) ≤ E_drift)
    (hGoodState : ∀ (r : ι) (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      j ≤ paperRefinedCellExitTick n R0 (cellOf r) →
      ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      let A := paperRefinedCellPts hn R0 M_dir (cellOf r)
      st.aborted = false ∧
      (∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0) ∧
      (∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
        (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤ B_geom) ∧
      (((st.openSet ∩ A).card : ℝ) *
        ((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) ≤ M_t) ∧
      (((st.openSet ∩ A).card : ℝ) ≤
        U_open * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r)) ∧
      (∀ v ∈ st.openSet ∩ A,
        band2DelProb spec j st v ≤ spec.hLowMax j ∧
        (spec.hLowMax j - band2DelProb spec j st v) + spec.pSub j v ≤ 1 ∧
        band3DelProb spec j st v ≤ B3_rate ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') {v} ≤ p_site) ∧
      (∀ l : PaperBand1LineIdx n R0, (st.lineState l).1 < 2 →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
          spec.targetRate j l ∧
        spec.targetRate j l ≤ 1 ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1) ∧
      (∀ c' ∈ spec.A_cur j,
        |((st.openSet ∩ spec.cellPts c').card : ℝ) -
          concreteQRef hn R0 M_dir RB2 C0 uMax eta1 j c'| ≤
          ε_Q * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 j c') ∧
      (∀ σ : Band1StateSig R0, ∀ c' ∈ spec.A_cur j,
        |band3TripleCount spec st (stateLabeledOpenSet st A σ) (st.openSet ∩ spec.cellPts c') -
          concreteBand3TripleRef hn R0 M_dir RB2 C0 uMax eta1 j (stateLabeledOpenSet st A σ) c'| ≤
          ε_T * concreteBand3TripleRef hn R0 M_dir RB2 C0 uMax eta1 j (stateLabeledOpenSet st A σ) c')) :
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let I := prefixStop rStop
    let p_bad : ℝ := 2 * Real.exp (-L_ch)
    let R_tot : ℝ := certMass * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst
    let bias := (N : ℝ) * (A_max / qSl_min) * p_bad
    let M_max : ℝ := (Fintype.card (Band1StateSig R0) : ℝ) * (lam + bias)
    let B_tot : ℝ := (1 + 2 * R_tot) * M_max + E_drift
    μ.probOf (fun ω => ∃ r : ι, ∃ k : ℕ, ∃ hkN : k ≤ N,
        k ≤ paperRefinedCellExitTick n R0 (cellOf r) ∧ k ≤ I ω ∧
        let c := cellOf r
        let A := paperRefinedCellPts hn R0 M_dir c
        let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
        qSl * B_tot <
          ∑ σ : Band1StateSig R0,
            |((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩) A σ).card : ℝ) -
              concreteStateQRef hn R0 M_dir RB2 C0 uMax eta1 k c σ| ∨
        qSl * B_tot <
          |(((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ A).card : ℝ) -
            concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c|) ≤
      2 * (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
      (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) := by
  intro N spec μ I p_bad R_tot bias M_max B_tot
  let M_v : ℝ := ((Fintype.card (PaperBand1DirIdx R0) * (n / M_dir + 2) : ℕ) : ℝ) *
    (certBand1RateConst / (n : ℝ))
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hεT0 : 0 ≤ ε_T := le_trans hεArea0 hεAreaLe
  refine concretePaperSpecFull_liveWindow_globalOpen_tracking_tail_of_dirCap
    hn3 hM hDiv80k hC0 huMax heta1 hDirCap hMSize hnSize hnDir rStop cellOf hCellLive
    (B_geom := B_geom) (M_v := M_v) (M_t := M_t) (L_ch := L_ch) (B_raw := B_raw)
    (qSl_min := qSl_min) (A_max := A_max) (B3_rate := B3_rate) (U_open := U_open)
    (V_max := V_max) (lam := lam) (R_F := R_F) (E_drift := E_drift)
    hBrawPos hqSlPos hB30 hU0 hVpos hLamPos hRatio hBrawGe hQSlLo hACard ?_ hVarBudget ?_ ?_
  · -- `hMv`: discharged by `card_band1LinesMeeting_cell_le`!
    intro r
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_band1LinesMeeting_cell_le hn hM (cellOf r)))
      (div_nonneg certBand1RateConst_pos.le hnPos.le)
  · -- `hGoodState`: strip the extra `hSite`/`hQTrack`/`hTTrack` clauses
    intro r j hj hjEx ω hjI
    rcases hGoodState r j hj hjEx ω hjI with ⟨hNA, hNE, hG, hMt, hOU, hSiteAll, hSl, _, _⟩
    exact ⟨hNA, hNE, hG, hMt, hOU,
      fun v hv => ⟨(hSiteAll v hv).1, (hSiteAll v hv).2.1, (hSiteAll v hv).2.2.1⟩, hSl⟩
  · -- `hDriftGood`: discharged by summing `concretePaperSpecFull_oneStep_normDrift_err_le_of_tripleTracking`!
    intro r k hkN hkEx ω hkI hProb
    let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    let c_cap : ℝ := (45 / 100 : ℝ) * certEpsDir
    let L_rate : ℝ := certMaxStageRate
    let R1 : ℝ := certBand1RateConst / (n : ℝ)
    let H_low : ℝ := 20 * C0 * uMax * eta1 * (Real.log (n : ℝ) / (n : ℝ))
    let P_sub : ℝ := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))
    let Δ_max : ℝ := (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax +
      certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))
    let α_ref : ℝ := (1 + ε_area) * certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))
    let e1 : ℝ := 4 * (L_rate / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L_rate / (c_cap * (n : ℝ)) + e1
    let stepDrift : ℝ :=
      U_open * ((3 * ε_T + 2 * ε_Q) * α_ref +
        detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
        Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
      (4 * Δ_max * (D * R1)) * U_open +
      twoPowD * A_max * (D * e1 + (D * stepB) ^ 2)
    have hcPos : 0 < c_cap := by dsimp only [c_cap]; positivity
    have hLPos : 0 < L_rate := certMaxStageRate_pos
    have hR1_0 : 0 ≤ R1 := div_nonneg certBand1RateConst_pos.le hnPos.le
    have hLow0 : 0 ≤ H_low := by dsimp only [H_low]; positivity
    have hPSub0 : 0 ≤ P_sub := by dsimp only [P_sub]; unfold certAlphaDiscDerivMax; positivity
    have hα0 : 0 ≤ α_ref := by dsimp only [α_ref]; unfold certAlphaDiscDerivMax; positivity
    have hΔ0 : 0 ≤ Δ_max := by
      dsimp only [Δ_max]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
    have hLip0 : (0 : ℝ) ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
    have hBudNN : 0 ≤ detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD := by
      unfold detSiteDriftErrBudget; positivity
    have hTerm1NN : 0 ≤ (3 * ε_T + 2 * ε_Q) * α_ref +
        detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
        Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := by
      positivity
    have hTerm2NN : 0 ≤ 4 * Δ_max * (D * R1) := by positivity
    have hTerm3NN : 0 ≤ twoPowD * (D * e1 + (D * stepB) ^ 2) := by
      dsimp only [e1, stepB]; positivity
    have hStepNN : 0 ≤ stepDrift := by
      have hA0 : 0 ≤ A_max := le_trans (Nat.cast_nonneg _) (hACard r)
      dsimp only [stepDrift]
      have : 0 ≤ twoPowD * A_max * (D * e1 + (D * stepB) ^ 2) := by
        dsimp only [e1, stepB]; positivity
      positivity
    have hPerStep : ∀ j ∈ Finset.range k,
        (∑ σ : Band1StateSig R0,
          let c := cellOf r
          let A := paperRefinedCellPts hn R0 M_dir c
          let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
          let e : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
            normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω -
            ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
          let M_m : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
            normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω
          |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) -
            (metzlerOp rC (e j) σ - e j σ)|) ≤ stepDrift := by
      intro j hjMem
      have hjk : j < k := Finset.mem_range.mp hjMem
      have hjN : j < N := lt_of_lt_of_le hjk hkN
      have hjEx : j ≤ paperRefinedCellExitTick n R0 (cellOf r) := Nat.lt_succ_iff.mp (lt_of_lt_of_le hjk hkEx)
      have hjI : j < prefixStop rStop ω := lt_of_lt_of_le hjk hkI
      rcases hGoodState r j hjN hjEx ω hjI with
        ⟨hNA, hNE, _, _, hOU, hSiteAll, hSl, hQTr, hTTr⟩
      let c := cellOf r
      let A := paperRefinedCellPts hn R0 M_dir c
      let st := ω ⟨j, Nat.lt_succ_of_le hjN.le⟩
      have hALive : ∀ v ∈ st.openSet ∩ A, v ∈ spec.livePts j := fun v hv =>
        mem_concreteLivePts_of_le_exitTick hn R0 M_dir (hCellLive r) hjEx (Finset.mem_inter.mp hv).2
      have hCapNext : ∀ d : PaperBand1DirIdx R0,
          band1CumLoadStep M_dir n (j + 1) d.1 (c.band1Band d) ≤ 2 - c_cap := fun d => by
        have hSub : band1CumLoadStep M_dir n (j + 1) d.1 (c.band1Band d) ≤
            band1CumLoadStep M_dir n N d.1 (c.band1Band d) := by
          unfold band1CumLoadStep band1CumLoadStepGen
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hjN))
            (fun i _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le)
        exact le_trans hSub (band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize d _)
      have hRateLeL : ∀ d : PaperBand1DirIdx R0,
          band1TildeLambda M_dir (certStageOfStep n j) d.1 (c.band1Band d) ≤ L_rate := fun d =>
        band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n j) d.1 (c.band1Band d)
      have hRateAll : ∀ l : PaperBand1LineIdx n R0, spec.targetRate j l ≤ R1 := fun l =>
        concreteTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hjN.le l
      have hHLowLe : spec.hLowMax j ≤ H_low := by
        change concreteHLowMax C0 uMax eta1 n j ≤ H_low
        exact le_of_eq (by unfold concreteHLowMax; dsimp only [H_low]; ring)
      have hPSubAll : ∀ v ∈ st.openSet ∩ A, spec.pSub j v ≤ P_sub := fun v _ =>
        concretePSub_le_const hn3 R0 M_dir RB2 hjN.le v
      have hΔLe := concreteAlphaTotGen_step_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) hjN.le c
      have hqPos : ∀ c' ∈ spec.A_cur j, 0 < concreteQRef hn R0 M_dir RB2 C0 uMax eta1 j c' := fun c' hc' => by
        apply concreteQRef_pos_of_card_ne_zero hn R0 M_dir RB2 C0 uMax eta1 j c'
        intro h0
        apply hNE c' hc'
        have hEmp : (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c' = ∅ :=
          Finset.card_eq_zero.mp h0
        rw [hEmp, Finset.inter_empty, Finset.card_empty]
      have hTNN : ∀ σ : Band1StateSig R0, ∀ c' ∈ spec.A_cur j,
          0 ≤ concreteBand3TripleRef hn R0 M_dir RB2 C0 uMax eta1 j (stateLabeledOpenSet st A σ) c' :=
        fun σ c' _ => concreteBand3TripleRef_nonneg hn R0 M_dir RB2 C0 uMax eta1 j _ c'
      have hRefAll : ∀ σ : Band1StateSig R0,
          |(∑ c' ∈ spec.A_cur j,
              (spec.pCell j c' / concreteQRef hn R0 M_dir RB2 C0 uMax eta1 j c') *
                concreteBand3TripleRef hn R0 M_dir RB2 C0 uMax eta1 j (stateLabeledOpenSet st A σ) c') -
            (∑ v ∈ stateLabeledOpenSet st A σ,
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))| ≤
            ε_T * α_ref * ((stateLabeledOpenSet st A σ).card : ℝ) ∧
          (∑ c' ∈ spec.A_cur j,
              (spec.pCell j c' / concreteQRef hn R0 M_dir RB2 C0 uMax eta1 j c') *
                concreteBand3TripleRef hn R0 M_dir RB2 C0 uMax eta1 j (stateLabeledOpenSet st A σ) c') ≤
            α_ref * ((stateLabeledOpenSet st A σ).card : ℝ) := fun σ => by
        have hMC := concreteBand3TripleRef_match_and_cap hn3 R0 M_dir RB2 C0 uMax eta1 hjN.le
          (stateLabeledOpenSet st A σ) hεArea0 hAreaAcc
        refine ⟨le_trans hMC.1 ?_, ?_⟩
        · have hα0Le : certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) ≤ α_ref := by
            have hBaseNN : 0 ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) := by
              unfold certAlphaDiscDerivMax; positivity
            have h1Le : (1 : ℝ) ≤ 1 + ε_area := by exact le_add_of_nonneg_right hεArea0
            have hMul := mul_le_mul_of_nonneg_right h1Le hBaseNN
            simpa only [one_mul, α_ref, mul_assoc] using hMul
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hεAreaLe hα0Le (by unfold certAlphaDiscDerivMax; positivity) hεT0)
            (Nat.cast_nonneg _)
        · simpa only [α_ref, mul_assoc] using hMC.2
      have hOne := concretePaperSpecFull_oneStep_normDrift_err_le_of_tripleTracking
        hn hn3 R0 M_dir RB2 C0 uMax eta1 hjN hC0 huMax heta1 c A (Finset.Subset.refl _) ω
        hProb hNA hNE hALive
        (fun v hv => (hSiteAll v hv).1)
        (fun v hv => (hSiteAll v hv).2.1)
        hSl hcPos hLPos hpSite0 hR1_0 hLow0 hB30 hPSub0 hDeltaLe1
        hCapNext hRateLeL
        (fun v hv => (hSiteAll v hv).2.2.2)
        hRateAll hHLowLe
        (fun v hv => (hSiteAll v hv).2.2.1)
        hPSubAll hΔLe
        (concreteQRef hn R0 M_dir RB2 C0 uMax eta1 j)
        (fun σ => concreteBand3TripleRef hn R0 M_dir RB2 C0 uMax eta1 j (stateLabeledOpenSet st A σ))
        hεQ0 hεQHalf hεT0 hα0 hqPos hTNN hQTr hTTr
        (fun σ => (hRefAll σ).1) (fun σ => (hRefAll σ).2)
      -- Bound `|st.openSet ∩ A| / qSl_next ≤ U_open`, `|st.openSet ∩ A| / qSl_cur ≤ U_open`, and `|A| ≤ A_max`!
      let qSl_next := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
      let qSl_cur := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
      have hQNextPos : 0 < qSl_next := Real.exp_pos _
      have hQCurPos : 0 < qSl_cur := Real.exp_pos _
      have hDivNext : ((st.openSet ∩ A).card : ℝ) / qSl_next ≤ U_open :=
        (div_le_iff₀ hQNextPos).mpr hOU
      have hDivCur : ((st.openSet ∩ A).card : ℝ) / qSl_cur ≤ U_open :=
        le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hQNextPos
          (concreteQSlHatGen_succ_le hn hn3 R0 M_dir RB2 hC0 huMax heta1 j c)) hDivNext
      have hA_le : (A.card : ℝ) ≤ A_max := hACard r
      have hB1 := mul_le_mul_of_nonneg_right hDivNext hTerm1NN
      have hB2 := mul_le_mul_of_nonneg_left hDivCur hTerm2NN
      have hB3 : twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) ≤
          twoPowD * A_max * (D * e1 + (D * stepB) ^ 2) := by
        have hEq1 : twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) =
            (A.card : ℝ) * (twoPowD * (D * e1 + (D * stepB) ^ 2)) := by ring
        have hEq2 : twoPowD * A_max * (D * e1 + (D * stepB) ^ 2) =
            A_max * (twoPowD * (D * e1 + (D * stepB) ^ 2)) := by ring
        rw [hEq1, hEq2]
        exact mul_le_mul_of_nonneg_right hA_le hTerm3NN
      exact le_trans hOne (add_le_add (add_le_add hB1 hB2) hB3)
    calc (∑ j ∈ Finset.range k, _)
        ≤ ∑ _j ∈ Finset.range k, stepDrift := Finset.sum_le_sum hPerStep
      _ = (k : ℝ) * stepDrift := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (N : ℝ) * stepDrift := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) hStepNN
      _ ≤ E_drift := hEdriftBudget

end NoThreeInLine.Closure
