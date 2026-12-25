import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloDischarge
import NoThreeInLine.Closure.ConcreteExtPeeling
import NoThreeInLine.Closure.ConcreteExtDischarge
import NoThreeInLine.Closure.ConcreteExtTail

/-!
# Concrete `I_glo` Drift-Discrepancy & `I_ext` Mixed-Vertex Packing Closure (`ConcreteGloExtClosure`)

Discharges the remaining concrete conditional-overlap, discretization, core-rule redundancy, and
mixed placed+open peeling obligations directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`
(ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Deterministic Disjointness of Band-2 Killers from State-1 Band-1 Lines & Step-2 Decomposition**:
   - `band2KillerSet_inter_band1CloseSet_sub_singleton`: proves `band2KillerSet spec st v ∩ spec.linePts l ⊆ {v}`
     for every `l ∈ band1CloseSet spec st v` (because `isLatticeBand2Triple` enforces `R0 < rInfVec`, whereas
     every Band-1 direction has `rInfVec ≤ R0`);
   - `step2DelProb_le_band2_band3_band1`: decomposes `step2DelProb` deterministically into
     `band2DelProb + band3DelProb + ∑_{l ∈ band1CloseSet} realHitProb (linePts l)`.
2. **Complete Deterministic Elimination of ALL Non-Band-3 Terms in `stateLabeledDriftErr` & `hDriftGood` Discharge**:
   - `step3OverlapErr_le_of_bounds` and `pairErr_le_of_bounds`: bound every second-order overlap term
     (using the 09:53 state-0 death-hit restriction `concretePaperSpecFull_pairErr_state0_died_hit_le`
     and `concretePaperSpecFull_pairErr_distinct_hit_le`) deterministically to `O((ln n) / n²)`;
   - `concreteAlphaTotGen_step_sub_left_le`: bounds the exact step-interior `concreteAlphaTotGen`
     quadrature error to `certAlphaDiscStepLip / (2 * n²)` via `left_integral_error`;
   - `concretePaperSpecFull_oneStep_normDrift_err_le` & `concretePaperSpecFull_hDriftGood_of_band3Disc`:
     completely discharges `hDriftGood` of `ConcreteGloDischarge.concretePaperSpecFull_liveWindow_subsetOpen_tracking_tail_of_dirCap`
     and `_globalOpen_tracking_tail_of_dirCap` from ONLY the Band-3 discrepancy
     `|band3DelProb - alphaDiscDeriv * (ln n / n)|`!
3. **Deterministic Redundancy of Core Global Stopping Rules**:
   - `concretePaperSpecFull_core_rules_redundant_of_tracking`: discharges `hTrackImpliesNoEmpty`,
     `hTrackImpliesSlack`, and `hTrackImpliesTarget` in `prefixStop_glo_core_rules_redundant_of_tracking`.
4. **Single-Coin-Faithful Retained Band-3 Bonferroni Exponential & Mixed Placed+Open Theorem 3.9 Packing Tail**:
   - `fullThreeBandKernel_oneStep_survive_le_exp_retained`: combines `fullThreeBandKernel_oneStep_survive_le_retained`
     with 2nd-order Bonferroni on `band3KillerSet` and `1 - x ≤ exp(-x)` (preserving the exact single `pThin` coin!);
   - `fullThreeBandKernel_mixed_packing_tail`: wires `realized_packing_moment_le_sum_tuple_prob`,
     `fullThreeBandKernel_placed_and_open_exp_prob_le` (with full pre-placement survival cancellation),
     and Markov's inequality into a genuine mixed placed+open super-polynomial packing tail directly on
     `markovPathSpace (fullThreeBandKernel spec)`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process NoThreeInLine.Geometry
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Deterministic Disjointness of Band-2 Killers & Band-1 Lines and Step-2 Decomposition -/

lemma paperBand1Dir_rInfVec_le {R0 : ℕ} (d : PaperBand1DirIdx R0) : rInfVec d.1 ≤ R0 := by
  have hdMem : d.1 ∈ paperBand1DirFinset R0 := d.2
  unfold paperBand1DirFinset at hdMem
  have hCond := (Finset.mem_filter.mp hdMem).2
  unfold rInfVec
  rcases hCond with ⟨hR0, h1 | h2⟩ | ⟨_, _, hLe⟩
  · rw [h1]; simp [hR0]
  · rw [h2]; simp [hR0]
  · exact hLe.1

lemma paperBand1Dir_isPrimitiveVec {R0 : ℕ} (d : PaperBand1DirIdx R0) : IsPrimitiveVec d.1 := by
  have hdMem : d.1 ∈ paperBand1DirFinset R0 := d.2
  unfold paperBand1DirFinset at hdMem
  have hCond := (Finset.mem_filter.mp hdMem).2
  rcases hCond with ⟨_, h1 | h2⟩ | ⟨hPrim, _, _⟩
  · rw [h1]; unfold IsPrimitiveVec; decide
  · rw [h2]; unfold IsPrimitiveVec; decide
  · exact hPrim

lemma rInfVec_eq_of_isPrimitiveVec_det2_zero {d u : ℤ × ℤ}
    (hd : IsPrimitiveVec d) (hu : IsPrimitiveVec u) (hDet : det2 d u = 0) :
    rInfVec u = rInfVec d := by
  have hEqZ : d.1 * u.2 = d.2 * u.1 := by
    unfold det2 at hDet; linarith
  have hEqN : d.1.natAbs * u.2.natAbs = d.2.natAbs * u.1.natAbs := by
    have := congrArg Int.natAbs hEqZ
    simpa only [Int.natAbs_mul] using this
  have hCopD : Nat.Coprime d.1.natAbs d.2.natAbs := hd
  have hCopU : Nat.Coprime u.1.natAbs u.2.natAbs := hu
  have hd1_dvd : d.1.natAbs ∣ u.1.natAbs := by
    have hDvd : d.1.natAbs ∣ d.2.natAbs * u.1.natAbs := ⟨u.2.natAbs, hEqN.symm⟩
    exact hCopD.dvd_of_dvd_mul_left hDvd
  have hu1_dvd : u.1.natAbs ∣ d.1.natAbs := by
    have hDvd : u.1.natAbs ∣ u.2.natAbs * d.1.natAbs := ⟨d.2.natAbs, by linarith⟩
    exact hCopU.dvd_of_dvd_mul_left hDvd
  have hd2_dvd : d.2.natAbs ∣ u.2.natAbs := by
    have hDvd : d.2.natAbs ∣ d.1.natAbs * u.2.natAbs := ⟨u.1.natAbs, hEqN⟩
    exact hCopD.symm.dvd_of_dvd_mul_left hDvd
  have hu2_dvd : u.2.natAbs ∣ d.2.natAbs := by
    have hDvd : u.2.natAbs ∣ u.1.natAbs * d.2.natAbs := ⟨d.1.natAbs, by linarith⟩
    exact hCopU.symm.dvd_of_dvd_mul_left hDvd
  have h1 : u.1.natAbs = d.1.natAbs := Nat.dvd_antisymm hu1_dvd hd1_dvd
  have h2 : u.2.natAbs = d.2.natAbs := Nat.dvd_antisymm hu2_dvd hd2_dvd
  unfold rInfVec
  rw [h1, h2]

lemma paperBand1Line_dir_mem {n R0 : ℕ} (l : PaperBand1LineIdx n R0) :
    l.dir ∈ paperBand1DirFinset R0 :=
  (Finset.mem_product.mp l.2).1

/-- **Deterministic Disjointness of Band-2 Killers from State-1 Band-1 Lines**:
    On `concretePaperSpecFull`, for EVERY state `st`, EVERY site `v`, and EVERY Band-1 line
    `l ∈ band1CloseSet spec st v`, any `w ∈ band2KillerSet spec st v ∩ spec.linePts l` must equal `v`! -/
theorem band2KillerSet_inter_band1CloseSet_sub_singleton
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (v : Fin n × Fin n)
    {l : PaperBand1LineIdx n R0} (hl : l ∈ band1CloseSet (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st v) :
    band2KillerSet (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st v ∩
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).linePts l ⊆ {v} := by
  intro w hw
  rw [Finset.mem_singleton]
  by_contra hwNe
  have hwB2 := (Finset.mem_inter.mp hw).1
  have hwL := (Finset.mem_inter.mp hw).2
  have hvL : v ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).linePts l :=
    (Finset.mem_filter.mp hl).2.2
  rcases (Finset.mem_filter.mp hwB2).2 with ⟨p, _, hTrip⟩
  have hLat : isLatticeBand2Triple R0 RB2 p w v := hTrip
  rcases hLat with ⟨hpw, _, _, hCol, hR0Lt, _⟩
  let d : PaperBand1DirIdx R0 := ⟨l.dir, paperBand1Line_dir_mem l⟩
  have hdPrim : IsPrimitiveVec d.1 := paperBand1Dir_isPrimitiveVec d
  have hdR0 : rInfVec d.1 ≤ R0 := paperBand1Dir_rInfVec_le d
  have hvpEq : d.1.1 * (v.2 : ℤ) - d.1.2 * (v.1 : ℤ) = l.toLatticeIntercept := (Finset.mem_filter.mp hvL).2
  have hwpEq : d.1.1 * (w.2 : ℤ) - d.1.2 * (w.1 : ℤ) = l.toLatticeIntercept := (Finset.mem_filter.mp hwL).2
  have hDetDWV : det2 d.1 ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) = 0 := by
    unfold det2; dsimp only; linarith
  set wp : ℤ × ℤ := ((w.1 : ℤ) - (p.1 : ℤ), (w.2 : ℤ) - (p.2 : ℤ))
  have hwpNe0 : wp ≠ (0, 0) := by
    intro h0
    apply hpw
    have h1 : (w.1 : ℤ) - (p.1 : ℤ) = 0 := congrArg Prod.fst h0
    have h2 : (w.2 : ℤ) - (p.2 : ℤ) = 0 := congrArg Prod.snd h0
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  set u : ℤ × ℤ := primVec wp
  have huPrim : IsPrimitiveVec u := isPrimitiveVec_primVec hwpNe0
  have hColEq : ((w.1 : ℤ) - (p.1 : ℤ)) * ((v.2 : ℤ) - (p.2 : ℤ)) =
      ((w.2 : ℤ) - (p.2 : ℤ)) * ((v.1 : ℤ) - (p.1 : ℤ)) := hCol
  have hDetWPWV : det2 wp ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) = 0 := by
    unfold det2; dsimp only [wp]; linarith
  have hMulU := mul_primVec_eq wp
  have hgPos : (0 : ℤ) < (gcdVec wp : ℤ) := Int.natCast_pos.mpr (gcdVec_pos_of_ne_zero hwpNe0)
  have hDetUWV : det2 u ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) = 0 := by
    have hScale : (gcdVec wp : ℤ) * det2 u ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) = 0 := by
      rw [← det2_smul_left, hMulU]; exact hDetWPWV
    rcases mul_eq_zero.mp hScale with hg0 | hu0
    · exact absurd hg0 hgPos.ne'
    · exact hu0
  have hMul1 : ((w.1 : ℤ) - (v.1 : ℤ)) * det2 d.1 u = 0 := by
    have hId : ((w.1 : ℤ) - (v.1 : ℤ)) * det2 d.1 u =
        u.1 * det2 d.1 ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) -
        d.1.1 * det2 u ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) := by
      unfold det2; ring
    rw [hId, hDetDWV, hDetUWV]; ring
  have hMul2 : ((w.2 : ℤ) - (v.2 : ℤ)) * det2 d.1 u = 0 := by
    have hId : ((w.2 : ℤ) - (v.2 : ℤ)) * det2 d.1 u =
        u.2 * det2 d.1 ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) -
        d.1.2 * det2 u ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) := by
      unfold det2; ring
    rw [hId, hDetDWV, hDetUWV]; ring
  have hDetDU : det2 d.1 u = 0 := by
    by_cases hx : (w.1 : ℤ) - (v.1 : ℤ) = 0
    · by_cases hy : (w.2 : ℤ) - (v.2 : ℤ) = 0
      · exfalso; apply hwNe
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · rcases mul_eq_zero.mp hMul2 with h0 | h0
        · exact absurd h0 hy
        · exact h0
    · rcases mul_eq_zero.mp hMul1 with h0 | h0
      · exact absurd h0 hx
      · exact h0
  have hRInfEq : rInfVec u = rInfVec d.1 := rInfVec_eq_of_isPrimitiveVec_det2_zero hdPrim huPrim hDetDU
  omega

/-- Monotonicity of `realHitProb` under subset inclusion. -/
lemma realHitProb_mono {n : ℕ} {C : Type*} (A : Finset C) (pCell : C → ℝ)
    (hp0 : ∀ c ∈ A, 0 ≤ pCell c) (V : C → Finset (Fin n × Fin n))
    {S T : Finset (Fin n × Fin n)} (hST : S ⊆ T) :
    realHitProb A pCell V S ≤ realHitProb A pCell V T := by
  unfold realHitProb
  refine Finset.sum_le_sum fun c hc => ?_
  split_ifs
  · exact le_rfl
  · refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (hp0 c hc)
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right hST)

/-- Finite union subadditivity of `realHitProb`. -/
lemma realHitProb_union_le {n : ℕ} {C : Type*} (A : Finset C) (pCell : C → ℝ)
    (hp0 : ∀ c ∈ A, 0 ≤ pCell c) (V : C → Finset (Fin n × Fin n))
    (S T : Finset (Fin n × Fin n)) :
    realHitProb A pCell V (S ∪ T) ≤ realHitProb A pCell V S + realHitProb A pCell V T := by
  unfold realHitProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c hc => ?_
  split_ifs
  · linarith
  · rw [← mul_add, ← add_div]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (hp0 c hc)
    have hCard : ((S ∪ T) ∩ V c).card ≤ (S ∩ V c).card + (T ∩ V c).card := by
      rw [Finset.union_inter_distrib_right]
      exact Finset.card_union_le _ _
    exact_mod_cast hCard

/-- BiUnion subadditivity of `realHitProb`. -/
lemma realHitProb_biUnion_le {n : ℕ} {C ι : Type*} [DecidableEq ι]
    (A : Finset C) (pCell : C → ℝ) (hp0 : ∀ c ∈ A, 0 ≤ pCell c)
    (V : C → Finset (Fin n × Fin n)) (I : Finset ι) (f : ι → Finset (Fin n × Fin n)) :
    realHitProb A pCell V (I.biUnion f) ≤ ∑ i ∈ I, realHitProb A pCell V (f i) := by
  induction I using Finset.induction_on with
  | empty => unfold realHitProb; simp
  | @insert x s hx ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hx]
    exact le_trans (realHitProb_union_le A pCell hp0 V (f x) (s.biUnion f)) (add_le_add le_rfl ih)

/-- Helper: `realHitProb` depends only on `S ∩ openSet` when `V c = openSet ∩ cellPts c`. -/
lemma realHitProb_inter_openSet {n : ℕ} {C : Type*} (A : Finset C) (pCell : C → ℝ)
    (openSet : Finset (Fin n × Fin n)) (cellPts : C → Finset (Fin n × Fin n))
    (S : Finset (Fin n × Fin n)) :
    realHitProb A pCell (fun c => openSet ∩ cellPts c) (S ∩ openSet) =
      realHitProb A pCell (fun c => openSet ∩ cellPts c) S := by
  unfold realHitProb
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rfl
  · congr 2
    apply congrArg (fun T : Finset (Fin n × Fin n) => (T.card : ℝ))
    ext w; simp only [Finset.mem_inter]; tauto

/-- Exact deterministic decomposition of `step2DelProb` into `band2DelProb + band3DelProb + ∑_{band1CloseSet} realHitProb`! -/
theorem step2DelProb_le_band2_band3_band1 {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx) (v : Fin n × Fin n) :
    step2DelProb spec k st v ≤
      band2DelProb spec k st v + band3DelProb spec k st v +
      ∑ l ∈ band1CloseSet spec st v,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) := by
  have hSub : step2KillerSet spec st v ∩ st.openSet ⊆
      (band2KillerSet spec st v ∪ band3KillerSet spec st v) ∪
      (band1CloseSet spec st v).biUnion spec.linePts := by
    intro w hw
    have hwK := (Finset.mem_inter.mp hw).1
    have hwOpen := (Finset.mem_inter.mp hw).2
    rcases Finset.mem_union.mp hwK with hwGeo | hwB1
    · have hvGeo : v ∈ geometricBlocked st.placed w := by
        have hG := (Finset.mem_filter.mp hwGeo).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
        rcases hG with rfl | ⟨p, hp, hCol⟩
        · exact Or.inl rfl
        · right; refine ⟨p, hp, ?_⟩
          unfold Collinear at hCol ⊢
          linarith
      by_cases hB2 : w ∈ band2KillerSet spec st v
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hB2)
      · by_cases hB1 : ∃ l ∈ band1CloseSet spec st v, w ∈ spec.linePts l
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr hB1)
        · push Not at hB1
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hwOpen, hvGeo, hB2, hB1⟩))
    · exact Finset.mem_union_right _ hwB1
  unfold step2DelProb band2DelProb band3DelProb
  rw [← realHitProb_inter_openSet (spec.A_cur k) (spec.pCell k) st.openSet spec.cellPts]
  have hM := realHitProb_mono (spec.A_cur k) (spec.pCell k) (spec.hp0 k)
    (fun c => st.openSet ∩ spec.cellPts c) hSub
  have hU1 := realHitProb_union_le (spec.A_cur k) (spec.pCell k) (spec.hp0 k)
    (fun c => st.openSet ∩ spec.cellPts c)
    (band2KillerSet spec st v ∪ band3KillerSet spec st v)
    ((band1CloseSet spec st v).biUnion spec.linePts)
  have hU2 := realHitProb_union_le (spec.A_cur k) (spec.pCell k) (spec.hp0 k)
    (fun c => st.openSet ∩ spec.cellPts c)
    (band2KillerSet spec st v) (band3KillerSet spec st v)
  have hBi := realHitProb_biUnion_le (spec.A_cur k) (spec.pCell k) (spec.hp0 k)
    (fun c => st.openSet ∩ spec.cellPts c) (band1CloseSet spec st v) spec.linePts
  unfold band2KillerSet at hM hU1 hU2
  linarith

/-- On `concretePaperSpecFull`, every site `v` lies on at most `D = |PaperBand1DirIdx R0|` state-1 Band-1 lines! -/
theorem band1CloseSet_card_le {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (v : Fin n × Fin n) :
    (band1CloseSet (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st v).card ≤
      Fintype.card (PaperBand1DirIdx R0) := by
  have hInj : Set.InjOn (fun l : PaperBand1LineIdx n R0 => (⟨l.dir, paperBand1Line_dir_mem l⟩ : PaperBand1DirIdx R0))
      (band1CloseSet (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st v : Set (PaperBand1LineIdx n R0)) := by
    intro l₁ hl₁ l₂ hl₂ hDir
    have hv1 : v ∈ latticeLinePts l₁.dir l₁.toLatticeIntercept := (Finset.mem_filter.mp hl₁).2.2
    have hv2 : v ∈ latticeLinePts l₂.dir l₂.toLatticeIntercept := (Finset.mem_filter.mp hl₂).2.2
    have hdEq : l₁.dir = l₂.dir := congrArg Subtype.val hDir
    have hLat1 : l₁.dir.1 * (v.2 : ℤ) - l₁.dir.2 * (v.1 : ℤ) = l₁.toLatticeIntercept :=
      (Finset.mem_filter.mp hv1).2
    have hLat2 : l₂.dir.1 * (v.2 : ℤ) - l₂.dir.2 * (v.1 : ℤ) = l₂.toLatticeIntercept :=
      (Finset.mem_filter.mp hv2).2
    have hLatEq : l₁.toLatticeIntercept = l₂.toLatticeIntercept := by
      rw [← hLat1, ← hLat2, hdEq]
    have hIntEq : l₁.paperIntercept = l₂.paperIntercept := by
      unfold PaperBand1LineIdx.toLatticeIntercept at hLatEq
      rw [hdEq] at hLatEq
      split_ifs at hLatEq <;> linarith
    exact Subtype.ext (Prod.ext hdEq hIntEq)
  calc (band1CloseSet (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st v).card
      ≤ (Finset.univ : Finset (PaperBand1DirIdx R0)).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hInj
    _ = Fintype.card (PaperBand1DirIdx R0) := Finset.card_univ

/-! ### 2. Complete Deterministic Elimination of Non-Band-3 Terms in `stateLabeledDriftErr` & `hDriftGood` -/

/-- Polymorphic `O((ln n) / n²)` per-site bound on `step3OverlapErr` over any `ThreeBandSpec`
    (compiles instantaneously without unfolding `concretePaperSpecFull`!). -/
theorem step3OverlapErr_le_of_bounds_gen
    {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx) (v : Fin n × Fin n)
    {D p_site R1 H_low B3_rate : ℝ}
    (hpSite0 : 0 ≤ p_site) (hR1_0 : 0 ≤ R1) (hLow0 : 0 ≤ H_low) (hB3_0 : 0 ≤ B3_rate)
    (hCardLe : ((band1CloseSet spec st v).card : ℝ) ≤ D)
    (hB2Inter : ∀ l ∈ band1CloseSet spec st v, band2KillerSet spec st v ∩ spec.linePts l ⊆ {v})
    (hB1Inter : ∀ l₁ ∈ band1CloseSet spec st v, ∀ l₂ ∈ band1CloseSet spec st v, l₂ ≠ l₁ →
      spec.linePts l₁ ∩ spec.linePts l₂ ⊆ {v})
    (hSite : realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) {v} ≤ p_site)
    (hRate0 : ∀ l : L_idx, 0 ≤ spec.targetRate k l)
    (hRate : ∀ l : L_idx, spec.targetRate k l ≤ R1)
    (hB2 : band2DelProb spec k st v ≤ H_low)
    (hB3 : band3DelProb spec k st v ≤ B3_rate) :
    step3OverlapErr spec k st v ≤
      D * p_site + (H_low + B3_rate) * (D * R1) + D * D * (p_site + 3 * R1 ^ 2) := by
  have hT1 : (∑ l ∈ band1CloseSet spec st v,
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
        (band2KillerSet spec st v ∩ spec.linePts l)) ≤ D * p_site := by
    calc _ ≤ ∑ _l ∈ band1CloseSet spec st v, p_site :=
          Finset.sum_le_sum fun l hl => le_trans
            (realHitProb_mono (spec.A_cur k) (spec.pCell k) (spec.hp0 k) _ (hB2Inter l hl)) hSite
      _ = ((band1CloseSet spec st v).card : ℝ) * p_site := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D * p_site := mul_le_mul_of_nonneg_right hCardLe hpSite0
  have hSumR1 : (∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) ≤ D * R1 := by
    calc _ ≤ ∑ _l ∈ band1CloseSet spec st v, R1 := Finset.sum_le_sum fun l _ => hRate l
      _ = ((band1CloseSet spec st v).card : ℝ) * R1 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D * R1 := mul_le_mul_of_nonneg_right hCardLe hR1_0
  have hSumR1_0 : 0 ≤ ∑ l ∈ band1CloseSet spec st v, spec.targetRate k l :=
    Finset.sum_nonneg fun l _ => hRate0 l
  have hB23_0 : 0 ≤ band2DelProb spec k st v + band3DelProb spec k st v := by
    unfold band2DelProb band3DelProb
    have h1 := (realHitProb_bounds (spec.A_cur k) (spec.pCell k)
      (fun c => st.openSet ∩ spec.cellPts c) (st.openSet.filter fun w => ∃ p ∈ st.placed, spec.isBand2Triple p w v)
      (spec.hp0 k) (spec.hpSum k).le).1
    have h2 := (realHitProb_bounds (spec.A_cur k) (spec.pCell k)
      (fun c => st.openSet ∩ spec.cellPts c) (band3KillerSet spec st v) (spec.hp0 k) (spec.hpSum k).le).1
    linarith
  have hT2 : (band2DelProb spec k st v + band3DelProb spec k st v) *
      (∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) ≤ (H_low + B3_rate) * (D * R1) :=
    mul_le_mul (add_le_add hB2 hB3) hSumR1 hSumR1_0 (by linarith)
  have hT3 : (∑ l₁ ∈ band1CloseSet spec st v, ∑ l₂ ∈ (band1CloseSet spec st v).erase l₁,
      (realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
         (spec.linePts l₁ ∩ spec.linePts l₂) +
       3 * (spec.targetRate k l₁ * spec.targetRate k l₂))) ≤ D * D * (p_site + 3 * R1 ^ 2) := by
    have hEach : ∀ l₁ ∈ band1CloseSet spec st v, ∀ l₂ ∈ (band1CloseSet spec st v).erase l₁,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
          (spec.linePts l₁ ∩ spec.linePts l₂) + 3 * (spec.targetRate k l₁ * spec.targetRate k l₂) ≤
        p_site + 3 * R1 ^ 2 := by
      intro l₁ hl₁ l₂ hl₂
      have hHit := le_trans (realHitProb_mono (spec.A_cur k) (spec.pCell k) (spec.hp0 k) _
        (hB1Inter l₁ hl₁ l₂ (Finset.mem_of_mem_erase hl₂) (Finset.ne_of_mem_erase hl₂))) hSite
      have hProd : spec.targetRate k l₁ * spec.targetRate k l₂ ≤ R1 ^ 2 := by
        rw [sq]; exact mul_le_mul (hRate l₁) (hRate l₂) (hRate0 l₂) hR1_0
      linarith
    calc _ ≤ ∑ l₁ ∈ band1CloseSet spec st v, ∑ _l₂ ∈ (band1CloseSet spec st v).erase l₁,
              (p_site + 3 * R1 ^ 2) :=
            Finset.sum_le_sum fun l₁ hl₁ => Finset.sum_le_sum fun l₂ hl₂ => hEach l₁ hl₁ l₂ hl₂
      _ ≤ ∑ _l₁ ∈ band1CloseSet spec st v, ∑ _l₂ ∈ band1CloseSet spec st v, (p_site + 3 * R1 ^ 2) :=
            Finset.sum_le_sum fun l₁ _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun _ _ _ => by positivity)
      _ = ((band1CloseSet spec st v).card : ℝ) * ((band1CloseSet spec st v).card : ℝ) *
            (p_site + 3 * R1 ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ D * D * (p_site + 3 * R1 ^ 2) := by
            have hD0 : 0 ≤ D := le_trans (Nat.cast_nonneg _) hCardLe
            have hCardSq : ((band1CloseSet spec st v).card : ℝ) * ((band1CloseSet spec st v).card : ℝ) ≤ D * D :=
              mul_le_mul hCardLe hCardLe (Nat.cast_nonneg _) hD0
            exact mul_le_mul_of_nonneg_right hCardSq (by positivity)
  unfold step3OverlapErr
  exact add_le_add (add_le_add hT1 hT2) hT3

/-- Explicit deterministic `O((ln n) / n²)` per-site bound on `step3OverlapErr` on `concretePaperSpecFull`! -/
theorem step3OverlapErr_le_of_bounds
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0)) (v : Fin n × Fin n)
    {p_site R1 H_low B3_rate : ℝ} (hpSite0 : 0 ≤ p_site) (hR1_0 : 0 ≤ R1)
    (hLow0 : 0 ≤ H_low) (hB3_0 : 0 ≤ B3_rate)
    (hSite : realHitProb ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k)
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell k)
        (fun c => st.openSet ∩ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c) {v} ≤ p_site)
    (hRate : ∀ l : PaperBand1LineIdx n R0,
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1)
    (hB2 : band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k st v ≤ H_low)
    (hB3 : band3DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k st v ≤ B3_rate) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    step3OverlapErr spec k st v ≤
      D * p_site + (H_low + B3_rate) * (D * R1) + D * D * (p_site + 3 * R1 ^ 2) := by
  refine step3OverlapErr_le_of_bounds_gen (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k st v
    hpSite0 hR1_0 hLow0 hB3_0
    (Nat.cast_le.mpr (band1CloseSet_card_le hn R0 M_dir RB2 C0 uMax eta1 st v))
    (fun l hl => band2KillerSet_inter_band1CloseSet_sub_singleton hn R0 M_dir RB2 C0 uMax eta1 st v hl)
    ?_ hSite (fun l => (concreteTargetRateGen_pos _ _ _ hn k l).le) hRate hB2 hB3
  intro l₁ hl₁ l₂ hl₂Mem hlNe
  let d₁ : PaperBand1DirIdx R0 := ⟨l₁.dir, paperBand1Line_dir_mem l₁⟩
  let d₂ : PaperBand1DirIdx R0 := ⟨l₂.dir, paperBand1Line_dir_mem l₂⟩
  have hv1 : v ∈ latticeLinePts l₁.dir l₁.toLatticeIntercept := (Finset.mem_filter.mp hl₁).2.2
  have hv2 : v ∈ latticeLinePts l₂.dir l₂.toLatticeIntercept := (Finset.mem_filter.mp hl₂Mem).2.2
  have hdNe : d₁ ≠ d₂ := by
    intro hdEq
    apply hlNe
    have hdVal : l₁.dir = l₂.dir := congrArg Subtype.val hdEq
    have hLat1 : l₁.dir.1 * (v.2 : ℤ) - l₁.dir.2 * (v.1 : ℤ) = l₁.toLatticeIntercept :=
      (Finset.mem_filter.mp hv1).2
    have hLat2 : l₂.dir.1 * (v.2 : ℤ) - l₂.dir.2 * (v.1 : ℤ) = l₂.toLatticeIntercept :=
      (Finset.mem_filter.mp hv2).2
    have hLatEq : l₂.toLatticeIntercept = l₁.toLatticeIntercept := by rw [← hLat1, ← hLat2, hdVal]
    have hIntEq : l₂.paperIntercept = l₁.paperIntercept := by
      unfold PaperBand1LineIdx.toLatticeIntercept at hLatEq
      rw [hdVal] at hLatEq
      split_ifs at hLatEq <;> linarith
    exact Subtype.ext (Prod.ext hdVal.symm hIntEq)
  have hL1Eq : l₁ = band1LineOfPtDir d₁ v := by
    have hv1' := mem_latticeLinePts_band1LineOfPtDir d₁ v
    have hLat1 : l₁.dir.1 * (v.2 : ℤ) - l₁.dir.2 * (v.1 : ℤ) = l₁.toLatticeIntercept :=
      (Finset.mem_filter.mp hv1).2
    have hLat1' : (band1LineOfPtDir d₁ v).dir.1 * (v.2 : ℤ) - (band1LineOfPtDir d₁ v).dir.2 * (v.1 : ℤ) =
        (band1LineOfPtDir d₁ v).toLatticeIntercept := (Finset.mem_filter.mp hv1').2
    have hd1Eq : (band1LineOfPtDir d₁ v).dir = l₁.dir := rfl
    have hLatEq : l₁.toLatticeIntercept = (band1LineOfPtDir d₁ v).toLatticeIntercept := by
      rw [← hLat1, ← hLat1', hd1Eq]
    have hIntEq : l₁.paperIntercept = (band1LineOfPtDir d₁ v).paperIntercept := by
      unfold PaperBand1LineIdx.toLatticeIntercept at hLatEq
      rw [hd1Eq] at hLatEq
      split_ifs at hLatEq <;> linarith
    exact Subtype.ext (Prod.ext hd1Eq.symm hIntEq)
  have hL2Eq : l₂ = band1LineOfPtDir d₂ v := by
    have hv2' := mem_latticeLinePts_band1LineOfPtDir d₂ v
    have hLat2 : l₂.dir.1 * (v.2 : ℤ) - l₂.dir.2 * (v.1 : ℤ) = l₂.toLatticeIntercept :=
      (Finset.mem_filter.mp hv2).2
    have hLat2' : (band1LineOfPtDir d₂ v).dir.1 * (v.2 : ℤ) - (band1LineOfPtDir d₂ v).dir.2 * (v.1 : ℤ) =
        (band1LineOfPtDir d₂ v).toLatticeIntercept := (Finset.mem_filter.mp hv2').2
    have hd2Eq : (band1LineOfPtDir d₂ v).dir = l₂.dir := rfl
    have hLatEq : l₂.toLatticeIntercept = (band1LineOfPtDir d₂ v).toLatticeIntercept := by
      rw [← hLat2, ← hLat2', hd2Eq]
    have hIntEq : l₂.paperIntercept = (band1LineOfPtDir d₂ v).paperIntercept := by
      unfold PaperBand1LineIdx.toLatticeIntercept at hLatEq
      rw [hd2Eq] at hLatEq
      split_ifs at hLatEq <;> linarith
    exact Subtype.ext (Prod.ext hd2Eq.symm hIntEq)
  intro w hw
  rw [Finset.mem_singleton]
  have h1 : w ∈ latticeLinePts (band1LineOfPtDir d₁ v).dir (band1LineOfPtDir d₁ v).toLatticeIntercept := by
    rw [← hL1Eq]; exact (Finset.mem_inter.mp hw).1
  have h2 : w ∈ latticeLinePts (band1LineOfPtDir d₂ v).dir (band1LineOfPtDir d₂ v).toLatticeIntercept := by
    rw [← hL2Eq]; exact (Finset.mem_inter.mp hw).2
  exact band1Line_inter_band1Line_sub_singleton hdNe v w h1 h2

/-- **Explicit Deterministic `O((ln n) / n²)` Bound on `pairErr` (09:53 State-0 Restriction Discharged!)**:
    Combines `concretePaperSpecFull_pairErr_state0_died_hit_le`, `concretePaperSpecFull_pairErr_distinct_hit_le`,
    and `step2DelProb_le_band2_band3_band1` directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`! -/
theorem concretePaperSpecFull_pairErr_le_of_bounds
    {n N k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) (hk : k < N)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hFiber : (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).fiberProb
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c).card ≠ 0)
    (hInv : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
      (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩))
    {v : Fin n × Fin n} (hv : v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) < 1)
    {p_site R1 H_low B3_rate P_sub : ℝ}
    (hpSite0 : 0 ≤ p_site) (hR1_0 : 0 ≤ R1) (hLow0 : 0 ≤ H_low) (hB3_0 : 0 ≤ B3_rate) (hPSub0 : 0 ≤ P_sub)
    (hSite : realHitProb ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k)
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell k)
        (fun c => (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c) {v} ≤ p_site)
    (hRate : ∀ l : PaperBand1LineIdx n R0,
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1)
    (hHLow : 0 ≤ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k ∧
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k ≤ H_low)
    (hB2 : band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
        (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v ≤ H_low)
    (hB3 : band3DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
        (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v ≤ B3_rate)
    (hPSub : (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub k v ≤ P_sub) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let died := fun ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0) =>
      v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet
    let hit := fun (d : PaperBand1DirIdx R0) (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) =>
      (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState (band1LineOfPtDir d v) =
        bumpLineState (st.lineState (band1LineOfPtDir d v))
    (∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
        μ.condExp ℱ k (fun ω' => if died ω' ∧ hit d ω' then (1 : ℝ) else 0) ω) +
    (∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
        μ.condExp ℱ k (fun ω' => if hit d₁ ω' ∧ hit d₂ ω' then (1 : ℝ) else 0) ω) ≤
      D * (p_site + (3 * H_low + B3_rate + 3 * D * R1 + 2 * P_sub) * R1) +
      D * D * (p_site + 3 * R1 ^ 2) := by
  intro spec μ ℱ st D died hit
  have hCardLe : ((band1CloseSet spec st v).card : ℝ) ≤ D :=
    Nat.cast_le.mpr (band1CloseSet_card_le hn R0 M_dir RB2 C0 uMax eta1 st v)
  have hStep2Le : step2DelProb spec k st v ≤ H_low + B3_rate + D * R1 := by
    have hDecomp := step2DelProb_le_band2_band3_band1 spec k st v
    have hB1Sum : (∑ l ∈ band1CloseSet spec st v,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l)) ≤
        D * R1 := by
      calc _ ≤ ∑ l ∈ band1CloseSet spec st v, R1 := by
              refine Finset.sum_le_sum fun l hl => ?_
              have hSt1 : st.lineState l = 1 := (Finset.mem_filter.mp hl).2.1
              have hLt2 : (st.lineState l).1 < 2 := by rw [hSt1]; decide
              exact le_trans (hSlackAll l hLt2).1 (hRate l)
        _ = ((band1CloseSet spec st v).card : ℝ) * R1 := by simp
        _ ≤ D * R1 := mul_le_mul_of_nonneg_right hCardLe hR1_0
    linarith
  have hVirtSumLe : (∑ l' ∈ band1CloseSet spec st v, pVirtOfState spec k st l') ≤ D * R1 := by
    calc _ ≤ ∑ l' ∈ band1CloseSet spec st v, R1 :=
          Finset.sum_le_sum fun l' _ => le_trans
            (pVirtOfState_le_target spec k st l' (concreteTargetRateGen_pos _ _ _ hn k l').le) (hRate l')
      _ = ((band1CloseSet spec st v).card : ℝ) * R1 := by simp
      _ ≤ D * R1 := mul_le_mul_of_nonneg_right hCardLe hR1_0
  have hThinLe : pThinOfState spec k st v ≤ H_low + P_sub :=
    le_trans (pThinOfState_le_cap spec k st v hHLow.1
      (concretePSubGen_nonneg _ _ _ _ hn R0 M_dir RB2 k v)) (add_le_add hHLow.2 hPSub)
  have hPart1 :
      (∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
        μ.condExp ℱ k (fun ω' => if died ω' ∧ hit d ω' then (1 : ℝ) else 0) ω) ≤
      D * (p_site + (3 * H_low + B3_rate + 3 * D * R1 + 2 * P_sub) * R1) := by
    have hTerm : ∀ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
        μ.condExp ℱ k (fun ω' => if died ω' ∧ hit d ω' then (1 : ℝ) else 0) ω ≤
        p_site + (3 * H_low + B3_rate + 3 * D * R1 + 2 * P_sub) * R1 := by
      intro d hd
      have hSig0 : siteStateSig st v d = false := (Finset.mem_filter.mp hd).2
      have hLt2 : (st.lineState (band1LineOfPtDir d v)).1 < 2 := by
        have hNe2 : st.lineState (band1LineOfPtDir d v) ≠ 2 := fun h2 =>
          Finset.disjoint_left.mp (hInv.1 _ h2) hv (mem_latticeLinePts_band1LineOfPtDir d v)
        have hLt3 := (st.lineState (band1LineOfPtDir d v)).2
        have hV2 : (st.lineState (band1LineOfPtDir d v)).1 ≠ 2 := fun h => hNe2 (Fin.ext h)
        omega
      have hB := concretePaperSpecFull_pairErr_state0_died_hit_le hn R0 M_dir RB2 C0 uMax eta1 hk ω
        hFiber hNotAb hNonempty hInv hv d hSig0 (hSlackAll _ hLt2)
      have hCoefNN : 0 ≤ step2DelProb spec k st v +
          2 * (∑ l' ∈ band1CloseSet spec st v, pVirtOfState spec k st l') +
          2 * pThinOfState spec k st v := by
        have h1 : 0 ≤ step2DelProb spec k st v :=
          (realHitProb_bounds (spec.A_cur k) (spec.pCell k)
            (fun c => st.openSet ∩ spec.cellPts c) (step2KillerSet spec st v) (spec.hp0 k) (spec.hpSum k).le).1
        have h2 : 0 ≤ ∑ l' ∈ band1CloseSet spec st v, pVirtOfState spec k st l' :=
          Finset.sum_nonneg fun l' _ => (pVirtOfState_bounds spec k st l').1
        have h3 := (pThinOfState_bounds spec k st v).1
        linarith
      have hProdLe : (step2DelProb spec k st v +
            2 * (∑ l' ∈ band1CloseSet spec st v, pVirtOfState spec k st l') +
            2 * pThinOfState spec k st v) * spec.targetRate k (band1LineOfPtDir d v) ≤
          (3 * H_low + B3_rate + 3 * D * R1 + 2 * P_sub) * R1 :=
        mul_le_mul (by linarith) (hRate _) (concreteTargetRateGen_pos _ _ _ hn k _).le (by positivity)
      linarith
    calc _ ≤ ∑ _d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
              (p_site + (3 * H_low + B3_rate + 3 * D * R1 + 2 * P_sub) * R1) :=
            Finset.sum_le_sum hTerm
      _ ≤ ∑ _d : PaperBand1DirIdx R0, (p_site + (3 * H_low + B3_rate + 3 * D * R1 + 2 * P_sub) * R1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = D * (p_site + (3 * H_low + B3_rate + 3 * D * R1 + 2 * P_sub) * R1) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hPart2 :
      (∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
        μ.condExp ℱ k (fun ω' => if hit d₁ ω' ∧ hit d₂ ω' then (1 : ℝ) else 0) ω) ≤
      D * D * (p_site + 3 * R1 ^ 2) := by
    have hTerm : ∀ d₁ : PaperBand1DirIdx R0, ∀ d₂ ∈ Finset.univ.erase d₁,
        μ.condExp ℱ k (fun ω' => if hit d₁ ω' ∧ hit d₂ ω' then (1 : ℝ) else 0) ω ≤
        p_site + 3 * R1 ^ 2 := by
      intro d₁ d₂ hd₂
      have hdNe : d₁ ≠ d₂ := Ne.symm (Finset.ne_of_mem_erase hd₂)
      have hB := concretePaperSpecFull_pairErr_distinct_hit_le hn R0 M_dir RB2 C0 uMax eta1 hk ω
        hFiber hNotAb hNonempty hInv hv hdNe hSlackAll
      have hProd : spec.targetRate k (band1LineOfPtDir d₁ v) * spec.targetRate k (band1LineOfPtDir d₂ v) ≤ R1 ^ 2 := by
        rw [sq]
        exact mul_le_mul (hRate _) (hRate _) (concreteTargetRateGen_pos _ _ _ hn k _).le hR1_0
      linarith
    calc _ ≤ ∑ d₁ : PaperBand1DirIdx R0, ∑ _d₂ ∈ Finset.univ.erase d₁, (p_site + 3 * R1 ^ 2) :=
            Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ hd₂ => hTerm d₁ d₂ hd₂
      _ ≤ ∑ _d₁ : PaperBand1DirIdx R0, ∑ _d₂ : PaperBand1DirIdx R0, (p_site + 3 * R1 ^ 2) :=
            Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun _ _ _ => by positivity)
      _ = D * D * (p_site + 3 * R1 ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring
  linarith

/-- Explicit deterministic per-site second-order error budget for `stateLabeledDriftErr`
    (EVERY term is `O((ln n)² / n²)`!). -/
noncomputable def detSiteDriftErrBudget (D p_site R1 H_low B3_rate P_sub : ℝ) (twoPowD : ℝ) : ℝ :=
  (D * p_site + (H_low + B3_rate) * (D * R1) + D * D * (p_site + 3 * R1 ^ 2)) +
  (H_low + P_sub) * (D * R1 + H_low + B3_rate) +
  twoPowD * (D * (p_site + (3 * H_low + B3_rate + 3 * D * R1 + 2 * P_sub) * R1) +
    D * D * (p_site + 3 * R1 ^ 2))

/-- **EXACT SUM OVER ALL `2^D` SIGNATURES OF `stateLabeledDriftErr`**:
    Eliminates ALL non-Band-3 terms deterministically, leaving ONLY
    `∑_{v ∈ st.openSet ∩ A} |band3DelProb - alphaDiscDeriv * (ln n / n)| + |st.openSet ∩ A| * detSiteDriftErrBudget`! -/
theorem sum_stateLabeledDriftErr_le_of_bounds
    {n N k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) (hk : k < N)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hFiber : (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).fiberProb
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hInv : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
      (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩))
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {p_site R1 H_low B3_rate P_sub : ℝ}
    (hpSite0 : 0 ≤ p_site) (hR1_0 : 0 ≤ R1) (hLow0 : 0 ≤ H_low) (hB3_0 : 0 ≤ B3_rate) (hPSub0 : 0 ≤ P_sub)
    (hSite : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      realHitProb ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k)
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell k)
        (fun c' => (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c') {v} ≤ p_site)
    (hRate : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1)
    (hHLow : 0 ≤ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k ∧
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k ≤ H_low)
    (hB2 : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
        (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v ≤ H_low)
    (hB3 : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      band3DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
        (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v ≤ B3_rate)
    (hPSub : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub k v ≤ P_sub) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    (∑ σ : Band1StateSig R0, stateLabeledDriftErr hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω) ≤
      (∑ v ∈ st.openSet ∩ A,
        |band3DelProb spec k st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))|) +
      ((st.openSet ∩ A).card : ℝ) * detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD := by
  intro spec st D twoPowD
  -- Helper: partition sum `∑_σ ∑_{v ∈ stateLabeledOpenSet st A σ} g v = ∑_{v ∈ st.openSet ∩ A} g v`.
  have hPartSum : ∀ g : (Fin n × Fin n) → ℝ,
      (∑ σ : Band1StateSig R0, ∑ v ∈ stateLabeledOpenSet st A σ, g v) = ∑ v ∈ st.openSet ∩ A, g v := by
    intro g
    unfold stateLabeledOpenSet
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (siteStateSig st v) (fun _ => g v)]
    simp
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  let died : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
    fun v ω' => v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet
  let hit : (Fin n × Fin n) → PaperBand1DirIdx R0 →
      (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
    fun v d ω' => (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState (band1LineOfPtDir d v) =
      bumpLineState (st.lineState (band1LineOfPtDir d v))
  let pairErr : (Fin n × Fin n) → ℝ := fun v =>
    (∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
        μ.condExp ℱ k (fun ω' => if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0) ω) +
    (∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
        μ.condExp ℱ k (fun ω' => if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ω)
  let mainV : (Fin n × Fin n) → ℝ := fun v =>
    |band3DelProb spec k st v -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))| +
    step3OverlapErr spec k st v +
    (spec.hLowMax k + spec.pSub k v) *
      ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) + spec.hLowMax k + band3DelProb spec k st v)
  have hUnfold : (∑ σ : Band1StateSig R0, stateLabeledDriftErr hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω) =
      (∑ v ∈ st.openSet ∩ A, mainV v) + twoPowD * (∑ v ∈ st.openSet ∩ A, pairErr v) := by
    have hEach : ∀ σ : Band1StateSig R0,
        stateLabeledDriftErr hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω =
        (∑ v ∈ stateLabeledOpenSet st A σ, mainV v) + (∑ v ∈ st.openSet ∩ A, pairErr v) := by
      intro σ
      unfold stateLabeledDriftErr
      dsimp only
      change (∑ v ∈ stateLabeledOpenSet st A σ, (mainV v + pairErr v)) +
        (∑ v ∈ st.openSet ∩ A, if siteStateSig st v ≠ σ then pairErr v else 0) = _
      rw [Finset.sum_add_distrib]
      have hSplitP : (∑ v ∈ stateLabeledOpenSet st A σ, pairErr v) +
          (∑ v ∈ st.openSet ∩ A, if siteStateSig st v ≠ σ then pairErr v else 0) =
          ∑ v ∈ st.openSet ∩ A, pairErr v := by
        unfold stateLabeledOpenSet
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by by_cases h : siteStateSig st v = σ <;> simp [h]
      linarith
    rw [Finset.sum_congr rfl fun σ _ => hEach σ, Finset.sum_add_distrib, hPartSum mainV]
    simp [twoPowD]
  rw [hUnfold]
  have hMainLe : (∑ v ∈ st.openSet ∩ A, mainV v) ≤
      (∑ v ∈ st.openSet ∩ A,
        |band3DelProb spec k st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))|) +
      ((st.openSet ∩ A).card : ℝ) *
        ((D * p_site + (H_low + B3_rate) * (D * R1) + D * D * (p_site + 3 * R1 ^ 2)) +
         (H_low + P_sub) * (D * R1 + H_low + B3_rate)) := by
    have hPt : ∀ v ∈ st.openSet ∩ A,
        mainV v ≤
        |band3DelProb spec k st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))| +
        ((D * p_site + (H_low + B3_rate) * (D * R1) + D * D * (p_site + 3 * R1 ^ 2)) +
         (H_low + P_sub) * (D * R1 + H_low + B3_rate)) := by
      intro v hv
      have hOvl := step3OverlapErr_le_of_bounds hn R0 M_dir RB2 C0 uMax eta1 k st v
        hpSite0 hR1_0 hLow0 hB3_0 (hSite v hv) hRate (hB2 v hv) (hB3 v hv)
      have hCardLe : ((band1CloseSet spec st v).card : ℝ) ≤ D :=
        Nat.cast_le.mpr (band1CloseSet_card_le hn R0 M_dir RB2 C0 uMax eta1 st v)
      have hSumR : (∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) ≤ D * R1 := by
        calc _ ≤ ∑ _l ∈ band1CloseSet spec st v, R1 := Finset.sum_le_sum fun l _ => hRate l
          _ = ((band1CloseSet spec st v).card : ℝ) * R1 := by simp
          _ ≤ D * R1 := mul_le_mul_of_nonneg_right hCardLe hR1_0
      have hLP0 : 0 ≤ spec.hLowMax k + spec.pSub k v :=
        add_nonneg hHLow.1 (concretePSubGen_nonneg _ _ _ _ hn R0 M_dir RB2 k v)
      have hSec0 : 0 ≤ (∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) + spec.hLowMax k +
          band3DelProb spec k st v := by
        have h1 : 0 ≤ ∑ l ∈ band1CloseSet spec st v, spec.targetRate k l :=
          Finset.sum_nonneg fun l _ => (concreteTargetRateGen_pos _ _ _ hn k l).le
        have h2 : 0 ≤ band3DelProb spec k st v :=
          (realHitProb_bounds (spec.A_cur k) (spec.pCell k)
            (fun c' => st.openSet ∩ spec.cellPts c') (band3KillerSet spec st v) (spec.hp0 k) (spec.hpSum k).le).1
        linarith [hHLow.1]
      have hProd : (spec.hLowMax k + spec.pSub k v) *
            ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) + spec.hLowMax k + band3DelProb spec k st v) ≤
          (H_low + P_sub) * (D * R1 + H_low + B3_rate) :=
        mul_le_mul (add_le_add hHLow.2 (hPSub v hv)) (by linarith [hB3 v hv]) hSec0 (by linarith)
      dsimp only [mainV]; linarith
    calc (∑ v ∈ st.openSet ∩ A, mainV v)
        ≤ ∑ v ∈ st.openSet ∩ A,
            (|band3DelProb spec k st v -
                concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))| +
             ((D * p_site + (H_low + B3_rate) * (D * R1) + D * D * (p_site + 3 * R1 ^ 2)) +
              (H_low + P_sub) * (D * R1 + H_low + B3_rate))) := Finset.sum_le_sum hPt
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hPairSumLe : (∑ v ∈ st.openSet ∩ A, pairErr v) ≤
      ((st.openSet ∩ A).card : ℝ) *
        (D * (p_site + (3 * H_low + B3_rate + 3 * D * R1 + 2 * P_sub) * R1) +
         D * D * (p_site + 3 * R1 ^ 2)) := by
    calc _ ≤ ∑ _v ∈ st.openSet ∩ A,
              (D * (p_site + (3 * H_low + B3_rate + 3 * D * R1 + 2 * P_sub) * R1) +
               D * D * (p_site + 3 * R1 ^ 2)) :=
          Finset.sum_le_sum fun v hv => concretePaperSpecFull_pairErr_le_of_bounds hn R0 M_dir RB2 C0 uMax eta1
            hk ω hFiber hNotAb hNonempty hInv (Finset.mem_inter.mp hv).1 hSlackAll
            hpSite0 hR1_0 hLow0 hB3_0 hPSub0 (hSite v hv) hRate hHLow (hB2 v hv) (hB3 v hv) (hPSub v hv)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hPairMul := mul_le_mul_of_nonneg_left hPairSumLe (by positivity : 0 ≤ twoPowD)
  unfold detSiteDriftErrBudget
  linarith

/-! ### 2b. Exact `concreteAlphaTotGen` Step-Quadrature Error & Complete `hDriftGood` Discharge! -/

/-- Elementary `finsetMaxReal` Lipschitz bound: if `g 0 v ≤ g x v ≤ g 0 v + L * x` for all `v ∈ S`,
    then `finsetMaxReal S (g 0) ≤ finsetMaxReal S (g x) ≤ finsetMaxReal S (g 0) + L * x`. -/
private lemma finsetMaxReal_lip {α : Type*} (S : Finset α) (g : ℝ → α → ℝ) {x L : ℝ}
    (hx : 0 ≤ x) (hL : 0 ≤ L)
    (hB : ∀ v ∈ S, g 0 v ≤ g x v ∧ g x v ≤ g 0 v + L * x) :
    finsetMaxReal S (g 0) ≤ finsetMaxReal S (g x) ∧
      finsetMaxReal S (g x) ≤ finsetMaxReal S (g 0) + L * x := by
  unfold finsetMaxReal
  by_cases hNe : S.Nonempty
  · simp only [hNe, ↓reduceDIte]
    constructor
    · exact Finset.sup'_le hNe _ fun v hv => le_trans (hB v hv).1 (Finset.le_sup' (g x) hv)
    · exact Finset.sup'_le hNe _ fun v hv =>
        le_trans (hB v hv).2 (add_le_add (Finset.le_sup' (g 0) hv) le_rfl)
  · simp only [hNe, ↓reduceDIte]
    exact ⟨le_rfl, by nlinarith⟩

/-- Continuity of `finsetMaxReal S (fun v => f v x)` in `x` when each `f v` is continuous. -/
private lemma finsetMaxReal_continuous {α : Type*} (S : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ v ∈ S, Continuous (f v)) :
    Continuous (fun x => finsetMaxReal S (fun v => f v x)) := by
  induction S using Finset.induction_on with
  | empty =>
    have hEq : (fun x : ℝ => finsetMaxReal (∅ : Finset α) (fun v => f v x)) = fun _ => 0 := by
      funext x; unfold finsetMaxReal; simp
    rw [hEq]; exact continuous_const
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have hEq : (fun x : ℝ => finsetMaxReal (insert a s) (fun v => f v x)) =
          fun x => max (f a x) (finsetMaxReal s (fun v => f v x)) := by
        funext x
        unfold finsetMaxReal
        simp only [Finset.insert_nonempty, hs, ↓reduceDIte, Finset.sup'_insert hs]
      rw [hEq]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih (fun v hv => hf v (Finset.mem_insert_of_mem hv)))
    · have hsEmpty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hsEmpty
      have hEq : (fun x : ℝ => finsetMaxReal (insert a ∅) (fun v => f v x)) = f a := by
        funext x; unfold finsetMaxReal; simp
      rw [hEq]
      exact hf a (Finset.mem_singleton_self a)

private lemma continuous_finset_sum_local {α : Type*} (S : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ v ∈ S, Continuous (f v)) :
    Continuous (fun x => ∑ v ∈ S, f v x) := by
  induction S using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have hEq : (fun x => ∑ v ∈ insert a s, f v x) = fun x => f a x + ∑ v ∈ s, f v x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun v hv => hf v (Finset.mem_insert_of_mem hv))

/-- Polymorphic one-step quadrature error on `concreteAlphaTotGen` (zero kernel unfolding of `certStageGrid`!). -/
theorem concreteAlphaTotGen_step_sub_left_le_gen
    (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ) (stageOfStep : ℕ → Fin 10594)
    {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 : ℝ} (j : ℕ) (c : PaperRefinedCell R0)
    (hVel : ∀ c' : PaperRefinedCell R0,
      unifiedStageCellVelGen stageFn valFn massFn (stageOfStep j) c' ≤ 160000) :
    let hn : 0 < n := by omega
    let Δexact : ℝ :=
      (concreteAlphaTotGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
       concreteAlphaTotGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ)
    let Δleft : ℝ :=
      concreteHLowMax C0 uMax eta1 n j +
      concreteAlphaDiscDerivBarGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j c *
        (Real.log (n : ℝ) / (n : ℝ))
    0 ≤ Δexact - Δleft ∧ Δexact - Δleft ≤ (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := by
  intro hn Δexact Δleft
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLog2 : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      rw [Real.le_log_iff_exp_le hnPos]
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith [Real.exp_one_lt_three]
    linarith
  have hStepDiff :
      concreteAlphaTotGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
      concreteAlphaTotGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 C0 uMax eta1 j c =
      (∫ x in (0 : ℝ)..(1 / (n : ℝ)),
        concreteAlphaDiscDerivBarStepGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j c x) +
      20 * C0 * uMax * eta1 * (1 / (n : ℝ)) := by
    unfold concreteAlphaTotGen
    rw [Finset.sum_range_succ]
    push_cast; ring
  have hPointLip : ∀ v : Fin n × Fin n, ∀ x : ℝ, 0 ≤ x →
      concreteAlphaDiscDerivStepGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j v 0 ≤
      concreteAlphaDiscDerivStepGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j v x ∧
      concreteAlphaDiscDerivStepGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j v x ≤
      concreteAlphaDiscDerivStepGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j v 0 +
        certAlphaDiscStepLip * x := by
    intro v x hx
    let u : PaperRefinedCell R0 → ℝ := unifiedStageCellVelGen stageFn valFn massFn (stageOfStep j)
    let P := fun c₁ c₂ => (band3CollinearPairs RB2 v
      (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
    have hDiffEq :
        concreteAlphaDiscDerivStepGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j v x -
        concreteAlphaDiscDerivStepGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j v 0 =
        x * ((1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
          ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, (2 * u c₁ * u c₂) * P c₁ c₂) := by
      unfold concreteAlphaDiscDerivStepGen
      dsimp only [u, P]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hShift : x * ((1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
            ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, (2 * u c₁ * u c₂) * P c₁ c₂) =
          (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
            (x * ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, (2 * u c₁ * u c₂) * P c₁ c₂) := by ring
      rw [hShift]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ _ => by ring
    have hSlopeNN : 0 ≤ (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
        ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, (2 * u c₁ * u c₂) * P c₁ c₂ := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun c₁ _ => Finset.sum_nonneg fun c₂ _ => ?_)
      have hu1 := unifiedStageCellVelGen_nonneg stageFn valFn massFn (stageOfStep j) c₁
      have hu2 := unifiedStageCellVelGen_nonneg stageFn valFn massFn (stageOfStep j) c₂
      positivity
    have hPairs : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, P c₁ c₂) ≤ 100 * (n : ℝ) ^ 2 * (2 * Real.log (n : ℝ)) := by
      have hNat := sum_band3CollinearPairs_refinedCells_le hn R0 M_dir RB2 v
      have hCast : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, P c₁ c₂) ≤
          (band3CollinearPairs RB2 v Finset.univ Finset.univ : ℝ) := by
        dsimp only [P]; exact_mod_cast hNat
      exact le_trans (le_trans hCast (card_band3CollinearPairs_upper (by omega) RB2 v Finset.univ Finset.univ))
        (mul_le_mul_of_nonneg_left hLog2 (by positivity))
    have hSlopeLe : (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
        ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, (2 * u c₁ * u c₂) * P c₁ c₂ ≤ certAlphaDiscStepLip := by
      have hU2 : ∀ c₁ c₂, 2 * u c₁ * u c₂ ≤ 51200000000 := fun c₁ c₂ => by
        have h1 := hVel c₁
        have h2 := hVel c₂
        have h10 := unifiedStageCellVelGen_nonneg stageFn valFn massFn (stageOfStep j) c₁
        have h20 := unifiedStageCellVelGen_nonneg stageFn valFn massFn (stageOfStep j) c₂
        dsimp only [u]; nlinarith
      calc _ ≤ (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
              ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
                ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, (51200000000 : ℝ) * P c₁ c₂ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun c₂ _ =>
              mul_le_mul_of_nonneg_right (hU2 c₁ c₂) (Nat.cast_nonneg _)) (by positivity)
        _ = (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
              ((51200000000 : ℝ) * ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
                ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, P c₁ c₂) := by
            congr 1; simp_rw [← Finset.mul_sum]
        _ ≤ (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
              ((51200000000 : ℝ) * (100 * (n : ℝ) ^ 2 * (2 * Real.log (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPairs (by norm_num)) (by positivity)
        _ = certAlphaDiscStepLip := by
            unfold certAlphaDiscStepLip; field_simp [hnPos.ne', hLogPos.ne']; ring
    have hMulNN := mul_nonneg hx hSlopeNN
    have hMulLe := mul_le_mul_of_nonneg_left hSlopeLe hx
    constructor <;> linarith
  have hContG : Continuous (fun x => concreteAlphaDiscDerivBarStepGen stageFn valFn massFn stageOfStep
      hn R0 M_dir RB2 j c x) := by
    unfold concreteAlphaDiscDerivBarStepGen
    refine finsetMaxReal_continuous _ _ fun v _ => ?_
    unfold concreteAlphaDiscDerivStepGen
    refine continuous_const.mul (continuous_finset_sum_local _ _ fun c₁ _ =>
      continuous_finset_sum_local _ _ fun c₂ _ => ?_)
    exact (((continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))).add
      ((continuous_const.add (continuous_id.mul continuous_const)).mul continuous_const)).mul continuous_const)
  have hQuad := left_integral_error (h := 1 / (n : ℝ)) (L := certAlphaDiscStepLip) (by positivity)
    hContG.continuousOn (fun x hx => by
      have hLip := finsetMaxReal_lip (paperRefinedCellPts hn R0 M_dir c)
        (fun t v => concreteAlphaDiscDerivStepGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j v t)
        hx.1 (by unfold certAlphaDiscStepLip; norm_num) (fun v _ => hPointLip v x hx.1)
      exact hLip)
  rw [concreteAlphaDiscDerivBarStepGen_zero] at hQuad
  have hEqDiff : Δexact - Δleft =
      ((∫ x in (0 : ℝ)..(1 / (n : ℝ)),
          concreteAlphaDiscDerivBarStepGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j c x) -
       (1 / (n : ℝ)) * concreteAlphaDiscDerivBarGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j c) *
        Real.log (n : ℝ) := by
    dsimp only [Δexact, Δleft]
    rw [hStepDiff]
    unfold concreteHLowMax
    ring
  rw [hEqDiff]
  constructor
  · exact mul_nonneg hQuad.1 hLogPos.le
  · calc _ ≤ (certAlphaDiscStepLip * (1 / (n : ℝ)) ^ 2 / 2) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hQuad.2 hLogPos.le
      _ = (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := by ring

/-- **EXACT ONE-STEP QUADRATURE ERROR ON `concreteAlphaTotGen`** (instantaneous instantiation!). -/
theorem concreteAlphaTotGen_step_sub_left_le {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 : ℝ} (j : ℕ) (c : PaperRefinedCell R0) :
    let hn : 0 < n := by omega
    let Δexact : ℝ :=
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ)
    let Δleft : ℝ :=
      concreteHLowMax C0 uMax eta1 n j +
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ))
    0 ≤ Δexact - Δleft ∧ Δexact - Δleft ≤ (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) :=
  concreteAlphaTotGen_step_sub_left_le_gen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn3 R0 M_dir RB2 j c
    (fun c' => stage_cell_velocity_le (certStageOfStep n j) c')

/-- Elementary exponential Taylor bounds on `[0, 1]`:
    `0 ≤ exp(x) - 1 ≤ 2 * x` and `0 ≤ x - (1 - exp(-x)) ≤ x² / 2` (using `exp(-x) ≤ 1 - x + x²/2`?
    Even simpler with ZERO derivatives: for `x ≥ 0`, `1 - exp(-x) ≤ x`, and
    `exp(x) - (1 + x) ≤ x²` for `0 ≤ x ≤ 1` from `Real.exp_bound`!). -/
private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ Real.exp x - 1 ∧ Real.exp x - 1 ≤ 2 * x := by
  have hGe : 1 ≤ Real.exp x := Real.one_le_exp hx0
  have hLe : Real.exp x ≤ 1 + 2 * x := by
    have hB := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; exact hx1) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hB
    rw [abs_of_nonneg hx0] at hB
    have hUpper := (abs_le.mp hB).2
    nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma one_sub_exp_neg_sub_abs_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(1 - Real.exp (-x)) - x| ≤ x ^ 2 := by
  have hNegLe : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hB := Real.exp_bound (x := -x) (n := 2) (by rw [abs_neg, abs_of_nonneg hx0]; exact hx1) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hB
  rw [abs_neg, abs_of_nonneg hx0] at hB
  have hUpper := (abs_le.mp hB).2
  rw [abs_le]
  constructor <;> nlinarith

/-- **EXACT SIGNED-BAND-3 ONE-STEP NORMALIZED `2^D`-STATE DRIFT DISCREPANCY BOUND**:
    Bounds the exact `hDriftGood` integrand at step `j` by `(1 / qSl(j+1)) * ∑_σ stateLabeledDriftErrSigned`
    plus explicit deterministic `O((ln n)² / n²)` terms (ZERO unresolved overlaps and keeping the
    Band-3 discrepancy as a signed macroscopic sum over `V_j^{(σ)}(A)`!). -/
theorem concretePaperSpecFull_oneStep_normDrift_err_le_signed
    {n N j : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) (hj : j < N)
    (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (hASub : A ⊆ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j,
      ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hALive : ∀ v ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ A,
      v ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).livePts j)
    (hB2Le : ∀ v ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ A,
      band2DelProb (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) j
        (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) v ≤
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).hLowMax j)
    (hThinLe1 : ∀ v ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ A,
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).hLowMax j -
        band2DelProb (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) j
          (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) v +
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).pSub j v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate j l ∧
      spec.targetRate j l ≤ 1 ∧
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {c_cap L_rate R1 Δ_max : ℝ}
    (hcPos : 0 < c_cap) (hLPos : 0 < L_rate) (hR1_0 : 0 ≤ R1)
    (hΔMaxLe1 : Δ_max ≤ 1)
    (hCapNext : ∀ d : PaperBand1DirIdx R0,
      band1CumLoadStep M_dir n (j + 1) d.1 (c.band1Band d) ≤ 2 - c_cap)
    (hRateLeL : ∀ d : PaperBand1DirIdx R0,
      band1TildeLambda M_dir (certStageOfStep n j) d.1 (c.band1Band d) ≤ L_rate)
    (hRateAll : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).targetRate j l ≤ R1)
    (hΔLe :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ) ≤ Δ_max) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩
    let qSl_next := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
    let qSl_cur := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
    let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
    let e : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
      normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω -
      ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
    let M_m : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
      normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω
    let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    let e1 : ℝ := 4 * (L_rate / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L_rate / (c_cap * (n : ℝ)) + e1
    (∑ σ : Band1StateSig R0,
      |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp rC (e j) σ - e j σ)|) ≤
      (1 / qSl_next) *
        (∑ σ : Band1StateSig R0, stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hj c A σ ω) +
      (((st.openSet ∩ A).card : ℝ) / qSl_next) *
        (Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
      (4 * Δ_max * (D * R1)) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) +
      twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := by
  intro hn spec st qSl_next qSl_cur rC e M_m D twoPowD e1 stepB
  set μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
  set ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
    have hLe : μ.prob ω ≤ μ.fiberProb ℱ j ω := by
      unfold FinProbSpace.fiberProb
      have hTerm : μ.prob ω = if ℱ.hist j ω = ℱ.hist j ω then μ.prob ω else 0 := by simp
      rw [hTerm]
      exact Finset.single_le_sum (f := fun ω' => if ℱ.hist j ω' = ℱ.hist j ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
    linarith
  have hHLow0 : 0 ≤ spec.hLowMax j := by
    change 0 ≤ concreteHLowMax C0 uMax eta1 n j
    unfold concreteHLowMax
    have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  have hQNextPos : 0 < qSl_next := Real.exp_pos _
  have hQCurPos : 0 < qSl_cur := Real.exp_pos _
  set Δexact : ℝ :=
    (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
     concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ)
  set barAlphaRate : ℝ :=
    concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ))
  set Δleft : ℝ := spec.hLowMax j + barAlphaRate
  have hQuad := concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) j c
  have hΔLeft0 : 0 ≤ Δleft := by
    have hBar0 : 0 ≤ barAlphaRate :=
      mul_nonneg (concreteAlphaDiscDerivBarGen_nonneg _ _ _ _ hn R0 M_dir RB2 j c)
        (div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Nat.cast_nonneg n))
    linarith
  have hΔEx0 : 0 ≤ Δexact := by
    have h0 : 0 ≤ Δexact - Δleft := hQuad.1
    linarith
  have hΔEx1 : Δexact ≤ 1 := le_trans hΔLe hΔMaxLe1
  have hΔMax0 : 0 ≤ Δ_max := le_trans hΔEx0 hΔLe
  have hRatioCurNext : qSl_cur / qSl_next = Real.exp Δexact := by
    dsimp only [qSl_cur, qSl_next, Δexact]
    unfold concreteQSlHatGen
    rw [← Real.exp_sub]
    congr 1; ring
  have hRatioNextCur : qSl_next / qSl_cur = Real.exp (-Δexact) := by
    dsimp only [qSl_cur, qSl_next, Δexact]
    unfold concreteQSlHatGen
    rw [← Real.exp_sub]
    congr 1; ring
  have hQNextEq : qSl_next = qSl_cur * Real.exp (-Δexact) := by
    rw [← hRatioNextCur]; field_simp [hQCurPos.ne']
  have hInvDiff : 1 / qSl_next - 1 / qSl_cur = (1 - Real.exp (-Δexact)) / qSl_next := by
    rw [hQNextEq]
    have hENe : Real.exp (-Δexact) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hQCurPos.ne', hENe]
  have hInvScale : 1 / qSl_next - 1 / qSl_cur = (Real.exp Δexact - 1) / qSl_cur := by
    have h1 : 1 / qSl_next = Real.exp Δexact / qSl_cur := by
      rw [← hRatioCurNext]; field_simp [hQCurPos.ne', hQNextPos.ne']
    rw [h1]; ring
  let X : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
    normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω
  have hSigBound : ∀ σ : Band1StateSig R0,
      |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp rC (e j) σ - e j σ)| ≤
      (1 / qSl_next) * stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hj c A σ ω +
      (((stateLabeledOpenSet st A σ).card : ℝ) / qSl_next) *
        (Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
      (Real.exp Δexact - 1) * |metzlerOp rC (X j) σ - X j σ| +
      (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := by
    intro σ
    have hStepM := normStateDoobMartingale_step (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω
    have hDoobDiff : (e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ) =
        μ.condExp ℱ j (fun ω' =>
          normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' -
          normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω') ω -
        (A.card : ℝ) * (band1SigProbStep M_dir n (j + 1) c σ - band1SigProbStep M_dir n j c σ) := by
      dsimp only [e, M_m]
      linarith [hStepM]
    have hMetE : metzlerOp rC (e j) σ - e j σ =
        (metzlerOp rC (X j) σ - X j σ) -
        (A.card : ℝ) * (metzlerOp rC (band1SigProbStep M_dir n j c) σ - band1SigProbStep M_dir n j c σ) := by
      unfold metzlerOp
      have hSumE : (∑ d : PaperBand1DirIdx R0, if σ d = true then rC d * e j (Function.update σ d false) else 0) =
          (∑ d : PaperBand1DirIdx R0, if σ d = true then rC d * X j (Function.update σ d false) else 0) -
          (A.card : ℝ) * (∑ d : PaperBand1DirIdx R0,
            if σ d = true then rC d * band1SigProbStep M_dir n j c (Function.update σ d false) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ => by dsimp only [e, X]; split_ifs <;> ring
      rw [hSumE]; dsimp only [e, X]; ring
    have hCondX : μ.condExp ℱ j (fun ω' =>
          normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' -
          normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω') ω =
        (1 / qSl_next) * μ.condExp ℱ j (fun ω' =>
          ((stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ).card : ℝ) -
          ((stateLabeledOpenSet (ω' ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) A σ).card : ℝ)) ω +
        ((1 - Real.exp (-Δexact)) / qSl_next) * ((stateLabeledOpenSet st A σ).card : ℝ) := by
      have hFunEq : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
          (normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' -
           normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω') =
          (1 / qSl_next) *
            (((stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ).card : ℝ) -
             ((stateLabeledOpenSet (ω' ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) A σ).card : ℝ)) +
          ((1 - Real.exp (-Δexact)) / qSl_next) * ((stateLabeledOpenSet st A σ).card : ℝ) := by
        intro ω' hH _
        have hAtJ : ω' ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ = st :=
          agree_of_pathFiltration_eq hj.le hH ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ le_rfl
        unfold normStateOpenCount
        simp only [Nat.succ_le_of_lt hj, hj.le, ↓reduceDIte, hAtJ]
        change ((stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ).card : ℝ) / qSl_next -
          ((stateLabeledOpenSet st A σ).card : ℝ) / qSl_cur = _
        rw [← hInvDiff]; ring
      rw [condExp_congr_of_fiber_pos μ ℱ j _ _ ω hFunEq,
          μ.condExp_add ℱ j, μ.condExp_const_mul ℱ j]
      have hConstCE : μ.condExp ℱ j (fun _ =>
            ((1 - Real.exp (-Δexact)) / qSl_next) * ((stateLabeledOpenSet st A σ).card : ℝ)) ω =
          ((1 - Real.exp (-Δexact)) / qSl_next) * ((stateLabeledOpenSet st A σ).card : ℝ) := by
        unfold FinProbSpace.condExp
        rw [if_neg hFib]
        have hNum : (∑ ω' : _, if ℱ.hist j ω' = ℱ.hist j ω then
              μ.prob ω' * (((1 - Real.exp (-Δexact)) / qSl_next) * ((stateLabeledOpenSet st A σ).card : ℝ)) else 0) =
            μ.fiberProb ℱ j ω * (((1 - Real.exp (-Δexact)) / qSl_next) * ((stateLabeledOpenSet st A σ).card : ℝ)) := by
          unfold FinProbSpace.fiberProb
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω' _ => by split_ifs <;> ring
        rw [hNum, mul_div_cancel_left₀ _ hFib]
      rw [hConstCE]
    have hDriftB := fullThreeBandKernel_oneStep_stateLabeled_drift_bounds_signed hn R0 M_dir RB2 C0 uMax eta1 hj
      c A σ hASub ω hFib hNotAb hNonempty hALive hB2Le hThinLe1 hSlackAll
    dsimp only at hDriftB
    set rawCE := μ.condExp ℱ j (fun ω' =>
      ((stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ).card : ℝ) -
      ((stateLabeledOpenSet (ω' ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) A σ).card : ℝ)) ω
    set rawDrift :=
      (∑ d : PaperBand1DirIdx R0,
        if σ d = true then rC d * ((stateLabeledOpenSet st A (Function.update σ d false)).card : ℝ) else 0) -
      ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax j + barAlphaRate) *
        ((stateLabeledOpenSet st A σ).card : ℝ)
    have hRawDriftEq : rawDrift =
        qSl_cur * (metzlerOp rC (X j) σ - X j σ) - Δleft * ((stateLabeledOpenSet st A σ).card : ℝ) := by
      have hXDef : ∀ τ : Band1StateSig R0, qSl_cur * X j τ = ((stateLabeledOpenSet st A τ).card : ℝ) := fun τ => by
        dsimp only [X]; unfold normStateOpenCount; rw [dif_pos hj.le]
        change qSl_cur * (((stateLabeledOpenSet st A τ).card : ℝ) / qSl_cur) = _
        field_simp [hQCurPos.ne']
      have hMetMul : qSl_cur * (metzlerOp rC (X j) σ - X j σ) =
          (∑ d : PaperBand1DirIdx R0,
            if σ d = true then rC d * ((stateLabeledOpenSet st A (Function.update σ d false)).card : ℝ) else 0) -
          (∑ d : PaperBand1DirIdx R0, rC d) * ((stateLabeledOpenSet st A σ).card : ℝ) := by
        unfold metzlerOp
        have hSumMul : qSl_cur * (∑ d : PaperBand1DirIdx R0,
              if σ d = true then rC d * X j (Function.update σ d false) else 0) =
            ∑ d : PaperBand1DirIdx R0,
              if σ d = true then rC d * ((stateLabeledOpenSet st A (Function.update σ d false)).card : ℝ) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by
            split_ifs
            · rw [← hXDef (Function.update σ d false)]; ring
            · ring
        have hEq1 : qSl_cur * ((1 - ∑ d : PaperBand1DirIdx R0, rC d) * X j σ +
              (∑ d : PaperBand1DirIdx R0, if σ d = true then rC d * X j (Function.update σ d false) else 0) - X j σ) =
            qSl_cur * (∑ d : PaperBand1DirIdx R0, if σ d = true then rC d * X j (Function.update σ d false) else 0) -
            (∑ d : PaperBand1DirIdx R0, rC d) * (qSl_cur * X j σ) := by ring
        rw [hEq1, hSumMul, hXDef σ]
      rw [hMetMul]; dsimp only [rawDrift, Δleft]; ring
    have hAlge :
        ((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp rC (e j) σ - e j σ) =
        (1 / qSl_next) * (rawCE - rawDrift) +
        (((stateLabeledOpenSet st A σ).card : ℝ) / qSl_next) * ((1 - Real.exp (-Δexact)) - Δleft) +
        (Real.exp Δexact - 1) * (metzlerOp rC (X j) σ - X j σ) -
        (A.card : ℝ) * (band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ) := by
      rw [hDoobDiff, hMetE, hCondX, hRawDriftEq]
      have hRat : (1 / qSl_next) * qSl_cur - 1 = Real.exp Δexact - 1 := by
        rw [← hRatioCurNext]; ring
      calc ((1 / qSl_next) * rawCE + (1 - Real.exp (-Δexact)) / qSl_next * ↑(stateLabeledOpenSet st A σ).card -
              ↑A.card * (band1SigProbStep M_dir n (j + 1) c σ - band1SigProbStep M_dir n j c σ)) -
            (metzlerOp rC (X j) σ - X j σ -
              ↑A.card * (metzlerOp rC (band1SigProbStep M_dir n j c) σ - band1SigProbStep M_dir n j c σ))
          = (1 / qSl_next) * (rawCE - (qSl_cur * (metzlerOp rC (X j) σ - X j σ) -
                Δleft * ↑(stateLabeledOpenSet st A σ).card)) +
            (↑(stateLabeledOpenSet st A σ).card / qSl_next) * ((1 - Real.exp (-Δexact)) - Δleft) +
            ((1 / qSl_next) * qSl_cur - 1) * (metzlerOp rC (X j) σ - X j σ) -
            ↑A.card * (band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ) := by ring
        _ = _ := by rw [hRat]
    rw [hAlge]
    have hEul := band1SigProbStep_euler_err (R0 := R0) (M_dir := M_dir) hn c σ hcPos hLPos hCapNext hRateLeL
    dsimp only at hEul
    have hΔDiff : |(1 - Real.exp (-Δexact)) - Δleft| ≤
        Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := by
      have hSplit : (1 - Real.exp (-Δexact)) - Δleft = ((1 - Real.exp (-Δexact)) - Δexact) + (Δexact - Δleft) := by ring
      rw [hSplit]
      have h1 := one_sub_exp_neg_sub_abs_le hΔEx0 hΔEx1
      have hSq : Δexact ^ 2 ≤ Δ_max ^ 2 := pow_le_pow_left₀ hΔEx0 hΔLe 2
      have hQuad0 : 0 ≤ Δexact - Δleft := hQuad.1
      have hQuad2 : Δexact - Δleft ≤ (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := hQuad.2
      have h2 : |Δexact - Δleft| ≤ (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := by
        rw [abs_of_nonneg hQuad0]; exact hQuad2
      exact le_trans (abs_add_le _ _) (by linarith)
    have hExpNN : 0 ≤ Real.exp Δexact - 1 := (exp_sub_one_le_two_mul hΔEx0 hΔEx1).1
    have hTri :
        |(1 / qSl_next) * (rawCE - rawDrift) +
          (((stateLabeledOpenSet st A σ).card : ℝ) / qSl_next) * ((1 - Real.exp (-Δexact)) - Δleft) +
          (Real.exp Δexact - 1) * (metzlerOp rC (X j) σ - X j σ) -
          (A.card : ℝ) * (band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ)| ≤
        (1 / qSl_next) * |rawCE - rawDrift| +
        (((stateLabeledOpenSet st A σ).card : ℝ) / qSl_next) * |(1 - Real.exp (-Δexact)) - Δleft| +
        (Real.exp Δexact - 1) * |metzlerOp rC (X j) σ - X j σ| +
        (A.card : ℝ) * |band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ| := by
      have h1 := abs_sub
        ((1 / qSl_next) * (rawCE - rawDrift) +
          (((stateLabeledOpenSet st A σ).card : ℝ) / qSl_next) * ((1 - Real.exp (-Δexact)) - Δleft) +
          (Real.exp Δexact - 1) * (metzlerOp rC (X j) σ - X j σ))
        ((A.card : ℝ) * (band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ))
      have h2 := abs_add_le
        ((1 / qSl_next) * (rawCE - rawDrift) +
          (((stateLabeledOpenSet st A σ).card : ℝ) / qSl_next) * ((1 - Real.exp (-Δexact)) - Δleft))
        ((Real.exp Δexact - 1) * (metzlerOp rC (X j) σ - X j σ))
      have h3 := abs_add_le
        ((1 / qSl_next) * (rawCE - rawDrift))
        ((((stateLabeledOpenSet st A σ).card : ℝ) / qSl_next) * ((1 - Real.exp (-Δexact)) - Δleft))
      have hAbs1 : |(1 / qSl_next) * (rawCE - rawDrift)| = (1 / qSl_next) * |rawCE - rawDrift| := by
        rw [abs_mul, abs_of_pos (div_pos one_pos hQNextPos)]
      have hAbs2 : |(((stateLabeledOpenSet st A σ).card : ℝ) / qSl_next) * ((1 - Real.exp (-Δexact)) - Δleft)| =
          (((stateLabeledOpenSet st A σ).card : ℝ) / qSl_next) * |(1 - Real.exp (-Δexact)) - Δleft| := by
        rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hQNextPos.le)]
      have hAbs3 : |(Real.exp Δexact - 1) * (metzlerOp rC (X j) σ - X j σ)| =
          (Real.exp Δexact - 1) * |metzlerOp rC (X j) σ - X j σ| := by
        rw [abs_mul, abs_of_nonneg hExpNN]
      have hAbs4 : |(A.card : ℝ) * (band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ)| =
          (A.card : ℝ) * |band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg A.card)]
      linarith
    have hB1 : (1 / qSl_next) * |rawCE - rawDrift| ≤
        (1 / qSl_next) * stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hj c A σ ω :=
      mul_le_mul_of_nonneg_left hDriftB (by positivity)
    have hB2 : (((stateLabeledOpenSet st A σ).card : ℝ) / qSl_next) * |(1 - Real.exp (-Δexact)) - Δleft| ≤
        (((stateLabeledOpenSet st A σ).card : ℝ) / qSl_next) *
          (Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) :=
      mul_le_mul_of_nonneg_left hΔDiff (by positivity)
    have hB4 : (A.card : ℝ) * |band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ| ≤
        (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) :=
      mul_le_mul_of_nonneg_left hEul (Nat.cast_nonneg _)
    linarith
  have hSumCard : (∑ σ : Band1StateSig R0, ((stateLabeledOpenSet st A σ).card : ℝ)) =
      ((st.openSet ∩ A).card : ℝ) := sum_stateLabeledOpenSet_card st A
  have hSumMetzler : (∑ σ : Band1StateSig R0, |metzlerOp rC (X j) σ - X j σ|) ≤
      2 * (D * R1) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) := by
    have hr0 : ∀ d : PaperBand1DirIdx R0, 0 ≤ rC d := fun d => by
      dsimp only [rC]; unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
      have hP1 := band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        M_dir (certStageOfStep n j) d.1 (c.band1Band d)
      have hP2 := betaTotOf_band1ParamOfLoad_pos
        (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          (certStageOfStep n) M_dir n j d.1 (c.band1Band d))
      have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      exact div_nonneg hP1.le (mul_nonneg hP2.le hnPos.le)
    have hOp := metzlerOp_sub_id_l1_le rC (X j) hr0
    have hSumX : (∑ σ : Band1StateSig R0, |X j σ|) = ((st.openSet ∩ A).card : ℝ) / qSl_cur := by
      have hEachX : ∀ σ : Band1StateSig R0, |X j σ| = ((stateLabeledOpenSet st A σ).card : ℝ) / qSl_cur := fun σ => by
        dsimp only [X]; unfold normStateOpenCount; rw [dif_pos hj.le]
        exact abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hQCurPos.le)
      rw [Finset.sum_congr rfl fun σ _ => hEachX σ, ← Finset.sum_div, hSumCard]
    rw [hSumX] at hOp
    by_cases hEmpty : (st.openSet ∩ A).Nonempty
    · rcases hEmpty with ⟨v₀, hv₀⟩
      have hvCell : v₀ ∈ paperRefinedCellPts hn R0 M_dir c := hASub (Finset.mem_inter.mp hv₀).2
      have hSumRLe : (∑ d : PaperBand1DirIdx R0, rC d) ≤ D * R1 := by
        calc (∑ d : PaperBand1DirIdx R0, rC d)
            = ∑ d : PaperBand1DirIdx R0, spec.targetRate j (band1LineOfPtDir d v₀) :=
              Finset.sum_congr rfl fun d _ =>
                (concretePaperSpecFull_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 j c hvCell d).symm
          _ ≤ ∑ _d : PaperBand1DirIdx R0, R1 := Finset.sum_le_sum fun d _ => hRateAll _
          _ = D * R1 := by simp [D]
      calc _ ≤ 2 * (∑ d : PaperBand1DirIdx R0, rC d) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) := hOp
        _ ≤ 2 * (D * R1) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSumRLe (by norm_num)) (by positivity)
    · have hEmptyEq : st.openSet ∩ A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEmpty
      rw [hEmptyEq, Finset.card_empty, Nat.cast_zero, zero_div, mul_zero] at hOp ⊢
      exact hOp
  have hExpLe2 : Real.exp Δexact - 1 ≤ 2 * Δ_max :=
    le_trans (exp_sub_one_le_two_mul hΔEx0 hΔEx1).2 (by linarith)
  have hTerm3 : (Real.exp Δexact - 1) * (∑ σ : Band1StateSig R0, |metzlerOp rC (X j) σ - X j σ|) ≤
      (4 * Δ_max * (D * R1)) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) := by
    have hMul := mul_le_mul hExpLe2 hSumMetzler
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
    linarith
  calc (∑ σ : Band1StateSig R0,
          |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp rC (e j) σ - e j σ)|)
      ≤ ∑ σ : Band1StateSig R0,
          ((1 / qSl_next) * stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hj c A σ ω +
           (((stateLabeledOpenSet st A σ).card : ℝ) / qSl_next) *
             (Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
           (Real.exp Δexact - 1) * |metzlerOp rC (X j) σ - X j σ| +
           (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2)) :=
        Finset.sum_le_sum fun σ _ => hSigBound σ
    _ = (1 / qSl_next) * (∑ σ : Band1StateSig R0, stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hj c A σ ω) +
        (((st.openSet ∩ A).card : ℝ) / qSl_next) *
          (Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
        (Real.exp Δexact - 1) * (∑ σ : Band1StateSig R0, |metzlerOp rC (X j) σ - X j σ|) +
        twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, hSumCard,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [twoPowD]; ring
    _ ≤ _ := by linarith

/-- **EXACT ONE-STEP NORMALIZED `2^D`-STATE DRIFT DISCREPANCY BOUND**:
    Corollary of `concretePaperSpecFull_oneStep_normDrift_err_le_signed` reducing the exact `hDriftGood`
    integrand at step `j` to pointwise Band-3 discrepancy plus explicit `O((ln n)² / n²)` terms. -/
theorem concretePaperSpecFull_oneStep_normDrift_err_le_band3Disc
    {n N j : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) (hj : j < N)
    (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (hASub : A ⊆ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j,
      ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hALive : ∀ v ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ A,
      v ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).livePts j)
    (hB2Le : ∀ v ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ A,
      band2DelProb (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) j
        (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) v ≤
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).hLowMax j)
    (hThinLe1 : ∀ v ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ A,
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).hLowMax j -
        band2DelProb (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) j
          (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) v +
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).pSub j v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate j l ∧
      spec.targetRate j l ≤ 1 ∧
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {c_cap L_rate p_site R1 H_low B3_rate P_sub Δ_max : ℝ}
    (hcPos : 0 < c_cap) (hLPos : 0 < L_rate)
    (hpSite0 : 0 ≤ p_site) (hR1_0 : 0 ≤ R1) (hLow0 : 0 ≤ H_low) (hB3_0 : 0 ≤ B3_rate) (hPSub0 : 0 ≤ P_sub)
    (hΔMaxLe1 : Δ_max ≤ 1)
    (hCapNext : ∀ d : PaperBand1DirIdx R0,
      band1CumLoadStep M_dir n (j + 1) d.1 (c.band1Band d) ≤ 2 - c_cap)
    (hRateLeL : ∀ d : PaperBand1DirIdx R0,
      band1TildeLambda M_dir (certStageOfStep n j) d.1 (c.band1Band d) ≤ L_rate)
    (hSite : ∀ v ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ A,
      realHitProb ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j)
        ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).pCell j)
        (fun c' => (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩
          (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c') {v} ≤ p_site)
    (hRateAll : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).targetRate j l ≤ R1)
    (hHLowLe : (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).hLowMax j ≤ H_low)
    (hB3 : ∀ v ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ A,
      band3DelProb (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) j
        (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) v ≤ B3_rate)
    (hPSub : ∀ v ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ A,
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).pSub j v ≤ P_sub)
    (hΔLe :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ) ≤ Δ_max) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩
    let qSl_next := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
    let qSl_cur := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
    let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
    let e : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
      normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω -
      ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
    let M_m : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
      normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω
    let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    let e1 : ℝ := 4 * (L_rate / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L_rate / (c_cap * (n : ℝ)) + e1
    (∑ σ : Band1StateSig R0,
      |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp rC (e j) σ - e j σ)|) ≤
      (1 / qSl_next) *
        ((∑ v ∈ st.openSet ∩ A,
            |band3DelProb spec j st v -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ))|) +
         ((st.openSet ∩ A).card : ℝ) * detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD) +
      (((st.openSet ∩ A).card : ℝ) / qSl_next) *
        (Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
      (4 * Δ_max * (D * R1)) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) +
      twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := by
  intro hn spec st qSl_next qSl_cur rC e M_m D twoPowD e1 stepB
  have hSigned := concretePaperSpecFull_oneStep_normDrift_err_le_signed hn3 R0 M_dir RB2 C0 uMax eta1 hj
    hC0 huMax heta1 c A hASub ω hPos hNotAb hNonempty hALive hB2Le hThinLe1 hSlackAll
    hcPos hLPos hR1_0 hΔMaxLe1 hCapNext hRateLeL hRateAll hΔLe
  set μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
  set ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
    have hLe : μ.prob ω ≤ μ.fiberProb ℱ j ω := by
      unfold FinProbSpace.fiberProb
      have hTerm : μ.prob ω = if ℱ.hist j ω = ℱ.hist j ω then μ.prob ω else 0 := by simp
      rw [hTerm]
      exact Finset.single_le_sum (f := fun ω' => if ℱ.hist j ω' = ℱ.hist j ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
    linarith
  have hInv : FullBand1Invariant spec st :=
    fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hPos j hj.le
  have hHLow0 : 0 ≤ spec.hLowMax j := by
    change 0 ≤ concreteHLowMax C0 uMax eta1 n j
    unfold concreteHLowMax
    have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  have hSumErrLe : (∑ σ : Band1StateSig R0, stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hj c A σ ω) ≤
      (∑ σ : Band1StateSig R0, stateLabeledDriftErr hn R0 M_dir RB2 C0 uMax eta1 hj c A σ ω) :=
    Finset.sum_le_sum fun σ _ => stateLabeledDriftErrSigned_le hn R0 M_dir RB2 C0 uMax eta1 hj c A σ ω
  have hSumDrift := sum_stateLabeledDriftErr_le_of_bounds hn R0 M_dir RB2 C0 uMax eta1 hj c A ω
    hFib hNotAb hNonempty hInv hSlackAll hpSite0 hR1_0 hLow0 hB3_0 hPSub0
    hSite hRateAll ⟨hHLow0, hHLowLe⟩ (fun v hv => le_trans (hB2Le v hv) hHLowLe) hB3 hPSub
  have hQNextPos : 0 < qSl_next := Real.exp_pos _
  have hT1 := mul_le_mul_of_nonneg_left (le_trans hSumErrLe hSumDrift) (by positivity : 0 ≤ 1 / qSl_next)
  dsimp only at hSigned hT1 ⊢
  linarith

/-! ### 3. Deterministic Redundancy of `ruleGloOpenLower`, `ruleGloBand1Slack`, and `ruleGloTargetLeOne` -/

/-- **COMPLETE DETERMINISTIC REDUNDANCY OF ALL THREE CORE GLOBAL RULES (`concretePaperSpecFull_core_rules_redundant_of_tracking`)**:
    Whenever `rTrack` enforces:
    1. `(1 - ε_glo) * concreteQRef k c ≤ |V_k(c)|` with `1/2 ≤ (1 - ε_glo) * concreteQRef k c` on active cells, AND
    2. Band-1 line open tracking `|linePts l ∩ V_k(c)| ≤ (1 + ε_ext) * coeff k l c * (concreteQRef k c / betaTot)`
       whose weighted sum is `≤ (barLam + 0.005 * certEpsDir) / n` (absorbed by `+ 0.01 * certEpsDir` slack),
    AND `hDirCap` holds (`targetRate k l < 1`),
    then `ruleGloOpenLower concreteEmptyThresh`, `ruleGloBand1Slack`, and `ruleGloTargetLeOne` NEVER trigger
    before `rTrack` (`prefixStop (or4 ...) = prefixStop rTrack`)! -/
theorem concretePaperSpecFull_core_rules_redundant_of_tracking
    {n R0 M_dir RB2 : ℕ} (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (C0 uMax eta1 : ℝ)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (rTrack : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {ε_glo ε_ext : ℝ} (hεg0 : 0 ≤ ε_glo) (hεg1 : ε_glo < 1) (hεe0 : 0 ≤ ε_ext)
    (hSlackAbsorb : ∀ (k : ℕ) (l : PaperBand1LineIdx n R0),
      let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
      let barLam := band1BarLambda M_dir (certStageOfStep n k) l.dir b
      ((1 + ε_ext) / (1 - ε_glo)) * (barLam + ((1 / 100 : ℝ) * certEpsDir) / 2) ≤
        barLam + (1 / 100 : ℝ) * certEpsDir)
    (hQRefGeHalf : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
        (1 / 2 : ℝ) ≤ (1 - ε_glo) * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c)
    (hTrackGlo : ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
      (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      ¬ rTrack k pref → k.1 < Nat.floor (certMass * (n : ℝ)) →
      ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k.1,
        (1 - ε_glo) * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c ≤
          (((pref (Fin.last k.1)).openSet ∩
            (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c).card : ℝ))
    (coeff : ℕ → PaperBand1LineIdx n R0 → PaperRefinedCell R0 → ℝ)
    (hTrackLine : ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
      (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      ¬ rTrack k pref → k.1 < Nat.floor (certMass * (n : ℝ)) →
      ∀ l : PaperBand1LineIdx n R0, ((pref (Fin.last k.1)).lineState l).1 < 2 →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
      let betaTot := band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        (certStageOfStep n) M_dir n k.1 l.dir b
      (∀ c ∈ spec.A_cur k.1,
        ((spec.linePts l ∩ ((pref (Fin.last k.1)).openSet ∩ spec.cellPts c)).card : ℝ) ≤
          (1 + ε_ext) * coeff k.1 l c * (concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c / betaTot)) ∧
      (∑ c ∈ spec.A_cur k.1, spec.pCell k.1 c * coeff k.1 l c ≤
        (band1BarLambda M_dir (certStageOfStep n k.1) l.dir b + ((1 / 100 : ℝ) * certEpsDir) / 2) / (n : ℝ)))
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    prefixStop
      (orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
        (orFailureRule (ruleGloBand1Slack spec)
          (orFailureRule (ruleGloTargetLeOne spec) rTrack))) ω =
      prefixStop rTrack ω := by
  intro spec
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hTargetLt1 : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n R0,
      spec.targetRate k l < 1 := by
    intro k hk l
    have hLe := concreteTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hk.le l
    have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
    have hMaxPos := certMaxStageRate_pos
    refine lt_of_le_of_lt hLe ?_
    rw [div_lt_one hnPos, div_lt_iff₀ (by positivity : (0 : ℝ) < (45 / 100 : ℝ) * certEpsDir)]
    nlinarith
  refine prefixStop_glo_core_rules_redundant_of_tracking hn R0 M_dir RB2 C0 uMax eta1 rTrack ?_ ?_ ?_ ω
  · -- `hTrackImpliesNoEmpty`
    intro k pref hNR ⟨hkN, c, hc, hLt⟩
    have hGe1 := hQRefGeHalf k.1 hkN c hc
    have hGe2 := hTrackGlo k pref hNR hkN c hc
    unfold concreteEmptyThresh at hLt
    linarith
  · -- `hTrackImpliesSlack`
    intro k pref hNR ⟨hkN, l, hOpen, hBad⟩
    set b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
    set betaTot := band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      (certStageOfStep n) M_dir n k.1 l.dir b
    have hβPos : 0 < betaTot := betaTotOf_band1ParamOfLoad_pos _
    have hSlackPos : (0 : ℝ) < (1 / 100 : ℝ) * certEpsDir := by unfold certEpsDir; norm_num
    have hQPos : ∀ c ∈ spec.A_cur k.1, 0 < concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c := by
      intro c hc
      have h1 := hQRefGeHalf k.1 hkN c hc
      have h1m : 0 < 1 - ε_glo := by linarith
      nlinarith
    have hTargetEq : spec.targetRate k.1 l =
        (band1BarLambda M_dir (certStageOfStep n k.1) l.dir b + (1 / 100 : ℝ) * certEpsDir) / (betaTot * (n : ℝ)) := by
      rfl
    have hTL := hTrackLine k pref hNR hkN l hOpen
    have hRes := realHitProb_band1_le_target_of_openTracking spec k.1 (pref (Fin.last k.1)) l
      (concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1) (coeff k.1 l)
      hnPos hβPos hSlackPos hεg0 hεg1 hεe0 hQPos hTargetEq (hTargetLt1 k.1 hkN l)
      (hTrackGlo k pref hNR hkN) hTL.1 hTL.2 (hSlackAbsorb k.1 l)
    rcases hBad with hBad1 | hBad2
    · exact not_lt_of_ge hRes.1 hBad1
    · exact not_lt_of_ge hBad2 hRes.2
  · -- `hTrackImpliesTarget`
    intro k pref _ ⟨hkN, l, _, hGt⟩
    exact not_lt_of_ge (hTargetLt1 k.1 hkN l).le hGt

/-! ### 4. Single-Coin-Faithful Retained Band-3 Bonferroni Exponential & Mixed Placed+Open Packing Tail (`I_ext`) -/

private lemma one_sub_any_le_bonferroni_finset {P : Type*} [DecidableEq P]
    (A : Finset P) (E : P → Prop) :
    (if ∀ v ∈ A, ¬ E v then (1 : ℝ) else 0) ≤
      1 - (∑ v ∈ A, if E v then (1 : ℝ) else 0) +
      ∑ u ∈ A, ∑ v ∈ A.erase u, if E u ∧ E v then (1 : ℝ) else 0 := by
  set m : ℕ := (A.filter E).card
  have hSum1 : (∑ v ∈ A, if E v then (1 : ℝ) else 0) = (m : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hSum2 : (∑ u ∈ A, ∑ v ∈ A.erase u, if E u ∧ E v then (1 : ℝ) else 0) =
      (m : ℝ) * ((m : ℝ) - 1) := by
    have hIn : ∀ u ∈ A,
        (∑ v ∈ A.erase u, if E u ∧ E v then (1 : ℝ) else 0) =
        if E u then ((m : ℝ) - 1) else 0 := by
      intro u hu
      by_cases hEu : E u
      · rw [if_pos hEu]
        have hSimp : (∑ v ∈ A.erase u, if E u ∧ E v then (1 : ℝ) else 0) =
            (((A.erase u).filter E).card : ℝ) := by
          trans (∑ v ∈ A.erase u, if E v then (1 : ℝ) else 0)
          · refine Finset.sum_congr rfl fun v _ => by simp [hEu]
          · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hSimp]
        have hF : (A.erase u).filter E = (A.filter E).erase u := by
          ext v; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        have huF : u ∈ A.filter E := Finset.mem_filter.mpr ⟨hu, hEu⟩
        have hmPos : 1 ≤ m := Finset.card_pos.mpr ⟨u, huF⟩
        rw [hF, Finset.card_erase_of_mem huF, Nat.cast_sub hmPos, Nat.cast_one]
      · rw [if_neg hEu]
        exact Finset.sum_eq_zero fun v _ => by simp [hEu]
    rw [Finset.sum_congr rfl hIn, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hSum1, hSum2]
  by_cases hAll : ∀ v ∈ A, ¬ E v
  · have hm0 : m = 0 := by
      dsimp only [m]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact hAll
    rw [if_pos hAll, hm0]; norm_num
  · rw [if_neg hAll]
    have hm1 : 1 ≤ m := by
      dsimp only [m]
      push Not at hAll
      rcases hAll with ⟨v, hv, hEv⟩
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hEv⟩⟩
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    nlinarith

/-- **SINGLE-COIN-FAITHFUL RETAINED BAND-3 + `pSub` EXPONENTIAL JOINT SURVIVAL BOUND**:
    Combines `fullThreeBandKernel_oneStep_survive_le_retained` (faithful to the single combined `pThin` coin!)
    with 2nd-order Bonferroni on `band3KillerSet` and `1 - x ≤ exp(-x)` to prove:
    ```
      ℙ(A ⊆ openSet_{k+1} | ℱ_k)
        ≤ exp( - ∑_{v ∈ A} (band3DelProb spec k st v + spec.pSub k v)
               + ∑_{u ∈ A} ∑_{v ∈ A.erase u} realHitProb (band3KillerSet u ∩ band3KillerSet v) )!
    ``` -/
theorem fullThreeBandKernel_oneStep_survive_le_exp_retained
    {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N) (A : Finset (Fin n × Fin n))
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (hLive : A ⊆ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.livePts k)
    (hSub : ∀ v ∈ A, spec.pSub k v ≤ 1) :
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
      (pathFiltration (FullProcessState n L_idx) N) k
      (evInd (fun ω' => ∀ v ∈ A, v ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet)) ω ≤
      Real.exp (-(∑ v ∈ A, (band3DelProb spec k st v + spec.pSub k v)) +
        ∑ u ∈ A, ∑ v ∈ A.erase u,
          realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
            (band3KillerSet spec st u ∩ band3KillerSet spec st v)) := by
  intro st
  have hRet := fullThreeBandKernel_oneStep_survive_le_retained spec hk A ω hFiber hNotAb hNonempty hLive hSub
  dsimp only at hRet
  let avg : ((Fin n × Fin n) → ℝ) → ℝ := fun F =>
    ∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
      ∑ w ∈ st.openSet ∩ spec.cellPts c, F w)
  have hAvgConst : avg (fun _ => 1) = 1 := by
    dsimp only [avg]
    have hEach : ∀ c ∈ spec.A_cur k,
        spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ _w ∈ st.openSet ∩ spec.cellPts c, (1 : ℝ)) = spec.pCell k c := fun c hc => by
      have hPos : ((st.openSet ∩ spec.cellPts c).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hNonempty c hc)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp [hPos]
    rw [Finset.sum_congr rfl hEach, spec.hpSum k]
  have hAvgInd : ∀ S : Finset (Fin n × Fin n),
      avg (fun w => if w ∈ S then (1 : ℝ) else 0) =
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) S := fun S => by
    dsimp only [avg]; unfold realHitProb
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [ite_eq_right_iff.mpr fun h => absurd h (hNonempty c hc)]
    have hCard : (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ S then (1 : ℝ) else 0) =
        ((S ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext w; simp [Finset.mem_inter, and_comm]
    rw [hCard]; ring
  have hAvgAdd : ∀ F G, avg (fun w => F w + G w) = avg F + avg G := fun F G => by
    dsimp only [avg]; simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  have hAvgSub : ∀ F G, avg (fun w => F w - G w) = avg F - avg G := fun F G => by
    dsimp only [avg]; simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  have hAvgSum : ∀ {β : Type} (I : Finset β) (F : β → (Fin n × Fin n) → ℝ),
      avg (fun w => ∑ b ∈ I, F b w) = ∑ b ∈ I, avg (F b) := by
    intro β I F
    induction I using Finset.induction_on with
    | empty => dsimp only [avg]; simp
    | @insert x s hx ih =>
      have hEq : (fun w => ∑ b ∈ insert x s, F b w) = fun w => F x w + ∑ b ∈ s, F b w := by
        funext w; exact Finset.sum_insert hx
      rw [hEq, hAvgAdd, ih, Finset.sum_insert hx]
  have hAvgLe : avg (fun w => if ∀ v ∈ A, w ∉ band3KillerSet spec st v then (1 : ℝ) else 0) ≤
      1 - (∑ v ∈ A, band3DelProb spec k st v) +
      ∑ u ∈ A, ∑ v ∈ A.erase u,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
          (band3KillerSet spec st u ∩ band3KillerSet spec st v) := by
    have hMono : avg (fun w => if ∀ v ∈ A, w ∉ band3KillerSet spec st v then (1 : ℝ) else 0) ≤
        avg (fun w => 1 - (∑ v ∈ A, if w ∈ band3KillerSet spec st v then (1 : ℝ) else 0) +
          ∑ u ∈ A, ∑ v ∈ A.erase u,
            if w ∈ band3KillerSet spec st u ∧ w ∈ band3KillerSet spec st v then (1 : ℝ) else 0) := by
      dsimp only [avg]
      refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => by
          convert one_sub_any_le_bonferroni_finset A (fun v => w ∈ band3KillerSet spec st v)) (by positivity))
        (spec.hp0 k c hc)
    rw [hAvgAdd, hAvgSub, hAvgConst, hAvgSum A, hAvgSum A] at hMono
    have h1 : (∑ v ∈ A, avg (fun w => if w ∈ band3KillerSet spec st v then (1 : ℝ) else 0)) =
        ∑ v ∈ A, band3DelProb spec k st v :=
      Finset.sum_congr rfl fun v _ => hAvgInd (band3KillerSet spec st v)
    have h2 : (∑ u ∈ A, avg (fun w => ∑ v ∈ A.erase u,
          if w ∈ band3KillerSet spec st u ∧ w ∈ band3KillerSet spec st v then (1 : ℝ) else 0)) =
        ∑ u ∈ A, ∑ v ∈ A.erase u,
          realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
            (band3KillerSet spec st u ∩ band3KillerSet spec st v) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hAvgSum (A.erase u)]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hAnd : (fun w => if w ∈ band3KillerSet spec st u ∧ w ∈ band3KillerSet spec st v then (1 : ℝ) else 0) =
          fun w => if w ∈ band3KillerSet spec st u ∩ band3KillerSet spec st v then (1 : ℝ) else 0 := by
        funext w; simp [Finset.mem_inter]
      rw [hAnd, hAvgInd]
    rw [h1, h2] at hMono
    exact hMono
  have hExp1 : avg (fun w => if ∀ v ∈ A, w ∉ band3KillerSet spec st v then (1 : ℝ) else 0) ≤
      Real.exp (-(∑ v ∈ A, band3DelProb spec k st v) +
        ∑ u ∈ A, ∑ v ∈ A.erase u,
          realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
            (band3KillerSet spec st u ∩ band3KillerSet spec st v)) := by
    have hExp := Real.add_one_le_exp (-(∑ v ∈ A, band3DelProb spec k st v) +
      ∑ u ∈ A, ∑ v ∈ A.erase u,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
          (band3KillerSet spec st u ∩ band3KillerSet spec st v))
    linarith
  have hProdSub : (∏ v ∈ A, (1 - spec.pSub k v)) ≤ Real.exp (-(∑ v ∈ A, spec.pSub k v)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact prod_le_prod_real
      (fun v hv => sub_nonneg.mpr (hSub v hv))
      (fun v _ => by linarith [Real.add_one_le_exp (-spec.pSub k v)])
  have hProdNN : 0 ≤ ∏ v ∈ A, (1 - spec.pSub k v) :=
    Finset.prod_nonneg fun v hv => sub_nonneg.mpr (hSub v hv)
  have hAvgNN : 0 ≤ avg (fun w => if ∀ v ∈ A, w ∉ band3KillerSet spec st v then (1 : ℝ) else 0) := by
    dsimp only [avg]
    refine Finset.sum_nonneg fun c hc => mul_nonneg (spec.hp0 k c hc)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => by split_ifs <;> norm_num))
  calc (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
          (pathFiltration (FullProcessState n L_idx) N) k
          (evInd (fun ω' => ∀ v ∈ A, v ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet)) ω
      ≤ avg (fun w => if ∀ v ∈ A, w ∉ band3KillerSet spec st v then (1 : ℝ) else 0) *
          (∏ v ∈ A, (1 - spec.pSub k v)) := hRet
    _ ≤ Real.exp (-(∑ v ∈ A, band3DelProb spec k st v) +
          ∑ u ∈ A, ∑ v ∈ A.erase u,
            realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
              (band3KillerSet spec st u ∩ band3KillerSet spec st v)) *
        Real.exp (-(∑ v ∈ A, spec.pSub k v)) :=
        mul_le_mul hExp1 hProdSub hProdNN (Real.exp_pos _).le
    _ = Real.exp (-(∑ v ∈ A, (band3DelProb spec k st v + spec.pSub k v)) +
          ∑ u ∈ A, ∑ v ∈ A.erase u,
            realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
              (band3KillerSet spec st u ∩ band3KillerSet spec st v)) := by
        rw [← Real.exp_add, Finset.sum_add_distrib]; congr 1; ring

/-- **COMPLETE MIXED PLACED+OPEN THEOREM 3.9 PACKING TAIL ON `markovPathSpace (fullThreeBandKernel spec)`**:
    Combines:
    1. `realized_packing_moment_le_sum_tuple_prob` (realized pairwise-disjoint packing factorial moment);
    2. `fullThreeBandKernel_placed_and_open_exp_prob_le` (full pre-placement survival cancellation inside
       every placed vertex's time sum AND retained open survival for every open vertex!);
    3. Markov's inequality `(M - s)^s * ℙ(K ≥ M) ≤ 𝔼[(K - s)^s · 𝟙(K ≥ s)]`;
    yielding the EXACT super-polynomial `exp(-s)` tail for ANY mixed placed+open forest extension family
    with ZERO `1/q` loss! -/
theorem fullThreeBandKernel_mixed_packing_tail
    {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (rStop : FailureRule (FullProcessState n L_idx) N)
    {F : Type*} [Fintype F] [DecidableEq F]
    (plOf opOf : F → Finset (Fin n × Fin n))
    (hDisjPlOp : ∀ f : F, Disjoint (plOf f) (opOf f))
    (K : (Fin (N + 1) → FullProcessState n L_idx) → Finset F)
    {k : ℕ} (hk : k ≤ N)
    (hKReal : ∀ ω, ∀ f ∈ K ω,
      plOf f ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∧
      opOf f ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet)
    (hKDisj : ∀ ω, (K ω : Set F).PairwiseDisjoint (fun f => plOf f ∪ opOf f))
    {s : ℕ} (p_step h_lo : ℕ → (Fin n × Fin n) → ℝ) (pair_err : ℕ → ℝ)
    {h_max C_pair W_tot M : ℝ}
    (hMgt : (s : ℝ) < M)
    (hp0 : ∀ j < k, ∀ z, 0 ≤ p_step j z)
    (hMaxGe : ∀ (f : Fin s ↪ F),
      Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j))) →
      ∀ j < k, ∀ A ⊆ (Finset.univ.biUnion fun i => opOf (f i)) ∪ (Finset.univ.biUnion fun i => plOf (f i)),
        (∑ z ∈ A, h_lo j z) - pair_err j ≤ h_max)
    (hGoodStep : ∀ (f : Fin s ↪ F),
      Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j))) →
      ∀ (j : ℕ) (hj : j < k), ∀ ω, j < prefixStop rStop ω →
        let st := ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩
        st.aborted = false ∧
        (∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0) ∧
        (∀ z ∈ Finset.univ.biUnion (fun i => plOf (f i)),
          (∑ c ∈ spec.A_cur j,
            if z ∈ st.openSet ∩ spec.cellPts c then
              spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
            else 0) ≤ p_step j z))
    (hSingleLo : ∀ (f : Fin s ↪ F),
      Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j))) →
      ∀ (j : ℕ) (hj : j < k), ∀ ω, j < prefixStop rStop ω →
        let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
        let ℱ := pathFiltration (FullProcessState n L_idx) N
        let st := ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩
        ∀ u ∈ (Finset.univ.biUnion fun i => opOf (f i)) ∪ (Finset.univ.biUnion fun i => plOf (f i)),
          u ∈ st.openSet →
          h_lo j u ≤ μ.condExp ℱ j (evInd fun ω' => u ∉ (ω' ⟨j + 1, Nat.succ_lt_succ (lt_of_lt_of_le hj hk)⟩).openSet) ω)
    (hPairHi : ∀ (f : Fin s ↪ F),
      Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j))) →
      ∀ (j : ℕ) (hj : j < k), ∀ ω, j < prefixStop rStop ω →
        let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
        let ℱ := pathFiltration (FullProcessState n L_idx) N
        let st := ω ⟨j, Nat.lt_succ_of_le (lt_of_lt_of_le hj hk).le⟩
        ∀ A ⊆ (Finset.univ.biUnion fun i => opOf (f i)) ∪ (Finset.univ.biUnion fun i => plOf (f i)),
          A ⊆ st.openSet →
          (∑ u ∈ A, ∑ v ∈ A.erase u,
            μ.condExp ℱ j (evInd fun ω' =>
              u ∉ (ω' ⟨j + 1, Nat.succ_lt_succ (lt_of_lt_of_le hj hk)⟩).openSet ∧
              v ∉ (ω' ⟨j + 1, Nat.succ_lt_succ (lt_of_lt_of_le hj hk)⟩).openSet) ω) ≤ pair_err j)
    (hPairCap : ∀ (f : Fin s ↪ F),
      Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j))) →
      Real.exp (((Finset.univ.biUnion fun i => plOf (f i)).card : ℝ) * h_max +
          ∑ j ∈ Finset.range k, pair_err j) ≤ C_pair)
    (hWeightSum :
      (∑ f : F,
        (∏ u ∈ opOf f, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
        (∏ z ∈ plOf f, ∑ j ∈ Finset.range k,
          p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)))) ≤ W_tot)
    (hW0 : 0 ≤ W_tot) (hC0 : 0 ≤ C_pair) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
    μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧ M ≤ ((K ω).card : ℝ)) ≤
      C_pair * (W_tot / (M - (s : ℝ))) ^ s := by
  intro μ
  let R : (Fin (N + 1) → FullProcessState n L_idx) → Finset F := fun ω =>
    Finset.univ.filter fun f =>
      plOf f ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∧
      opOf f ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet
  have hKSubR : ∀ ω, K ω ⊆ R ω := fun ω f hf =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ f, hKReal ω f hf⟩
  let Good : (Fin (N + 1) → FullProcessState n L_idx) → Prop := fun ω => k ≤ prefixStop rStop ω
  have hMom := realized_packing_moment_le_sum_tuple_prob μ Good
    R K (fun f => plOf f ∪ opOf f) s hKSubR hKDisj
  have hMsPos : 0 < M - (s : ℝ) := sub_pos.mpr hMgt
  have hMarkov : (M - (s : ℝ)) ^ s * μ.probOf (fun ω => Good ω ∧ M ≤ ((K ω).card : ℝ)) ≤
      μ.expect (fun ω => if Good ω ∧ (s : ℝ) ≤ ((K ω).card : ℝ) then
        (((K ω).card : ℝ) - (s : ℝ)) ^ s else 0) := by
    rw [probOf_eq_expect_evInd]
    have hMulE : (M - (s : ℝ)) ^ s * μ.expect (evInd (fun ω => Good ω ∧ M ≤ ((K ω).card : ℝ))) =
        μ.expect (fun ω => (M - (s : ℝ)) ^ s * evInd (fun ω' => Good ω' ∧ M ≤ ((K ω').card : ℝ)) ω) := by
      unfold FinProbSpace.expect; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [hMulE]
    refine μ.expect_mono fun ω => ?_
    unfold evInd; dsimp only
    split_ifs with h1 h2 h2
    · rw [mul_one]
      exact pow_le_pow_left₀ hMsPos.le (by linarith [h1.2]) s
    · exact (h2 ⟨h1.1, le_trans hMgt.le h1.2⟩).elim
    · rw [mul_zero]
      exact pow_nonneg (sub_nonneg.mpr h2.2) s
    · rw [mul_zero]
  let w : F → ℝ := fun f =>
    (∏ u ∈ opOf f, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
    (∏ z ∈ plOf f, ∑ j ∈ Finset.range k,
      p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)))
  have hw0 : ∀ f : F, 0 ≤ w f := fun f =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      (Finset.prod_nonneg fun z _ => Finset.sum_nonneg fun j hj =>
        mul_nonneg (hp0 j (Finset.mem_range.mp hj) z) (Real.exp_pos _).le)
  have hTupleBound : ∀ f : Fin s ↪ F,
      μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
        Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j)))) ≤
      C_pair * ∏ i : Fin s, w (f i) := by
    intro f
    by_cases hDis : Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j)))
    · set T_pl := (Finset.univ : Finset (Fin s)).biUnion fun i => plOf (f i)
      set U_op := (Finset.univ : Finset (Fin s)).biUnion fun i => opOf (f i)
      have hDisPl : (Set.univ : Set (Fin s)).PairwiseDisjoint (fun i => plOf (f i)) := by
        intro i _ j _ hij
        exact (hDis hij).mono Finset.subset_union_left Finset.subset_union_left
      have hDisOp : (Set.univ : Set (Fin s)).PairwiseDisjoint (fun i => opOf (f i)) := by
        intro i _ j _ hij
        exact (hDis hij).mono Finset.subset_union_right Finset.subset_union_right
      have hSubEv : μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
            Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j)))) ≤
          μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧
            T_pl ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∧
            U_op ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet) := by
        refine μ.probOf_mono ?_
        rintro ω ⟨hkI, hInR, _⟩
        refine ⟨hkI, Finset.biUnion_subset.mpr fun i _ => (Finset.mem_filter.mp (hInR i)).2.1,
          Finset.biUnion_subset.mpr fun i _ => (Finset.mem_filter.mp (hInR i)).2.2⟩
      have hExpProb := fullThreeBandKernel_placed_and_open_exp_prob_le spec rStop T_pl U_op hk
        p_step h_lo pair_err (h_max := h_max)
        (fun j hj z _ => hp0 j hj z)
        (fun j hj A hA => hMaxGe f hDis j hj A hA)
        (fun j hj ω hI => hGoodStep f hDis j hj ω hI)
        (fun j hj ω hI => hSingleLo f hDis j hj ω hI)
        (fun j hj ω hI => hPairHi f hDis j hj ω hI)
      have hProdOp : (∏ u ∈ U_op, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) =
          ∏ i : Fin s, ∏ u ∈ opOf (f i), Real.exp (-(∑ j ∈ Finset.range k, h_lo j u)) :=
        Finset.prod_biUnion (fun i _ j _ hij => hDisOp (Set.mem_univ i) (Set.mem_univ j) hij)
      have hProdPl : (∏ z ∈ T_pl, ∑ j ∈ Finset.range k,
            p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z))) =
          ∏ i : Fin s, ∏ z ∈ plOf (f i), ∑ j ∈ Finset.range k,
            p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)) :=
        Finset.prod_biUnion (fun i _ j _ hij => hDisPl (Set.mem_univ i) (Set.mem_univ j) hij)
      have hProdEq :
          (∏ u ∈ U_op, Real.exp (-(∑ j ∈ Finset.range k, h_lo j u))) *
          (∏ z ∈ T_pl, ∑ j ∈ Finset.range k, p_step j z * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z))) =
          ∏ i : Fin s, w (f i) := by
        rw [hProdOp, hProdPl, ← Finset.prod_mul_distrib]
      have hCap := hPairCap f hDis
      calc _ ≤ _ := le_trans hSubEv hExpProb
        _ = Real.exp ((T_pl.card : ℝ) * h_max + ∑ j ∈ Finset.range k, pair_err j) * ∏ i : Fin s, w (f i) := by
            rw [mul_assoc, hProdEq]
        _ ≤ C_pair * ∏ i : Fin s, w (f i) :=
            mul_le_mul_of_nonneg_right hCap (Finset.prod_nonneg fun i _ => hw0 (f i))
    · have h0 : μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
            Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j)))) = 0 := by
        unfold FinProbSpace.probOf
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h
        · exact absurd h.2.2 hDis
        · rfl
      rw [h0]
      exact mul_nonneg hC0 (Finset.prod_nonneg fun i _ => hw0 (f i))
  have hSumEmbLe : (∑ f : Fin s ↪ F, ∏ i : Fin s, w (f i)) ≤ (∑ f : F, w f) ^ s := by
    let emb : (Fin s ↪ F) ↪ (Fin s → F) := ⟨fun f => (f : Fin s → F), fun _ _ h => DFunLike.ext' h⟩
    calc (∑ f : Fin s ↪ F, ∏ i : Fin s, w (f i))
        = ∑ g ∈ (Finset.univ : Finset (Fin s ↪ F)).map emb, ∏ i : Fin s, w (g i) := by
            rw [Finset.sum_map]; rfl
      _ ≤ ∑ g : Fin s → F, ∏ i : Fin s, w (g i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun g _ _ => Finset.prod_nonneg fun i _ => hw0 (g i))
      _ = (∑ f : F, w f) ^ s := by
            rw [← Fintype.prod_sum (fun _ : Fin s => w), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hMomConv : μ.expect (fun ω => if Good ω ∧ (s : ℝ) ≤ ((K ω).card : ℝ) then
        (((K ω).card : ℝ) - (s : ℝ)) ^ s else 0) ≤
      ∑ f : Fin s ↪ F, μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
        Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j)))) := by
    have hEqE : μ.expect (fun ω => if Good ω ∧ (s : ℝ) ≤ ((K ω).card : ℝ) then
          (((K ω).card : ℝ) - (s : ℝ)) ^ s else 0) =
        μ.expect (fun ω => @ite ℝ (Good ω ∧ (s : ℝ) ≤ ((K ω).card : ℝ))
          (@instDecidableAnd _ _ (Classical.propDecidable _) _)
          ((((K ω).card : ℝ) - (s : ℝ)) ^ s) 0) := by
      unfold FinProbSpace.expect
      refine Finset.sum_congr rfl fun ω _ => ?_
      apply congrArg (μ.prob ω * ·)
      dsimp only
      split_ifs <;> first | rfl | contradiction
    rw [hEqE]
    exact hMom
  have hAll : (M - (s : ℝ)) ^ s * μ.probOf (fun ω => Good ω ∧ M ≤ ((K ω).card : ℝ)) ≤
      C_pair * W_tot ^ s := by
    calc _ ≤ ∑ f : Fin s ↪ F, μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
              Pairwise (fun i j => Disjoint (plOf (f i) ∪ opOf (f i)) (plOf (f j) ∪ opOf (f j)))) :=
            le_trans hMarkov hMomConv
      _ ≤ ∑ f : Fin s ↪ F, C_pair * ∏ i : Fin s, w (f i) := Finset.sum_le_sum fun f _ => hTupleBound f
      _ = C_pair * ∑ f : Fin s ↪ F, ∏ i : Fin s, w (f i) := (Finset.mul_sum _ _ _).symm
      _ ≤ C_pair * (∑ f : F, w f) ^ s := mul_le_mul_of_nonneg_left hSumEmbLe hC0
      _ ≤ C_pair * W_tot ^ s :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg fun f _ => hw0 f) hWeightSum s) hC0
  have hPowPos : 0 < (M - (s : ℝ)) ^ s := pow_pos hMsPos s
  rw [div_pow, ← mul_div_assoc]
  exact (le_div_iff₀ hPowPos).mpr (by linarith)

end NoThreeInLine.Closure
