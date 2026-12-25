import NoThreeInLine.Closure.ConcreteConSeqGrid

/-!
# Concrete `I_con` Exact Sequential Coupling Failure Bounds & 6-Way Sandwich (`ConcreteConSeqSandwich`)

Completes the exact finite-space frozen-window coupling engine (Theorem 8.5 of the paper) on
`seqGridProbSpace` (constructed in `ConcreteConSeqGrid.lean`) with **ZERO `sorry`**, **ZERO TV error**,
and **ZERO `R_rej` density blowup**:

1. **Per-Coordinate Marginals & Exact Failure Event Bound (`seqGridProbSpace_failEvent_prob_le`)**:
   - `seqGridProbSpace_grid_marginal_one`, `seqGridProbSpace_gridLeft_marginal_one`: exact per-cell
     Bernoulli grid marginals.
   - `bernGrid_extractSF_lower`, `bernGrid_extractSF_upper`: exact lower/upper Chernoff tails on
     `(extractSF L g).length` via `extractSF_length_eq_bernHitCount` + `bernGrid_sfTicksOf_marginal_eq`.
   - `seqGridProbSpace_cSeq_visit_lower`: exact lower Chernoff tail on `cellVisitCount c`.
   - **`seqGridProbSpace_failEvent_prob_le`**: explicit closed-form upper bound on all 6 coupling
     failure events (`F1`–`F6`) combining `seqRejPathSpace_exhaust_prob_le`,
     `seqRejPathSpace_ptr_upper_prob_le`, lower/upper Chernoff, and `bernGrid_multiFire_prob_le`.
2. **Master 6-Way Deterministic Sandwich (`seqGridSample_deterministic_sandwich`)**:
   On every positive-probability non-failed sample `s` of `seqGridProbSpace` satisfying `GoodDensAll`
   and coin envelopes (`pVirtLo ≤ pVirtOfState ≤ qVirtHi`, `pThinOfState ≤ pThinHi`):
   1. **Upper placement containment**: `st_k.placed ⊆ st₀.placed ∪ PlacedHi s` for all `k ≤ m₁`.
   2. **Open-set monotonicity**: `st_{k₂}.openSet ⊆ st_{k₁}.openSet` for all `k₁ ≤ k₂ ≤ m₁`.
   3. **Exact lower placement containment (`X_lo \ Deleted ⊆ placed_{m₁}`)**:
      every site firing in `X_lo` is either placed by step `m₁` or deleted by step `m₁`.
   4. **Two-sided Band-1 line-state witnesses**: monotonicity, lower `virtLo` promotion, upper
      1-hit witness, and **TWO DISTINCT witnesses** in `PlacedHi(L) ⊕ Fin m₁` for every `0 → 2` closure!
   5. **Exact 6-way deletion witness (`DeletedByUpper`)**: every `x ∈ st₀.openSet \ st_k.openSet`
      satisfies one of 6 explicit monotone degree-`≤ 2` events in `(X_hi, virtHi, thinHi)`.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Process NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Per-Cell Grid Marginals, Single-Firing Chernoff Tails, and Visit-Count Tail -/

/-- Left `Fin (L_lo c)` block of cell `c`'s two-block Bernoulli grid. -/
def seqGridLeftBlock {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {A_win : Finset C} {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (grid : (c : {c : C // c ∈ A_win}) →
      ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool))
    (c : {c : C // c ∈ A_win}) :
    {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c) → Bool :=
  fun p => grid c (p.1, Fin.castAdd (L_mid c) p.2)

/-- Exact single-cell grid marginal of `seqGridProbSpace`. -/
theorem seqGridProbSpace_grid_marginal_one {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    (c₀ : {c : C // c ∈ A_win})
    (P : ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c₀.1} × Fin (L_lo c₀ + L_mid c₀) → Bool) → Prop) :
    (seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).probOf
        (fun s => P (s.grid c₀)) =
    (bernProdSpace (fun _ : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c₀.1} × Fin (L_lo c₀ + L_mid c₀) => p_c c₀)
      (fun _ => hpc0 c₀) (fun _ => hpc1 c₀)).probOf P := by
  rw [seqGridProbSpace_marginal_base spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
    p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (fun g _ _ _ _ => P (g c₀))]
  have hThin1 : (∑ th : Fin m₁ → (Fin n × Fin n) → Bool, ∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) = 1 := by
    rw [← Fintype.prod_sum (fun t tc => bernWeight (pThinHi t) tc)]
    exact Finset.prod_eq_one fun t _ => sum_bernWeight _
  have hVDel1 : (∑ vd : Fin m₁ → L_idx → Bool, ∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) = 1 := by
    rw [← Fintype.prod_sum (fun t vc => bernWeight (pVirtDel t) vc)]
    exact Finset.prod_eq_one fun t _ => sum_bernWeight _
  have hVLo1 : (∑ vl : Fin m₁ → L_idx → Bool, ∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) = 1 := by
    rw [← Fintype.prod_sum (fun t vc => bernWeight (pVirtLo t) vc)]
    exact Finset.prod_eq_one fun t _ => sum_bernWeight _
  have hCS1 : (∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
      ∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) = 1 := by
    rw [← Fintype.prod_sum (fun (t : Fin m₁) (c : {c : C // c ∈ spec.A_cur (k₀ + t.1)}) => spec.pCell (k₀ + t.1) c.1)]
    exact Finset.prod_eq_one fun t _ => by
      rw [Finset.sum_coe_sort (spec.A_cur (k₀ + t.1)) (fun c => spec.pCell (k₀ + t.1) c), spec.hpSum]
  have hPerG :
      ∀ (g : (c : {c : C // c ∈ A_win}) →
          ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool)),
      (∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
        ∑ vl : Fin m₁ → L_idx → Bool, ∑ vd : Fin m₁ → L_idx → Bool, ∑ th : Fin m₁ → (Fin n × Fin n) → Bool,
        if P (g c₀) then
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
        else 0) =
      if P (g c₀) then ∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c) else 0 := by
    intro g
    by_cases hP : P (g c₀)
    · simp_rw [ite_eq_left_iff.mpr fun h => absurd hP h]
      have h1 : ∀ (cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}) (vl vd : Fin m₁ → L_idx → Bool),
          (∑ th : Fin m₁ → (Fin n × Fin n) → Bool,
            (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
            (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
            (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
            (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
            (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))) =
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) := fun _ _ _ => by rw [← Finset.mul_sum, hThin1, mul_one]
      have h2 : ∀ (cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}) (vl : Fin m₁ → L_idx → Bool),
          (∑ vd : Fin m₁ → L_idx → Bool,
            (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
            (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
            (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
            (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t))) =
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) := fun _ _ => by rw [← Finset.mul_sum, hVDel1, mul_one]
      have h3 : ∀ (cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}),
          (∑ vl : Fin m₁ → L_idx → Bool,
            (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
            (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
            (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t))) =
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) := fun _ => by rw [← Finset.mul_sum, hVLo1, mul_one]
      simp_rw [h1, h2, h3]
      rw [← Finset.mul_sum, hCS1, mul_one]
    · simp_rw [ite_eq_right_iff.mpr fun h => absurd h hP, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun g _ => hPerG g]
  have hFac :
      ∀ (g : (c : {c : C // c ∈ A_win}) →
          ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool)),
      (if P (g c₀) then ∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c) else 0) =
      ∏ c : {c : C // c ∈ A_win},
        if hEq : c = c₀ then
          if P (hEq ▸ g c) then bernWeight (fun _ => p_c c) (g c) else 0
        else bernWeight (fun _ => p_c c) (g c) := fun g => by
    by_cases hP : P (g c₀)
    · rw [ite_eq_left_iff.mpr fun h => absurd hP h]
      refine Finset.prod_congr rfl fun c _ => ?_
      by_cases hEq : c = c₀
      · subst hEq; simp only [↓reduceDIte, hP, ↓reduceIte]
      · simp only [hEq, ↓reduceDIte]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hP]
      symm; refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
      simp only [↓reduceDIte, hP, ↓reduceIte]
  rw [Finset.sum_congr rfl fun g _ => hFac g]
  rw [← Fintype.prod_sum (fun (c : {c : C // c ∈ A_win})
    (gc : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool) =>
    if hEq : c = c₀ then if P (hEq ▸ gc) then bernWeight (fun _ => p_c c) gc else 0
    else bernWeight (fun _ => p_c c) gc)]
  rw [Finset.prod_eq_single c₀]
  · simp only [↓reduceDIte]; rfl
  · intro c _ hne
    have hZ : ∀ gc, (if hEq : c = c₀ then if P (hEq ▸ gc) then bernWeight (fun _ => p_c c) gc else 0
        else bernWeight (fun _ => p_c c) gc) = bernWeight (fun _ => p_c c) gc :=
      fun _ => by simp only [hne, ↓reduceDIte]
    rw [Finset.sum_congr rfl fun gc _ => hZ gc, sum_bernWeight]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact left-block marginal of cell `c₀` under `seqGridProbSpace`. -/
theorem seqGridProbSpace_gridLeft_marginal_one {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    (c₀ : {c : C // c ∈ A_win})
    (P : ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c₀.1} × Fin (L_lo c₀) → Bool) → Prop) :
    (seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).probOf
        (fun s => P (seqGridLeftBlock s.grid c₀)) =
    (bernProdSpace (fun _ : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c₀.1} × Fin (L_lo c₀) => p_c c₀)
      (fun _ => hpc0 c₀) (fun _ => hpc1 c₀)).probOf P := by
  have h1 := seqGridProbSpace_grid_marginal_one spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
    p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 c₀
    (fun gc => P (fun p => gc (p.1, Fin.castAdd (L_mid c₀) p.2)))
  change (seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).probOf
        (fun s => P (fun p => s.grid c₀ (p.1, Fin.castAdd (L_mid c₀) p.2))) = _
  rw [h1]
  -- Split `F × Fin (L_lo + L_mid) ≃ (F × Fin L_lo) ⊕ (F × Fin L_mid)` and sum out the right block (= 1)!
  let F := {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c₀.1}
  let eIdx : (F × Fin (L_lo c₀)) ⊕ (F × Fin (L_mid c₀)) ≃ F × Fin (L_lo c₀ + L_mid c₀) :=
    (Equiv.prodSumDistrib F (Fin (L_lo c₀)) (Fin (L_mid c₀))).symm.trans
      (Equiv.prodCongr (Equiv.refl F) finSumFinEquiv)
  let eFun : ((F × Fin (L_lo c₀) → Bool) × (F × Fin (L_mid c₀) → Bool)) ≃
      (F × Fin (L_lo c₀ + L_mid c₀) → Bool) :=
    (Equiv.sumArrowEquivProdArrow _ _ Bool).symm.trans (Equiv.arrowCongr eIdx (Equiv.refl Bool))
  unfold FinProbSpace.probOf bernProdSpace; dsimp only
  rw [← Equiv.sum_comp eFun, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun gL _ => ?_
  have hEvalL : ∀ (gM : F × Fin (L_mid c₀) → Bool) (p : F × Fin (L_lo c₀)),
      eFun (gL, gM) (p.1, Fin.castAdd (L_mid c₀) p.2) = gL p := fun gM p => by
    have hInv : eIdx.symm (p.1, Fin.castAdd (L_mid c₀) p.2) = Sum.inl p := by
      apply eIdx.injective; simp [eIdx, finSumFinEquiv_apply_left]
    change (Equiv.sumArrowEquivProdArrow _ _ Bool).symm (gL, gM) (eIdx.symm _) = gL p
    rw [hInv]; rfl
  have hW : ∀ gM : F × Fin (L_mid c₀) → Bool,
      bernWeight (fun _ : F × Fin (L_lo c₀ + L_mid c₀) => p_c c₀) (eFun (gL, gM)) =
      bernWeight (fun _ : F × Fin (L_lo c₀) => p_c c₀) gL *
        bernWeight (fun _ : F × Fin (L_mid c₀) => p_c c₀) gM := fun gM => by
    unfold bernWeight
    rw [← Equiv.prod_comp eIdx, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun xt _ => ?_
      have hE : eFun (gL, gM) (eIdx (Sum.inl xt)) = gL xt := by
        change (Equiv.sumArrowEquivProdArrow _ _ Bool).symm (gL, gM) (eIdx.symm (eIdx (Sum.inl xt))) = gL xt
        rw [Equiv.symm_apply_apply]; rfl
      rw [hE]
    · refine Finset.prod_congr rfl fun xt _ => ?_
      have hE : eFun (gL, gM) (eIdx (Sum.inr xt)) = gM xt := by
        change (Equiv.sumArrowEquivProdArrow _ _ Bool).symm (gL, gM) (eIdx.symm (eIdx (Sum.inr xt))) = gM xt
        rw [Equiv.symm_apply_apply]; rfl
      rw [hE]
  have hEq : ∀ gM : F × Fin (L_mid c₀) → Bool,
      (if P (fun p => eFun (gL, gM) (p.1, Fin.castAdd (L_mid c₀) p.2)) then
        bernWeight (fun _ : F × Fin (L_lo c₀ + L_mid c₀) => p_c c₀) (eFun (gL, gM)) else 0) =
      (if P gL then bernWeight (fun _ : F × Fin (L_lo c₀) => p_c c₀) gL else 0) *
        bernWeight (fun _ : F × Fin (L_mid c₀) => p_c c₀) gM := fun gM => by
    have hFun : (fun p => eFun (gL, gM) (p.1, Fin.castAdd (L_mid c₀) p.2)) = gL := funext (hEvalL gM)
    rw [hFun, hW gM]
    by_cases hP : P gL <;> simp [hP]
  rw [Finset.sum_congr rfl fun gM _ => hEq gM, ← Finset.mul_sum, sum_bernWeight, mul_one]

/-- Exact lower Chernoff tail on `(extractSF L g).length` under `bernProdSpace (fun _ : F × Fin L => p)`! -/
theorem bernGrid_extractSF_lower {F : Type*} [Fintype F] [DecidableEq F]
    (hF : 0 < Fintype.card F) (L : ℕ) {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (a : ℝ) :
    let q_sf : ℝ := (Fintype.card F : ℝ) * (p * (1 - p) ^ (Fintype.card F - 1))
    (bernProdSpace (fun _ : F × Fin L => p) (fun _ => hp0) (fun _ => hp1)).probOf
      (fun g => ((extractSF L g).length : ℝ) ≤ a) ≤
    Real.exp ((Real.exp (-η) - 1) * ((L : ℝ) * q_sf) + η * a) := by
  intro q_sf
  unfold FinProbSpace.probOf bernProdSpace; dsimp only
  have hPart : ∀ g : F × Fin L → Bool,
      (if ((extractSF L g).length : ℝ) ≤ a then bernWeight (fun _ : F × Fin L => p) g else 0) =
      ∑ ξ : Fin L → Bool,
        (if sfTicksOf L g = ξ then bernWeight (fun _ : F × Fin L => p) g else 0) *
          (if bernHitCount Finset.univ ξ ≤ a then (1 : ℝ) else 0) := fun g => by
    rw [Finset.sum_eq_single (sfTicksOf L g)]
    · rw [extractSF_length_eq_bernHitCount L g]; simp only [↓reduceIte]; by_cases h : bernHitCount Finset.univ (sfTicksOf L g) ≤ a <;> simp [h]
    · intro ξ _ hne; rw [ite_eq_right_iff.mpr fun h => (hne h.symm).elim, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Finset.sum_congr rfl fun g _ => hPart g, Finset.sum_comm]
  have hEach : ∀ ξ : Fin L → Bool,
      (∑ g : F × Fin L → Bool,
        (if sfTicksOf L g = ξ then bernWeight (fun _ : F × Fin L => p) g else 0) *
          (if bernHitCount Finset.univ ξ ≤ a then (1 : ℝ) else 0)) =
      bernWeight (fun _ : Fin L => q_sf) ξ * (if bernHitCount Finset.univ ξ ≤ a then (1 : ℝ) else 0) := fun ξ => by
    rw [← Finset.sum_mul, bernGrid_sfTicksOf_marginal_eq hF L hp0 hp1 ξ]
  rw [Finset.sum_congr rfl fun ξ _ => hEach ξ]
  have hQ := sfTickProb_bounds (F := F) hp0 hp1
  have hCh := bernHitCount_chernoff_lower (fun _ : Fin L => q_sf) (fun _ => hQ.1) (fun _ => hQ.2) Finset.univ hη a
  have hSumQ : (∑ _i : Fin L, q_sf) = (L : ℝ) * q_sf := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hSumQ] at hCh
  convert hCh

/-- Exact upper Chernoff tail on `(extractSF L g).length` under `bernProdSpace (fun _ : F × Fin L => p)`! -/
theorem bernGrid_extractSF_upper {F : Type*} [Fintype F] [DecidableEq F]
    (hF : 0 < Fintype.card F) (L : ℕ) {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (a : ℝ) :
    let q_sf : ℝ := (Fintype.card F : ℝ) * (p * (1 - p) ^ (Fintype.card F - 1))
    (bernProdSpace (fun _ : F × Fin L => p) (fun _ => hp0) (fun _ => hp1)).probOf
      (fun g => a ≤ ((extractSF L g).length : ℝ)) ≤
    Real.exp ((Real.exp η - 1) * ((L : ℝ) * q_sf) - η * a) := by
  intro q_sf
  unfold FinProbSpace.probOf bernProdSpace; dsimp only
  have hPart : ∀ g : F × Fin L → Bool,
      (if a ≤ ((extractSF L g).length : ℝ) then bernWeight (fun _ : F × Fin L => p) g else 0) =
      ∑ ξ : Fin L → Bool,
        (if sfTicksOf L g = ξ then bernWeight (fun _ : F × Fin L => p) g else 0) *
          (if a ≤ bernHitCount Finset.univ ξ then (1 : ℝ) else 0) := fun g => by
    rw [Finset.sum_eq_single (sfTicksOf L g)]
    · rw [extractSF_length_eq_bernHitCount L g]; simp only [↓reduceIte]; by_cases h : a ≤ bernHitCount Finset.univ (sfTicksOf L g) <;> simp [h]
    · intro ξ _ hne; rw [ite_eq_right_iff.mpr fun h => (hne h.symm).elim, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Finset.sum_congr rfl fun g _ => hPart g, Finset.sum_comm]
  have hEach : ∀ ξ : Fin L → Bool,
      (∑ g : F × Fin L → Bool,
        (if sfTicksOf L g = ξ then bernWeight (fun _ : F × Fin L => p) g else 0) *
          (if a ≤ bernHitCount Finset.univ ξ then (1 : ℝ) else 0)) =
      bernWeight (fun _ : Fin L => q_sf) ξ * (if a ≤ bernHitCount Finset.univ ξ then (1 : ℝ) else 0) := fun ξ => by
    rw [← Finset.sum_mul, bernGrid_sfTicksOf_marginal_eq hF L hp0 hp1 ξ]
  rw [Finset.sum_congr rfl fun ξ _ => hEach ξ]
  have hQ := sfTickProb_bounds (F := F) hp0 hp1
  have hCh := bernHitCount_chernoff_upper (fun _ : Fin L => q_sf) (fun _ => hQ.1) (fun _ => hQ.2) Finset.univ hη a
  have hSumQ : (∑ _i : Fin L, q_sf) = (L : ℝ) * q_sf := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hSumQ] at hCh
  convert hCh

/-- Exact lower Chernoff tail on `cellVisitCount (fun t => (s.cSeq t).1) c₀.1` under `seqGridProbSpace`! -/
theorem seqGridProbSpace_cSeq_visit_lower {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    (c₀ : {c : C // c ∈ A_win}) {η : ℝ} (hη : 0 ≤ η) (a : ℝ) :
    let μ_c₀ : ℝ := ∑ t : Fin m₁, if c₀.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c₀.1 else 0
    (seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).probOf
        (fun s => (cellVisitCount (fun t => (s.cSeq t).1) c₀.1 : ℝ) ≤ a) ≤
    Real.exp ((Real.exp (-η) - 1) * μ_c₀ + η * a) := by
  intro μ_c₀
  rw [seqGridProbSpace_marginal_base spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
    p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
    (fun _ cs _ _ _ => (cellVisitCount (fun t => (cs t).1) c₀.1 : ℝ) ≤ a)]
  have hThin1 : (∑ th : Fin m₁ → (Fin n × Fin n) → Bool, ∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) = 1 := by
    rw [← Fintype.prod_sum (fun t tc => bernWeight (pThinHi t) tc)]
    exact Finset.prod_eq_one fun t _ => sum_bernWeight _
  have hVDel1 : (∑ vd : Fin m₁ → L_idx → Bool, ∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) = 1 := by
    rw [← Fintype.prod_sum (fun t vc => bernWeight (pVirtDel t) vc)]
    exact Finset.prod_eq_one fun t _ => sum_bernWeight _
  have hVLo1 : (∑ vl : Fin m₁ → L_idx → Bool, ∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) = 1 := by
    rw [← Fintype.prod_sum (fun t vc => bernWeight (pVirtLo t) vc)]
    exact Finset.prod_eq_one fun t _ => sum_bernWeight _
  have hG1 : (∑ g : (c : {c : C // c ∈ A_win}) →
      ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool),
      ∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) = 1 := by
    rw [← Fintype.prod_sum (fun c gc => bernWeight (fun _ => p_c c) gc)]
    exact Finset.prod_eq_one fun c _ => sum_bernWeight _
  have hDropCoins :
      ∀ (g : (c : {c : C // c ∈ A_win}) →
          ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool))
        (cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}),
      (∑ vl : Fin m₁ → L_idx → Bool, ∑ vd : Fin m₁ → L_idx → Bool, ∑ th : Fin m₁ → (Fin n × Fin n) → Bool,
        if (cellVisitCount (fun t => (cs t).1) c₀.1 : ℝ) ≤ a then
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
        else 0) =
      (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
        (if (cellVisitCount (fun t => (cs t).1) c₀.1 : ℝ) ≤ a then
          ∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1 else 0) := by
    intro g cs
    by_cases hA : (cellVisitCount (fun t => (cs t).1) c₀.1 : ℝ) ≤ a
    · simp_rw [ite_eq_left_iff.mpr fun h => absurd hA h]
      have h1 : ∀ vl vd : Fin m₁ → L_idx → Bool,
          (∑ th : Fin m₁ → (Fin n × Fin n) → Bool,
            (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
            (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
            (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
            (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
            (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))) =
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) := fun _ _ => by rw [← Finset.mul_sum, hThin1, mul_one]
      have h2 : ∀ vl : Fin m₁ → L_idx → Bool,
          (∑ vd : Fin m₁ → L_idx → Bool,
            (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
            (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
            (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
            (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t))) =
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) := fun _ => by rw [← Finset.mul_sum, hVDel1, mul_one]
      simp_rw [h1, h2]
      rw [← Finset.mul_sum, hVLo1, mul_one]
    · simp_rw [ite_eq_right_iff.mpr fun h => absurd h hA, Finset.sum_const_zero, mul_zero]
  have hCollapseG :
      (∑ g : (c : {c : C // c ∈ A_win}) →
          ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool),
        ∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
            (if (cellVisitCount (fun t => (cs t).1) c₀.1 : ℝ) ≤ a then
              ∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1 else 0)) =
      ∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
        if (cellVisitCount (fun t => (cs t).1) c₀.1 : ℝ) ≤ a then
          ∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1 else 0 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hG1, one_mul]
  rw [Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun cs _ => hDropCoins g cs, hCollapseG]
  -- Push `cSeq` forward to independent indicators `bits t := decide ((cSeq t).1 = c₀.1)`!
  let pHit : Fin m₁ → ℝ := fun t => if c₀.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c₀.1 else 0
  have hpHit0 : ∀ t, 0 ≤ pHit t := fun t => by
    dsimp only [pHit]; split_ifs with h; exact spec.hp0 _ _ h; exact le_rfl
  have hpHit1 : ∀ t, pHit t ≤ 1 := fun t => by
    dsimp only [pHit]; split_ifs with h
    · rw [← spec.hpSum (k₀ + t.1)]
      exact Finset.single_le_sum (fun c hc => spec.hp0 _ c hc) h
    · exact zero_le_one
  have hCountEq : ∀ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
      (cellVisitCount (fun t => (cs t).1) c₀.1 : ℝ) =
      bernHitCount Finset.univ (fun t => decide ((cs t).1 = c₀.1)) := fun cs => by
    unfold cellVisitCount bernHitCount
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (cs t).1 = c₀.1 <;> simp [bitReal, h]
  have hPart : ∀ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
      (if (cellVisitCount (fun t => (cs t).1) c₀.1 : ℝ) ≤ a then
        ∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1 else 0) =
      ∑ bits : Fin m₁ → Bool,
        (∏ t : Fin m₁, if decide ((cs t).1 = c₀.1) = bits t then spec.pCell (k₀ + t.1) (cs t).1 else 0) *
          (if bernHitCount Finset.univ bits ≤ a then (1 : ℝ) else 0) := fun cs => by
    rw [Finset.sum_eq_single (fun t => decide ((cs t).1 = c₀.1))]
    · rw [hCountEq cs]; simp only [↓reduceIte]; by_cases h : bernHitCount Finset.univ (fun t => decide ((cs t).1 = c₀.1)) ≤ a <;> simp [h]
    · intro bits _ hne
      have hEx : ∃ t, decide ((cs t).1 = c₀.1) ≠ bits t := by
        by_contra hAll; push Not at hAll; exact hne (funext fun t => (hAll t).symm)
      rcases hEx with ⟨t, ht⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right_iff.mpr fun h => (ht h).elim), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Finset.sum_congr rfl fun cs _ => hPart cs, Finset.sum_comm]
  have hEachBits : ∀ bits : Fin m₁ → Bool,
      (∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
        (∏ t : Fin m₁, if decide ((cs t).1 = c₀.1) = bits t then spec.pCell (k₀ + t.1) (cs t).1 else 0) *
          (if bernHitCount Finset.univ bits ≤ a then (1 : ℝ) else 0)) =
      bernWeight pHit bits * (if bernHitCount Finset.univ bits ≤ a then (1 : ℝ) else 0) := by
    intro bits
    rw [← Finset.sum_mul]; congr 1
    rw [← Fintype.prod_sum (fun (t : Fin m₁) (c : {c : C // c ∈ spec.A_cur (k₀ + t.1)}) =>
      if decide (c.1 = c₀.1) = bits t then spec.pCell (k₀ + t.1) c.1 else 0)]
    unfold bernWeight
    refine Finset.prod_congr rfl fun t _ => ?_
    cases hbt : bits t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hSum1 : (∑ c : {c : C // c ∈ spec.A_cur (k₀ + t.1)},
          if decide (c.1 = c₀.1) = false then spec.pCell (k₀ + t.1) c.1 else 0) +
          (∑ c : {c : C // c ∈ spec.A_cur (k₀ + t.1)},
            if decide (c.1 = c₀.1) = true then spec.pCell (k₀ + t.1) c.1 else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        trans (∑ c : {c : C // c ∈ spec.A_cur (k₀ + t.1)}, spec.pCell (k₀ + t.1) c.1)
        · refine Finset.sum_congr rfl fun c _ => by by_cases h : c.1 = c₀.1 <;> simp [h]
        · rw [Finset.sum_coe_sort (spec.A_cur (k₀ + t.1)) (fun c => spec.pCell (k₀ + t.1) c), spec.hpSum]
      have hYes : (∑ c : {c : C // c ∈ spec.A_cur (k₀ + t.1)},
          if decide (c.1 = c₀.1) = true then spec.pCell (k₀ + t.1) c.1 else 0) = pHit t := by
        dsimp only [pHit]
        by_cases hIn : c₀.1 ∈ spec.A_cur (k₀ + t.1)
        · rw [ite_eq_left_iff.mpr fun h => absurd hIn h]
          rw [Finset.sum_eq_single (⟨c₀.1, hIn⟩ : {c : C // c ∈ spec.A_cur (k₀ + t.1)})]
          · simp
          · intro c _ hne; exact ite_eq_right_iff.mpr fun h => by
              have hcEq : c.1 = c₀.1 := decide_eq_true_eq.mp h
              exact (hne (Subtype.ext hcEq)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [ite_eq_right_iff.mpr fun h => absurd h hIn]
          exact Finset.sum_eq_zero fun c _ => ite_eq_right_iff.mpr fun h =>
            (hIn (decide_eq_true_eq.mp h ▸ c.2)).elim
      linarith
    · simp only [↓reduceIte]
      dsimp only [pHit]
      by_cases hIn : c₀.1 ∈ spec.A_cur (k₀ + t.1)
      · rw [ite_eq_left_iff.mpr fun h => absurd hIn h]
        rw [Finset.sum_eq_single (⟨c₀.1, hIn⟩ : {c : C // c ∈ spec.A_cur (k₀ + t.1)})]
        · simp
        · intro c _ hne; exact ite_eq_right_iff.mpr fun h => by
            have hcEq : c.1 = c₀.1 := decide_eq_true_eq.mp h
            exact (hne (Subtype.ext hcEq)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [ite_eq_right_iff.mpr fun h => absurd h hIn]
        exact Finset.sum_eq_zero fun c _ => ite_eq_right_iff.mpr fun h =>
          (hIn (decide_eq_true_eq.mp h ▸ c.2)).elim
  rw [Finset.sum_congr rfl fun bits _ => hEachBits bits]
  convert bernHitCount_chernoff_lower pHit hpHit0 hpHit1 Finset.univ hη a

/-! ### 2. Concrete Coupling Failure Event (`SeqGridFailEvent`) & Exact Closed-Form Bound -/

/-- Step-wise density retention predicate on `[k₀, k₀ + m₁)`. -/
def SeqGridGoodDens {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (k₀ : ℕ) (ρ_min : ℝ) (t : ℕ) (st : FullProcessState n L_idx) : Prop :=
  st.aborted = false ∧ st.openSet ⊆ st₀.openSet ∧
  ∀ c ∈ spec.A_cur (k₀ + t),
    (st.openSet ∩ spec.cellPts c).card ≠ 0 ∧
    ρ_min * ((st₀.openSet ∩ spec.cellPts c).card : ℝ) ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)

/-- Window-wide density retention predicate on a `SeqGridSample`. -/
def SeqGridGoodDensAll {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} (hmLe : m₁ ≤ mFull) {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (ρ_min : ℝ) (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) : Prop :=
  ∀ t : Fin m₁, SeqGridGoodDens spec st₀ k₀ ρ_min t.1
    (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st

/-- The 6-component coupling failure event `SeqGridFailEvent` on `SeqGridSample`. -/
def SeqGridFailEvent {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} (hmLe : m₁ ≤ mFull) {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (ρ_min : ℝ) (D_lo D_hi : {c : C // c ∈ A_win} → ℕ)
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) : Prop :=
  (SeqGridGoodDensAll hmLe ρ_min s ∧ (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = true) ∨
  (∃ c : {c : C // c ∈ A_win}, SeqGridGoodDensAll hmLe ρ_min s ∧
    D_hi c ≤ ((s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c).1) ∨
  (∃ c : {c : C // c ∈ A_win}, (extractSF (L_lo c + L_mid c) (s.grid c)).length < D_hi c) ∨
  (∃ c : {c : C // c ∈ A_win}, cellVisitCount (fun t => (s.cSeq t).1) c.1 < D_lo c) ∨
  (∃ c : {c : C // c ∈ A_win}, D_lo c < (extractSF (L_lo c) (seqGridLeftBlock s.grid c)).length) ∨
  (∃ c : {c : C // c ∈ A_win}, ∃ t : Fin (L_lo c), isMultiFireTick (seqGridLeftBlock s.grid c) t)

/-- **EXACT CLOSED-FORM FAILURE EVENT UPPER BOUND (`seqGridProbSpace_failEvent_prob_le`)**:
    Bounds `ℙ[SeqGridFailEvent]` explicitly across all 6 failure mechanisms using zero unproved claims! -/
theorem seqGridProbSpace_failEvent_prob_le {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (hmLe : m₁ ≤ mFull) (A_win : Finset C)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    {ρ_min : ℝ} (hρ0 : 0 < ρ_min) (hρ1 : ρ_min ≤ 1)
    (D_lo D_hi : {c : C // c ∈ A_win} → ℕ)
    (lam_ptr η_hi η_vis η_lo : {c : C // c ∈ A_win} → ℝ)
    (hLamPtr0 : ∀ c, 0 ≤ lam_ptr c)
    (hDom : ∀ c, (1 - ρ_min) * Real.exp (lam_ptr c) < 1)
    (hEtaHi0 : ∀ c, 0 ≤ η_hi c) (hEtaVis0 : ∀ c, 0 ≤ η_vis c) (hEtaLo0 : ∀ c, 0 ≤ η_lo c) :
    let μ := seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
    let μ_c : {c : C // c ∈ A_win} → ℝ := fun c =>
      ∑ t : Fin m₁, if c.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c.1 else 0
    let q_sf : {c : C // c ∈ A_win} → ℝ := fun c =>
      ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) *
        (p_c c * (1 - p_c c) ^ ((st₀.openSet ∩ spec.cellPts c.1).card - 1))
    let M_geom : {c : C // c ∈ A_win} → ℝ := fun c =>
      (ρ_min * Real.exp (lam_ptr c)) / (1 - (1 - ρ_min) * Real.exp (lam_ptr c))
    μ.probOf (SeqGridFailEvent hmLe ρ_min D_lo D_hi) ≤
      (m₁ : ℝ) * (1 - ρ_min) ^ R_rej +
      (∑ c : {c : C // c ∈ A_win}, Real.exp (-(lam_ptr c) * (D_hi c : ℝ) + (M_geom c - 1) * μ_c c)) +
      (∑ c : {c : C // c ∈ A_win}, Real.exp ((Real.exp (-(η_hi c)) - 1) * (((L_lo c + L_mid c : ℕ) : ℝ) * q_sf c) + η_hi c * (D_hi c : ℝ))) +
      (∑ c : {c : C // c ∈ A_win}, Real.exp ((Real.exp (-(η_vis c)) - 1) * μ_c c + η_vis c * (D_lo c : ℝ))) +
      (∑ c : {c : C // c ∈ A_win}, Real.exp ((Real.exp (η_lo c) - 1) * ((L_lo c : ℝ) * q_sf c) - η_lo c * (D_lo c : ℝ))) +
      (∑ c : {c : C // c ∈ A_win}, (L_lo c : ℝ) * (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) * p_c c) ^ 2) := by
  intro μ μ_c q_sf M_geom
  -- Bound each of the 6 failure disjuncts individually!
  have hF1 : μ.probOf (fun s => SeqGridGoodDensAll hmLe ρ_min s ∧
      (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = true) ≤ (m₁ : ℝ) * (1 - ρ_min) ^ R_rej := by
    have hEq := seqGridProbSpace_seq_marginal_eq spec st₀ R_rej k₀ m₁ mFull hmLe A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
      (fun ω => (ω ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = true ∧
        ∀ t : Fin m₁, SeqGridGoodDens spec st₀ k₀ ρ_min t.1
          (ω ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st)
    have hSwap : μ.probOf (fun s => SeqGridGoodDensAll hmLe ρ_min s ∧
          (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = true) ≤
        μ.probOf (fun s => (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = true ∧
          ∀ t : Fin m₁, SeqGridGoodDens spec st₀ k₀ ρ_min t.1
            (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st) :=
      μ.probOf_mono fun _ ⟨h1, h2⟩ => ⟨h2, h1⟩
    exact le_trans hSwap (hEq ▸ seqRejPathSpace_exhaust_prob_le spec st₀ R_rej k₀ m₁ mFull hmLe A_win hAWin
      (m₁ * R_rej) hρ0.le hρ1)
  have hF2 : μ.probOf (fun s => ∃ c : {c : C // c ∈ A_win}, SeqGridGoodDensAll hmLe ρ_min s ∧
      D_hi c ≤ ((s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c).1) ≤
      ∑ c : {c : C // c ∈ A_win}, Real.exp (-(lam_ptr c) * (D_hi c : ℝ) + (M_geom c - 1) * μ_c c) := by
    refine le_trans (μ.probOf_exists_univ_le _) (Finset.sum_le_sum fun c _ => ?_)
    have hEq := seqGridProbSpace_seq_marginal_eq spec st₀ R_rej k₀ m₁ mFull hmLe A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
      (fun ω => (∀ t : Fin m₁, SeqGridGoodDens spec st₀ k₀ ρ_min t.1
          (ω ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st) ∧
        (D_hi c : ℝ) ≤ (((ω ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c).1 : ℝ))
    have hSub : μ.probOf (fun s => SeqGridGoodDensAll hmLe ρ_min s ∧
          D_hi c ≤ ((s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c).1) ≤
        μ.probOf (fun s => (∀ t : Fin m₁, SeqGridGoodDens spec st₀ k₀ ρ_min t.1
            (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st) ∧
          (D_hi c : ℝ) ≤ (((s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c).1 : ℝ)) :=
      μ.probOf_mono fun _ ⟨h1, h2⟩ => ⟨h1, Nat.cast_le.mpr h2⟩
    exact le_trans hSub (hEq ▸ seqRejPathSpace_ptr_upper_prob_le spec st₀ R_rej k₀ m₁ mFull hmLe A_win hAWin
      (m₁ * R_rej) c hρ0 hρ1 (hLamPtr0 c) (hDom c) (D_hi := (D_hi c : ℝ)))
  have hF3 : μ.probOf (fun s => ∃ c : {c : C // c ∈ A_win},
      (extractSF (L_lo c + L_mid c) (s.grid c)).length < D_hi c) ≤
      ∑ c : {c : C // c ∈ A_win},
        Real.exp ((Real.exp (-(η_hi c)) - 1) * (((L_lo c + L_mid c : ℕ) : ℝ) * q_sf c) + η_hi c * (D_hi c : ℝ)) := by
    refine le_trans (μ.probOf_exists_univ_le _) (Finset.sum_le_sum fun c _ => ?_)
    have hSub : μ.probOf (fun s => (extractSF (L_lo c + L_mid c) (s.grid c)).length < D_hi c) ≤
        μ.probOf (fun s => ((extractSF (L_lo c + L_mid c) (s.grid c)).length : ℝ) ≤ (D_hi c : ℝ)) :=
      μ.probOf_mono fun _ h => Nat.cast_le.mpr h.le
    refine le_trans hSub ?_
    dsimp only [μ]
    rw [seqGridProbSpace_grid_marginal_one spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 c
      (fun gc => ((extractSF (L_lo c + L_mid c) gc).length : ℝ) ≤ (D_hi c : ℝ))]
    have hFPos : 0 < Fintype.card {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} := by
      rw [Fintype.card_coe]; exact (hFNe c.1 c.2).card_pos
    have hCh := bernGrid_extractSF_lower hFPos (L_lo c + L_mid c) (hpc0 c) (hpc1 c) (hEtaHi0 c) (D_hi c : ℝ)
    simpa only [Fintype.card_coe] using hCh
  have hF4 : μ.probOf (fun s => ∃ c : {c : C // c ∈ A_win},
      cellVisitCount (fun t => (s.cSeq t).1) c.1 < D_lo c) ≤
      ∑ c : {c : C // c ∈ A_win}, Real.exp ((Real.exp (-(η_vis c)) - 1) * μ_c c + η_vis c * (D_lo c : ℝ)) := by
    refine le_trans (μ.probOf_exists_univ_le _) (Finset.sum_le_sum fun c _ => ?_)
    have hSub : μ.probOf (fun s => cellVisitCount (fun t => (s.cSeq t).1) c.1 < D_lo c) ≤
        μ.probOf (fun s => (cellVisitCount (fun t => (s.cSeq t).1) c.1 : ℝ) ≤ (D_lo c : ℝ)) :=
      μ.probOf_mono fun _ h => Nat.cast_le.mpr h.le
    refine le_trans hSub ?_
    exact seqGridProbSpace_cSeq_visit_lower spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 c (hEtaVis0 c) (D_lo c : ℝ)
  have hF5 : μ.probOf (fun s => ∃ c : {c : C // c ∈ A_win},
      D_lo c < (extractSF (L_lo c) (seqGridLeftBlock s.grid c)).length) ≤
      ∑ c : {c : C // c ∈ A_win},
        Real.exp ((Real.exp (η_lo c) - 1) * ((L_lo c : ℝ) * q_sf c) - η_lo c * (D_lo c : ℝ)) := by
    refine le_trans (μ.probOf_exists_univ_le _) (Finset.sum_le_sum fun c _ => ?_)
    have hSub : μ.probOf (fun s => D_lo c < (extractSF (L_lo c) (seqGridLeftBlock s.grid c)).length) ≤
        μ.probOf (fun s => (D_lo c : ℝ) ≤ ((extractSF (L_lo c) (seqGridLeftBlock s.grid c)).length : ℝ)) :=
      μ.probOf_mono fun _ h => Nat.cast_le.mpr h.le
    refine le_trans hSub ?_
    dsimp only [μ]
    rw [seqGridProbSpace_gridLeft_marginal_one spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 c
      (fun gc => (D_lo c : ℝ) ≤ ((extractSF (L_lo c) gc).length : ℝ))]
    have hFPos : 0 < Fintype.card {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} := by
      rw [Fintype.card_coe]; exact (hFNe c.1 c.2).card_pos
    have hCh := bernGrid_extractSF_upper hFPos (L_lo c) (hpc0 c) (hpc1 c) (hEtaLo0 c) (D_lo c : ℝ)
    simpa only [Fintype.card_coe] using hCh
  have hF6 : μ.probOf (fun s => ∃ c : {c : C // c ∈ A_win},
      ∃ t : Fin (L_lo c), isMultiFireTick (seqGridLeftBlock s.grid c) t) ≤
      ∑ c : {c : C // c ∈ A_win}, (L_lo c : ℝ) * (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) * p_c c) ^ 2 := by
    refine le_trans (μ.probOf_exists_univ_le _) (Finset.sum_le_sum fun c _ => ?_)
    dsimp only [μ]
    rw [seqGridProbSpace_gridLeft_marginal_one spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 c
      (fun gc => ∃ t : Fin (L_lo c), isMultiFireTick gc t)]
    have hMF := bernGrid_multiFire_prob_le (F := {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
      (L_lo c) (hpc0 c) (hpc1 c)
    simpa only [Fintype.card_coe] using hMF
  -- Union bound over all 6 disjuncts!
  unfold SeqGridFailEvent
  have hU1 := μ.probOf_or_le
    (fun s => SeqGridGoodDensAll hmLe ρ_min s ∧ (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = true)
    (fun s => (∃ c, SeqGridGoodDensAll hmLe ρ_min s ∧ D_hi c ≤ ((s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c).1) ∨
      (∃ c, (extractSF (L_lo c + L_mid c) (s.grid c)).length < D_hi c) ∨
      (∃ c, cellVisitCount (fun t => (s.cSeq t).1) c.1 < D_lo c) ∨
      (∃ c, D_lo c < (extractSF (L_lo c) (seqGridLeftBlock s.grid c)).length) ∨
      (∃ c, ∃ t : Fin (L_lo c), isMultiFireTick (seqGridLeftBlock s.grid c) t))
  have hU2 := μ.probOf_or_le
    (fun s => ∃ c, SeqGridGoodDensAll hmLe ρ_min s ∧ D_hi c ≤ ((s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c).1)
    (fun s => (∃ c, (extractSF (L_lo c + L_mid c) (s.grid c)).length < D_hi c) ∨
      (∃ c, cellVisitCount (fun t => (s.cSeq t).1) c.1 < D_lo c) ∨
      (∃ c, D_lo c < (extractSF (L_lo c) (seqGridLeftBlock s.grid c)).length) ∨
      (∃ c, ∃ t : Fin (L_lo c), isMultiFireTick (seqGridLeftBlock s.grid c) t))
  have hU3 := μ.probOf_or_le
    (fun s => ∃ c, (extractSF (L_lo c + L_mid c) (s.grid c)).length < D_hi c)
    (fun s => (∃ c, cellVisitCount (fun t => (s.cSeq t).1) c.1 < D_lo c) ∨
      (∃ c, D_lo c < (extractSF (L_lo c) (seqGridLeftBlock s.grid c)).length) ∨
      (∃ c, ∃ t : Fin (L_lo c), isMultiFireTick (seqGridLeftBlock s.grid c) t))
  have hU4 := μ.probOf_or_le
    (fun s => ∃ c, cellVisitCount (fun t => (s.cSeq t).1) c.1 < D_lo c)
    (fun s => (∃ c, D_lo c < (extractSF (L_lo c) (seqGridLeftBlock s.grid c)).length) ∨
      (∃ c, ∃ t : Fin (L_lo c), isMultiFireTick (seqGridLeftBlock s.grid c) t))
  have hU5 := μ.probOf_or_le
    (fun s => ∃ c, D_lo c < (extractSF (L_lo c) (seqGridLeftBlock s.grid c)).length)
    (fun s => ∃ c, ∃ t : Fin (L_lo c), isMultiFireTick (seqGridLeftBlock s.grid c) t)
  linarith

/-! ### 3. Master 6-Way Deterministic Sandwich Theorem (`seqGridSample_deterministic_sandwich`) -/

/-- Upper active placement set `PlacedHi s`: sites in `st₀.openSet ∩ cellPts c` firing in `s.grid c`. -/
def SeqGridPlacedHi {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun x =>
    ∃ (c : {c : C // c ∈ A_win}) (hx : x ∈ st₀.openSet ∩ spec.cellPts c.1),
      seqGridPiHi s (Sum.inl ⟨c, ⟨x, hx⟩⟩) = true

/-- Upper Band-1 line hit witness: either a real placement in `SeqGridPlacedHi s ∩ linePts l`
    or a step-indexed upper virtual coin `virtLo t l || virtDel t l` at step `t : Fin m₁`. -/
def SeqGridLineWitnessHi {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    (l : L_idx) : (Fin n × Fin n) ⊕ Fin m₁ → Prop
  | Sum.inl w => w ∈ spec.linePts l ∧ w ∈ SeqGridPlacedHi s
  | Sum.inr t => seqGridPiHi s (Sum.inr (Sum.inl ⟨t, l⟩)) = true

/-- Exact 5-way external upper deletion event `SeqGridDeletedExternally s x` (excluding self-placement `x`
    from EVERY geometric and Band-1 witness; pure monotone degree-`≤ 2` event in `(X_hi, virtHi, thinHi)`). -/
def SeqGridDeletedExternally {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    (placedK : Finset (Fin n × Fin n))
    (x : Fin n × Fin n) : Prop :=
  (∃ u ∈ st₀.placed, ∃ w ∈ SeqGridPlacedHi s, w ∈ placedK ∧ u ≠ x ∧ w ≠ x ∧ Collinear (toZ u) (toZ w) (toZ x)) ∨
  (∃ w₁ ∈ SeqGridPlacedHi s, ∃ w₂ ∈ SeqGridPlacedHi s, w₁ ∈ placedK ∧ w₂ ∈ placedK ∧
    w₁ ≠ w₂ ∧ w₁ ≠ x ∧ w₂ ≠ x ∧ Collinear (toZ w₁) (toZ w₂) (toZ x)) ∨
  (∃ l : L_idx, x ∈ spec.linePts l ∧ st₀.lineState l = 1 ∧
    ∃ a : (Fin n × Fin n) ⊕ Fin m₁, a ≠ Sum.inl x ∧ SeqGridLineWitnessHi s l a) ∨
  (∃ l : L_idx, x ∈ spec.linePts l ∧ st₀.lineState l = 0 ∧
    ∃ a b : (Fin n × Fin n) ⊕ Fin m₁, a ≠ b ∧ a ≠ Sum.inl x ∧ b ≠ Sum.inl x ∧
      SeqGridLineWitnessHi s l a ∧ SeqGridLineWitnessHi s l b) ∨
  seqGridPiHi s (Sum.inr (Sum.inr x)) = true

/-- Exact 6-way upper deletion event `SeqGridDeletedByUpper s x` (pure monotone degree-`≤ 2` event
    in `(X_hi, virtHi, thinHi)`). -/
def SeqGridDeletedByUpper {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    (x : Fin n × Fin n) : Prop :=
  x ∈ SeqGridPlacedHi s ∨
  (∃ u ∈ st₀.placed, ∃ w ∈ SeqGridPlacedHi s, Collinear (toZ u) (toZ w) (toZ x)) ∨
  (∃ w₁ ∈ SeqGridPlacedHi s, ∃ w₂ ∈ SeqGridPlacedHi s, w₁ ≠ w₂ ∧ Collinear (toZ w₁) (toZ w₂) (toZ x)) ∨
  (∃ l : L_idx, x ∈ spec.linePts l ∧ st₀.lineState l = 1 ∧
    ∃ a : (Fin n × Fin n) ⊕ Fin m₁, SeqGridLineWitnessHi s l a) ∨
  (∃ l : L_idx, x ∈ spec.linePts l ∧ st₀.lineState l = 0 ∧
    ∃ a b : (Fin n × Fin n) ⊕ Fin m₁, a ≠ b ∧
      SeqGridLineWitnessHi s l a ∧ SeqGridLineWitnessHi s l b) ∨
  seqGridPiHi s (Sum.inr (Sum.inr x)) = true

/-- Helper: positive `seqGridProbSpace.prob s` implies `s.ω_seq 0 = initSeqRejState st₀` and every
    window transition weight `t : Fin m₁` is strictly positive! -/
lemma seqGridProbSpace_prob_pos_steps {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} (hmLe : m₁ ≤ mFull) {A_win : Finset C}
    {hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win}
    {hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    {p_c : {c : C // c ∈ A_win} → ℝ} {hpc0 : ∀ c, 0 ≤ p_c c} {hpc1 : ∀ c, p_c c ≤ 1}
    {pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ}
    {hlo0 : ∀ t l, 0 ≤ pVirtLo t l} {hlo1 : ∀ t l, pVirtLo t l ≤ 1}
    {hdel0 : ∀ t l, 0 ≤ pVirtDel t l} {hdel1 : ∀ t l, pVirtDel t l ≤ 1}
    {pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ}
    {ht0 : ∀ t v, 0 ≤ pThinHi t v} {ht1 : ∀ t v, pThinHi t v ≤ 1}
    {s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid}
    (hPos : 0 < (seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).prob s) :
    s.ω_seq 0 = initSeqRejState st₀ ∧
    ∀ t : Fin m₁,
      0 < (seqRejGivenKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej)
            pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0
            (seqGridStream s) s.cSeq s.virtLo s.virtDel s.thinHi).trans t.1
            (s.ω_seq ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩)
            (s.ω_seq ⟨t.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le t.2 hmLe)⟩) := by
  let K := seqRejGivenKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej)
    pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0
    (seqGridStream s) s.cSeq s.virtLo s.virtDel s.thinHi
  have hPWPos : 0 < pathWeight K (initSeqRejState st₀) mFull s.ω_seq := by
    by_contra hLe
    have hZ : pathWeight K (initSeqRejState st₀) mFull s.ω_seq = 0 :=
      le_antisymm (not_lt.mp hLe) (pathWeight_nonneg _ _ _ _)
    unfold seqGridProbSpace at hPos; dsimp only at hPos
    change _ * pathWeight K (initSeqRejState st₀) mFull s.ω_seq > 0 at hPos
    rw [hZ, mul_zero] at hPos; linarith
  unfold pathWeight at hPWPos
  have hInit : s.ω_seq 0 = initSeqRejState st₀ := by
    by_contra hNe
    rw [ite_eq_right_iff.mpr fun h => absurd h hNe, zero_mul] at hPWPos; linarith
  refine ⟨hInit, fun t => ?_⟩
  by_contra hLe
  have hZ : K.trans t.1 (s.ω_seq ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩)
      (s.ω_seq ⟨t.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le t.2 hmLe)⟩) = 0 :=
    le_antisymm (not_lt.mp hLe) (K.nonneg _ _ _)
  let tFull : Fin mFull := ⟨t.1, lt_of_lt_of_le t.2 hmLe⟩
  have hProd0 : (∏ k : Fin mFull, K.trans k.1 (s.ω_seq k.castSucc) (s.ω_seq k.succ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ tFull) hZ
  rw [hProd0, mul_zero] at hPWPos; linarith

/-- **MASTER 6-WAY DETERMINISTIC SANDWICH ON `seqGridProbSpace` (`seqGridSample_deterministic_sandwich`)**:
    Proves all 5 exact window inclusions (placed upper bound, open monotonicity, `X_lo` lower
    containment, two-sided Band-1 line-state witnesses with 2 distinct witnesses for `0 → 2`, and
    the 6-way deletion witness) deterministically on every positive-probability non-failed sample! -/
theorem seqGridSample_deterministic_sandwich {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} (hmLe : m₁ ≤ mFull) (hRPos : 1 ≤ R_rej) {A_win : Finset C}
    {hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win}
    {hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    {p_c : {c : C // c ∈ A_win} → ℝ} {hpc0 : ∀ c, 0 ≤ p_c c} {hpc1 : ∀ c, p_c c ≤ 1}
    {pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ}
    {hlo0 : ∀ t l, 0 ≤ pVirtLo t l} {hlo1 : ∀ t l, pVirtLo t l ≤ 1}
    {hdel0 : ∀ t l, 0 ≤ pVirtDel t l} {hdel1 : ∀ t l, pVirtDel t l ≤ 1}
    {pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ}
    {ht0 : ∀ t v, 0 ≤ pThinHi t v} {ht1 : ∀ t v, pThinHi t v ≤ 1}
    {ρ_min : ℝ} {D_lo D_hi : {c : C // c ∈ A_win} → ℕ}
    {s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid}
    (hPos : 0 < (seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).prob s)
    (hGood : SeqGridGoodDensAll hmLe ρ_min s)
    (hNotFail : ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s)
    (hVirtEnv : ∀ (t : Fin m₁) (l : L_idx),
      (((s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st.lineState l).1 < 2) →
      pVirtLo t l ≤ pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ∧
      pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ≤
        1 - (1 - pVirtLo t l) * (1 - pVirtDel t l))
    (hThinEnv : ∀ (t : Fin m₁) (v : Fin n × Fin n),
      pThinOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st v ≤ pThinHi t v) :
    let stAt : (k : ℕ) → k ≤ m₁ → FullProcessState n L_idx :=
      fun k hk => (s.ω_seq ⟨k, Nat.lt_succ_of_le (le_trans hk hmLe)⟩).st
    -- (1) Upper placement containment
    (∀ k (hk : k ≤ m₁), (stAt k hk).placed ⊆ st₀.placed ∪ SeqGridPlacedHi s) ∧
    -- (2) Open sets shrinking
    (∀ k₁ k₂ (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ m₁), (stAt k₂ h2).openSet ⊆ (stAt k₁ (le_trans h12 h2)).openSet) ∧
    -- (3) Exact lower placement containment (`X_lo \ Deleted ⊆ placed_{m₁}`)
    (∀ (c : {c : C // c ∈ A_win}) (x : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
      seqGridPiLo s (Sum.inl (Sum.inl ⟨c, x⟩)) = true →
      x.1 ∈ (stAt m₁ le_rfl).placed ∨ x.1 ∉ (stAt m₁ le_rfl).openSet) ∧
    -- (4) Exact two-sided Band-1 line-state witnesses
    (∀ (l : L_idx),
      (∀ k (hk : k ≤ m₁), (st₀.lineState l).1 ≤ ((stAt k hk).lineState l).1) ∧
      ((∃ t : Fin m₁, seqGridPiLo s (Sum.inr (Sum.inl (Sum.inl ⟨t, l⟩))) = true) →
        min 2 ((st₀.lineState l).1 + 1) ≤ ((stAt m₁ le_rfl).lineState l).1) ∧
      (∀ k (hk : k ≤ m₁), (st₀.lineState l).1 < ((stAt k hk).lineState l).1 →
        ∃ a : (Fin n × Fin n) ⊕ Fin m₁, SeqGridLineWitnessHi s l a ∧
          (∀ w, a = Sum.inl w → w ∈ (stAt k hk).placed)) ∧
      (∀ k (hk : k ≤ m₁), st₀.lineState l = 0 → (stAt k hk).lineState l = 2 →
        ∃ a b : (Fin n × Fin n) ⊕ Fin m₁, a ≠ b ∧
          SeqGridLineWitnessHi s l a ∧ SeqGridLineWitnessHi s l b ∧
          (∀ w, a = Sum.inl w → w ∈ (stAt k hk).placed) ∧
          (∀ w, b = Sum.inl w → w ∈ (stAt k hk).placed))) ∧
    -- (5) Exact 6-way upper deletion witness
    (∀ k (hk : k ≤ m₁), ∀ x ∈ st₀.openSet, x ∉ (stAt k hk).openSet → SeqGridDeletedByUpper s x) ∧
    -- (6) Exact 5-way external upper deletion witness (excluding self-placement when `x ∉ placed_k`)
    (∀ k (hk : k ≤ m₁), ∀ x ∈ st₀.openSet, x ∉ (stAt k hk).openSet → x ∉ (stAt k hk).placed →
      SeqGridDeletedExternally s (stAt k hk).placed x) ∧
    -- (7) Real placement on a Band-1 line bumps `lineState l` by at least 1 (capped at 2)!
    (∀ (l : L_idx) (x : Fin n × Fin n),
      x ∈ spec.linePts l → x ∉ st₀.placed → x ∈ (stAt m₁ le_rfl).placed →
      min 2 ((st₀.lineState l).1 + 1) ≤ ((stAt m₁ le_rfl).lineState l).1) := by
  intro stAt
  -- Unpack `¬ SeqGridFailEvent` into the 6 concrete bounds!
  have hNotF1 : (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = false := by
    cases hEx : (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust
    · rfl
    · exfalso; exact hNotFail (Or.inl ⟨hGood, hEx⟩)
  have hNotF2 : ∀ c : {c : C // c ∈ A_win}, ((s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c).1 < D_hi c := fun c => by
    by_contra hGe; exact hNotFail (Or.inr (Or.inl ⟨c, hGood, not_lt.mp hGe⟩))
  have hNotF3 : ∀ c : {c : C // c ∈ A_win}, D_hi c ≤ (extractSF (L_lo c + L_mid c) (s.grid c)).length := fun c => by
    by_contra hLt; exact hNotFail (Or.inr (Or.inr (Or.inl ⟨c, not_le.mp hLt⟩)))
  have hNotF4 : ∀ c : {c : C // c ∈ A_win}, D_lo c ≤ cellVisitCount (fun t => (s.cSeq t).1) c.1 := fun c => by
    by_contra hLt; exact hNotFail (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, not_le.mp hLt⟩))))
  have hNotF5 : ∀ c : {c : C // c ∈ A_win}, (extractSF (L_lo c) (seqGridLeftBlock s.grid c)).length ≤ D_lo c := fun c => by
    by_contra hGt; exact hNotFail (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, not_le.mp hGt⟩)))))
  have hNotF6 : ∀ c : {c : C // c ∈ A_win}, ∀ t : Fin (L_lo c), ¬ isMultiFireTick (seqGridLeftBlock s.grid c) t :=
    fun c t hMF => hNotFail (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, t, hMF⟩)))))
  rcases seqGridProbSpace_prob_pos_steps hmLe hPos with ⟨hInit, hStepPos⟩
  -- Step 1: Extract exact `seqPick` + `coinStepWeightGiven` structure at every step `t : Fin m₁`!
  have hStepRaw : ∀ t : Fin m₁,
      let aug := s.ω_seq ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩
      let next := s.ω_seq ⟨t.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le t.2 hmLe)⟩
      let cAct : {c : C // c ∈ A_win} := ⟨(s.cSeq t).1, hAWin t (s.cSeq t).2⟩
      let res := seqPick spec st₀ A_win (m₁ * R_rej) cAct (seqGridStream s cAct)
        (aug.st.openSet ∩ spec.cellPts cAct.1) R_rej aug.ptr aug.anyExhaust
      next.ptr = res.2.1 ∧ next.anyExhaust = res.2.2 ∧
      (∀ w, res.1 = some w →
        ∃ (vc : L_idx → Bool) (tc : (Fin n × Fin n) → Bool),
          next.st = stepFromCoins spec.linePts aug.st w vc tc ∧
          (∀ l, (aug.st.lineState l).1 < 2 → s.virtLo t l = true → vc l = true) ∧
          (∀ l, (aug.st.lineState l).1 < 2 → vc l = true → s.virtLo t l = true ∨ s.virtDel t l = true) ∧
          (∀ v, tc v = true → s.thinHi t v = true)) := by
    intro t aug next cAct res
    have hGt := hStepPos t
    have hGtD := hGood t
    have hGCond : aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
        (∀ c ∈ spec.A_cur (k₀ + t.1), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0) :=
      ⟨hGtD.1, hGtD.2.1, fun c hc => (hGtD.2.2 c hc).1⟩
    dsimp only [seqRejGivenKernel] at hGt
    simp only [t.2, ↓reduceDIte] at hGt
    rw [ite_eq_left_iff.mpr fun h => absurd hGCond h] at hGt
    unfold seqRejDrawTransGiven at hGt
    have hResEq : seqPick spec st₀ A_win (m₁ * R_rej) cAct (seqGridStream s cAct)
        (aug.st.openSet ∩ spec.cellPts cAct.1) R_rej aug.ptr aug.anyExhaust = res := rfl
    rcases hPick : res with ⟨opt, ptr_out, ex_out⟩
    rw [hResEq, hPick] at hGt
    cases opt with
    | none =>
      dsimp only at hGt
      have hEq : next.ptr = ptr_out ∧ next.anyExhaust = ex_out := by
        by_contra hNe; rw [ite_eq_right_iff.mpr fun h => absurd h hNe] at hGt; linarith
      exact ⟨hEq.1, hEq.2, fun _ hSome => by cases hSome⟩
    | some w₀ =>
      dsimp only at hGt
      have hEq : next.ptr = ptr_out ∧ next.anyExhaust = ex_out := by
        by_contra hNe; rw [ite_eq_right_iff.mpr fun h => absurd h hNe] at hGt; linarith
      rw [ite_eq_left_iff.mpr fun h => absurd hEq h] at hGt
      refine ⟨hEq.1, hEq.2, fun w hw => ?_⟩
      injection hw with hwEq; subst hwEq
      rcases coinStepWeightGiven_pos_witness spec (k₀ + t.1) aug.st
          (hlo0 t) (hlo1 t) (hdel0 t) (hdel1 t) (ht0 t)
          (s.virtLo t) (s.virtDel t) (s.thinHi t) w₀ next.st hGt with ⟨vc, tc, hVcPos, hTcPos, hStEq⟩
      refine ⟨vc, tc, hStEq, ?_, ?_, ?_⟩
      · intro l hLt2 hLo
        exact (condBernBitWeight2_sandwich_of_pos (hVirtEnv t l hLt2).1 (hVirtEnv t l hLt2).2 (hVcPos l)).1 hLo
      · intro l hLt2 hVc
        have hOr := (condBernBitWeight2_sandwich_of_pos (hVirtEnv t l hLt2).1 (hVirtEnv t l hLt2).2 (hVcPos l)).2 hVc
        exact Bool.or_eq_true_iff.mp hOr
      · intro v hTc
        exact condBernBitWeight_mono_of_pos (hThinEnv t v) (hTcPos v) hTc
  -- Step 2: Pointer monotonicity, pointer upper bound `≤ k * R_rej`, and `anyExhaust = false` at EVERY `k ≤ m₁`!
  have hPtrMono : ∀ k₁ k₂ (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ m₁) (c : {c : C // c ∈ A_win}),
      ((s.ω_seq ⟨k₁, Nat.lt_succ_of_le (le_trans (le_trans h12 h2) hmLe)⟩).ptr c).1 ≤
      ((s.ω_seq ⟨k₂, Nat.lt_succ_of_le (le_trans h2 hmLe)⟩).ptr c).1 := by
    intro k₁ k₂ h12 h2 c
    induction k₂ with
    | zero =>
      have hk1 : k₁ = 0 := Nat.eq_zero_of_le_zero h12
      subst hk1; exact le_rfl
    | succ k ih =>
      by_cases hEq : k₁ = k + 1
      · subst hEq; exact le_rfl
      · have h1k : k₁ ≤ k := by omega
        have hkLt : k < m₁ := Nat.lt_of_succ_le h2
        have hStep := (hStepRaw ⟨k, hkLt⟩).1
        refine le_trans (ih h1k hkLt.le) ?_
        rw [hStep]
        exact seqPick_ptr_mono spec st₀ A_win (m₁ * R_rej) _ _ _ R_rej _ _ c
  have hPtrLeMul : ∀ k (hk : k ≤ m₁) (c : {c : C // c ∈ A_win}),
      ((s.ω_seq ⟨k, Nat.lt_succ_of_le (le_trans hk hmLe)⟩).ptr c).1 ≤ k * R_rej := by
    intro k hk c
    induction k with
    | zero =>
      have h0 : (⟨0, Nat.lt_succ_of_le (le_trans hk hmLe)⟩ : Fin (mFull + 1)) = 0 := rfl
      rw [h0, hInit]; simp [initSeqRejState]
    | succ k ih =>
      have hkLt : k < m₁ := Nat.lt_of_succ_le hk
      have hStep := (hStepRaw ⟨k, hkLt⟩).1
      rw [hStep]
      have hLe := seqPick_ptr_le_add spec st₀ A_win (m₁ * R_rej)
        ⟨(s.cSeq ⟨k, hkLt⟩).1, hAWin ⟨k, hkLt⟩ (s.cSeq ⟨k, hkLt⟩).2⟩
        (seqGridStream s ⟨(s.cSeq ⟨k, hkLt⟩).1, hAWin ⟨k, hkLt⟩ (s.cSeq ⟨k, hkLt⟩).2⟩)
        ((s.ω_seq ⟨k, Nat.lt_succ_of_le (le_trans hkLt.le hmLe)⟩).st.openSet ∩ spec.cellPts (s.cSeq ⟨k, hkLt⟩).1)
        R_rej
        (s.ω_seq ⟨k, Nat.lt_succ_of_le (le_trans hkLt.le hmLe)⟩).ptr
        (s.ω_seq ⟨k, Nat.lt_succ_of_le (le_trans hkLt.le hmLe)⟩).anyExhaust c
      have hPrev := ih hkLt.le
      rw [Nat.succ_mul]
      dsimp only at hLe ⊢
      split_ifs at hLe <;> omega
  have hExMono : ∀ k₁ k₂ (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ m₁),
      (s.ω_seq ⟨k₁, Nat.lt_succ_of_le (le_trans (le_trans h12 h2) hmLe)⟩).anyExhaust = true →
      (s.ω_seq ⟨k₂, Nat.lt_succ_of_le (le_trans h2 hmLe)⟩).anyExhaust = true := by
    intro k₁ k₂ h12 h2 hEx
    induction k₂ with
    | zero =>
      have hk1 : k₁ = 0 := Nat.eq_zero_of_le_zero h12
      subst hk1; exact hEx
    | succ k ih =>
      by_cases hEq : k₁ = k + 1
      · subst hEq; exact hEx
      · have hkLt : k < m₁ := Nat.lt_of_succ_le h2
        have hStep := (hStepRaw ⟨k, hkLt⟩).2.1
        rw [hStep]
        exact seqPick_ex_mono spec st₀ A_win (m₁ * R_rej) _ _ _ R_rej _ _ (ih (by omega) hkLt.le hEx)
  have hExFalse : ∀ k (hk : k ≤ m₁),
      (s.ω_seq ⟨k, Nat.lt_succ_of_le (le_trans hk hmLe)⟩).anyExhaust = false := fun k hk => by
    cases h : (s.ω_seq ⟨k, Nat.lt_succ_of_le (le_trans hk hmLe)⟩).anyExhaust
    · rfl
    · exfalso; have hM := hExMono k m₁ hk le_rfl h; rw [hNotF1] at hM; cases hM
  -- Step 3: At every step `t : Fin m₁`, `seqPick` succeeds (`some w_t`), with `w_t ∈ PlacedHi s`!
  have hStepSome : ∀ t : Fin m₁,
      let aug := s.ω_seq ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩
      let next := s.ω_seq ⟨t.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le t.2 hmLe)⟩
      let cAct : {c : C // c ∈ A_win} := ⟨(s.cSeq t).1, hAWin t (s.cSeq t).2⟩
      ∃ (w : Fin n × Fin n) (vc : L_idx → Bool) (tc : (Fin n × Fin n) → Bool),
        (seqPick spec st₀ A_win (m₁ * R_rej) cAct (seqGridStream s cAct)
          (aug.st.openSet ∩ spec.cellPts cAct.1) R_rej aug.ptr aug.anyExhaust).1 = some w ∧
        w ∈ aug.st.openSet ∩ spec.cellPts cAct.1 ∧
        w ∈ SeqGridPlacedHi s ∧
        next.st = stepFromCoins spec.linePts aug.st w vc tc ∧
        (∀ l, (aug.st.lineState l).1 < 2 → s.virtLo t l = true → vc l = true) ∧
        (∀ l, (aug.st.lineState l).1 < 2 → vc l = true → s.virtLo t l = true ∨ s.virtDel t l = true) ∧
        (∀ v, tc v = true → s.thinHi t v = true) := by
    intro t aug next cAct
    have hRaw := hStepRaw t
    set res := seqPick spec st₀ A_win (m₁ * R_rej) cAct (seqGridStream s cAct)
      (aug.st.openSet ∩ spec.cellPts cAct.1) R_rej aug.ptr aug.anyExhaust
    cases hOpt : res.1 with
    | none =>
      exfalso
      have hExT := seqPick_none_implies_exhaust spec st₀ A_win (m₁ * R_rej) cAct _ _ R_rej _ _ hOpt
      have hExN : next.anyExhaust = true := hRaw.2.1.trans hExT
      have hExF := hExFalse (t.1 + 1) t.2
      rw [hExN] at hExF; cases hExF
    | some w =>
      rcases hRaw.2.2 w hOpt with ⟨vc, tc, hStEq, hVLo, hVHi, hTHi⟩
      rcases seqPick_some_witness spec st₀ A_win (m₁ * R_rej) cAct _ _ R_rej _ _ hOpt with
        ⟨hwV, i, _, hiLt, hiEq⟩
      have hwPlHi : w ∈ SeqGridPlacedHi s := by
        have hwF : w ∈ st₀.openSet ∩ spec.cellPts cAct.1 :=
          Finset.inter_subset_inter_right (hGood t).2.1 hwV
        have hiLtM1 : i.1 < ((s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr cAct).1 :=
          lt_of_lt_of_le (by rwa [← hRaw.1] at hiLt) (hPtrMono (t.1 + 1) m₁ t.2 le_rfl cAct)
        have hiLtSF : i.1 < (extractSF (L_lo cAct + L_mid cAct) (s.grid cAct)).length :=
          lt_of_lt_of_le (lt_trans hiLtM1 (hNotF2 cAct)) (hNotF3 cAct)
        have hFire := streamOf_fires_of_lt_length (fb := s.fb cAct) hiLtSF
        have hStmEq : streamOf (L_lo cAct + L_mid cAct) (m₁ * R_rej) (s.grid cAct) (s.fb cAct) i = ⟨w, hwF⟩ :=
          Subtype.ext hiEq
        rw [hStmEq] at hFire
        unfold SeqGridPlacedHi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, cAct, hwF, ?_⟩
        unfold seqGridPiHi
        exact decide_eq_true_eq.mpr hFire
      exact ⟨w, vc, tc, rfl, hwV, hwPlHi, hStEq, hVLo, hVHi, hTHi⟩
  -- Helper: `cellVisitCount c ≤ (ptr_{m₁} c).1`!
  have hVisitLePtr : ∀ c : {c : C // c ∈ A_win},
      cellVisitCount (fun t => (s.cSeq t).1) c.1 ≤
      ((s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c).1 := by
    intro c
    suffices hGen : ∀ k (hk : k ≤ m₁),
        ((Finset.univ : Finset (Fin m₁)).filter fun t => t.1 < k ∧ (s.cSeq t).1 = c.1).card ≤
        ((s.ω_seq ⟨k, Nat.lt_succ_of_le (le_trans hk hmLe)⟩).ptr c).1 by
      have hEqSet : (Finset.univ : Finset (Fin m₁)).filter (fun t => (s.cSeq t).1 = c.1) =
          (Finset.univ : Finset (Fin m₁)).filter (fun t => t.1 < m₁ ∧ (s.cSeq t).1 = c.1) := by
        ext t; simp
      unfold cellVisitCount; rw [hEqSet]; exact hGen m₁ le_rfl
    intro k hk
    induction k with
    | zero =>
      have hEmp : ((Finset.univ : Finset (Fin m₁)).filter fun t => t.1 < 0 ∧ (s.cSeq t).1 = c.1) = ∅ := by
        ext t; simp
      rw [hEmp, Finset.card_empty]; exact Nat.zero_le _
    | succ k ih =>
      have hkLt : k < m₁ := Nat.lt_of_succ_le hk
      let tk : Fin m₁ := ⟨k, hkLt⟩
      have hSplit : ((Finset.univ : Finset (Fin m₁)).filter fun t => t.1 < k + 1 ∧ (s.cSeq t).1 = c.1) =
          ((Finset.univ : Finset (Fin m₁)).filter fun t => t.1 < k ∧ (s.cSeq t).1 = c.1) ∪
          (if (s.cSeq tk).1 = c.1 then {tk} else ∅) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hC : (s.cSeq tk).1 = c.1
        · simp only [hC, ↓reduceIte, Finset.mem_singleton]
          constructor
          · rintro ⟨htLt, htC⟩
            by_cases hEq : t.1 = k
            · right; exact Fin.ext hEq
            · left; exact ⟨by omega, htC⟩
          · rintro (⟨htLt, htC⟩ | rfl)
            · exact ⟨by omega, htC⟩
            · exact ⟨by dsimp only [tk]; omega, hC⟩
        · simp only [hC, ↓reduceIte, Finset.notMem_empty, or_false]
          constructor
          · rintro ⟨htLt, htC⟩
            refine ⟨?_, htC⟩
            have hNe : t ≠ tk := fun h => hC (h ▸ htC)
            have hNeV : t.1 ≠ k := fun h => hNe (Fin.ext h)
            omega
          · rintro ⟨htLt, htC⟩; exact ⟨by omega, htC⟩
      rw [hSplit]
      have hStep := (hStepRaw tk).1
      by_cases hC : (s.cSeq tk).1 = c.1
      · simp only [hC, ↓reduceIte]
        have hCardLe : (((Finset.univ : Finset (Fin m₁)).filter fun t => t.1 < k ∧ (s.cSeq t).1 = c.1) ∪ {tk}).card ≤
            ((Finset.univ : Finset (Fin m₁)).filter fun t => t.1 < k ∧ (s.cSeq t).1 = c.1).card + 1 :=
          le_trans (Finset.card_union_le _ _) (by simp)
        refine le_trans hCardLe ?_
        rw [hStep]
        have hcActEq : (⟨(s.cSeq tk).1, hAWin tk (s.cSeq tk).2⟩ : {c : C // c ∈ A_win}) = c := Subtype.ext hC
        have hPtrLt : ((s.ω_seq ⟨k, Nat.lt_succ_of_le (le_trans hkLt.le hmLe)⟩).ptr c).1 < m₁ * R_rej := by
          have h1 := hPtrLeMul k hkLt.le c
          have h2 : (k + 1) * R_rej ≤ m₁ * R_rej := Nat.mul_le_mul_right R_rej hk
          rw [Nat.succ_mul] at h2; omega
        have hSucc := seqPick_ptr_succ_of_pos spec st₀ A_win (m₁ * R_rej) c (seqGridStream s c)
          ((s.ω_seq ⟨k, Nat.lt_succ_of_le (le_trans hkLt.le hmLe)⟩).st.openSet ∩ spec.cellPts c.1) hRPos
          (s.ω_seq ⟨k, Nat.lt_succ_of_le (le_trans hkLt.le hmLe)⟩).ptr
          (s.ω_seq ⟨k, Nat.lt_succ_of_le (le_trans hkLt.le hmLe)⟩).anyExhaust hPtrLt
        have hPrev := ih hkLt.le
        rw [hcActEq]
        exact le_trans (Nat.add_le_add_right hPrev 1) hSucc
      · simp only [hC, ↓reduceIte, Finset.union_empty]
        exact le_trans (ih hkLt.le) (hPtrMono k (k + 1) (Nat.le_succ k) hk c)
  -- Helper: `(stAt k hk).placed` monotonicity and `(2)` open shrinking!
  have hPlacedMono : ∀ k₁ k₂ (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ m₁),
      (stAt k₁ (le_trans h12 h2)).placed ⊆ (stAt k₂ h2).placed := by
    intro k₁ k₂ h12 h2
    induction k₂ with
    | zero => have hk1 : k₁ = 0 := Nat.eq_zero_of_le_zero h12; subst hk1; exact Finset.Subset.refl _
    | succ k ih =>
      by_cases hEq : k₁ = k + 1
      · subst hEq; exact Finset.Subset.refl _
      · have hkLt : k < m₁ := Nat.lt_of_succ_le h2
        rcases hStepSome ⟨k, hkLt⟩ with ⟨w, vc, tc, _, _, _, hStEq, _, _, _⟩
        refine Finset.Subset.trans (ih (by omega) hkLt.le) ?_
        show (stAt k hkLt.le).placed ⊆ (stAt (k + 1) h2).placed
        dsimp only [stAt]; rw [hStEq]; unfold stepFromCoins; dsimp only
        exact Finset.subset_insert w _
  have hOpenShrink : ∀ k₁ k₂ (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ m₁),
      (stAt k₂ h2).openSet ⊆ (stAt k₁ (le_trans h12 h2)).openSet := by
    intro k₁ k₂ h12 h2
    induction k₂ with
    | zero => have hk1 : k₁ = 0 := Nat.eq_zero_of_le_zero h12; subst hk1; exact Finset.Subset.refl _
    | succ k ih =>
      by_cases hEq : k₁ = k + 1
      · subst hEq; exact Finset.Subset.refl _
      · have hkLt : k < m₁ := Nat.lt_of_succ_le h2
        rcases hStepSome ⟨k, hkLt⟩ with ⟨w, vc, tc, _, _, _, hStEq, _, _, _⟩
        refine Finset.Subset.trans ?_ (ih (by omega) hkLt.le)
        intro x hx
        dsimp only [stAt] at hx ⊢; rw [hStEq] at hx; unfold stepFromCoins at hx; dsimp only at hx
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
  -- (1) Upper placement containment!
  have hGoal1 : ∀ k (hk : k ≤ m₁), (stAt k hk).placed ⊆ st₀.placed ∪ SeqGridPlacedHi s := by
    intro k hk
    induction k with
    | zero =>
      dsimp only [stAt]
      have h0 : (⟨0, Nat.lt_succ_of_le (le_trans hk hmLe)⟩ : Fin (mFull + 1)) = 0 := rfl
      rw [h0, hInit]; exact Finset.subset_union_left
    | succ k ih =>
      have hkLt : k < m₁ := Nat.lt_of_succ_le hk
      rcases hStepSome ⟨k, hkLt⟩ with ⟨w, vc, tc, _, _, hwHi, hStEq, _, _, _⟩
      intro x hx
      dsimp only [stAt] at hx; rw [hStEq] at hx; unfold stepFromCoins at hx; dsimp only at hx
      rcases Finset.mem_insert.mp hx with rfl | hxOld
      · exact Finset.mem_union_right _ hwHi
      · exact ih hkLt.le hxOld
  -- (3) Exact lower placement containment (`X_lo \ Deleted ⊆ placed_{m₁}`)!
  have hGoal3 : ∀ (c : {c : C // c ∈ A_win}) (x : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
      seqGridPiLo s (Sum.inl (Sum.inl ⟨c, x⟩)) = true →
      x.1 ∈ (stAt m₁ le_rfl).placed ∨ x.1 ∉ (stAt m₁ le_rfl).openSet := by
    intro c x hxLo
    have hFire : ∃ t : Fin (L_lo c), s.grid c (x, Fin.castAdd (L_mid c) t) = true :=
      decide_eq_true_eq.mp hxLo
    have hLenLe : (extractSF (L_lo c) (seqGridLeftBlock s.grid c)).length ≤ cellVisitCount (fun t => (s.cSeq t).1) c.1 :=
      le_trans (hNotF5 c) (hNotF4 c)
    have hKM : cellVisitCount (fun t => (s.cSeq t).1) c.1 ≤ m₁ * R_rej :=
      le_trans (hVisitLePtr c) (hPtrLeMul m₁ le_rfl c)
    rcases left_fire_mem_streamOf_of_noMulti (hNotF6 c) hLenLe hKM hFire with ⟨idx, hIdxLtV, hIdxEq⟩
    have hIdxLtPtr : idx.1 < ((s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c).1 :=
      lt_of_lt_of_le hIdxLtV (hVisitLePtr c)
    -- Find the exact step `t : Fin m₁` where `ptr c` crosses `idx.1`!
    have hCross : ∃ t : Fin m₁,
        ((s.ω_seq ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩).ptr c).1 ≤ idx.1 ∧
        idx.1 < ((s.ω_seq ⟨t.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le t.2 hmLe)⟩).ptr c).1 := by
      have hExK : ∀ k (hk : k ≤ m₁),
          idx.1 < ((s.ω_seq ⟨k, Nat.lt_succ_of_le (le_trans hk hmLe)⟩).ptr c).1 →
          ∃ t : Fin m₁, t.1 < k ∧
            ((s.ω_seq ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩).ptr c).1 ≤ idx.1 ∧
            idx.1 < ((s.ω_seq ⟨t.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le t.2 hmLe)⟩).ptr c).1 := by
        intro k hk
        induction k with
        | zero =>
          intro hLt0
          have h0 : (⟨0, Nat.lt_succ_of_le (le_trans hk hmLe)⟩ : Fin (mFull + 1)) = 0 := rfl
          rw [h0, hInit] at hLt0; simp [initSeqRejState] at hLt0
        | succ k ih =>
          intro hLtS
          have hkLt : k < m₁ := Nat.lt_of_succ_le hk
          by_cases hPrev : idx.1 < ((s.ω_seq ⟨k, Nat.lt_succ_of_le (le_trans hkLt.le hmLe)⟩).ptr c).1
          · rcases ih hkLt.le hPrev with ⟨t, htK, h1, h2⟩
            exact ⟨t, by omega, h1, h2⟩
          · exact ⟨⟨k, hkLt⟩, Nat.lt_succ_self k, not_lt.mp hPrev, hLtS⟩
      rcases hExK m₁ le_rfl hIdxLtPtr with ⟨t, _, h1, h2⟩
      exact ⟨t, h1, h2⟩
    rcases hCross with ⟨t, hGeT, hLtT⟩
    -- At step `t`, `c` MUST be the visited cell (since `ptr c` strictly increased)!
    have hcEq : (⟨(s.cSeq t).1, hAWin t (s.cSeq t).2⟩ : {c : C // c ∈ A_win}) = c := by
      by_contra hNe
      have hRaw := (hStepRaw t).1
      have hLe := seqPick_ptr_le_add spec st₀ A_win (m₁ * R_rej)
        ⟨(s.cSeq t).1, hAWin t (s.cSeq t).2⟩
        (seqGridStream s ⟨(s.cSeq t).1, hAWin t (s.cSeq t).2⟩)
        ((s.ω_seq ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩).st.openSet ∩ spec.cellPts (s.cSeq t).1)
        R_rej
        (s.ω_seq ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩).ptr
        (s.ω_seq ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩).anyExhaust c
      rw [← hRaw] at hLe
      have hNeSymm : c ≠ ⟨(s.cSeq t).1, hAWin t (s.cSeq t).2⟩ := Ne.symm hNe
      simp only [hNeSymm, ↓reduceIte, add_zero] at hLe; omega
    by_cases hOpenT : x.1 ∈ (stAt t.1 t.2.le).openSet
    · left
      -- Since `x.1 ∈ openSet_t ∩ cellPts c`, `seqPick` MUST have accepted `x.1` at step `t`!
      have hOpenV : (seqGridStream s c idx).1 ∈ (stAt t.1 t.2.le).openSet ∩ spec.cellPts c.1 := by
        have hSEq : seqGridStream s c idx = x := hIdxEq
        rw [hSEq]; exact Finset.mem_inter.mpr ⟨hOpenT, (Finset.mem_inter.mp x.2).2⟩
      have hRaw := (hStepRaw t).1
      rw [hcEq] at hRaw
      have hAcc := seqPick_inspected_open_accepted spec st₀ A_win (m₁ * R_rej) c (seqGridStream s c)
        ((stAt t.1 t.2.le).openSet ∩ spec.cellPts c.1) R_rej _ _ idx hGeT (by rwa [← hRaw]) hOpenV
      rcases hStepSome t with ⟨w, vc, tc, hOptW, _, _, hStEq, _, _, _⟩
      rw [hcEq] at hOptW
      rw [hAcc] at hOptW; injection hOptW with hwEq
      have hxEqW : x.1 = w := by rw [← hwEq]; exact congrArg Subtype.val hIdxEq.symm
      have hxInNext : x.1 ∈ (stAt (t.1 + 1) t.2).placed := by
        dsimp only [stAt]; rw [hStEq]; unfold stepFromCoins; dsimp only
        rw [hxEqW]; exact Finset.mem_insert_self w _
      exact hPlacedMono (t.1 + 1) m₁ t.2 le_rfl hxInNext
    · right
      exact fun hOpenM1 => hOpenT (hOpenShrink t.1 m₁ t.2.le le_rfl hOpenM1)
  -- Helper: Band-1 line-state monotonicity and single-step increment analysis!
  have hLineMono : ∀ (l : L_idx) (k₁ k₂ : ℕ) (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ m₁),
      ((stAt k₁ (le_trans h12 h2)).lineState l).1 ≤ ((stAt k₂ h2).lineState l).1 := by
    intro l k₁ k₂ h12 h2
    induction k₂ with
    | zero => have hk1 : k₁ = 0 := Nat.eq_zero_of_le_zero h12; subst hk1; exact le_rfl
    | succ k ih =>
      by_cases hEq : k₁ = k + 1
      · subst hEq; exact le_rfl
      · have hkLt : k < m₁ := Nat.lt_of_succ_le h2
        rcases hStepSome ⟨k, hkLt⟩ with ⟨w, vc, tc, _, _, _, hStEq, _, _, _⟩
        refine le_trans (ih (by omega) hkLt.le) ?_
        dsimp only [stAt]; rw [hStEq]; unfold stepFromCoins; dsimp only
        have hBumpGe : ∀ s3 : Fin 3, s3.1 ≤ (bumpLineState s3).1 := fun s3 => by
          unfold bumpLineState; split_ifs <;> dsimp only <;> omega
        split_ifs
        · exact le_trans (hBumpGe _) (hBumpGe _)
        · exact hBumpGe _
        · exact hBumpGe _
        · exact le_rfl
  have hStepLineWitness : ∀ (l : L_idx) (t : Fin m₁),
      ((stAt t.1 t.2.le).lineState l).1 < ((stAt (t.1 + 1) t.2).lineState l).1 →
      ((stAt (t.1 + 1) t.2).lineState l).1 = ((stAt t.1 t.2.le).lineState l).1 + 1 ∧
      ∃ a : (Fin n × Fin n) ⊕ Fin m₁,
        SeqGridLineWitnessHi s l a ∧
        (∀ w, a = Sum.inl w → w ∈ (stAt t.1 t.2.le).openSet ∧ w ∉ (stAt (t.1 + 1) t.2).openSet ∧
          w ∈ (stAt (t.1 + 1) t.2).placed) ∧
        (∀ t', a = Sum.inr t' → t' = t) := by
    intro l t hInc
    rcases hStepSome t with ⟨w, vc, tc, _, hwV, hwHi, hStEq, _, hVHi, _⟩
    dsimp only [stAt] at hInc ⊢
    rw [hStEq] at hInc ⊢; unfold stepFromCoins at hInc ⊢; dsimp only at hInc ⊢
    set ls := (s.ω_seq ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩).st.lineState l
    have hLt2 : ls.1 < 2 := by
      by_contra hGe
      have hEq2 : ls = 2 := Fin.ext (by have := ls.2; omega)
      rw [hEq2] at hInc; simp [bumpLineState] at hInc
    by_cases hwL : w ∈ spec.linePts l
    · have hBumpEq : (bumpLineState ls).1 = ls.1 + 1 := by unfold bumpLineState; simp [hLt2]
      refine ⟨by simp [hwL, hBumpEq], Sum.inl w, ⟨hwL, hwHi⟩, ?_, (fun _ h => by cases h)⟩
      intro w' hw'; injection hw' with hEq; subst hEq
      refine ⟨(Finset.mem_inter.mp hwV).1, ?_, Finset.mem_insert_self w _⟩
      intro hInOpen
      have hSurv := (Finset.mem_filter.mp hInOpen).1
      refine (Finset.mem_sdiff.mp hSurv).2 (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      unfold geometricBlocked; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
    · have hVF : ls.1 < 2 ∧ w ∉ spec.linePts l ∧ vc l = true := by
        by_contra hNot
        rw [ite_eq_right_iff.mpr fun h => (hNot h).elim, ite_eq_right_iff.mpr fun h => (hwL h).elim] at hInc
        exact (lt_irrefl _ hInc).elim
      have hBumpEq : (bumpLineState ls).1 = ls.1 + 1 := by unfold bumpLineState; simp [hLt2]
      refine ⟨by rw [ite_eq_left_iff.mpr fun h => absurd hVF h, ite_eq_right_iff.mpr fun h => (hwL h).elim]; exact hBumpEq,
        Sum.inr t, ?_, (fun _ h => by cases h), (fun t' ht' => by injection ht' with hEq; exact hEq.symm)⟩
      unfold SeqGridLineWitnessHi seqGridPiHi
      exact Bool.or_eq_true_iff.mpr (hVHi l hLt2 hVF.2.2)
  -- (4) Band-1 line-state witnesses!
  have hGoal4 : ∀ (l : L_idx),
      (∀ k (hk : k ≤ m₁), (st₀.lineState l).1 ≤ ((stAt k hk).lineState l).1) ∧
      ((∃ t : Fin m₁, seqGridPiLo s (Sum.inr (Sum.inl (Sum.inl ⟨t, l⟩))) = true) →
        min 2 ((st₀.lineState l).1 + 1) ≤ ((stAt m₁ le_rfl).lineState l).1) ∧
      (∀ k (hk : k ≤ m₁), (st₀.lineState l).1 < ((stAt k hk).lineState l).1 →
        ∃ a : (Fin n × Fin n) ⊕ Fin m₁, SeqGridLineWitnessHi s l a ∧
          (∀ w, a = Sum.inl w → w ∈ (stAt k hk).placed)) ∧
      (∀ k (hk : k ≤ m₁), st₀.lineState l = 0 → (stAt k hk).lineState l = 2 →
        ∃ a b : (Fin n × Fin n) ⊕ Fin m₁, a ≠ b ∧
          SeqGridLineWitnessHi s l a ∧ SeqGridLineWitnessHi s l b ∧
          (∀ w, a = Sum.inl w → w ∈ (stAt k hk).placed) ∧
          (∀ w, b = Sum.inl w → w ∈ (stAt k hk).placed)) := by
    intro l
    have hSt0Eq : stAt 0 (Nat.zero_le m₁) = st₀ := by
      dsimp only [stAt]
      have h0 : (⟨0, Nat.lt_succ_of_le (le_trans (Nat.zero_le m₁) hmLe)⟩ : Fin (mFull + 1)) = 0 := rfl
      rw [h0, hInit]; rfl
    refine ⟨fun k hk => by rw [← hSt0Eq]; exact hLineMono l 0 k (Nat.zero_le k) hk, ?_, ?_, ?_⟩
    · -- Lower virtual hit!
      rintro ⟨t, hVLo⟩
      have hLoT : s.virtLo t l = true := hVLo
      rcases hStepSome t with ⟨w, vc, tc, _, _, _, hStEq, hVLoImp, _, _⟩
      have hPrevGe : (st₀.lineState l).1 ≤ ((stAt t.1 t.2.le).lineState l).1 := by
        rw [← hSt0Eq]; exact hLineMono l 0 t.1 (Nat.zero_le _) t.2.le
      have hNextGe : min 2 ((st₀.lineState l).1 + 1) ≤ ((stAt (t.1 + 1) t.2).lineState l).1 := by
        dsimp only [stAt]; rw [hStEq]; unfold stepFromCoins; dsimp only
        set ls := (s.ω_seq ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩).st.lineState l
        by_cases hLt2 : ls.1 < 2
        · have hVcT : vc l = true := hVLoImp l hLt2 hLoT
          have hPrevLs : (st₀.lineState l).1 ≤ ls.1 := hPrevGe
          by_cases hwL : w ∈ spec.linePts l
          · have hNotVF : ¬ (ls.1 < 2 ∧ w ∉ spec.linePts l ∧ vc l = true) := fun h => h.2.1 hwL
            rw [ite_eq_right_iff.mpr fun h => (hNotVF h).elim, ite_eq_left_iff.mpr fun h => absurd hwL h]
            have hBumpEq : (bumpLineState ls).1 = ls.1 + 1 := by unfold bumpLineState; simp [hLt2]
            omega
          · have hVF : ls.1 < 2 ∧ w ∉ spec.linePts l ∧ vc l = true := ⟨hLt2, hwL, hVcT⟩
            rw [ite_eq_left_iff.mpr fun h => absurd hVF h, ite_eq_right_iff.mpr fun h => (hwL h).elim]
            have hBumpEq : (bumpLineState ls).1 = ls.1 + 1 := by unfold bumpLineState; simp [hLt2]
            omega
        · have hEq2 : ls = 2 := Fin.ext (by have := ls.2; omega)
          have hNotVF : ¬ (ls.1 < 2 ∧ w ∉ spec.linePts l ∧ vc l = true) := fun h => hLt2 h.1
          rw [ite_eq_right_iff.mpr fun h => (hNotVF h).elim, hEq2]
          split_ifs
          · rw [bumpLineState_two]; omega
          · omega
      exact le_trans hNextGe (hLineMono l (t.1 + 1) m₁ t.2 le_rfl)
    · -- Upper 1-hit witness!
      intro k hk hInc
      have hExStep : ∃ t : Fin m₁, t.1 < k ∧
          ((stAt t.1 t.2.le).lineState l).1 < ((stAt (t.1 + 1) t.2).lineState l).1 := by
        induction k with
        | zero => rw [hSt0Eq] at hInc; exact (lt_irrefl _ hInc).elim
        | succ k ih =>
          have hkLt : k < m₁ := Nat.lt_of_succ_le hk
          by_cases hHere : ((stAt k hkLt.le).lineState l).1 < ((stAt (k + 1) hk).lineState l).1
          · exact ⟨⟨k, hkLt⟩, Nat.lt_succ_self k, hHere⟩
          · rcases ih hkLt.le (by omega) with ⟨t, htK, hT⟩
            exact ⟨t, by omega, hT⟩
      rcases hExStep with ⟨t, htK, hT⟩
      rcases hStepLineWitness l t hT with ⟨_, a, hWa, hWaPl, _⟩
      exact ⟨a, hWa, fun w hw => hPlacedMono (t.1 + 1) k htK hk (hWaPl w hw).2.2⟩
    · -- Upper 2 distinct witnesses for `0 → 2`!
      intro k hk h0 h2
      have hFind1 : ∀ j (hj : j ≤ m₁), 1 ≤ ((stAt j hj).lineState l).1 →
          ∃ t₁ : Fin m₁, t₁.1 < j ∧
            ((stAt t₁.1 t₁.2.le).lineState l).1 = 0 ∧ ((stAt (t₁.1 + 1) t₁.2).lineState l).1 = 1 := by
        intro j hj
        induction j with
        | zero => intro hGe1; rw [hSt0Eq, h0] at hGe1; simp at hGe1
        | succ j ih =>
          intro hGe1
          have hjLt : j < m₁ := Nat.lt_of_succ_le hj
          by_cases hPrev : 1 ≤ ((stAt j hjLt.le).lineState l).1
          · rcases ih hjLt.le hPrev with ⟨t₁, ht₁J, hZ, hO⟩
            exact ⟨t₁, by omega, hZ, hO⟩
          · have hZ : ((stAt j hjLt.le).lineState l).1 = 0 := by omega
            have hInc : ((stAt j hjLt.le).lineState l).1 < ((stAt (j + 1) hj).lineState l).1 := by omega
            have hW := (hStepLineWitness l ⟨j, hjLt⟩ hInc).1
            dsimp only at hW
            refine ⟨⟨j, hjLt⟩, Nat.lt_succ_self j, ?_, ?_⟩
            · exact hZ
            · dsimp only; omega
      have hFind2 : ∀ j (hj : j ≤ m₁), 2 ≤ ((stAt j hj).lineState l).1 →
          ∃ t₂ : Fin m₁, t₂.1 < j ∧
            ((stAt t₂.1 t₂.2.le).lineState l).1 = 1 ∧ ((stAt (t₂.1 + 1) t₂.2).lineState l).1 = 2 := by
        intro j hj
        induction j with
        | zero => intro hGe2; rw [hSt0Eq, h0] at hGe2; simp at hGe2
        | succ j ih =>
          intro hGe2
          have hjLt : j < m₁ := Nat.lt_of_succ_le hj
          by_cases hPrev : 2 ≤ ((stAt j hjLt.le).lineState l).1
          · rcases ih hjLt.le hPrev with ⟨t₂, ht₂J, hO, hT⟩
            exact ⟨t₂, by omega, hO, hT⟩
          · have hInc : ((stAt j hjLt.le).lineState l).1 < ((stAt (j + 1) hj).lineState l).1 := by omega
            have hW := (hStepLineWitness l ⟨j, hjLt⟩ hInc).1
            dsimp only at hW
            have hLe2 : ((stAt (j + 1) hj).lineState l).1 ≤ 2 := Nat.le_of_lt_succ ((stAt (j + 1) hj).lineState l).2
            refine ⟨⟨j, hjLt⟩, Nat.lt_succ_self j, ?_, ?_⟩
            · dsimp only; omega
            · dsimp only; omega
      rcases hFind2 k hk (by rw [h2]; decide) with ⟨t₂, ht₂K, hT2One, hT2Two⟩
      rcases hFind1 t₂.1 t₂.2.le (by omega) with ⟨t₁, ht₁Lt, hT1Zero, hT1One⟩
      rcases hStepLineWitness l t₁ (by omega) with ⟨_, a, hWa, hWaPl, hWaV⟩
      rcases hStepLineWitness l t₂ (by omega) with ⟨_, b, hWb, hWbPl, hWbV⟩
      refine ⟨a, b, ?_, hWa, hWb,
        fun w hw => hPlacedMono (t₁.1 + 1) k (by omega) hk (hWaPl w hw).2.2,
        fun w hw => hPlacedMono (t₂.1 + 1) k ht₂K hk (hWbPl w hw).2.2⟩
      intro hEq
      subst hEq
      cases a with
      | inl w =>
        have hNotOpenNext := (hWaPl w rfl).2.1
        have hOpenT2 := (hWbPl w rfl).1
        exact hNotOpenNext (hOpenShrink (t₁.1 + 1) t₂.1 ht₁Lt t₂.2.le hOpenT2)
      | inr t' =>
        have h1 := hWaV t' rfl
        have h2' := hWbV t' rfl
        rw [h1] at h2'; rw [h2'] at ht₁Lt; exact lt_irrefl _ ht₁Lt
  -- (5) & (6) Exact 6-way upper deletion witness + 5-way external deletion witness (excluding self-placement)!
  have hGoal56 : ∀ k (hk : k ≤ m₁), ∀ x ∈ st₀.openSet, x ∉ (stAt k hk).openSet →
      (x ∈ (stAt k hk).placed ∧
        (x ∈ SeqGridPlacedHi s ∨ ∃ u ∈ st₀.placed, ∃ w ∈ SeqGridPlacedHi s, Collinear (toZ u) (toZ w) (toZ x))) ∨
      SeqGridDeletedExternally s (stAt k hk).placed x := by
    intro k hk x hx0 hxNot
    -- Find the exact step `t < k` where `x` leaves `openSet`!
    have hExDel : ∃ t : Fin m₁, t.1 < k ∧
        x ∈ (stAt t.1 t.2.le).openSet ∧ x ∉ (stAt (t.1 + 1) t.2).openSet := by
      induction k with
      | zero =>
        have hSt0 : stAt 0 (Nat.zero_le m₁) = st₀ := by
          dsimp only [stAt]
          have h0 : (⟨0, Nat.lt_succ_of_le (le_trans (Nat.zero_le m₁) hmLe)⟩ : Fin (mFull + 1)) = 0 := rfl
          rw [h0, hInit]; rfl
        rw [hSt0] at hxNot; exact absurd hx0 hxNot
      | succ k ih =>
        have hkLt : k < m₁ := Nat.lt_of_succ_le hk
        by_cases hxK : x ∈ (stAt k hkLt.le).openSet
        · exact ⟨⟨k, hkLt⟩, Nat.lt_succ_self k, hxK, hxNot⟩
        · rcases ih hkLt.le hxK with ⟨t, htK, hIn, hOut⟩
          exact ⟨t, by omega, hIn, hOut⟩
    rcases hExDel with ⟨t, htK, hxIn, hxOut⟩
    rcases hStepSome t with ⟨w, vc, tc, _, hwV, hwHi, hStEq, _, _, hTHi⟩
    have hwPlacedK : w ∈ (stAt k hk).placed := by
      have hwNext : w ∈ (stAt (t.1 + 1) t.2).placed := by
        dsimp only [stAt]; rw [hStEq]; unfold stepFromCoins; exact Finset.mem_insert_self w _
      exact hPlacedMono (t.1 + 1) k htK hk hwNext
    dsimp only [stAt] at hxIn hxOut
    rw [hStEq] at hxOut; unfold stepFromCoins at hxOut; dsimp only at hxOut
    -- Either `tc x = true` (clause 6), or `x` was removed by `geometricBlocked ∪ realClosedPts ∪ virtClosedPts`!
    by_cases hTcX : tc x = true
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
      unfold seqGridPiHi
      exact decide_eq_true_eq.mpr ⟨t, hTHi x hTcX⟩
    · have hTcF : tc x = false := by cases h : tc x; rfl; exact absurd h hTcX
      have hNotSurv : x ∉ (stAt t.1 t.2.le).openSet \
          (geometricBlocked (stAt t.1 t.2.le).placed w ∪
            ((Finset.univ : Finset L_idx).biUnion fun l =>
              if w ∈ spec.linePts l ∧ (stAt t.1 t.2.le).lineState l = 1 then spec.linePts l else ∅) ∪
            ((Finset.univ : Finset L_idx).biUnion fun l =>
              if (((stAt t.1 t.2.le).lineState l).1 < 2 ∧ w ∉ spec.linePts l ∧ vc l = true) ∧
                  (if ((stAt t.1 t.2.le).lineState l).1 < 2 ∧ w ∉ spec.linePts l ∧ vc l = true then
                    bumpLineState (if w ∈ spec.linePts l then bumpLineState ((stAt t.1 t.2.le).lineState l) else (stAt t.1 t.2.le).lineState l)
                   else if w ∈ spec.linePts l then bumpLineState ((stAt t.1 t.2.le).lineState l) else (stAt t.1 t.2.le).lineState l) = 2
              then spec.linePts l else ∅)) := fun hS =>
        hxOut (Finset.mem_filter.mpr ⟨hS, hTcF⟩)
      have hInDel : x ∈ geometricBlocked (stAt t.1 t.2.le).placed w ∪
          ((Finset.univ : Finset L_idx).biUnion fun l =>
            if w ∈ spec.linePts l ∧ (stAt t.1 t.2.le).lineState l = 1 then spec.linePts l else ∅) ∪
          ((Finset.univ : Finset L_idx).biUnion fun l =>
            if (((stAt t.1 t.2.le).lineState l).1 < 2 ∧ w ∉ spec.linePts l ∧ vc l = true) ∧
                (if ((stAt t.1 t.2.le).lineState l).1 < 2 ∧ w ∉ spec.linePts l ∧ vc l = true then
                  bumpLineState (if w ∈ spec.linePts l then bumpLineState ((stAt t.1 t.2.le).lineState l) else (stAt t.1 t.2.le).lineState l)
                 else if w ∈ spec.linePts l then bumpLineState ((stAt t.1 t.2.le).lineState l) else (stAt t.1 t.2.le).lineState l) = 2
            then spec.linePts l else ∅) := by
        by_contra hNotIn; exact hNotSurv (Finset.mem_sdiff.mpr ⟨hxIn, hNotIn⟩)
      by_cases hxPlK : x ∈ (stAt k hk).placed
      · by_cases hx0Pl : x ∈ st₀.placed
        · -- `x ∈ st₀.placed` and `w ∈ SeqGridPlacedHi s`: `Collinear x w x` holds trivially!
          -- Wait: for `hGoal6`, `x ∉ (stAt k hk).placed` excludes this branch anyway!
          -- So we return `Or.inl ⟨hxPlK, Or.inr ⟨x, hx0Pl, w, hwHi, by unfold Collinear; ring⟩⟩`!
          exact Or.inl ⟨hxPlK, Or.inr ⟨x, hx0Pl, w, hwHi, by unfold Collinear; ring⟩⟩
        · exact Or.inl ⟨hxPlK, Or.inl ((Finset.mem_union.mp (hGoal1 k hk hxPlK)).resolve_left hx0Pl)⟩
      · rcases Finset.mem_union.mp hInDel with hGeoOrReal | hVirtClose
        · rcases Finset.mem_union.mp hGeoOrReal with hGeo | hRealClose
          · unfold geometricBlocked at hGeo
            rcases (Finset.mem_filter.mp hGeo).2 with rfl | ⟨u, huPl, hCol⟩
            · exact absurd hwPlacedK hxPlK
            · have huPlacedK : u ∈ (stAt k hk).placed := hPlacedMono t.1 k htK.le hk huPl
              have huNeX : u ≠ x := fun h => hxPlK (h ▸ huPlacedK)
              have hwNeX : w ≠ x := fun h => hxPlK (h ▸ hwPlacedK)
              by_cases hu0 : u ∈ st₀.placed
              · exact Or.inr (Or.inl ⟨u, hu0, w, hwHi, hwPlacedK, huNeX, hwNeX, hCol⟩)
              · have huHi : u ∈ SeqGridPlacedHi s :=
                  (Finset.mem_union.mp (hGoal1 t.1 t.2.le huPl)).resolve_left hu0
                have huNotOpen : u ∉ (stAt t.1 t.2.le).openSet := by
                  have hExPl : ∀ j (hj : j ≤ m₁), u ∈ (stAt j hj).placed → u ∉ st₀.placed → u ∉ (stAt j hj).openSet := by
                    intro j hj
                    induction j with
                    | zero =>
                      have hSt0 : stAt 0 (Nat.zero_le m₁) = st₀ := by
                        dsimp only [stAt]
                        have h0 : (⟨0, Nat.lt_succ_of_le (le_trans (Nat.zero_le m₁) hmLe)⟩ : Fin (mFull + 1)) = 0 := rfl
                        rw [h0, hInit]; rfl
                      rw [hSt0]; intro h1 h2; exact absurd h1 h2
                    | succ j ih =>
                      intro huJ huNot0
                      have hjLt : j < m₁ := Nat.lt_of_succ_le hj
                      rcases hStepSome ⟨j, hjLt⟩ with ⟨w', vc', tc', _, _, _, hStEq', _, _, _⟩
                      dsimp only [stAt] at huJ ⊢; rw [hStEq'] at huJ ⊢; unfold stepFromCoins at huJ ⊢; dsimp only at huJ ⊢
                      rcases Finset.mem_insert.mp huJ with rfl | huOld
                      · intro hInO
                        refine (Finset.mem_sdiff.mp (Finset.mem_filter.mp hInO).1).2
                          (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
                        unfold geometricBlocked; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
                      · intro hInO
                        exact ih hjLt.le huOld huNot0 (Finset.mem_sdiff.mp (Finset.mem_filter.mp hInO).1).1
                  exact hExPl t.1 t.2.le huPl hu0
                have huNeW : u ≠ w := fun hEq => huNotOpen (hEq ▸ (Finset.mem_inter.mp hwV).1)
                exact Or.inr (Or.inr (Or.inl ⟨u, huHi, w, hwHi, huPlacedK, hwPlacedK, huNeW, huNeX, hwNeX, hCol⟩))
          · rcases Finset.mem_biUnion.mp hRealClose with ⟨l, _, hMemL⟩
            have hCond : w ∈ spec.linePts l ∧ (stAt t.1 t.2.le).lineState l = 1 := by
              by_contra hNot; simp [hNot] at hMemL
            have hxL : x ∈ spec.linePts l := by simpa [hCond] using hMemL
            have hNext2 : (stAt (t.1 + 1) t.2).lineState l = 2 := by
              dsimp only [stAt]; rw [hStEq]; unfold stepFromCoins; dsimp only
              have hNotVF : ¬ (((s.ω_seq ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩).st.lineState l).1 < 2 ∧
                  w ∉ spec.linePts l ∧ vc l = true) := fun h => h.2.1 hCond.1
              rw [ite_eq_right_iff.mpr fun h => (hNotVF h).elim, ite_eq_left_iff.mpr fun h => absurd hCond.1 h, hCond.2]
              decide
            have hLe1 : (st₀.lineState l).1 ≤ 1 := by
              have hM := (hGoal4 l).1 t.1 t.2.le; rw [hCond.2] at hM; exact hM
            rcases (by have := (st₀.lineState l).2; omega : st₀.lineState l = 0 ∨ st₀.lineState l = 1) with hL0 | hL1
            · rcases (hGoal4 l).2.2.2 (t.1 + 1) t.2 hL0 hNext2 with ⟨a, b, hab, hWa, hWb, hWaPl, hWbPl⟩
              have haNeX : a ≠ Sum.inl x := fun h => hxPlK (hPlacedMono (t.1 + 1) k htK hk (hWaPl x h))
              have hbNeX : b ≠ Sum.inl x := fun h => hxPlK (hPlacedMono (t.1 + 1) k htK hk (hWbPl x h))
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hxL, hL0, a, b, hab, haNeX, hbNeX, hWa, hWb⟩))))
            · rcases (hGoal4 l).2.2.1 (t.1 + 1) t.2 (by rw [hL1, hNext2]; decide) with ⟨a, hWa, hWaPl⟩
              have haNeX : a ≠ Sum.inl x := fun h => hxPlK (hPlacedMono (t.1 + 1) k htK hk (hWaPl x h))
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hxL, hL1, a, haNeX, hWa⟩)))
        · rcases Finset.mem_biUnion.mp hVirtClose with ⟨l, _, hMemL⟩
          have hCond : (((stAt t.1 t.2.le).lineState l).1 < 2 ∧ w ∉ spec.linePts l ∧ vc l = true) ∧
              (stAt (t.1 + 1) t.2).lineState l = 2 := by
            by_contra hNot
            have hNot' : ¬ ((((stAt t.1 t.2.le).lineState l).1 < 2 ∧ w ∉ spec.linePts l ∧ vc l = true) ∧
                (if ((stAt t.1 t.2.le).lineState l).1 < 2 ∧ w ∉ spec.linePts l ∧ vc l = true then
                  bumpLineState (if w ∈ spec.linePts l then bumpLineState ((stAt t.1 t.2.le).lineState l) else (stAt t.1 t.2.le).lineState l)
                 else if w ∈ spec.linePts l then bumpLineState ((stAt t.1 t.2.le).lineState l) else (stAt t.1 t.2.le).lineState l) = 2) := by
              intro h; apply hNot; refine ⟨h.1, ?_⟩; dsimp only [stAt]; rw [hStEq]; exact h.2
            rw [ite_eq_right_iff.mpr fun h => (hNot' h).elim] at hMemL
            exact Finset.notMem_empty x hMemL
          have hxL : x ∈ spec.linePts l := by
            have hCond' : (((stAt t.1 t.2.le).lineState l).1 < 2 ∧ w ∉ spec.linePts l ∧ vc l = true) ∧
                (if ((stAt t.1 t.2.le).lineState l).1 < 2 ∧ w ∉ spec.linePts l ∧ vc l = true then
                  bumpLineState (if w ∈ spec.linePts l then bumpLineState ((stAt t.1 t.2.le).lineState l) else (stAt t.1 t.2.le).lineState l)
                 else if w ∈ spec.linePts l then bumpLineState ((stAt t.1 t.2.le).lineState l) else (stAt t.1 t.2.le).lineState l) = 2 := by
              refine ⟨hCond.1, ?_⟩; have h2 := hCond.2; dsimp only [stAt] at h2; rw [hStEq] at h2; exact h2
            rw [ite_eq_left_iff.mpr fun h => absurd hCond' h] at hMemL
            exact hMemL
          have hLe1 : (st₀.lineState l).1 ≤ 1 := by
            have hM := (hGoal4 l).1 t.1 t.2.le; omega
          rcases (by have := (st₀.lineState l).2; omega : st₀.lineState l = 0 ∨ st₀.lineState l = 1) with hL0 | hL1
          · rcases (hGoal4 l).2.2.2 (t.1 + 1) t.2 hL0 hCond.2 with ⟨a, b, hab, hWa, hWb, hWaPl, hWbPl⟩
            have haNeX : a ≠ Sum.inl x := fun h => hxPlK (hPlacedMono (t.1 + 1) k htK hk (hWaPl x h))
            have hbNeX : b ≠ Sum.inl x := fun h => hxPlK (hPlacedMono (t.1 + 1) k htK hk (hWbPl x h))
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hxL, hL0, a, b, hab, haNeX, hbNeX, hWa, hWb⟩))))
          · rcases (hGoal4 l).2.2.1 (t.1 + 1) t.2 (by rw [hL1, hCond.2]; decide) with ⟨a, hWa, hWaPl⟩
            have haNeX : a ≠ Sum.inl x := fun h => hxPlK (hPlacedMono (t.1 + 1) k htK hk (hWaPl x h))
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hxL, hL1, a, haNeX, hWa⟩)))
  have hGoal5 : ∀ k (hk : k ≤ m₁), ∀ x ∈ st₀.openSet, x ∉ (stAt k hk).openSet → SeqGridDeletedByUpper s x := by
    intro k hk x hx0 hxNot
    rcases hGoal56 k hk x hx0 hxNot with ⟨_, hxHi | hxCol⟩ | hExt
    · exact Or.inl hxHi
    · exact Or.inr (Or.inl hxCol)
    · rcases hExt with ⟨u, hu, w, hw, _, _, _, hCol⟩ | ⟨w₁, hw₁, w₂, hw₂, _, _, hne, _, _, hCol⟩ |
          ⟨l, hxL, hL1, a, _, hWa⟩ | ⟨l, hxL, hL0, a, b, hab, _, _, hWa, hWb⟩ | hTh
      · exact Or.inr (Or.inl ⟨u, hu, w, hw, hCol⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨w₁, hw₁, w₂, hw₂, hne, hCol⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hxL, hL1, a, hWa⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hxL, hL0, a, b, hab, hWa, hWb⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hTh))))
  have hGoal6 : ∀ k (hk : k ≤ m₁), ∀ x ∈ st₀.openSet, x ∉ (stAt k hk).openSet → x ∉ (stAt k hk).placed →
      SeqGridDeletedExternally s (stAt k hk).placed x := by
    intro k hk x hx0 hxNot hxNotPl
    rcases hGoal56 k hk x hx0 hxNot with ⟨hxPl, _⟩ | hExt
    · exact absurd hxPl hxNotPl
    · exact hExt
  have hGoal7 : ∀ (l : L_idx) (x : Fin n × Fin n),
      x ∈ spec.linePts l → x ∉ st₀.placed → x ∈ (stAt m₁ le_rfl).placed →
      min 2 ((st₀.lineState l).1 + 1) ≤ ((stAt m₁ le_rfl).lineState l).1 := by
    intro l x hxL hxNot0 hxEnd
    have hExStep : ∀ k (hk : k ≤ m₁), x ∈ (stAt k hk).placed →
        ∃ t : Fin m₁, t.1 < k ∧ x ∉ (stAt t.1 t.2.le).placed ∧ x ∈ (stAt (t.1 + 1) t.2).placed := by
      intro k hk
      induction k with
      | zero =>
        intro hx0
        have hSt0 : stAt 0 (Nat.zero_le m₁) = st₀ := by
          dsimp only [stAt]
          have h0 : (⟨0, Nat.lt_succ_of_le (le_trans (Nat.zero_le m₁) hmLe)⟩ : Fin (mFull + 1)) = 0 := rfl
          rw [h0, hInit]; rfl
        rw [hSt0] at hx0; exact absurd hx0 hxNot0
      | succ k ih =>
        intro hxK1
        have hkLt : k < m₁ := Nat.lt_of_succ_le hk
        by_cases hxK : x ∈ (stAt k hkLt.le).placed
        · rcases ih hkLt.le hxK with ⟨t, htK, hNot, hIn⟩
          exact ⟨t, by omega, hNot, hIn⟩
        · exact ⟨⟨k, hkLt⟩, Nat.lt_succ_self k, hxK, hxK1⟩
    rcases hExStep m₁ le_rfl hxEnd with ⟨t, _, hxNotT, hxInT1⟩
    rcases hStepSome t with ⟨w, vc, tc, _, _, _, hStEq, _, _, _⟩
    have hwEq : w = x := by
      dsimp only [stAt] at hxNotT hxInT1
      rw [hStEq] at hxInT1; unfold stepFromCoins at hxInT1; dsimp only at hxInT1
      rcases Finset.mem_insert.mp hxInT1 with hEq | hOld
      · exact hEq.symm
      · exact absurd hOld hxNotT
    subst hwEq
    have hPrevGe : (st₀.lineState l).1 ≤ ((stAt t.1 t.2.le).lineState l).1 := (hGoal4 l).1 t.1 t.2.le
    have hNextGe : min 2 ((st₀.lineState l).1 + 1) ≤ ((stAt (t.1 + 1) t.2).lineState l).1 := by
      dsimp only [stAt]; rw [hStEq]; unfold stepFromCoins; dsimp only
      set ls := (s.ω_seq ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩).st.lineState l
      have hNotVF : ¬ (ls.1 < 2 ∧ w ∉ spec.linePts l ∧ vc l = true) := fun h => h.2.1 hxL
      rw [ite_eq_right_iff.mpr fun h => (hNotVF h).elim, ite_eq_left_iff.mpr fun h => absurd hxL h]
      by_cases hLt2 : ls.1 < 2
      · have hBumpEq : (bumpLineState ls).1 = ls.1 + 1 := by unfold bumpLineState; simp [hLt2]
        omega
      · have hEq2 : ls = 2 := Fin.ext (by have := ls.2; omega)
        rw [hEq2, bumpLineState_two]; omega
    exact le_trans hNextGe (hLineMono l (t.1 + 1) m₁ t.2 le_rfl)
  exact ⟨hGoal1, hOpenShrink, hGoal3, hGoal4, hGoal5, hGoal6, hGoal7⟩

end NoThreeInLine.Closure
