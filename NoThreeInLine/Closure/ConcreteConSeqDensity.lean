import NoThreeInLine.Closure.ConcreteConSeqSandwich

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine.Process

private theorem seqRejDrawTransGiven_of_supported {n : ℕ} {C L : Type*}
    [Fintype L] [DecidableEq C]
    (spec : ThreeBandSpec n C L) (st₀ : FullProcessState n L)
    (A : Finset C) (M : ℕ) (c : {c // c ∈ A})
    (stream : Fin M → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (st : FullProcessState n L) (r : ℕ) (ptr : {c // c ∈ A} → Fin (M + 1)) (ex : Bool)
    (wStep : (Fin n × Fin n) → FullProcessState n L → ℝ)
    (next : SeqRejState n L {c // c ∈ A} M)
    {P : Prop}
    (hStep : ∀ w, 0 < wStep w next.st → P)
    (hPos : 0 < seqRejDrawTransGiven spec st₀ A M c stream st r ptr ex wStep next) :
    P := by
  by_contra hNot
  have hWeight (w : Fin n × Fin n) : wStep w next.st ≤ 0 :=
    le_of_not_gt (fun h => hNot (hStep w h))
  unfold seqRejDrawTransGiven at hPos
  split at hPos
  · rename_i w ptr' ex' hEq
    split_ifs at hPos
    · exact (not_lt_of_ge (hWeight w)) hPos
    · exact (lt_irrefl (0 : ℝ)) hPos
  · rename_i ptr' ex' hEq
    split_ifs at hPos
    · have hSum : (∑ w ∈ st.openSet ∩ spec.cellPts c.1, wStep w next.st) ≤ 0 :=
        Finset.sum_nonpos fun w _ => hWeight w
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hSum)) hPos
    · exact (lt_irrefl (0 : ℝ)) hPos

/-- Every supported step in the sequential coupling shrinks the open set,
    including the fallback branch and steps outside the frozen window. -/
theorem seqRejGivenKernel_openSet_subset {n : ℕ} {C L : Type*} [Fintype L] [DecidableEq C]
    {spec : ThreeBandSpec n C L} {st₀ : FullProcessState n L} {r k m : ℕ}
    {A : Finset C} {hA : ∀ t : Fin m, spec.A_cur (k + t.1) ⊆ A} {M : ℕ}
    {pVirtLo pVirtDel : Fin m → L → ℝ}
    {hlo0 : ∀ t l, 0 ≤ pVirtLo t l} {hlo1 : ∀ t l, pVirtLo t l ≤ 1}
    {hdel0 : ∀ t l, 0 ≤ pVirtDel t l} {hdel1 : ∀ t l, pVirtDel t l ≤ 1}
    {pThinHi : Fin m → (Fin n × Fin n) → ℝ} {ht0 : ∀ t v, 0 ≤ pThinHi t v}
    {S : (c : {c // c ∈ A}) → Fin M → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}}
    {cSeq : (t : Fin m) → {c // c ∈ spec.A_cur (k + t.1)}}
    {virtLo virtDel : Fin m → L → Bool} {thinHi : Fin m → (Fin n × Fin n) → Bool}
    {j : ℕ} {aug next : SeqRejState n L {c // c ∈ A} M}
    (hPos : 0 < (seqRejGivenKernel spec st₀ r k m A hA M pVirtLo pVirtDel
      hlo0 hlo1 hdel0 hdel1 pThinHi ht0 S cSeq virtLo virtDel thinHi).trans j aug next) :
    next.st.openSet ⊆ aug.st.openSet := by
  dsimp only [seqRejGivenKernel] at hPos
  split_ifs at hPos with hj hGood hEq hEq'
  · refine seqRejDrawTransGiven_of_supported _ _ _ _ _ _ _ _ _ _ _ _ (fun w h => ?_) hPos
    obtain ⟨v, t, _, _, hEq⟩ := coinStepWeightGiven_pos_witness spec (k + j) aug.st
      (hlo0 ⟨j, hj⟩) (hlo1 ⟨j, hj⟩) (hdel0 ⟨j, hj⟩) (hdel1 ⟨j, hj⟩) (ht0 ⟨j, hj⟩)
      (virtLo ⟨j, hj⟩) (virtDel ⟨j, hj⟩) (thinHi ⟨j, hj⟩) w next.st h
    rw [hEq]
    intro x hx
    unfold stepFromCoins at hx
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
  · exact fullThreeBandTrans_openSet_subset spec (k + j) _ _ hPos
  · exact (lt_irrefl (0 : ℝ) hPos).elim
  · exact fullThreeBandTrans_openSet_subset spec (k + j) _ _ hPos
  · exact (lt_irrefl (0 : ℝ) hPos).elim

/-- Supported sequential coupling steps preserve the non-aborted flag while all active cells are nonempty. -/
theorem seqRejGivenKernel_not_aborted_of_active_nonempty {n : ℕ} {C L : Type*} [Fintype L] [DecidableEq C]
    {spec : ThreeBandSpec n C L} {st₀ : FullProcessState n L} {r k m : ℕ}
    {A : Finset C} {hA : ∀ t : Fin m, spec.A_cur (k + t.1) ⊆ A} {M : ℕ}
    {pVirtLo pVirtDel : Fin m → L → ℝ}
    {hlo0 : ∀ t l, 0 ≤ pVirtLo t l} {hlo1 : ∀ t l, pVirtLo t l ≤ 1}
    {hdel0 : ∀ t l, 0 ≤ pVirtDel t l} {hdel1 : ∀ t l, pVirtDel t l ≤ 1}
    {pThinHi : Fin m → (Fin n × Fin n) → ℝ} {ht0 : ∀ t v, 0 ≤ pThinHi t v}
    {S : (c : {c // c ∈ A}) → Fin M → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}}
    {cSeq : (t : Fin m) → {c // c ∈ spec.A_cur (k + t.1)}}
    {virtLo virtDel : Fin m → L → Bool} {thinHi : Fin m → (Fin n × Fin n) → Bool}
    {j : ℕ} {aug next : SeqRejState n L {c // c ∈ A} M}
    (hNotAb : aug.st.aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur (k + j), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0)
    (hPos : 0 < (seqRejGivenKernel spec st₀ r k m A hA M pVirtLo pVirtDel
      hlo0 hlo1 hdel0 hdel1 pThinHi ht0 S cSeq virtLo virtDel thinHi).trans j aug next) :
    next.st.aborted = false := by
  dsimp only [seqRejGivenKernel] at hPos
  split_ifs at hPos with hj hGood hEq hEq'
  · refine seqRejDrawTransGiven_of_supported _ _ _ _ _ _ _ _ _ _ _ _ (fun w h => ?_) hPos
    obtain ⟨v, t, _, _, hEq⟩ := coinStepWeightGiven_pos_witness spec (k + j) aug.st
      (hlo0 ⟨j, hj⟩) (hlo1 ⟨j, hj⟩) (hdel0 ⟨j, hj⟩) (hdel1 ⟨j, hj⟩) (ht0 ⟨j, hj⟩)
      (virtLo ⟨j, hj⟩) (virtDel ⟨j, hj⟩) (thinHi ⟨j, hj⟩) w next.st h
    rw [hEq]
    rfl
  · exact fullThreeBandTrans_not_aborted_of_active_nonempty spec (k + j) _ _ hNotAb hNonempty hPos
  · exact (lt_irrefl (0 : ℝ) hPos).elim
  · exact fullThreeBandTrans_not_aborted_of_active_nonempty spec (k + j) _ _ hNotAb hNonempty hPos
  · exact (lt_irrefl (0 : ℝ) hPos).elim

/-- On a supported sample, the density condition follows from non-abortion
    and the quantitative retention inequality on active cells. -/
theorem seqGridGoodDensAll_of_supported_retention {n : ℕ} {C L : Type*} [Fintype L] [DecidableEq C]
    {spec : ThreeBandSpec n C L} {st₀ : FullProcessState n L}
    {r k m M : ℕ} (hm : m ≤ M) {A : Finset C}
    {hA : ∀ t : Fin m, spec.A_cur (k + t.1) ⊆ A}
    {hF : ∀ c ∈ A, (st₀.openSet ∩ spec.cellPts c).Nonempty}
    {L_lo L_mid : {c // c ∈ A} → ℕ}
    {p_c : {c // c ∈ A} → ℝ} {hpc0 : ∀ c, 0 ≤ p_c c} {hpc1 : ∀ c, p_c c ≤ 1}
    {pVirtLo pVirtDel : Fin m → L → ℝ}
    {hlo0 : ∀ t l, 0 ≤ pVirtLo t l} {hlo1 : ∀ t l, pVirtLo t l ≤ 1}
    {hdel0 : ∀ t l, 0 ≤ pVirtDel t l} {hdel1 : ∀ t l, pVirtDel t l ≤ 1}
    {pThinHi : Fin m → (Fin n × Fin n) → ℝ}
    {ht0 : ∀ t v, 0 ≤ pThinHi t v} {ht1 : ∀ t v, pThinHi t v ≤ 1}
    {s : SeqGridSample spec st₀ r k m M A L_lo L_mid} {ρ : ℝ}
    (hPos : 0 < (seqGridProbSpace spec st₀ r k m M A hA hF L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).prob s)
    (hAbort : ∀ t : Fin m, (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (t.2.le.trans hm)⟩).st.aborted = false)
    (hKeep : ∀ t : Fin m, ∀ c ∈ A,
      let st := (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (t.2.le.trans hm)⟩).st
      (st.openSet ∩ spec.cellPts c).card ≠ 0 ∧
        ρ * ((st₀.openSet ∩ spec.cellPts c).card : ℝ) ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) :
    SeqGridGoodDensAll hm ρ s := by
  obtain ⟨hInit, hSteps⟩ := seqGridProbSpace_prob_pos_steps hm hPos
  have hSub : ∀ j (hj : j ≤ m), (s.ω_seq ⟨j, Nat.lt_succ_of_le (hj.trans hm)⟩).st.openSet ⊆ st₀.openSet := by
    intro j
    induction j with
    | zero =>
      intro hj
      change (s.ω_seq 0).st.openSet ⊆ st₀.openSet
      rw [hInit]
      exact Finset.Subset.refl _
    | succ j ih =>
      intro hj
      have hjm : j < m := Nat.lt_of_succ_le hj
      exact (seqRejGivenKernel_openSet_subset (hSteps ⟨j, hjm⟩)).trans (ih hjm.le)
  intro t
  exact ⟨hAbort t, hSub t.1 t.2.le, fun c hc => hKeep t c (hA t hc)⟩

end NoThreeInLine.Closure
