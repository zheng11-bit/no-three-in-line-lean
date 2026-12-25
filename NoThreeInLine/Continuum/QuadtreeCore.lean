import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import NoThreeInLine.Defs
import NoThreeInLine.Cert.Basic
import NoThreeInLine.Cert.Soundness
import NoThreeInLine.Cert.AnalyticSoundness
import NoThreeInLine.Continuum.Schedule
import NoThreeInLine.Continuum.RadonBridge
import NoThreeInLine.Continuum.GridDensityInt

/-!
# Dyadic Quadtree Real-Analysis Soundness Bridge (Theorem 1.2 / Theorem 2.3)

Connects the pure structural-recursive dilated column integrator pureDilatedColIntegral,
subcell bound pureSubcellSupAlpha, and dyadic quadtree verifier pureCheckQuadCert
directly to Mathlib's real-valued continuum functional lphaRho (gridDensity M B grid) x y < 1
and homogeneous c = 1999 / 2000 margin < 1 - certEps0.
-/

namespace NoThreeInLine.Continuum

open MeasureTheory intervalIntegral NoThreeInLineCert

/-! ### 3. Pure Structural-Recursive Breakpoint Integrator & Real Dyadic Quadtree Soundness -/

/-- Closed real dyadic subcell `[a / (q * M), (a + 1) / (q * M)] × [b / (q * M), (b + 1) / (q * M)]`. -/
def InRealDyadicBox (M q a b : ℕ) (x y : ℝ) : Prop :=
  (a : ℝ) / ((q * M : ℕ) : ℝ) ≤ x ∧ x ≤ ((a + 1 : ℕ) : ℝ) / ((q * M : ℕ) : ℝ) ∧
  (b : ℝ) / ((q * M : ℕ) : ℝ) ≤ y ∧ y ≤ ((b + 1 : ℕ) : ℝ) / ((q * M : ℕ) : ℝ)

theorem inRealDyadicBox_split {M q a b : ℕ} {x y : ℝ} (hM : 0 < M) (hq : 0 < q)
    (h : InRealDyadicBox M q a b x y) :
    InRealDyadicBox M (2 * q) (2 * a)     (2 * b)     x y ∨
    InRealDyadicBox M (2 * q) (2 * a)     (2 * b + 1) x y ∨
    InRealDyadicBox M (2 * q) (2 * a + 1) (2 * b)     x y ∨
    InRealDyadicBox M (2 * q) (2 * a + 1) (2 * b + 1) x y := by
  rcases h with ⟨hx1, hx2, hy1, hy2⟩
  have hqM : (0 : ℝ) < (q : ℝ) * (M : ℝ) := by positivity
  have hxEq1 : ((2 * a : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ) = (a : ℝ) / ((q * M : ℕ) : ℝ) := by
    push_cast; field_simp [hqM.ne']
  have hxEq2 : ((2 * a + 1 + 1 : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) / ((q * M : ℕ) : ℝ) := by
    push_cast; field_simp [hqM.ne']; ring
  have hyEq1 : ((2 * b : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ) = (b : ℝ) / ((q * M : ℕ) : ℝ) := by
    push_cast; field_simp [hqM.ne']
  have hyEq2 : ((2 * b + 1 + 1 : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) / ((q * M : ℕ) : ℝ) := by
    push_cast; field_simp [hqM.ne']; ring
  rcases le_total x (((2 * a + 1 : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ)) with hxMid | hxMid
  · rcases le_total y (((2 * b + 1 : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ)) with hyMid | hyMid
    · left; exact ⟨by rw [hxEq1]; exact hx1, hxMid, by rw [hyEq1]; exact hy1, hyMid⟩
    · right; left; exact ⟨by rw [hxEq1]; exact hx1, hxMid, hyMid, by rw [hyEq2]; exact hy2⟩
  · rcases le_total y (((2 * b + 1 : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ)) with hyMid | hyMid
    · right; right; left; exact ⟨hxMid, by rw [hxEq2]; exact hx2, by rw [hyEq1]; exact hy1, hyMid⟩
    · right; right; right; exact ⟨hxMid, by rw [hxEq2]; exact hx2, hyMid, by rw [hyEq2]; exact hy2⟩

/-- Strictly-sorted deduplicating insertion into a `List ℤ`. -/
def insertInt (x : ℤ) : List ℤ → List ℤ
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x = y then y :: ys
    else y :: insertInt x ys

lemma insertInt_mem (x z : ℤ) : ∀ xs : List ℤ, z ∈ insertInt x xs ↔ z = x ∨ z ∈ xs
  | [] => by simp [insertInt]
  | y :: ys => by
    unfold insertInt
    split_ifs with hlt heq
    · simp [or_left_comm]
    · subst heq; simp only [List.mem_cons]; tauto
    · simp only [List.mem_cons, insertInt_mem x z ys]; tauto

lemma insertInt_pairwise (x : ℤ) : ∀ xs : List ℤ, xs.Pairwise (· < ·) → (insertInt x xs).Pairwise (· < ·)
  | [], _ => by simp [insertInt]
  | y :: ys, hP => by
    rw [List.pairwise_cons] at hP
    unfold insertInt
    split_ifs with hlt heq
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hP⟩
      rcases List.mem_cons.mp hz with rfl | hys
      · exact hlt
      · exact lt_trans hlt (hP.1 z hys)
    · exact List.pairwise_cons.mpr hP
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, insertInt_pairwise x ys hP.2⟩
      rcases (insertInt_mem x z ys).mp hz with rfl | hys
      · omega
      · exact hP.1 z hys

lemma no_mem_between_adjacent : ∀ xs : List ℤ, xs.Pairwise (· < ·) →
    ∀ e0 e1, (e0, e1) ∈ xs.zip xs.tail → ∀ p ∈ xs, ¬ (e0 < p ∧ p < e1)
  | [], _, _, _, hzip, _, _ => by simp at hzip
  | [_], _, _, _, hzip, _, _ => by simp at hzip
  | a :: b :: rest, hP, e0, e1, hzip, p, hp => by
    rw [List.pairwise_cons] at hP
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hzip
    rcases hzip with ⟨rfl, rfl⟩ | htail
    · rcases List.mem_cons.mp hp with rfl | hbr
      · omega
      · rcases List.mem_cons.mp hbr with rfl | hrest
        · omega
        · have hb := (List.pairwise_cons.mp hP.2).1 p hrest
          omega
    · rcases List.mem_cons.mp hp with rfl | hbr
      · have he0_mem : e0 ∈ b :: rest := (List.of_mem_zip htail).1
        have ha : p < e0 := hP.1 e0 he0_mem
        omega
      · exact no_mem_between_adjacent (b :: rest) hP.2 e0 e1 htail p hbr

lemma pairwise_zip_lt : ∀ xs : List ℤ, xs.Pairwise (· < ·) →
    ∀ e0 e1, (e0, e1) ∈ xs.zip xs.tail → e0 < e1
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | a :: b :: rest, hP, e0, e1, h => by
    rw [List.pairwise_cons] at hP
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | htail
    · exact hP.1 e1 List.mem_cons_self
    · exact pairwise_zip_lt (b :: rest) hP.2 e0 e1 htail

lemma head_eq_of_pairwise_bounds {tLo : ℤ} : ∀ xs : List ℤ, xs.Pairwise (· < ·) →
    tLo ∈ xs → (∀ z ∈ xs, tLo ≤ z) → xs.head? = some tLo
  | [], _, hmem, _ => by simp at hmem
  | a :: rest, hP, hmem, hbd => by
    simp only [List.head?_cons, Option.some.injEq]
    have ha : tLo ≤ a := hbd a List.mem_cons_self
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rfl
    · have hlt := (List.pairwise_cons.mp hP).1 tLo hrest
      omega

lemma getLast_eq_of_pairwise_bounds {tHi : ℤ} : ∀ xs : List ℤ, xs.Pairwise (· < ·) →
    tHi ∈ xs → (∀ z ∈ xs, z ≤ tHi) → xs.getLast? = some tHi
  | [], _, hmem, _ => by simp at hmem
  | [a], _, hmem, _ => by
    simp only [List.mem_singleton] at hmem
    simp [hmem]
  | a :: b :: rest, hP, hmem, hbd => by
    rw [List.pairwise_cons] at hP
    have hLast : (a :: b :: rest).getLast? = (b :: rest).getLast? := rfl
    rw [hLast]
    apply getLast_eq_of_pairwise_bounds (b :: rest) hP.2 _ (fun z hz => hbd z (List.mem_cons_of_mem a hz))
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have hb_le : b ≤ tHi := hbd b (List.mem_cons_of_mem tHi List.mem_cons_self)
      have ha_lt : tHi < b := hP.1 b List.mem_cons_self
      omega
    · exact hrest

/-- Structural-recursive builder of the sorted breakpoint list in `[tLo, tHi]` for pixels `vMin..vMin+len-1`. -/
def buildBreakpointsAux (wPix : ℕ) (tLo tHi delta : ℤ) (vMin : ℕ) : ℕ → List ℤ → List ℤ
  | 0, acc => acc
  | k + 1, acc =>
    let vi := vMin + k
    let p0 : ℤ := (vi : ℤ) * (wPix : ℤ) - delta
    let p1 : ℤ := ((vi : ℤ) + 1) * (wPix : ℤ) + delta
    let acc1 := if tLo < p0 ∧ p0 < tHi then insertInt p0 acc else acc
    let acc2 := if tLo < p1 ∧ p1 < tHi then insertInt p1 acc1 else acc1
    buildBreakpointsAux wPix tLo tHi delta vMin k acc2

lemma buildBreakpointsAux_inv (wPix : ℕ) (tLo tHi delta : ℤ) (vMin : ℕ) :
    ∀ (len : ℕ) (acc : List ℤ),
      acc.Pairwise (· < ·) →
      (∀ z ∈ acc, tLo ≤ z ∧ z ≤ tHi) →
      (∀ z ∈ acc, z ∈ buildBreakpointsAux wPix tLo tHi delta vMin len acc) ∧
      (buildBreakpointsAux wPix tLo tHi delta vMin len acc).Pairwise (· < ·) ∧
      (∀ z ∈ buildBreakpointsAux wPix tLo tHi delta vMin len acc, tLo ≤ z ∧ z ≤ tHi) ∧
      (∀ k < len,
        let vi := vMin + k
        let p0 : ℤ := (vi : ℤ) * (wPix : ℤ) - delta
        let p1 : ℤ := ((vi : ℤ) + 1) * (wPix : ℤ) + delta
        (tLo < p0 ∧ p0 < tHi → p0 ∈ buildBreakpointsAux wPix tLo tHi delta vMin len acc) ∧
        (tLo < p1 ∧ p1 < tHi → p1 ∈ buildBreakpointsAux wPix tLo tHi delta vMin len acc))
  | 0, acc, hP, hBd => ⟨fun _ h => h, hP, hBd, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | len + 1, acc, hP, hBd => by
    unfold buildBreakpointsAux
    set vi := vMin + len
    set p0 : ℤ := (vi : ℤ) * (wPix : ℤ) - delta
    set p1 : ℤ := ((vi : ℤ) + 1) * (wPix : ℤ) + delta
    set acc1 := if tLo < p0 ∧ p0 < tHi then insertInt p0 acc else acc
    set acc2 := if tLo < p1 ∧ p1 < tHi then insertInt p1 acc1 else acc1
    have hAcc1_mem : ∀ z ∈ acc, z ∈ acc1 := by
      intro z hz; dsimp only [acc1]; split_ifs
      · exact (insertInt_mem p0 z acc).mpr (Or.inr hz)
      · exact hz
    have hAcc1_P : acc1.Pairwise (· < ·) := by
      dsimp only [acc1]; split_ifs
      · exact insertInt_pairwise p0 acc hP
      · exact hP
    have hAcc1_Bd : ∀ z ∈ acc1, tLo ≤ z ∧ z ≤ tHi := by
      intro z hz; dsimp only [acc1] at hz; split_ifs at hz with h0
      · rcases (insertInt_mem p0 z acc).mp hz with rfl | hacc
        · omega
        · exact hBd z hacc
      · exact hBd z hz
    have hAcc2_mem : ∀ z ∈ acc1, z ∈ acc2 := by
      intro z hz; dsimp only [acc2]; split_ifs
      · exact (insertInt_mem p1 z acc1).mpr (Or.inr hz)
      · exact hz
    have hAcc2_P : acc2.Pairwise (· < ·) := by
      dsimp only [acc2]; split_ifs
      · exact insertInt_pairwise p1 acc1 hAcc1_P
      · exact hAcc1_P
    have hAcc2_Bd : ∀ z ∈ acc2, tLo ≤ z ∧ z ≤ tHi := by
      intro z hz; dsimp only [acc2] at hz; split_ifs at hz with h1
      · rcases (insertInt_mem p1 z acc1).mp hz with rfl | hacc1
        · omega
        · exact hAcc1_Bd z hacc1
      · exact hAcc1_Bd z hz
    have ⟨ihMem, ihP, ihBd, ihPts⟩ := buildBreakpointsAux_inv wPix tLo tHi delta vMin len acc2 hAcc2_P hAcc2_Bd
    refine ⟨fun z hz => ihMem z (hAcc2_mem z (hAcc1_mem z hz)), ihP, ihBd, ?_⟩
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ihPts k hlt
    · constructor
      · intro h0
        have hp0 : p0 ∈ acc1 := by dsimp only [acc1]; rw [if_pos h0]; exact (insertInt_mem p0 p0 acc).mpr (Or.inl rfl)
        exact ihMem p0 (hAcc2_mem p0 hp0)
      · intro h1
        have hp1 : p1 ∈ acc2 := by dsimp only [acc2]; rw [if_pos h1]; exact (insertInt_mem p1 p1 acc1).mpr (Or.inl rfl)
        exact ihMem p1 hp1

/-- Pure structural-recursive version of `exactDilatedColIntegral` (identical fast paths + sorted breakpoints). -/
def pureDilatedColIntegral (grid : Array ℕ) (rowOff M wPix : ℕ) (tLo tHi delta : ℤ) : ℕ :=
  if tLo ≥ tHi then 0
  else
    let loSh := tLo - delta
    let hiSh := tHi + delta
    let wI : ℤ := (wPix : ℤ)
    let mI : ℤ := (M : ℤ)
    if hiSh ≤ 0 ∨ loSh ≥ mI * wI then 0
    else
      let vMin : ℕ := if loSh < 0 then 0 else Int.toNat (loSh / wI)
      let vMaxRaw : ℤ := hiSh / wI
      if vMaxRaw < 0 then 0
      else
        let vMax : ℕ := Nat.min (M - 1) (Int.toNat vMaxRaw)
        if vMin > vMax then 0
        else
          let len := vMax - vMin + 1
          let rFirst := grid[rowOff + vMin]!
          let allZero := (List.range len).all fun k => decide (grid[rowOff + (vMin + k)]! = 0)
          if allZero then 0
          else
            let allEq := (List.range len).all fun k => decide (grid[rowOff + (vMin + k)]! = rFirst)
            if allEq then
              let a : ℤ := (vMin : ℤ) * wI - delta
              let b : ℤ := ((vMax + 1 : ℕ) : ℤ) * wI + delta
              let cLo := if tLo > a then tLo else a
              let cHi := if tHi < b then tHi else b
              if cHi > cLo then Int.toNat (cHi - cLo) * rFirst else 0
            else
              let pts := buildBreakpointsAux wPix tLo tHi delta vMin len [tLo, tHi]
              breakpointSum grid rowOff M wPix delta pts

/-- Core pointwise domination: for any `x' ∈ (u/M, (u+1)/M)` whose centerline coordinate `T(x')`
    lies strictly inside `(e0, e1)` containing no pixel dilation breakpoints, `gridDensity` is
    bounded above by `intervalCoverMax ... e0 e1 M / B`! -/
lemma extendZero_gridDensity_le_of_T_in_Ioo
    {M B q nS a b m u : ℕ} (hM : 0 < M) (hB : 0 < B) (hq : 0 < q) (hnS : 0 < nS) (hu : u < M)
    (grid : Array ℕ) {x y s x' : ℝ}
    (hBox : InRealDyadicBox M q a b x y)
    (hsL : ((2 * m + 1 : ℤ) - (nS : ℤ) - 1 : ℝ) / (nS : ℝ) ≤ s)
    (hsR : s ≤ ((2 * m + 1 : ℤ) - (nS : ℤ) + 1 : ℝ) / (nS : ℝ))
    (hxpL : (u : ℝ) / (M : ℝ) ≤ x') (hxpR : x' < ((u + 1 : ℕ) : ℝ) / (M : ℝ))
    {e0 e1 : ℤ}
    (hNoBreak : ∀ vi < M,
      ¬ (e0 < (vi : ℤ) * ((2 * q * nS : ℕ) : ℤ) -
          ((nS + ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs +
            max (((2 * q * u : ℤ) - (2 * a + 1 : ℤ)).natAbs)
                ((((2 * q * u : ℤ) - (2 * a + 1 : ℤ)) + (2 * q : ℤ)).natAbs) + 1 : ℕ) : ℤ) ∧
         (vi : ℤ) * ((2 * q * nS : ℕ) : ℤ) -
          ((nS + ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs +
            max (((2 * q * u : ℤ) - (2 * a + 1 : ℤ)).natAbs)
                ((((2 * q * u : ℤ) - (2 * a + 1 : ℤ)) + (2 * q : ℤ)).natAbs) + 1 : ℕ) : ℤ) < e1) ∧
      ¬ (e0 < ((vi : ℤ) + 1) * ((2 * q * nS : ℕ) : ℤ) +
          ((nS + ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs +
            max (((2 * q * u : ℤ) - (2 * a + 1 : ℤ)).natAbs)
                ((((2 * q * u : ℤ) - (2 * a + 1 : ℤ)) + (2 * q : ℤ)).natAbs) + 1 : ℕ) : ℤ) ∧
         ((vi : ℤ) + 1) * ((2 * q * nS : ℕ) : ℤ) +
          ((nS + ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs +
            max (((2 * q * u : ℤ) - (2 * a + 1 : ℤ)).natAbs)
                ((((2 * q * u : ℤ) - (2 * a + 1 : ℤ)) + (2 * q : ℤ)).natAbs) + 1 : ℕ) : ℤ) < e1))
    (hTin : let D : ℝ := ((2 * q * M * nS : ℕ) : ℝ)
            let xc : ℝ := ((2 * a + 1 : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ)
            let yc : ℝ := ((2 * b + 1 : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ)
            let sm : ℝ := (((2 * m + 1 : ℤ) - (nS : ℤ) : ℤ) : ℝ) / (nS : ℝ)
            (e0 : ℝ) < D * (yc + sm * (x' - xc)) ∧ D * (yc + sm * (x' - xc)) < (e1 : ℝ)) :
    let smInt : ℤ := (2 * m + 1 : ℤ) - (nS : ℤ)
    let dL : ℤ := (2 * q * u : ℤ) - (2 * a + 1 : ℤ)
    let dR : ℤ := dL + (2 * q : ℤ)
    let delta : ℤ := ((nS + smInt.natAbs + max dL.natAbs dR.natAbs + 1 : ℕ) : ℤ)
    extendZero (gridDensity M B grid) (x', y + s * (x' - x)) ≤
      ((intervalCoverMax grid (u * M) (2 * q * nS) delta e0 e1 M : ℕ) : ℝ) / (B : ℝ) := by
  intro smInt dL dR delta
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  set y' := y + s * (x' - x)
  unfold extendZero gridDensity
  by_cases hIn : 0 ≤ x' ∧ x' < 1 ∧ 0 ≤ y' ∧ y' < 1
  · have hIn' : 0 ≤ x' ∧ x' ≤ 1 ∧ 0 ≤ y' ∧ y' ≤ 1 := ⟨hIn.1, hIn.2.1.le, hIn.2.2.1, hIn.2.2.2.le⟩
    rw [if_pos hIn', if_pos hIn]
    have huEq : Nat.floor (x' * (M : ℝ)) = u := by
      rw [Nat.floor_eq_iff (mul_nonneg hIn.1 hMpos.le)]
      exact ⟨(div_le_iff₀ hMpos).mp hxpL, by have := (lt_div_iff₀ hMpos).mp hxpR; push_cast at this; exact this⟩
    set vi := Nat.floor (y' * (M : ℝ))
    have hviLt : vi < M := by
      rw [Nat.floor_lt (mul_nonneg hIn.2.2.1 hMpos.le)]; nlinarith [hIn.2.2.2]
    rw [huEq]
    apply div_le_div_of_nonneg_right _ hBpos.le
    -- Apply ray_deviation_real_bound
    have hRay := ray_deviation_real_bound M q nS a b m u hM hq hnS hBox.1 hBox.2.1 hBox.2.2.1 hBox.2.2.2 hsL hsR hxpL hxpR.le
    dsimp only at hRay hTin
    set D : ℝ := ((2 * q * M * nS : ℕ) : ℝ)
    set wPix : ℕ := 2 * q * nS
    set T : ℝ := D * (((2 * b + 1 : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ) +
      ((smInt : ℝ) / (nS : ℝ)) * (x' - ((2 * a + 1 : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ)))
    have hD_eq : D = (M : ℝ) * (wPix : ℝ) := by dsimp only [D, wPix]; push_cast; ring
    have hDev : |D * y' - T| ≤ (delta : ℝ) := by
      have hEq : D * y' - T = D * (y' - (((2 * b + 1 : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ) +
        ((smInt : ℝ) / (nS : ℝ)) * (x' - ((2 * a + 1 : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ)))) := by
        dsimp only [T]; ring
      rw [hEq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ D)]
      exact hRay
    have hViLo : (vi : ℝ) * (wPix : ℝ) ≤ D * y' := by
      rw [hD_eq]
      have h1 : (vi : ℝ) ≤ y' * (M : ℝ) := Nat.floor_le (mul_nonneg hIn.2.2.1 hMpos.le)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (wPix : ℝ))
      linarith
    have hViHi : D * y' ≤ ((vi : ℝ) + 1) * (wPix : ℝ) := by
      rw [hD_eq]
      have h1 : y' * (M : ℝ) ≤ (vi : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (wPix : ℝ))
      linarith
    have hAbs := abs_le.mp hDev
    have hTlo : ((vi : ℤ) * (wPix : ℤ) - delta : ℤ) < e1 := by
      have hR : (((vi : ℤ) * (wPix : ℤ) - delta : ℤ) : ℝ) < (e1 : ℝ) := by
        push_cast; linarith [hTin.2]
      exact_mod_cast hR
    have hThi : e0 < (((vi : ℤ) + 1) * (wPix : ℤ) + delta : ℤ) := by
      have hR : (e0 : ℝ) < ((((vi : ℤ) + 1) * (wPix : ℤ) + delta : ℤ) : ℝ) := by
        push_cast; linarith [hTin.1]
      exact_mod_cast hR
    have ⟨hnb0, hnb1⟩ := hNoBreak vi hviLt
    have hCov : (vi : ℤ) * (wPix : ℤ) - delta ≤ e0 ∧ e1 ≤ ((vi : ℤ) + 1) * (wPix : ℤ) + delta := by
      constructor <;> omega
    -- Now prove grid[u * M + vi]! ≤ intervalCoverMax grid (u * M) wPix delta e0 e1 M
    have hLeNat : ∀ k, vi < k → grid[u * M + vi]! ≤ intervalCoverMax grid (u * M) wPix delta e0 e1 k := by
      intro k
      induction k with
      | zero => intro hlt; exact absurd hlt (Nat.not_lt_zero _)
      | succ k ih =>
        intro hlt
        unfold intervalCoverMax
        dsimp only
        by_cases heq : vi = k
        · subst heq
          split_ifs with h
          · exact Nat.le_max_right _ _
          · exfalso; exact h hCov
        · have hlt' : vi < k := by omega
          have ih' := ih hlt'
          split_ifs
          · exact Nat.le_trans ih' (Nat.le_max_left _ _)
          · exact ih'
    exact_mod_cast hLeNat M hviLt
  · have hZero : (if 0 ≤ x' ∧ x' ≤ 1 ∧ 0 ≤ y' ∧ y' ≤ 1 then
        if 0 ≤ x' ∧ x' < 1 ∧ 0 ≤ y' ∧ y' < 1 then
          ((grid[Nat.floor (x' * (M : ℝ)) * M + Nat.floor (y' * (M : ℝ))]! : ℕ) : ℝ) / (B : ℝ)
        else 0
      else 0) = 0 := by rw [if_neg hIn]; split_ifs <;> rfl
    rw [hZero]; positivity

/-- Linear change-of-variables column bound over any sorted breakpoint list `pts` spanning `[tLo, tHi]`. -/
lemma col_integral_le_breakpointSum
    {M B q nS a b m u : ℕ} (hM : 0 < M) (hB : 0 < B) (hq : 0 < q) (hnS : 0 < nS)
    (hEven : nS % 2 = 0) (hu : u < M)
    (grid : Array ℕ) {x y s : ℝ}
    (hBox : InRealDyadicBox M q a b x y)
    (hsL : ((2 * m + 1 : ℤ) - (nS : ℤ) - 1 : ℝ) / (nS : ℝ) ≤ s)
    (hsR : s ≤ ((2 * m + 1 : ℤ) - (nS : ℤ) + 1 : ℝ) / (nS : ℝ))
    (pts : List ℤ) (hSorted : pts.Pairwise (· < ·))
    (hHead : pts.head? = some (min (((2 * b + 1) * nS : ℤ) + ((2 * m + 1 : ℤ) - (nS : ℤ)) * ((2 * q * u : ℤ) - (2 * a + 1 : ℤ)))
                                   (((2 * b + 1) * nS : ℤ) + ((2 * m + 1 : ℤ) - (nS : ℤ)) * (((2 * q * u : ℤ) - (2 * a + 1 : ℤ)) + (2 * q : ℤ)))))
    (hLast : pts.getLast? = some (max (((2 * b + 1) * nS : ℤ) + ((2 * m + 1 : ℤ) - (nS : ℤ)) * ((2 * q * u : ℤ) - (2 * a + 1 : ℤ)))
                                      (((2 * b + 1) * nS : ℤ) + ((2 * m + 1 : ℤ) - (nS : ℤ)) * (((2 * q * u : ℤ) - (2 * a + 1 : ℤ)) + (2 * q : ℤ)))))
    (hNoBreak : ∀ e0 e1, (e0, e1) ∈ pts.zip pts.tail →
      ∀ vi < M,
        let smInt : ℤ := (2 * m + 1 : ℤ) - (nS : ℤ)
        let dL : ℤ := (2 * q * u : ℤ) - (2 * a + 1 : ℤ)
        let dR : ℤ := dL + (2 * q : ℤ)
        let delta : ℤ := ((nS + smInt.natAbs + max dL.natAbs dR.natAbs + 1 : ℕ) : ℤ)
        ¬ (e0 < (vi : ℤ) * ((2 * q * nS : ℕ) : ℤ) - delta ∧ (vi : ℤ) * ((2 * q * nS : ℕ) : ℤ) - delta < e1) ∧
        ¬ (e0 < ((vi : ℤ) + 1) * ((2 * q * nS : ℕ) : ℤ) + delta ∧ ((vi : ℤ) + 1) * ((2 * q * nS : ℕ) : ℤ) + delta < e1)) :
    let smInt : ℤ := (2 * m + 1 : ℤ) - (nS : ℤ)
    let dL : ℤ := (2 * q * u : ℤ) - (2 * a + 1 : ℤ)
    let dR : ℤ := dL + (2 * q : ℤ)
    let delta : ℤ := ((nS + smInt.natAbs + max dL.natAbs dR.natAbs + 1 : ℕ) : ℤ)
    let span : ℕ := 2 * q * smInt.natAbs
    ∫ x' in ((u : ℝ) / (M : ℝ))..(((u + 1 : ℕ) : ℝ) / (M : ℝ)),
      extendZero (gridDensity M B grid) (x', y + s * (x' - x)) ≤
      (breakpointSum grid (u * M) M (2 * q * nS) delta pts : ℝ) / ((M * B * span : ℕ) : ℝ) := by
  intro smInt dL dR delta span
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hnSpos : (0 : ℝ) < (nS : ℝ) := Nat.cast_pos.mpr hnS
  have hSmNe : smInt ≠ 0 := by dsimp only [smInt]; omega
  have hSmNeR : (smInt : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hSmNe
  have hAbsSmPos : 0 < smInt.natAbs := Int.natAbs_pos.mpr hSmNe
  have hSpanPos : (0 : ℝ) < (span : ℝ) := by dsimp only [span]; positivity
  have hDenPos : (0 : ℝ) < ((M * B * span : ℕ) : ℝ) := by push_cast; positivity
  set y0H : ℤ := ((2 * b + 1) * nS : ℤ)
  set yL : ℤ := y0H + smInt * dL
  set yR : ℤ := y0H + smInt * dR
  set tLo : ℤ := min yL yR
  set tHi : ℤ := max yL yR
  set D : ℝ := ((2 * q * M * nS : ℕ) : ℝ)
  set xc : ℝ := ((2 * a + 1 : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ)
  set yc : ℝ := ((2 * b + 1 : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ)
  set sm : ℝ := (smInt : ℝ) / (nS : ℝ)
  -- Affine map xOfT(e) inverting T(x') = D * (yc + sm * (x' - xc))
  let xOfT : ℤ → ℝ := fun e => (((e : ℝ) - (y0H : ℝ)) / (smInt : ℝ) + ((2 * a + 1 : ℕ) : ℝ)) / ((2 * q * M : ℕ) : ℝ)
  have hT_eq : ∀ x' : ℝ, D * (yc + sm * (x' - xc)) =
      (y0H : ℝ) + (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * x' - ((2 * a + 1 : ℕ) : ℝ)) := by
    intro x'; dsimp only [D, xc, yc, sm, y0H]; push_cast; field_simp [hqpos.ne', hMpos.ne', hnSpos.ne'] <;> ring
  have hT_xOfT : ∀ e : ℤ, D * (yc + sm * (xOfT e - xc)) = (e : ℝ) := by
    intro e; rw [hT_eq]; dsimp only [xOfT]; push_cast; field_simp [hqpos.ne', hMpos.ne', hSmNeR] <;> ring
  have hxOfT_yL : xOfT yL = (u : ℝ) / (M : ℝ) := by
    dsimp only [xOfT, yL, dL]; push_cast; field_simp [hqpos.ne', hMpos.ne', hSmNeR] <;> ring
  have hxOfT_yR : xOfT yR = ((u + 1 : ℕ) : ℝ) / (M : ℝ) := by
    dsimp only [xOfT, yR, dR, dL]; push_cast; field_simp [hqpos.ne', hMpos.ne', hSmNeR] <;> ring
  set f : ℝ → ℝ := fun x' => extendZero (gridDensity M B grid) (x', y + s * (x' - x))
  have hfInt : ∀ p q', IntervalIntegrable f volume p q' := fun p q' =>
    intervalIntegrable_gridDensity_lineH hM B grid x y s p q'
  -- Step bound for a single adjacent pair (e0, e1) with tLo ≤ e0 < e1 ≤ tHi
  have hSegBound : ∀ e0 e1 : ℤ, tLo ≤ e0 → e0 < e1 → e1 ≤ tHi →
      (∀ vi < M,
        ¬ (e0 < (vi : ℤ) * ((2 * q * nS : ℕ) : ℤ) - delta ∧ (vi : ℤ) * ((2 * q * nS : ℕ) : ℤ) - delta < e1) ∧
        ¬ (e0 < ((vi : ℤ) + 1) * ((2 * q * nS : ℕ) : ℤ) + delta ∧ ((vi : ℤ) + 1) * ((2 * q * nS : ℕ) : ℤ) + delta < e1)) →
      ∫ x' in (min (xOfT e0) (xOfT e1))..(max (xOfT e0) (xOfT e1)), f x' ≤
        (((Int.toNat (e1 - e0) * intervalCoverMax grid (u * M) (2 * q * nS) delta e0 e1 M : ℕ) : ℝ)) /
          ((M * B * span : ℕ) : ℝ) := by
    intro e0 e1 hgeLo hlt hleHi hnb
    have hDiffPos : (0 : ℝ) < (e1 : ℝ) - (e0 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < e1 - e0)
    have hLen : max (xOfT e0) (xOfT e1) - min (xOfT e0) (xOfT e1) =
        ((e1 : ℝ) - (e0 : ℝ)) / ((M : ℝ) * (span : ℝ)) := by
      have hSub : xOfT e1 - xOfT e0 = ((e1 : ℝ) - (e0 : ℝ)) / (((2 * q * M : ℕ) : ℝ) * (smInt : ℝ)) := by
        dsimp only [xOfT]; push_cast; field_simp [hqpos.ne', hMpos.ne', hSmNeR] <;> ring
      have hAbsSpan : |(smInt : ℝ)| = (smInt.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hMaxMin : max (xOfT e0) (xOfT e1) - min (xOfT e0) (xOfT e1) = |xOfT e1 - xOfT e0| := by
        rcases le_total (xOfT e0) (xOfT e1) with h | h
        · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]
        · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]; ring
      rw [hMaxMin, hSub, abs_div, abs_of_pos hDiffPos, abs_mul, abs_of_pos (by positivity), hAbsSpan]
      dsimp only [span]; push_cast; ring
    have h2qM : (0 : ℝ) < ((2 * q * M : ℕ) : ℝ) := by positivity
    have hIntLe := integral_le_const_of_Ioo (min_le_max (a := xOfT e0) (b := xOfT e1))
      (hfInt (min (xOfT e0) (xOfT e1)) (max (xOfT e0) (xOfT e1)))
      (C := ((intervalCoverMax grid (u * M) (2 * q * nS) delta e0 e1 M : ℕ) : ℝ) / (B : ℝ))
      (fun x' hx' => by
        -- Show x' ∈ [u/M, (u+1)/M) and e0 < T(x') < e1
        have hTbounds : (e0 : ℝ) < D * (yc + sm * (x' - xc)) ∧ D * (yc + sm * (x' - xc)) < (e1 : ℝ) ∧
            (u : ℝ) / (M : ℝ) ≤ x' ∧ x' < ((u + 1 : ℕ) : ℝ) / (M : ℝ) := by
          rcases lt_or_gt_of_ne hSmNe with hNeg | hPos
          · have hSmNegR : (smInt : ℝ) < 0 := Int.cast_lt_zero.mpr hNeg
            have hMono : ∀ a1 a2 : ℤ, a1 ≤ a2 → xOfT a2 ≤ xOfT a1 := fun a1 a2 hle => by
              dsimp only [xOfT]
              apply div_le_div_of_nonneg_right _ h2qM.le
              have hdiv : ((a2 : ℝ) - (y0H : ℝ)) / (smInt : ℝ) ≤ ((a1 : ℝ) - (y0H : ℝ)) / (smInt : ℝ) := by
                rw [div_eq_mul_inv, div_eq_mul_inv]
                exact mul_le_mul_of_nonpos_right
                  (by exact_mod_cast (by omega : a1 - y0H ≤ a2 - y0H)) (inv_nonpos.mpr hSmNegR.le)
              linarith
            have hxOrd : xOfT e1 ≤ xOfT e0 := hMono e0 e1 hlt.le
            rw [min_eq_right hxOrd, max_eq_left hxOrd] at hx'
            have hyOrd : yR ≤ yL := by
              dsimp only [yL, yR, dR]; rw [mul_add]
              linarith [mul_nonpos_of_nonpos_of_nonneg hNeg.le (by omega : (0 : ℤ) ≤ (2 * q : ℤ))]
            have htLoEq : tLo = yR := min_eq_right hyOrd
            have htHiEq : tHi = yL := max_eq_left hyOrd
            have hxLo : (u : ℝ) / (M : ℝ) ≤ x' := by
              rw [← hxOfT_yL, ← htHiEq]; exact le_trans (hMono e1 tHi hleHi) hx'.1.le
            have hxHi : x' < ((u + 1 : ℕ) : ℝ) / (M : ℝ) := by
              rw [← hxOfT_yR, ← htLoEq]; exact lt_of_lt_of_le hx'.2 (hMono tLo e0 hgeLo)
            have hT1 : (e0 : ℝ) < D * (yc + sm * (x' - xc)) := by
              rw [← hT_xOfT e0, hT_eq, hT_eq]
              have h1 := mul_lt_mul_of_pos_left hx'.2 h2qM
              have h2 : (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * xOfT e0 - ((2 * a + 1 : ℕ) : ℝ)) <
                  (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * x' - ((2 * a + 1 : ℕ) : ℝ)) :=
                mul_lt_mul_of_neg_left (by linarith) hSmNegR
              linarith
            have hT2 : D * (yc + sm * (x' - xc)) < (e1 : ℝ) := by
              rw [← hT_xOfT e1, hT_eq, hT_eq]
              have h1 := mul_lt_mul_of_pos_left hx'.1 h2qM
              have h2 : (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * x' - ((2 * a + 1 : ℕ) : ℝ)) <
                  (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * xOfT e1 - ((2 * a + 1 : ℕ) : ℝ)) :=
                mul_lt_mul_of_neg_left (by linarith) hSmNegR
              linarith
            exact ⟨hT1, hT2, hxLo, hxHi⟩
          · have hSmPosR : (0 : ℝ) < (smInt : ℝ) := Int.cast_pos.mpr hPos
            have hMono : ∀ a1 a2 : ℤ, a1 ≤ a2 → xOfT a1 ≤ xOfT a2 := fun a1 a2 hle => by
              dsimp only [xOfT]
              apply div_le_div_of_nonneg_right _ h2qM.le
              have hdiv : ((a1 : ℝ) - (y0H : ℝ)) / (smInt : ℝ) ≤ ((a2 : ℝ) - (y0H : ℝ)) / (smInt : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast (by omega : a1 - y0H ≤ a2 - y0H)) hSmPosR.le
              linarith
            have hxOrd : xOfT e0 ≤ xOfT e1 := hMono e0 e1 hlt.le
            rw [min_eq_left hxOrd, max_eq_right hxOrd] at hx'
            have hyOrd : yL ≤ yR := by
              dsimp only [yL, yR, dR]; rw [mul_add]
              linarith [mul_nonneg hPos.le (by omega : (0 : ℤ) ≤ (2 * q : ℤ))]
            have htLoEq : tLo = yL := min_eq_left hyOrd
            have htHiEq : tHi = yR := max_eq_right hyOrd
            have hxLo : (u : ℝ) / (M : ℝ) ≤ x' := by
              rw [← hxOfT_yL, ← htLoEq]; exact le_trans (hMono tLo e0 hgeLo) hx'.1.le
            have hxHi : x' < ((u + 1 : ℕ) : ℝ) / (M : ℝ) := by
              rw [← hxOfT_yR, ← htHiEq]; exact lt_of_lt_of_le hx'.2 (hMono e1 tHi hleHi)
            have hT1 : (e0 : ℝ) < D * (yc + sm * (x' - xc)) := by
              rw [← hT_xOfT e0, hT_eq, hT_eq]
              have h1 := mul_lt_mul_of_pos_left hx'.1 h2qM
              have h2 : (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * xOfT e0 - ((2 * a + 1 : ℕ) : ℝ)) <
                  (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * x' - ((2 * a + 1 : ℕ) : ℝ)) :=
                mul_lt_mul_of_pos_left (by linarith) hSmPosR
              linarith
            have hT2 : D * (yc + sm * (x' - xc)) < (e1 : ℝ) := by
              rw [← hT_xOfT e1, hT_eq, hT_eq]
              have h1 := mul_lt_mul_of_pos_left hx'.2 h2qM
              have h2 : (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * x' - ((2 * a + 1 : ℕ) : ℝ)) <
                  (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * xOfT e1 - ((2 * a + 1 : ℕ) : ℝ)) :=
                mul_lt_mul_of_pos_left (by linarith) hSmPosR
              linarith
            exact ⟨hT1, hT2, hxLo, hxHi⟩
        exact extendZero_gridDensity_le_of_T_in_Ioo hM hB hq hnS hu grid hBox hsL hsR
          hTbounds.2.2.1 hTbounds.2.2.2 hnb ⟨hTbounds.1, hTbounds.2.1⟩)
    have hToNat : ((Int.toNat (e1 - e0) : ℕ) : ℝ) = (e1 : ℝ) - (e0 : ℝ) := by
      have : ((Int.toNat (e1 - e0) : ℕ) : ℤ) = e1 - e0 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    calc ∫ x' in (min (xOfT e0) (xOfT e1))..(max (xOfT e0) (xOfT e1)), f x'
        ≤ (((intervalCoverMax grid (u * M) (2 * q * nS) delta e0 e1 M : ℕ) : ℝ) / (B : ℝ)) *
            (max (xOfT e0) (xOfT e1) - min (xOfT e0) (xOfT e1)) := hIntLe
      _ = (((intervalCoverMax grid (u * M) (2 * q * nS) delta e0 e1 M : ℕ) : ℝ) / (B : ℝ)) *
            (((Int.toNat (e1 - e0) : ℕ) : ℝ) / ((M : ℝ) * (span : ℝ))) := by rw [hLen, hToNat]
      _ = (((Int.toNat (e1 - e0) * intervalCoverMax grid (u * M) (2 * q * nS) delta e0 e1 M : ℕ) : ℝ)) /
            ((M * B * span : ℕ) : ℝ) := by push_cast; field_simp [hMpos.ne', hBpos.ne', hSpanPos.ne'] <;> ring
  -- Induct over the strictly sorted breakpoint list `xs` from `eStart` to `eEnd`
  have hListBound : ∀ (xs : List ℤ) (eStart eEnd : ℤ),
      xs.Pairwise (· < ·) →
      xs.head? = some eStart → xs.getLast? = some eEnd →
      tLo ≤ eStart → eEnd ≤ tHi →
      (∀ e0 e1, (e0, e1) ∈ xs.zip xs.tail →
        ∀ vi < M,
          ¬ (e0 < (vi : ℤ) * ((2 * q * nS : ℕ) : ℤ) - delta ∧ (vi : ℤ) * ((2 * q * nS : ℕ) : ℤ) - delta < e1) ∧
          ¬ (e0 < ((vi : ℤ) + 1) * ((2 * q * nS : ℕ) : ℤ) + delta ∧ ((vi : ℤ) + 1) * ((2 * q * nS : ℕ) : ℤ) + delta < e1)) →
      ∫ x' in (min (xOfT eStart) (xOfT eEnd))..(max (xOfT eStart) (xOfT eEnd)), f x' ≤
        (breakpointSum grid (u * M) M (2 * q * nS) delta xs : ℝ) / ((M * B * span : ℕ) : ℝ) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ hH; simp at hH
    | cons a rest ih =>
      intro eStart eEnd hP hH hL hge hle hnb
      simp only [List.head?_cons, Option.some.injEq] at hH
      subst hH
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hL
        subst hL
        simp [breakpointSum]
      | cons b rest' =>
        rw [List.pairwise_cons] at hP
        have hab : a < b := hP.1 b List.mem_cons_self
        have hL' : (b :: rest').getLast? = some eEnd := hL
        have hHeadNb : ∀ vi < M,
            ¬ (a < (vi : ℤ) * ((2 * q * nS : ℕ) : ℤ) - delta ∧ (vi : ℤ) * ((2 * q * nS : ℕ) : ℤ) - delta < b) ∧
            ¬ (a < ((vi : ℤ) + 1) * ((2 * q * nS : ℕ) : ℤ) + delta ∧ ((vi : ℤ) + 1) * ((2 * q * nS : ℕ) : ℤ) + delta < b) :=
          hnb a b (by simp [List.zip])
        have hTailNb : ∀ e0 e1, (e0, e1) ∈ (b :: rest').zip (b :: rest').tail →
            ∀ vi < M,
              ¬ (e0 < (vi : ℤ) * ((2 * q * nS : ℕ) : ℤ) - delta ∧ (vi : ℤ) * ((2 * q * nS : ℕ) : ℤ) - delta < e1) ∧
              ¬ (e0 < ((vi : ℤ) + 1) * ((2 * q * nS : ℕ) : ℤ) + delta ∧ ((vi : ℤ) + 1) * ((2 * q * nS : ℕ) : ℤ) + delta < e1) :=
          fun e0 e1 hmem => hnb e0 e1 (by simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]; exact Or.inr hmem)
        have hbLeEnd : b ≤ eEnd := by
          have hmem : eEnd ∈ b :: rest' := List.mem_of_getLast? hL'
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hP.2).1 eEnd hrest).le
        have hSeg1 := hSegBound a b hge hab (le_trans hbLeEnd hle) hHeadNb
        have hSeg2 := ih b eEnd hP.2 rfl hL' (le_trans hge hab.le) hle hTailNb
        have hSplit :
            ∫ x' in (min (xOfT a) (xOfT eEnd))..(max (xOfT a) (xOfT eEnd)), f x' =
            (∫ x' in (min (xOfT a) (xOfT b))..(max (xOfT a) (xOfT b)), f x') +
            (∫ x' in (min (xOfT b) (xOfT eEnd))..(max (xOfT b) (xOfT eEnd)), f x') := by
          rcases lt_or_gt_of_ne hSmNe with hNeg | hPos
          · have hSmNegR : (smInt : ℝ) < 0 := Int.cast_lt_zero.mpr hNeg
            have hMono : ∀ a1 a2 : ℤ, a1 ≤ a2 → xOfT a2 ≤ xOfT a1 := fun a1 a2 hle => by
              dsimp only [xOfT]; apply div_le_div_of_nonneg_right _ (by positivity)
              have hdiv : ((a2 : ℝ) - (y0H : ℝ)) / (smInt : ℝ) ≤ ((a1 : ℝ) - (y0H : ℝ)) / (smInt : ℝ) := by
                rw [div_eq_mul_inv, div_eq_mul_inv]
                exact mul_le_mul_of_nonpos_right
                  (by exact_mod_cast (by omega : a1 - y0H ≤ a2 - y0H)) (inv_nonpos.mpr hSmNegR.le)
              linarith
            have h1 : xOfT b ≤ xOfT a := hMono a b hab.le
            have h2 : xOfT eEnd ≤ xOfT b := hMono b eEnd hbLeEnd
            rw [min_eq_right (le_trans h2 h1), max_eq_left (le_trans h2 h1),
                min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2, add_comm]
            exact (intervalIntegral.integral_add_adjacent_intervals (hfInt _ _) (hfInt _ _)).symm
          · have hSmPosR : (0 : ℝ) < (smInt : ℝ) := Int.cast_pos.mpr hPos
            have hMono : ∀ a1 a2 : ℤ, a1 ≤ a2 → xOfT a1 ≤ xOfT a2 := fun a1 a2 hle => by
              dsimp only [xOfT]; apply div_le_div_of_nonneg_right _ (by positivity)
              have hdiv : ((a1 : ℝ) - (y0H : ℝ)) / (smInt : ℝ) ≤ ((a2 : ℝ) - (y0H : ℝ)) / (smInt : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast (by omega : a1 - y0H ≤ a2 - y0H)) hSmPosR.le
              linarith
            have h1 : xOfT a ≤ xOfT b := hMono a b hab.le
            have h2 : xOfT b ≤ xOfT eEnd := hMono b eEnd hbLeEnd
            rw [min_eq_left (le_trans h1 h2), max_eq_right (le_trans h1 h2),
                min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2]
            exact (intervalIntegral.integral_add_adjacent_intervals (hfInt _ _) (hfInt _ _)).symm
        unfold breakpointSum
        simp only [gt_iff_lt, hab, ↓reduceIte, Nat.cast_add]
        rw [add_div, hSplit]
        exact add_le_add hSeg1 hSeg2
  have hMain := hListBound pts tLo tHi hSorted hHead hLast le_rfl le_rfl hNoBreak
  have hEndEq : min (xOfT tLo) (xOfT tHi) = (u : ℝ) / (M : ℝ) ∧
                max (xOfT tLo) (xOfT tHi) = ((u + 1 : ℕ) : ℝ) / (M : ℝ) := by
    have huLt : (u : ℝ) / (M : ℝ) ≤ ((u + 1 : ℕ) : ℝ) / (M : ℝ) := by
      apply div_le_div_of_nonneg_right _ hMpos.le; push_cast; linarith
    rcases le_total yL yR with h | h
    · dsimp only [tLo, tHi]; rw [min_eq_left h, max_eq_right h, hxOfT_yL, hxOfT_yR, min_eq_left huLt, max_eq_right huLt]
      exact ⟨rfl, rfl⟩
    · dsimp only [tLo, tHi]; rw [min_eq_right h, max_eq_left h, hxOfT_yL, hxOfT_yR, min_eq_right huLt, max_eq_left huLt]
      exact ⟨rfl, rfl⟩
  rw [hEndEq.1, hEndEq.2] at hMain
  exact hMain


end NoThreeInLine.Continuum
