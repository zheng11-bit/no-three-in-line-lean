import NoThreeInLine.Continuum.QuadtreeFastKernel
import NoThreeInLine.Continuum.QuadtreeBridge
import NoThreeInLine.Continuum.CanonicalPhase2Grid

/-!
# Pure-Kernel Soundness Bridge for Native-Precompiled `QuadtreeFastKernel` (`QuadtreeFast`)

**100% pure-kernel soundness bridge (`[propext, Classical.choice, Quot.sound]`, ZERO `sorry`,
ZERO `native_decide`!)** proving that `QuadtreeFastKernel.fastCheckQuadCert` (which imports ONLY
`Init` and compiles in `< 1s` to a standalone `-O3` native shared library via Lake
`precompileModules = true`) is **identically equal** to `QuadtreeBridge.pureCheckQuadCert`!

Exports `alphaRho_phase2_lt_of_fastQuadStages`, proving the exact `hPhase2Cert` hypothesis
required by `ConcreteFourRulesDef`!
-/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert QuadtreeFastKernel

/-- Canonical isomorphism `FastQuadCert → QuadCert`. -/
def QuadtreeFastKernel.FastQuadCert.toQuadCert : FastQuadCert → QuadCert
  | .leaf nS => .leaf nS
  | .split c00 c01 c10 c11 =>
    .split c00.toQuadCert c01.toQuadCert c10.toQuadCert c11.toQuadCert

private lemma fastAllEq_eq_list_all (grid : Array ℕ) (base target : ℕ) :
    ∀ len, fastAllEq grid base target len =
      ((List.range len).all fun k => decide (grid[base + k]! = target))
  | 0 => rfl
  | k + 1 => by
    rw [fastAllEq, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    have hEq : (grid[base + k]! == target) = decide (grid[base + k]! = target) := by
      by_cases h : grid[base + k]! = target <;> simp [h]
    rw [hEq, fastAllEq_eq_list_all grid base target k]
    cases decide (grid[base + k]! = target) <;> simp

private lemma fastIntervalCoverMax_acc (grid : Array ℕ) (rowOff wPix : ℕ) (delta e0 e1 : ℤ)
    (vMin : ℕ) : ∀ len acc,
    fastIntervalCoverMax grid rowOff wPix delta e0 e1 vMin len acc =
      Nat.max acc (fastIntervalCoverMax grid rowOff wPix delta e0 e1 vMin len 0)
  | 0, acc => by simp [fastIntervalCoverMax]
  | k + 1, acc => by
    unfold fastIntervalCoverMax
    dsimp only
    split_ifs
    · rw [fastIntervalCoverMax_acc grid rowOff wPix delta e0 e1 vMin k (Nat.max acc _),
          fastIntervalCoverMax_acc grid rowOff wPix delta e0 e1 vMin k (Nat.max 0 _)]
      simp only [Nat.zero_max, Nat.max_assoc]
    · exact fastIntervalCoverMax_acc grid rowOff wPix delta e0 e1 vMin k acc

private lemma intervalCoverMax_eq_zero_of_all_outside (grid : Array ℕ) (rowOff wPix : ℕ)
    (delta e0 e1 : ℤ) : ∀ (n : ℕ),
    (∀ vi < n, ¬ ((vi : ℤ) * (wPix : ℤ) - delta ≤ e0 ∧ e1 ≤ ((vi : ℤ) + 1) * (wPix : ℤ) + delta)) →
    intervalCoverMax grid rowOff wPix delta e0 e1 n = 0
  | 0, _ => rfl
  | n + 1, hOut => by
    unfold intervalCoverMax
    dsimp only
    have hN := hOut n (Nat.lt_succ_self n)
    have hP := intervalCoverMax_eq_zero_of_all_outside grid rowOff wPix delta e0 e1 n
      (fun vi hvi => hOut vi (Nat.lt_succ_of_lt hvi))
    simp only [Int.ofNat_eq_natCast, hN, ↓reduceIte, hP]

private lemma intervalCoverMax_eq_of_suffix_outside (grid : Array ℕ) (rowOff wPix : ℕ)
    (delta e0 e1 : ℤ) (a : ℕ) : ∀ (b : ℕ), a ≤ b →
    (∀ vi, a ≤ vi → vi < b → ¬ ((vi : ℤ) * (wPix : ℤ) - delta ≤ e0 ∧ e1 ≤ ((vi : ℤ) + 1) * (wPix : ℤ) + delta)) →
    intervalCoverMax grid rowOff wPix delta e0 e1 b = intervalCoverMax grid rowOff wPix delta e0 e1 a
  | 0, hab, _ => by rcases Nat.le_zero.mp hab with rfl; rfl
  | b + 1, hab, hOut => by
    rcases Nat.lt_or_eq_of_le hab with hlt | rfl
    · have haLe : a ≤ b := Nat.le_of_lt_succ hlt
      conv_lhs => unfold intervalCoverMax
      dsimp only
      have hB := hOut b haLe (Nat.lt_succ_self b)
      simp only [Int.ofNat_eq_natCast, hB, ↓reduceIte]
      exact intervalCoverMax_eq_of_suffix_outside grid rowOff wPix delta e0 e1 a b haLe
        (fun vi h1 h2 => hOut vi h1 (Nat.lt_succ_of_lt h2))
    · rfl

private lemma fastIntervalCoverMax_eq_intervalCoverMax_aux (grid : Array ℕ) (rowOff wPix : ℕ)
    (delta e0 e1 : ℤ) (vMin : ℕ)
    (hLow : ∀ vi < vMin, ¬ ((vi : ℤ) * (wPix : ℤ) - delta ≤ e0 ∧ e1 ≤ ((vi : ℤ) + 1) * (wPix : ℤ) + delta)) :
    ∀ len, fastIntervalCoverMax grid rowOff wPix delta e0 e1 vMin len 0 =
      intervalCoverMax grid rowOff wPix delta e0 e1 (vMin + len)
  | 0 => by
    rw [Nat.add_zero]
    exact (intervalCoverMax_eq_zero_of_all_outside grid rowOff wPix delta e0 e1 vMin hLow).symm
  | k + 1 => by
    have hAdd : vMin + (k + 1) = (vMin + k) + 1 := by omega
    rw [hAdd]
    unfold fastIntervalCoverMax intervalCoverMax
    dsimp only
    rw [fastIntervalCoverMax_acc]
    rw [fastIntervalCoverMax_eq_intervalCoverMax_aux grid rowOff wPix delta e0 e1 vMin hLow k]
    simp only [Int.ofNat_eq_natCast]
    split_ifs
    · simp only [Nat.zero_max, Nat.max_comm]
    · simp only [Nat.zero_max]

private lemma fastIntervalCoverMax_eq_intervalCoverMax (grid : Array ℕ) (rowOff M wPix : ℕ)
    (tLo tHi delta e0 e1 : ℤ) (vMin vMax : ℕ)
    (hwPos : 0 < wPix) (hvMaxLt : vMax < M)
    (hvMinEq : vMin = if tLo - delta < 0 then 0 else Int.toNat ((tLo - delta) / (wPix : ℤ)))
    (hvMaxEq : vMax = Nat.min (M - 1) (Int.toNat ((tHi + delta) / (wPix : ℤ))))
    (hHiNonneg : 0 ≤ (tHi + delta) / (wPix : ℤ))
    (he0Lo : tLo ≤ e0) (he1Hi : e1 ≤ tHi) (heLt : e0 < e1) (hvLe : vMin ≤ vMax) :
    fastIntervalCoverMax grid rowOff wPix delta e0 e1 vMin (vMax - vMin + 1) 0 =
      intervalCoverMax grid rowOff wPix delta e0 e1 M := by
  have hwI : (0 : ℤ) < (wPix : ℤ) := Int.natCast_pos.mpr hwPos
  have hLow : ∀ vi < vMin, ¬ ((vi : ℤ) * (wPix : ℤ) - delta ≤ e0 ∧ e1 ≤ ((vi : ℤ) + 1) * (wPix : ℤ) + delta) := by
    intro vi hvi hCov
    rw [hvMinEq] at hvi
    split_ifs at hvi with hNeg
    · exact Nat.not_lt_zero _ hvi
    · have hNN : 0 ≤ (tLo - delta) / (wPix : ℤ) := Int.ediv_nonneg (by omega) hwI.le
      have hVi1 : ((vi + 1 : ℕ) : ℤ) ≤ (tLo - delta) / (wPix : ℤ) := by
        have : vi + 1 ≤ Int.toNat ((tLo - delta) / (wPix : ℤ)) := hvi
        omega
      have hMul := Int.mul_le_mul_of_nonneg_right hVi1 hwI.le
      have hDivMul : (tLo - delta) / (wPix : ℤ) * (wPix : ℤ) ≤ tLo - delta := by
        have hEq := Int.mul_ediv_add_emod (tLo - delta) (wPix : ℤ)
        have hMod := Int.emod_nonneg (tLo - delta) hwI.ne'
        linarith
      push_cast at hMul
      linarith [hCov.2]
  have hHigh : ∀ vi, vMax + 1 ≤ vi → vi < M →
      ¬ ((vi : ℤ) * (wPix : ℤ) - delta ≤ e0 ∧ e1 ≤ ((vi : ℤ) + 1) * (wPix : ℤ) + delta) := by
    intro vi hvi hviM hCov
    have hVMaxLt : vMax < M - 1 := by omega
    have hVMaxEqK : vMax = Int.toNat ((tHi + delta) / (wPix : ℤ)) := by
      rw [hvMaxEq] at hVMaxLt ⊢
      by_cases hLe : Int.toNat ((tHi + delta) / (wPix : ℤ)) ≤ M - 1
      · exact Nat.min_eq_right hLe
      · have hEq : Nat.min (M - 1) (Int.toNat ((tHi + delta) / (wPix : ℤ))) = M - 1 := Nat.min_eq_left (by omega)
        omega
    have hViGe : (tHi + delta) / (wPix : ℤ) + 1 ≤ (vi : ℤ) := by
      have hCast : (vMax : ℤ) = (tHi + delta) / (wPix : ℤ) := by
        rw [hVMaxEqK]; exact Int.toNat_of_nonneg hHiNonneg
      omega
    have hMul := Int.mul_le_mul_of_nonneg_right hViGe hwI.le
    have hDivMod : (tHi + delta) < ((tHi + delta) / (wPix : ℤ) + 1) * (wPix : ℤ) := by
      have hEq := Int.mul_ediv_add_emod (tHi + delta) (wPix : ℤ)
      have hMod := Int.emod_lt_of_pos (tHi + delta) hwI
      linarith
    linarith [hCov.1]
  have hSum : vMin + (vMax - vMin + 1) = vMax + 1 := by omega
  rw [fastIntervalCoverMax_eq_intervalCoverMax_aux grid rowOff wPix delta e0 e1 vMin hLow (vMax - vMin + 1), hSum]
  exact (intervalCoverMax_eq_of_suffix_outside grid rowOff wPix delta e0 e1 (vMax + 1) M (by omega) hHigh).symm

private lemma fastBreakpointSum_eq_breakpointSum (grid : Array ℕ) (rowOff M wPix : ℕ)
    (tLo tHi delta : ℤ) (vMin vMax : ℕ)
    (hwPos : 0 < wPix) (hvMaxLt : vMax < M)
    (hvMinEq : vMin = if tLo - delta < 0 then 0 else Int.toNat ((tLo - delta) / (wPix : ℤ)))
    (hvMaxEq : vMax = Nat.min (M - 1) (Int.toNat ((tHi + delta) / (wPix : ℤ))))
    (hHiNonneg : 0 ≤ (tHi + delta) / (wPix : ℤ))
    (hvLe : vMin ≤ vMax) :
    ∀ pts : List ℤ, (∀ z ∈ pts, tLo ≤ z ∧ z ≤ tHi) →
      fastBreakpointSum grid rowOff wPix delta vMin (vMax - vMin + 1) pts =
        breakpointSum grid rowOff M wPix delta pts
  | [], _ => rfl
  | [_], _ => rfl
  | e0 :: e1 :: rest, hBd => by
    unfold fastBreakpointSum breakpointSum
    dsimp only
    have hRec := fastBreakpointSum_eq_breakpointSum grid rowOff M wPix tLo tHi delta vMin vMax
      hwPos hvMaxLt hvMinEq hvMaxEq hHiNonneg hvLe (e1 :: rest)
      (fun z hz => hBd z (List.mem_cons_of_mem e0 hz))
    rw [hRec]
    congr 1
    split_ifs with hgt
    · have he0 := hBd e0 List.mem_cons_self
      have he1 := hBd e1 (List.mem_cons_of_mem e0 List.mem_cons_self)
      rw [fastIntervalCoverMax_eq_intervalCoverMax grid rowOff M wPix tLo tHi delta e0 e1 vMin vMax
        hwPos hvMaxLt hvMinEq hvMaxEq hHiNonneg he0.1 he1.2 hgt hvLe]
    · rfl

private lemma fastInsertInt_eq (x : ℤ) : ∀ xs, fastInsertInt x xs = insertInt x xs
  | [] => rfl
  | y :: ys => by unfold fastInsertInt insertInt; split_ifs <;> simp [fastInsertInt_eq]

private lemma fastBuildBreakpointsAux_eq (wPix : ℕ) (tLo tHi delta : ℤ) (vMin : ℕ) :
    ∀ len acc, fastBuildBreakpointsAux wPix tLo tHi delta vMin len acc =
      buildBreakpointsAux wPix tLo tHi delta vMin len acc
  | 0, _ => rfl
  | k + 1, acc => by
    unfold fastBuildBreakpointsAux buildBreakpointsAux
    dsimp only
    simp only [fastInsertInt_eq]
    exact fastBuildBreakpointsAux_eq wPix tLo tHi delta vMin k _

theorem fastColIntegral_eq_pureDilatedColIntegral (grid : Array ℕ) (rowOff M wPix : ℕ)
    (tLo tHi delta : ℤ) (hM : 0 < M) (hwPos : 0 < wPix) :
    fastColIntegral grid rowOff M wPix tLo tHi delta =
      pureDilatedColIntegral grid rowOff M wPix tLo tHi delta := by
  unfold fastColIntegral pureDilatedColIntegral
  by_cases hGe : tLo ≥ tHi
  · simp only [hGe, ↓reduceIte]
  simp only [hGe, ↓reduceIte]
  set loSh := tLo - delta
  set hiSh := tHi + delta
  set wI : ℤ := (wPix : ℤ)
  set mI : ℤ := (M : ℤ)
  by_cases hOut : hiSh ≤ 0 ∨ loSh ≥ mI * wI
  · simp only [hOut, ↓reduceIte]
  simp only [hOut, ↓reduceIte]
  have hHiPos : 0 < hiSh := by omega
  have hHiDivEq : Int.toNat (hiSh / wI) = hiSh.toNat / wPix := by
    have h1 : hiSh = (hiSh.toNat : ℤ) := (Int.toNat_of_nonneg hHiPos.le).symm
    have h2 : (hiSh.toNat : ℤ) / (wPix : ℤ) = ((hiSh.toNat / wPix : ℕ) : ℤ) := rfl
    calc Int.toNat (hiSh / wI) = Int.toNat ((hiSh.toNat : ℤ) / (wPix : ℤ)) := by rw [← h1]
      _ = Int.toNat ((hiSh.toNat / wPix : ℕ) : ℤ) := by rw [h2]
      _ = hiSh.toNat / wPix := Int.toNat_natCast _
  have hLoDivEq : (if loSh < 0 then 0 else loSh.toNat / wPix) =
      (if loSh < 0 then 0 else Int.toNat (loSh / wI)) := by
    by_cases hL : loSh < 0
    · simp only [hL, ↓reduceIte]
    · simp only [hL, ↓reduceIte]
      have h1 : loSh = (loSh.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      have h2 : (loSh.toNat : ℤ) / (wPix : ℤ) = ((loSh.toNat / wPix : ℕ) : ℤ) := rfl
      symm
      calc Int.toNat (loSh / wI) = Int.toNat ((loSh.toNat : ℤ) / (wPix : ℤ)) := by rw [← h1]
        _ = Int.toNat ((loSh.toNat / wPix : ℕ) : ℤ) := by rw [h2]
        _ = loSh.toNat / wPix := Int.toNat_natCast _
  have hNotNeg : ¬ (hiSh / wI < 0) := by
    have h1 : hiSh = (hiSh.toNat : ℤ) := (Int.toNat_of_nonneg hHiPos.le).symm
    rw [h1, show wI = (wPix : ℤ) from rfl]
    exact Int.not_lt.mpr (Int.ediv_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  simp only [hNotNeg, ↓reduceIte, ← hHiDivEq, hLoDivEq]
  set vMin : ℕ := if loSh < 0 then 0 else Int.toNat (loSh / wI)
  set vMaxRaw : ℤ := hiSh / wI
  set vMax : ℕ := Nat.min (M - 1) (Int.toNat vMaxRaw)
  by_cases hGt : vMin > vMax
  · simp only [hGt, ↓reduceIte]
  simp only [hGt, ↓reduceIte]
  set len := vMax - vMin + 1
  set rFirst := grid[rowOff + vMin]!
  have hLenPos : 0 < len := by omega
  have hAllEq : fastAllEq grid (rowOff + vMin) rFirst len =
      ((List.range len).all fun k => decide (grid[rowOff + (vMin + k)]! = rFirst)) := by
    rw [fastAllEq_eq_list_all]
    congr 1; funext k; rw [Nat.add_assoc]
  by_cases hEqB : fastAllEq grid (rowOff + vMin) rFirst len = true
  · have hEqList : ((List.range len).all fun k => decide (grid[rowOff + (vMin + k)]! = rFirst)) = true :=
      hAllEq ▸ hEqB
    have hEvery : ∀ k < len, grid[rowOff + (vMin + k)]! = rFirst := fun k hk =>
      of_decide_eq_true (List.all_eq_true.mp hEqList k (List.mem_range.mpr hk))
    by_cases hR0 : rFirst = 0
    · have hAZ : ((List.range len).all fun k => decide (grid[rowOff + (vMin + k)]! = 0)) = true :=
        List.all_eq_true.mpr fun k hk => decide_eq_true ((hEvery k (List.mem_range.mp hk)).trans hR0)
      rw [hEqB, hAZ, hR0]
      simp only [beq_self_eq_true, ↓reduceIte]
    · have hAZ : ((List.range len).all fun k => decide (grid[rowOff + (vMin + k)]! = 0)) = false := by
        cases h : ((List.range len).all fun k => decide (grid[rowOff + (vMin + k)]! = 0))
        · rfl
        · exfalso
          have hZ0 := of_decide_eq_true (List.all_eq_true.mp h 0 (List.mem_range.mpr hLenPos))
          exact hR0 ((hEvery 0 hLenPos).symm.trans hZ0)
      have hBeqF : (rFirst == 0) = false := beq_false_of_ne hR0
      simp only [hEqB, hBeqF, hAZ, hEqList, Bool.false_eq_true, ↓reduceIte]
  · have hEqF : fastAllEq grid (rowOff + vMin) rFirst len = false := Bool.eq_false_iff.mpr hEqB
    have hEqListF : ((List.range len).all fun k => decide (grid[rowOff + (vMin + k)]! = rFirst)) = false :=
      hAllEq ▸ hEqF
    have hAZF : ((List.range len).all fun k => decide (grid[rowOff + (vMin + k)]! = 0)) = false := by
      cases h : ((List.range len).all fun k => decide (grid[rowOff + (vMin + k)]! = 0))
      · rfl
      · exfalso
        have hAll0 : ∀ k < len, grid[rowOff + (vMin + k)]! = 0 := fun k hk =>
          of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr hk))
        have hR0 : rFirst = 0 := by simpa [rFirst] using hAll0 0 hLenPos
        have hEqT : ((List.range len).all fun k => decide (grid[rowOff + (vMin + k)]! = rFirst)) = true :=
          List.all_eq_true.mpr fun k hk => decide_eq_true ((hAll0 k (List.mem_range.mp hk)).trans hR0.symm)
        rw [hEqT] at hEqListF; exact Bool.noConfusion hEqListF
    simp only [hEqF, hAZF, hEqListF, Bool.false_eq_true, ↓reduceIte]
    have hLt : tLo < tHi := by omega
    have hInitP : ([tLo, tHi] : List ℤ).Pairwise (· < ·) := by simp [hLt]
    have hInitBd : ∀ z ∈ ([tLo, tHi] : List ℤ), tLo ≤ z ∧ z ≤ tHi := by
      intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> omega
    have hPtsBd := (buildBreakpointsAux_inv wPix tLo tHi delta vMin len [tLo, tHi] hInitP hInitBd).2.2.1
    have hVMaxLtM : vMax < M :=
      lt_of_le_of_lt (Nat.min_le_left (M - 1) (Int.toNat vMaxRaw)) (Nat.sub_lt hM zero_lt_one)
    have hHiNN : 0 ≤ (tHi + delta) / (wPix : ℤ) := Int.not_lt.mp hNotNeg
    rw [fastBuildBreakpointsAux_eq]
    exact fastBreakpointSum_eq_breakpointSum grid rowOff M wPix tLo tHi delta vMin vMax
      hwPos hVMaxLtM rfl rfl hHiNN (by omega) _ hPtsBd

private lemma fastLineSumHLoop_eq (grid : Array ℕ) (M q nS a b m : ℕ)
    (hM : 0 < M) (hq : 0 < q) (hnS : 0 < nS) :
    ∀ k acc,
      fastLineSumHLoop grid M q nS (2 * q * nS) (((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs)
        (((2 * b + 1) * nS : ℤ)) ((2 * a + 1 : ℤ)) ((2 * m + 1 : ℤ) - (nS : ℤ)) ((2 * q : ℤ)) k acc =
      acc + ∑ u ∈ Finset.range k,
        let wPix := 2 * q * nS
        let y0H : ℤ := ((2 * b + 1) * nS : ℤ)
        let a2p1 : ℤ := (2 * a + 1 : ℤ)
        let sm : ℤ := (2 * m + 1 : ℤ) - (nS : ℤ)
        let absSm : ℕ := sm.natAbs
        let dL : ℤ := (2 * q * u : ℤ) - a2p1
        let dR : ℤ := dL + (2 * q : ℤ)
        let tLo := min (y0H + sm * dL) (y0H + sm * dR)
        let tHi := max (y0H + sm * dL) (y0H + sm * dR)
        let delta : ℤ := ((nS + absSm + max dL.natAbs dR.natAbs + 1 : ℕ) : ℤ)
        pureDilatedColIntegral grid (u * M) M wPix tLo tHi delta
  | 0, acc => by simp [fastLineSumHLoop]
  | k + 1, acc => by
    unfold fastLineSumHLoop
    rw [fastLineSumHLoop_eq grid M q nS a b m hM hq hnS k, Finset.sum_range_succ]
    have hwPos : 0 < 2 * q * nS := by positivity
    rw [fastColIntegral_eq_pureDilatedColIntegral _ _ _ _ _ _ _ hM hwPos]
    dsimp only
    have hMin : ∀ x y : ℤ, (if x ≤ y then x else y) = min x y := fun _ _ => rfl
    have hMax : ∀ x y : ℤ, (if x ≤ y then y else x) = max x y := fun x y => by
      by_cases h : x ≤ y
      · rw [if_pos h, max_eq_right h]
      · rw [if_neg h, max_eq_left (le_of_not_ge h)]
    have hMaxN : ∀ x y : ℕ, (if x ≥ y then x else y) = max x y := fun x y => by
      by_cases h : y ≤ x
      · rw [if_pos h, max_eq_left h]
      · rw [if_neg h, max_eq_right (le_of_not_ge h)]
    rw [hMin, hMax, hMaxN]
    ring

theorem fastLineSumH_eq_pureLineSumH (grid : Array ℕ) {M q nS : ℕ} (a b m : ℕ)
    (hM : 0 < M) (hq : 0 < q) (hnS : 0 < nS) :
    fastLineSumH grid M q nS a b m = pureLineSumH grid M q nS a b m := by
  unfold fastLineSumH pureLineSumH
  rw [fastLineSumHLoop_eq grid M q nS a b m hM hq hnS M 0, Nat.zero_add]

private lemma fastSubcellSupAlphaAux_eq (grid gridT : Array ℕ) (M B q nS a b : ℕ)
    (hM : 0 < M) (hq : 0 < q) (hnS : 0 < nS) :
    ∀ k acc, fastSubcellSupAlphaAux grid gridT M B q nS a b k acc =
      acc +
      (∑ m ∈ Finset.range k,
        let sm : ℤ := (2 * m + 1 : ℤ) - (nS : ℤ)
        let den : ℕ := M * B * (2 * q * sm.natAbs)
        let pInt := ceilDiv (pureLineSumH grid M q nS a b m * qScale) den
        pInt * pInt) +
      (∑ m ∈ Finset.range k,
        let sm : ℤ := (2 * m + 1 : ℤ) - (nS : ℤ)
        let den : ℕ := M * B * (2 * q * sm.natAbs)
        let pInt := ceilDiv (pureLineSumH gridT M q nS b a m * qScale) den
        pInt * pInt)
  | 0, acc => by simp [fastSubcellSupAlphaAux]
  | k + 1, acc => by
    unfold fastSubcellSupAlphaAux
    rw [fastSubcellSupAlphaAux_eq grid gridT M B q nS a b hM hq hnS k,
        Finset.sum_range_succ, Finset.sum_range_succ,
        fastLineSumH_eq_pureLineSumH grid a b k hM hq hnS,
        fastLineSumH_eq_pureLineSumH gridT b a k hM hq hnS]
    dsimp only [ceilDiv, qScale]
    ring

theorem fastSubcellSupAlpha_eq_pureSubcellSupAlpha (grid gridT : Array ℕ) {M B q nS : ℕ} (a b : ℕ)
    (hM : 0 < M) (hq : 0 < q) (hnS : 0 < nS) :
    fastSubcellSupAlpha grid gridT M B q nS a b = pureSubcellSupAlpha grid gridT M B q nS a b := by
  unfold fastSubcellSupAlpha pureSubcellSupAlpha
  rw [fastSubcellSupAlphaAux_eq grid gridT M B q nS a b hM hq hnS nS 0, Nat.zero_add]

theorem fastCheckQuadCert_eq_pureCheckQuadCert (grid gridT : Array ℕ) {M B : ℕ} (hM : 0 < M) :
    ∀ (cert : FastQuadCert) (q a b : ℕ), 0 < q →
      fastCheckQuadCert grid gridT M B q a b cert =
        pureCheckQuadCert grid gridT M B q a b cert.toQuadCert
  | .leaf nS, q, a, b, hq => by
    unfold fastCheckQuadCert pureCheckQuadCert QuadtreeFastKernel.FastQuadCert.toQuadCert
    dsimp only
    by_cases hOk : 0 < nS ∧ nS % 2 = 0
    · rw [decide_eq_true hOk, Bool.true_and, Bool.true_and,
          fastSubcellSupAlpha_eq_pureSubcellSupAlpha grid gridT a b hM hq hOk.1]
      rfl
    · rw [decide_eq_false hOk, Bool.false_and, Bool.false_and]
  | .split c00 c01 c10 c11, q, a, b, hq => by
    have h2q : 0 < 2 * q := by omega
    unfold fastCheckQuadCert pureCheckQuadCert QuadtreeFastKernel.FastQuadCert.toQuadCert
    dsimp only
    rw [fastCheckQuadCert_eq_pureCheckQuadCert grid gridT hM c00 (2 * q) (2 * a)     (2 * b)     h2q,
        fastCheckQuadCert_eq_pureCheckQuadCert grid gridT hM c01 (2 * q) (2 * a)     (2 * b + 1) h2q,
        fastCheckQuadCert_eq_pureCheckQuadCert grid gridT hM c10 (2 * q) (2 * a + 1) (2 * b)     h2q,
        fastCheckQuadCert_eq_pureCheckQuadCert grid gridT hM c11 (2 * q) (2 * a + 1) (2 * b + 1) h2q]

/-- Builds `stageGrid s` and `stageGridT s` ONCE and runs native-precompiled `fastCheckPlan`. -/
def fastCheckStage (s : ℕ) (plan : List (ℕ × ℕ × FastQuadCert)) : Bool :=
  let grid := gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)
  let gridT := gridTreeToArray 400 (CanonicalPhase2Grid.stageGridT s)
  fastCheckPlan grid gridT plan

/-- **MASTER PURE-KERNEL PHASE-2 STAGE SOUNDNESS (`alphaRho_scaled_stage_lt_of_fastCheckStage`)**! -/
theorem alphaRho_scaled_stage_lt_of_fastCheckStage
    {s u v : ℕ} {plan : List (ℕ × ℕ × FastQuadCert)} {cert : FastQuadCert}
    (hMem : (u, v, cert) ∈ plan)
    (hOk : fastCheckStage s plan = true)
    {x y : ℝ}
    (hxLo : (u : ℝ) / 400 ≤ x) (hxHi : x < ((u : ℝ) + 1) / 400)
    (hyLo : (v : ℝ) / 400 ≤ y) (hyHi : y < ((v : ℝ) + 1) / 400) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y <
        1 - certEps0 := by
  unfold fastCheckStage fastCheckPlan at hOk
  dsimp only at hOk
  have hCellFast := List.all_eq_true.mp hOk (u, v, cert) hMem
  rw [fastCheckQuadCert_eq_pureCheckQuadCert _ _ (by decide) cert 1 u v (by decide)] at hCellFast
  have hBox : InRealDyadicBox 400 1 u v x y := by
    unfold InRealDyadicBox
    have h400 : ((1 * 400 : ℕ) : ℝ) = (400 : ℝ) := by norm_num
    rw [h400]
    exact ⟨hxLo, by push_cast; exact hxHi.le, hyLo, by push_cast; exact hyHi.le⟩
  exact alphaRho_scaled_gridDensity_lt_one_sub_certEps0 (by decide) (by decide) (by decide)
    (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s))
    (gridTreeToArray 400 (CanonicalPhase2Grid.stageGridT s))
    (CanonicalPhase2Grid.stageGrid_transpose s) cert.toQuadCert hCellFast hBox

/-- **MASTER PURE-KERNEL PHASE-2 CLOSURE THEOREM (`alphaRho_phase2_lt_of_fastQuadStages`)**:
    Given per-stage quadtree plans `plan : ℕ → List (ℕ × ℕ × FastQuadCert)` covering all 99,624
    active Phase-2 cells and passing `fastCheckStage s (plan s) = true` for all `s < 594`,
    proves `hPhase2Cert` directly with ZERO extra axioms! -/
theorem alphaRho_phase2_lt_of_fastQuadStages
    (plan : ℕ → List (ℕ × ℕ × FastQuadCert))
    (hCover : ∀ s < 594, ∀ u < 400, ∀ v < 400,
      150 ≤ u → gridTreeGet certStageGrid u v = s + 1 →
      ∃ cert, (u, v, cert) ∈ plan s)
    (hCheck : ∀ s < 594, fastCheckStage s (plan s) = true)
    (s : ℕ) (hs : s < 594) (u : ℕ) (hu : u < 400) (v : ℕ) (hv : v < 400)
    (hPhase : 150 ≤ u) (hStage : gridTreeGet certStageGrid u v = s + 1)
    (x y : ℝ)
    (hxLo : (u : ℝ) / 400 ≤ x) (hxHi : x < ((u : ℝ) + 1) / 400)
    (hyLo : (v : ℝ) / 400 ≤ y) (hyHi : y < ((v : ℝ) + 1) / 400) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y <
        1 - certEps0 := by
  obtain ⟨cert, hMem⟩ := hCover s hs u hu v hv hPhase hStage
  exact alphaRho_scaled_stage_lt_of_fastCheckStage hMem (hCheck s hs) hxLo hxHi hyLo hyHi

/-! ### Native-Array Stage Grid & Range Coverage Soundness Bridge -/

private lemma fastBuildStageGrid_eq_aux (s : ℕ) (gSt gVal : Vec8 (Vec8 ℕ)) :
    fastBuildStageGrid (gridTreeToArray 400 gSt) (gridTreeToArray 400 gVal) s =
      Array.ofFn (n := 160000) fun idx =>
        if idx.1 / 400 < 150 then 19960
        else
          let batch := gridTreeGet gSt (idx.1 / 400) (idx.1 % 400)
          if 0 < batch ∧ batch ≤ s + 1 then gridTreeGet gVal (idx.1 / 400) (idx.1 % 400) else 0 := by
  apply Array.ext
  · simp [fastBuildStageGrid]
  · intro i hi1 hi2
    simp only [fastBuildStageGrid, Array.getElem_ofFn]
    have hi : i < 400 * 400 := by simpa [fastBuildStageGrid] using hi1
    have hu : i / 400 < 400 := Nat.div_lt_of_lt_mul hi
    have hv : i % 400 < 400 := Nat.mod_lt i (by decide)
    have hIdx : (i / 400) * 400 + (i % 400) = i := by omega
    have hSt : (gridTreeToArray 400 gSt)[i]! = gridTreeGet gSt (i / 400) (i % 400) := by
      have hG := gridTreeToArray_get gSt hu hv
      rwa [hIdx] at hG
    have hVal : (gridTreeToArray 400 gVal)[i]! = gridTreeGet gVal (i / 400) (i % 400) := by
      have hG := gridTreeToArray_get gVal hu hv
      rwa [hIdx] at hG
    rw [hSt, hVal]
    by_cases h150 : i / 400 < 150
    · simp only [h150, ↓reduceIte]
    · simp only [h150, ↓reduceIte]
      by_cases hB : 0 < gridTreeGet gSt (i / 400) (i % 400) ∧
          gridTreeGet gSt (i / 400) (i % 400) ≤ s + 1
      · have hT : (decide (0 < gridTreeGet gSt (i / 400) (i % 400)) &&
            decide (gridTreeGet gSt (i / 400) (i % 400) ≤ s + 1)) = true := by
          rw [Bool.and_eq_true, decide_eq_true hB.1, decide_eq_true hB.2]; exact ⟨rfl, rfl⟩
        rw [if_pos hB, hT]; rfl
      · have hF : (decide (0 < gridTreeGet gSt (i / 400) (i % 400)) &&
            decide (gridTreeGet gSt (i / 400) (i % 400) ≤ s + 1)) = false := by
          by_cases h1 : 0 < gridTreeGet gSt (i / 400) (i % 400)
          · have h2 : ¬ (gridTreeGet gSt (i / 400) (i % 400) ≤ s + 1) := fun hh => hB ⟨h1, hh⟩
            rw [decide_eq_true h1, decide_eq_false h2]; rfl
          · rw [decide_eq_false h1]; rfl
        rw [if_neg hB, hF]; rfl

theorem fastBuildStageGrid_eq (s : ℕ) :
    fastBuildStageGrid (gridTreeToArray 400 certStageGrid) (gridTreeToArray 400 certValGrid) s =
      gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s) := by
  rw [fastBuildStageGrid_eq_aux]
  apply Array.ext
  · simp [gridTreeToArray]
  · intro i hi1 hi2
    have hi : i < 400 * 400 := by simpa using hi1
    have hu : i / 400 < 400 := Nat.div_lt_of_lt_mul hi
    have hv : i % 400 < 400 := Nat.mod_lt i (by decide)
    simp only [gridTreeToArray, Array.getElem_ofFn]
    rw [CanonicalPhase2Grid.stageGrid_get s (i / 400) (i % 400) (by omega) (by omega)]
    unfold CanonicalPhase2Grid.stageCell
    by_cases h150 : i / 400 < 150
    · simp only [h150, ↓reduceIte, hu, hv, and_self]
    · simp only [h150, ↓reduceIte, hu, hv, and_self]

private lemma fastBuildStageGridT_eq_aux (g gT : Vec8 (Vec8 ℕ))
    (hT : ∀ u < 400, ∀ v < 400, gridTreeGet gT v u = gridTreeGet g u v) :
    fastBuildStageGridT (gridTreeToArray 400 g) = gridTreeToArray 400 gT := by
  generalize hArr : gridTreeToArray 400 g = arr
  apply Array.ext
  · simp [fastBuildStageGridT, gridTreeToArray]
  · intro i hi1 hi2
    have hi : i < 400 * 400 := by simpa [fastBuildStageGridT] using hi1
    have hv : i / 400 < 400 := Nat.div_lt_of_lt_mul hi
    have hu : i % 400 < 400 := Nat.mod_lt i (by decide)
    simp only [fastBuildStageGridT, gridTreeToArray, Array.getElem_ofFn]
    rw [← hArr, gridTreeToArray_get g hu hv, hT (i % 400) hu (i / 400) hv]

theorem fastBuildStageGridT_eq (s : ℕ) :
    fastBuildStageGridT (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) =
      gridTreeToArray 400 (CanonicalPhase2Grid.stageGridT s) :=
  fastBuildStageGridT_eq_aux _ _ fun u hu v hv => by
    rw [CanonicalPhase2Grid.stageGridT_get s v u (by omega) (by omega),
        CanonicalPhase2Grid.stageGrid_get s u v (by omega) (by omega)]

theorem fastCheckStageArr_eq_fastCheckStage (s : ℕ) (plan : List (ℕ × ℕ × FastQuadCert)) :
    fastCheckStageArr (gridTreeToArray 400 certStageGrid) (gridTreeToArray 400 certValGrid) s plan =
      fastCheckStage s plan := by
  unfold fastCheckStageArr fastCheckStage
  dsimp only
  rw [fastBuildStageGrid_eq s, fastBuildStageGridT_eq s]

private lemma fastCheckStageRangeAux_sound (stageArr valArr : Array ℕ) (sLo : ℕ)
    (plan : ℕ → List (ℕ × ℕ × FastQuadCert)) :
    ∀ k, fastCheckStageRangeAux stageArr valArr sLo plan k = true →
      ∀ j < k, fastCheckStageArr stageArr valArr (sLo + j) (plan (sLo + j)) = true
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, hOk, j, hj => by
    unfold fastCheckStageRangeAux at hOk
    rcases Bool.and_eq_true_iff.mp hOk with ⟨hCur, hPrev⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hLt | rfl
    · exact fastCheckStageRangeAux_sound stageArr valArr sLo plan k hPrev j hLt
    · exact hCur

theorem fastCheckStageRangeArr_sound (stageArr valArr : Array ℕ) (sLo sHi : ℕ)
    (plan : ℕ → List (ℕ × ℕ × FastQuadCert))
    (hOk : fastCheckStageRangeArr stageArr valArr sLo sHi plan = true) :
    ∀ s, sLo ≤ s → s < sHi → fastCheckStageArr stageArr valArr s (plan s) = true := by
  intro s hsLo hsHi
  have h := fastCheckStageRangeAux_sound stageArr valArr sLo plan (sHi - sLo) hOk (s - sLo) (by omega)
  rwa [show sLo + (s - sLo) = s by omega] at h

private lemma listHasCell_sound (u v : ℕ) :
    ∀ l : List (ℕ × ℕ × FastQuadCert),
      listHasCell u v l = true → ∃ cert, (u, v, cert) ∈ l
  | [], h => by simp [listHasCell] at h
  | (u', v', cert) :: rest, h => by
    unfold listHasCell at h
    rcases Bool.or_eq_true_iff.mp h with hEq | hRest
    · rcases Bool.and_eq_true_iff.mp hEq with ⟨hu, hv⟩
      have hu' : u' = u := beq_iff_eq.mp hu
      have hv' : v' = v := beq_iff_eq.mp hv
      subst hu' hv'
      exact ⟨cert, List.mem_cons_self ..⟩
    · rcases listHasCell_sound u v rest hRest with ⟨c, hc⟩
      exact ⟨c, List.mem_cons_of_mem _ hc⟩

private lemma fastCheckRowCoverArr_sound (stageArr : Array ℕ) (sLo sHi : ℕ)
    (plan : ℕ → List (ℕ × ℕ × FastQuadCert)) (u : ℕ) :
    ∀ len, fastCheckRowCoverArr stageArr sLo sHi plan u len = true →
      ∀ v < len, ∀ s, sLo ≤ s → s < sHi →
        stageArr[u * 400 + v]! = s + 1 → ∃ cert, (u, v, cert) ∈ plan s
  | 0, _, _, hv, _, _, _, _ => absurd hv (Nat.not_lt_zero _)
  | len + 1, hOk, v, hv, s, hsLo, hsHi, hSt => by
    unfold fastCheckRowCoverArr at hOk
    rcases Bool.and_eq_true_iff.mp hOk with ⟨hCur, hPrev⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hLt | rfl
    · exact fastCheckRowCoverArr_sound stageArr sLo sHi plan u len hPrev v hLt s hsLo hsHi hSt
    · have hCond : sLo + 1 ≤ s + 1 ∧ s + 1 ≤ sHi := by omega
      simp only [hSt, hCond, and_self, ↓reduceIte, Nat.add_sub_cancel] at hCur
      exact listHasCell_sound u v (plan s) hCur

private lemma fastCheckRangeCoverAux_sound (stageArr : Array ℕ) (sLo sHi : ℕ)
    (plan : ℕ → List (ℕ × ℕ × FastQuadCert)) :
    ∀ k, fastCheckRangeCoverAux stageArr sLo sHi plan k = true →
      ∀ j < k, ∀ v < 400, ∀ s, sLo ≤ s → s < sHi →
        stageArr[(150 + j) * 400 + v]! = s + 1 → ∃ cert, (150 + j, v, cert) ∈ plan s
  | 0, _, _, hj, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, hOk, j, hj, v, hv, s, hsLo, hsHi, hSt => by
    unfold fastCheckRangeCoverAux at hOk
    rcases Bool.and_eq_true_iff.mp hOk with ⟨hCur, hPrev⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hLt | rfl
    · exact fastCheckRangeCoverAux_sound stageArr sLo sHi plan k hPrev j hLt v hv s hsLo hsHi hSt
    · exact fastCheckRowCoverArr_sound stageArr sLo sHi plan (150 + j) 400 hCur v hv s hsLo hsHi hSt

/-- **MASTER PURE-KERNEL PHASE-2 CHUNK RANGE THEOREM (`alphaRho_phase2_range_lt_of_fastQuadArr`)**:
    Given precomputed `stageArr = gridTreeToArray 400 certStageGrid`, `valArr = gridTreeToArray 400 certValGrid`,
    and a chunk plan passing `fastCheckRangeCoverArr` and `fastCheckStageRangeArr` on `[sLo, sHi)`,
    proves `alphaRho (rhoTildeStageActual s) x y < 1 - certEps0` for EVERY active Phase-2 cell
    in stages `s ∈ [sLo, sHi)` — 100% pure-kernel (`[propext, Classical.choice, Quot.sound]`)! -/
theorem alphaRho_phase2_range_lt_of_fastQuadArr
    (stageArr valArr : Array ℕ)
    (hStageArr : stageArr = gridTreeToArray 400 certStageGrid)
    (hValArr : valArr = gridTreeToArray 400 certValGrid)
    (sLo sHi : ℕ) (plan : ℕ → List (ℕ × ℕ × FastQuadCert))
    (hCover : fastCheckRangeCoverArr stageArr sLo sHi plan = true)
    (hCheck : fastCheckStageRangeArr stageArr valArr sLo sHi plan = true)
    (s : ℕ) (hsLo : sLo ≤ s) (hsHi : s < sHi)
    (u : ℕ) (hu : u < 400) (v : ℕ) (hv : v < 400)
    (hPhase : 150 ≤ u) (hStage : gridTreeGet certStageGrid u v = s + 1)
    (x y : ℝ)
    (hxLo : (u : ℝ) / 400 ≤ x) (hxHi : x < ((u : ℝ) + 1) / 400)
    (hyLo : (v : ℝ) / 400 ≤ y) (hyHi : y < ((v : ℝ) + 1) / 400) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p) x y <
        1 - certEps0 := by
  have hU : 150 + (u - 150) = u := by omega
  have hULt : u - 150 < 250 := by omega
  have hStArr : stageArr[(150 + (u - 150)) * 400 + v]! = s + 1 := by
    rw [hStageArr, hU, gridTreeToArray_get certStageGrid hu hv, hStage]
  obtain ⟨cert, hMem⟩ :=
    fastCheckRangeCoverAux_sound stageArr sLo sHi plan 250 hCover (u - 150) hULt v hv s hsLo hsHi hStArr
  rw [hU] at hMem
  have hStOk : fastCheckStage s (plan s) = true := by
    rw [← fastCheckStageArr_eq_fastCheckStage, ← hStageArr, ← hValArr]
    exact fastCheckStageRangeArr_sound stageArr valArr sLo sHi plan hCheck s hsLo hsHi
  exact alphaRho_scaled_stage_lt_of_fastCheckStage hMem hStOk hxLo hxHi hyLo hyHi

end NoThreeInLine.Continuum
