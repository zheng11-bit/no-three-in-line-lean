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
import NoThreeInLine.Continuum.QuadtreeCore

/-!
# Dyadic Quadtree Real-Analysis Soundness Bridge (Theorem 1.2 / Theorem 2.3)

Completes the real-analysis proof that pureCheckQuadCert ... = true implies
lphaRho (gridDensity M B grid) x y < 1 (and < 1 - certEps0 after c = 1999 / 2000 scaling)
for EVERY real point (x, y) in the dyadic box.
-/

namespace NoThreeInLine.Continuum

open MeasureTheory intervalIntegral NoThreeInLineCert

set_option maxHeartbeats 800000 in
/-- Column integral bound for `pureDilatedColIntegral` (covering all fast paths + sorted breakpoints!). -/
theorem col_integral_le_pureDilatedColIntegral
    {M B q nS a b m u : ℕ} (hM : 0 < M) (hB : 0 < B) (hq : 0 < q) (hnS : 0 < nS)
    (hEven : nS % 2 = 0) (hu : u < M)
    (grid : Array ℕ) {x y s : ℝ}
    (hBox : InRealDyadicBox M q a b x y)
    (hsL : ((2 * m + 1 : ℤ) - (nS : ℤ) - 1 : ℝ) / (nS : ℝ) ≤ s)
    (hsR : s ≤ ((2 * m + 1 : ℤ) - (nS : ℤ) + 1 : ℝ) / (nS : ℝ)) :
    let smInt : ℤ := (2 * m + 1 : ℤ) - (nS : ℤ)
    let dL : ℤ := (2 * q * u : ℤ) - (2 * a + 1 : ℤ)
    let dR : ℤ := dL + (2 * q : ℤ)
    let y0H : ℤ := ((2 * b + 1) * nS : ℤ)
    let tLo : ℤ := min (y0H + smInt * dL) (y0H + smInt * dR)
    let tHi : ℤ := max (y0H + smInt * dL) (y0H + smInt * dR)
    let delta : ℤ := ((nS + smInt.natAbs + max dL.natAbs dR.natAbs + 1 : ℕ) : ℤ)
    let span : ℕ := 2 * q * smInt.natAbs
    ∫ x' in ((u : ℝ) / (M : ℝ))..(((u + 1 : ℕ) : ℝ) / (M : ℝ)),
      extendZero (gridDensity M B grid) (x', y + s * (x' - x)) ≤
      (pureDilatedColIntegral grid (u * M) M (2 * q * nS) tLo tHi delta : ℝ) / ((M * B * span : ℕ) : ℝ) := by
  intro smInt dL dR y0H tLo tHi delta span
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hnSpos : (0 : ℝ) < (nS : ℝ) := Nat.cast_pos.mpr hnS
  have hSmNe : smInt ≠ 0 := by dsimp only [smInt]; omega
  have hAbsSmPos : 0 < smInt.natAbs := Int.natAbs_pos.mpr hSmNe
  have hSpanPos : 0 < span := by dsimp only [span]; positivity
  have htLt : tLo < tHi := by
    have hne : y0H + smInt * dL ≠ y0H + smInt * dR := by
      intro heq
      have : smInt * (2 * q : ℤ) = 0 := by dsimp only [dR] at heq; linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hSmNe h1
      · omega
    dsimp only [tLo, tHi]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
  set wPix : ℕ := 2 * q * nS
  have hwPos : (0 : ℤ) < (wPix : ℤ) := Int.natCast_pos.mpr (by dsimp only [wPix]; positivity)
  have hDeltaNN : (0 : ℤ) ≤ delta := by dsimp only [delta]; omega
  -- Helper: for any x' ∈ (u/M, (u+1)/M), if extendZero > 0 then pixel vi = floor(y' * M) < M satisfies
  -- vi * wPix - delta < tHi and tLo < (vi + 1) * wPix + delta!
  have hViHit : ∀ x' ∈ Set.Ioo ((u : ℝ) / (M : ℝ)) (((u + 1 : ℕ) : ℝ) / (M : ℝ)),
      0 ≤ y + s * (x' - x) → y + s * (x' - x) < 1 →
      let vi := Nat.floor ((y + s * (x' - x)) * (M : ℝ))
      vi < M ∧
      (vi : ℤ) * (wPix : ℤ) - delta < tHi ∧
      tLo < ((vi : ℤ) + 1) * (wPix : ℤ) + delta := by
    intro x' hx' hy0 hy1
    set y' := y + s * (x' - x)
    set vi := Nat.floor (y' * (M : ℝ))
    have hviLt : vi < M := by rw [Nat.floor_lt (mul_nonneg hy0 hMpos.le)]; nlinarith
    have hRay := ray_deviation_real_bound M q nS a b m u hM hq hnS hBox.1 hBox.2.1 hBox.2.2.1 hBox.2.2.2 hsL hsR hx'.1.le hx'.2.le
    dsimp only at hRay
    set D : ℝ := ((2 * q * M * nS : ℕ) : ℝ)
    set xc : ℝ := ((2 * a + 1 : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ)
    set yc : ℝ := ((2 * b + 1 : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ)
    set sm : ℝ := (smInt : ℝ) / (nS : ℝ)
    set T : ℝ := D * (yc + sm * (x' - xc))
    have hT_eq : T = (y0H : ℝ) + (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * x' - ((2 * a + 1 : ℕ) : ℝ)) := by
      dsimp only [T, D, xc, yc, sm, y0H]; push_cast; field_simp [hqpos.ne', hMpos.ne', hnSpos.ne'] <;> ring
    have hTin : (tLo : ℝ) < T ∧ T < (tHi : ℝ) := by
      have hxM1 : (2 * q * u : ℝ) < ((2 * q * M : ℕ) : ℝ) * x' := by
        have := mul_lt_mul_of_pos_left hx'.1 (by positivity : (0 : ℝ) < ((2 * q * M : ℕ) : ℝ))
        have hEq : ((2 * q * M : ℕ) : ℝ) * ((u : ℝ) / (M : ℝ)) = (2 * q * u : ℝ) := by
          push_cast; field_simp [hMpos.ne'] <;> ring
        linarith
      have hxM2 : ((2 * q * M : ℕ) : ℝ) * x' < (2 * q * u : ℝ) + (2 * q : ℝ) := by
        have := mul_lt_mul_of_pos_left hx'.2 (by positivity : (0 : ℝ) < ((2 * q * M : ℕ) : ℝ))
        have hEq : ((2 * q * M : ℕ) : ℝ) * (((u + 1 : ℕ) : ℝ) / (M : ℝ)) = (2 * q * u : ℝ) + (2 * q : ℝ) := by
          push_cast; field_simp [hMpos.ne'] <;> ring
        linarith
      rcases lt_or_gt_of_ne hSmNe with hNeg | hPos
      · have hSmNegR : (smInt : ℝ) < 0 := Int.cast_lt_zero.mpr hNeg
        have hyOrd : y0H + smInt * dR ≤ y0H + smInt * dL := by
          dsimp only [dR]; rw [mul_add]
          linarith [mul_nonpos_of_nonpos_of_nonneg hNeg.le (by omega : (0 : ℤ) ≤ (2 * q : ℤ))]
        dsimp only [tLo, tHi]; rw [min_eq_right hyOrd, max_eq_left hyOrd, hT_eq]
        dsimp only [dR, dL]; push_cast at hxM1 hxM2 ⊢; constructor <;> nlinarith
      · have hSmPosR : (0 : ℝ) < (smInt : ℝ) := Int.cast_pos.mpr hPos
        have hyOrd : y0H + smInt * dL ≤ y0H + smInt * dR := by
          dsimp only [dR]; rw [mul_add]
          linarith [mul_nonneg hPos.le (by omega : (0 : ℤ) ≤ (2 * q : ℤ))]
        dsimp only [tLo, tHi]; rw [min_eq_left hyOrd, max_eq_right hyOrd, hT_eq]
        dsimp only [dR, dL]; push_cast at hxM1 hxM2 ⊢; constructor <;> nlinarith
    have hD_eq : D = (M : ℝ) * (wPix : ℝ) := by dsimp only [D, wPix]; push_cast; ring
    have hDev : |D * y' - T| ≤ (delta : ℝ) := by
      have hEq : D * y' - T = D * (y' - (yc + sm * (x' - xc))) := by dsimp only [T]; ring
      rw [hEq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ D)]
      exact hRay
    have hAbs := abs_le.mp hDev
    have hViLo : (vi : ℝ) * (wPix : ℝ) ≤ D * y' := by
      rw [hD_eq]; have := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hy0 hMpos.le)) (by positivity : (0 : ℝ) ≤ (wPix : ℝ)); linarith
    have hViHi : D * y' ≤ ((vi : ℝ) + 1) * (wPix : ℝ) := by
      rw [hD_eq]; have := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (y' * (M : ℝ))).le (by positivity : (0 : ℝ) ≤ (wPix : ℝ)); linarith
    refine ⟨hviLt, ?_, ?_⟩
    · have hR : (((vi : ℤ) * (wPix : ℤ) - delta : ℤ) : ℝ) < (tHi : ℝ) := by push_cast; linarith
      exact_mod_cast hR
    · have hR : (tLo : ℝ) < ((((vi : ℤ) + 1) * (wPix : ℤ) + delta : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hR
  -- Helper: integral = 0 if integrand ≤ 0 on (u/M, (u+1)/M)
  have hZeroInt : (∀ x' ∈ Set.Ioo ((u : ℝ) / (M : ℝ)) (((u + 1 : ℕ) : ℝ) / (M : ℝ)),
      extendZero (gridDensity M B grid) (x', y + s * (x' - x)) ≤ 0) →
      ∫ x' in ((u : ℝ) / (M : ℝ))..(((u + 1 : ℕ) : ℝ) / (M : ℝ)),
        extendZero (gridDensity M B grid) (x', y + s * (x' - x)) ≤ 0 := by
    intro hle
    have huLe : (u : ℝ) / (M : ℝ) ≤ ((u + 1 : ℕ) : ℝ) / (M : ℝ) := by
      apply div_le_div_of_nonneg_right _ hMpos.le; push_cast; linarith
    have := integral_le_const_of_Ioo huLe (intervalIntegrable_gridDensity_lineH hM B grid x y s _ _) hle
    linarith
  unfold pureDilatedColIntegral
  rw [if_neg (not_le.mpr htLt)]
  dsimp only
  set loSh := tLo - delta
  set hiSh := tHi + delta
  -- Fast path 0: hiSh ≤ 0 ∨ loSh ≥ M * wPix
  by_cases hOut : hiSh ≤ 0 ∨ loSh ≥ (M : ℤ) * (wPix : ℤ)
  · rw [if_pos hOut, Nat.cast_zero, zero_div]
    apply hZeroInt
    intro x' hx'
    unfold extendZero gridDensity
    by_cases hIn : 0 ≤ x' ∧ x' < 1 ∧ 0 ≤ y + s * (x' - x) ∧ y + s * (x' - x) < 1
    · exfalso
      have ⟨hviLt, h1, h2⟩ := hViHit x' hx' hIn.2.2.1 hIn.2.2.2
      rcases hOut with hH | hL
      · have : (0 : ℤ) ≤ (Nat.floor ((y + s * (x' - x)) * (M : ℝ)) : ℤ) * (wPix : ℤ) := by positivity
        omega
      · have : ((Nat.floor ((y + s * (x' - x)) * (M : ℝ)) : ℤ) + 1) * (wPix : ℤ) ≤ (M : ℤ) * (wPix : ℤ) := by
          have : (Nat.floor ((y + s * (x' - x)) * (M : ℝ)) : ℤ) + 1 ≤ (M : ℤ) := by omega
          exact mul_le_mul_of_nonneg_right this hwPos.le
        omega
    · rw [if_neg hIn]; split_ifs <;> exact le_rfl
  · -- Now ¬(hiSh ≤ 0 ∨ loSh ≥ M * wPix)
    rw [if_neg hOut]
    set vMin : ℕ := if loSh < 0 then 0 else Int.toNat (loSh / (wPix : ℤ))
    set vMaxRaw : ℤ := hiSh / (wPix : ℤ)
    have hVMinLe : ∀ vi : ℕ, tLo < ((vi : ℤ) + 1) * (wPix : ℤ) + delta → vMin ≤ vi := by
      intro vi hlt
      dsimp only [vMin]
      split_ifs with hneg
      · exact Nat.zero_le vi
      · have hMod := Int.mul_ediv_add_emod loSh (wPix : ℤ)
        have hRemNN : 0 ≤ loSh % (wPix : ℤ) := Int.emod_nonneg loSh hwPos.ne'
        have hMulLe : (wPix : ℤ) * (loSh / (wPix : ℤ)) ≤ loSh := by linarith
        have hEdivNN : 0 ≤ loSh / (wPix : ℤ) := Int.ediv_nonneg (by omega) hwPos.le
        have hComm : ((vi : ℤ) + 1) * (wPix : ℤ) = (wPix : ℤ) * ((vi : ℤ) + 1) := mul_comm _ _
        have hLtMul : (wPix : ℤ) * (loSh / (wPix : ℤ)) < (wPix : ℤ) * ((vi : ℤ) + 1) := by
          dsimp only [loSh] at hMulLe; linarith
        have hLtZ : loSh / (wPix : ℤ) < (vi : ℤ) + 1 := lt_of_mul_lt_mul_left hLtMul hwPos.le
        omega
    have hVMaxGe : ∀ vi : ℕ, vi < M → (vi : ℤ) * (wPix : ℤ) - delta < tHi → (vi : ℤ) ≤ vMaxRaw := by
      intro vi _ hlt
      have hMod := Int.mul_ediv_add_emod hiSh (wPix : ℤ)
      have hRemLt : hiSh % (wPix : ℤ) < (wPix : ℤ) := Int.emod_lt_of_pos hiSh hwPos
      have hComm : (vi : ℤ) * (wPix : ℤ) = (wPix : ℤ) * (vi : ℤ) := mul_comm _ _
      have hDist : (wPix : ℤ) * (vMaxRaw + 1) = (wPix : ℤ) * vMaxRaw + (wPix : ℤ) := by ring
      have hGtMul : (wPix : ℤ) * (vi : ℤ) < (wPix : ℤ) * (vMaxRaw + 1) := by
        dsimp only [vMaxRaw, hiSh] at hMod hDist ⊢; linarith
      have hLtZ : (vi : ℤ) < vMaxRaw + 1 := lt_of_mul_lt_mul_left hGtMul hwPos.le
      omega
    by_cases hVMaxNeg : vMaxRaw < 0
    · rw [if_pos hVMaxNeg, Nat.cast_zero, zero_div]
      apply hZeroInt; intro x' hx'
      unfold extendZero gridDensity
      by_cases hIn : 0 ≤ x' ∧ x' < 1 ∧ 0 ≤ y + s * (x' - x) ∧ y + s * (x' - x) < 1
      · exfalso
        have ⟨hviLt, h1, _⟩ := hViHit x' hx' hIn.2.2.1 hIn.2.2.2
        have := hVMaxGe _ hviLt h1
        omega
      · rw [if_neg hIn]; split_ifs <;> exact le_rfl
    · rw [if_neg hVMaxNeg]
      set vMax : ℕ := Nat.min (M - 1) (Int.toNat vMaxRaw)
      have hInRange : ∀ x' ∈ Set.Ioo ((u : ℝ) / (M : ℝ)) (((u + 1 : ℕ) : ℝ) / (M : ℝ)),
          0 ≤ y + s * (x' - x) → y + s * (x' - x) < 1 →
          let vi := Nat.floor ((y + s * (x' - x)) * (M : ℝ))
          vMin ≤ vi ∧ vi ≤ vMax := by
        intro x' hx' hy0 hy1
        have ⟨hviLt, h1, h2⟩ := hViHit x' hx' hy0 hy1
        have hLo := hVMinLe _ h2
        have hHiZ := hVMaxGe _ hviLt h1
        refine ⟨hLo, ?_⟩
        dsimp only [vMax]
        exact le_min (by omega) (by omega)
      by_cases hEmpty : vMin > vMax
      · rw [if_pos hEmpty, Nat.cast_zero, zero_div]
        apply hZeroInt; intro x' hx'
        unfold extendZero gridDensity
        by_cases hIn : 0 ≤ x' ∧ x' < 1 ∧ 0 ≤ y + s * (x' - x) ∧ y + s * (x' - x) < 1
        · exfalso; have ⟨h1, h2⟩ := hInRange x' hx' hIn.2.2.1 hIn.2.2.2; omega
        · rw [if_neg hIn]; split_ifs <;> exact le_rfl
      · rw [if_neg hEmpty]
        set len := vMax - vMin + 1
        set rFirst := grid[u * M + vMin]!
        by_cases hAllZero : ((List.range len).all fun k => decide (grid[u * M + (vMin + k)]! = 0)) = true
        · rw [if_pos hAllZero, Nat.cast_zero, zero_div]
          apply hZeroInt; intro x' hx'
          unfold extendZero gridDensity
          by_cases hIn : 0 ≤ x' ∧ x' < 1 ∧ 0 ≤ y + s * (x' - x) ∧ y + s * (x' - x) < 1
          · have hIn' : 0 ≤ x' ∧ x' ≤ 1 ∧ 0 ≤ y + s * (x' - x) ∧ y + s * (x' - x) ≤ 1 :=
              ⟨hIn.1, hIn.2.1.le, hIn.2.2.1, hIn.2.2.2.le⟩
            rw [if_pos hIn', if_pos hIn]
            have huEq : Nat.floor (x' * (M : ℝ)) = u := by
              rw [Nat.floor_eq_iff (mul_nonneg hIn.1 hMpos.le)]
              exact ⟨(div_le_iff₀ hMpos).mp hx'.1.le, by have := (lt_div_iff₀ hMpos).mp hx'.2; push_cast at this; exact this⟩
            have ⟨h1, h2⟩ := hInRange x' hx' hIn.2.2.1 hIn.2.2.2
            set vi := Nat.floor ((y + s * (x' - x)) * (M : ℝ))
            have hk : vi - vMin < len := by dsimp only [len]; omega
            have hZeroVal : grid[u * M + vi]! = 0 := by
              have hMem := (List.all_eq_true.mp hAllZero) (vi - vMin) (List.mem_range.mpr hk)
              simp only [decide_eq_true_eq] at hMem
              have hAdd : vMin + (vi - vMin) = vi := by omega
              rwa [hAdd] at hMem
            rw [huEq, hZeroVal]; simp
          · rw [if_neg hIn]; split_ifs <;> exact le_rfl
        · rw [if_neg hAllZero]
          by_cases hAllEq : ((List.range len).all fun k => decide (grid[u * M + (vMin + k)]! = rFirst)) = true
          · -- Constant-segment fast path!
            rw [if_pos hAllEq]
            set aSeg : ℤ := (vMin : ℤ) * (wPix : ℤ) - delta
            set bSeg : ℤ := ((vMax + 1 : ℕ) : ℤ) * (wPix : ℤ) + delta
            set cLo := if tLo > aSeg then tLo else aSeg
            set cHi := if tHi < bSeg then tHi else bSeg
            have hValEq : ∀ vi, vMin ≤ vi → vi ≤ vMax → grid[u * M + vi]! = rFirst := by
              intro vi h1 h2
              have hk : vi - vMin < len := by dsimp only [len]; omega
              have hMem := (List.all_eq_true.mp hAllEq) (vi - vMin) (List.mem_range.mpr hk)
              simp only [decide_eq_true_eq] at hMem
              have hAdd : vMin + (vi - vMin) = vi := by omega
              rwa [hAdd] at hMem
            set D : ℝ := ((2 * q * M * nS : ℕ) : ℝ)
            set xc : ℝ := ((2 * a + 1 : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ)
            set yc : ℝ := ((2 * b + 1 : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ)
            set sm : ℝ := (smInt : ℝ) / (nS : ℝ)
            have hSmNeR : (smInt : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hSmNe
            have hSpanPosR : (0 : ℝ) < (span : ℝ) := Nat.cast_pos.mpr hSpanPos
            let xOfT : ℤ → ℝ := fun e => (((e : ℝ) - (y0H : ℝ)) / (smInt : ℝ) + ((2 * a + 1 : ℕ) : ℝ)) / ((2 * q * M : ℕ) : ℝ)
            have hT_eq : ∀ x' : ℝ, D * (yc + sm * (x' - xc)) =
                (y0H : ℝ) + (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * x' - ((2 * a + 1 : ℕ) : ℝ)) := by
              intro x'; dsimp only [D, xc, yc, sm, y0H]; push_cast; field_simp [hqpos.ne', hMpos.ne', hnSpos.ne'] <;> ring
            have hT_xOfT : ∀ e : ℤ, D * (yc + sm * (xOfT e - xc)) = (e : ℝ) := by
              intro e; rw [hT_eq]; dsimp only [xOfT]; push_cast; field_simp [hqpos.ne', hMpos.ne', hSmNeR] <;> ring
            have hxOfT_yL : xOfT (y0H + smInt * dL) = (u : ℝ) / (M : ℝ) := by
              dsimp only [xOfT, dL]; push_cast; field_simp [hqpos.ne', hMpos.ne', hSmNeR] <;> ring
            have hxOfT_yR : xOfT (y0H + smInt * dR) = ((u + 1 : ℕ) : ℝ) / (M : ℝ) := by
              dsimp only [xOfT, dR, dL]; push_cast; field_simp [hqpos.ne', hMpos.ne', hSmNeR] <;> ring
            have hPointwise : ∀ x' ∈ Set.Ioo ((u : ℝ) / (M : ℝ)) (((u + 1 : ℕ) : ℝ) / (M : ℝ)),
                extendZero (gridDensity M B grid) (x', y + s * (x' - x)) ≤
                  if (cLo : ℝ) ≤ D * (yc + sm * (x' - xc)) ∧ D * (yc + sm * (x' - xc)) ≤ (cHi : ℝ)
                  then (rFirst : ℝ) / (B : ℝ) else 0 := by
              intro x' hx'
              set y' := y + s * (x' - x)
              unfold extendZero gridDensity
              by_cases hIn : 0 ≤ x' ∧ x' < 1 ∧ 0 ≤ y' ∧ y' < 1
              · have hIn' : 0 ≤ x' ∧ x' ≤ 1 ∧ 0 ≤ y' ∧ y' ≤ 1 := ⟨hIn.1, hIn.2.1.le, hIn.2.2.1, hIn.2.2.2.le⟩
                rw [if_pos hIn', if_pos hIn]
                have huEq : Nat.floor (x' * (M : ℝ)) = u := by
                  rw [Nat.floor_eq_iff (mul_nonneg hIn.1 hMpos.le)]
                  exact ⟨(div_le_iff₀ hMpos).mp hx'.1.le, by have := (lt_div_iff₀ hMpos).mp hx'.2; push_cast at this; exact this⟩
                have ⟨h1, h2⟩ := hInRange x' hx' hIn.2.2.1 hIn.2.2.2
                set vi := Nat.floor (y' * (M : ℝ))
                have hRay := ray_deviation_real_bound M q nS a b m u hM hq hnS hBox.1 hBox.2.1 hBox.2.2.1 hBox.2.2.2 hsL hsR hx'.1.le hx'.2.le
                dsimp only at hRay
                set T : ℝ := D * (yc + sm * (x' - xc))
                have hD_eq : D = (M : ℝ) * (wPix : ℝ) := by dsimp only [D, wPix]; push_cast; ring
                have hDev : |D * y' - T| ≤ (delta : ℝ) := by
                  have hEq : D * y' - T = D * (y' - (yc + sm * (x' - xc))) := by dsimp only [T]; ring
                  rw [hEq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ D)]
                  exact hRay
                have hAbs := abs_le.mp hDev
                have hViLo : (vi : ℝ) * (wPix : ℝ) ≤ D * y' := by
                  rw [hD_eq]; have := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hIn.2.2.1 hMpos.le)) (by positivity : (0 : ℝ) ≤ (wPix : ℝ)); linarith
                have hViHi : D * y' ≤ ((vi : ℝ) + 1) * (wPix : ℝ) := by
                  rw [hD_eq]; have := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (y' * (M : ℝ))).le (by positivity : (0 : ℝ) ≤ (wPix : ℝ)); linarith
                have hTlo_t : (tLo : ℝ) < T ∧ T < (tHi : ℝ) := by
                  have hxM1 : (2 * q * u : ℝ) < ((2 * q * M : ℕ) : ℝ) * x' := by
                    have := mul_lt_mul_of_pos_left hx'.1 (by positivity : (0 : ℝ) < ((2 * q * M : ℕ) : ℝ))
                    have hEq : ((2 * q * M : ℕ) : ℝ) * ((u : ℝ) / (M : ℝ)) = (2 * q * u : ℝ) := by
                      push_cast; field_simp [hMpos.ne'] <;> ring
                    linarith
                  have hxM2 : ((2 * q * M : ℕ) : ℝ) * x' < (2 * q * u : ℝ) + (2 * q : ℝ) := by
                    have := mul_lt_mul_of_pos_left hx'.2 (by positivity : (0 : ℝ) < ((2 * q * M : ℕ) : ℝ))
                    have hEq : ((2 * q * M : ℕ) : ℝ) * (((u + 1 : ℕ) : ℝ) / (M : ℝ)) = (2 * q * u : ℝ) + (2 * q : ℝ) := by
                      push_cast; field_simp [hMpos.ne'] <;> ring
                    linarith
                  rcases lt_or_gt_of_ne hSmNe with hNeg | hPos
                  · have hSmNegR : (smInt : ℝ) < 0 := Int.cast_lt_zero.mpr hNeg
                    have hyOrd : y0H + smInt * dR ≤ y0H + smInt * dL := by
                      dsimp only [dR]; rw [mul_add]
                      linarith [mul_nonpos_of_nonpos_of_nonneg hNeg.le (by omega : (0 : ℤ) ≤ (2 * q : ℤ))]
                    dsimp only [tLo, tHi, T]; rw [min_eq_right hyOrd, max_eq_left hyOrd, hT_eq]
                    dsimp only [dR, dL]; push_cast at hxM1 hxM2 ⊢; constructor <;> nlinarith
                  · have hSmPosR : (0 : ℝ) < (smInt : ℝ) := Int.cast_pos.mpr hPos
                    have hyOrd : y0H + smInt * dL ≤ y0H + smInt * dR := by
                      dsimp only [dR]; rw [mul_add]
                      linarith [mul_nonneg hPos.le (by omega : (0 : ℤ) ≤ (2 * q : ℤ))]
                    dsimp only [tLo, tHi, T]; rw [min_eq_left hyOrd, max_eq_right hyOrd, hT_eq]
                    dsimp only [dR, dL]; push_cast at hxM1 hxM2 ⊢; constructor <;> nlinarith
                have hA_le : (aSeg : ℝ) ≤ T := by
                  dsimp only [aSeg]; push_cast
                  have hvm : (vMin : ℝ) * (wPix : ℝ) ≤ (vi : ℝ) * (wPix : ℝ) :=
                    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) (Nat.cast_nonneg _)
                  linarith
                have hT_le_B : T ≤ (bSeg : ℝ) := by
                  dsimp only [bSeg]; push_cast
                  have hvm : ((vi : ℝ) + 1) * (wPix : ℝ) ≤ ((vMax : ℝ) + 1) * (wPix : ℝ) :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : vi + 1 ≤ vMax + 1)) (Nat.cast_nonneg _)
                  linarith
                have hInC : (cLo : ℝ) ≤ T ∧ T ≤ (cHi : ℝ) := by
                  constructor
                  · dsimp only [cLo]; split_ifs <;> linarith
                  · dsimp only [cHi]; split_ifs <;> linarith
                rw [if_pos hInC, huEq, hValEq vi h1 h2]
              · have hZero : (if 0 ≤ x' ∧ x' ≤ 1 ∧ 0 ≤ y' ∧ y' ≤ 1 then
                    if 0 ≤ x' ∧ x' < 1 ∧ 0 ≤ y' ∧ y' < 1 then
                      ((grid[Nat.floor (x' * (M : ℝ)) * M + Nat.floor (y' * (M : ℝ))]! : ℕ) : ℝ) / (B : ℝ)
                    else 0
                  else 0) = 0 := by rw [if_neg hIn]; split_ifs <;> rfl
                rw [hZero]; split_ifs <;> positivity
            -- Split [u/M, (u+1)/M] around [cLo, cHi]
            set f : ℝ → ℝ := fun x' => extendZero (gridDensity M B grid) (x', y + s * (x' - x))
            have hfInt : ∀ p q', IntervalIntegrable f volume p q' := fun p q' =>
              intervalIntegrable_gridDensity_lineH hM B grid x y s p q'
            have huLe : (u : ℝ) / (M : ℝ) ≤ ((u + 1 : ℕ) : ℝ) / (M : ℝ) := by
              apply div_le_div_of_nonneg_right _ hMpos.le; push_cast; linarith
            by_cases hcGt : cHi > cLo
            · -- cLo < cHi, and tLo ≤ cLo < cHi ≤ tHi
              rw [if_pos hcGt]
              have hcLoGe : tLo ≤ cLo := by dsimp only [cLo]; split_ifs <;> omega
              have hcHiLe : cHi ≤ tHi := by dsimp only [cHi]; split_ifs <;> omega
              set p1 := min (xOfT cLo) (xOfT cHi)
              set p2 := max (xOfT cLo) (xOfT cHi)
              have hOrder : (u : ℝ) / (M : ℝ) ≤ p1 ∧ p1 ≤ p2 ∧ p2 ≤ ((u + 1 : ℕ) : ℝ) / (M : ℝ) ∧
                  (∀ x' ∈ Set.Ioo ((u : ℝ) / (M : ℝ)) p1,
                    ¬ ((cLo : ℝ) ≤ D * (yc + sm * (x' - xc)) ∧ D * (yc + sm * (x' - xc)) ≤ (cHi : ℝ))) ∧
                  (∀ x' ∈ Set.Ioo p2 (((u + 1 : ℕ) : ℝ) / (M : ℝ)),
                    ¬ ((cLo : ℝ) ≤ D * (yc + sm * (x' - xc)) ∧ D * (yc + sm * (x' - xc)) ≤ (cHi : ℝ))) := by
                rcases lt_or_gt_of_ne hSmNe with hNeg | hPos
                · have hSmNegR : (smInt : ℝ) < 0 := Int.cast_lt_zero.mpr hNeg
                  have hMono : ∀ a1 a2 : ℤ, a1 ≤ a2 → xOfT a2 ≤ xOfT a1 := fun a1 a2 hle => by
                    dsimp only [xOfT]; apply div_le_div_of_nonneg_right _ (by positivity)
                    have hdiv : ((a2 : ℝ) - (y0H : ℝ)) / (smInt : ℝ) ≤ ((a1 : ℝ) - (y0H : ℝ)) / (smInt : ℝ) := by
                      rw [div_eq_mul_inv, div_eq_mul_inv]
                      exact mul_le_mul_of_nonpos_right
                        (by exact_mod_cast (by omega : a1 - y0H ≤ a2 - y0H)) (inv_nonpos.mpr hSmNegR.le)
                    linarith
                  have hxOrd : xOfT cHi ≤ xOfT cLo := hMono cLo cHi (by omega)
                  have hyOrd : y0H + smInt * dR ≤ y0H + smInt * dL := by
                    dsimp only [dR]; rw [mul_add]
                    linarith [mul_nonpos_of_nonpos_of_nonneg hNeg.le (by omega : (0 : ℤ) ≤ (2 * q : ℤ))]
                  have htLoEq : tLo = y0H + smInt * dR := min_eq_right hyOrd
                  have htHiEq : tHi = y0H + smInt * dL := max_eq_left hyOrd
                  have hp1 : p1 = xOfT cHi := min_eq_right hxOrd
                  have hp2 : p2 = xOfT cLo := max_eq_left hxOrd
                  refine ⟨by rw [hp1, ← hxOfT_yL, ← htHiEq]; exact hMono cHi tHi hcHiLe,
                          by rw [hp1, hp2]; exact hxOrd,
                          by rw [hp2, ← hxOfT_yR, ← htLoEq]; exact hMono tLo cLo hcLoGe, ?_, ?_⟩
                  · intro x' hx' hIn
                    rw [hp1] at hx'
                    have h2qM : (0 : ℝ) < ((2 * q * M : ℕ) : ℝ) := by positivity
                    have hgt : (cHi : ℝ) < D * (yc + sm * (x' - xc)) := by
                      rw [← hT_xOfT cHi, hT_eq, hT_eq]
                      have h1 := mul_lt_mul_of_pos_left hx'.2 h2qM
                      have h2 : (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * xOfT cHi - ((2 * a + 1 : ℕ) : ℝ)) <
                          (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * x' - ((2 * a + 1 : ℕ) : ℝ)) :=
                        mul_lt_mul_of_neg_left (by linarith) hSmNegR
                      linarith
                    linarith [hIn.2]
                  · intro x' hx' hIn
                    rw [hp2] at hx'
                    have h2qM : (0 : ℝ) < ((2 * q * M : ℕ) : ℝ) := by positivity
                    have hlt' : D * (yc + sm * (x' - xc)) < (cLo : ℝ) := by
                      rw [← hT_xOfT cLo, hT_eq, hT_eq]
                      have h1 := mul_lt_mul_of_pos_left hx'.1 h2qM
                      have h2 : (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * x' - ((2 * a + 1 : ℕ) : ℝ)) <
                          (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * xOfT cLo - ((2 * a + 1 : ℕ) : ℝ)) :=
                        mul_lt_mul_of_neg_left (by linarith) hSmNegR
                      linarith
                    linarith [hIn.1]
                · have hSmPosR : (0 : ℝ) < (smInt : ℝ) := Int.cast_pos.mpr hPos
                  have hMono : ∀ a1 a2 : ℤ, a1 ≤ a2 → xOfT a1 ≤ xOfT a2 := fun a1 a2 hle => by
                    dsimp only [xOfT]; apply div_le_div_of_nonneg_right _ (by positivity)
                    have hdiv : ((a1 : ℝ) - (y0H : ℝ)) / (smInt : ℝ) ≤ ((a2 : ℝ) - (y0H : ℝ)) / (smInt : ℝ) :=
                      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : a1 - y0H ≤ a2 - y0H)) hSmPosR.le
                    linarith
                  have hxOrd : xOfT cLo ≤ xOfT cHi := hMono cLo cHi (by omega)
                  have hyOrd : y0H + smInt * dL ≤ y0H + smInt * dR := by
                    dsimp only [dR]; rw [mul_add]
                    linarith [mul_nonneg hPos.le (by omega : (0 : ℤ) ≤ (2 * q : ℤ))]
                  have htLoEq : tLo = y0H + smInt * dL := min_eq_left hyOrd
                  have htHiEq : tHi = y0H + smInt * dR := max_eq_right hyOrd
                  have hp1 : p1 = xOfT cLo := min_eq_left hxOrd
                  have hp2 : p2 = xOfT cHi := max_eq_right hxOrd
                  refine ⟨by rw [hp1, ← hxOfT_yL, ← htLoEq]; exact hMono tLo cLo hcLoGe,
                          by rw [hp1, hp2]; exact hxOrd,
                          by rw [hp2, ← hxOfT_yR, ← htHiEq]; exact hMono cHi tHi hcHiLe, ?_, ?_⟩
                  · intro x' hx' hIn
                    rw [hp1] at hx'
                    have h2qM : (0 : ℝ) < ((2 * q * M : ℕ) : ℝ) := by positivity
                    have hlt' : D * (yc + sm * (x' - xc)) < (cLo : ℝ) := by
                      rw [← hT_xOfT cLo, hT_eq, hT_eq]
                      have h1 := mul_lt_mul_of_pos_left hx'.2 h2qM
                      have h2 : (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * x' - ((2 * a + 1 : ℕ) : ℝ)) <
                          (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * xOfT cLo - ((2 * a + 1 : ℕ) : ℝ)) :=
                        mul_lt_mul_of_pos_left (by linarith) hSmPosR
                      linarith
                    linarith [hIn.1]
                  · intro x' hx' hIn
                    rw [hp2] at hx'
                    have h2qM : (0 : ℝ) < ((2 * q * M : ℕ) : ℝ) := by positivity
                    have hgt : (cHi : ℝ) < D * (yc + sm * (x' - xc)) := by
                      rw [← hT_xOfT cHi, hT_eq, hT_eq]
                      have h1 := mul_lt_mul_of_pos_left hx'.1 h2qM
                      have h2 : (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * xOfT cHi - ((2 * a + 1 : ℕ) : ℝ)) <
                          (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * x' - ((2 * a + 1 : ℕ) : ℝ)) :=
                        mul_lt_mul_of_pos_left (by linarith) hSmPosR
                      linarith
                    linarith [hIn.2]
              have hSplit1 := intervalIntegral.integral_add_adjacent_intervals (hfInt ((u : ℝ) / (M : ℝ)) p1) (hfInt p1 p2)
              have hSplit2 := intervalIntegral.integral_add_adjacent_intervals (hfInt ((u : ℝ) / (M : ℝ)) p2) (hfInt p2 (((u + 1 : ℕ) : ℝ) / (M : ℝ)))
              have hI1 : ∫ x' in ((u : ℝ) / (M : ℝ))..p1, f x' ≤ 0 := by
                have := integral_le_const_of_Ioo hOrder.1 (hfInt _ _) (C := 0) fun x' hx' => by
                  have hp := hPointwise x' ⟨hx'.1, lt_of_lt_of_le hx'.2 (le_trans hOrder.2.1 hOrder.2.2.1)⟩
                  rw [if_neg (hOrder.2.2.2.1 x' hx')] at hp; exact hp
                linarith
              have hI3 : ∫ x' in p2..(((u + 1 : ℕ) : ℝ) / (M : ℝ)), f x' ≤ 0 := by
                have := integral_le_const_of_Ioo hOrder.2.2.1 (hfInt _ _) (C := 0) fun x' hx' => by
                  have hp := hPointwise x' ⟨lt_of_le_of_lt (le_trans hOrder.1 hOrder.2.1) hx'.1, hx'.2⟩
                  rw [if_neg (hOrder.2.2.2.2 x' hx')] at hp; exact hp
                linarith
              have hI2 : ∫ x' in p1..p2, f x' ≤ ((rFirst : ℝ) / (B : ℝ)) * (p2 - p1) := by
                apply integral_le_const_of_Ioo hOrder.2.1 (hfInt _ _)
                intro x' hx'
                have hp := hPointwise x' ⟨lt_of_le_of_lt hOrder.1 hx'.1, lt_of_lt_of_le hx'.2 hOrder.2.2.1⟩
                split_ifs at hp
                · exact hp
                · exact le_trans hp (by positivity)
              have hLen : p2 - p1 = ((Int.toNat (cHi - cLo) : ℕ) : ℝ) / ((M : ℝ) * (span : ℝ)) := by
                have hDiffPos : (0 : ℝ) < (cHi : ℝ) - (cLo : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < cHi - cLo)
                have hSub : xOfT cHi - xOfT cLo = ((cHi : ℝ) - (cLo : ℝ)) / (((2 * q * M : ℕ) : ℝ) * (smInt : ℝ)) := by
                  dsimp only [xOfT]; push_cast; field_simp [hqpos.ne', hMpos.ne', hSmNeR] <;> ring
                have hAbsSpan : |(smInt : ℝ)| = (smInt.natAbs : ℝ) := by
                  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
                have hMaxMin : p2 - p1 = |xOfT cHi - xOfT cLo| := by
                  dsimp only [p1, p2]
                  rcases le_total (xOfT cLo) (xOfT cHi) with h | h
                  · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]
                  · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]; ring
                have hToNat : ((Int.toNat (cHi - cLo) : ℕ) : ℝ) = (cHi : ℝ) - (cLo : ℝ) := by
                  have : ((Int.toNat (cHi - cLo) : ℕ) : ℤ) = cHi - cLo := Int.toNat_of_nonneg (by omega)
                  exact_mod_cast this
                rw [hMaxMin, hSub, abs_div, abs_of_pos hDiffPos, abs_mul, abs_of_pos (by positivity), hAbsSpan, hToNat]
                dsimp only [span]; push_cast; ring
              have hComb : ∫ x' in ((u : ℝ) / (M : ℝ))..(((u + 1 : ℕ) : ℝ) / (M : ℝ)), f x' ≤
                  ((rFirst : ℝ) / (B : ℝ)) * (p2 - p1) := by linarith
              calc ∫ x' in ((u : ℝ) / (M : ℝ))..(((u + 1 : ℕ) : ℝ) / (M : ℝ)), f x'
                  ≤ ((rFirst : ℝ) / (B : ℝ)) * (p2 - p1) := hComb
                _ = ((rFirst : ℝ) / (B : ℝ)) * (((Int.toNat (cHi - cLo) : ℕ) : ℝ) / ((M : ℝ) * (span : ℝ))) := by rw [hLen]
                _ = ((Int.toNat (cHi - cLo) * rFirst : ℕ) : ℝ) / ((M * B * span : ℕ) : ℝ) := by
                    push_cast; field_simp [hMpos.ne', hBpos.ne', hSpanPosR.ne'] <;> ring
            · -- cHi ≤ cLo: at most a single point xOfT cLo can satisfy cLo ≤ T ≤ cHi!
              rw [if_neg hcGt, Nat.cast_zero, zero_div]
              set p0 := max ((u : ℝ) / (M : ℝ)) (min (((u + 1 : ℕ) : ℝ) / (M : ℝ)) (xOfT cLo))
              have hp0_1 : (u : ℝ) / (M : ℝ) ≤ p0 := le_max_left _ _
              have hp0_2 : p0 ≤ ((u + 1 : ℕ) : ℝ) / (M : ℝ) := max_le huLe (min_le_left _ _)
              have hZeroNe : ∀ x' ∈ Set.Ioo ((u : ℝ) / (M : ℝ)) (((u + 1 : ℕ) : ℝ) / (M : ℝ)),
                  x' ≠ xOfT cLo → f x' ≤ 0 := by
                intro x' hx' hne
                have hp := hPointwise x' hx'
                suffices hNot : ¬ ((cLo : ℝ) ≤ D * (yc + sm * (x' - xc)) ∧ D * (yc + sm * (x' - xc)) ≤ (cHi : ℝ)) by
                  rw [if_neg hNot] at hp; exact hp
                rintro ⟨h1, h2⟩
                have hcLe : (cHi : ℝ) ≤ (cLo : ℝ) := by exact_mod_cast (by omega : cHi ≤ cLo)
                have hTeq : D * (yc + sm * (x' - xc)) = (cLo : ℝ) := le_antisymm (le_trans h2 hcLe) h1
                apply hne
                rw [← hT_xOfT cLo, hT_eq, hT_eq] at hTeq
                have h2qM : ((2 * q * M : ℕ) : ℝ) ≠ 0 := by positivity
                have hLin : ((2 * q * M : ℕ) : ℝ) * x' = ((2 * q * M : ℕ) : ℝ) * xOfT cLo := by
                  have := mul_left_cancel₀ hSmNeR (by linarith : (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * x' - ((2 * a + 1 : ℕ) : ℝ)) =
                    (smInt : ℝ) * (((2 * q * M : ℕ) : ℝ) * xOfT cLo - ((2 * a + 1 : ℕ) : ℝ)))
                  linarith
                exact mul_left_cancel₀ h2qM hLin
              have hI1 : ∫ x' in ((u : ℝ) / (M : ℝ))..p0, f x' ≤ 0 := by
                have := integral_le_const_of_Ioo hp0_1 (hfInt _ _) (C := 0) fun x' hx' => by
                  apply hZeroNe x' ⟨hx'.1, lt_of_lt_of_le hx'.2 hp0_2⟩
                  intro heq; rw [heq] at hx'
                  have hx2 : xOfT cLo < max ((u : ℝ) / (M : ℝ)) (min (((u + 1 : ℕ) : ℝ) / (M : ℝ)) (xOfT cLo)) := hx'.2
                  have hlt : xOfT cLo < min (((u + 1 : ℕ) : ℝ) / (M : ℝ)) (xOfT cLo) := by
                    rcases le_total ((u : ℝ) / (M : ℝ)) (min (((u + 1 : ℕ) : ℝ) / (M : ℝ)) (xOfT cLo)) with hle | hle
                    · rwa [max_eq_right hle] at hx2
                    · rw [max_eq_left hle] at hx2; linarith [hx'.1]
                  exact lt_irrefl _ (lt_of_lt_of_le hlt (min_le_right _ _))
                linarith
              have hI2 : ∫ x' in p0..(((u + 1 : ℕ) : ℝ) / (M : ℝ)), f x' ≤ 0 := by
                have := integral_le_const_of_Ioo hp0_2 (hfInt _ _) (C := 0) fun x' hx' => by
                  apply hZeroNe x' ⟨lt_of_le_of_lt hp0_1 hx'.1, hx'.2⟩
                  intro heq; rw [heq] at hx'
                  have hx1 : max ((u : ℝ) / (M : ℝ)) (min (((u + 1 : ℕ) : ℝ) / (M : ℝ)) (xOfT cLo)) < xOfT cLo := hx'.1
                  have hgt : min (((u + 1 : ℕ) : ℝ) / (M : ℝ)) (xOfT cLo) < xOfT cLo := lt_of_le_of_lt (le_max_right _ _) hx1
                  rcases le_total (((u + 1 : ℕ) : ℝ) / (M : ℝ)) (xOfT cLo) with hle | hle
                  · rw [min_eq_left hle] at hgt; linarith [hx'.2]
                  · rw [min_eq_right hle] at hgt; exact lt_irrefl _ hgt
                linarith
              have hSplit := intervalIntegral.integral_add_adjacent_intervals (hfInt ((u : ℝ) / (M : ℝ)) p0) (hfInt p0 (((u + 1 : ℕ) : ℝ) / (M : ℝ)))
              change ∫ x' in ((u : ℝ) / (M : ℝ))..(((u + 1 : ℕ) : ℝ) / (M : ℝ)), f x' ≤ 0
              linarith
          · -- General sorted-breakpoint branch!
            rw [if_neg hAllEq]
            set pts := buildBreakpointsAux wPix tLo tHi delta vMin len [tLo, tHi]
            have hBaseP : ([tLo, tHi] : List ℤ).Pairwise (· < ·) := by simp [htLt]
            have hBaseBd : ∀ z ∈ ([tLo, tHi] : List ℤ), tLo ≤ z ∧ z ≤ tHi := by
              intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl <;> omega
            have ⟨hBaseMem, hPtsP, hPtsBd, hPtsIn⟩ :=
              buildBreakpointsAux_inv wPix tLo tHi delta vMin len [tLo, tHi] hBaseP hBaseBd
            have hHead : pts.head? = some tLo :=
              head_eq_of_pairwise_bounds pts hPtsP (hBaseMem tLo (by simp)) (fun z hz => (hPtsBd z hz).1)
            have hLast : pts.getLast? = some tHi :=
              getLast_eq_of_pairwise_bounds pts hPtsP (hBaseMem tHi (by simp)) (fun z hz => (hPtsBd z hz).2)
            have hNoBreak : ∀ e0 e1, (e0, e1) ∈ pts.zip pts.tail →
                ∀ vi < M,
                  ¬ (e0 < (vi : ℤ) * (wPix : ℤ) - delta ∧ (vi : ℤ) * (wPix : ℤ) - delta < e1) ∧
                  ¬ (e0 < ((vi : ℤ) + 1) * (wPix : ℤ) + delta ∧ ((vi : ℤ) + 1) * (wPix : ℤ) + delta < e1) := by
              intro e0 e1 hzip vi hviLt
              have he0_mem : e0 ∈ pts := (List.of_mem_zip hzip).1
              have he1_mem : e1 ∈ pts := List.mem_of_mem_tail (List.of_mem_zip hzip).2
              have he0_ge : tLo ≤ e0 := (hPtsBd e0 he0_mem).1
              have he1_le : e1 ≤ tHi := (hPtsBd e1 he1_mem).2
              by_cases hLo : vi < vMin
              · -- Then (vi + 1) * wPix + delta ≤ tLo ≤ e0!
                have hHiLe : ((vi : ℤ) + 1) * (wPix : ℤ) + delta ≤ tLo := by
                  by_contra hgt
                  have := hVMinLe vi (by omega); omega
                have hLoLe : (vi : ℤ) * (wPix : ℤ) - delta ≤ ((vi : ℤ) + 1) * (wPix : ℤ) + delta := by
                  nlinarith
                omega
              · by_cases hHi : vMax < vi
                · -- Then tHi ≤ vi * wPix - delta!
                  have hLoGe : tHi ≤ (vi : ℤ) * (wPix : ℤ) - delta := by
                    by_contra hlt
                    have hZ := hVMaxGe vi hviLt (by omega)
                    have : vi ≤ vMax := by
                      dsimp only [vMax]
                      exact le_min (by omega) (by omega)
                    omega
                  have hHiGe : (vi : ℤ) * (wPix : ℤ) - delta ≤ ((vi : ℤ) + 1) * (wPix : ℤ) + delta := by
                    nlinarith
                  omega
                · -- vMin ≤ vi ≤ vMax: both interior breakpoints are in `pts`!
                  have hk : vi - vMin < len := by dsimp only [len]; omega
                  have ⟨hp0, hp1⟩ := hPtsIn (vi - vMin) hk
                  have hAdd : vMin + (vi - vMin) = vi := by omega
                  simp only [hAdd] at hp0 hp1
                  constructor
                  · intro hbet
                    exact no_mem_between_adjacent pts hPtsP e0 e1 hzip _ (hp0 ⟨by omega, by omega⟩) hbet
                  · intro hbet
                    exact no_mem_between_adjacent pts hPtsP e0 e1 hzip _ (hp1 ⟨by omega, by omega⟩) hbet
            exact col_integral_le_breakpointSum hM hB hq hnS hEven hu grid hBox hsL hsR pts hPtsP hHead hLast hNoBreak


/-! ### 4. Pure Subcell Upper Bound & Full Dyadic Quadtree Real Soundness (`alphaRho < 1`) -/

/-- Pure structural-recursive H-sector line sum over all `M` columns for slope bin `m`. -/
def pureLineSumH (grid : Array ℕ) (M q nS a b m : ℕ) : ℕ :=
  let wPix := 2 * q * nS
  let y0H : ℤ := ((2 * b + 1) * nS : ℤ)
  let a2p1 : ℤ := (2 * a + 1 : ℤ)
  let sm : ℤ := (2 * m + 1 : ℤ) - (nS : ℤ)
  let absSm : ℕ := sm.natAbs
  ∑ u ∈ Finset.range M,
    let dL : ℤ := (2 * q * u : ℤ) - a2p1
    let dR : ℤ := dL + (2 * q : ℤ)
    let tLo := min (y0H + sm * dL) (y0H + sm * dR)
    let tHi := max (y0H + sm * dL) (y0H + sm * dR)
    let delta : ℤ := ((nS + absSm + max dL.natAbs dR.natAbs + 1 : ℕ) : ℤ)
    pureDilatedColIntegral grid (u * M) M wPix tLo tHi delta

/-- Pure structural-recursive subcell `A_sub` bound matching `exactSubcellSupAlphaInt`. -/
def pureSubcellSupAlpha (grid gridT : Array ℕ) (M B q nS a b : ℕ) : ℕ :=
  (∑ m ∈ Finset.range nS,
    let sm : ℤ := (2 * m + 1 : ℤ) - (nS : ℤ)
    let den : ℕ := M * B * (2 * q * sm.natAbs)
    let pInt := ceilDiv (pureLineSumH grid M q nS a b m * qScale) den
    pInt * pInt) +
  (∑ m ∈ Finset.range nS,
    let sm : ℤ := (2 * m + 1 : ℤ) - (nS : ℤ)
    let den : ℕ := M * B * (2 * q * sm.natAbs)
    let pInt := ceilDiv (pureLineSumH gridT M q nS b a m * qScale) den
    pInt * pInt)

/-- Pure dyadic quadtree verifier requiring every leaf to use an even positive `nS`. -/
def pureCheckQuadCert (grid gridT : Array ℕ) (M B q a b : ℕ) : QuadCert → Bool
  | .leaf nS =>
    decide (0 < nS ∧ nS % 2 = 0) &&
    checkAlphaStrictLT1 (pureSubcellSupAlpha grid gridT M B q nS a b) nS
  | .split c00 c01 c10 c11 =>
    pureCheckQuadCert grid gridT M B (2 * q) (2 * a)     (2 * b)     c00 &&
    pureCheckQuadCert grid gridT M B (2 * q) (2 * a)     (2 * b + 1) c01 &&
    pureCheckQuadCert grid gridT M B (2 * q) (2 * a + 1) (2 * b)     c10 &&
    pureCheckQuadCert grid gridT M B (2 * q) (2 * a + 1) (2 * b + 1) c11

/-- Pointwise upper bound on `pH (gridDensity M B grid) x y s` across slope bin `m`. -/
theorem pH_le_subcellBinBound
    {M B q nS a b m : ℕ} (hM : 0 < M) (hB : 0 < B) (hq : 0 < q) (hnS : 0 < nS)
    (hEven : nS % 2 = 0) (grid : Array ℕ) {x y s : ℝ}
    (hBox : InRealDyadicBox M q a b x y)
    (hsL : ((2 * m + 1 : ℤ) - (nS : ℤ) - 1 : ℝ) / (nS : ℝ) ≤ s)
    (hsR : s ≤ ((2 * m + 1 : ℤ) - (nS : ℤ) + 1 : ℝ) / (nS : ℝ)) :
    let sm : ℤ := (2 * m + 1 : ℤ) - (nS : ℤ)
    let den : ℕ := M * B * (2 * q * sm.natAbs)
    pH (gridDensity M B grid) x y s ≤
      ((ceilDiv (pureLineSumH grid M q nS a b m * qScale) den : ℕ) : ℝ) / (qScale : ℝ) := by
  intro sm den
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hSmNe : sm ≠ 0 := by dsimp only [sm]; omega
  have hDenPos : 0 < den := by
    dsimp only [den]
    have : 0 < sm.natAbs := Int.natAbs_pos.mpr hSmNe
    positivity
  have hDenPosR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hDenPos
  have hQPosR : (0 : ℝ) < (qScale : ℝ) := by unfold qScale; norm_num
  have hSplit : pH (gridDensity M B grid) x y s =
      ∑ u ∈ Finset.range M,
        ∫ x' in ((u : ℝ) / (M : ℝ))..(((u + 1 : ℕ) : ℝ) / (M : ℝ)),
          extendZero (gridDensity M B grid) (x', y + s * (x' - x)) := by
    unfold pH
    have hAdj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun x' => extendZero (gridDensity M B grid) (x', y + s * (x' - x)))
      (a := fun k : ℕ => (k : ℝ) / (M : ℝ)) (n := M)
      (fun k _ => intervalIntegrable_gridDensity_lineH hM B grid x y s _ _)
    have h0 : ((0 : ℕ) : ℝ) / (M : ℝ) = 0 := by simp
    have h1 : ((M : ℕ) : ℝ) / (M : ℝ) = 1 := div_self hMpos.ne'
    rw [h0, h1] at hAdj
    exact hAdj.symm
  have hSumLe :
      ∑ u ∈ Finset.range M,
        ∫ x' in ((u : ℝ) / (M : ℝ))..(((u + 1 : ℕ) : ℝ) / (M : ℝ)),
          extendZero (gridDensity M B grid) (x', y + s * (x' - x)) ≤
      (pureLineSumH grid M q nS a b m : ℝ) / (den : ℝ) := by
    unfold pureLineSumH
    rw [Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_le_sum
    intro u hu
    exact col_integral_le_pureDilatedColIntegral hM hB hq hnS hEven (Finset.mem_range.mp hu)
      grid hBox hsL hsR
  have hCeil : (pureLineSumH grid M q nS a b m : ℝ) / (den : ℝ) ≤
      ((ceilDiv (pureLineSumH grid M q nS a b m * qScale) den : ℕ) : ℝ) / (qScale : ℝ) := by
    rw [div_le_div_iff₀ hDenPosR hQPosR]
    exact_mod_cast ceilDiv_sound (pureLineSumH grid M q nS a b m * qScale) den hDenPos
  rw [hSplit]
  exact le_trans hSumLe hCeil

/-- **Theorem 2.3 (Leaf Soundness)**: if a leaf `(q, a, b, nS)` passes `checkAlphaStrictLT1`
    with `pureSubcellSupAlpha`, then `alphaRho (gridDensity M B grid) x y < 1` for EVERY
    real point `(x, y)` in `[a/(qM), (a+1)/(qM)] × [b/(qM), (b+1)/(qM)]`! -/
theorem alphaRho_gridDensity_lt_one_of_leaf
    {M B q nS a b : ℕ} (hM : 0 < M) (hB : 0 < B) (hq : 0 < q) (hnS : 0 < nS)
    (hEven : nS % 2 = 0) (grid gridT : Array ℕ) (hT : IsTranspose M grid gridT)
    (hCheck : checkAlphaStrictLT1 (pureSubcellSupAlpha grid gridT M B q nS a b) nS = true)
    {x y : ℝ} (hBox : InRealDyadicBox M q a b x y) :
    alphaRho (gridDensity M B grid) x y < 1 := by
  have hnSpos : (0 : ℝ) < (nS : ℝ) := Nat.cast_pos.mpr hnS
  have hQPosR : (0 : ℝ) < (qScale : ℝ) := by unfold qScale; norm_num
  set F : ℝ → ℝ := fun s => pH (gridDensity M B grid) x y s ^ 2 + pV (gridDensity M B grid) x y s ^ 2
  set bBin : ℕ → ℝ := fun k => -1 + 2 * (k : ℝ) / (nS : ℝ)
  have hSplit : ∫ s in (-1 : ℝ)..1, F s =
      ∑ m ∈ Finset.range nS, ∫ s in (bBin m)..(bBin (m + 1)), F s := by
    have hAdj := intervalIntegral.sum_integral_adjacent_intervals (f := F) (a := bBin) (n := nS)
      (fun k _ => intervalIntegrable_alphaIntegrand_gridDensity hM B grid x y _ _)
    have h0 : bBin 0 = -1 := by dsimp only [bBin]; simp
    have h1 : bBin nS = 1 := by dsimp only [bBin]; field_simp [hnSpos.ne'] <;> ring
    rw [h0, h1] at hAdj
    exact hAdj.symm
  have hBoxSwap : InRealDyadicBox M q b a y x := ⟨hBox.2.2.1, hBox.2.2.2, hBox.1, hBox.2.1⟩
  have hBinLe : ∀ m ∈ Finset.range nS,
      ∫ s in (bBin m)..(bBin (m + 1)), F s ≤
        (2 / (nS : ℝ)) *
          ((((ceilDiv (pureLineSumH grid M q nS a b m * qScale) (M * B * (2 * q * ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs)) : ℕ) : ℝ) ^ 2 +
            ((ceilDiv (pureLineSumH gridT M q nS b a m * qScale) (M * B * (2 * q * ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs)) : ℕ) : ℝ) ^ 2) /
           (qScale : ℝ) ^ 2) := by
    intro m _
    have hLeBin : bBin m ≤ bBin (m + 1) := by
      dsimp only [bBin]; push_cast
      have : (0 : ℝ) ≤ 2 / (nS : ℝ) := by positivity
      have hSub : -1 + 2 * ((m : ℝ) + 1) / (nS : ℝ) - (-1 + 2 * (m : ℝ) / (nS : ℝ)) = 2 / (nS : ℝ) := by
        field_simp [hnSpos.ne'] <;> ring
      linarith
    have hLen : bBin (m + 1) - bBin m = 2 / (nS : ℝ) := by
      dsimp only [bBin]; push_cast; field_simp [hnSpos.ne'] <;> ring
    have hL_eq : bBin m = (((2 * m + 1 : ℤ) - (nS : ℤ) - 1 : ℤ) : ℝ) / (nS : ℝ) := by
      dsimp only [bBin]; push_cast; field_simp [hnSpos.ne'] <;> ring
    have hR_eq : bBin (m + 1) = (((2 * m + 1 : ℤ) - (nS : ℤ) + 1 : ℤ) : ℝ) / (nS : ℝ) := by
      dsimp only [bBin]; push_cast; field_simp [hnSpos.ne'] <;> ring
    have hInt := integral_le_const_of_Ioo hLeBin (intervalIntegrable_alphaIntegrand_gridDensity hM B grid x y _ _)
      (C := (((ceilDiv (pureLineSumH grid M q nS a b m * qScale) (M * B * (2 * q * ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs)) : ℕ) : ℝ) ^ 2 +
             ((ceilDiv (pureLineSumH gridT M q nS b a m * qScale) (M * B * (2 * q * ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs)) : ℕ) : ℝ) ^ 2) /
            (qScale : ℝ) ^ 2)
      (fun s hs => by
        have hsL : ((2 * m + 1 : ℤ) - (nS : ℤ) - 1 : ℝ) / (nS : ℝ) ≤ s := by
          have : (((2 * m + 1 : ℤ) - (nS : ℤ) - 1 : ℤ) : ℝ) / (nS : ℝ) ≤ s := by rw [← hL_eq]; exact hs.1.le
          push_cast at this ⊢; exact this
        have hsR : s ≤ ((2 * m + 1 : ℤ) - (nS : ℤ) + 1 : ℝ) / (nS : ℝ) := by
          have : s ≤ (((2 * m + 1 : ℤ) - (nS : ℤ) + 1 : ℤ) : ℝ) / (nS : ℝ) := by rw [← hR_eq]; exact hs.2.le
          push_cast at this ⊢; exact this
        have hH0 : 0 ≤ pH (gridDensity M B grid) x y s :=
          pH_nonneg (fun p _ => gridDensity_nonneg M B grid p) x y s
        have hV0 : 0 ≤ pV (gridDensity M B grid) x y s :=
          pV_nonneg (fun p _ => gridDensity_nonneg M B grid p) x y s
        have hHle := pH_le_subcellBinBound hM hB hq hnS hEven grid hBox hsL hsR
        have hVle : pV (gridDensity M B grid) x y s ≤
            ((ceilDiv (pureLineSumH gridT M q nS b a m * qScale) (M * B * (2 * q * ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs)) : ℕ) : ℝ) / (qScale : ℝ) := by
          rw [pV_gridDensity_eq_pH_transpose hM B grid gridT hT]
          exact pH_le_subcellBinBound hM hB hq hnS hEven gridT hBoxSwap hsL hsR
        have hSq1 : pH (gridDensity M B grid) x y s ^ 2 ≤
            (((ceilDiv (pureLineSumH grid M q nS a b m * qScale) (M * B * (2 * q * ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs)) : ℕ) : ℝ) / (qScale : ℝ)) ^ 2 := by
          nlinarith
        have hSq2 : pV (gridDensity M B grid) x y s ^ 2 ≤
            (((ceilDiv (pureLineSumH gridT M q nS b a m * qScale) (M * B * (2 * q * ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs)) : ℕ) : ℝ) / (qScale : ℝ)) ^ 2 := by
          nlinarith
        have hAdd :
            (((ceilDiv (pureLineSumH grid M q nS a b m * qScale) (M * B * (2 * q * ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs)) : ℕ) : ℝ) / (qScale : ℝ)) ^ 2 +
            (((ceilDiv (pureLineSumH gridT M q nS b a m * qScale) (M * B * (2 * q * ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs)) : ℕ) : ℝ) / (qScale : ℝ)) ^ 2 =
            (((ceilDiv (pureLineSumH grid M q nS a b m * qScale) (M * B * (2 * q * ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs)) : ℕ) : ℝ) ^ 2 +
             ((ceilDiv (pureLineSumH gridT M q nS b a m * qScale) (M * B * (2 * q * ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs)) : ℕ) : ℝ) ^ 2) /
            (qScale : ℝ) ^ 2 := by
          rw [div_pow, div_pow, add_div]
        linarith)
    rw [hLen] at hInt
    exact hInt.trans_eq (mul_comm _ _)
  have hIntTotal : ∫ s in (-1 : ℝ)..1, F s ≤
      (2 / (nS : ℝ)) * ((pureSubcellSupAlpha grid gridT M B q nS a b : ℝ) / (qScale : ℝ) ^ 2) := by
    rw [hSplit]
    calc ∑ m ∈ Finset.range nS, ∫ s in (bBin m)..(bBin (m + 1)), F s
        ≤ ∑ m ∈ Finset.range nS,
            (2 / (nS : ℝ)) *
              ((((ceilDiv (pureLineSumH grid M q nS a b m * qScale) (M * B * (2 * q * ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs)) : ℕ) : ℝ) ^ 2 +
                ((ceilDiv (pureLineSumH gridT M q nS b a m * qScale) (M * B * (2 * q * ((2 * m + 1 : ℤ) - (nS : ℤ)).natAbs)) : ℕ) : ℝ) ^ 2) /
               (qScale : ℝ) ^ 2) := Finset.sum_le_sum hBinLe
      _ = (2 / (nS : ℝ)) * ((pureSubcellSupAlpha grid gridT M B q nS a b : ℝ) / (qScale : ℝ) ^ 2) := by
          unfold pureSubcellSupAlpha
          rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
          congr 2
          dsimp only
          push_cast
          simp only [sq]
  unfold alphaRho
  calc (3 / Real.pi ^ 2) * ∫ s in (-1 : ℝ)..1, F s
      ≤ (3 / Real.pi ^ 2) * ((2 / (nS : ℝ)) * ((pureSubcellSupAlpha grid gridT M B q nS a b : ℝ) / (qScale : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hIntTotal (by positivity)
    _ = (3 / Real.pi ^ 2) * (2 / (nS : ℝ)) * ((pureSubcellSupAlpha grid gridT M B q nS a b : ℝ) / (qScale : ℝ) ^ 2) := by ring
    _ < 1 := quadrature_strict_lt_one_real (pureSubcellSupAlpha grid gridT M B q nS a b) nS hnS hCheck

/-- **Dyadic Quadtree Inductive Real Soundness Theorem**:
    if `pureCheckQuadCert grid gridT M B q a b cert = true`, then EVERY real point `(x, y)`
    in the closed dyadic box `[a/(qM), (a+1)/(qM)] × [b/(qM), (b+1)/(qM)]` satisfies
    `alphaRho (gridDensity M B grid) x y < 1`! -/
theorem alphaRho_gridDensity_lt_one_of_pureQuadCert
    {M B : ℕ} (hM : 0 < M) (hB : 0 < B) (grid gridT : Array ℕ) (hT : IsTranspose M grid gridT) :
    ∀ (cert : QuadCert) (q a b : ℕ), 0 < q →
      pureCheckQuadCert grid gridT M B q a b cert = true →
      ∀ {x y : ℝ}, InRealDyadicBox M q a b x y →
        alphaRho (gridDensity M B grid) x y < 1
  | .leaf nS, q, a, b, hq, hOk, _, _, hBox => by
    simp only [pureCheckQuadCert, Bool.and_eq_true, decide_eq_true_eq] at hOk
    exact alphaRho_gridDensity_lt_one_of_leaf hM hB hq hOk.1.1 hOk.1.2 grid gridT hT hOk.2 hBox
  | .split c00 c01 c10 c11, q, a, b, hq, hOk, x, y, hBox => by
    simp only [pureCheckQuadCert, Bool.and_eq_true] at hOk
    rcases hOk with ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩
    have h2q : 0 < 2 * q := by omega
    rcases inRealDyadicBox_split hM hq hBox with h | h | h | h
    · exact alphaRho_gridDensity_lt_one_of_pureQuadCert hM hB grid gridT hT c00 (2 * q) (2 * a) (2 * b) h2q h00 h
    · exact alphaRho_gridDensity_lt_one_of_pureQuadCert hM hB grid gridT hT c01 (2 * q) (2 * a) (2 * b + 1) h2q h01 h
    · exact alphaRho_gridDensity_lt_one_of_pureQuadCert hM hB grid gridT hT c10 (2 * q) (2 * a + 1) (2 * b) h2q h10 h
    · exact alphaRho_gridDensity_lt_one_of_pureQuadCert hM hB grid gridT hT c11 (2 * q) (2 * a + 1) (2 * b + 1) h2q h11 h

/-- Scaled margin amplification directly for `pureCheckQuadCert` (`c = 1999 / 2000`). -/
theorem alphaRho_scaled_gridDensity_lt_one_sub_certEps0
    {M B q a b : ℕ} (hM : 0 < M) (hB : 0 < B) (hq : 0 < q)
    (grid gridT : Array ℕ) (hT : IsTranspose M grid gridT) (cert : QuadCert)
    (hOk : pureCheckQuadCert grid gridT M B q a b cert = true)
    {x y : ℝ} (hBox : InRealDyadicBox M q a b x y) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * gridDensity M B grid p) x y < 1 - certEps0 :=
  alphaRho_scaled_lt_one_sub_certEps0
    (alphaRho_gridDensity_lt_one_of_pureQuadCert hM hB grid gridT hT cert q a b hq hOk hBox)


end NoThreeInLine.Continuum
