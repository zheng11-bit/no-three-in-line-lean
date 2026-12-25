import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloOscAndRS

/-!
# Concrete `I_glo` Box/Far-Point Pair Bounds & Complete `rho_clean_err` Discharge (`ConcreteGloOsc2AndRS`)

Proves the elementary `min(L/k, n/t)²` and `1/R_min` Band-3 collinear-pair bounds and completely
discharges the `rho_clean_err` term of `egloBand3_signed_drift_decomp_clean` with **ZERO `sorry`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. `sum_min_div_sq_le`: `∑_{k, t = 1}^K min(L/k, n/t)² ≤ 2 n L (1 + ln n)`;
2. `band3CollinearPairs_box_univ_le`: for ANY `L × L` box `R ⊆ [0, n)²` and ANY `v`,
   `band3CollinearPairs RB2 v R Finset.univ ≤ 8 n L (1 + ln n) + 4 (n / RB2)²`
   (simultaneously controls near-`v` disks `L = 4 r₀ n` AND boundary micro-cell slivers `L = n/m + 1`!);
3. `sum_band3CollinearPairs_singleton_eq`: exact symmetry
   `∑ v ∈ S, band3CollinearPairs RB2 v {w} T = band3CollinearPairs RB2 w S T`;
4. `band3CollinearPairs_far_box_univ_le`: for ANY `L × L` box `R` at `ℓ∞`-distance `≥ R_min` from `w`,
   `band3CollinearPairs RB2 w R Finset.univ ≤ (2 n / R_min) * (L² (1 + ln n) + 2 L (n/RB2) + (n/RB2)²)`;
5. `eglo_rho_clean_err_le`: complete discharge of `rho_clean_err` via coordinate-1 exact cancellation
   + interior/boundary micro-cell split + `egloEClock_rpow_sum_le`, gaining a full `O(1 / ln n)`
   factor over the `0.5 c₀ (ln n / n)` negative drift!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Elementary `min(L/k, n/t)²` and `1 / R_min` Collinear-Pair Bounds -/

private lemma exists_int_param_det2 {e p : ℤ × ℤ} (he : IsPrimitiveVec e)
    (hp : det2 e p = 0) : ∃ t : ℤ, p = (t * e.1, t * e.2) := by
  refine ⟨Int.gcdA e.1 e.2 * p.1 + Int.gcdB e.1 e.2 * p.2, ?_⟩
  have hb := Int.gcd_eq_gcd_ab e.1 e.2
  change (Int.gcd e.1 e.2) = 1 at he
  rw [he] at hb; norm_num at hb
  unfold det2 at hp
  refine Prod.ext ?_ ?_
  · linear_combination p.1 * hb - Int.gcdB e.1 e.2 * hp
  · linear_combination p.2 * hb + Int.gcdA e.1 e.2 * hp

/-- Sharp 10-line double harmonic bound `∑_{k, t = 1}^K min(L/k, n/t)² ≤ 2 n L (1 + ln n)`. -/
theorem sum_min_div_sq_le {K L n : ℕ} (hK : 1 ≤ K) (hKn : K ≤ n) (hL : 1 ≤ L) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 1 K, ∑ t ∈ Finset.Icc 1 K,
      min ((L : ℝ) / (k : ℝ)) ((n : ℝ) / (t : ℝ)) ^ 2) ≤
      2 * (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hLPos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hLogLe : Real.log (K : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast hK) (by exact_mod_cast hKn)
  have hH : (∑ i ∈ Finset.Icc 1 K, (1 : ℝ) / (i : ℝ)) ≤ 1 + Real.log (n : ℝ) :=
    le_trans (harmonic_sum_bounds hK).2 (by linarith)
  have hPt : ∀ k ∈ Finset.Icc 1 K, ∀ t ∈ Finset.Icc 1 K,
      min ((L : ℝ) / (k : ℝ)) ((n : ℝ) / (t : ℝ)) ^ 2 ≤
        (if t * L ≤ k * n then ((L : ℝ) / (k : ℝ)) ^ 2 else 0) +
        (if k * n ≤ t * L then ((n : ℝ) / (t : ℝ)) ^ 2 else 0) := by
    intro k hk t ht
    have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 0 < k)
    have htPos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp ht).1; omega : 0 < t)
    by_cases hCmp : t * L ≤ k * n
    · have hLeR : (L : ℝ) / (k : ℝ) ≤ (n : ℝ) / (t : ℝ) := by
        rw [div_le_div_iff₀ hkPos htPos]
        have hCast : ((t * L : ℕ) : ℝ) ≤ ((k * n : ℕ) : ℝ) := by exact_mod_cast hCmp
        push_cast at hCast; linarith
      rw [min_eq_left hLeR, if_pos hCmp]
      have hNN : 0 ≤ (if k * n ≤ t * L then ((n : ℝ) / (t : ℝ)) ^ 2 else 0) := by split_ifs <;> positivity
      linarith
    · have hGt : k * n < t * L := Nat.lt_of_not_ge hCmp
      have hLeR : (n : ℝ) / (t : ℝ) ≤ (L : ℝ) / (k : ℝ) := by
        rw [div_le_div_iff₀ htPos hkPos]
        have hCast : ((k * n : ℕ) : ℝ) ≤ ((t * L : ℕ) : ℝ) := by exact_mod_cast hGt.le
        push_cast at hCast; linarith
      rw [min_eq_right hLeR, if_neg hCmp, if_pos hGt.le, zero_add]
  calc ∑ k ∈ Finset.Icc 1 K, ∑ t ∈ Finset.Icc 1 K,
        min ((L : ℝ) / (k : ℝ)) ((n : ℝ) / (t : ℝ)) ^ 2
      ≤ ∑ k ∈ Finset.Icc 1 K, ∑ t ∈ Finset.Icc 1 K,
          ((if t * L ≤ k * n then ((L : ℝ) / (k : ℝ)) ^ 2 else 0) +
           (if k * n ≤ t * L then ((n : ℝ) / (t : ℝ)) ^ 2 else 0)) :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun t ht => hPt k hk t ht
    _ = (∑ k ∈ Finset.Icc 1 K, ∑ t ∈ Finset.Icc 1 K, if t * L ≤ k * n then ((L : ℝ) / (k : ℝ)) ^ 2 else 0) +
        (∑ t ∈ Finset.Icc 1 K, ∑ k ∈ Finset.Icc 1 K, if k * n ≤ t * L then ((n : ℝ) / (t : ℝ)) ^ 2 else 0) := by
        simp only [Finset.sum_add_distrib]
        congr 1; exact Finset.sum_comm
    _ ≤ (∑ k ∈ Finset.Icc 1 K, (n : ℝ) * (L : ℝ) * (1 / (k : ℝ))) +
        (∑ t ∈ Finset.Icc 1 K, (n : ℝ) * (L : ℝ) * (1 / (t : ℝ))) := by
        refine add_le_add (Finset.sum_le_sum fun k hk => ?_) (Finset.sum_le_sum fun t ht => ?_)
        · have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 0 < k)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hSub : (Finset.Icc 1 K).filter (fun t => t * L ≤ k * n) ⊆ Finset.Icc 1 (k * n / L) := by
            intro t ht; rcases Finset.mem_filter.mp ht with ⟨htI, htLe⟩
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp htI).1, (Nat.le_div_iff_mul_le hL).mpr htLe⟩
          have hCardLe : (((Finset.Icc 1 K).filter (fun t => t * L ≤ k * n)).card : ℝ) ≤
              (k : ℝ) * (n : ℝ) / (L : ℝ) := by
            have h1 : ((Finset.Icc 1 K).filter (fun t => t * L ≤ k * n)).card ≤ k * n / L := by
              have h2 := Finset.card_le_card hSub
              simpa only [Nat.card_Icc, Nat.add_sub_cancel] using h2
            have h1R : (((Finset.Icc 1 K).filter (fun t => t * L ≤ k * n)).card : ℝ) ≤ ((k * n / L : ℕ) : ℝ) := by
              exact_mod_cast h1
            have hDiv : ((k * n / L : ℕ) : ℝ) ≤ ((k * n : ℕ) : ℝ) / (L : ℝ) := Nat.cast_div_le
            push_cast at hDiv; exact le_trans h1R hDiv
          calc (((Finset.Icc 1 K).filter (fun t => t * L ≤ k * n)).card : ℝ) * ((L : ℝ) / (k : ℝ)) ^ 2
              ≤ ((k : ℝ) * (n : ℝ) / (L : ℝ)) * ((L : ℝ) / (k : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_right hCardLe (sq_nonneg _)
            _ = (n : ℝ) * (L : ℝ) * (1 / (k : ℝ)) := by field_simp [hkPos.ne', hLPos.ne']
        · have htPos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp ht).1; omega : 0 < t)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hSub : (Finset.Icc 1 K).filter (fun k => k * n ≤ t * L) ⊆ Finset.Icc 1 (t * L / n) := by
            intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkI, hkLe⟩
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hkI).1, (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr hkLe⟩
          have hCardLe : (((Finset.Icc 1 K).filter (fun k => k * n ≤ t * L)).card : ℝ) ≤
              (t : ℝ) * (L : ℝ) / (n : ℝ) := by
            have h1 : ((Finset.Icc 1 K).filter (fun k => k * n ≤ t * L)).card ≤ t * L / n := by
              have h2 := Finset.card_le_card hSub
              simpa only [Nat.card_Icc, Nat.add_sub_cancel] using h2
            have h1R : (((Finset.Icc 1 K).filter (fun k => k * n ≤ t * L)).card : ℝ) ≤ ((t * L / n : ℕ) : ℝ) := by
              exact_mod_cast h1
            have hDiv : ((t * L / n : ℕ) : ℝ) ≤ ((t * L : ℕ) : ℝ) / (n : ℝ) := Nat.cast_div_le
            push_cast at hDiv; exact le_trans h1R hDiv
          calc (((Finset.Icc 1 K).filter (fun k => k * n ≤ t * L)).card : ℝ) * ((n : ℝ) / (t : ℝ)) ^ 2
              ≤ ((t : ℝ) * (L : ℝ) / (n : ℝ)) * ((n : ℝ) / (t : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_right hCardLe (sq_nonneg _)
            _ = (n : ℝ) * (L : ℝ) * (1 / (t : ℝ)) := by field_simp [htPos.ne', hnPos.ne']
    _ = 2 * ((n : ℝ) * (L : ℝ) * ∑ i ∈ Finset.Icc 1 K, (1 : ℝ) / (i : ℝ)) := by
        simp_rw [← Finset.mul_sum]; ring
    _ ≤ 2 * (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) * (L : ℝ))
        linarith

/-- **EXACT SINGLE-POINT / BOX COLLINEAR PAIR BOUND (`band3CollinearPairs_box_univ_le`)**:
    For ANY `2 ≤ n`, `1 ≤ RB2`, `1 ≤ L`, ANY box `R = [x₀, x₀ + L) × [y₀, y₀ + L) ⊆ Fin n × Fin n`,
    and ANY point `v : Fin n × Fin n`:
    ```
      band3CollinearPairs RB2 v R Finset.univ ≤ 8 * n * L * (1 + ln n) + 4 * (n / RB2)²
    ```
    Simultaneously discharges BOTH the near-`v` disk bound (`L = 4 r₀ n`) AND the boundary micro-cell
    sliver bound (`L = n / m + 1`)! -/
theorem band3CollinearPairs_box_univ_le {n RB2 L : ℕ} (hn2 : 2 ≤ n) (hRB2 : 1 ≤ RB2) (hL : 1 ≤ L)
    (x₀ y₀ : ℕ) (v : Fin n × Fin n) :
    let R : Finset (Fin n × Fin n) := Finset.univ.filter fun p =>
      x₀ ≤ p.1.1 ∧ p.1.1 < x₀ + L ∧ y₀ ≤ p.2.1 ∧ p.2.1 < y₀ + L
    (band3CollinearPairs RB2 v R Finset.univ : ℝ) ≤
      8 * (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 := by
  intro R
  set Kmax : ℕ := n / RB2
  let domK1 : Finset ℤ := Finset.Icc 1 (Kmax : ℤ)
  let domK2 : Finset ℤ := (Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ)).filter (· ≠ 0)
  let U : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  let Ix : ℤ → ℤ → Finset ℤ := fun k₁ k₂ =>
    U.filter fun x =>
      (x₀ : ℤ) - (v.1.1 : ℤ) ≤ k₁ * x ∧ k₁ * x < (x₀ : ℤ) - (v.1.1 : ℤ) + (L : ℤ) ∧
      -(v.1.1 : ℤ) ≤ k₂ * x ∧ k₂ * x < -(v.1.1 : ℤ) + (n : ℤ)
  let Iy : ℤ → ℤ → Finset ℤ := fun k₁ k₂ =>
    U.filter fun y =>
      (y₀ : ℤ) - (v.2.1 : ℤ) ≤ k₁ * y ∧ k₁ * y < (y₀ : ℤ) - (v.2.1 : ℤ) + (L : ℤ) ∧
      -(v.2.1 : ℤ) ≤ k₂ * y ∧ k₂ * y < -(v.2.1 : ℤ) + (n : ℤ)
  let target : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    (domK1 ×ˢ domK2).biUnion fun ks => (Ix ks.1 ks.2 ×ˢ Iy ks.1 ks.2).image fun e => (ks, e)
  -- Injection from `band3CollinearPairs RB2 v R Finset.univ` into `target`!
  have hCardInj : band3CollinearPairs RB2 v R Finset.univ ≤ target.card := by
    unfold band3CollinearPairs
    refine Finset.card_le_card_of_injOn
      (fun wz =>
        let d₁ : ℤ × ℤ := ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ))
        let d₂ : ℤ × ℤ := ((wz.2.1.1 : ℤ) - (v.1.1 : ℤ), (wz.2.2.1 : ℤ) - (v.2.1 : ℤ))
        let e : ℤ × ℤ := primVec d₁
        let k₁ : ℤ := (gcdVec d₁ : ℤ)
        let k₂ : ℤ := if e.1 ≠ 0 then d₂.1 / e.1 else d₂.2 / e.2
        ((k₁, k₂), e)) ?_ ?_
    · intro wz hwz
      rcases Finset.mem_filter.mp hwz with ⟨hProd, hvw, hvz, hwzNe, hCol, hR⟩
      rcases Finset.mem_product.mp hProd with ⟨hwR, _⟩
      have hwBox := (Finset.mem_filter.mp hwR).2
      let d₁ : ℤ × ℤ := ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ))
      let d₂ : ℤ × ℤ := ((wz.2.1.1 : ℤ) - (v.1.1 : ℤ), (wz.2.2.1 : ℤ) - (v.2.1 : ℤ))
      have hd1Ne : d₁ ≠ (0, 0) := fun h0 => hvw (Prod.ext
        (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [d₁] at this; omega))
        (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [d₁] at this; omega)))
      have hd2Ne : d₂ ≠ (0, 0) := fun h0 => hvz (Prod.ext
        (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [d₂] at this; omega))
        (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [d₂] at this; omega)))
      have hPrim : IsPrimitiveVec (primVec d₁) := isPrimitiveVec_primVec hd1Ne
      have hMul1 := mul_primVec_eq d₁
      have hg1Pos : 0 < gcdVec d₁ := gcdVec_pos_of_ne_zero hd1Ne
      have hDet0 : det2 (primVec d₁) d₂ = 0 := by
        have hC := (collinear_iff_det2_eq_zero _ _ _).mp hCol
        change det2 d₁ d₂ = 0 at hC; rw [← hMul1, det2_smul_left] at hC
        exact (mul_eq_zero.mp hC).resolve_left (by exact_mod_cast hg1Pos.ne')
      obtain ⟨t, ht⟩ := exists_int_param_det2 hPrim hDet0
      have htEq : t = (if (primVec d₁).1 ≠ 0 then d₂.1 / (primVec d₁).1 else d₂.2 / (primVec d₁).2) := by
        have ht1 := congrArg Prod.fst ht; have ht2 := congrArg Prod.snd ht
        by_cases h1 : (primVec d₁).1 ≠ 0
        · rw [if_pos h1, ht1, Int.mul_ediv_cancel _ h1]
        · push Not at h1
          have h2 : (primVec d₁).2 ≠ 0 := fun h20 => hd1Ne (by rw [← hMul1, h1, h20]; simp)
          rw [if_neg (by simp [h1]), ht2, Int.mul_ediv_cancel _ h2]
      have htNe0 : t ≠ 0 := fun h0 => hd2Ne (by rw [ht, h0]; simp)
      have hRinf1 : rInfVec d₁ < n := by
        unfold rInfVec; dsimp only [d₁]; have := wz.1.1.2; have := wz.1.2.2; have := v.1.2; have := v.2.2; omega
      have hRinf2 : rInfVec d₂ < n := by
        unfold rInfVec; dsimp only [d₂]; have := wz.2.1.2; have := wz.2.2.2; have := v.1.2; have := v.2.2; omega
      have hK1Le : gcdVec d₁ ≤ Kmax := by
        rw [Nat.le_div_iff_mul_le hRB2]
        have hMulR : rInfVec d₁ = gcdVec d₁ * rInfVec (primVec d₁) := by
          conv_lhs => rw [← hMul1]
          unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
        nlinarith
      have hK2Le : t.natAbs ≤ Kmax := by
        rw [Nat.le_div_iff_mul_le hRB2]
        have hMulR : rInfVec d₂ = t.natAbs * rInfVec (primVec d₁) := by
          rw [ht]; unfold rInfVec; simp only [Int.natAbs_mul, Nat.mul_max_mul_left]
        nlinarith
      have hRinfE : rInfVec (primVec d₁) ≤ n := by
        have hMulR : rInfVec d₁ = gcdVec d₁ * rInfVec (primVec d₁) := by
          conv_lhs => rw [← hMul1]
          unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
        nlinarith
      have hE1U : (primVec d₁).1 ∈ U := by unfold rInfVec at hRinfE; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hE2U : (primVec d₁).2 ∈ U := by unfold rInfVec at hRinfE; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hW1 := congrArg Prod.fst hMul1; have hW2 := congrArg Prod.snd hMul1
      have hZ1 := congrArg Prod.fst ht; have hZ2 := congrArg Prod.snd ht
      dsimp only [d₁] at hW1 hW2; dsimp only [d₂] at hZ1 hZ2
      have hxMem : (primVec d₁).1 ∈ Ix (gcdVec d₁ : ℤ) t := by
        refine Finset.mem_filter.mpr ⟨hE1U, ?_, ?_, ?_, ?_⟩
        · have : (x₀ : ℤ) ≤ (wz.1.1.1 : ℤ) := by exact_mod_cast hwBox.1
          linarith
        · have : (wz.1.1.1 : ℤ) < (x₀ : ℤ) + (L : ℤ) := by exact_mod_cast hwBox.2.1
          linarith
        · have : (0 : ℤ) ≤ (wz.2.1.1 : ℤ) := by omega
          linarith
        · have : (wz.2.1.1 : ℤ) < (n : ℤ) := by exact_mod_cast wz.2.1.2
          linarith
      have hyMem : (primVec d₁).2 ∈ Iy (gcdVec d₁ : ℤ) t := by
        refine Finset.mem_filter.mpr ⟨hE2U, ?_, ?_, ?_, ?_⟩
        · have : (y₀ : ℤ) ≤ (wz.1.2.1 : ℤ) := by exact_mod_cast hwBox.2.2.1
          linarith
        · have : (wz.1.2.1 : ℤ) < (y₀ : ℤ) + (L : ℤ) := by exact_mod_cast hwBox.2.2.2
          linarith
        · have : (0 : ℤ) ≤ (wz.2.2.1 : ℤ) := by omega
          linarith
        · have : (wz.2.2.1 : ℤ) < (n : ℤ) := by exact_mod_cast wz.2.2.2
          linarith
      change _ ∈ target
      dsimp only [target]
      rw [Finset.mem_biUnion]
      refine ⟨((gcdVec d₁ : ℤ), t), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, htNe0⟩⟩,
        Finset.mem_image.mpr ⟨primVec d₁, Finset.mem_product.mpr ⟨hxMem, hyMem⟩, ?_⟩⟩
      exact Prod.ext (Prod.ext rfl htEq) rfl
    · intro wz₁ hwz₁ wz₂ hwz₂ hEq
      let d₁a : ℤ × ℤ := ((wz₁.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz₁.1.2.1 : ℤ) - (v.2.1 : ℤ))
      let d₁b : ℤ × ℤ := ((wz₂.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz₂.1.2.1 : ℤ) - (v.2.1 : ℤ))
      let d₂a : ℤ × ℤ := ((wz₁.2.1.1 : ℤ) - (v.1.1 : ℤ), (wz₁.2.2.1 : ℤ) - (v.2.1 : ℤ))
      let d₂b : ℤ × ℤ := ((wz₂.2.1.1 : ℤ) - (v.1.1 : ℤ), (wz₂.2.2.1 : ℤ) - (v.2.1 : ℤ))
      have h1 : (gcdVec d₁a : ℤ) = (gcdVec d₁b : ℤ) := congrArg (fun x => x.1.1) hEq
      have h2 : (if (primVec d₁a).1 ≠ 0 then d₂a.1 / (primVec d₁a).1 else d₂a.2 / (primVec d₁a).2) =
          (if (primVec d₁b).1 ≠ 0 then d₂b.1 / (primVec d₁b).1 else d₂b.2 / (primVec d₁b).2) :=
        congrArg (fun x => x.1.2) hEq
      have h3 : primVec d₁a = primVec d₁b := congrArg Prod.snd hEq
      have hdEq1 : d₁a = d₁b := by rw [← mul_primVec_eq d₁a, ← mul_primVec_eq d₁b, h1, h3]
      have hw1Eq : wz₁.1 = wz₂.1 := Prod.ext
        (Fin.ext (by have := congrArg Prod.fst hdEq1; dsimp only [d₁a, d₁b] at this; omega))
        (Fin.ext (by have := congrArg Prod.snd hdEq1; dsimp only [d₁a, d₁b] at this; omega))
      rcases Finset.mem_filter.mp hwz₁ with ⟨_, hvw₁, _, _, hCol₁, _⟩
      rcases Finset.mem_filter.mp hwz₂ with ⟨_, _, _, _, hCol₂, _⟩
      have hd1aNe : d₁a ≠ (0, 0) := fun h0 => hvw₁ (Prod.ext
        (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [d₁a] at this; omega))
        (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [d₁a] at this; omega)))
      have hPa : IsPrimitiveVec (primVec d₁a) := isPrimitiveVec_primVec hd1aNe
      have hPb : IsPrimitiveVec (primVec d₁b) := by rw [← h3]; exact hPa
      have hDetA : det2 (primVec d₁a) d₂a = 0 := by
        have hC := (collinear_iff_det2_eq_zero _ _ _).mp hCol₁
        change det2 d₁a d₂a = 0 at hC; rw [← mul_primVec_eq d₁a, det2_smul_left] at hC
        exact (mul_eq_zero.mp hC).resolve_left (by exact_mod_cast (gcdVec_pos_of_ne_zero hd1aNe).ne')
      have hDetB : det2 (primVec d₁b) d₂b = 0 := by
        have hC := (collinear_iff_det2_eq_zero _ _ _).mp hCol₂
        change det2 d₁b d₂b = 0 at hC; rw [← mul_primVec_eq d₁b, det2_smul_left] at hC
        exact (mul_eq_zero.mp hC).resolve_left (by rw [← hdEq1]; exact_mod_cast (gcdVec_pos_of_ne_zero hd1aNe).ne')
      obtain ⟨ta, hta⟩ := exists_int_param_det2 hPa hDetA
      obtain ⟨tb, htb⟩ := exists_int_param_det2 hPb hDetB
      have htaEq : ta = (if (primVec d₁a).1 ≠ 0 then d₂a.1 / (primVec d₁a).1 else d₂a.2 / (primVec d₁a).2) := by
        have hx := congrArg Prod.fst hta; have hy := congrArg Prod.snd hta
        by_cases h0 : (primVec d₁a).1 ≠ 0
        · rw [if_pos h0, hx, Int.mul_ediv_cancel _ h0]
        · push Not at h0
          have h02 : (primVec d₁a).2 ≠ 0 := fun hy0 => hd1aNe (by rw [← mul_primVec_eq d₁a, h0, hy0]; simp)
          rw [if_neg (by simp [h0]), hy, Int.mul_ediv_cancel _ h02]
      have htbEq : tb = (if (primVec d₁b).1 ≠ 0 then d₂b.1 / (primVec d₁b).1 else d₂b.2 / (primVec d₁b).2) := by
        have hx := congrArg Prod.fst htb; have hy := congrArg Prod.snd htb
        by_cases h0 : (primVec d₁b).1 ≠ 0
        · rw [if_pos h0, hx, Int.mul_ediv_cancel _ h0]
        · push Not at h0
          have h02 : (primVec d₁b).2 ≠ 0 := fun hy0 => hd1aNe (by rw [hdEq1, ← mul_primVec_eq d₁b, h0, hy0]; simp)
          rw [if_neg (by simp [h0]), hy, Int.mul_ediv_cancel _ h02]
      have hdEq2 : d₂a = d₂b := by rw [hta, htb, htaEq, htbEq, h2, h3]
      have hw2Eq : wz₁.2 = wz₂.2 := Prod.ext
        (Fin.ext (by have := congrArg Prod.fst hdEq2; dsimp only [d₂a, d₂b] at this; omega))
        (Fin.ext (by have := congrArg Prod.snd hdEq2; dsimp only [d₂a, d₂b] at this; omega))
      exact Prod.ext hw1Eq hw2Eq
  -- Bound `target.card ≤ ∑ k₁ ∈ domK1, ∑ k₂ ∈ domK2, (Ix k₁ k₂).card * (Iy k₁ k₂).card`!
  have hTargetLe : target.card ≤ ∑ k₁ ∈ domK1, ∑ k₂ ∈ domK2, (Ix k₁ k₂).card * (Iy k₁ k₂).card := by
    calc target.card
        ≤ ∑ ks ∈ domK1 ×ˢ domK2, ((Ix ks.1 ks.2 ×ˢ Iy ks.1 ks.2).image fun e => (ks, e)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ ks ∈ domK1 ×ˢ domK2, (Ix ks.1 ks.2 ×ˢ Iy ks.1 ks.2).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = ∑ k₁ ∈ domK1, ∑ k₂ ∈ domK2, (Ix k₁ k₂).card * (Iy k₁ k₂).card := by
          rw [Finset.sum_product]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.card_product _ _
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  by_cases hK0 : Kmax = 0
  · have hEmp : domK1 = ∅ := by dsimp only [domK1]; rw [hK0]; decide
    have hZ : band3CollinearPairs RB2 v R Finset.univ = 0 := by
      have h1 := le_trans hCardInj hTargetLe
      rw [hEmp, Finset.sum_empty] at h1; omega
    rw [hZ, Nat.cast_zero]; positivity
  · have hKPos : 1 ≤ Kmax := Nat.pos_of_ne_zero hK0
    have hPerK : ∀ k₁ ∈ domK1, ∀ k₂ ∈ domK2,
        ((Ix k₁ k₂).card : ℝ) * ((Iy k₁ k₂).card : ℝ) ≤
          2 * min ((L : ℝ) / (k₁.natAbs : ℝ)) ((n : ℝ) / (k₂.natAbs : ℝ)) ^ 2 + 2 := by
      intro k₁ hk1 k₂ hk2
      have hk1Ne : k₁ ≠ 0 := by have := (Finset.mem_Icc.mp hk1).1; omega
      have hk2Ne : k₂ ≠ 0 := (Finset.mem_filter.mp hk2).2
      have hIx1 : (Ix k₁ k₂).card ≤ L / k₁.natAbs + 1 :=
        le_trans (Finset.card_le_card fun x hx => by
          have h := Finset.mem_filter.mp hx; exact Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2.1⟩)
          (card_filter_mul_Ico_le U hk1Ne ((x₀ : ℤ) - (v.1.1 : ℤ)) L)
      have hIx2 : (Ix k₁ k₂).card ≤ n / k₂.natAbs + 1 :=
        le_trans (Finset.card_le_card fun x hx => by
          have h := Finset.mem_filter.mp hx; exact Finset.mem_filter.mpr ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩)
          (card_filter_mul_Ico_le U hk2Ne (-(v.1.1 : ℤ)) n)
      have hIy1 : (Iy k₁ k₂).card ≤ L / k₁.natAbs + 1 :=
        le_trans (Finset.card_le_card fun y hy => by
          have h := Finset.mem_filter.mp hy; exact Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2.1⟩)
          (card_filter_mul_Ico_le U hk1Ne ((y₀ : ℤ) - (v.2.1 : ℤ)) L)
      have hIy2 : (Iy k₁ k₂).card ≤ n / k₂.natAbs + 1 :=
        le_trans (Finset.card_le_card fun y hy => by
          have h := Finset.mem_filter.mp hy; exact Finset.mem_filter.mpr ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩)
          (card_filter_mul_Ico_le U hk2Ne (-(v.2.1 : ℤ)) n)
      have hD1 : ((L / k₁.natAbs : ℕ) : ℝ) ≤ (L : ℝ) / (k₁.natAbs : ℝ) := Nat.cast_div_le
      have hD2 : ((n / k₂.natAbs : ℕ) : ℝ) ≤ (n : ℝ) / (k₂.natAbs : ℝ) := Nat.cast_div_le
      have hIxR : ((Ix k₁ k₂).card : ℝ) ≤ min ((L : ℝ) / (k₁.natAbs : ℝ)) ((n : ℝ) / (k₂.natAbs : ℝ)) + 1 := by
        rw [← min_add_add_right]
        exact le_min (by have : ((Ix k₁ k₂).card : ℝ) ≤ ((L / k₁.natAbs : ℕ) : ℝ) + 1 := by exact_mod_cast hIx1
                         linarith)
                     (by have : ((Ix k₁ k₂).card : ℝ) ≤ ((n / k₂.natAbs : ℕ) : ℝ) + 1 := by exact_mod_cast hIx2
                         linarith)
      have hIyR : ((Iy k₁ k₂).card : ℝ) ≤ min ((L : ℝ) / (k₁.natAbs : ℝ)) ((n : ℝ) / (k₂.natAbs : ℝ)) + 1 := by
        rw [← min_add_add_right]
        exact le_min (by have : ((Iy k₁ k₂).card : ℝ) ≤ ((L / k₁.natAbs : ℕ) : ℝ) + 1 := by exact_mod_cast hIy1
                         linarith)
                     (by have : ((Iy k₁ k₂).card : ℝ) ≤ ((n / k₂.natAbs : ℕ) : ℝ) + 1 := by exact_mod_cast hIy2
                         linarith)
      have hProd : ((Ix k₁ k₂).card : ℝ) * ((Iy k₁ k₂).card : ℝ) ≤
          (min ((L : ℝ) / (k₁.natAbs : ℝ)) ((n : ℝ) / (k₂.natAbs : ℝ)) + 1) ^ 2 := by
        rw [sq]; exact mul_le_mul hIxR hIyR (Nat.cast_nonneg _) (by positivity)
      nlinarith [sq_nonneg (min ((L : ℝ) / (k₁.natAbs : ℝ)) ((n : ℝ) / (k₂.natAbs : ℝ)) - 1)]
    have hDomK1Sum : ∀ g : ℕ → ℝ, (∑ k₁ ∈ domK1, g k₁.natAbs) = ∑ i ∈ Finset.Icc 1 Kmax, g i := fun g => by
      symm; refine Finset.sum_bij (fun (i : ℕ) _ => (i : ℤ)) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (Finset.mem_Icc.mp hi).1, by exact_mod_cast (Finset.mem_Icc.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact_mod_cast h
      · intro k hk; refine ⟨k.toNat, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩ <;>
          have := (Finset.mem_Icc.mp hk).1 <;> have := (Finset.mem_Icc.mp hk).2 <;> omega
      · intro i _; simp
    have hDomK2Sum : ∀ g : ℕ → ℝ, (∑ k₂ ∈ domK2, g k₂.natAbs) = 2 * ∑ j ∈ Finset.Icc 1 Kmax, g j := fun g => by
      have hSplit : domK2 = Finset.Icc (1 : ℤ) (Kmax : ℤ) ∪ Finset.Icc (-(Kmax : ℤ)) (-1) := by
        ext k; simp only [domK2, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]; omega
      have hDisj : Disjoint (Finset.Icc (1 : ℤ) (Kmax : ℤ)) (Finset.Icc (-(Kmax : ℤ)) (-1)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).2; omega
      rw [hSplit, Finset.sum_union hDisj, hDomK1Sum g]
      have hNeg : (∑ k₂ ∈ Finset.Icc (-(Kmax : ℤ)) (-1), g k₂.natAbs) = ∑ j ∈ Finset.Icc 1 Kmax, g j := by
        symm; refine Finset.sum_bij (fun (j : ℕ) _ => -(j : ℤ)) ?_ ?_ ?_ ?_
        · intro j hj; have := (Finset.mem_Icc.mp hj).1; have := (Finset.mem_Icc.mp hj).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j₁ _ j₂ _ h; omega
        · intro k hk; have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2
          refine ⟨(-k).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _; simp
      rw [hNeg]; ring
    have hMain : (band3CollinearPairs RB2 v R Finset.univ : ℝ) ≤
        ∑ k₁ ∈ domK1, ∑ k₂ ∈ domK2, (2 * min ((L : ℝ) / (k₁.natAbs : ℝ)) ((n : ℝ) / (k₂.natAbs : ℝ)) ^ 2 + 2) := by
      have hNatR : (band3CollinearPairs RB2 v R Finset.univ : ℝ) ≤
          ∑ k₁ ∈ domK1, ∑ k₂ ∈ domK2, ((Ix k₁ k₂).card : ℝ) * ((Iy k₁ k₂).card : ℝ) := by
        exact_mod_cast le_trans hCardInj hTargetLe
      exact le_trans hNatR (Finset.sum_le_sum fun k₁ hk1 => Finset.sum_le_sum fun k₂ hk2 => hPerK k₁ hk1 k₂ hk2)
    have hRe : (∑ k₁ ∈ domK1, ∑ k₂ ∈ domK2, (2 * min ((L : ℝ) / (k₁.natAbs : ℝ)) ((n : ℝ) / (k₂.natAbs : ℝ)) ^ 2 + 2)) =
        4 * (∑ i ∈ Finset.Icc 1 Kmax, ∑ j ∈ Finset.Icc 1 Kmax, min ((L : ℝ) / (i : ℝ)) ((n : ℝ) / (j : ℝ)) ^ 2) +
        4 * (Kmax : ℝ) ^ 2 := by
      rw [Finset.sum_congr rfl fun k₁ _ => hDomK2Sum (fun j => 2 * min ((L : ℝ) / (k₁.natAbs : ℝ)) ((n : ℝ) / (j : ℝ)) ^ 2 + 2),
          ← Finset.mul_sum,
          hDomK1Sum (fun i => ∑ j ∈ Finset.Icc 1 Kmax, (2 * min ((L : ℝ) / (i : ℝ)) ((n : ℝ) / (j : ℝ)) ^ 2 + 2))]
      have hCardIcc : ((Finset.Icc 1 Kmax).card : ℝ) = (Kmax : ℝ) := by rw [Nat.card_Icc]; simp
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hCardIcc]
      ring
    have hSumMin := sum_min_div_sq_le hKPos (Nat.div_le_self n RB2) hL hn2
    have hKLeR : (Kmax : ℝ) ≤ (n : ℝ) / (RB2 : ℝ) := Nat.cast_div_le
    have hK2Le : (Kmax : ℝ) ^ 2 ≤ ((n : ℝ) / (RB2 : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) Kmax, div_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) RB2)]) hKLeR
    linarith [hMain, hRe, hSumMin, hK2Le]

/-- Exact vertex-swap identity `∑ v ∈ S, band3CollinearPairs RB2 v {w} T = band3CollinearPairs RB2 w S T`. -/
theorem sum_band3CollinearPairs_singleton_eq {n : ℕ} (RB2 : ℕ)
    (S T : Finset (Fin n × Fin n)) (w : Fin n × Fin n) :
    (∑ v ∈ S, band3CollinearPairs RB2 v {w} T) = band3CollinearPairs RB2 w S T := by
  have hRHS : (∑ v ∈ S, band3CollinearPairs RB2 v {w} T) =
      (S.biUnion fun v => (T.filter fun z =>
        v ≠ w ∧ v ≠ z ∧ w ≠ z ∧ Collinear (Process.toZ v) (Process.toZ w) (Process.toZ z) ∧
        RB2 < rInfVec (primVec ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)))).image fun z => (v, z)).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_image_of_injective _ (fun z₁ z₂ h => (Prod.mk.inj h).2)]
      unfold band3CollinearPairs
      refine Finset.card_bij (fun wz _ => wz.2) ?_ ?_ ?_
      · intro wz hwz
        rcases Finset.mem_filter.mp hwz with ⟨hProd, h1, h2, h3, h4, h5⟩
        rcases Finset.mem_product.mp hProd with ⟨hw1, hzT⟩
        rw [Finset.mem_singleton] at hw1; subst hw1
        exact Finset.mem_filter.mpr ⟨hzT, h1, h2, h3, h4, h5⟩
      · intro wz₁ hwz₁ wz₂ hwz₂ hEq
        have h1 : wz₁.1 = w := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hwz₁).1).1
        have h2 : wz₂.1 = w := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hwz₂).1).1
        exact Prod.ext (h1.trans h2.symm) hEq
      · intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzT, h1, h2, h3, h4, h5⟩
        exact ⟨(w, z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self w, hzT⟩, h1, h2, h3, h4, h5⟩, rfl⟩
    · intro v₁ _ v₂ _ hNe
      rw [Function.onFun, Finset.disjoint_left]
      intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      exact hNe (Prod.mk.inj hEq).1.symm
  rw [hRHS]; unfold band3CollinearPairs; congr 1; ext ⟨v, z⟩
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
  have hPrimNeg : ∀ (a b : Fin n × Fin n), a ≠ b →
      rInfVec (primVec ((a.1.1 : ℤ) - (b.1.1 : ℤ), (a.2.1 : ℤ) - (b.2.1 : ℤ))) =
      rInfVec (primVec ((b.1.1 : ℤ) - (a.1.1 : ℤ), (b.2.1 : ℤ) - (a.2.1 : ℤ))) := fun a b hab => by
    have h1 : ((a.1.1 : ℤ) - (b.1.1 : ℤ), (a.2.1 : ℤ) - (b.2.1 : ℤ)) ≠ (0, 0) := fun h0 => hab (Prod.ext
      (Fin.ext (by have := congrArg Prod.fst h0; dsimp only at this; omega))
      (Fin.ext (by have := congrArg Prod.snd h0; dsimp only at this; omega)))
    have h2 : ((b.1.1 : ℤ) - (a.1.1 : ℤ), (b.2.1 : ℤ) - (a.2.1 : ℤ)) ≠ (0, 0) := fun h0 => hab (Prod.ext
      (Fin.ext (by have := congrArg Prod.fst h0; dsimp only at this; omega))
      (Fin.ext (by have := congrArg Prod.snd h0; dsimp only at this; omega)))
    exact primVec_rInf_eq_of_det2_zero h1 h2 (by unfold det2; dsimp only; ring)
  constructor
  · rintro ⟨v', hv'S, z', ⟨hz'T, hv'w, hv'z', hwz', hCol, hR⟩, hEq1, hEq2⟩
    subst hEq1; subst hEq2
    exact ⟨⟨hv'S, hz'T⟩, hv'w.symm, hwz', hv'z', (collinear_symm_12 _ _ _).mp hCol,
      (hPrimNeg v' w hv'w) ▸ hR⟩
  · rintro ⟨⟨hvS, hzT⟩, hwv, hwz, hvz, hCol, hR⟩
    exact ⟨v, hvS, z, ⟨hzT, hwv.symm, hvz, hwz, (collinear_symm_12 _ _ _).mp hCol,
      (hPrimNeg v w hwv.symm) ▸ hR⟩, rfl, rfl⟩

/-- Elementary bound on off-center lattice points along a primitive direction `e` through `w`. -/
private lemma card_offcenter_primLine_le {n : ℕ} (w : Fin n × Fin n) (e : ℤ × ℤ)
    (he : IsPrimitiveVec e) (hr : 0 < rInfVec e) :
    (((Finset.univ : Finset (Fin n × Fin n)).filter fun z =>
      z ≠ w ∧ det2 e ((z.1.1 : ℤ) - (w.1.1 : ℤ), (z.2.1 : ℤ) - (w.2.1 : ℤ)) = 0).card : ℝ) ≤
      (2 * (n : ℝ)) / (rInfVec e : ℝ) := by
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun z =>
    z ≠ w ∧ det2 e ((z.1.1 : ℤ) - (w.1.1 : ℤ), (z.2.1 : ℤ) - (w.2.1 : ℤ)) = 0
  let U := Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hNat : S.card ≤ n / rInfVec e := by
    by_cases hCmp : e.2.natAbs ≤ e.1.natAbs
    · have heEq : e.1.natAbs = rInfVec e := by unfold rInfVec; exact (max_eq_left hCmp).symm
      have he1 : e.1 ≠ 0 := by intro h0; rw [h0] at heEq; simp at heEq; omega
      let T := U.filter fun t : ℤ => -(w.1.1 : ℤ) ≤ e.1 * t ∧ e.1 * t < -(w.1.1 : ℤ) + (n : ℤ)
      have h0Mem : (0 : ℤ) ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp, by have := w.1.2; omega⟩
      have hTLe : T.card ≤ n / rInfVec e + 1 := by
        have h := card_filter_mul_Ico_le U he1 (-(w.1.1 : ℤ)) n; rwa [heEq] at h
      have hInjS : S.card ≤ (T.erase 0).card := by
        refine Finset.card_le_card_of_injOn (fun z => ((z.1.1 : ℤ) - (w.1.1 : ℤ)) / e.1) ?_ ?_
        · intro z hz
          rcases Finset.mem_filter.mp hz with ⟨_, hzw, hDet⟩
          obtain ⟨t, ht⟩ := exists_int_param_det2 he hDet
          have ht1 : (z.1.1 : ℤ) - (w.1.1 : ℤ) = t * e.1 := congrArg Prod.fst ht
          have ht2 : (z.2.1 : ℤ) - (w.2.1 : ℤ) = t * e.2 := congrArg Prod.snd ht
          have ht0 : t ≠ 0 := fun h0 => hzw (Prod.ext (Fin.ext (by rw [h0, zero_mul] at ht1; omega))
            (Fin.ext (by rw [h0, zero_mul] at ht2; omega)))
          have hDiv : ((z.1.1 : ℤ) - (w.1.1 : ℤ)) / e.1 = t := by rw [ht1, Int.mul_ediv_cancel _ he1]
          have htAbs : t.natAbs ≤ n := by
            have h1 : t.natAbs * e.1.natAbs = ((z.1.1 : ℤ) - (w.1.1 : ℤ)).natAbs := by
              rw [← Int.natAbs_mul, ← ht1]
            have h2 : ((z.1.1 : ℤ) - (w.1.1 : ℤ)).natAbs < n := by have := z.1.2; have := w.1.2; omega
            have h3 : 1 ≤ e.1.natAbs := by omega
            nlinarith
          change ((z.1.1 : ℤ) - (w.1.1 : ℤ)) / e.1 ∈ T.erase 0
          rw [hDiv]
          refine Finset.mem_erase.mpr ⟨ht0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩⟩
          · have : (0 : ℤ) ≤ (z.1.1 : ℤ) := by omega
            linarith
          · have : (z.1.1 : ℤ) < (n : ℤ) := by exact_mod_cast z.1.2
            linarith
        · intro z₁ hz₁ z₂ hz₂ hEq
          obtain ⟨t₁, ht1⟩ := exists_int_param_det2 he (Finset.mem_filter.mp hz₁).2.2
          obtain ⟨t₂, ht2⟩ := exists_int_param_det2 he (Finset.mem_filter.mp hz₂).2.2
          have hx1 : (z₁.1.1 : ℤ) - (w.1.1 : ℤ) = t₁ * e.1 := congrArg Prod.fst ht1
          have hy1 : (z₁.2.1 : ℤ) - (w.2.1 : ℤ) = t₁ * e.2 := congrArg Prod.snd ht1
          have hx2 : (z₂.1.1 : ℤ) - (w.1.1 : ℤ) = t₂ * e.1 := congrArg Prod.fst ht2
          have hy2 : (z₂.2.1 : ℤ) - (w.2.1 : ℤ) = t₂ * e.2 := congrArg Prod.snd ht2
          have h1 : ((z₁.1.1 : ℤ) - (w.1.1 : ℤ)) / e.1 = t₁ := by rw [hx1, Int.mul_ediv_cancel _ he1]
          have h2 : ((z₂.1.1 : ℤ) - (w.1.1 : ℤ)) / e.1 = t₂ := by rw [hx2, Int.mul_ediv_cancel _ he1]
          have htEq : t₁ = t₂ := by dsimp only at hEq; linarith
          rw [htEq] at hx1 hy1
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hEr : (T.erase 0).card = T.card - 1 := Finset.card_erase_of_mem h0Mem
      have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨0, h0Mem⟩
      omega
    · have hLt : e.1.natAbs ≤ e.2.natAbs := by omega
      have heEq : e.2.natAbs = rInfVec e := by unfold rInfVec; exact (max_eq_right hLt).symm
      have he2 : e.2 ≠ 0 := by intro h0; rw [h0] at heEq; simp at heEq; omega
      let T := U.filter fun t : ℤ => -(w.2.1 : ℤ) ≤ e.2 * t ∧ e.2 * t < -(w.2.1 : ℤ) + (n : ℤ)
      have h0Mem : (0 : ℤ) ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp, by have := w.2.2; omega⟩
      have hTLe : T.card ≤ n / rInfVec e + 1 := by
        have h := card_filter_mul_Ico_le U he2 (-(w.2.1 : ℤ)) n; rwa [heEq] at h
      have hInjS : S.card ≤ (T.erase 0).card := by
        refine Finset.card_le_card_of_injOn (fun z => ((z.2.1 : ℤ) - (w.2.1 : ℤ)) / e.2) ?_ ?_
        · intro z hz
          rcases Finset.mem_filter.mp hz with ⟨_, hzw, hDet⟩
          obtain ⟨t, ht⟩ := exists_int_param_det2 he hDet
          have ht1 : (z.1.1 : ℤ) - (w.1.1 : ℤ) = t * e.1 := congrArg Prod.fst ht
          have ht2 : (z.2.1 : ℤ) - (w.2.1 : ℤ) = t * e.2 := congrArg Prod.snd ht
          have ht0 : t ≠ 0 := fun h0 => hzw (Prod.ext (Fin.ext (by rw [h0, zero_mul] at ht1; omega))
            (Fin.ext (by rw [h0, zero_mul] at ht2; omega)))
          have hDiv : ((z.2.1 : ℤ) - (w.2.1 : ℤ)) / e.2 = t := by rw [ht2, Int.mul_ediv_cancel _ he2]
          have htAbs : t.natAbs ≤ n := by
            have h1 : t.natAbs * e.2.natAbs = ((z.2.1 : ℤ) - (w.2.1 : ℤ)).natAbs := by
              rw [← Int.natAbs_mul, ← ht2]
            have h2 : ((z.2.1 : ℤ) - (w.2.1 : ℤ)).natAbs < n := by have := z.2.2; have := w.2.2; omega
            have h3 : 1 ≤ e.2.natAbs := by omega
            nlinarith
          change ((z.2.1 : ℤ) - (w.2.1 : ℤ)) / e.2 ∈ T.erase 0
          rw [hDiv]
          refine Finset.mem_erase.mpr ⟨ht0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩⟩
          · have : (0 : ℤ) ≤ (z.2.1 : ℤ) := by omega
            linarith
          · have : (z.2.1 : ℤ) < (n : ℤ) := by exact_mod_cast z.2.2
            linarith
        · intro z₁ hz₁ z₂ hz₂ hEq
          obtain ⟨t₁, ht1⟩ := exists_int_param_det2 he (Finset.mem_filter.mp hz₁).2.2
          obtain ⟨t₂, ht2⟩ := exists_int_param_det2 he (Finset.mem_filter.mp hz₂).2.2
          have hx1 : (z₁.1.1 : ℤ) - (w.1.1 : ℤ) = t₁ * e.1 := congrArg Prod.fst ht1
          have hy1 : (z₁.2.1 : ℤ) - (w.2.1 : ℤ) = t₁ * e.2 := congrArg Prod.snd ht1
          have hx2 : (z₂.1.1 : ℤ) - (w.1.1 : ℤ) = t₂ * e.1 := congrArg Prod.fst ht2
          have hy2 : (z₂.2.1 : ℤ) - (w.2.1 : ℤ) = t₂ * e.2 := congrArg Prod.snd ht2
          have h1 : ((z₁.2.1 : ℤ) - (w.2.1 : ℤ)) / e.2 = t₁ := by rw [hy1, Int.mul_ediv_cancel _ he2]
          have h2 : ((z₂.2.1 : ℤ) - (w.2.1 : ℤ)) / e.2 = t₂ := by rw [hy2, Int.mul_ediv_cancel _ he2]
          have htEq : t₁ = t₂ := by dsimp only at hEq; linarith
          rw [htEq] at hx1 hy1
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hEr : (T.erase 0).card = T.card - 1 := Finset.card_erase_of_mem h0Mem
      have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨0, h0Mem⟩
      omega
  have hR : (S.card : ℝ) ≤ (n : ℝ) / (rInfVec e : ℝ) :=
    le_trans (by exact_mod_cast hNat) Nat.cast_div_le
  have hNN : (0 : ℝ) ≤ (n : ℝ) / (rInfVec e : ℝ) := by positivity
  rw [mul_div_assoc]; linarith

/-- **FAR-BOX `1 / R_min` COLLINEAR PAIR BOUND (`band3CollinearPairs_far_box_univ_le`)**:
    For ANY `2 ≤ n`, `1 ≤ RB2`, `1 ≤ R_min`, ANY `L × L` box `R = [x₀, x₀ + L) × [y₀, y₀ + L)`
    whose every point `v ∈ R` satisfies `R_min ≤ rInfVec (v - w)`:
    ```
      band3CollinearPairs RB2 w R Finset.univ
        ≤ (2 * n / R_min) * (L² * (1 + ln n) + 2 * L * (n / RB2) + (n / RB2)²)
    ```
    Saves a full factor of `m` over the general box bound whenever `R_min ≫ L`! -/
theorem band3CollinearPairs_far_box_univ_le {n RB2 L R_min : ℕ} (hn2 : 2 ≤ n) (hRB2 : 1 ≤ RB2)
    (hRmin : 1 ≤ R_min) (x₀ y₀ : ℕ) (w : Fin n × Fin n)
    (hFar : ∀ v ∈ (Finset.univ.filter fun p : Fin n × Fin n =>
        x₀ ≤ p.1.1 ∧ p.1.1 < x₀ + L ∧ y₀ ≤ p.2.1 ∧ p.2.1 < y₀ + L),
      R_min ≤ rInfVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) :
    let R : Finset (Fin n × Fin n) := Finset.univ.filter fun p =>
      x₀ ≤ p.1.1 ∧ p.1.1 < x₀ + L ∧ y₀ ≤ p.2.1 ∧ p.2.1 < y₀ + L
    (band3CollinearPairs RB2 w R Finset.univ : ℝ) ≤
      (2 * (n : ℝ) / (R_min : ℝ)) *
        ((L : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) + 2 * (L : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2) := by
  intro R
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hRminPos : (0 : ℝ) < (R_min : ℝ) := Nat.cast_pos.mpr hRmin
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  set Kmax : ℕ := n / RB2
  -- Step 1: Fiber by `v ∈ R`: for each valid `v`, count `z` via `card_offcenter_primitive_line_le`!
  let Rgood := R.filter fun v => v ≠ w ∧ RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)))
  have hFiber : (band3CollinearPairs RB2 w R Finset.univ : ℝ) ≤
      ∑ v ∈ Rgood, (2 * (n : ℝ) / (R_min : ℝ)) *
        (gcdVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) : ℝ) := by
    have hNat : band3CollinearPairs RB2 w R Finset.univ ≤
        ∑ v ∈ Rgood, ((Finset.univ : Finset (Fin n × Fin n)).filter fun z =>
          z ≠ w ∧ det2 (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)))
            ((z.1.1 : ℤ) - (w.1.1 : ℤ), (z.2.1 : ℤ) - (w.2.1 : ℤ)) = 0).card := by
      unfold band3CollinearPairs
      have hSub : ((R ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter fun vz =>
            w ≠ vz.1 ∧ w ≠ vz.2 ∧ vz.1 ≠ vz.2 ∧ Collinear (Process.toZ w) (Process.toZ vz.1) (Process.toZ vz.2) ∧
            RB2 < rInfVec (primVec ((vz.1.1.1 : ℤ) - (w.1.1 : ℤ), (vz.1.2.1 : ℤ) - (w.2.1 : ℤ)))) ⊆
          Rgood.biUnion fun v => ((Finset.univ : Finset (Fin n × Fin n)).filter fun z =>
            z ≠ w ∧ det2 (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)))
              ((z.1.1 : ℤ) - (w.1.1 : ℤ), (z.2.1 : ℤ) - (w.2.1 : ℤ)) = 0).image fun z => (v, z) := by
        intro ⟨v, z⟩ hvz
        rcases Finset.mem_filter.mp hvz with ⟨hProd, hwv, hwz, _, hCol, hR⟩
        rcases Finset.mem_product.mp hProd with ⟨hvR, _⟩
        have hdNe : ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) ≠ (0, 0) := fun h0 => by
          apply hwv.symm; dsimp only
          exact Prod.ext
            (Fin.ext (by have := congrArg Prod.fst h0; dsimp only at this; omega))
            (Fin.ext (by have := congrArg Prod.snd h0; dsimp only at this; omega))
        have hDet0 : det2 (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)))
            ((z.1.1 : ℤ) - (w.1.1 : ℤ), (z.2.1 : ℤ) - (w.2.1 : ℤ)) = 0 := by
          have hC := (collinear_iff_det2_eq_zero _ _ _).mp hCol
          change det2 ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))
            ((z.1.1 : ℤ) - (w.1.1 : ℤ), (z.2.1 : ℤ) - (w.2.1 : ℤ)) = 0 at hC
          rw [← mul_primVec_eq ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)), det2_smul_left] at hC
          exact (mul_eq_zero.mp hC).resolve_left (by exact_mod_cast (gcdVec_pos_of_ne_zero hdNe).ne')
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hvR, hwv.symm, hR⟩,
          Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hwz.symm, hDet0⟩, rfl⟩⟩
      calc _ ≤ _ := Finset.card_le_card hSub
        _ ≤ ∑ v ∈ Rgood, _ := Finset.card_biUnion_le
        _ ≤ _ := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    have hNatR : (band3CollinearPairs RB2 w R Finset.univ : ℝ) ≤
        ∑ v ∈ Rgood, (((Finset.univ : Finset (Fin n × Fin n)).filter fun z =>
          z ≠ w ∧ det2 (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)))
            ((z.1.1 : ℤ) - (w.1.1 : ℤ), (z.2.1 : ℤ) - (w.2.1 : ℤ)) = 0).card : ℝ) := by
      exact_mod_cast hNat
    refine le_trans hNatR (Finset.sum_le_sum fun v hv => ?_)
    rcases Finset.mem_filter.mp hv with ⟨hvR, hvw, hR⟩
    let d : ℤ × ℤ := ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))
    have hdNe : d ≠ (0, 0) := fun h0 => hvw (Prod.ext
      (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [d] at this; omega))
      (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [d] at this; omega)))
    have hPrim : IsPrimitiveVec (primVec d) := isPrimitiveVec_primVec hdNe
    have hRpos : 0 < rInfVec (primVec d) := by change RB2 < rInfVec (primVec d) at hR; omega
    have hLine := card_offcenter_primLine_le w (primVec d) hPrim hRpos
    have hMulR : rInfVec d = gcdVec d * rInfVec (primVec d) := by
      conv_lhs => rw [← mul_primVec_eq d]
      unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
    have hFarV : (R_min : ℝ) ≤ (gcdVec d : ℝ) * (rInfVec (primVec d) : ℝ) := by
      have h1 : R_min ≤ rInfVec d := hFar v hvR
      rw [hMulR] at h1; exact_mod_cast h1
    have hInvLe : 1 / (rInfVec (primVec d) : ℝ) ≤ (gcdVec d : ℝ) / (R_min : ℝ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hRpos) hRminPos]; linarith
    calc _ ≤ (2 * (n : ℝ)) / (rInfVec (primVec d) : ℝ) := hLine
      _ = (2 * (n : ℝ)) * (1 / (rInfVec (primVec d) : ℝ)) := by ring
      _ ≤ (2 * (n : ℝ)) * ((gcdVec d : ℝ) / (R_min : ℝ)) := mul_le_mul_of_nonneg_left hInvLe (by positivity)
      _ = (2 * (n : ℝ) / (R_min : ℝ)) * (gcdVec d : ℝ) := by ring
  -- Step 2: Group `v ∈ Rgood` by `g = gcdVec (v - w) ∈ Icc 1 Kmax`!
  refine le_trans hFiber ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hK0 : Kmax = 0
  · have hEmp : Rgood = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
      rcases Finset.mem_filter.mp hv with ⟨_, hvw, hR⟩
      let d : ℤ × ℤ := ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))
      have hdNe : d ≠ (0, 0) := fun h0 => hvw (Prod.ext
        (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [d] at this; omega))
        (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [d] at this; omega)))
      have hgPos : 0 < gcdVec d := gcdVec_pos_of_ne_zero hdNe
      have hMulR : rInfVec d = gcdVec d * rInfVec (primVec d) := by
        conv_lhs => rw [← mul_primVec_eq d]
        unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
      have hRlt : rInfVec d < n := by unfold rInfVec; dsimp only [d]; have := v.1.2; have := v.2.2; have := w.1.2; have := w.2.2; omega
      have hLeK : gcdVec d ≤ Kmax := (Nat.le_div_iff_mul_le hRB2).mpr (by nlinarith)
      omega
    rw [hEmp, Finset.sum_empty]; positivity
  · have hKPos : 1 ≤ Kmax := Nat.pos_of_ne_zero hK0
    let gOf : Fin n × Fin n → ℕ := fun v => gcdVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))
    have hMaps : ∀ v ∈ Rgood, gOf v ∈ Finset.Icc 1 Kmax := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨_, hvw, hR⟩
      let d : ℤ × ℤ := ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))
      have hdNe : d ≠ (0, 0) := fun h0 => hvw (Prod.ext
        (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [d] at this; omega))
        (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [d] at this; omega)))
      have hgPos : 0 < gcdVec d := gcdVec_pos_of_ne_zero hdNe
      have hMulR : rInfVec d = gcdVec d * rInfVec (primVec d) := by
        conv_lhs => rw [← mul_primVec_eq d]
        unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
      have hRlt : rInfVec d < n := by unfold rInfVec; dsimp only [d]; have := v.1.2; have := v.2.2; have := w.1.2; have := w.2.2; omega
      exact Finset.mem_Icc.mpr ⟨hgPos, (Nat.le_div_iff_mul_le hRB2).mpr (by nlinarith)⟩
    have hFibSum : (∑ v ∈ Rgood, (gOf v : ℝ)) =
        ∑ g ∈ Finset.Icc 1 Kmax, ∑ v ∈ Rgood.filter (fun v => gOf v = g), (gOf v : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to hMaps (fun v => (gOf v : ℝ))).symm
    change (∑ v ∈ Rgood, (gOf v : ℝ)) ≤ _
    rw [hFibSum]
    have hEachG : ∀ g ∈ Finset.Icc 1 Kmax,
        (∑ v ∈ Rgood.filter (fun v => gOf v = g), (gOf v : ℝ)) ≤
          (g : ℝ) * ((L : ℝ) / (g : ℝ) + 1) ^ 2 := by
      intro g hg
      have hgPos : 0 < g := by have := (Finset.mem_Icc.mp hg).1; omega
      have hConst : (∑ v ∈ Rgood.filter (fun v => gOf v = g), (gOf v : ℝ)) =
          ((Rgood.filter (fun v => gOf v = g)).card : ℝ) * (g : ℝ) := by
        rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2], Finset.sum_const, nsmul_eq_mul]
      rw [hConst, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg g)
      -- Inject `v ∈ Rgood.filter (gOf v = g)` into `Qx × Qy` where `v.1 = w.1 + g*qx`, `v.2 = w.2 + g*qy`!
      let U := Finset.Icc (-(n : ℤ)) (n : ℤ)
      let Qx := U.filter fun q : ℤ => (x₀ : ℤ) - (w.1.1 : ℤ) ≤ (g : ℤ) * q ∧ (g : ℤ) * q < (x₀ : ℤ) - (w.1.1 : ℤ) + (L : ℤ)
      let Qy := U.filter fun q : ℤ => (y₀ : ℤ) - (w.2.1 : ℤ) ≤ (g : ℤ) * q ∧ (g : ℤ) * q < (y₀ : ℤ) - (w.2.1 : ℤ) + (L : ℤ)
      have hCardV : (Rgood.filter (fun v => gOf v = g)).card ≤ Qx.card * Qy.card := by
        rw [← Finset.card_product]
        refine Finset.card_le_card_of_injOn
          (fun v => (((v.1.1 : ℤ) - (w.1.1 : ℤ)) / (g : ℤ), ((v.2.1 : ℤ) - (w.2.1 : ℤ)) / (g : ℤ))) ?_ ?_
        · intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvG, hEqG⟩
          have hvR := (Finset.mem_filter.mp hvG).1
          have hvBox := (Finset.mem_filter.mp hvR).2
          have hMul := mul_primVec_eq ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))
          change ((gOf v : ℤ) * _, (gOf v : ℤ) * _) = _ at hMul
          rw [hEqG] at hMul
          have hd1 : (g : ℤ) * (((v.1.1 : ℤ) - (w.1.1 : ℤ)) / (g : ℤ)) = (v.1.1 : ℤ) - (w.1.1 : ℤ) := by
            have h1 : (g : ℤ) * (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))).1 = (v.1.1 : ℤ) - (w.1.1 : ℤ) :=
              congrArg Prod.fst hMul
            conv_lhs => rw [← h1]
            rw [Int.mul_ediv_cancel_left _ (by omega), h1]
          have hd2 : (g : ℤ) * (((v.2.1 : ℤ) - (w.2.1 : ℤ)) / (g : ℤ)) = (v.2.1 : ℤ) - (w.2.1 : ℤ) := by
            have h2 : (g : ℤ) * (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))).2 = (v.2.1 : ℤ) - (w.2.1 : ℤ) :=
              congrArg Prod.snd hMul
            conv_lhs => rw [← h2]
            rw [Int.mul_ediv_cancel_left _ (by omega), h2]
          have hq1U : ((v.1.1 : ℤ) - (w.1.1 : ℤ)) / (g : ℤ) ∈ U := by
            have h1 : -((n : ℤ)) ≤ ((v.1.1 : ℤ) - (w.1.1 : ℤ)) / (g : ℤ) := by
              have hle : -(n : ℤ) * (g : ℤ) ≤ (v.1.1 : ℤ) - (w.1.1 : ℤ) := by
                have := v.1.2; have := w.1.2; nlinarith
              have := Int.le_ediv_of_mul_le (by omega : (0 : ℤ) < (g : ℤ)) hle; linarith
            have h2 : ((v.1.1 : ℤ) - (w.1.1 : ℤ)) / (g : ℤ) ≤ (n : ℤ) := by
              have hle : (v.1.1 : ℤ) - (w.1.1 : ℤ) ≤ (n : ℤ) * (g : ℤ) := by
                have := v.1.2; have := w.1.2; nlinarith
              have := Int.ediv_le_of_le_mul (by omega : (0 : ℤ) < (g : ℤ)) hle; linarith
            exact Finset.mem_Icc.mpr ⟨h1, h2⟩
          have hq2U : ((v.2.1 : ℤ) - (w.2.1 : ℤ)) / (g : ℤ) ∈ U := by
            have h1 : -((n : ℤ)) ≤ ((v.2.1 : ℤ) - (w.2.1 : ℤ)) / (g : ℤ) := by
              have hle : -(n : ℤ) * (g : ℤ) ≤ (v.2.1 : ℤ) - (w.2.1 : ℤ) := by
                have := v.2.2; have := w.2.2; nlinarith
              have := Int.le_ediv_of_mul_le (by omega : (0 : ℤ) < (g : ℤ)) hle; linarith
            have h2 : ((v.2.1 : ℤ) - (w.2.1 : ℤ)) / (g : ℤ) ≤ (n : ℤ) := by
              have hle : (v.2.1 : ℤ) - (w.2.1 : ℤ) ≤ (n : ℤ) * (g : ℤ) := by
                have := v.2.2; have := w.2.2; nlinarith
              have := Int.ediv_le_of_le_mul (by omega : (0 : ℤ) < (g : ℤ)) hle; linarith
            exact Finset.mem_Icc.mpr ⟨h1, h2⟩
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hq1U, by rw [hd1]; omega, by rw [hd1]; omega⟩,
             Finset.mem_filter.mpr ⟨hq2U, by rw [hd2]; omega, by rw [hd2]; omega⟩⟩
        · intro v₁ hv₁ v₂ hv₂ hEq
          have hEqG1 := (Finset.mem_filter.mp hv₁).2; have hEqG2 := (Finset.mem_filter.mp hv₂).2
          have hM1 := mul_primVec_eq ((v₁.1.1 : ℤ) - (w.1.1 : ℤ), (v₁.2.1 : ℤ) - (w.2.1 : ℤ))
          have hM2 := mul_primVec_eq ((v₂.1.1 : ℤ) - (w.1.1 : ℤ), (v₂.2.1 : ℤ) - (w.2.1 : ℤ))
          change ((gOf v₁ : ℤ) * _, (gOf v₁ : ℤ) * _) = _ at hM1
          change ((gOf v₂ : ℤ) * _, (gOf v₂ : ℤ) * _) = _ at hM2
          rw [hEqG1] at hM1; rw [hEqG2] at hM2
          have h1a : (g : ℤ) * (((v₁.1.1 : ℤ) - (w.1.1 : ℤ)) / (g : ℤ)) = (v₁.1.1 : ℤ) - (w.1.1 : ℤ) := by
            have h : (g : ℤ) * (primVec ((v₁.1.1 : ℤ) - (w.1.1 : ℤ), (v₁.2.1 : ℤ) - (w.2.1 : ℤ))).1 = (v₁.1.1 : ℤ) - (w.1.1 : ℤ) :=
              congrArg Prod.fst hM1
            conv_lhs => rw [← h]
            rw [Int.mul_ediv_cancel_left _ (by omega), h]
          have h1b : (g : ℤ) * (((v₂.1.1 : ℤ) - (w.1.1 : ℤ)) / (g : ℤ)) = (v₂.1.1 : ℤ) - (w.1.1 : ℤ) := by
            have h : (g : ℤ) * (primVec ((v₂.1.1 : ℤ) - (w.1.1 : ℤ), (v₂.2.1 : ℤ) - (w.2.1 : ℤ))).1 = (v₂.1.1 : ℤ) - (w.1.1 : ℤ) :=
              congrArg Prod.fst hM2
            conv_lhs => rw [← h]
            rw [Int.mul_ediv_cancel_left _ (by omega), h]
          have h2a : (g : ℤ) * (((v₁.2.1 : ℤ) - (w.2.1 : ℤ)) / (g : ℤ)) = (v₁.2.1 : ℤ) - (w.2.1 : ℤ) := by
            have h : (g : ℤ) * (primVec ((v₁.1.1 : ℤ) - (w.1.1 : ℤ), (v₁.2.1 : ℤ) - (w.2.1 : ℤ))).2 = (v₁.2.1 : ℤ) - (w.2.1 : ℤ) :=
              congrArg Prod.snd hM1
            conv_lhs => rw [← h]
            rw [Int.mul_ediv_cancel_left _ (by omega), h]
          have h2b : (g : ℤ) * (((v₂.2.1 : ℤ) - (w.2.1 : ℤ)) / (g : ℤ)) = (v₂.2.1 : ℤ) - (w.2.1 : ℤ) := by
            have h : (g : ℤ) * (primVec ((v₂.1.1 : ℤ) - (w.1.1 : ℤ), (v₂.2.1 : ℤ) - (w.2.1 : ℤ))).2 = (v₂.2.1 : ℤ) - (w.2.1 : ℤ) :=
              congrArg Prod.snd hM2
            conv_lhs => rw [← h]
            rw [Int.mul_ediv_cancel_left _ (by omega), h]
          have hxEq := congrArg Prod.fst hEq; have hyEq := congrArg Prod.snd hEq
          dsimp only at hxEq hyEq
          rw [hxEq] at h1a; rw [hyEq] at h2a
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hQxLe : Qx.card ≤ L / g + 1 := by
        have h := card_filter_mul_Ico_le U (by omega : (g : ℤ) ≠ 0) ((x₀ : ℤ) - (w.1.1 : ℤ)) L
        rwa [Int.natAbs_natCast] at h
      have hQyLe : Qy.card ≤ L / g + 1 := by
        have h := card_filter_mul_Ico_le U (by omega : (g : ℤ) ≠ 0) ((y₀ : ℤ) - (w.2.1 : ℤ)) L
        rwa [Int.natAbs_natCast] at h
      have hDivLe : ((L / g : ℕ) : ℝ) ≤ (L : ℝ) / (g : ℝ) := Nat.cast_div_le
      have hQxR : (Qx.card : ℝ) ≤ (L : ℝ) / (g : ℝ) + 1 := by
        have : (Qx.card : ℝ) ≤ ((L / g : ℕ) : ℝ) + 1 := by exact_mod_cast hQxLe
        linarith
      have hQyR : (Qy.card : ℝ) ≤ (L : ℝ) / (g : ℝ) + 1 := by
        have : (Qy.card : ℝ) ≤ ((L / g : ℕ) : ℝ) + 1 := by exact_mod_cast hQyLe
        linarith
      have hProd : ((Rgood.filter (fun v => gOf v = g)).card : ℝ) ≤ (Qx.card : ℝ) * (Qy.card : ℝ) := by
        exact_mod_cast hCardV
      calc _ ≤ (Qx.card : ℝ) * (Qy.card : ℝ) := hProd
        _ ≤ ((L : ℝ) / (g : ℝ) + 1) ^ 2 := by rw [sq]; exact mul_le_mul hQxR hQyR (Nat.cast_nonneg _) (by positivity)
    have hH : (∑ g ∈ Finset.Icc 1 Kmax, (1 : ℝ) / (g : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
      have h1 := (harmonic_sum_bounds hKPos).2
      have h2 : Real.log (Kmax : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast hKPos) (by exact_mod_cast Nat.div_le_self n RB2)
      linarith
    have hSumG : (∑ g ∈ Finset.Icc 1 Kmax, (g : ℝ)) ≤ (Kmax : ℝ) ^ 2 := by
      calc ∑ g ∈ Finset.Icc 1 Kmax, (g : ℝ)
          ≤ ∑ _g ∈ Finset.Icc 1 Kmax, (Kmax : ℝ) :=
            Finset.sum_le_sum fun g hg => by exact_mod_cast (Finset.mem_Icc.mp hg).2
        _ = (Kmax : ℝ) ^ 2 := by rw [Finset.sum_const, Nat.card_Icc]; simp [sq]
    have hCardIcc : ((Finset.Icc 1 Kmax).card : ℝ) = (Kmax : ℝ) := by rw [Nat.card_Icc]; simp
    have hExpand : (∑ g ∈ Finset.Icc 1 Kmax, (g : ℝ) * ((L : ℝ) / (g : ℝ) + 1) ^ 2) =
        (L : ℝ) ^ 2 * (∑ g ∈ Finset.Icc 1 Kmax, (1 : ℝ) / (g : ℝ)) +
        2 * (L : ℝ) * (Kmax : ℝ) + ∑ g ∈ Finset.Icc 1 Kmax, (g : ℝ) := by
      have hPt : ∀ g ∈ Finset.Icc 1 Kmax,
          (g : ℝ) * ((L : ℝ) / (g : ℝ) + 1) ^ 2 = (L : ℝ) ^ 2 * (1 / (g : ℝ)) + 2 * (L : ℝ) + (g : ℝ) := by
        intro g hg
        have hgNe : (g : ℝ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Icc.mp hg).1; omega : g ≠ 0)
        field_simp [hgNe]; ring
      rw [Finset.sum_congr rfl hPt, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hCardIcc]; ring
    have hKLeR : (Kmax : ℝ) ≤ (n : ℝ) / (RB2 : ℝ) := Nat.cast_div_le
    have hK2Le : (Kmax : ℝ) ^ 2 ≤ ((n : ℝ) / (RB2 : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) Kmax, div_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) RB2)]) hKLeR
    calc ∑ g ∈ Finset.Icc 1 Kmax, ∑ v ∈ Rgood.filter (fun v => gOf v = g), (gOf v : ℝ)
        ≤ ∑ g ∈ Finset.Icc 1 Kmax, (g : ℝ) * ((L : ℝ) / (g : ℝ) + 1) ^ 2 := Finset.sum_le_sum hEachG
      _ = (L : ℝ) ^ 2 * (∑ g ∈ Finset.Icc 1 Kmax, (1 : ℝ) / (g : ℝ)) +
          2 * (L : ℝ) * (Kmax : ℝ) + ∑ g ∈ Finset.Icc 1 Kmax, (g : ℝ) := hExpand
      _ ≤ (L : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) + 2 * (L : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hH (sq_nonneg (L : ℝ))
          have h2 := mul_le_mul_of_nonneg_left hKLeR (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ))
          linarith

/-- Every micro-cell `microSubCellPts hn R0 M_dir hm B` is contained in a box `[x₀, x₀ + L) × [y₀, y₀ + L)`
    of side `L = n / m + 1`! -/
lemma microSubCellPts_subset_box {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (B : MicroSubCell R0 m) :
    ∃ x₀ y₀ : ℕ, microSubCellPts hn R0 M_dir hm B ⊆
      Finset.univ.filter fun p : Fin n × Fin n =>
        x₀ ≤ p.1.1 ∧ p.1.1 < x₀ + (n / m + 1) ∧ y₀ ≤ p.2.1 ∧ p.2.1 < y₀ + (n / m + 1) := by
  by_cases hNe : (microSubCellPts hn R0 M_dir hm B).Nonempty
  · let S := microSubCellPts hn R0 M_dir hm B
    let x₀ := (S.image fun p => p.1.1).min' (hNe.image _)
    let y₀ := (S.image fun p => p.2.1).min' (hNe.image _)
    obtain ⟨px, hpxS, hpxEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hNe.image fun p => p.1.1))
    obtain ⟨py, hpyS, hpyEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hNe.image fun p => p.2.1))
    refine ⟨x₀, y₀, fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_, ?_, ?_, ?_⟩⟩
    · exact Finset.min'_le _ p.1.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    · have hxDiff := (microSubCellPts_coord_diff_le hn R0 M_dir hm B hp hpxS).1
      have h1 := (abs_le.mp hxDiff).2
      change (p.1.1 : ℤ) - (px.1.1 : ℤ) ≤ (n / m : ℤ) at h1
      have hEqX : px.1.1 = x₀ := hpxEq
      omega
    · exact Finset.min'_le _ p.2.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    · have hyDiff := (microSubCellPts_coord_diff_le hn R0 M_dir hm B hp hpyS).2
      have h1 := (abs_le.mp hyDiff).2
      change (p.2.1 : ℤ) - (py.2.1 : ℤ) ≤ (n / m : ℤ) at h1
      have hEqY : py.2.1 = y₀ := hpyEq
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hNe
    exact ⟨0, 0, by rw [hNe]; exact Finset.empty_subset _⟩

/-- Uniform single-point upper bound on `∑ c₂ ∈ A, egloT1 B₁ c₂ B₃` (even for boundary slivers `|B₁| = 1`!):
    ```
      ∑ c₂ ∈ A, egloT1 B₁ c₂ B₃ ≤ 8 * n * (n / m + 1) * (1 + ln n) + 4 * (n / RB2)²
    ```
    Holds for EVERY micro-cell `B₁` and `B₃`! -/
theorem sum_egloT1_le_box_bound {n : ℕ} (hn2 : 2 ≤ n) (R0 M_dir RB2 : ℕ) (hRB2 : 1 ≤ RB2)
    {m : ℕ} (hm : 0 < m) (A : Finset (PaperRefinedCell R0))
    (B₁ B₃ : MicroSubCell R0 m) :
    (∑ c₂ ∈ A, egloT1 (by omega : 0 < n) R0 M_dir RB2 hm B₁ c₂ B₃) ≤
      8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 := by
  have hn : 0 < n := by omega
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  unfold egloT1
  by_cases hCard0 : ((microSubCellPts hn R0 M_dir hm B₁).card : ℝ) = 0
  · simp only [hCard0, ↓reduceIte, Finset.sum_const_zero]; positivity
  · simp only [hCard0, ↓reduceIte]
    have hCardPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm B₁).card : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hCard0)
    rw [← Finset.sum_div, div_le_iff₀ hCardPos, Finset.sum_comm]
    have hDisjA : (A : Set (PaperRefinedCell R0)).PairwiseDisjoint (fun c₂ => paperRefinedCellPts hn R0 M_dir c₂) :=
      fun a _ b _ hNe => paperRefinedCellPts_disjoint hn R0 M_dir hNe
    have hPerV : ∀ v ∈ microSubCellPts hn R0 M_dir hm B₃,
        (∑ c₂ ∈ A, (band3CollinearPairs RB2 v (microSubCellPts hn R0 M_dir hm B₁)
          (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) ≤
        ∑ w ∈ microSubCellPts hn R0 M_dir hm B₁, (band3CollinearPairs RB2 v {w} Finset.univ : ℝ) := by
      intro v _
      have hSing1 : (({0} : Finset (Fin 1)).biUnion fun _ => microSubCellPts hn R0 M_dir hm B₁) =
          microSubCellPts hn R0 M_dir hm B₁ := by simp
      have hBi1 := band3CollinearPairs_biUnion RB2 v
        ({0} : Finset (Fin 1)) (fun _ => microSubCellPts hn R0 M_dir hm B₁) (by simp)
        A (fun c₂ => paperRefinedCellPts hn R0 M_dir c₂) hDisjA
      rw [hSing1] at hBi1
      have hEqA : (∑ c₂ ∈ A, (band3CollinearPairs RB2 v (microSubCellPts hn R0 M_dir hm B₁)
            (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) =
          (band3CollinearPairs RB2 v (microSubCellPts hn R0 M_dir hm B₁)
            (A.biUnion fun c₂ => paperRefinedCellPts hn R0 M_dir c₂) : ℝ) := by
        simpa only [Finset.sum_singleton] using hBi1.symm
      rw [hEqA]
      have hMono : band3CollinearPairs RB2 v (microSubCellPts hn R0 M_dir hm B₁)
            (A.biUnion fun c₂ => paperRefinedCellPts hn R0 M_dir c₂) ≤
          band3CollinearPairs RB2 v (microSubCellPts hn R0 M_dir hm B₁) Finset.univ := by
        unfold band3CollinearPairs
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product_right (Finset.subset_univ _)))
      have hBiW := band3CollinearPairs_biUnion RB2 v
        (microSubCellPts hn R0 M_dir hm B₁) (fun w => {w})
        (fun w₁ _ w₂ _ hNe => Finset.disjoint_singleton.mpr hNe)
        ({0} : Finset (Fin 1)) (fun _ => (Finset.univ : Finset (Fin n × Fin n))) (by simp)
      have hEqW : (band3CollinearPairs RB2 v (microSubCellPts hn R0 M_dir hm B₁) Finset.univ : ℝ) =
          ∑ w ∈ microSubCellPts hn R0 M_dir hm B₁, (band3CollinearPairs RB2 v {w} Finset.univ : ℝ) := by
        have hU : (microSubCellPts hn R0 M_dir hm B₁).biUnion (fun w => ({w} : Finset _)) =
            microSubCellPts hn R0 M_dir hm B₁ := by ext p; simp
        have hS : (({0} : Finset (Fin 1)).biUnion fun _ => (Finset.univ : Finset (Fin n × Fin n))) = Finset.univ := by simp
        rw [hU, hS] at hBiW
        simpa only [Finset.sum_singleton] using hBiW
      rw [← hEqW]; exact_mod_cast hMono
    obtain ⟨x₀, y₀, hSubBox⟩ := microSubCellPts_subset_box hn R0 M_dir hm B₃
    let Box := Finset.univ.filter fun p : Fin n × Fin n =>
      x₀ ≤ p.1.1 ∧ p.1.1 < x₀ + (n / m + 1) ∧ y₀ ≤ p.2.1 ∧ p.2.1 < y₀ + (n / m + 1)
    calc ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
          ∑ c₂ ∈ A, (band3CollinearPairs RB2 v (microSubCellPts hn R0 M_dir hm B₁)
            (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
        ≤ ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
          ∑ w ∈ microSubCellPts hn R0 M_dir hm B₁, (band3CollinearPairs RB2 v {w} Finset.univ : ℝ) :=
          Finset.sum_le_sum hPerV
      _ = ∑ w ∈ microSubCellPts hn R0 M_dir hm B₁,
          ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, (band3CollinearPairs RB2 v {w} Finset.univ : ℝ) :=
          Finset.sum_comm
      _ ≤ ∑ _w ∈ microSubCellPts hn R0 M_dir hm B₁,
          (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun w _ => ?_
          have hSwap : (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
              (band3CollinearPairs RB2 v {w} Finset.univ : ℝ)) =
              (band3CollinearPairs RB2 w (microSubCellPts hn R0 M_dir hm B₃) Finset.univ : ℝ) := by
            exact_mod_cast sum_band3CollinearPairs_singleton_eq RB2 (microSubCellPts hn R0 M_dir hm B₃) Finset.univ w
          rw [hSwap]
          have hMonoBox : band3CollinearPairs RB2 w (microSubCellPts hn R0 M_dir hm B₃) Finset.univ ≤
              band3CollinearPairs RB2 w Box Finset.univ := by
            unfold band3CollinearPairs
            exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product_left hSubBox))
          exact le_trans (by exact_mod_cast hMonoBox)
            (band3CollinearPairs_box_univ_le hn2 hRB2 (Nat.succ_pos _) x₀ y₀ w)
      _ = (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) *
          ((microSubCellPts hn R0 M_dir hm B₁).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### 2. Complete `rho_clean_err` Discharge (`eglo_rho_clean_err_le`) -/

/-- Exact one-step coordinate-1 macro cancellation identity for `egloWhRho`:
    ```
      (p1 / Q1) * (N₀ * qHat1 + ∑ ij, T₁(B₁) * ΔQ(B₁)) - (p1 / N1) * N₀
        = (p1 / Q1) * ∑ ij, (T₁(B₁) - N₀ / N1) * ΔQ(B₁)
    ```
    Eliminates the `O(1)` leading term IDENTICALLY at every past step `j < k`! -/
private lemma egloWhRho_step_exact_cancel {p1 Q1 N1 qHat1 N0 : ℝ} {ι : Type*} [Fintype ι]
    (T1 DQ : ι → ℝ) (hQ1 : Q1 ≠ 0) (hN1 : N1 ≠ 0) (hQ1Eq : Q1 = N1 * qHat1 + ∑ i, DQ i) :
    (p1 / Q1) * (N0 * qHat1 + ∑ i, T1 i * DQ i) - (p1 / N1) * N0 =
      (p1 / Q1) * ∑ i, (T1 i - N0 / N1) * DQ i := by
  have hSub : ∑ i, (T1 i - N0 / N1) * DQ i = (∑ i, T1 i * DQ i) - (N0 / N1) * ∑ i, DQ i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hSub]
  field_simp [hQ1, hN1]
  rw [hQ1Eq]; ring

/-- **COMPLETE `rho_clean_err` DISCHARGE (`eglo_rho_clean_err_le`)**:
    Bounds the entire `rho_clean_err` term of `egloBand3_signed_drift_decomp_clean` using
    coordinate-1 exact cancellation + interior/boundary micro-cell split + `sum_egloT1_le_box_bound`
    + `egloEClock_rpow_sum_le`.
    Note the `1 / Real.log n` cancellation from `egloEClock_rpow_sum_le` gives **`O(1 / n)`**
    (NOT `O(ln n / n)`), strictly `O(1 / ln n)` smaller than the `0.5 c₀ (ln n / n)` negative drift! -/
theorem eglo_rho_clean_err_le (p : ScheduleBase)
    {n N : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 : ℕ) (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2)
    (C0 uMax eta1 : ℝ) (k : Fin (N + 1)) (hkN : k.1 ≤ Nat.floor (certMass * (n : ℝ)))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hCover : ∀ pt : Fin n × Fin n,
      paperRefinedCellOfPt (by omega : 0 < n) p.R0 M_dir pt ∈ paperRefinedCellFinset p.R0 M_dir)
    {ε_area C_Q_tot : ℝ} (hε0 : 0 ≤ ε_area) (hεHalf : ε_area ≤ 1 / 2) (hCQtot0 : 0 ≤ C_Q_tot)
    (hAreaAcc : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card ≠ 0 →
      0 < polyArea p.R0 M_dir c ∧
      |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) /
          ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) - 1| ≤ ε_area)
    (hOpenLo : ∀ j : Fin (k.1 + 1), ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 C0 uMax eta1).A_cur j.1,
      (1 / 2 : ℝ) * ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 C0 uMax eta1 j.1 c ≤
      (((pref j).openSet ∩ paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) ∧
      ((pref j).openSet ∩ paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card ≠ 0)
    (hScaleRatio : egloScaleB n (egloMicroGridM p n) ≤ 2 * (((n / egloMicroGridM p n) ^ 2 : ℕ) : ℝ))
    (hNoSliver : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, 0 < polyArea p.R0 M_dir c →
      (((Finset.univ : Finset (Fin (egloMicroGridM p n) × Fin (egloMicroGridM p n))).filter fun ij =>
        (microSubCellPts (by omega : 0 < n) p.R0 M_dir (egloMicroGridM_pos p n) ⟨c, ij.1, ij.2⟩).Nonempty).card : ℝ) *
        egloScaleB n (egloMicroGridM p n) ≤
      3 * ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ))
    (hDeltaQ : ∀ j : Fin k.1, ∀ c₁ ∈ (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 C0 uMax eta1).A_cur j.1,
      ∀ ij : Fin (egloMicroGridM p n) × Fin (egloMicroGridM p n),
      |egloDeltaQTot (by omega : 0 < n) p.R0 M_dir RB2 (egloMicroGridM_pos p n) C0 uMax eta1 j.1
          (pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ⟨c₁, ij.1, ij.2⟩| ≤
        C_Q_tot * egloScaleB n (egloMicroGridM p n) *
          concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 C0 uMax eta1 j.1 c₁ *
          (egloEClock p n j.1) ^ ((6 : ℝ) / 5))
    (B₃ : MicroSubCell p.R0 (egloMicroGridM p n)) (σ₃ : Band1StateSig p.R0) :
    let hn : 0 < n := by omega
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 C0 uMax eta1
    let st := pref (Fin.last k.1)
    let q3 := band1SigProbStep M_dir n k.1 B₃.cell σ₃ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 C0 uMax eta1 k.1 B₃.cell
    let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
    let K_ref : ℕ := (paperRefinedCellFinset p.R0 M_dir).card
    (∑ c₂ ∈ spec.A_cur k.1,
      (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          |egloWhRho hn p.R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ -
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
              egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃|) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 C0 uMax eta1 k.1 c₂ * q3) ≤
      (ε_area * (4 * certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m +
       (C_Q_tot * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) / (((6 : ℝ) / 5) * p.c0)) *
         ((640000 : ℝ) * (640000 : ℝ) * 5 * 12 * ((1 + Real.log (n : ℝ)) / (Real.log (n : ℝ) * (n : ℝ))) * egloScaleB n m +
          (K_ref : ℝ) * (K_bdy : ℝ) * (m : ℝ) * (640000 : ℝ) * (640000 : ℝ) *
            ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
              (((n : ℝ) ^ 3) * Real.log (n : ℝ))) * egloScaleB n m)) * q3 := by
  intro hn m hm spec st q3 K_bdy K_ref
  have hn2 : 2 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hq3NN : 0 ≤ q3 := by
    dsimp only [q3]
    have h1 : 0 ≤ band1SigProbStep M_dir n k.1 B₃.cell σ₃ := by
      unfold band1SigProbStep band1SigProbStepGen
      refine Finset.prod_nonneg fun d _ => ?_
      cases σ₃ d
      · simp only [Bool.false_eq_true, ↓reduceIte]; unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
      · simp only [↓reduceIte]; unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
    exact mul_nonneg h1 (Real.exp_pos _).le
  have hActSub : ∀ j : ℕ, spec.A_cur j ⊆ paperRefinedCellFinset p.R0 M_dir := fun j c hc => by
    change c ∈ unifiedStageActiveCellsGen (gridTreeGet certStageGrid) p.R0 M_dir (certStageOfStep n j) at hc
    unfold unifiedStageActiveCellsGen at hc
    by_cases h1 : (certStageOfStep n j).1 < 10000
    · simp only [h1, ↓reduceDIte] at hc; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
    · simp only [h1, ↓reduceDIte] at hc; exact (Finset.mem_filter.mp hc).1
  have hQHatPos : ∀ j c, 0 < concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 C0 uMax eta1 j c := fun j c =>
    mul_pos (Finset.prod_pos fun _ _ => betaTotOf_band1ParamOfLoad_pos _) (Real.exp_pos _)
  -- Step 1: Bound `(p2 / Q2) * qHat2 ≤ 2 * (p2 / N2) ≤ 4 * (u(k, c₂) / n²) ≤ 640000 / n²`!
  have hFactorC2 : ∀ c₂ ∈ spec.A_cur k.1,
      (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 C0 uMax eta1 k.1 c₂ ≤
      4 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ /
        ((n : ℝ) ^ 2) := by
    intro c₂ hc₂
    have hLo := (hOpenLo (Fin.last k.1) c₂ hc₂).1
    have hNe := (hOpenLo (Fin.last k.1) c₂ hc₂).2
    have hQ2Pos : (0 : ℝ) < ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe)
    have hC2Ne : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 := fun h0 => hNe (by simp [Finset.card_eq_zero.mp h0])
    have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
    have hqHPos := hQHatPos k.1 c₂
    have hp2NN : 0 ≤ spec.pCell k.1 c₂ := spec.hp0 k.1 c₂ hc₂
    have hStep1 : (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 C0 uMax eta1 k.1 c₂ ≤
        2 * (spec.pCell k.1 c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) := by
      have hDiv : concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 C0 uMax eta1 k.1 c₂ /
          ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤
          2 / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := by
        rw [div_le_div_iff₀ hQ2Pos hN2Pos]; rw [Fin.val_last] at hLo; dsimp only [st]
        linarith [hLo, mul_comm ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
          (concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 C0 uMax eta1 k.1 c₂)]
      calc (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * _
          = spec.pCell k.1 c₂ * (_ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) := by ring
        _ ≤ spec.pCell k.1 c₂ * (2 / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hDiv hp2NN
        _ = 2 * (spec.pCell k.1 c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) := by ring
    have hPCell : spec.pCell k.1 c₂ =
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ *
          polyArea p.R0 M_dir c₂ :=
      unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n k.1) hc₂
    have hArea2 : polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤ 2 := by
      have hA := (hAreaAcc c₂ (hActSub k.1 hc₂) hC2Ne).2
      linarith [(abs_le.mp hA).2, hεHalf]
    have hAreaDiv : polyArea p.R0 M_dir c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤ 2 / ((n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ hN2Pos (sq_pos_of_pos hnPos)]
      have := (div_le_iff₀ hN2Pos).mp hArea2; linarith
    have huNN : 0 ≤ unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ :=
      unifiedStageCellVelGen_nonneg _ _ _ _ c₂
    calc _ ≤ 2 * (spec.pCell k.1 c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) := hStep1
      _ = 2 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ *
          (polyArea p.R0 M_dir c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) := by rw [hPCell]; ring
      _ ≤ 2 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ *
          (2 / ((n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hAreaDiv (by positivity)
      _ = 4 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ /
          ((n : ℝ) ^ 2) := by ring
  -- Step 2: Per `(c₁, c₂)` bound on `|egloWhRho - (ρ₁/n) * egloBTrip|`!
  have hWhPerCell : ∀ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∀ c₂ ∈ spec.A_cur k.1,
      |egloWhRho hn p.R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ -
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
          egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃| ≤
      ε_area * (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
        egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ +
      (∑ j : Fin k.1, (640000 : ℝ) / ((n : ℝ) ^ 2) *
        (C_Q_tot * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) *
        (5 * egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ +
         egloScaleB n m * ∑ ij ∈ ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
             (microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).Nonempty ∧
             ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₁)),
           egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃)) := by
    intro c₁ hc₁ c₂ hc₂
    -- Express `(ρ₁ / n) * egloBTrip` as `∑ j : Fin k.1, (u(j, c₁) / n²) * egloBTrip`!
    have hRhoSum : (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
        egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ =
        ∑ j : Fin k.1,
          (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n j.1) c₁ / ((n : ℝ) ^ 2)) *
          egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ := by
      unfold unifiedStepCellDensityGen
      rw [Finset.sum_range, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by field_simp [hnPos.ne']
    unfold egloWhRho
    rw [hRhoSum, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hAreaSum : ε_area * (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
        egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ =
        ∑ j : Fin k.1, ε_area * (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n j.1) c₁ / ((n : ℝ) ^ 2)) *
          egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ := by
      rw [mul_assoc, hRhoSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hAreaSum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    let stj := pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    let Qj := ((stj.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ)
    let N1 := ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ)
    let qHat1 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 C0 uMax eta1 j.1 c₁
    let u1 := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n j.1) c₁
    let B0 := egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃
    have hB0NN : 0 ≤ B0 := egloBTrip_nonneg hn p.R0 M_dir RB2 hm c₁ c₂ B₃
    have hu1NN : 0 ≤ u1 := unifiedStageCellVelGen_nonneg _ _ _ _ c₁
    have hT1NN : ∀ ij : Fin m × Fin m, 0 ≤ egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ := fun ij => by
      unfold egloT1; dsimp only; split_ifs
      · exact le_rfl
      · exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    by_cases hAct1 : c₁ ∈ spec.A_cur j.1
    · have hLo1 := (hOpenLo ⟨j.1, Nat.lt_succ_of_lt j.2⟩ c₁ hAct1).1
      have hNe1 := (hOpenLo ⟨j.1, Nat.lt_succ_of_lt j.2⟩ c₁ hAct1).2
      have hQjPos : 0 < Qj := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe1)
      have hC1Ne : (paperRefinedCellPts hn p.R0 M_dir c₁).card ≠ 0 := fun h0 => hNe1 (by simp [Finset.card_eq_zero.mp h0])
      have hN1Pos : 0 < N1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC1Ne)
      have hA1 := hAreaAcc c₁ hc₁ hC1Ne
      rw [if_pos hAct1, if_neg hQjPos.ne']
      have hQ1Eq : Qj = N1 * qHat1 + ∑ ij : Fin m × Fin m,
          egloDeltaQTot hn p.R0 M_dir RB2 hm C0 uMax eta1 j.1 stj ⟨c₁, ij.1, ij.2⟩ := by
        have hSum := macroOpenCard_eq_qRef_add_sum_deltaQ hn p.R0 M_dir RB2 hm C0 uMax eta1 j.1 stj c₁
        unfold concreteQRef at hSum
        exact hSum
      have hCancel := egloWhRho_step_exact_cancel (p1 := spec.pCell j.1 c₁) (Q1 := Qj) (N1 := N1)
        (qHat1 := qHat1) (N0 := B0)
        (fun ij : Fin m × Fin m => egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃)
        (fun ij : Fin m × Fin m => egloDeltaQTot hn p.R0 M_dir RB2 hm C0 uMax eta1 j.1 stj ⟨c₁, ij.1, ij.2⟩)
        hQjPos.ne' hN1Pos.ne' hQ1Eq
      have hSplit : (spec.pCell j.1 c₁ / Qj) *
            (B0 * qHat1 + ∑ ij : Fin m × Fin m,
              egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                egloDeltaQTot hn p.R0 M_dir RB2 hm C0 uMax eta1 j.1 stj ⟨c₁, ij.1, ij.2⟩) -
          (u1 / ((n : ℝ) ^ 2)) * B0 =
          ((spec.pCell j.1 c₁ / N1) * B0 - (u1 / ((n : ℝ) ^ 2)) * B0) +
          (spec.pCell j.1 c₁ / Qj) * ∑ ij : Fin m × Fin m,
            (egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ - B0 / N1) *
              egloDeltaQTot hn p.R0 M_dir RB2 hm C0 uMax eta1 j.1 stj ⟨c₁, ij.1, ij.2⟩ := by
        linarith [hCancel]
      rw [hSplit]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · -- Area error term
        have hPC1 : spec.pCell j.1 c₁ = u1 * polyArea p.R0 M_dir c₁ :=
          unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n j.1) hAct1
        have hEqA : (spec.pCell j.1 c₁ / N1) * B0 - (u1 / ((n : ℝ) ^ 2)) * B0 =
            (polyArea p.R0 M_dir c₁ * ((n : ℝ) ^ 2) / N1 - 1) * ((u1 / ((n : ℝ) ^ 2)) * B0) := by
          rw [hPC1]; field_simp [hnPos.ne', hN1Pos.ne']
        have huB0NN : 0 ≤ (u1 / ((n : ℝ) ^ 2)) * B0 :=
          mul_nonneg (div_nonneg hu1NN (sq_nonneg _)) hB0NN
        rw [hEqA, abs_mul, abs_of_nonneg huB0NN, mul_assoc]
        exact mul_le_mul_of_nonneg_right hA1.2 huB0NN
      · -- Coordinate-1 fluctuation term: split into `intSq` + `bdySq`!
        have hp1NN : 0 ≤ spec.pCell j.1 c₁ := spec.hp0 j.1 c₁ hAct1
        have hPC1 : spec.pCell j.1 c₁ = u1 * polyArea p.R0 M_dir c₁ :=
          unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n j.1) hAct1
        have hu1Le : u1 ≤ 160000 := stage_cell_velocity_le (certStageOfStep n j.1) c₁
        have hArea2 : polyArea p.R0 M_dir c₁ * ((n : ℝ) ^ 2) / N1 ≤ 2 := by
          linarith [(abs_le.mp hA1.2).2, hεHalf]
        have hP1DivQ1 : (spec.pCell j.1 c₁ / Qj) * qHat1 ≤ 640000 / ((n : ℝ) ^ 2) := by
          have hDiv1 : qHat1 / Qj ≤ 2 / N1 := by
            rw [div_le_div_iff₀ hQjPos hN1Pos]
            linarith [hLo1, mul_comm N1 qHat1]
          have hAreaDiv : polyArea p.R0 M_dir c₁ / N1 ≤ 2 / ((n : ℝ) ^ 2) := by
            rw [div_le_div_iff₀ hN1Pos (sq_pos_of_pos hnPos)]
            have := (div_le_iff₀ hN1Pos).mp hArea2; linarith
          calc (spec.pCell j.1 c₁ / Qj) * qHat1 = spec.pCell j.1 c₁ * (qHat1 / Qj) := by ring
            _ ≤ spec.pCell j.1 c₁ * (2 / N1) := mul_le_mul_of_nonneg_left hDiv1 hp1NN
            _ = 2 * u1 * (polyArea p.R0 M_dir c₁ / N1) := by rw [hPC1]; ring
            _ ≤ 2 * u1 * (2 / ((n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hAreaDiv (by positivity)
            _ ≤ 2 * (160000 : ℝ) * (2 / ((n : ℝ) ^ 2)) := by
                have := mul_le_mul_of_nonneg_right hu1Le (by positivity : 0 ≤ 2 * (2 / ((n : ℝ) ^ 2))); linarith
            _ = 640000 / ((n : ℝ) ^ 2) := by ring
        rw [abs_mul, abs_of_nonneg (div_nonneg hp1NN hQjPos.le)]
        let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
          (microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).Nonempty
        have hZeroEmp : ∀ ij : Fin m × Fin m, ij ∉ nonEmptySq →
            (egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ - B0 / N1) *
              egloDeltaQTot hn p.R0 M_dir RB2 hm C0 uMax eta1 j.1 stj ⟨c₁, ij.1, ij.2⟩ = 0 := by
          intro ij hij
          have hEmp : microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩ = ∅ := by
            by_contra hNe; exact hij (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, Finset.nonempty_iff_ne_empty.mpr hNe⟩)
          have hDQ0 : egloDeltaQTot hn p.R0 M_dir RB2 hm C0 uMax eta1 j.1 stj ⟨c₁, ij.1, ij.2⟩ = 0 := by
            unfold egloDeltaQTot egloDeltaQ egloQOpen stateLabeledOpenSet
            refine Finset.sum_eq_zero fun σ _ => ?_
            simp [hEmp]
          rw [hDQ0, mul_zero]
        have hRestrict : (∑ ij : Fin m × Fin m,
              (egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ - B0 / N1) *
                egloDeltaQTot hn p.R0 M_dir RB2 hm C0 uMax eta1 j.1 stj ⟨c₁, ij.1, ij.2⟩) =
            ∑ ij ∈ nonEmptySq,
              (egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ - B0 / N1) *
                egloDeltaQTot hn p.R0 M_dir RB2 hm C0 uMax eta1 j.1 stj ⟨c₁, ij.1, ij.2⟩ := by
          symm; exact Finset.sum_subset (Finset.subset_univ _) fun ij _ hij => hZeroEmp ij hij
        rw [hRestrict]
        have hAbsSum : |∑ ij ∈ nonEmptySq,
              (egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ - B0 / N1) *
                egloDeltaQTot hn p.R0 M_dir RB2 hm C0 uMax eta1 j.1 stj ⟨c₁, ij.1, ij.2⟩| ≤
            (qHat1 * (C_Q_tot * (egloEClock p n j.1) ^ ((6 : ℝ) / 5))) *
              (egloScaleB n m * ∑ ij ∈ nonEmptySq,
                (egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ + B0 / N1)) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun ij _ => ?_
          rw [abs_mul]
          have hTri : |egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ - B0 / N1| ≤
              egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ + B0 / N1 := by
            have := abs_sub (egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) (B0 / N1)
            rw [abs_of_nonneg (hT1NN ij), abs_of_nonneg (div_nonneg hB0NN hN1Pos.le)] at this; exact this
          have hDQ := hDeltaQ j c₁ hAct1 ij
          have hProd := mul_le_mul hTri hDQ (abs_nonneg _) (add_nonneg (hT1NN ij) (div_nonneg hB0NN hN1Pos.le))
          linarith [show (egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ + B0 / N1) *
              (C_Q_tot * egloScaleB n m * qHat1 * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) =
              qHat1 * (C_Q_tot * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) *
                (egloScaleB n m * (egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ + B0 / N1)) by ring]
        -- Bound `egloScaleB n m * ∑ ij ∈ nonEmptySq, (T1 + B0/N1) ≤ 5 * B0 + egloScaleB * ∑ bdySq, T1`!
        have hInnerLe : egloScaleB n m * (∑ ij ∈ nonEmptySq,
              (egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ + B0 / N1)) ≤
            5 * B0 + egloScaleB n m * ∑ ij ∈ ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
                (microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).Nonempty ∧
                ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₁)),
              egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ := by
          rw [Finset.sum_add_distrib, mul_add]
          have hPart2 : egloScaleB n m * (∑ _ij ∈ nonEmptySq, B0 / N1) ≤ 3 * B0 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hSl := hNoSliver c₁ hc₁ hA1.1
            have hEq : egloScaleB n m * ((nonEmptySq.card : ℝ) * (B0 / N1)) =
                ((nonEmptySq.card : ℝ) * egloScaleB n m) * (B0 / N1) := by ring
            rw [hEq]
            calc ((nonEmptySq.card : ℝ) * egloScaleB n m) * (B0 / N1)
                ≤ (3 * N1) * (B0 / N1) := mul_le_mul_of_nonneg_right hSl (div_nonneg hB0NN hN1Pos.le)
              _ = 3 * B0 := by field_simp [hN1Pos.ne']
          have hSplitSq : (∑ ij ∈ nonEmptySq, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) =
              (∑ ij ∈ nonEmptySq.filter (fun ij => microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₁),
                egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) +
              (∑ ij ∈ nonEmptySq.filter (fun ij => ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₁)),
                egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
          have hBdyEq : nonEmptySq.filter (fun ij => ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₁)) =
              (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
                (microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).Nonempty ∧
                ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₁) := by
            ext ij; simp [nonEmptySq, and_assoc]
          have hIntPart : egloScaleB n m * (∑ ij ∈ nonEmptySq.filter
                (fun ij => microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₁),
                egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) ≤ 2 * B0 := by
            rw [Finset.mul_sum]
            have hEachInt : ∀ ij ∈ nonEmptySq.filter
                (fun ij => microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₁),
                egloScaleB n m * egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ ≤
                2 * ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                  (band3CollinearPairs RB2 v (microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩)
                    (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) := by
              intro ij hij
              have hSubC1 := (Finset.mem_filter.mp hij).2
              have hEqSq : microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩ = microSquarePts hn hm ij.1 ij.2 := by
                ext pt; simp only [mem_microSubCellPts_iff, microSquarePts, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun h => h.2, fun h => ⟨hSubC1 (Finset.mem_filter.mpr ⟨Finset.mem_univ pt, h⟩), h⟩⟩
              have hCardGe : (((n / m) ^ 2 : ℕ) : ℝ) ≤ ((microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
                rw [hEqSq]; exact_mod_cast (microSquarePts_card_bounds hn hm ij.1 ij.2).1
              have hCardPos : (0 : ℝ) < ((microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
                have hNeSq := (Finset.mem_filter.mp (Finset.mem_filter.mp hij).1).2
                exact Nat.cast_pos.mpr hNeSq.card_pos
              have hRatio : egloScaleB n m / ((microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) ≤ 2 := by
                rw [div_le_iff₀ hCardPos]; linarith [hScaleRatio]
              unfold egloT1; rw [if_neg hCardPos.ne']
              calc egloScaleB n m * ((∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃, _) / _)
                  = (egloScaleB n m / _) * (∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃, _) := by ring
                _ ≤ 2 * (∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃, _) :=
                    mul_le_mul_of_nonneg_right hRatio (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
            calc _ ≤ ∑ ij ∈ nonEmptySq.filter _,
                    2 * ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                      (band3CollinearPairs RB2 v (microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩)
                        (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) := Finset.sum_le_sum hEachInt
              _ ≤ ∑ ij : Fin m × Fin m,
                    2 * ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                      (band3CollinearPairs RB2 v (microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩)
                        (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    (fun _ _ _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
              _ = 2 * B0 := by
                  rw [← Finset.mul_sum, Finset.sum_comm]; dsimp only [B0]; unfold egloBTrip
                  refine congrArg (2 * ·) (Finset.sum_congr rfl fun v _ => ?_)
                  have hDisj : ((Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).PairwiseDisjoint
                      (fun ij => microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) := fun a _ b _ hNe =>
                    microSubCellPts_disjoint hn p.R0 M_dir hm fun h => hNe (Prod.ext (congrArg MicroSubCell.ix h) (congrArg MicroSubCell.iy h))
                  have hBi := band3CollinearPairs_biUnion RB2 v
                    (Finset.univ : Finset (Fin m × Fin m)) (fun ij => microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) hDisj
                    ({0} : Finset (Fin 1)) (fun _ => paperRefinedCellPts hn p.R0 M_dir c₂) (by simp)
                  rw [biUnion_microSubCellPts_eq_cell hn p.R0 M_dir hm c₁, Finset.singleton_biUnion] at hBi
                  simp only [Finset.sum_singleton] at hBi
                  exact hBi.symm
          rw [hSplitSq, mul_add, hBdyEq]; linarith
        have hComb1 := mul_le_mul_of_nonneg_left hAbsSum (div_nonneg hp1NN hQjPos.le)
        have hComb2 : (spec.pCell j.1 c₁ / Qj) * (qHat1 * (C_Q_tot * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) *
              (egloScaleB n m * ∑ ij ∈ nonEmptySq,
                (egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ + B0 / N1))) ≤
            (640000 / ((n : ℝ) ^ 2)) * (C_Q_tot * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) *
              (5 * B0 + egloScaleB n m * ∑ ij ∈ ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
                  (microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).Nonempty ∧
                  ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₁)),
                egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) := by
          have hEqAssoc : (spec.pCell j.1 c₁ / Qj) * (qHat1 * (C_Q_tot * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) *
                (egloScaleB n m * ∑ ij ∈ nonEmptySq,
                  (egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ + B0 / N1))) =
              ((spec.pCell j.1 c₁ / Qj) * qHat1) * (C_Q_tot * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) *
                (egloScaleB n m * ∑ ij ∈ nonEmptySq,
                  (egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ + B0 / N1)) := by ring
          rw [hEqAssoc]
          have hMidNN : 0 ≤ C_Q_tot * (egloEClock p n j.1) ^ ((6 : ℝ) / 5) :=
            mul_nonneg hCQtot0 (Real.rpow_nonneg (egloEClock_pos p n j.1).le _)
          have hSumNN : 0 ≤ egloScaleB n m * ∑ ij ∈ nonEmptySq,
              (egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ + B0 / N1) :=
            mul_nonneg (egloScaleB_pos n m).le (Finset.sum_nonneg fun ij _ => add_nonneg (hT1NN ij) (div_nonneg hB0NN hN1Pos.le))
          exact mul_le_mul (mul_le_mul_of_nonneg_right hP1DivQ1 hMidNN) hInnerLe hSumNN (by positivity)
        exact le_trans hComb1 hComb2
    · -- Inactive `c₁ ∉ spec.A_cur j.1`: BOTH the `egloWhRho` summand AND `u1 * B0` are `0`!
      rw [if_neg hAct1]
      have huB0 : u1 * B0 = 0 := by
        by_cases hC0 : (paperRefinedCellPts hn p.R0 M_dir c₁).card = 0
        · have hEmp : paperRefinedCellPts hn p.R0 M_dir c₁ = ∅ := Finset.card_eq_zero.mp hC0
          have hB0Z : B0 = 0 := Finset.sum_eq_zero fun v _ => by
            unfold band3CollinearPairs; rw [hEmp, Finset.empty_product]; simp
          rw [hB0Z, mul_zero]
        · have hU0 : u1 = 0 :=
            unifiedStageCellVelGen_eq_zero_of_not_active _ _ _ p.R0 M_dir (certStageOfStep n j.1) hc₁ (hAreaAcc c₁ hc₁ hC0).1 hAct1
          rw [hU0, zero_mul]
      have hTerm2 : (u1 / ((n : ℝ) ^ 2)) * B0 = 0 := by rw [div_mul_eq_mul_div, huB0, zero_div]
      rw [hTerm2, sub_self, abs_zero]
      have hMidNN : 0 ≤ C_Q_tot * (egloEClock p n j.1) ^ ((6 : ℝ) / 5) :=
        mul_nonneg hCQtot0 (Real.rpow_nonneg (egloEClock_pos p n j.1).le _)
      have hBdyNN : 0 ≤ egloScaleB n m * ∑ ij ∈ ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
            (microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).Nonempty ∧
            ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₁)),
          egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ :=
        mul_nonneg (egloScaleB_pos n m).le (Finset.sum_nonneg fun ij _ => hT1NN ij)
      have hSumNN : 0 ≤ (640000 : ℝ) / ((n : ℝ) ^ 2) * (C_Q_tot * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) *
          (5 * B0 + egloScaleB n m * ∑ ij ∈ ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
              (microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).Nonempty ∧
              ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₁)),
            egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) :=
        mul_nonneg (mul_nonneg (by positivity) hMidNN) (by linarith)
      have hAreaNN : 0 ≤ ε_area * (u1 / ((n : ℝ) ^ 2)) * B0 :=
        mul_nonneg (mul_nonneg hε0 (div_nonneg hu1NN (sq_nonneg _))) hB0NN
      linarith
  -- Step 3: Combine Steps 1 & 2 across `c₂ ∈ spec.A_cur k.1` and `c₁ ∈ paperRefinedCellFinset`!
  have hClockSum : (∑ j : Fin k.1, (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) ≤
      ((n : ℝ) / (Real.log (n : ℝ) * (((6 : ℝ) / 5) * p.c0))) * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) := by
    have hE := egloEClock_rpow_sum_le p (by omega : 1 < n) (by norm_num : (0 : ℝ) < (6 : ℝ) / 5) k.1
    rw [Finset.sum_range, ← Finset.mul_sum] at hE
    have hDenPos : 0 < Real.log (n : ℝ) / (n : ℝ) := by positivity
    rw [← le_div_iff₀' hDenPos] at hE
    calc ∑ j : Fin k.1, (egloEClock p n j.1) ^ ((6 : ℝ) / 5)
        ≤ ((egloEClock p n k.1) ^ ((6 : ℝ) / 5) / (((6 : ℝ) / 5) * p.c0)) / (Real.log (n : ℝ) / (n : ℝ)) := hE
      _ = ((n : ℝ) / (Real.log (n : ℝ) * (((6 : ℝ) / 5) * p.c0))) * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) := by
          have hc0Ne : ((6 : ℝ) / 5) * p.c0 ≠ 0 := (mul_pos (by norm_num) p.c0_pos).ne'
          field_simp [hnPos.ne', hLogPos.ne', hc0Ne]
  -- Bound total `∑ c₂ ∈ A_cur k, ∑ c₁ ∈ A, egloBTrip c₁ c₂ B₃ ≤ egloScaleB n m * (12 * n² * (1 + ln n))`!
  have hSumBTrip : (∑ c₂ ∈ spec.A_cur k.1, ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
        egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃) ≤
      egloScaleB n m * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) := by
    unfold egloBTrip
    have hDisj : ∀ S : Finset (PaperRefinedCell p.R0), (S : Set _).PairwiseDisjoint (fun c => paperRefinedCellPts hn p.R0 M_dir c) :=
      fun _ a _ b _ hNe => paperRefinedCellPts_disjoint hn p.R0 M_dir hNe
    calc ∑ c₂ ∈ spec.A_cur k.1, ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
              (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁)
                (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ)
        = ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
            ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ c₂ ∈ spec.A_cur k.1,
              (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁)
                (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) := by
          rw [Finset.sum_comm]
          rw [Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm]
          exact Finset.sum_comm
      _ ≤ ∑ _v ∈ microSubCellPts hn p.R0 M_dir hm B₃, (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hBi := band3CollinearPairs_biUnion RB2 v
            (paperRefinedCellFinset p.R0 M_dir) (fun c₁ => paperRefinedCellPts hn p.R0 M_dir c₁) (hDisj _)
            (spec.A_cur k.1) (fun c₂ => paperRefinedCellPts hn p.R0 M_dir c₂) (hDisj _)
          rw [← hBi]
          have hMono : band3CollinearPairs RB2 v
              ((paperRefinedCellFinset p.R0 M_dir).biUnion fun c₁ => paperRefinedCellPts hn p.R0 M_dir c₁)
              ((spec.A_cur k.1).biUnion fun c₂ => paperRefinedCellPts hn p.R0 M_dir c₂) ≤
              band3CollinearPairs RB2 v Finset.univ Finset.univ := by
            unfold band3CollinearPairs
            exact Finset.card_le_card (Finset.filter_subset_filter _
              (Finset.product_subset_product (Finset.subset_univ _) (Finset.subset_univ _)))
          have hUnivEq : (Finset.univ : Finset (Fin n × Fin n)) =
              Finset.univ.filter fun pt : Fin n × Fin n => 0 ≤ pt.1.1 ∧ pt.1.1 < 0 + n ∧ 0 ≤ pt.2.1 ∧ pt.2.1 < 0 + n := by
            ext pt; simp [pt.1.2, pt.2.2]
          have hBoxU := band3CollinearPairs_box_univ_le hn2 hRB2 hn 0 0 v
          rw [← hUnivEq] at hBoxU
          have hDivLe : (n : ℝ) / (RB2 : ℝ) ≤ (n : ℝ) := div_le_self hnPos.le (by exact_mod_cast hRB2)
          have hSqLe : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) := by
            have h1 : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
              sq_le_sq' (by linarith [div_nonneg hnPos.le (Nat.cast_nonneg (α := ℝ) RB2)]) hDivLe
            nlinarith [sq_nonneg (n : ℝ)]
          have hMonoR : (band3CollinearPairs RB2 v
              ((paperRefinedCellFinset p.R0 M_dir).biUnion fun c₁ => paperRefinedCellPts hn p.R0 M_dir c₁)
              ((spec.A_cur k.1).biUnion fun c₂ => paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) ≤
              (band3CollinearPairs RB2 v Finset.univ Finset.univ : ℝ) := by exact_mod_cast hMono
          linarith [hMonoR, hBoxU, hSqLe]
      _ = ((microSubCellPts hn p.R0 M_dir hm B₃).card : ℝ) * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ egloScaleB n m * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (microSubCellPts_card_le_egloScaleB hn p.R0 M_dir hm B₃) (by positivity)
  -- Bound the area term `∑ c₂, (4 u2 / n²) * ∑ c₁, ε_area * (ρ₁ / n) * B0 ≤ ε_area * 4 * certAlphaDiscDerivMax * (ln n / n) * egloScaleB`!
  have hAreaTot : (∑ c₂ ∈ spec.A_cur k.1,
        (4 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ /
          ((n : ℝ) ^ 2)) *
        ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          ε_area * (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
          egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃) ≤
      ε_area * (4 * certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m := by
    have hPerV : ∀ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
        (1 / ((n : ℝ) ^ 3)) *
          (∑ c₂ ∈ spec.A_cur k.1, ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ *
            unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n k.1 c₁ *
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ)) ≤
        certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) := by
      intro v _
      have hSub : (∑ c₂ ∈ spec.A_cur k.1, ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ *
            unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n k.1 c₁ *
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ)) ≤
          ∑ c₂ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ *
            unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n k.1 c₁ *
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hActSub k.1) (fun c₂ _ _ =>
          Finset.sum_nonneg fun c₁ _ => mul_nonneg (mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ c₂)
            (unifiedStepCellDensityGen_nonneg _ _ _ _ n k.1 c₁)) (Nat.cast_nonneg _))
      have hEqAlpha := concreteAlphaDiscDerivGen_mul_log_div_eq (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn2 p.R0 M_dir RB2 k.1 v
      have hSymm : (∑ c₂ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ *
            unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n k.1 c₁ *
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ)) =
          ∑ c₂ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ *
            unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n k.1 c₁ *
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₂) (paperRefinedCellPts hn p.R0 M_dir c₁) : ℝ) :=
        Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun c₁ _ => by rw [band3CollinearPairs_symm RB2 v]
      calc (1 / ((n : ℝ) ^ 3)) * _ ≤ (1 / ((n : ℝ) ^ 3)) * _ := mul_le_mul_of_nonneg_left hSub (by positivity)
        _ = concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 k.1 v * (Real.log (n : ℝ) / (n : ℝ)) := by
            rw [hSymm, ← hEqAlpha]
        _ ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (concreteAlphaDiscDerivGen_le_const hn3 p.R0 M_dir RB2 hkN v) (by positivity)
    have hRewrite : (∑ c₂ ∈ spec.A_cur k.1,
          (4 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ /
            ((n : ℝ) ^ 2)) *
          ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            ε_area * (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
            egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃) =
        4 * ε_area * ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
          (1 / ((n : ℝ) ^ 3)) *
            (∑ c₂ ∈ spec.A_cur k.1, ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
              unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ *
              unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n k.1 c₁ *
              (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ)) := by
      unfold egloBTrip
      have hIn1 : ∀ c₂ ∈ spec.A_cur k.1,
          (4 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ /
            ((n : ℝ) ^ 2)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            ε_area * (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
            ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
              (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ)) =
          ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
            (4 * ε_area * (1 / ((n : ℝ) ^ 3))) *
              ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ *
                unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n k.1 c₁ *
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) := by
        intro c₂ _
        rw [Finset.mul_sum]
        have hPush : ∀ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            (4 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ /
              ((n : ℝ) ^ 2)) *
            (ε_area * (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
            ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
              (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ)) =
            ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
              (4 * ε_area * (1 / ((n : ℝ) ^ 3))) *
                (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ *
                unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n k.1 c₁ *
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ)) := by
          intro c₁ _; rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by field_simp [hnPos.ne']
        rw [Finset.sum_congr rfl hPush, Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl hIn1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum]; ring
    rw [hRewrite]
    calc 4 * ε_area * ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃, _
        ≤ 4 * ε_area * ∑ _v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
            (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hPerV) (by positivity)
      _ = ε_area * (4 * certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) *
            ((microSubCellPts hn p.R0 M_dir hm B₃).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ε_area * (4 * certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m := by
          have hMaxPos : 0 ≤ certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; positivity
          exact mul_le_mul_of_nonneg_left (microSubCellPts_card_le_egloScaleB hn p.R0 M_dir hm B₃) (by positivity)
  -- Step 4: Bound the boundary-sliver `bdySq` sum across all `c₁, c₂`!
  let bdySqOf : PaperRefinedCell p.R0 → Finset (Fin m × Fin m) := fun c₁ =>
    (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      (microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).Nonempty ∧
      ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₁)
  have hBdyCardLe : ∀ c₁, ((bdySqOf c₁).card : ℝ) ≤ (K_bdy : ℝ) * (m : ℝ) := fun c₁ => by
    have hEq : bdySqOf c₁ =
        ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
          (microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).Nonempty).filter fun ij =>
          ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₁) := by
      ext ij; simp [bdySqOf, and_assoc]
    rw [hEq]
    exact_mod_cast card_bdySq_in_cell_le hn p.R0 hM hm c₁
  have hBdyTot : (∑ c₂ ∈ spec.A_cur k.1, ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
        ∑ ij ∈ bdySqOf c₁, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) ≤
      (K_ref : ℝ) * (K_bdy : ℝ) * (m : ℝ) *
        (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) := by
    rw [Finset.sum_comm]
    calc ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ c₂ ∈ spec.A_cur k.1,
            ∑ ij ∈ bdySqOf c₁, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃
        = ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ ij ∈ bdySqOf c₁,
            ∑ c₂ ∈ spec.A_cur k.1, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ :=
          Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm
      _ ≤ ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ _ij ∈ bdySqOf c₁,
            (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun ij _ =>
            sum_egloT1_le_box_bound hn2 p.R0 M_dir RB2 hRB2 hm (spec.A_cur k.1) ⟨c₁, ij.1, ij.2⟩ B₃
      _ ≤ ∑ _c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            ((K_bdy : ℝ) * (m : ℝ) *
              (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2)) := by
          refine Finset.sum_le_sum fun c₁ _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hBdyCardLe c₁) (by positivity)
      _ = (K_ref : ℝ) * (K_bdy : ℝ) * (m : ℝ) *
            (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [K_ref]; ring
  -- Step 5: Assemble the entire sum over `c₂ ∈ spec.A_cur k.1`!
  have hStep0 : (∑ c₂ ∈ spec.A_cur k.1,
        (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            |egloWhRho hn p.R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ -
              (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
                egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃|) *
          concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 C0 uMax eta1 k.1 c₂ * q3) ≤
      (∑ c₂ ∈ spec.A_cur k.1,
        (4 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ /
          ((n : ℝ) ^ 2)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          ε_area * (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
            egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃) +
       ∑ c₂ ∈ spec.A_cur k.1,
        ((640000 : ℝ) / ((n : ℝ) ^ 2)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            ∑ j : Fin k.1, (640000 : ℝ) / ((n : ℝ) ^ 2) *
              (C_Q_tot * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) *
              (5 * egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ +
               egloScaleB n m * ∑ ij ∈ bdySqOf c₁, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃))) * q3 := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun c₂ hc₂ => ?_
    have hFac := hFactorC2 c₂ hc₂
    have hu2Le : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n k.1) c₂ ≤ 160000 :=
      stage_cell_velocity_le (certStageOfStep n k.1) c₂
    have hFac640 : 4 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n k.1) c₂ / ((n : ℝ) ^ 2) ≤ (640000 : ℝ) / ((n : ℝ) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_right hu2Le (by positivity : (0 : ℝ) ≤ 4 / ((n : ℝ) ^ 2))
      have h2 : 4 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n k.1) c₂ / ((n : ℝ) ^ 2) =
          unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n k.1) c₂ * (4 / ((n : ℝ) ^ 2)) := by ring
      have h3 : (160000 : ℝ) * (4 / ((n : ℝ) ^ 2)) = (640000 : ℝ) / ((n : ℝ) ^ 2) := by ring
      linarith
    have hSumAbs : (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          |egloWhRho hn p.R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ -
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
              egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃|) ≤
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          ε_area * (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
            egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃) +
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          ∑ j : Fin k.1, (640000 : ℝ) / ((n : ℝ) ^ 2) *
            (C_Q_tot * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) *
            (5 * egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ +
             egloScaleB n m * ∑ ij ∈ bdySqOf c₁, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun c₁ hc₁ => hWhPerCell c₁ hc₁ c₂ hc₂
    have hF1 : 0 ≤ 4 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n k.1) c₂ / ((n : ℝ) ^ 2) :=
      div_nonneg (mul_nonneg (by norm_num) (unifiedStageCellVelGen_nonneg _ _ _ _ c₂)) (sq_nonneg _)
    have hS2NN : 0 ≤ ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
        ∑ j : Fin k.1, (640000 : ℝ) / ((n : ℝ) ^ 2) *
          (C_Q_tot * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) *
          (5 * egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ +
           egloScaleB n m * ∑ ij ∈ bdySqOf c₁, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) :=
      Finset.sum_nonneg fun c₁ _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hCQtot0 (Real.rpow_nonneg (egloEClock_pos p n j.1).le _)))
          (add_nonneg (mul_nonneg (by norm_num) (egloBTrip_nonneg hn p.R0 M_dir RB2 hm c₁ c₂ B₃))
            (mul_nonneg (egloScaleB_pos n m).le (Finset.sum_nonneg fun ij _ => by
              unfold egloT1; dsimp only; split_ifs; exact le_rfl
              exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))))
    have hRearr : (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          |egloWhRho hn p.R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ -
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
              egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃|) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 C0 uMax eta1 k.1 c₂ * q3 =
        ((spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 C0 uMax eta1 k.1 c₂) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          |egloWhRho hn p.R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ -
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
              egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃|) * q3 := by ring
    rw [hRearr]
    refine mul_le_mul_of_nonneg_right ?_ hq3NN
    calc _ ≤ (4 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n k.1) c₂ / ((n : ℝ) ^ 2)) *
            ((∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
              ε_area * (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
                egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃) +
             (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
              ∑ j : Fin k.1, (640000 : ℝ) / ((n : ℝ) ^ 2) *
                (C_Q_tot * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) *
                (5 * egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ +
                 egloScaleB n m * ∑ ij ∈ bdySqOf c₁, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃))) :=
          mul_le_mul hFac hSumAbs (Finset.sum_nonneg fun _ _ => abs_nonneg _) hF1
      _ ≤ _ := by
          rw [mul_add]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hFac640 hS2NN)
  -- Factor the second double sum using `hClockSum`, `hSumBTrip`, `hBdyTot`!
  have hFluctTot : (∑ c₂ ∈ spec.A_cur k.1,
        ((640000 : ℝ) / ((n : ℝ) ^ 2)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            ∑ j : Fin k.1, (640000 : ℝ) / ((n : ℝ) ^ 2) *
              (C_Q_tot * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) *
              (5 * egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ +
               egloScaleB n m * ∑ ij ∈ bdySqOf c₁, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃))) ≤
      (C_Q_tot * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) / (((6 : ℝ) / 5) * p.c0)) *
        ((640000 : ℝ) * (640000 : ℝ) * 5 * 12 * ((1 + Real.log (n : ℝ)) / (Real.log (n : ℝ) * (n : ℝ))) * egloScaleB n m +
         (K_ref : ℝ) * (K_bdy : ℝ) * (m : ℝ) * (640000 : ℝ) * (640000 : ℝ) *
           ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
             (((n : ℝ) ^ 3) * Real.log (n : ℝ))) * egloScaleB n m) := by
    have hFact : (∑ c₂ ∈ spec.A_cur k.1,
          ((640000 : ℝ) / ((n : ℝ) ^ 2)) *
            (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
              ∑ j : Fin k.1, (640000 : ℝ) / ((n : ℝ) ^ 2) *
                (C_Q_tot * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) *
                (5 * egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ +
                 egloScaleB n m * ∑ ij ∈ bdySqOf c₁, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃))) =
        (((640000 : ℝ) * (640000 : ℝ) / ((n : ℝ) ^ 4)) * (C_Q_tot * ∑ j : Fin k.1, (egloEClock p n j.1) ^ ((6 : ℝ) / 5))) *
          (5 * (∑ c₂ ∈ spec.A_cur k.1, ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃) +
           egloScaleB n m * (∑ c₂ ∈ spec.A_cur k.1, ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                ∑ ij ∈ bdySqOf c₁, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃)) := by
      have hPullJ : ∀ c₂ c₁,
          (∑ j : Fin k.1, (640000 : ℝ) / ((n : ℝ) ^ 2) *
            (C_Q_tot * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) *
            (5 * egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ +
             egloScaleB n m * ∑ ij ∈ bdySqOf c₁, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃)) =
          ((640000 : ℝ) / ((n : ℝ) ^ 2) * (C_Q_tot * ∑ j : Fin k.1, (egloEClock p n j.1) ^ ((6 : ℝ) / 5))) *
            (5 * egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ +
             egloScaleB n m * ∑ ij ∈ bdySqOf c₁, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) := fun c₂ c₁ => by
        rw [← Finset.sum_mul]; congr 1; rw [← Finset.mul_sum, ← Finset.mul_sum]
      simp_rw [hPullJ, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hFact]
    have hPreLe : (((640000 : ℝ) * (640000 : ℝ) / ((n : ℝ) ^ 4)) * (C_Q_tot * ∑ j : Fin k.1, (egloEClock p n j.1) ^ ((6 : ℝ) / 5))) ≤
        ((640000 : ℝ) * (640000 : ℝ) / (((n : ℝ) ^ 3) * Real.log (n : ℝ))) *
          (C_Q_tot * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) / (((6 : ℝ) / 5) * p.c0)) := by
      have hC := mul_le_mul_of_nonneg_left hClockSum hCQtot0
      have hM := mul_le_mul_of_nonneg_left hC (by positivity : (0 : ℝ) ≤ (640000 : ℝ) * (640000 : ℝ) / ((n : ℝ) ^ 4))
      have hc0Ne : ((6 : ℝ) / 5) * p.c0 ≠ 0 := (mul_pos (by norm_num) p.c0_pos).ne'
      calc _ ≤ ((640000 : ℝ) * (640000 : ℝ) / ((n : ℝ) ^ 4)) *
              (C_Q_tot * (((n : ℝ) / (Real.log (n : ℝ) * (((6 : ℝ) / 5) * p.c0))) * (egloEClock p n k.1) ^ ((6 : ℝ) / 5))) := hM
        _ = ((640000 : ℝ) * (640000 : ℝ) / (((n : ℝ) ^ 3) * Real.log (n : ℝ))) *
              (C_Q_tot * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) / (((6 : ℝ) / 5) * p.c0)) := by
            field_simp [hnPos.ne', hLogPos.ne', hc0Ne]
    have hInnerSumNN : 0 ≤ 5 * (∑ c₂ ∈ spec.A_cur k.1, ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃) +
        egloScaleB n m * (∑ c₂ ∈ spec.A_cur k.1, ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          ∑ ij ∈ bdySqOf c₁, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) :=
      add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => egloBTrip_nonneg _ _ _ _ _ _ _ _))
        (mul_nonneg (egloScaleB_pos n m).le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          unfold egloT1; dsimp only; split_ifs; exact le_rfl
          exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have hInnerSumLe : 5 * (∑ c₂ ∈ spec.A_cur k.1, ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃) +
        egloScaleB n m * (∑ c₂ ∈ spec.A_cur k.1, ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          ∑ ij ∈ bdySqOf c₁, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) ≤
        5 * (egloScaleB n m * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)))) +
        egloScaleB n m * ((K_ref : ℝ) * (K_bdy : ℝ) * (m : ℝ) *
          (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left hSumBTrip (by norm_num))
        (mul_le_mul_of_nonneg_left hBdyTot (egloScaleB_pos n m).le)
    have hPreNN : 0 ≤ ((640000 : ℝ) * (640000 : ℝ) / (((n : ℝ) ^ 3) * Real.log (n : ℝ))) *
        (C_Q_tot * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) / (((6 : ℝ) / 5) * p.c0)) :=
      mul_nonneg (by positivity) (div_nonneg (mul_nonneg hCQtot0 (Real.rpow_nonneg (egloEClock_pos p n k.1).le _))
        (mul_pos (by norm_num) p.c0_pos).le)
    calc _ ≤ (((640000 : ℝ) * (640000 : ℝ) / (((n : ℝ) ^ 3) * Real.log (n : ℝ))) *
              (C_Q_tot * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) / (((6 : ℝ) / 5) * p.c0))) *
            (5 * (egloScaleB n m * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)))) +
             egloScaleB n m * ((K_ref : ℝ) * (K_bdy : ℝ) * (m : ℝ) *
               (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2))) :=
          mul_le_mul hPreLe hInnerSumLe hInnerSumNN hPreNN
      _ = (C_Q_tot * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) / (((6 : ℝ) / 5) * p.c0)) *
            ((640000 : ℝ) * (640000 : ℝ) * 5 * 12 * ((1 + Real.log (n : ℝ)) / (Real.log (n : ℝ) * (n : ℝ))) * egloScaleB n m +
             (K_ref : ℝ) * (K_bdy : ℝ) * (m : ℝ) * (640000 : ℝ) * (640000 : ℝ) *
               ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
                 (((n : ℝ) ^ 3) * Real.log (n : ℝ))) * egloScaleB n m) := by
          field_simp [hnPos.ne', hLogPos.ne']
  exact le_trans hStep0 (mul_le_mul_of_nonneg_right (add_le_add hAreaTot hFluctTot) hq3NN)

end NoThreeInLine.Closure

