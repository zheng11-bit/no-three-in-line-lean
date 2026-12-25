import NoThreeInLine.DEM.SubLemmas
import NoThreeInLine.Closure.ConcreteStkDriftPart1
import NoThreeInLine.Closure.ConcreteStkDriftPart2

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

set_option maxHeartbeats 10500000 in
lemma stkP3_stkRes_outer_pieceB_alg_p3
    {n L M_poly Mfac : ℕ} (hn3 : 3 ≤ n)
    (hMp2 : 2 ≤ M_poly) (hMp3M2 : 3 * Mfac + 2 ≤ M_poly) (hMp17 : 17 ≤ M_poly)
    {c0 eta1 Bstk C_B3 C_amp C_geo1 c_Q C_crush eJ G_B fvM W_B3 F_bar W_bar
      v0 v0Ex w0 vR vREx w_tail w_tail_base ampR0 ampSuf ampProdR qSlEnd N_end S_card sigEnd : ℝ}
    (hC0Pos : 0 < c0) (hEta1Pos : 0 < eta1) (hBstkPos : 0 < Bstk)
    (hCB3Pos : 0 < C_B3) (hCampPos : 0 < C_amp) (hCgeo1_0 : 0 ≤ C_geo1)
    (hcQ0 : 0 ≤ c_Q) (hCcrushPos : 0 < C_crush)
    (hEPos : 0 < eJ) (hEUp : eJ ≤ (n : ℝ) ^ (-(eta1 / 8))) (hELe1 : eJ ≤ 1)
    (hGBEq : G_B = C_geo1 + 1000 * (n : ℝ) ^ (eta1 / 3200) * Real.log (n : ℝ))
    (hGBPos : 0 < G_B)
    (hFVM_eq : fvM = (egloL n) ^ 15 * eJ)
    (hWB3Eq : W_B3 = C_B3 * (Bstk ^ L * fvM) * (Real.log (n : ℝ) / (n : ℝ)))
    (hFBarEq : F_bar = fvM * vREx)
    (hWBarPos : 0 < W_bar) (hFBarNN : 0 ≤ F_bar)
    (hv0NN : 0 ≤ v0) (hv0ExNN : 0 ≤ v0Ex) (hw0NN : 0 ≤ w0) (hvRNN : 0 ≤ vR)
    (hwTailNN : 0 ≤ w_tail) (hwTailBaseNN : 0 ≤ w_tail_base)
    (hAmpR0NN : 0 ≤ ampR0) (hAmpSufNN : 0 ≤ ampSuf) (hAmpGe1 : 1 ≤ ampProdR)
    (hqSlEndPos : 0 < qSlEnd) (hNendNN : 0 ≤ N_end) (hNendLeN2 : N_end ≤ (n : ℝ) ^ 2)
    (hScardNN : 0 ≤ S_card) (hSigNN : 0 ≤ sigEnd) (hSigLe1 : sigEnd ≤ 1)
    (hSendCardLe : S_card ≤ N_end * sigEnd * qSlEnd + 3 * c_Q * eJ ^ ((6 : ℝ) / 5) * N_end * qSlEnd)
    (hExactProdLe : v0Ex * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * w_tail * (sigEnd * qSlEnd) ≤ vREx)
    (hR0ExLeAmp : v0Ex ≤ ampR0 * v0)
    (hR0WLeAmp : w0 ≤ C_amp * (egloL n) ^ 15 * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampR0 * v0)
    (hwTailLeAmp : w_tail ≤ ampSuf * w_tail_base)
    (hAmpProdSplit : ampR0 * ampSuf ≤ ampProdR)
    (hBaseProdLe : v0 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * w_tail_base * qSlEnd ≤ vR)
    (hWBarGeAmp : (egloL n) ^ 15 * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampProdR * vR ≤ W_bar)
    (hCampE99 : 2 * C_amp * (n : ℝ) ^ (-(99 / 800 : ℝ) * eta1) ≤ 1)
    (hT2LeCrush : (4 * C_B3 * Bstk ^ L * (C_geo1 + 1000) * (1 + C_amp) * (1 + 3 * c_Q) + 1) * 16 ≤ C_crush)
    (hCrush : C_crush * (egloL n) ^ M_poly * (n : ℝ) ^ (-(eta1 / 1600)) ≤ (1 / 256 : ℝ) * c0) :
    (2 * v0Ex + 2 * w0) * S_card *
      (W_B3 * (eJ ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail +
        2 * C_amp * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampSuf *
          G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base)) ≤
      (1 / 256 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnGe1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 3) hn3)
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one hn3
  have hLPos : 0 < egloL n := lt_of_lt_of_le zero_lt_one hLGe1
  have hLMfacPos : 0 < (egloL n) ^ (-(3 * (Mfac : ℝ))) := Real.rpow_pos_of_pos hLPos _
  have hFVM_pos : 0 < fvM := by rw [hFVM_eq]; positivity
  have hWB3Pos : 0 < W_B3 := by rw [hWB3Eq]; positivity
  have hDropN : N_end * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) ≤ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L := by
    rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hnPos), mul_comm (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L)]
    exact mul_le_mul_of_nonneg_right hNendLeN2 (by positivity)
  have hGBLe : G_B ≤ (C_geo1 + 1000) * (n : ℝ) ^ (eta1 / 3200) * (egloL n) ^ 2 := by
    have hN1 : (1 : ℝ) ≤ (n : ℝ) ^ (eta1 / 3200) := Real.one_le_rpow hnGe1R (by positivity)
    have hLogEq : Real.log (n : ℝ) = (egloL n) ^ 2 := (Real.sq_sqrt hLogPos.le).symm
    have hL2Ge1 : (1 : ℝ) ≤ (egloL n) ^ 2 := one_le_pow₀ hLGe1
    rw [hGBEq, hLogEq]
    have hC1 : C_geo1 ≤ C_geo1 * ((n : ℝ) ^ (eta1 / 3200) * (egloL n) ^ 2) :=
      le_mul_of_one_le_right hCgeo1_0 (one_le_mul_of_one_le_of_one_le hN1 hL2Ge1)
    have hEq : (C_geo1 + 1000) * (n : ℝ) ^ (eta1 / 3200) * (egloL n) ^ 2 =
        C_geo1 * ((n : ℝ) ^ (eta1 / 3200) * (egloL n) ^ 2) + 1000 * (n : ℝ) ^ (eta1 / 3200) * (egloL n) ^ 2 := by ring
    linarith only [hC1, hEq]
  have hEPow100 : eJ ^ ((1 : ℝ) / 100) ≤ (n : ℝ) ^ (-(eta1 / 800)) := by
    have h1 := Real.rpow_le_rpow hEPos.le hEUp (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rwa [← Real.rpow_mul hnPos.le, show -(eta1 / 8) * ((1 : ℝ) / 100) = -(eta1 / 800) by ring] at h1
  have hCombDec : eJ ^ ((1 : ℝ) / 100) * (n : ℝ) ^ (eta1 / 3200) ≤ (n : ℝ) ^ (-(eta1 / 1600)) := by
    calc _ ≤ (n : ℝ) ^ (-(eta1 / 800)) * (n : ℝ) ^ (eta1 / 3200) := mul_le_mul_of_nonneg_right hEPow100 (Real.rpow_nonneg hnPos.le _)
      _ = (n : ℝ) ^ (-(eta1 / 800) + eta1 / 3200) := (Real.rpow_add hnPos _ _).symm
      _ ≤ (n : ℝ) ^ (-(eta1 / 1600)) := Real.rpow_le_rpow_of_exponent_le hnGe1R (by linarith only [hEta1Pos])
  have hE100GB : eJ ^ ((1 : ℝ) / 100) * G_B ≤ (C_geo1 + 1000) * (egloL n) ^ 2 * (n : ℝ) ^ (-(eta1 / 1600)) := by
    have hA := mul_le_mul_of_nonneg_left hGBLe (Real.rpow_nonneg hEPos.le ((1 : ℝ) / 100))
    have hB : eJ ^ ((1 : ℝ) / 100) * ((C_geo1 + 1000) * (n : ℝ) ^ (eta1 / 3200) * (egloL n) ^ 2) ≤
        (C_geo1 + 1000) * (egloL n) ^ 2 * (n : ℝ) ^ (-(eta1 / 1600)) :=
      (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hCombDec (show 0 ≤ (C_geo1 + 1000) * (egloL n) ^ 2 by positivity)).trans_eq (by ring))
    exact le_trans hA hB
  have hE65Le1 : eJ ^ ((6 : ℝ) / 5) ≤ 1 := Real.rpow_le_one hEPos.le hELe1 (by norm_num)
  have hSendCr : S_card ≤ (1 + 3 * c_Q) * (n : ℝ) ^ 2 * qSlEnd := by
    have h1 : N_end * sigEnd * qSlEnd ≤ (n : ℝ) ^ 2 * qSlEnd :=
      mul_le_mul_of_nonneg_right (le_trans (mul_le_of_le_one_right hNendNN hSigLe1) hNendLeN2) hqSlEndPos.le
    have h2 : 3 * c_Q * eJ ^ ((6 : ℝ) / 5) * N_end * qSlEnd ≤ 3 * c_Q * (n : ℝ) ^ 2 * qSlEnd := by
      have hA := mul_le_mul_of_nonneg_left hE65Le1 (by positivity : 0 ≤ 3 * c_Q)
      have hB := mul_le_mul hA hNendLeN2 hNendNN (by positivity)
      exact (mul_le_mul_of_nonneg_right hB hqSlEndPos.le).trans_eq (by ring)
    have hEqS : (1 + 3 * c_Q) * (n : ℝ) ^ 2 * qSlEnd = (n : ℝ) ^ 2 * qSlEnd + 3 * c_Q * (n : ℝ) ^ 2 * qSlEnd := by ring
    linarith only [hSendCardLe, h1, h2, hEqS]
  have hVScExTerm : (2 * v0Ex) * S_card *
      (W_B3 * (eJ ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail)) ≤
      (1 / 512 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar) := by
    have hMainS : (2 * v0Ex) * (N_end * sigEnd * qSlEnd) *
        (W_B3 * (eJ ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail)) ≤
        (1 / 1024 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * F_bar := by
      have hProd : v0Ex * (N_end * sigEnd * qSlEnd) * ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail) ≤ vREx := by
        calc _ = (N_end * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2))) * (v0Ex * (sigEnd * qSlEnd) * w_tail) := by ring
          _ ≤ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * (v0Ex * (sigEnd * qSlEnd) * w_tail) :=
                mul_le_mul_of_nonneg_right hDropN (by positivity)
          _ = v0Ex * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * w_tail * (sigEnd * qSlEnd) := by ring
          _ ≤ vREx := hExactProdLe
      have hCoeff : 2 * C_B3 * Bstk ^ L * (eJ ^ ((1 : ℝ) / 100) * G_B) ≤ (1 / 1024 : ℝ) * c0 := by
        have h1 : 2 * C_B3 * Bstk ^ L * (eJ ^ ((1 : ℝ) / 100) * G_B) ≤
            (2 * C_B3 * Bstk ^ L * (C_geo1 + 1000)) * (egloL n) ^ 2 * (n : ℝ) ^ (-(eta1 / 1600)) :=
          (mul_le_mul_of_nonneg_left hE100GB (by positivity : 0 ≤ 2 * C_B3 * Bstk ^ L)).trans_eq (by ring)
        have hCC : 4 * (2 * C_B3 * Bstk ^ L * (C_geo1 + 1000)) ≤ C_crush := by
          have hX0 : 0 ≤ 4 * C_B3 * Bstk ^ L * (C_geo1 + 1000) := by positivity
          have hX1 : 4 * C_B3 * Bstk ^ L * (C_geo1 + 1000) ≤
              4 * C_B3 * Bstk ^ L * (C_geo1 + 1000) * (1 + C_amp) * (1 + 3 * c_Q) :=
            le_trans (le_mul_of_one_le_right hX0 (by linarith only [hCampPos])) (le_mul_of_one_le_right (by positivity) (by linarith only [hcQ0]))
          have hEqX : 4 * (2 * C_B3 * Bstk ^ L * (C_geo1 + 1000)) = 2 * (4 * C_B3 * Bstk ^ L * (C_geo1 + 1000)) := by ring
          linarith only [hEqX, hX0, hX1, hT2LeCrush]
        have hL1 : (egloL n) ^ 2 ≤ (egloL n) ^ M_poly := pow_le_pow_right₀ hLGe1 hMp2
        have h2 : 4 * ((2 * C_B3 * Bstk ^ L * (C_geo1 + 1000)) * (egloL n) ^ 2 * (n : ℝ) ^ (-(eta1 / 1600))) ≤ (1 / 256 : ℝ) * c0 :=
          (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (mul_le_mul hCC hL1 (sq_nonneg (egloL n)) hCcrushPos.le) (Real.rpow_nonneg hnPos.le _)).trans hCrush)
        linarith only [h1, h2]
      have hEqL : (2 * v0Ex) * (N_end * sigEnd * qSlEnd) *
          (W_B3 * (eJ ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail)) =
          (2 * C_B3 * Bstk ^ L * (eJ ^ ((1 : ℝ) / 100) * G_B)) * (Real.log (n : ℝ) / (n : ℝ)) * fvM *
          (v0Ex * (N_end * sigEnd * qSlEnd) * ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail)) := by
        rw [hWB3Eq]; ring
      rw [hEqL]
      calc _ ≤ ((1 / 1024 : ℝ) * c0) * (Real.log (n : ℝ) / (n : ℝ)) * fvM * vREx :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (by positivity)) hFVM_pos.le) hProd (by positivity) (by positivity)
        _ = (1 / 1024 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * F_bar := by rw [hFBarEq]; ring
    have hErrS : (2 * v0Ex) * (3 * c_Q * eJ ^ ((6 : ℝ) / 5) * N_end * qSlEnd) *
        (W_B3 * (eJ ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail)) ≤
        (1 / 1024 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (2 * W_bar) := by
      have hBase : v0Ex * (N_end * qSlEnd) * ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail) ≤ ampProdR * vR := by
        calc _ = (N_end * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2))) * (v0Ex * w_tail * qSlEnd) := by ring
          _ ≤ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * ((ampR0 * v0) * (ampSuf * w_tail_base) * qSlEnd) :=
                mul_le_mul hDropN (mul_le_mul_of_nonneg_right (mul_le_mul hR0ExLeAmp hwTailLeAmp hwTailNN (by positivity)) hqSlEndPos.le) (by positivity) (by positivity)
          _ = (ampR0 * ampSuf) * (v0 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * w_tail_base * qSlEnd) := by ring
          _ ≤ ampProdR * vR := mul_le_mul hAmpProdSplit hBaseProdLe (by positivity) (by linarith only [hAmpGe1])
      have hPowInv : (egloL n) ^ (3 * Mfac) * ((egloL n) ^ 15 * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ)))) = (egloL n) ^ 15 * eJ := by
        have h1 : (egloL n) ^ (3 * Mfac) * (egloL n) ^ (-(3 * (Mfac : ℝ))) = 1 := by
          rw [← Real.rpow_natCast (egloL n) (3 * Mfac), ← Real.rpow_add hLPos]; push_cast; simp
        calc _ = ((egloL n) ^ (3 * Mfac) * (egloL n) ^ (-(3 * (Mfac : ℝ)))) * ((egloL n) ^ 15 * eJ) := by ring
          _ = _ := by rw [h1, one_mul]
      have hWStep : (egloL n) ^ 15 * eJ * (ampProdR * vR) ≤ (egloL n) ^ (3 * Mfac) * W_bar := by
        have hM := mul_le_mul_of_nonneg_left hWBarGeAmp (show 0 ≤ (egloL n) ^ (3 * Mfac) by positivity)
        have hEq : (egloL n) ^ (3 * Mfac) * ((egloL n) ^ 15 * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampProdR * vR) =
            (egloL n) ^ 15 * eJ * (ampProdR * vR) := by
          calc _ = ((egloL n) ^ (3 * Mfac) * ((egloL n) ^ 15 * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))))) * (ampProdR * vR) := by ring
            _ = _ := by rw [hPowInv]
        exact hEq ▸ hM
      have hCoeff : 6 * c_Q * C_B3 * Bstk ^ L * (eJ ^ ((1 : ℝ) / 100) * G_B) * (egloL n) ^ (3 * Mfac) ≤ (1 / 512 : ℝ) * c0 := by
        have h1 : 6 * c_Q * C_B3 * Bstk ^ L * (eJ ^ ((1 : ℝ) / 100) * G_B) * (egloL n) ^ (3 * Mfac) ≤
            (6 * c_Q * C_B3 * Bstk ^ L * (C_geo1 + 1000)) * ((egloL n) ^ (3 * Mfac) * (egloL n) ^ 2) * (n : ℝ) ^ (-(eta1 / 1600)) :=
          (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE100GB (by positivity : 0 ≤ 6 * c_Q * C_B3 * Bstk ^ L)) (by positivity : 0 ≤ (egloL n) ^ (3 * Mfac))).trans_eq (by ring))
        have hL1 : (egloL n) ^ (3 * Mfac) * (egloL n) ^ 2 ≤ (egloL n) ^ M_poly := by
          rw [← pow_add]; exact pow_le_pow_right₀ hLGe1 hMp3M2
        have hCC : 2 * (6 * c_Q * C_B3 * Bstk ^ L * (C_geo1 + 1000)) ≤ C_crush := by
          have hX0 : 0 ≤ 4 * C_B3 * Bstk ^ L * (C_geo1 + 1000) := by positivity
          have h1' : 4 * C_B3 * Bstk ^ L * (C_geo1 + 1000) * (3 * c_Q) ≤ 4 * C_B3 * Bstk ^ L * (C_geo1 + 1000) * (1 + 3 * c_Q) :=
            mul_le_mul_of_nonneg_left (by linarith only []) hX0
          have h2' : 4 * C_B3 * Bstk ^ L * (C_geo1 + 1000) * (1 + 3 * c_Q) ≤ 4 * C_B3 * Bstk ^ L * (C_geo1 + 1000) * (1 + C_amp) * (1 + 3 * c_Q) :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hX0 (by linarith only [hCampPos])) (by linarith only [hcQ0])
          have h3' : 0 ≤ 4 * C_B3 * Bstk ^ L * (C_geo1 + 1000) * (1 + C_amp) * (1 + 3 * c_Q) := by positivity
          have hEqCC : 2 * (6 * c_Q * C_B3 * Bstk ^ L * (C_geo1 + 1000)) = 4 * C_B3 * Bstk ^ L * (C_geo1 + 1000) * (3 * c_Q) := by ring
          linarith only [hEqCC, h1', h2', h3', hT2LeCrush]
        have h2 : 2 * ((6 * c_Q * C_B3 * Bstk ^ L * (C_geo1 + 1000)) * ((egloL n) ^ (3 * Mfac) * (egloL n) ^ 2) * (n : ℝ) ^ (-(eta1 / 1600))) ≤ (1 / 256 : ℝ) * c0 :=
          (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (mul_le_mul hCC hL1 (by positivity) hCcrushPos.le) (Real.rpow_nonneg hnPos.le _)).trans hCrush)
        linarith only [h1, h2]
      have hEqL : (2 * v0Ex) * (3 * c_Q * eJ ^ ((6 : ℝ) / 5) * N_end * qSlEnd) *
          (W_B3 * (eJ ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail)) =
          eJ ^ ((6 : ℝ) / 5) * (6 * c_Q * C_B3 * Bstk ^ L * (eJ ^ ((1 : ℝ) / 100) * G_B)) * (Real.log (n : ℝ) / (n : ℝ)) *
          ((egloL n) ^ 15 * eJ * (v0Ex * (N_end * qSlEnd) * ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail))) := by
        rw [hWB3Eq, hFVM_eq]; ring
      rw [hEqL]
      have hStep1 : (egloL n) ^ 15 * eJ * (v0Ex * (N_end * qSlEnd) * ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail)) ≤
          (egloL n) ^ (3 * Mfac) * W_bar :=
        le_trans (mul_le_mul_of_nonneg_left hBase (by positivity)) hWStep
      have hNN1 : 0 ≤ 6 * c_Q * C_B3 * Bstk ^ L * (eJ ^ ((1 : ℝ) / 100) * G_B) := by positivity
      have hA := mul_le_mul_of_nonneg_right hE65Le1 hNN1
      have hB := mul_le_mul_of_nonneg_right hA (show 0 ≤ Real.log (n : ℝ) / (n : ℝ) by positivity)
      calc _ ≤ 1 * (6 * c_Q * C_B3 * Bstk ^ L * (eJ ^ ((1 : ℝ) / 100) * G_B)) * (Real.log (n : ℝ) / (n : ℝ)) * ((egloL n) ^ (3 * Mfac) * W_bar) :=
            mul_le_mul hB hStep1 (by positivity) (by positivity)
        _ = (6 * c_Q * C_B3 * Bstk ^ L * (eJ ^ ((1 : ℝ) / 100) * G_B) * (egloL n) ^ (3 * Mfac)) * (Real.log (n : ℝ) / (n : ℝ)) * W_bar := by ring
        _ ≤ ((1 / 512 : ℝ) * c0) * (Real.log (n : ℝ) / (n : ℝ)) * W_bar :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (by positivity)) hWBarPos.le
        _ = _ := by ring
    have h0 : 0 ≤ (2 * v0Ex) * (W_B3 * (eJ ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail)) := by positivity
    have hSub := mul_le_mul_of_nonneg_right hSendCardLe h0
    have hSub' : (2 * v0Ex) * S_card * (W_B3 * (eJ ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail)) ≤
        (2 * v0Ex) * (N_end * sigEnd * qSlEnd) * (W_B3 * (eJ ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail)) +
        (2 * v0Ex) * (3 * c_Q * eJ ^ ((6 : ℝ) / 5) * N_end * qSlEnd) * (W_B3 * (eJ ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail)) :=
      le_trans (le_of_eq (by ring)) (le_trans hSub (le_of_eq (by ring)))
    have hNNF : 0 ≤ c0 * (Real.log (n : ℝ) / (n : ℝ)) * F_bar := by positivity
    have hNNW : 0 ≤ c0 * (Real.log (n : ℝ) / (n : ℝ)) * (2 * W_bar) := by positivity
    have hEqR : (1 / 512 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar) -
        ((1 / 1024 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * F_bar +
         (1 / 1024 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (2 * W_bar)) =
        (1 / 1024 : ℝ) * (c0 * (Real.log (n : ℝ) / (n : ℝ)) * F_bar) +
        (1 / 1024 : ℝ) * (c0 * (Real.log (n : ℝ) / (n : ℝ)) * (2 * W_bar)) := by ring
    linarith only [hSub', hMainS, hErrS, hNNF, hNNW, hEqR]
  have hWRest :
      ((2 * v0Ex) * S_card *
        (W_B3 * (2 * C_amp * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampSuf *
          G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base))) +
      ((2 * w0) * S_card *
        (W_B3 * (eJ ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail +
          2 * C_amp * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampSuf *
            G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base))) ≤
      (1 / 512 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (2 * W_bar) := by
    have hELe : eJ ≤ eJ ^ ((1 : ℝ) / 100) := by
      conv_lhs => rw [← Real.rpow_one eJ]
      exact Real.rpow_le_rpow_of_exponent_ge hEPos hELe1 (by norm_num)
    have hLMLe1 : (egloL n) ^ (-(3 * (Mfac : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hLGe1 (neg_nonpos.mpr (by positivity))
    have hProdAmp : ampR0 * v0 * ((n : ℝ) ^ 2 * qSlEnd) *
        (ampSuf * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base) ≤ ampProdR * vR := by
      have hCancel : (n : ℝ) ^ 2 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) = ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L := by
        field_simp [hnPos.ne']
      calc _ = (ampR0 * ampSuf) * (v0 * ((n : ℝ) ^ 2 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2))) * w_tail_base * qSlEnd) := by ring
        _ = (ampR0 * ampSuf) * (v0 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * w_tail_base * qSlEnd) := by rw [hCancel]
        _ ≤ ampProdR * vR := mul_le_mul hAmpProdSplit hBaseProdLe (by positivity) (by linarith only [hAmpGe1])
    have hStep2W : (egloL n) ^ 15 * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) *
        (ampR0 * v0 * ((n : ℝ) ^ 2 * qSlEnd) *
          (ampSuf * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base)) ≤ W_bar :=
      le_trans (mul_le_mul_of_nonneg_left hProdAmp (by positivity)) ((le_of_eq (by ring)).trans hWBarGeAmp)
    have hS1 : (2 * v0Ex) * S_card *
        (W_B3 * (2 * C_amp * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampSuf *
          G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base)) ≤
        (4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (eJ ^ ((1 : ℝ) / 100) * G_B)) * (Real.log (n : ℝ) / (n : ℝ)) * W_bar := by
      have hStep1 : (2 * v0Ex) * S_card *
          (W_B3 * (2 * C_amp * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampSuf *
            G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base)) ≤
          (4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (eJ * G_B)) * (Real.log (n : ℝ) / (n : ℝ)) *
          ((egloL n) ^ 15 * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) *
            (ampR0 * v0 * ((n : ℝ) ^ 2 * qSlEnd) *
              (ampSuf * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base))) := by
        have hA := mul_le_mul (mul_le_mul_of_nonneg_left hR0ExLeAmp zero_le_two) hSendCr hScardNN (by positivity)
        have hB := mul_le_mul_of_nonneg_right hA (show 0 ≤ W_B3 * (2 * C_amp * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampSuf * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base) by positivity)
        have hEqR : (2 * (ampR0 * v0)) * ((1 + 3 * c_Q) * (n : ℝ) ^ 2 * qSlEnd) *
            (W_B3 * (2 * C_amp * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampSuf * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base)) =
            (4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (eJ * G_B)) * (Real.log (n : ℝ) / (n : ℝ)) *
            ((egloL n) ^ 15 * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) *
              (ampR0 * v0 * ((n : ℝ) ^ 2 * qSlEnd) *
                (ampSuf * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base))) := by
          rw [hWB3Eq, hFVM_eq]; ring
        linarith only [hB, hEqR]
      have hStep3 : eJ * G_B ≤ eJ ^ ((1 : ℝ) / 100) * G_B := mul_le_mul_of_nonneg_right hELe hGBPos.le
      exact le_trans hStep1 (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hStep3 (by positivity : 0 ≤ 4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q))) (by positivity)) hStep2W (by positivity) (by positivity))
    have hS2 : (2 * w0) * S_card *
        (W_B3 * (eJ ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail +
          2 * C_amp * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampSuf *
            G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base)) ≤
        (4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (egloL n) ^ 15 * (eJ ^ ((1 : ℝ) / 100) * G_B)) * (Real.log (n : ℝ) / (n : ℝ)) * W_bar := by
      have hCampELe : 2 * C_amp * eJ ≤ eJ ^ ((1 : ℝ) / 100) := by
        have hSplit : eJ = eJ ^ ((99 : ℝ) / 100) * eJ ^ ((1 : ℝ) / 100) := by
          rw [← Real.rpow_add hEPos]; norm_num
        have h99 : eJ ^ ((99 : ℝ) / 100) ≤ (n : ℝ) ^ (-(99 / 800 : ℝ) * eta1) := by
          have h1 := Real.rpow_le_rpow hEPos.le hEUp (by norm_num : (0 : ℝ) ≤ 99 / 100)
          rwa [← Real.rpow_mul hnPos.le, show -(eta1 / 8) * ((99 : ℝ) / 100) = -(99 / 800 : ℝ) * eta1 by ring] at h1
        have h2 : 2 * C_amp * eJ ^ ((99 : ℝ) / 100) ≤ 1 :=
          le_trans (mul_le_mul_of_nonneg_left h99 (by positivity)) hCampE99
        conv_lhs => rw [hSplit, ← mul_assoc]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hEPos.le ((1 : ℝ) / 100)) h2
      have hInLe : eJ ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail +
          2 * C_amp * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampSuf *
            G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base ≤
          2 * (eJ ^ ((1 : ℝ) / 100) * G_B) * (ampSuf * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base) := by
        have h1 : eJ ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail ≤
            (eJ ^ ((1 : ℝ) / 100) * G_B) * (ampSuf * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base) :=
          (mul_le_mul_of_nonneg_left hwTailLeAmp (by positivity : 0 ≤ eJ ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)))).trans_eq (by ring)
        have h2 : 2 * C_amp * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) ≤ eJ ^ ((1 : ℝ) / 100) :=
          le_trans (mul_le_of_le_one_right (by positivity) hLMLe1) hCampELe
        have h3 : 2 * C_amp * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampSuf *
              G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base ≤
            (eJ ^ ((1 : ℝ) / 100) * G_B) * (ampSuf * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base) := by
          calc _ = (2 * C_amp * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ)))) * (ampSuf * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base) := by ring
            _ ≤ eJ ^ ((1 : ℝ) / 100) * (ampSuf * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base) :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = _ := by ring
        exact (add_le_add h1 h3).trans_eq (by ring)
      have hA := mul_le_mul (mul_le_mul_of_nonneg_left hR0WLeAmp zero_le_two) hSendCr hScardNN (by positivity)
      have hB := mul_le_mul hA (mul_le_mul_of_nonneg_left hInLe hWB3Pos.le) (by positivity) (by positivity)
      have hW3 : W_B3 ≤ C_B3 * Bstk ^ L * (egloL n) ^ 15 * (Real.log (n : ℝ) / (n : ℝ)) := by
        rw [hWB3Eq, hFVM_eq]
        have hM1 := mul_le_mul_of_nonneg_left hELe1 (by positivity : 0 ≤ C_B3 * (egloL n) ^ 15 * Bstk ^ L)
        exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hM1 (by positivity : 0 ≤ Real.log (n : ℝ) / (n : ℝ))).trans_eq (by ring))
      have hEqR : (2 * (C_amp * (egloL n) ^ 15 * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampR0 * v0)) *
          ((1 + 3 * c_Q) * (n : ℝ) ^ 2 * qSlEnd) * (W_B3 * (2 * (eJ ^ ((1 : ℝ) / 100) * G_B) *
            (ampSuf * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base))) =
          (4 * C_amp * (1 + 3 * c_Q) * (eJ ^ ((1 : ℝ) / 100) * G_B)) * W_B3 *
          ((egloL n) ^ 15 * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) *
            (ampR0 * v0 * ((n : ℝ) ^ 2 * qSlEnd) *
              (ampSuf * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base))) := by ring
      rw [hEqR] at hB
      have hFin := le_trans hB (mul_le_mul (mul_le_mul_of_nonneg_left hW3 (by positivity)) hStep2W (by positivity) (by positivity))
      exact hFin.trans_eq (by ring)
    have hTwo : 4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (eJ ^ ((1 : ℝ) / 100) * G_B) +
        4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (egloL n) ^ 15 * (eJ ^ ((1 : ℝ) / 100) * G_B) ≤ (1 / 256 : ℝ) * c0 := by
      have hL15Ge1 : (1 : ℝ) ≤ (egloL n) ^ 15 := one_le_pow₀ hLGe1
      have hComb1 : 4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (eJ ^ ((1 : ℝ) / 100) * G_B) +
          4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (egloL n) ^ 15 * (eJ ^ ((1 : ℝ) / 100) * G_B) ≤
          (8 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (C_geo1 + 1000)) * ((egloL n) ^ 15 * (egloL n) ^ 2) * (n : ℝ) ^ (-(eta1 / 1600)) := by
        have hPre0 : 0 ≤ 4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) := by positivity
        have hStep1 : 4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (eJ ^ ((1 : ℝ) / 100) * G_B) ≤
            4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * ((egloL n) ^ 15 * (eJ ^ ((1 : ℝ) / 100) * G_B)) :=
          (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL15Ge1 (by positivity : 0 ≤ eJ ^ ((1 : ℝ) / 100) * G_B)) hPre0)
        have hStep2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE100GB (by positivity : 0 ≤ (egloL n) ^ 15)) (show 0 ≤ 8 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) by positivity)
        have hL1 : 4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (eJ ^ ((1 : ℝ) / 100) * G_B) +
            4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (egloL n) ^ 15 * (eJ ^ ((1 : ℝ) / 100) * G_B) ≤
            8 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * ((egloL n) ^ 15 * (eJ ^ ((1 : ℝ) / 100) * G_B)) := by
          calc _ ≤ 4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * ((egloL n) ^ 15 * (eJ ^ ((1 : ℝ) / 100) * G_B)) +
                  4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (egloL n) ^ 15 * (eJ ^ ((1 : ℝ) / 100) * G_B) :=
                add_le_add hStep1 le_rfl
            _ = _ := by ring
        exact le_trans hL1 (hStep2.trans_eq (by ring))
      have hL16 : (egloL n) ^ 15 * (egloL n) ^ 2 ≤ (egloL n) ^ M_poly := by
        rw [← pow_add]; exact pow_le_pow_right₀ hLGe1 hMp17
      have hCC : 8 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (C_geo1 + 1000) ≤ C_crush := by
        have h1 : 4 * C_B3 * Bstk ^ L * (C_geo1 + 1000) * C_amp * (1 + 3 * c_Q) ≤
            4 * C_B3 * Bstk ^ L * (C_geo1 + 1000) * (1 + C_amp) * (1 + 3 * c_Q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only []) (by positivity)) (by linarith only [hcQ0])
        have h2 : 0 ≤ 4 * C_B3 * Bstk ^ L * (C_geo1 + 1000) * (1 + C_amp) * (1 + 3 * c_Q) := by positivity
        have hEqCC : 8 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (C_geo1 + 1000) =
            2 * (4 * C_B3 * Bstk ^ L * (C_geo1 + 1000) * C_amp * (1 + 3 * c_Q)) := by ring
        linarith only [hEqCC, h1, h2, hT2LeCrush]
      calc _ ≤ (8 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (C_geo1 + 1000)) * ((egloL n) ^ 15 * (egloL n) ^ 2) * (n : ℝ) ^ (-(eta1 / 1600)) := hComb1
        _ ≤ C_crush * (egloL n) ^ M_poly * (n : ℝ) ^ (-(eta1 / 1600)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hCC hL16 (by positivity) hCcrushPos.le) (Real.rpow_nonneg hnPos.le _)
        _ ≤ (1 / 256 : ℝ) * c0 := hCrush
    have hMulW := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTwo (show 0 ≤ Real.log (n : ℝ) / (n : ℝ) by positivity)) hWBarPos.le
    calc _ ≤ (4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (eJ ^ ((1 : ℝ) / 100) * G_B)) * (Real.log (n : ℝ) / (n : ℝ)) * W_bar +
            (4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (egloL n) ^ 15 * (eJ ^ ((1 : ℝ) / 100) * G_B)) * (Real.log (n : ℝ) / (n : ℝ)) * W_bar :=
          add_le_add hS1 hS2
      _ = (4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (eJ ^ ((1 : ℝ) / 100) * G_B) +
            4 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * (egloL n) ^ 15 * (eJ ^ ((1 : ℝ) / 100) * G_B)) *
            (Real.log (n : ℝ) / (n : ℝ)) * W_bar := by ring
      _ ≤ (1 / 256 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * W_bar := hMulW
      _ = _ := by ring
  have hSplit : (2 * v0Ex + 2 * w0) * S_card *
      (W_B3 * (eJ ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail +
        2 * C_amp * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampSuf *
          G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base)) =
      (2 * v0Ex) * S_card * (W_B3 * (eJ ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail)) +
      (((2 * v0Ex) * S_card *
        (W_B3 * (2 * C_amp * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampSuf *
          G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base))) +
      ((2 * w0) * S_card *
        (W_B3 * (eJ ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail +
          2 * C_amp * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampSuf *
            G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base)))) := by ring
  have hNNF : 0 ≤ c0 * (Real.log (n : ℝ) / (n : ℝ)) * F_bar := by positivity
  have hSumR : (1 / 256 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar) -
      ((1 / 512 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar) +
       (1 / 512 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (2 * W_bar)) =
      (1 / 512 : ℝ) * (c0 * (Real.log (n : ℝ) / (n : ℝ)) * F_bar) := by ring
  linarith only [hSplit, hVScExTerm, hWRest, hNNF, hSumR]

set_option maxHeartbeats 10500000 in
lemma stkP3_stkRes_outer_pieceCD_alg_p3
    {n L M_poly Mfac D₀ RB2 : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2)
    (hMp3M2 : 3 * Mfac + 2 ≤ M_poly) (hMp15 : 15 ≤ M_poly)
    {c0 eta1 eps0 Bstk C_B3 C_amp C_geo1 C_glueC c_Q C_crush C_F0 C_osc K_ref c_beta
      αDeriv areaErr ε_arith eJ fvM W_B3 F_bar W_bar v0 v0Ex w0 vR vREx
      w_tail w_tail_base ampR0 ampSuf ampProdR qSlEnd N_end S_card sigEnd
      smoothFac ε_area osc_alpha Err_fourier : ℝ}
    (hC0Pos : 0 < c0) (hEta1Pos : 0 < eta1) (hEta1Lt7 : eta1 < 1 / 7)
    (hEta1LeEps0 : eta1 ≤ eps0) (hEps0Pos : 0 < eps0)
    (hBstkPos : 0 < Bstk) (hBstkGe1 : 1 ≤ Bstk ^ L)
    (hCB3Pos : 0 < C_B3) (hCampPos : 0 < C_amp) (hCgeo1_0 : 0 ≤ C_geo1) (hCglueC0 : 0 ≤ C_glueC)
    (hcQ0 : 0 ≤ c_Q) (hCcrushPos : 0 < C_crush)
    (hCF0_0 : 0 ≤ C_F0) (hCosc0 : 0 ≤ C_osc) (hKref0 : 0 ≤ K_ref) (hcBetaPos : 0 < c_beta)
    (hαDeriv0 : 0 ≤ αDeriv) (hAreaErr0 : 0 ≤ areaErr) (hε0 : 0 ≤ ε_arith)
    (hEPos : 0 < eJ) (hELo : (n : ℝ) ^ (-(eta1 / 4)) ≤ eJ) (hEUp : eJ ≤ (n : ℝ) ^ (-(eta1 / 8))) (hELe1 : eJ ≤ 1)
    (hFVM_eq : fvM = (egloL n) ^ 15 * eJ)
    (hWB3Eq : W_B3 = C_B3 * (Bstk ^ L * fvM) * (Real.log (n : ℝ) / (n : ℝ)))
    (hFBarEq : F_bar = fvM * vREx)
    (hWBarPos : 0 < W_bar) (hFBarNN : 0 ≤ F_bar)
    (hv0NN : 0 ≤ v0) (hv0ExNN : 0 ≤ v0Ex) (hw0NN : 0 ≤ w0) (hvRNN : 0 ≤ vR)
    (hwTailNN : 0 ≤ w_tail) (hwTailBaseNN : 0 ≤ w_tail_base)
    (hAmpR0NN : 0 ≤ ampR0) (hAmpSufNN : 0 ≤ ampSuf) (hAmpGe1 : 1 ≤ ampProdR)
    (hqSlEndPos : 0 < qSlEnd) (hQEndLo : (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * eps0)) ≤ qSlEnd)
    (hNendNN : 0 ≤ N_end) (hNendLeN2 : N_end ≤ (n : ℝ) ^ 2)
    (hScardNN : 0 ≤ S_card) (hSigNN : 0 ≤ sigEnd) (hSigLe1 : sigEnd ≤ 1)
    (hSmoothEq : smoothFac = (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_glueC * (2 : ℝ) ^ L / (RB2 : ℝ))
    (hAreaEq : ε_area = areaErr / (n : ℝ))
    (hOscBd : osc_alpha ≤ C_osc * (egloL n) ^ 2 * (n : ℝ) ^ (-(eta1 / 3)))
    (hErrEq : Err_fourier =
      C_F0 * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * eJ ^ ((6 : ℝ) / 5) +
      6 * (K_ref * (640000 / c_beta)) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * eps0)) +
      (12 * αDeriv * ε_area + 6 * osc_alpha) * (Real.log (n : ℝ) / (n : ℝ)))
    (hEF0 : 0 ≤ Err_fourier)
    (hSendCardLe : S_card ≤ N_end * sigEnd * qSlEnd + 3 * c_Q * eJ ^ ((6 : ℝ) / 5) * N_end * qSlEnd)
    (hExactProdLe : v0Ex * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * w_tail * (sigEnd * qSlEnd) ≤ vREx)
    (hR0ExLeAmp : v0Ex ≤ ampR0 * v0)
    (hR0WLeAmp : w0 ≤ C_amp * (egloL n) ^ 15 * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampR0 * v0)
    (hwTailLeAmp : w_tail ≤ ampSuf * w_tail_base)
    (hAmpProdSplit : ampR0 * ampSuf ≤ ampProdR)
    (hBaseProdLe : v0 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * w_tail_base * qSlEnd ≤ vR)
    (hWBarGeAmp : (egloL n) ^ 15 * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampProdR * vR ≤ W_bar)
    (hInvRB2 : 1 / (RB2 : ℝ) ≤ 2 * (n : ℝ) ^ (-eta1))
    (hBstkL15 : Bstk ^ L * (egloL n) ^ 15 * (n : ℝ) ^ (-(eta1 / 8)) ≤ 1)
    (hεLe : ε_arith ≤ ((1 / 256 : ℝ) * c0) / (2 * C_B3 * Bstk ^ L * (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L))
    (hT3LeCrush : (4 * C_B3 * Bstk ^ L * (C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1) * (1 + C_amp) * (1 + 3 * c_Q) + 1) * 16 ≤ C_crush)
    (hT4LeCrush : (12 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp) * (C_F0 + 6 * K_ref * (640000 / c_beta) + 12 * αDeriv * areaErr + 6 * C_osc) + 1) * 16 ≤ C_crush)
    (hCrush : C_crush * (egloL n) ^ M_poly * (n : ℝ) ^ (-(eta1 / 1600)) ≤ (1 / 256 : ℝ) * c0) :
    (2 * v0Ex + 2 * w0) * w_tail *
      (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * S_card * W_B3 +
       C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3 +
       3 * ((D₀ : ℝ) ^ 2) * C_geo1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * Err_fourier * qSlEnd) ≤
      (3 / 256 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnGe1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 3) hn3)
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one hn3
  have hLPos : 0 < egloL n := lt_of_lt_of_le zero_lt_one hLGe1
  have hLMfacPos : 0 < (egloL n) ^ (-(3 * (Mfac : ℝ))) := Real.rpow_pos_of_pos hLPos _
  have hFVM_pos : 0 < fvM := by rw [hFVM_eq]; positivity
  have hWB3Pos : 0 < W_B3 := by rw [hWB3Eq]; positivity
  have hSmoothNN : 0 ≤ smoothFac := by rw [hSmoothEq]; positivity
  have hDropN : N_end * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) ≤ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L := by
    rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hnPos), mul_comm (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L)]
    exact mul_le_mul_of_nonneg_right hNendLeN2 (by positivity)
  have hAmpToW : ampProdR * vR ≤ (egloL n) ^ (3 * Mfac) / ((egloL n) ^ 15 * eJ) * W_bar := by
    have hDenPos : 0 < (egloL n) ^ 15 * eJ := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hDenPos]
    have hM := mul_le_mul_of_nonneg_left hWBarGeAmp (show 0 ≤ (egloL n) ^ (3 * Mfac) by positivity)
    have hInvL : (egloL n) ^ (3 * Mfac) * (egloL n) ^ (-(3 * (Mfac : ℝ))) = 1 := by
      rw [← Real.rpow_natCast (egloL n) (3 * Mfac), ← Real.rpow_add hLPos]; push_cast; simp
    have hEq : (egloL n) ^ (3 * Mfac) * ((egloL n) ^ 15 * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampProdR * vR) =
        ampProdR * vR * ((egloL n) ^ 15 * eJ) := by
      calc _ = ((egloL n) ^ (3 * Mfac) * (egloL n) ^ (-(3 * (Mfac : ℝ)))) * (ampProdR * vR * ((egloL n) ^ 15 * eJ)) := by ring
        _ = _ := by rw [hInvL, one_mul]
    exact hEq ▸ hM
  have hR0TailToAmp : (2 * v0Ex + 2 * w0) * w_tail * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * qSlEnd ≤
      2 * (1 + C_amp) * (ampProdR * vR) := by
    have hLM1 : (egloL n) ^ (-(3 * (Mfac : ℝ))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hLGe1 (neg_nonpos.mpr (by positivity))
    have hL15E1 : (egloL n) ^ 15 * eJ ≤ 1 := by
      have h1 : (egloL n) ^ 15 * eJ ≤ Bstk ^ L * (egloL n) ^ 15 * (n : ℝ) ^ (-(eta1 / 8)) :=
        (mul_le_mul_of_nonneg_left hEUp (by positivity : 0 ≤ (egloL n) ^ 15)).trans
          ((le_mul_of_one_le_left (by positivity : 0 ≤ (egloL n) ^ 15 * (n : ℝ) ^ (-(eta1 / 8))) hBstkGe1).trans_eq (by ring))
      exact le_trans h1 hBstkL15
    have hW0Le : w0 ≤ C_amp * ampR0 * v0 := by
      have h1 : (egloL n) ^ 15 * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) ≤ 1 :=
        le_trans (mul_le_of_le_one_right (by positivity) hLM1) hL15E1
      have hM := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (mul_nonneg hAmpR0NN hv0NN)) hCampPos.le
      exact hR0WLeAmp.trans ((le_of_eq (by ring)).trans (hM.trans_eq (by ring)))
    have hSumR0 : 2 * v0Ex + 2 * w0 ≤ 2 * (1 + C_amp) * (ampR0 * v0) := by
      have hEqS : 2 * (1 + C_amp) * (ampR0 * v0) = 2 * (ampR0 * v0) + 2 * (C_amp * ampR0 * v0) := by ring
      linarith only [hR0ExLeAmp, hW0Le, hEqS]
    calc _ ≤ (2 * (1 + C_amp) * (ampR0 * v0)) * (ampSuf * w_tail_base) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * qSlEnd :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hSumR0 hwTailLeAmp hwTailNN (by positivity)) (by positivity)) hqSlEndPos.le
      _ = 2 * (1 + C_amp) * ((ampR0 * ampSuf) * (v0 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * w_tail_base * qSlEnd)) := by ring
      _ ≤ 2 * (1 + C_amp) * (ampProdR * vR) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hAmpProdSplit hBaseProdLe (by positivity) (by linarith only [hAmpGe1])) (by positivity)
  have hTermC1 : (2 * v0Ex + 2 * w0) * w_tail *
      (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * S_card * W_B3) ≤
      (1 / 128 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar) := by
    have hMainC1 : (2 * v0Ex) * w_tail *
        (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (N_end * sigEnd * qSlEnd) * W_B3) ≤
        (1 / 128 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * F_bar := by
      have hProd : v0Ex * w_tail * ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (N_end * sigEnd * qSlEnd)) ≤ vREx := by
        calc _ = (N_end * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2))) * (v0Ex * w_tail * (sigEnd * qSlEnd)) := by ring
          _ ≤ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * (v0Ex * w_tail * (sigEnd * qSlEnd)) := mul_le_mul_of_nonneg_right hDropN (by positivity)
          _ = v0Ex * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * w_tail * (sigEnd * qSlEnd) := by ring
          _ ≤ vREx := hExactProdLe
      have hEpsPart : 2 * C_B3 * Bstk ^ L * ((24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith) ≤ (1 / 256 : ℝ) * c0 := by
        have hDenPos : 0 < 2 * C_B3 * Bstk ^ L * (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L := by positivity
        have hMul := (le_div_iff₀ hDenPos).mp hεLe
        exact le_trans (le_of_eq (by ring)) hMul
      have hGluePart : 2 * C_B3 * Bstk ^ L * (C_glueC * (2 : ℝ) ^ L / (RB2 : ℝ)) ≤ (1 / 256 : ℝ) * c0 := by
        have h1 : 2 * C_B3 * Bstk ^ L * (C_glueC * (2 : ℝ) ^ L / (RB2 : ℝ)) ≤
            (4 * C_B3 * Bstk ^ L * (C_glueC * (2 : ℝ) ^ L)) * (n : ℝ) ^ (-eta1) :=
          (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hInvRB2 (by positivity : 0 ≤ 2 * C_B3 * Bstk ^ L * (C_glueC * (2 : ℝ) ^ L))).trans_eq (by ring))
        have hCC : 4 * C_B3 * Bstk ^ L * (C_glueC * (2 : ℝ) ^ L) ≤ C_crush := by
          have hS : C_glueC * (2 : ℝ) ^ L ≤ C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1 := by
            have hE0 : 0 ≤ (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith := by positivity
            linarith only [hE0, hCgeo1_0]
          have h1' := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 4 * C_B3 * Bstk ^ L)
          have h2a := le_mul_of_one_le_right
            (by positivity : 0 ≤ 4 * C_B3 * Bstk ^ L * (C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1))
            (show (1 : ℝ) ≤ 1 + C_amp by linarith only [hCampPos])
          have h2b := le_mul_of_one_le_right
            (by positivity : 0 ≤ 4 * C_B3 * Bstk ^ L * (C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1) * (1 + C_amp))
            (show (1 : ℝ) ≤ 1 + 3 * c_Q by linarith only [hcQ0])
          have h2' := le_trans h2a h2b
          have h3' : 0 ≤ 4 * C_B3 * Bstk ^ L * (C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1) * (1 + C_amp) * (1 + 3 * c_Q) := by positivity
          linarith only [h1', h2', h3', hT3LeCrush]
        have hExp : (n : ℝ) ^ (-eta1) ≤ (n : ℝ) ^ (-(eta1 / 1600)) :=
          Real.rpow_le_rpow_of_exponent_le hnGe1R (by linarith only [hEta1Pos])
        have hL1 : (1 : ℝ) ≤ (egloL n) ^ M_poly := one_le_pow₀ hLGe1
        calc _ ≤ (4 * C_B3 * Bstk ^ L * (C_glueC * (2 : ℝ) ^ L)) * (n : ℝ) ^ (-eta1) := h1
          _ ≤ C_crush * (egloL n) ^ M_poly * (n : ℝ) ^ (-(eta1 / 1600)) :=
              mul_le_mul (le_trans hCC (le_mul_of_one_le_right hCcrushPos.le hL1)) hExp (Real.rpow_nonneg hnPos.le _) (by positivity)
          _ ≤ (1 / 256 : ℝ) * c0 := hCrush
      have hCoeff : 2 * C_B3 * Bstk ^ L * smoothFac ≤ (1 / 128 : ℝ) * c0 := by
        rw [hSmoothEq, mul_add]; linarith only [hEpsPart, hGluePart]
      have hEqL : (2 * v0Ex) * w_tail * (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (N_end * sigEnd * qSlEnd) * W_B3) =
          (2 * C_B3 * Bstk ^ L * smoothFac) * (Real.log (n : ℝ) / (n : ℝ)) * fvM *
          (v0Ex * w_tail * ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (N_end * sigEnd * qSlEnd))) := by
        rw [hWB3Eq]; ring
      rw [hEqL]
      calc _ ≤ ((1 / 128 : ℝ) * c0) * (Real.log (n : ℝ) / (n : ℝ)) * fvM * vREx :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (by positivity)) hFVM_pos.le) hProd (by positivity) (by positivity)
        _ = (1 / 128 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * F_bar := by rw [hFBarEq]; ring
    have hSmoothLe : smoothFac ≤ (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_glueC * (2 : ℝ) ^ L := by
      rw [hSmoothEq]
      have h1 : C_glueC * (2 : ℝ) ^ L / (RB2 : ℝ) ≤ C_glueC * (2 : ℝ) ^ L := div_le_self (by positivity) (by exact_mod_cast hRB2)
      linarith only [h1]
    have hC1Rem : (2 * v0Ex) * w_tail *
          (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (3 * c_Q * eJ ^ ((6 : ℝ) / 5) * N_end * qSlEnd) * W_B3) +
        (2 * w0) * w_tail * (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * S_card * W_B3) ≤
        (1 / 128 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (2 * W_bar) := by
      have hSendLe : S_card ≤ (1 + 3 * c_Q) * (n : ℝ) ^ 2 * qSlEnd := by
        have hE65 : eJ ^ ((6 : ℝ) / 5) ≤ 1 := Real.rpow_le_one hEPos.le hELe1 (by norm_num)
        have h1 : N_end * sigEnd * qSlEnd ≤ (n : ℝ) ^ 2 * qSlEnd :=
          mul_le_mul_of_nonneg_right (le_trans (mul_le_of_le_one_right hNendNN hSigLe1) hNendLeN2) hqSlEndPos.le
        have h2 : 3 * c_Q * eJ ^ ((6 : ℝ) / 5) * N_end * qSlEnd ≤ 3 * c_Q * (n : ℝ) ^ 2 * qSlEnd := by
          have hC := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hE65 (by positivity : 0 ≤ 3 * c_Q)) hNendLeN2 hNendNN (by positivity)) hqSlEndPos.le
          exact hC.trans_eq (by ring)
        have hEqS : (1 + 3 * c_Q) * (n : ℝ) ^ 2 * qSlEnd = (n : ℝ) ^ 2 * qSlEnd + 3 * c_Q * (n : ℝ) ^ 2 * qSlEnd := by ring
        linarith only [hSendCardLe, h1, h2, hEqS]
      have hPartA : (2 * v0Ex) * w_tail *
          (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (3 * c_Q * eJ ^ ((6 : ℝ) / 5) * N_end * qSlEnd) * W_B3) ≤
          (6 * c_Q * C_B3 * Bstk ^ L * smoothFac * (egloL n) ^ (3 * Mfac) * eJ ^ ((6 : ℝ) / 5)) * (Real.log (n : ℝ) / (n : ℝ)) * W_bar := by
        have hStep1 : v0Ex * w_tail * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2) * N_end) * qSlEnd ≤ ampProdR * vR := by
          calc _ ≤ (ampR0 * v0) * (ampSuf * w_tail_base) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * qSlEnd :=
                mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hR0ExLeAmp hwTailLeAmp hwTailNN (by positivity))
                  ((le_of_eq (by ring)).trans hDropN) (by positivity) (by positivity)) hqSlEndPos.le
            _ = (ampR0 * ampSuf) * (v0 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * w_tail_base * qSlEnd) := by ring
            _ ≤ ampProdR * vR := mul_le_mul hAmpProdSplit hBaseProdLe (by positivity) (by linarith only [hAmpGe1])
        have hStep2 : (egloL n) ^ 15 * eJ * (ampProdR * vR) ≤ (egloL n) ^ (3 * Mfac) * W_bar := by
          have h1 := mul_le_mul_of_nonneg_left hAmpToW (by positivity : 0 ≤ (egloL n) ^ 15 * eJ)
          have hEq : (egloL n) ^ 15 * eJ * ((egloL n) ^ (3 * Mfac) / ((egloL n) ^ 15 * eJ) * W_bar) = (egloL n) ^ (3 * Mfac) * W_bar := by
            field_simp [(show (0 : ℝ) < (egloL n) ^ 15 * eJ by positivity).ne']
          exact h1.trans_eq hEq
        have hEqL : (2 * v0Ex) * w_tail *
            (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (3 * c_Q * eJ ^ ((6 : ℝ) / 5) * N_end * qSlEnd) * W_B3) =
            (6 * c_Q * C_B3 * Bstk ^ L * smoothFac * eJ ^ ((6 : ℝ) / 5)) * (Real.log (n : ℝ) / (n : ℝ)) *
            ((egloL n) ^ 15 * eJ * (v0Ex * w_tail * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2) * N_end) * qSlEnd)) := by
          rw [hWB3Eq, hFVM_eq]; ring
        rw [hEqL]
        have hComb := le_trans (mul_le_mul_of_nonneg_left hStep1 (by positivity : 0 ≤ (egloL n) ^ 15 * eJ)) hStep2
        exact (mul_le_mul_of_nonneg_left hComb (by positivity : 0 ≤ 6 * c_Q * C_B3 * Bstk ^ L * smoothFac * eJ ^ ((6 : ℝ) / 5) * (Real.log (n : ℝ) / (n : ℝ)))).trans_eq (by ring)
      have hPartB : (2 * w0) * w_tail * (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * S_card * W_B3) ≤
          (2 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * smoothFac * (egloL n) ^ 15 * eJ) * (Real.log (n : ℝ) / (n : ℝ)) * W_bar := by
        have hCancel : (n : ℝ) ^ 2 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) = ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L := by field_simp [hnPos.ne']
        have hA := mul_le_mul (mul_le_mul_of_nonneg_left hR0WLeAmp zero_le_two) hwTailLeAmp hwTailNN (by positivity)
        have hSfac := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSendLe (show 0 ≤ smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) by positivity)) hWB3Pos.le
        have hB := mul_le_mul hA hSfac (by positivity) (by positivity)
        have hEqR : (2 * (C_amp * (egloL n) ^ 15 * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) * ampR0 * v0)) *
            (ampSuf * w_tail_base) * (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * ((1 + 3 * c_Q) * (n : ℝ) ^ 2 * qSlEnd) * W_B3) =
            (2 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * smoothFac * (egloL n) ^ 15 * eJ) * (Real.log (n : ℝ) / (n : ℝ)) *
            ((egloL n) ^ 15 * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) *
              ((ampR0 * ampSuf) * (v0 * ((n : ℝ) ^ 2 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2))) * w_tail_base * qSlEnd))) := by
          rw [hWB3Eq, hFVM_eq]; ring
        rw [hEqR, hCancel] at hB
        have hStep2 : (egloL n) ^ 15 * eJ * (egloL n) ^ (-(3 * (Mfac : ℝ))) *
            ((ampR0 * ampSuf) * (v0 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * w_tail_base * qSlEnd)) ≤ W_bar :=
          le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hAmpProdSplit hBaseProdLe (by positivity) (by linarith only [hAmpGe1])) (by positivity))
            ((le_of_eq (by ring)).trans hWBarGeAmp)
        exact le_trans hB (mul_le_mul_of_nonneg_left hStep2 (by positivity))
      have hEP65 : eJ ^ ((6 : ℝ) / 5) ≤ (n : ℝ) ^ (-(eta1 / 1600)) := by
        have h1 := Real.rpow_le_rpow hEPos.le hEUp (by norm_num : (0 : ℝ) ≤ 6 / 5)
        rw [← Real.rpow_mul hnPos.le] at h1
        exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le hnGe1R (by linarith only [hEta1Pos]))
      have hEP1 : eJ ≤ (n : ℝ) ^ (-(eta1 / 1600)) :=
        le_trans hEUp (Real.rpow_le_rpow_of_exponent_le hnGe1R (by linarith only [hEta1Pos]))
      have hL1 : (egloL n) ^ (3 * Mfac) ≤ (egloL n) ^ M_poly := pow_le_pow_right₀ hLGe1 (by omega)
      have hL2 : (egloL n) ^ 15 ≤ (egloL n) ^ M_poly := pow_le_pow_right₀ hLGe1 hMp15
      have hCC : 6 * c_Q * C_B3 * Bstk ^ L * smoothFac + 2 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * smoothFac ≤ C_crush := by
        have hSm3 : smoothFac ≤ C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1 := by
          linarith only [hSmoothLe, hCgeo1_0]
        have hM1 := mul_le_mul_of_nonneg_left hSm3 (show 0 ≤ (6 * c_Q + 2 * C_amp * (1 + 3 * c_Q)) * C_B3 * Bstk ^ L by positivity)
        have hK : 6 * c_Q + 2 * C_amp * (1 + 3 * c_Q) ≤ 4 * (1 + C_amp) * (1 + 3 * c_Q) := by
          have hEq : 4 * (1 + C_amp) * (1 + 3 * c_Q) = 4 + 12 * c_Q + 4 * (C_amp * (1 + 3 * c_Q)) := by ring
          have hA0 : 0 ≤ C_amp * (1 + 3 * c_Q) := by positivity
          linarith only [hEq, hA0, hcQ0]
        have hM2 := mul_le_mul_of_nonneg_right hK (show 0 ≤ C_B3 * Bstk ^ L * (C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1) by positivity)
        have hStep : 6 * c_Q * C_B3 * Bstk ^ L * smoothFac + 2 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * smoothFac ≤
            4 * C_B3 * Bstk ^ L * (C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1) * (1 + C_amp) * (1 + 3 * c_Q) := by
          calc _ = (6 * c_Q + 2 * C_amp * (1 + 3 * c_Q)) * C_B3 * Bstk ^ L * smoothFac := by ring
            _ ≤ (6 * c_Q + 2 * C_amp * (1 + 3 * c_Q)) * C_B3 * Bstk ^ L * (C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1) := hM1
            _ = (6 * c_Q + 2 * C_amp * (1 + 3 * c_Q)) * (C_B3 * Bstk ^ L * (C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1)) := by ring
            _ ≤ (4 * (1 + C_amp) * (1 + 3 * c_Q)) * (C_B3 * Bstk ^ L * (C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1)) := hM2
            _ = _ := by ring
        have h3 : 0 ≤ 4 * C_B3 * Bstk ^ L * (C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1) * (1 + C_amp) * (1 + 3 * c_Q) := by positivity
        linarith only [hStep, h3, hT3LeCrush]
      have hCoeff : 6 * c_Q * C_B3 * Bstk ^ L * smoothFac * (egloL n) ^ (3 * Mfac) * eJ ^ ((6 : ℝ) / 5) +
          2 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * smoothFac * (egloL n) ^ 15 * eJ ≤ (1 / 256 : ℝ) * c0 := by
        have hA : 6 * c_Q * C_B3 * Bstk ^ L * smoothFac * (egloL n) ^ (3 * Mfac) * eJ ^ ((6 : ℝ) / 5) ≤
            (6 * c_Q * C_B3 * Bstk ^ L * smoothFac) * ((egloL n) ^ M_poly * (n : ℝ) ^ (-(eta1 / 1600))) :=
          (mul_le_mul (mul_le_mul_of_nonneg_left hL1 (by positivity : 0 ≤ 6 * c_Q * C_B3 * Bstk ^ L * smoothFac)) hEP65 (Real.rpow_nonneg hEPos.le _) (by positivity)).trans_eq (by ring)
        have hB : 2 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * smoothFac * (egloL n) ^ 15 * eJ ≤
            (2 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * smoothFac) * ((egloL n) ^ M_poly * (n : ℝ) ^ (-(eta1 / 1600))) :=
          (mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by positivity : 0 ≤ 2 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * smoothFac)) hEP1 hEPos.le (by positivity)).trans_eq (by ring)
        have hC := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (by positivity : 0 ≤ (egloL n) ^ M_poly)) (Real.rpow_nonneg hnPos.le (-(eta1 / 1600)))).trans hCrush
        exact (add_le_add hA hB).trans ((le_of_eq (by ring)).trans hC)
      have hMulW := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (show 0 ≤ Real.log (n : ℝ) / (n : ℝ) by positivity)) hWBarPos.le
      calc _ ≤ (6 * c_Q * C_B3 * Bstk ^ L * smoothFac * (egloL n) ^ (3 * Mfac) * eJ ^ ((6 : ℝ) / 5)) * (Real.log (n : ℝ) / (n : ℝ)) * W_bar +
              (2 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * smoothFac * (egloL n) ^ 15 * eJ) * (Real.log (n : ℝ) / (n : ℝ)) * W_bar :=
            add_le_add hPartA hPartB
        _ = (6 * c_Q * C_B3 * Bstk ^ L * smoothFac * (egloL n) ^ (3 * Mfac) * eJ ^ ((6 : ℝ) / 5) +
              2 * C_B3 * Bstk ^ L * C_amp * (1 + 3 * c_Q) * smoothFac * (egloL n) ^ 15 * eJ) * (Real.log (n : ℝ) / (n : ℝ)) * W_bar := by ring
        _ ≤ (1 / 256 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * W_bar := hMulW
        _ ≤ (1 / 128 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (2 * W_bar) := by
            linarith only [show 0 ≤ c0 * (Real.log (n : ℝ) / (n : ℝ)) * W_bar by positivity]
    have hNN0 : 0 ≤ (2 * v0Ex) * w_tail * (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3) := by positivity
    have hSub := mul_le_mul_of_nonneg_right hSendCardLe hNN0
    have hSub' : (2 * v0Ex + 2 * w0) * w_tail * (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * S_card * W_B3) ≤
        (2 * v0Ex) * w_tail * (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (N_end * sigEnd * qSlEnd) * W_B3) +
        ((2 * v0Ex) * w_tail * (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (3 * c_Q * eJ ^ ((6 : ℝ) / 5) * N_end * qSlEnd) * W_B3) +
         (2 * w0) * w_tail * (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * S_card * W_B3)) := by
      calc _ = S_card * ((2 * v0Ex) * w_tail * (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3)) +
              (2 * w0) * w_tail * (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * S_card * W_B3) := by ring
        _ ≤ (N_end * sigEnd * qSlEnd + 3 * c_Q * eJ ^ ((6 : ℝ) / 5) * N_end * qSlEnd) *
              ((2 * v0Ex) * w_tail * (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3)) +
              (2 * w0) * w_tail * (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * S_card * W_B3) :=
            add_le_add hSub le_rfl
        _ = _ := by ring
    have hEqC1 : (1 / 128 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * F_bar +
        (1 / 128 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (2 * W_bar) =
        (1 / 128 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar) := by ring
    linarith only [hSub', hMainC1, hC1Rem, hEqC1]
  have hTermC2 : (2 * v0Ex + 2 * w0) * w_tail *
      (C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3) ≤
      (1 / 512 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (2 * W_bar) := by
    have hInvN2Q : 1 / ((n : ℝ) ^ 2 * qSlEnd) ≤ (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * eps0)) := by
      rw [one_div, inv_le_comm₀ (by positivity) (Real.rpow_pos_of_pos hnPos _), ← Real.rpow_neg hnPos.le, neg_neg]
      have h1 := mul_le_mul_of_nonneg_left hQEndLo (sq_nonneg (n : ℝ))
      have hEq : (n : ℝ) ^ 2 * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * eps0)) = (n : ℝ) ^ (1 + (96 / 100 : ℝ) * eps0) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnPos]; congr 1; ring
      exact hEq ▸ h1
    have hPullQ : (2 * v0Ex + 2 * w0) * w_tail * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) ≤
        (1 / ((n : ℝ) ^ 2 * qSlEnd)) * (2 * (1 + C_amp) * (ampProdR * vR)) := by
      have hEq : (2 * v0Ex + 2 * w0) * w_tail * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) =
          (1 / ((n : ℝ) ^ 2 * qSlEnd)) * ((2 * v0Ex + 2 * w0) * w_tail * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * qSlEnd) := by
        field_simp [hnPos.ne', hqSlEndPos.ne']
      rw [hEq]; exact mul_le_mul_of_nonneg_left hR0TailToAmp (by positivity)
    have hStep1 := le_trans hPullQ (mul_le_mul hInvN2Q (mul_le_mul_of_nonneg_left hAmpToW (show 0 ≤ 2 * (1 + C_amp) by positivity))
      (mul_nonneg (by positivity) (mul_nonneg (by linarith only [hAmpGe1]) hvRNN)) (Real.rpow_nonneg hnPos.le _))
    have hCancelE : (egloL n) ^ 15 * eJ * ((egloL n) ^ (3 * Mfac) / ((egloL n) ^ 15 * eJ)) = (egloL n) ^ (3 * Mfac) := by
      field_simp [(show (0 : ℝ) < (egloL n) ^ 15 * eJ by positivity).ne']
    have hPowDec : (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * eps0)) ≤ (n : ℝ) ^ (-(eta1 / 1600)) :=
      Real.rpow_le_rpow_of_exponent_le hnGe1R (by linarith only [hEta1LeEps0, hEps0Pos])
    have hL1 : (egloL n) ^ (3 * Mfac) ≤ (egloL n) ^ M_poly := pow_le_pow_right₀ hLGe1 (by omega)
    have hCC : 2 * C_B3 * Bstk ^ L * C_geo1 * (1 + C_amp) ≤ C_crush := by
      have hS : C_geo1 ≤ C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1 := by
        have hNN : 0 ≤ C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith := by positivity
        linarith only [hNN]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 4 * C_B3 * Bstk ^ L)) (show (0 : ℝ) ≤ 1 + C_amp by linarith only [hCampPos])
      have h2 := le_mul_of_one_le_right
        (by positivity : 0 ≤ 4 * C_B3 * Bstk ^ L * (C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1) * (1 + C_amp))
        (show (1 : ℝ) ≤ 1 + 3 * c_Q by linarith only [hcQ0])
      have h3 : 0 ≤ 4 * C_B3 * Bstk ^ L * (C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1) * (1 + C_amp) * (1 + 3 * c_Q) := by positivity
      have h4 : 0 ≤ C_B3 * Bstk ^ L * C_geo1 * (1 + C_amp) := by positivity
      have hEq24 : 2 * C_B3 * Bstk ^ L * C_geo1 * (1 + C_amp) + 2 * (C_B3 * Bstk ^ L * C_geo1 * (1 + C_amp)) =
          4 * C_B3 * Bstk ^ L * C_geo1 * (1 + C_amp) := by ring
      linarith only [hEq24, h1, h2, h3, h4, hT3LeCrush]
    have hM := mul_le_mul_of_nonneg_right hStep1 (show 0 ≤ C_geo1 * W_B3 by positivity)
    have hEqR : (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * eps0)) * (2 * (1 + C_amp) * ((egloL n) ^ (3 * Mfac) / ((egloL n) ^ 15 * eJ) * W_bar)) * (C_geo1 * W_B3) =
        (2 * C_B3 * Bstk ^ L * C_geo1 * (1 + C_amp)) * ((egloL n) ^ 15 * eJ * ((egloL n) ^ (3 * Mfac) / ((egloL n) ^ 15 * eJ))) *
        (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * eps0)) * (Real.log (n : ℝ) / (n : ℝ)) * W_bar := by
      rw [hWB3Eq, hFVM_eq]; ring
    rw [hEqR, hCancelE] at hM
    have hFin : (2 * C_B3 * Bstk ^ L * C_geo1 * (1 + C_amp)) * (egloL n) ^ (3 * Mfac) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * eps0)) ≤ (1 / 256 : ℝ) * c0 :=
      le_trans (mul_le_mul (mul_le_mul hCC hL1 (by positivity) hCcrushPos.le) hPowDec (Real.rpow_nonneg hnPos.le _) (by positivity)) hCrush
    have hMulW := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFin (show 0 ≤ Real.log (n : ℝ) / (n : ℝ) by positivity)) hWBarPos.le
    calc _ = (2 * v0Ex + 2 * w0) * w_tail * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (C_geo1 * W_B3) := by ring
      _ ≤ (2 * C_B3 * Bstk ^ L * C_geo1 * (1 + C_amp)) * (egloL n) ^ (3 * Mfac) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * eps0)) * (Real.log (n : ℝ) / (n : ℝ)) * W_bar := hM
      _ ≤ (1 / 256 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * W_bar := hMulW
      _ = _ := by ring
  have hTermD : (2 * v0Ex + 2 * w0) * w_tail *
      (3 * ((D₀ : ℝ) ^ 2) * C_geo1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * Err_fourier * qSlEnd) ≤
      (1 / 512 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (2 * W_bar) := by
    have hErrDivE : Err_fourier / eJ ≤
        (4 * C_F0 + 6 * (K_ref * (640000 / c_beta)) + 12 * αDeriv * areaErr + 6 * C_osc) *
          (egloL n) ^ 2 * (n : ℝ) ^ (-(eta1 / 1600)) * (Real.log (n : ℝ) / (n : ℝ)) := by
      have hP1 : C_F0 * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * eJ ^ ((6 : ℝ) / 5) / eJ ≤
          4 * C_F0 * (egloL n) ^ 2 * (n : ℝ) ^ (-(eta1 / 1600)) * (Real.log (n : ℝ) / (n : ℝ)) := by
        have hSplitE : eJ ^ ((6 : ℝ) / 5) / eJ = eJ ^ ((1 : ℝ) / 5) := by
          rw [div_eq_iff hEPos.ne', ← Real.rpow_add_one hEPos.ne']; norm_num
        have hE15 : eJ ^ ((1 : ℝ) / 5) ≤ (n : ℝ) ^ (-(eta1 / 1600)) := by
          have h1 := Real.rpow_le_rpow hEPos.le hEUp (by norm_num : (0 : ℝ) ≤ 1 / 5)
          rw [← Real.rpow_mul hnPos.le] at h1
          exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le hnGe1R (by linarith only [hEta1Pos]))
        have hL2 : (1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ 4 * (egloL n) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hnPos, show (egloL n) ^ 2 = Real.log (n : ℝ) from Real.sq_sqrt hLogPos.le]
          nlinarith only [hLogGe1]
        have hEq : C_F0 * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * eJ ^ ((6 : ℝ) / 5) / eJ =
            C_F0 * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * (eJ ^ ((6 : ℝ) / 5) / eJ) := by ring
        rw [hEq, hSplitE]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hL2 hCF0_0) hE15 (Real.rpow_nonneg hEPos.le _) (by positivity)).trans_eq (by ring)
      have hP2 : 6 * (K_ref * (640000 / c_beta)) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * eps0)) / eJ ≤
          6 * (K_ref * (640000 / c_beta)) * (egloL n) ^ 2 * (n : ℝ) ^ (-(eta1 / 1600)) * (Real.log (n : ℝ) / (n : ℝ)) := by
        have hDivE : (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * eps0)) / eJ ≤ (n : ℝ) ^ (-(eta1 / 1600)) * (1 / (n : ℝ)) := by
          calc _ ≤ (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * eps0)) / (n : ℝ) ^ (-(eta1 / 4)) :=
                div_le_div_of_nonneg_left (Real.rpow_nonneg hnPos.le _) (Real.rpow_pos_of_pos hnPos _) hELo
            _ = (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * eps0) - -(eta1 / 4)) := (Real.rpow_sub hnPos _ _).symm
            _ ≤ (n : ℝ) ^ (-(eta1 / 1600) + (-1)) :=
                Real.rpow_le_rpow_of_exponent_le hnGe1R (by linarith only [hEta1LeEps0, hEps0Pos])
            _ = (n : ℝ) ^ (-(eta1 / 1600)) * (1 / (n : ℝ)) := by rw [Real.rpow_add hnPos, Real.rpow_neg_one, one_div]
        have h1L : 1 / (n : ℝ) ≤ (egloL n) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hnPos, show (egloL n) ^ 2 = Real.log (n : ℝ) from Real.sq_sqrt hLogPos.le]; nlinarith only [hLogGe1]
        have hStep := le_trans hDivE (mul_le_mul_of_nonneg_left h1L (Real.rpow_nonneg hnPos.le (-(eta1 / 1600))))
        have hM := mul_le_mul_of_nonneg_left hStep (show 0 ≤ 6 * (K_ref * (640000 / c_beta)) by positivity)
        exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring))
      have hP3 : (12 * αDeriv * ε_area + 6 * osc_alpha) * (Real.log (n : ℝ) / (n : ℝ)) / eJ ≤
          (12 * αDeriv * areaErr + 6 * C_osc) * (egloL n) ^ 2 * (n : ℝ) ^ (-(eta1 / 1600)) * (Real.log (n : ℝ) / (n : ℝ)) := by
        have hAreaPow : ε_area ≤ areaErr * (egloL n) ^ 2 * (n : ℝ) ^ (-(eta1 / 3)) := by
          rw [hAreaEq, div_eq_mul_inv, ← Real.rpow_neg_one]
          have h1 : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-(eta1 / 3)) :=
            Real.rpow_le_rpow_of_exponent_le hnGe1R (by linarith only [hEta1Lt7])
          have h2 := le_mul_of_one_le_right (Real.rpow_nonneg hnPos.le (-(eta1 / 3))) (show (1 : ℝ) ≤ (egloL n) ^ 2 from one_le_pow₀ hLGe1)
          exact (mul_le_mul_of_nonneg_left (le_trans h1 h2) hAreaErr0).trans_eq (by ring)
        have hPowDiv : (n : ℝ) ^ (-(eta1 / 3)) / eJ ≤ (n : ℝ) ^ (-(eta1 / 1600)) := by
          calc _ ≤ (n : ℝ) ^ (-(eta1 / 3)) / (n : ℝ) ^ (-(eta1 / 4)) :=
                div_le_div_of_nonneg_left (Real.rpow_nonneg hnPos.le _) (Real.rpow_pos_of_pos hnPos _) hELo
            _ = (n : ℝ) ^ (-(eta1 / 3) - -(eta1 / 4)) := (Real.rpow_sub hnPos _ _).symm
            _ ≤ (n : ℝ) ^ (-(eta1 / 1600)) :=
                Real.rpow_le_rpow_of_exponent_le hnGe1R (by linarith only [hEta1Pos])
        have hSum1 : 12 * αDeriv * ε_area + 6 * osc_alpha ≤ (12 * αDeriv * areaErr + 6 * C_osc) * (egloL n) ^ 2 * (n : ℝ) ^ (-(eta1 / 3)) := by
          have hA := mul_le_mul_of_nonneg_left hAreaPow (show 0 ≤ 12 * αDeriv by positivity)
          have hB := mul_le_mul_of_nonneg_left hOscBd (by norm_num : (0 : ℝ) ≤ 6)
          exact (add_le_add hA hB).trans_eq (by ring)
        have hM := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hSum1 hEPos.le) (show 0 ≤ Real.log (n : ℝ) / (n : ℝ) by positivity)
        have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowDiv (show 0 ≤ (12 * αDeriv * areaErr + 6 * C_osc) * (egloL n) ^ 2 by positivity)) (show 0 ≤ Real.log (n : ℝ) / (n : ℝ) by positivity)
        calc _ = (12 * αDeriv * ε_area + 6 * osc_alpha) / eJ * (Real.log (n : ℝ) / (n : ℝ)) := by ring
          _ ≤ ((12 * αDeriv * areaErr + 6 * C_osc) * (egloL n) ^ 2 * (n : ℝ) ^ (-(eta1 / 3))) / eJ * (Real.log (n : ℝ) / (n : ℝ)) := hM
          _ = (12 * αDeriv * areaErr + 6 * C_osc) * (egloL n) ^ 2 * ((n : ℝ) ^ (-(eta1 / 3)) / eJ) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
          _ ≤ (12 * αDeriv * areaErr + 6 * C_osc) * (egloL n) ^ 2 * (n : ℝ) ^ (-(eta1 / 1600)) * (Real.log (n : ℝ) / (n : ℝ)) := hM2
      rw [hErrEq, add_div, add_div]; exact (add_le_add (add_le_add hP1 hP2) hP3).trans_eq (by ring)
    have hStep1 : (2 * v0Ex + 2 * w0) * w_tail * (3 * ((D₀ : ℝ) ^ 2) * C_geo1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * Err_fourier * qSlEnd) ≤
        (6 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp)) * (egloL n) ^ (3 * Mfac) * (Err_fourier / eJ) * W_bar := by
      have hEqL : (2 * v0Ex + 2 * w0) * w_tail * (3 * ((D₀ : ℝ) ^ 2) * C_geo1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * Err_fourier * qSlEnd) =
          (3 * ((D₀ : ℝ) ^ 2) * C_geo1 * Err_fourier) * ((2 * v0Ex + 2 * w0) * w_tail * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * qSlEnd) := by ring
      rw [hEqL]
      have hL15Ge1 : (1 : ℝ) ≤ (egloL n) ^ 15 := one_le_pow₀ hLGe1
      have hAmpW2 : ampProdR * vR ≤ ((egloL n) ^ (3 * Mfac) / eJ) * W_bar :=
        le_trans hAmpToW (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hEPos (le_mul_of_one_le_left hEPos.le hL15Ge1)) hWBarPos.le)
      have hA := le_trans hR0TailToAmp (mul_le_mul_of_nonneg_left hAmpW2 (show 0 ≤ 2 * (1 + C_amp) by positivity))
      have hB := mul_le_mul_of_nonneg_left hA (show 0 ≤ 3 * ((D₀ : ℝ) ^ 2) * C_geo1 * Err_fourier by positivity)
      have hEqR : (3 * ((D₀ : ℝ) ^ 2) * C_geo1 * Err_fourier) * (2 * (1 + C_amp) * (((egloL n) ^ (3 * Mfac) / eJ) * W_bar)) =
          (6 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp)) * (egloL n) ^ (3 * Mfac) * (Err_fourier / eJ) * W_bar := by ring
      linarith only [hB, hEqR]
    have hL2 : (egloL n) ^ (3 * Mfac) * (egloL n) ^ 2 ≤ (egloL n) ^ M_poly := by
      rw [← pow_add]; exact pow_le_pow_right₀ hLGe1 hMp3M2
    have hCC : 6 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp) *
        (4 * C_F0 + 6 * (K_ref * (640000 / c_beta)) + 12 * αDeriv * areaErr + 6 * C_osc) ≤ C_crush := by
      have hPre0 : 0 ≤ ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp) := by positivity
      have hRest0 : 0 ≤ 6 * K_ref * (640000 / c_beta) + 12 * αDeriv * areaErr + 6 * C_osc := by positivity
      have h4 : 6 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp) *
          (4 * C_F0 + 6 * (K_ref * (640000 / c_beta)) + 12 * αDeriv * areaErr + 6 * C_osc) ≤
          24 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp) * (C_F0 + 6 * K_ref * (640000 / c_beta) + 12 * αDeriv * areaErr + 6 * C_osc) := by
        have h := mul_le_mul_of_nonneg_left hRest0 (by linarith only [hPre0] : 0 ≤ 18 * ((D₀ : ℝ) ^ 2 * C_geo1 * (1 + C_amp)))
        have hR : 6 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp) * (4 * C_F0 + 6 * (K_ref * (640000 / c_beta)) + 12 * αDeriv * areaErr + 6 * C_osc) +
            18 * ((D₀ : ℝ) ^ 2 * C_geo1 * (1 + C_amp)) * (6 * K_ref * (640000 / c_beta) + 12 * αDeriv * areaErr + 6 * C_osc) =
            24 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp) * (C_F0 + 6 * K_ref * (640000 / c_beta) + 12 * αDeriv * areaErr + 6 * C_osc) := by ring
        linarith only [h, hR]
      have hX0 : 0 ≤ 12 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp) * (C_F0 + 6 * K_ref * (640000 / c_beta) + 12 * αDeriv * areaErr + 6 * C_osc) := by
        positivity
      have hEq12 : 24 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp) * (C_F0 + 6 * K_ref * (640000 / c_beta) + 12 * αDeriv * areaErr + 6 * C_osc) =
          2 * (12 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp) * (C_F0 + 6 * K_ref * (640000 / c_beta) + 12 * αDeriv * areaErr + 6 * C_osc)) := by ring
      linarith only [h4, hEq12, hX0, hT4LeCrush]
    calc _ ≤ (6 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp)) * (egloL n) ^ (3 * Mfac) *
            ((4 * C_F0 + 6 * (K_ref * (640000 / c_beta)) + 12 * αDeriv * areaErr + 6 * C_osc) *
              (egloL n) ^ 2 * (n : ℝ) ^ (-(eta1 / 1600)) * (Real.log (n : ℝ) / (n : ℝ))) * W_bar :=
          le_trans hStep1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hErrDivE (by positivity)) hWBarPos.le)
      _ = (6 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp) *
            (4 * C_F0 + 6 * (K_ref * (640000 / c_beta)) + 12 * αDeriv * areaErr + 6 * C_osc)) *
            ((egloL n) ^ (3 * Mfac) * (egloL n) ^ 2) * (n : ℝ) ^ (-(eta1 / 1600)) * (Real.log (n : ℝ) / (n : ℝ)) * W_bar := by ring
      _ ≤ C_crush * (egloL n) ^ M_poly * (n : ℝ) ^ (-(eta1 / 1600)) * (Real.log (n : ℝ) / (n : ℝ)) * W_bar :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hCC hL2 (by positivity) hCcrushPos.le) (Real.rpow_nonneg hnPos.le _)) (by positivity)) hWBarPos.le
      _ ≤ (1 / 256 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * W_bar :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCrush (by positivity)) hWBarPos.le
      _ = _ := by ring
  have hSplit : (2 * v0Ex + 2 * w0) * w_tail *
      (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * S_card * W_B3 +
       C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3 +
       3 * ((D₀ : ℝ) ^ 2) * C_geo1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * Err_fourier * qSlEnd) =
      (2 * v0Ex + 2 * w0) * w_tail * (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * S_card * W_B3) +
      (2 * v0Ex + 2 * w0) * w_tail * (C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3) +
      (2 * v0Ex + 2 * w0) * w_tail * (3 * ((D₀ : ℝ) ^ 2) * C_geo1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * Err_fourier * qSlEnd) := by ring
  have hNNF : 0 ≤ c0 * (Real.log (n : ℝ) / (n : ℝ)) * F_bar := by positivity
  have hEqCD : (3 / 256 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar) -
      ((1 / 128 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar) +
       (1 / 512 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (2 * W_bar) +
       (1 / 512 : ℝ) * c0 * (Real.log (n : ℝ) / (n : ℝ)) * (2 * W_bar)) =
      (1 / 256 : ℝ) * (c0 * (Real.log (n : ℝ) / (n : ℝ)) * F_bar) := by ring
  linarith only [hSplit, hTermC1, hTermC2, hTermD, hNNF, hEqCD]

end NoThreeInLine.Closure
