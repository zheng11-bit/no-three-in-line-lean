import NoThreeInLine.Closure.ConcreteStkDevImage

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

private lemma lo_m2 (a b c e v : ℝ) : (a * (b * c)) * (e * v) = (a * b * e) * (c * v) := by ring
private lemma lo_m3 (a b c x : ℝ) : a * (b * c * x) = (a * b * c) * x := by ring
private lemma lo_m4 (a b c d : ℝ) : a * (b * c * d) = a * c * b * d := by ring
private lemma lo_m5 (a b c d : ℝ) : a * (b * c * d) = a * b * c * d := by ring
private lemma lo_m6 (a b c e s : ℝ) : a * (b * c * e * s) = b * a * c * e * 1 * s := by ring
private lemma lo_m7 (d' w cs D' k s : ℝ) : 2 * d' * (w * cs * (D' * k * s)) = 2 * (w * d' * k * D' * cs) * s := by ring
private lemma lo_m8 (a b c : ℝ) : 2 * (a * b) * c = 2 * a * b * c := by ring
private lemma lo_m9 (a b : ℝ) : a * b ^ 2 = (a * b) * b := by ring
private lemma lo_m10 (a b c e s : ℝ) : a * b * c * e * s = a * (b * c * e) * s := by ring
private lemma lo_m11 (d' w D' k s : ℝ) : d' * (w * d' * (D' * k * s)) = w * d' ^ 2 * k * D' * 1 * s := by ring
private lemma lo_m12 (a b c e s : ℝ) : a * b * c * e * s = (a * b) * (c * e) * s := by ring
private lemma lo_m13 (r k c pt m n ab s : ℝ) :
    4 * r * k * c * (2 * pt * (m / n)) * (ab * (s / r)) = 4 * (k * c * (2 * pt)) * (m / n) * ab * (r * (s / r)) := by ring
private lemma lo_m14 (a b c : ℝ) : a * (2 * b * c) = 2 * a * b * c := by ring
private lemma lo_m15 (k c s : ℝ) : 8 * k * (c * s) = 8 * k * c * s := by ring
private lemma lo_f2 (d' cs ce ev k s : ℝ) :
    2 * d' * (cs * ce * ev + 8 * k * cs * s) = (2 * d' * cs * ce) * ev + 16 * d' * k * cs * s := by ring
private lemma lo_f3 (d' k' c' s : ℝ) :
    2 * (d' * (5 * d' * k' * s) + d' * (c' * s)) = 10 * d' ^ 2 * k' * s + 2 * d' * c' * s := by ring
private lemma lo_re6 (a b c e f g u s : ℝ) :
    a * s + (u + b * s) + c * s + (e * s + f * s) + g * s = u + (a + b + c + e + f + g) * s := by ring
private lemma lo_add8 (a b c d e f g h : ℝ) :
    a + b + c + d + (e + f + g) + h = a + b + c + d + e + f + g + h := by ring
private lemma lo_b0_step {c e k p a b t : ℝ}
    (h1 : c * k * (p * a) * 1 ≤ c * k * (p * a) * (t * b))
    (h2 : c * ((t * k) * p * (a * b)) ≤ (c + e) * ((t * k) * p * (a * b))) :
    c * k * (p * a) ≤ (t * k) * (p * ((c + e) * a * b)) := by
  have h1' : c * k * (p * a) ≤ c * ((t * k) * p * (a * b)) := by linarith
  have h2' : (c + e) * ((t * k) * p * (a * b)) = (t * k) * (p * ((c + e) * a * b)) := by ring
  exact h1'.trans (h2.trans_eq h2')
private lemma lo_mean0_abs {a g b e c L J G : ℝ}
    (hMM : |a - c| ≤ L + e + 0 + J)
    (hL : L ≤ (1 / 64 : ℝ) * G) (hB : b ≤ (1 / 64 : ℝ) * G) (hB0 : 0 ≤ b)
    (hE : e ≤ (1 / 64 : ℝ) * G) (hJ : J ≤ (1 / 64 : ℝ) * G)
    (hS : a = g + b) (hG : 0 ≤ G) : |g - c| ≤ (1 / 16 : ℝ) * G := by
  rw [abs_le] at hMM ⊢; constructor <;> linarith
private lemma lo_meanPos_abs {a g b c G : ℝ}
    (hErr : |a - c| ≤ (1 / 64 : ℝ) * G)
    (hB : b ≤ (1 / 64 : ℝ) * G) (hB0 : 0 ≤ b)
    (hS : a = g + b) (hG : 0 ≤ G) : |g - c| ≤ (1 / 16 : ℝ) * G := by
  rw [abs_le] at hErr ⊢; constructor <;> linarith
private lemma lo_bcs1 (k s : ℝ) : 2 * k * (2 * k * s) = 4 * k ^ 2 * s := by ring
private lemma lo_bcs2 (d k s : ℝ) : d * (k ^ 2 * s + 4 * k ^ 2 * s) = 5 * d * k ^ 2 * s := by ring
private lemma lo_bcs3 (d k s : ℝ) : d * (5 * k ^ 2 * s) = 5 * d * k ^ 2 * s := by ring
private lemma lo_sav_assoc (q w c l e v : ℝ) : q * (w * (c * l * e * v)) = (q * c * l * e) * (w * v) := by ring
private lemma lo_bsav1 (a b x y v : ℝ) : a * b * x * y * v = (a * b) * (x * y) * v := by ring
private lemma lo_bsav2 (a b r l e v : ℝ) : (a * b) * (r * l * e) * v = (a * b * r) * l * e * v := by ring
private lemma lo_perf_eq (k1 k2 a b c : ℝ) : (k1 * (a * b)) * (k2 * c) = (k1 * k2) * ((a * c) * b) := by ring
private lemma lo_lin64_eq (m e q w v : ℝ) :
    (4 * m * (10 * e) + 4 * (q * e)) * (w * v) = ((40 * m + 4 * q) * e) * (w * v) := by ring
private lemma lo_vk0_eq (a b c g : ℝ) : a * (b * (c * g)) = (a * b * c) * g := by ring
private lemma lo_dite_nonneg {P : Prop} [Decidable P] {f : P → ℝ} (hf : ∀ h, 0 ≤ f h) :
    0 ≤ if h : P then f h else 0 := by
  by_cases h : P
  · rw [dif_pos h]; exact hf h
  · rw [dif_neg h]
private lemma lo_ce0_ref (a b c : ℝ) : a * (b * c) = (b * a) * c := by ring
private lemma lo_sav_frac_eq (q cs l1 e cw l2 cg : ℝ) :
    64 * (q * cs * l1 * e * (cw * l2 / cg)) = (64 * cw * q * cs / cg * (l1 * l2)) * e := by ring
private lemma lo_lin64_frac1 (a d cw l cg : ℝ) : a * (1 / d) * (cw * l / cg) = (cw * a / cg * l) / d := by ring
private lemma lo_lin64_frac2 (a cw l cg : ℝ) : 64 * (cw * a / cg * l) = 64 * cw * a / cg * l := by ring
private lemma lo_vk0_frac1 (m d ce cw l cg : ℝ) :
    20 * m * (1 / d) * ce * (cw * l / cg) = (cw * (20 * m * ce) / cg * l) / d := by ring
private lemma lo_div64_of_64 {x y : ℝ} (h : 64 * x ≤ y) : x ≤ (1 / 64 : ℝ) * y := by linarith
private lemma lo_diag_pref (m t k b i bi v : ℝ) :
    (m * t * k * b * i * bi) * v = m * ((t * k * b) * (i * bi) * v) := by ring
private lemma lo_coll_pref (t k b n' bi v : ℝ) :
    (t * k * (b / n') * bi) * v = (t * k * b) * ((1 / n') * bi) * v := by ring
private lemma lo_bcs_a {a b k s : ℝ} (h1 : a ≤ k * s) (h2 : b ≤ k * s) : a + b ≤ 2 * k * s := by linarith
private lemma lo_termsum_35 {d' k c p q : ℝ}
    (ha : d' ^ 2 * k ≤ p * q) (hb : d' * k * c ≤ p * q) (hc : c ≤ p * q)
    (hd : d' ^ 2 * k ^ 2 ≤ p * q) (he : d' * c ≤ p * q) (hf : d' ^ 2 ≤ p * q)
    (hM : 0 ≤ p * q) :
    2 * d' ^ 2 * k + 16 * d' * k * c + c + 10 * d' ^ 2 * k ^ 2 + 2 * d' * c + d' ^ 2 ≤ 35 * p * q := by
  linarith
private lemma lo_2_le_50 {d' c p q : ℝ} (h : d' * c ≤ p * q) (hM : 0 ≤ p * q) :
    2 * d' * c ≤ 50 * p * q := by linarith
private lemma lo_j7_add {a b x y z s : ℝ} (h1 : a ≤ x * s) (h2 : b ≤ (y + z) * s) :
    a + b ≤ (x + y + z) * s := by linarith
private lemma lo_sum3_50 {a b c p q : ℝ} (h1 : a ≤ p * q) (h2 : b ≤ p * q) (h3 : c ≤ p * q) (hM : 0 ≤ p * q) :
    a + b + c ≤ 50 * p * q := by linarith
private lemma lo_ite_le_of_pos {P : Prop} {d : Decidable P} {B : ℝ} (h0 : 0 ≤ B) (h1 : P → 1 ≤ B) :
    @ite ℝ P d 1 0 ≤ B := by
  by_cases h : P
  · rw [if_pos h]; exact h1 h
  · rw [if_neg h]; exact h0
private lemma lo_l0_a (k c e ce v : ℝ) : (k * (c * e)) * (ce * v) = (k * c) * (e * (ce * v)) := by ring
private lemma lo_l0_b (cs e ce v s : ℝ) : cs * (e * (ce * v)) = (cs * ce) * (e * v) + 0 * s := by ring
private lemma lo_add_dist {a b x y s : ℝ} (h1 : a ≤ x * s) (h2 : b ≤ y * s) : a + b ≤ (x + y) * s := by linarith
private lemma lo_eq9_le10 (p q s : ℝ) (h0 : 0 ≤ p * q * s) :
    p * q * s + 2 * p * q * s + p * q * s + 4 * p * q * s + p * q * s ≤ 10 * p * q * s := by linarith
private lemma lo_ideal_div (r n' b q : ℝ) : (r / n') / (b * q) = (1 / b) * (r / n') / q := by
  rw [← div_div, one_div, inv_mul_eq_div]
private lemma lo_mul_assoc_le {a b c y : ℝ} (h : b * c ≤ y) (ha : 0 ≤ a) : a * b * c ≤ a * y := by
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h ha
private lemma lo_micro_sandwich_combine
    {n : ℕ} {C L_idx Cfg : Type*} [Fintype L_idx]
    [c1 : DecidableEq C] [l1 : DecidableEq L_idx] [g1 : DecidableEq Cfg]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C} {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    {m_l1 m_l0 : ℕ} (Base : Finset Cfg) (wt : Cfg → ℝ)
    (openPts placedNewPts : Cfg → Finset (Fin n × Fin n))
    (reqLine1 : Cfg → Fin m_l1 → L_idx) (excl1 : Cfg → Fin m_l1 → Finset (Fin n × Fin n))
    (reqLine0 : Cfg → Fin m_l0 → L_idx) (excl0 : Cfg → Fin m_l0 → Finset (Fin n × Fin n))
    (otherBand1Lines : Cfg → (Fin n × Fin n) → Finset (Finset (SeqGridWit n L_idx m₁)))
    (colEvent preClosedEvent : Cfg → (Fin m_l1 → SeqGridWit n L_idx m₁) → Prop)
    {V_real H0 H1 H2 H3 H4 H5 H6 H7 H8 : ℝ}
    (hMicro :
      let candWit1 : Cfg → Fin m_l1 → Finset (SeqGridWit n L_idx m₁) :=
        fun f e => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (excl1 f e)
      let candWit0 : Cfg → Fin m_l0 → Finset (SeqGridWit n L_idx m₁) :=
        fun f e₀ => seqGridCandWit spec st₀ m₁ (reqLine0 f e₀) (excl0 f e₀)
      let activeProd : Cfg → (Fin m_l1 → SeqGridWit n L_idx m₁) → ℝ := fun f w =>
        (∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) *
        (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))
      let mustPts : Cfg → (Fin m_l1 → SeqGridWit n L_idx m₁) → Finset (Fin n × Fin n) := fun f w =>
        placedNewPts f ∪ realWitPts seqGridWitRealPt w
      let Y_minus_dist : ℝ :=
        ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f), wt f * activeProd f w
      let lossD1 : ℝ :=
        ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f),
          wt f * activeProd f w * (∑ p ∈ openPts f ∪ mustPts f w, bitReal (seqGridThinHi s p))
      let lossD2_one : ℝ :=
        ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f),
          wt f * activeProd f w *
            (∑ e : Fin m_l1, ∑ w' ∈ (candWit1 f e).erase (w e), bitReal (seqGridWitHi s w'))
      let lossD2_zero : ℝ :=
        ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f),
          wt f * activeProd f w *
            (∑ e₀ : Fin m_l0, ∑ w' ∈ candWit0 f e₀, bitReal (seqGridWitHi s w'))
      let lossD2_rej : ℝ :=
        ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f),
          wt f * activeProd f w *
            ((1 / 2 : ℝ) * ∑ p ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f p,
              ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂))
      let lossD34 : ℝ :=
        ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f),
          wt f * activeProd f w *
            ((∑ z ∈ openPts f, bitReal (seqGridPtHi s z)) + (if colEvent f w then 1 else 0))
      let lossD5 : ℝ :=
        ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f),
          wt f * activeProd f w * (if preClosedEvent f w then 1 else 0)
      Y_minus_dist - (lossD1 + lossD2_one + lossD2_zero + lossD2_rej + lossD34 + lossD5) ≤ V_real)
    {l2 : DecidableEq L_idx} {w2 : DecidableEq (SeqGridWit n L_idx m₁)}
    {dc : ∀ f w, Decidable (colEvent f w)} {dp : ∀ f w, Decidable (preClosedEvent f w)}
    (h0 : (∑ f ∈ Base, ∑ w ∈ @distinctWitTuples _ w2 m_l1 (fun e => @seqGridCandWit n C L_idx c1 l2 spec st₀ m₁ (reqLine1 f e) (excl1 f e)),
        wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) *
          (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e))))) = H0)
    (h1 : (∑ f ∈ Base, ∑ w ∈ @distinctWitTuples _ w2 m_l1 (fun e => @seqGridCandWit n C L_idx c1 l2 spec st₀ m₁ (reqLine1 f e) (excl1 f e)),
        wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) *
          (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
        (∑ pt ∈ openPts f ∪ (placedNewPts f ∪ realWitPts seqGridWitRealPt w),
          bitReal (seqGridThinHi s pt))) ≤ H1)
    (h2 : (∑ f ∈ Base, ∑ w ∈ @distinctWitTuples _ w2 m_l1 (fun e => @seqGridCandWit n C L_idx c1 l2 spec st₀ m₁ (reqLine1 f e) (excl1 f e)),
        wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) *
          (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
        (∑ e : Fin m_l1, ∑ w' ∈ @Finset.erase _ w2 (@seqGridCandWit n C L_idx c1 l2 spec st₀ m₁ (reqLine1 f e) (excl1 f e)) (w e),
          bitReal (seqGridWitHi s w'))) ≤ H2)
    (h3 : (∑ f ∈ Base, ∑ w ∈ @distinctWitTuples _ w2 m_l1 (fun e => @seqGridCandWit n C L_idx c1 l2 spec st₀ m₁ (reqLine1 f e) (excl1 f e)),
        wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) *
          (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
        (∑ e₀ : Fin m_l0, ∑ w' ∈ @seqGridCandWit n C L_idx c1 l2 spec st₀ m₁ (reqLine0 f e₀) (excl0 f e₀),
          bitReal (seqGridWitHi s w'))) ≤ H3)
    (h4 : (∑ f ∈ Base, ∑ w ∈ @distinctWitTuples _ w2 m_l1 (fun e => @seqGridCandWit n C L_idx c1 l2 spec st₀ m₁ (reqLine1 f e) (excl1 f e)),
        wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) *
          (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
        ((1 / 2 : ℝ) * ∑ pt ∈ placedNewPts f ∪ realWitPts seqGridWitRealPt w, ∑ Ω' ∈ otherBand1Lines f pt,
          ∑ w₁ ∈ Ω', ∑ w₂ ∈ @Finset.erase _ w2 Ω' w₁,
            bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂))) ≤ H4)
    (h5 : (∑ f ∈ Base, ∑ w ∈ @distinctWitTuples _ w2 m_l1 (fun e => @seqGridCandWit n C L_idx c1 l2 spec st₀ m₁ (reqLine1 f e) (excl1 f e)),
        wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) *
          (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
        ((∑ z ∈ openPts f, bitReal (seqGridPtHi s z)) +
          @ite ℝ (colEvent f w) (dc f w) 1 0)) ≤ H5 + H6 + H7)
    (h6 : (∑ f ∈ Base, ∑ w ∈ @distinctWitTuples _ w2 m_l1 (fun e => @seqGridCandWit n C L_idx c1 l2 spec st₀ m₁ (reqLine1 f e) (excl1 f e)),
        wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) *
          (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
        @ite ℝ (preClosedEvent f w) (dp f w) 1 0) ≤ H8) :
    H0 - (H1 + H2 + H3 + H4 + H5 + H6 + H7 + H8) ≤ V_real := by
  have hl : l2 = l1 := Subsingleton.elim _ _; subst hl
  have hw : w2 = @instDecidableEqSum _ _ inferInstance inferInstance := Subsingleton.elim _ _; subst hw
  have hdc : dc = fun f w => Classical.propDecidable (colEvent f w) :=
    funext fun f => funext fun w => Subsingleton.elim _ _
  have hdp : dp = fun f w => Classical.propDecidable (preClosedEvent f w) :=
    funext fun f => funext fun w => Subsingleton.elim _ _
  subst hdc; subst hdp
  dsimp only at hMicro
  have hLoss := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5) h6
  have hSum : H1 + H2 + H3 + H4 + (H5 + H6 + H7) + H8 = H1 + H2 + H3 + H4 + H5 + H6 + H7 + H8 := by ring
  exact (sub_le_sub (le_of_eq h0.symm) (hLoss.trans_eq hSum)).trans hMicro

set_option maxHeartbeats 216000000 in
/-- **UNIFIED WEIGHTED LATE-WINDOW LOWER DISCHARGE (`stkRes_weighted_late_lo_discharge`)**:
    Given the shared `seqGrid_singleStage_params_discharge` grid at `(r_ref, r_tgt, hRel, wt, W_max, v_center)`
    with `k₁ < k ≤ k_act`, constructs `(H_lo : Fin (8 + 1) → ..., w_lo, E_lo, E'_lo)` via public
    `stkRes_lo_pin_bundle`, ALL 6 polymorphic loss masters, `compile_seqGrid_lower_base_and_losses`, and
    `seqGridSample_lower_microscopic_sandwich`, achieving `kvConst ≤ (1/72) G`,
    `|E[H_lo 0] - v_center| ≤ (1/16) G`, `∑_{j=1}^8 E[H_lo j] ≤ (1/16) G`, and the deterministic weighted
    lower sandwich — with ZERO `hTrack0` needed at `k₀ > 0`! -/
theorem stkRes_weighted_late_lo_discharge
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) (C_wt_l C_bj : ℝ) (hCwtl : 1 ≤ C_wt_l) (hCbj : 0 ≤ C_bj) :
    stkResWeightedLateLoProp hM hDiv80k hMSize q hQD D₀ C_wt_l C_bj hCwtl hCbj := by
  unfold stkResWeightedLateLoProp
  intro p d C_con C_stk1 C_stk_all γ δ
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set K_ref := (paperRefinedCellFinset p.R0 M_dir).card
  set c_step_g : ℝ := (2 * Real.exp q.K1) ^ (-(q.Mfac : ℤ))
  set C_rat : ℝ := max 1 (certMaxStageRate / certBeta1LoConst)
  have hCmsrPos : 0 < certMaxStageRate := certMaxStageRate_pos
  have hcStepPos : 0 < c_step_g := by dsimp [c_step_g]; positivity
  obtain ⟨c_area, C_area, N_cal4, _, _, hNcal100, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨N_reg, _, hReg⟩ := stkRes_devWindow_regime_data hM hDiv80k hMSize q hQD
  let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ D)
  let C_b1_late : ℝ := 2 * (K_ref : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt + 2 * (certMaxStageRate / (0.225 * certEpsDir))
  let K_fac : ℝ := max 2 (2 / ((0.225 * certEpsDir) ^ D))
  let c_old : ℝ := min 1 (min (1 / (20000 * (certMassDen : ℝ))) (certBeta1LoConst / (2 * (certMassDen : ℝ))))
  let C_w : ℝ := max 64 C_stk1
  let B_pt : ℝ := max 1 (2 * C_pt)
  let C_pin_pref : ℝ := (2 : ℝ) ^ (2 * p.Mstk + 1) * (K_fac ^ q.Mfac)
  let C_gb : ℝ := 1 + (10 * (D : ℝ)) / (0.225 * certEpsDir) + 576 * p.C0 * p.eta1 + (K_ref : ℝ) * C_stk1
  let C_gbAll : ℝ := 4096 + 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
  let C_bad_raw : ℝ := (2 * (p.Mstk : ℝ) + 1) ^ 3 * (64 * (K_ref : ℝ) * C_stk1 + C_gbAll + 8192) * (C_w ^ p.Mstk)
  let C_line : ℝ := 64 + 10 * (p.R0 : ℝ) / (0.225 * certEpsDir)
  let C_d4 : ℝ := (D : ℝ) * (C_line * (K_ref : ℝ)) ^ 2 + 16 * (64 * (K_ref : ℝ)) ^ 2 + (K_ref : ℝ) ^ 2 * C_stk1
  obtain ⟨C_e0, hCe0_def⟩ : ∃ x : ℝ, x = max ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac)
    (((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_stk_all * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac)) := ⟨_, rfl⟩
  let C_ep_base : ℝ := ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) * (8 * (2 * C_rat) ^ q.Mfac)
  let C_pin_sav : ℝ := C_pin_pref * (C_bad_raw + 8192 * C_w ^ p.Mstk + C_gbAll * C_w ^ p.Mstk + 4096 * C_w ^ p.Mstk + 3 * C_w ^ p.Mstk + B_pt) * (16 * (2 * C_rat) ^ q.Mfac)
  obtain ⟨C_sav0, hCsav0_def⟩ : ∃ x : ℝ, x = max C_ep_base C_pin_sav := ⟨_, rfl⟩
  let C_th : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax
  let K_sl : ℝ := 2 * (p.Mstk : ℝ) + 1 + (q.Mfac : ℝ)
  let scaleRej : ℝ := (1 / 2 : ℝ) * K_sl * (D : ℝ)
  obtain ⟨wtMax, hWtMax_def⟩ : ∃ x : ℝ, x = max 1 (max ((2 * (p.Mstk : ℝ) + 1) * (D : ℝ)) scaleRej) := ⟨_, rfl⟩
  obtain ⟨C_S, hCS_def⟩ : ∃ x : ℝ, x = K_sl * ((D : ℝ) + 1) * (C_th + C_b1_late + 2 * C_pt + (K_ref : ℝ) * C_gb * (2 * C_pt) +
    C_d4 * (2 * C_pt) ^ 2 + (K_ref : ℝ) * C_line * (2 * C_pt) + 1) := ⟨_, rfl⟩
  obtain ⟨C_lo_loss, hCloLoss_def⟩ : ∃ x : ℝ, x = max 1 (50 * wtMax * ((d : ℝ) ^ 2 + 1) * (K_sl ^ 3 + 1) * ((D : ℝ) ^ 2 + 1) *
    ((C_S + 1) ^ 2 * C_e0 + (C_S + 1) ^ 2 * C_sav0 + 1)) := ⟨_, rfl⟩
  obtain ⟨C_lo_E, hCloE_def⟩ : ∃ x : ℝ, x = max C_e0 C_lo_loss := ⟨_, rfl⟩
  let C_lo_Ep : ℝ := C_lo_loss
  have hCe0_geL : (2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac ≤ C_e0 := hCe0_def ▸ le_max_left _ _
  have hCe0_geR : ((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_stk_all * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac) ≤ C_e0 := hCe0_def ▸ le_max_right _ _
  have hCsav_geEp : C_ep_base ≤ C_sav0 := hCsav0_def ▸ le_max_left _ _
  have hCsav_gePin : C_pin_sav ≤ C_sav0 := hCsav0_def ▸ le_max_right _ _
  have hOneLeWt_top : (1 : ℝ) ≤ wtMax := hWtMax_def ▸ le_max_left _ _
  have hMlLeWt_top : (2 * (p.Mstk : ℝ) + 1) * (D : ℝ) ≤ wtMax := hWtMax_def ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hScaleLeWt_top : scaleRej ≤ wtMax := hWtMax_def ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have hCw0 : (0 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 _)
  have hCrat0 : (0 : ℝ) ≤ C_rat := le_trans zero_le_one (le_max_left 1 _)
  have hKfac0 : (0 : ℝ) ≤ K_fac := le_trans (by norm_num) (le_max_left 2 _)
  have hBpt0 : (0 : ℝ) ≤ B_pt := le_trans zero_le_one (le_max_left 1 _)
  have hCgbAll0 : (0 : ℝ) ≤ C_gbAll := by dsimp only [C_gbAll]; have := p.C0_pos; have := p.eta1_pos; positivity
  have hCpinPref0 : (0 : ℝ) ≤ C_pin_pref := by dsimp only [C_pin_pref]; positivity
  have hCbadRaw0 : (0 : ℝ) ≤ C_bad_raw := by dsimp only [C_bad_raw]; positivity
  have hCsav0 : (0 : ℝ) ≤ C_sav0 := le_trans (by dsimp only [C_ep_base]; positivity) hCsav_geEp
  have hCpinSum0 : (0 : ℝ) ≤ C_pin_pref * (C_bad_raw + 8192 * C_w ^ p.Mstk + C_gbAll * C_w ^ p.Mstk + 4096 * C_w ^ p.Mstk + 3 * C_w ^ p.Mstk + B_pt) := by positivity
  have hClo1 : (1 : ℝ) ≤ C_lo_loss := hCloLoss_def ▸ le_max_left 1 _
  have hClo0 : (0 : ℝ) ≤ C_lo_loss := le_trans zero_le_one hClo1
  have hClo50_top : 50 * wtMax * ((d : ℝ) ^ 2 + 1) * (K_sl ^ 3 + 1) * ((D : ℝ) ^ 2 + 1) *
      ((C_S + 1) ^ 2 * C_e0 + (C_S + 1) ^ 2 * C_sav0 + 1) ≤ C_lo_loss := hCloLoss_def ▸ le_max_right 1 _
  have hCe0LeE_top : C_e0 ≤ C_lo_E := hCloE_def ▸ le_max_left _ _
  have hCloLeE_top : C_lo_loss ≤ C_lo_E := hCloE_def ▸ le_max_right _ _
  have hCloE0 : (0 : ℝ) ≤ C_lo_E := le_trans hClo0 hCloLeE_top
  have hCwtl0_lo : 0 ≤ C_wt_l := le_trans zero_le_one hCwtl
  have hCpt0_lo : 0 ≤ C_pt := by dsimp only [C_pt]; unfold certEpsDir; positivity
  have hCb10_lo : 0 ≤ C_b1_late := by dsimp only [C_b1_late]; unfold certEpsDir; positivity
  have hCstkAll0_lo : 0 ≤ C_stk_all := by dsimp only [C_stk_all]; positivity
  have hCstk10_lo : 0 ≤ C_stk1 := by dsimp only [C_stk1, C_con]; positivity
  have hCgb0_lo : 0 ≤ C_gb := by dsimp only [C_gb]; unfold certEpsDir; have := p.C0_pos; have := p.eta1_pos; positivity
  have hCth0_lo : 0 ≤ C_th := by dsimp only [C_th]; unfold certAlphaDiscDerivMax; have := p.C0_pos; have := (lt_of_lt_of_le zero_lt_one p.huMax_ge1); have := p.eta1_pos; positivity
  have hCline0_lo : 0 ≤ C_line := by dsimp only [C_line]; unfold certEpsDir; positivity
  have hCd40_lo : 0 ≤ C_d4 := by dsimp only [C_d4]; positivity
  have hCe00_lo : 0 ≤ C_e0 := le_trans (by positivity) hCe0_geL
  have hCepBase0_lo : 0 ≤ C_ep_base := by dsimp only [C_ep_base]; positivity
  have hCsav0_lo : 0 ≤ C_sav0 := le_trans hCepBase0_lo hCsav_geEp
  clear hCe0_def hCsav0_def hWtMax_def hCloLoss_def hCloE_def
  have hcOldPos : 0 < c_old := by dsimp [c_old]; have := certBeta1LoConst_pos; unfold certMassDen; positivity
  -- Thresholds for `n` (`C_mm`, `N_sav`, `N_qsl`, `N_bj`, `N_kv` — ZERO `N_fv`/`N_sig`!):
  let C_mm : ℝ := 64 * C_wt_l * (40 * (q.Mfac : ℝ) * (C_e0 + 1) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 1) / c_step_g +
    128 * C_wt_l * C_lo_loss / c_step_g + 40 * ((q.Mfac : ℝ) + ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 1
  obtain ⟨N_mm, _, hNmm⟩ := exists_N_const_mul_log_pow_le_rpow (C := C_mm) (δ := δ) (by dsimp [δ, γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity) 2
  obtain ⟨N_sav, _, hNsav⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 64 * C_wt_l * ((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 / c_step_g + 1) (δ := p.eta1 / 12 - δ)
    (by dsimp [δ, γ]; have hEta := p.eta1_pos; have hM1 : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)
        have hDiv : p.eta1 / (16 * (q.Mfac : ℝ)) / 2 ≤ p.eta1 / 32 := by rw [div_div]; exact div_le_div_of_nonneg_left hEta.le (by norm_num) (by linarith only [hM1])
        linarith only [hEta, hDiv]) (4 * q.Mfac + 1)
  let C_qsl_b : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip + certMaxStageRate + 1
  have hCertEpsDirPos : (0 : ℝ) < 0.225 * certEpsDir := by unfold certEpsDir; norm_num
  have hCertMassDenPos : (0 : ℝ) < (certMassDen : ℝ) := by unfold certMassDen; norm_num
  have hStepLip0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; positivity
  have hCqslB0 : 0 ≤ C_qsl_b := by dsimp only [C_qsl_b]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos; have := lt_of_lt_of_le zero_lt_one p.huMax_ge1; have := p.eta1_pos; positivity
  obtain ⟨N_qsl, _, hNqsl⟩ := exists_N_const_mul_log_pow_le_rpow (C := C_qsl_b + 1) (δ := δ) (by dsimp [δ, γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity) 2
  obtain ⟨N_bj, _, hNbj⟩ := exists_N_const_mul_log_pow_le_rpow (C := 128 * C_bj / c_step_g + 4) (δ := p.eta1) p.eta1_pos 1
  let C_kv_lo : ℝ := 72 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_wt_l * max C_lo_E C_lo_Ep / c_step_g + 1)
  obtain ⟨N_kv, _, hNkv⟩ := exists_N_const_mul_log_pow_le_rpow (C := C_kv_lo) (δ := δ / 2) (by dsimp [δ, γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity) (d + 4 * q.Mfac + 1)
  let N_llo : ℕ := max (max N_cal4 N_reg) (max (max N_mm N_sav) (max (max N_qsl N_bj) N_kv))
  refine ⟨N_llo, le_trans hNcal100 (le_trans (le_max_left _ _) (le_max_left _ _)), fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 spec lam ε_win rStop hQSlLo rk r_tgt hRel wt W_max v_center pref₀ r_ref k₀ k k_act k₁ st₀ m₁ hmLe hk1Lt hW0 hWtB hWtScaleK hJoinZero hCenterPos hPos0 hNotB1_0 hNotHaz0 hNotSubst0 hNotGraz0 hHS0 hPre0 hStk0 hStk1_0 hNotRet0 A_win hAWin hASub hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 ρ_min D_lo D_hi μ_grid pLo _ _ hPtApprox hPtWtSum hWitApprox0 hWitSumAll hThinMax hEnvS
  rcases prefixFiberProb_pos_invariants hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 le_rfl hPos0 with
    ⟨hInit0, hInv0, hDisj0, hInv1_0, hPlEmp0⟩
  have hnL : max N_cal4 N_reg ≤ n := le_trans (le_max_left _ _) hnGe
  have hnR : max (max N_mm N_sav) (max (max N_qsl N_bj) N_kv) ≤ n := le_trans (le_max_right _ _) hnGe
  have hnCal : N_cal4 ≤ n := le_trans (le_max_left _ _) hnL
  have hnReg : N_reg ≤ n := le_trans (le_max_right _ _) hnL
  have hnMm : N_mm ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR)
  have hnSav : N_sav ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR)
  have hnR2 : max (max N_qsl N_bj) N_kv ≤ n := le_trans (le_max_right _ _) hnR
  have hnQsl : N_qsl ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR2)
  have hnBj : N_bj ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR2)
  have hnKv : N_kv ≤ n := le_trans (le_max_right _ _) hnR2
  have hn100 : 100 ≤ n := le_trans hNcal100 hnCal
  have hn3 : 3 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one hn3
  have hLPos : 0 < egloL n := lt_of_lt_of_le zero_lt_one hLGe1
  have hEps0_lo : 0 ≤ ε_win := by dsimp only [ε_win]; positivity
  rcases hCal4 n hnCal hn with ⟨hR0RB2, hRB2Pos, hRB2LeRbdy, hRbdyLeN, hmRB2LeN, hRB2Graz, hRB219, hRB2955,
    hMicroSqDiv, hMomMicro, hMomBdy, hMomRB2, hSn, hnDen, _, _, _, _, hBetaCap, _, hQslSmall, _, _, _, _, _⟩
  set R_bdy := Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
  set m_hi := Nat.floor ((n : ℝ) ^ (1 - γ))
  set B_inv : ℝ := (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)
  have hBinv1 : 1 ≤ B_inv := by
    have h1 : (1 : ℝ) ≤ (2 * C_rat) ^ q.Mfac := one_le_pow₀ (by linarith only [show (1 : ℝ) ≤ C_rat from le_max_left 1 _])
    have h2 : (1 : ℝ) ≤ (egloL n) ^ (7 * q.Mfac) := one_le_pow₀ hLGe1
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 4) := Real.one_le_rpow hn1 (by have := p.eta1_pos; positivity)
    dsimp only [B_inv]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hElig : StkResDevEligible r_ref := rk.2.1
  have hk0Lt : k₀ < k := rk.2.2.1
  have hkLeAct : k ≤ k_act := rk.2.2.2
  rcases hReg n hnReg hn (RB2 := RB2) hm r_ref hElig with ⟨hmGap, hk0AddN, hk0Lt1, hk1LeAct, hkActLe, _, hAllReg, _, hInvProdRef⟩
  change m_hi + 2 ≤ n / certMassDen at hmGap
  change k₀ + m_hi ≤ N at hk0AddN
  change k₀ < k₁ at hk0Lt1; change k₁ ≤ k_act at hk1LeAct; change k_act ≤ k₀ + m_hi at hkActLe
  have hm₁LeMhi : m₁ ≤ m_hi := by dsimp only [m₁, m_hi]; omega
  have hm₁LeGap : m₁ + 2 ≤ n / certMassDen := (Nat.add_le_add_right hm₁LeMhi 2).trans hmGap
  have hkLeN : k ≤ N := le_trans hkLeAct (le_trans hkActLe hk0AddN)
  have hk0LtN : k₀ < N := by omega
  have hDisjCells : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂) :=
    fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hpLo0 : ∀ i, 0 ≤ pLo i := fun i =>
    (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).1
  have hpLo1 : ∀ i, pLo i ≤ 1 := fun i =>
    (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).2
  set S1_tgt := r_tgt.template.nonRootOpenSlots.sigma fun i =>
    Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r_tgt.template.sig i d = true
  set S0_tgt := r_tgt.template.nonRootOpenSlots.sigma fun i =>
    Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r_tgt.template.sig i d = false
  set P_fac_tgt : ℝ := (∏ i ∈ r_tgt.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_tgt.template.region i))) *
    (∏ e ∈ S1_tgt, concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region e.1)) e.2)
  set V_tgt : ℝ := P_fac_tgt * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k
  set V_ref : ℝ := stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_ref k
  set G : ℝ := stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r_ref k
  have hInvTgt := hRel.invProd (hInvRef := ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdRef k hk1Lt.le hkLeAct⟩)
  have hVtgtEq : stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_tgt k = V_tgt := by
    unfold stkResVScaleFull; dsimp only [V_tgt, P_fac_tgt, S1_tgt]; rw [Finset.prod_sigma]; ring
  have hVtgt0 : 0 ≤ V_tgt := mul_nonneg
    (mul_nonneg (Finset.prod_nonneg fun i hi => (hInvTgt.1 i hi).le) (Finset.prod_nonneg fun e he => (hInvTgt.2.1 e he).le))
    (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r_tgt k)
  have hVref0 : 0 ≤ V_ref := by
    dsimp only [V_ref]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.2]
    exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k hk0Lt hkLeAct).1 i hi).le)
      (Finset.prod_nonneg fun e he => ((hAllReg k hk0Lt hkLeAct).2.1 e he).le))
      (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r_ref k)
  have hGPos : 0 ≤ G := by
    dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1]
    exact mul_nonneg (le_trans (by positivity) (hAllReg k hk0Lt hkLeAct).2.2.1) hVref0
  have hVrefToG : V_ref ≤ (egloL n / c_step_g) * G := by
    have hGVLo : c_step_g / egloL n ≤ stkResGV q r_ref k := (hAllReg k hk0Lt hkLeAct).2.2.1
    dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1]
    have hM := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGVLo hVref0) (show 0 ≤ egloL n / c_step_g by positivity)
    have hEq : (egloL n / c_step_g) * (c_step_g / egloL n * V_ref) = V_ref := by field_simp [hcStepPos.ne', hLPos.ne']
    linarith only [hM, hEq]
  have hWtVtgtToRef : W_max * V_tgt ≤ C_wt_l * V_ref := by rw [← hVtgtEq]; exact hWtScaleK
  have hWtVtgtToG : W_max * V_tgt ≤ (C_wt_l * egloL n / c_step_g) * G := by
    calc W_max * V_tgt ≤ C_wt_l * V_ref := hWtVtgtToRef
      _ ≤ C_wt_l * ((egloL n / c_step_g) * G) := mul_le_mul_of_nonneg_left hVrefToG hCwtl0_lo
      _ = (C_wt_l * egloL n / c_step_g) * G := by ring
  have hQSlWinK : ∀ c : PaperRefinedCell p.R0, (1 / 2 : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c ≤ concreteQSlCell hn M_dir RB2 k c := fun c =>
    (concreteQSlCell_window_ratio hn3 M_dir RB2 k₀ m₁ (by dsimp [m₁]; omega) c (by
      have h1 : (m₁ : ℝ) ≤ (m_hi : ℝ) := Nat.cast_le.mpr hm₁LeMhi
      have hB0 : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos; have := (lt_of_lt_of_le zero_lt_one p.huMax_ge1); have := p.eta1_pos; positivity
      exact le_trans (mul_le_mul_of_nonneg_right h1 hB0) (le_trans (le_trans hQslSmall (min_le_left _ _)) (by norm_num)))
      k (by omega) (by dsimp [m₁]; omega)).1
  -- Core saving inequalities:
  have hCmmT1_0 : 0 ≤ 64 * C_wt_l * (40 * (q.Mfac : ℝ) * (C_e0 + 1) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 1) / c_step_g :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCwtl0_lo) (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (add_nonneg hCe00_lo zero_le_one)) (by positivity)) zero_le_one)) hcStepPos.le
  have hCmmT2_0 : 0 ≤ 128 * C_wt_l * C_lo_loss / c_step_g :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCwtl0_lo) hClo0) hcStepPos.le
  have hCmmT3_0 : 0 ≤ 40 * ((q.Mfac : ℝ) + ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) := by positivity
  have hCmmPos : 0 ≤ C_mm := by dsimp only [C_mm]; exact add_nonneg (add_nonneg (add_nonneg hCmmT1_0 hCmmT2_0) hCmmT3_0) zero_le_one
  have hLogLeRpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
    have hB := hNmm n hnMm
    have hC1 : (1 : ℝ) ≤ C_mm := by dsimp only [C_mm]; exact le_add_of_nonneg_left (add_nonneg (add_nonneg hCmmT1_0 hCmmT2_0) hCmmT3_0)
    have hL2 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe1]
    exact le_trans (le_mul_of_one_le_left hLogPos.le hC1) (le_trans (mul_le_mul_of_nonneg_left hL2 (le_trans zero_le_one hC1)) hB)
  have hm₁DivN : (m₁ : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
    have h1 : (m₁ : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr hm₁LeMhi) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
    rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne']; simpa [sub_eq_add_neg, add_comm] using h1
  have hm₁LogDivN : ((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ) ≤ ε_win := by
    have h2 : (n : ℝ) ^ (-γ) * (n : ℝ) ^ δ = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
    exact le_trans (mul_le_mul hm₁DivN hLogLeRpow hLogPos.le (Real.rpow_nonneg hnPos.le _)) h2.le
  have hm₁DivEps : (m₁ : ℝ) / (n : ℝ) ≤ ε_win := le_trans (le_mul_of_one_le_right (by positivity) hLogGe1) hm₁LogDivN
  have hEpsSmall : 10 * ε_win ≤ 1 / 4 := by
    have hB := hNmm n hnMm
    have hC40 : (40 : ℝ) ≤ C_mm := by
      dsimp [C_mm]; have := q.Mfac_ge_66
      have : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (by omega : 1 ≤ q.Mfac)
      have h1 : (40 : ℝ) ≤ 40 * ((q.Mfac : ℝ) + ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) := by linarith only [this,show (0 : ℝ) ≤ ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) by positivity]
      linarith only [h1, hCmmT1_0, hCmmT2_0]
    have h40 : (40 : ℝ) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hLogGe1)) (le_trans (mul_le_mul_of_nonneg_right hC40 (by positivity)) hB)
    have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
    rw [hEq, mul_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h40]
  have hEpsLe1 : ε_win ≤ 1 := by linarith only [hEpsSmall]
  have hMicroBinv : ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv ≤
      8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) := by
    have hExp : (n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4) = (n : ℝ) ^ (-(p.eta1 / 12)) := by rw [← Real.rpow_add hnPos]; congr 1; ring
    calc ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv ≤ (8 * (n : ℝ) ^ (-(p.eta1 / 3))) * B_inv := mul_le_mul_of_nonneg_right hMicroSqDiv (by positivity)
      _ = 8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4)) := by dsimp [B_inv]; ring
      _ = _ := by rw [hExp]
  have hLowBinv : (RB2 : ℝ) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * B_inv ≤
      8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) := by
    have hRB10 : (RB2 : ℝ) ≤ (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0) :=
      le_trans hRB2Graz (Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num))
    have hM2 : (m_micro : ℝ) ^ 2 ≤ 8 * (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0) := by
      have h1 : (m_micro : ℝ) ^ 2 ≤ 8 * (RB2 : ℝ) * (n : ℝ) ^ (-(p.eta1 / 3)) := by
        have := (div_le_iff₀ (Nat.cast_pos.mpr hRB2Pos)).mp hMicroSqDiv; linarith only [this]
      have hR1 : (n : ℝ) ^ (-(p.eta1 / 3)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith only [p.eta1_pos])
      exact le_trans h1 (by have := mul_le_mul_of_nonneg_left hR1 (by positivity : (0 : ℝ) ≤ 8 * (RB2 : ℝ)); linarith only [this, hRB10])
    have hEta25 : (n : ℝ) ^ (p.eta1 / 4) ≤ (n : ℝ) ^ ((25 / 100 : ℝ) * certEps0) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by have hE : p.eta1 ≤ certEps0 := p.eta1_le_eps0; linarith only [hE])
    have hPowComb : (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0) * (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0) *
        (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((25 / 100 : ℝ) * certEps0) ≤ (n : ℝ) ^ (-(p.eta1 / 12)) := by
      rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by have hE : p.eta1 ≤ certEps0 := p.eta1_le_eps0; unfold certEps0 at hE ⊢; linarith only [hE])
    have hProd : (RB2 : ℝ) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * (n : ℝ) ^ (p.eta1 / 4) ≤
        8 * (n : ℝ) ^ (-(p.eta1 / 12)) := by
      calc (RB2 : ℝ) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * (n : ℝ) ^ (p.eta1 / 4)
          ≤ (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0) * ((8 * (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0)) * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * (n : ℝ) ^ ((25 / 100 : ℝ) * certEps0) :=
            mul_le_mul (mul_le_mul hRB10 (mul_le_mul_of_nonneg_right hM2 (Real.rpow_nonneg hnPos.le _)) (by positivity) (by positivity)) hEta25 (Real.rpow_nonneg hnPos.le _) (by positivity)
        _ = 8 * ((n : ℝ) ^ ((1 / 10 : ℝ) * certEps0) * (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0) * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((25 / 100 : ℝ) * certEps0)) := by ring
        _ ≤ 8 * (n : ℝ) ^ (-(p.eta1 / 12)) := mul_le_mul_of_nonneg_left hPowComb (by norm_num)
    calc (RB2 : ℝ) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * B_inv
        = ((2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac)) * ((RB2 : ℝ) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * (n : ℝ) ^ (p.eta1 / 4)) := by dsimp [B_inv]; ring
      _ ≤ ((2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac)) * (8 * (n : ℝ) ^ (-(p.eta1 / 12))) := mul_le_mul_of_nonneg_left hProd (by positivity)
      _ = _ := by ring
  have hCollBinv : (RB2 : ℝ) * ((1 / (n : ℝ)) * B_inv) ≤
      (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) := by
    have hRB10 : (RB2 : ℝ) ≤ (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0) :=
      le_trans hRB2Graz (Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num))
    have hEta25 : (n : ℝ) ^ (p.eta1 / 4) ≤ (n : ℝ) ^ ((25 / 100 : ℝ) * certEps0) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by have hE : p.eta1 ≤ certEps0 := p.eta1_le_eps0; linarith only [hE])
    have hProd : (RB2 : ℝ) * (1 / (n : ℝ)) * (n : ℝ) ^ (p.eta1 / 4) ≤ (n : ℝ) ^ (-(p.eta1 / 12)) := by
      have hInv : (1 / (n : ℝ)) = (n : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
      calc (RB2 : ℝ) * (1 / (n : ℝ)) * (n : ℝ) ^ (p.eta1 / 4)
          ≤ (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0) * (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ ((25 / 100 : ℝ) * certEps0) := by
            rw [← hInv]; exact mul_le_mul (mul_le_mul_of_nonneg_right hRB10 (by positivity)) hEta25 (Real.rpow_nonneg hnPos.le _) (by positivity)
        _ = (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0 + (-1 : ℝ) + (25 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
        _ ≤ (n : ℝ) ^ (-(p.eta1 / 12)) := Real.rpow_le_rpow_of_exponent_le hn1 (by have hE : p.eta1 ≤ certEps0 := p.eta1_le_eps0; unfold certEps0 at *; linarith only [hE])
    calc (RB2 : ℝ) * ((1 / (n : ℝ)) * B_inv) = ((2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac)) * ((RB2 : ℝ) * (1 / (n : ℝ)) * (n : ℝ) ^ (p.eta1 / 4)) := by dsimp [B_inv]; ring
      _ ≤ _ := by have := mul_le_mul_of_nonneg_left hProd (by positivity : 0 ≤ (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac)); exact this.trans_eq (by ring)
  have hEta12ToDelta : (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ (n : ℝ) ^ (-δ) := by
    have hSav := hNsav n hnSav
    have hL7 : (egloL n) ^ (7 * q.Mfac) ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by
      calc (egloL n) ^ (7 * q.Mfac) ≤ (egloL n) ^ (2 * (4 * q.Mfac + 1)) := pow_le_pow_right₀ hLGe1 (by omega)
        _ = ((egloL n) ^ 2) ^ (4 * q.Mfac + 1) := by rw [pow_mul]
        _ = (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by rw [egloL_sq_eq_log (by omega)]
    have hC1 : (1 : ℝ) ≤ 64 * C_wt_l * ((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 / c_step_g + 1 := by
      exact le_add_of_nonneg_left (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCwtl0_lo) (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) zero_le_one)) hCsav0_lo) hcStepPos.le)
    have h1 : (egloL n) ^ (7 * q.Mfac) ≤ (n : ℝ) ^ (p.eta1 / 12 - δ) :=
      le_trans hL7 (le_trans (le_mul_of_one_le_left (by positivity) hC1) hSav)
    calc (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))
        ≤ (n : ℝ) ^ (p.eta1 / 12 - δ) * (n : ℝ) ^ (-(p.eta1 / 12)) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPos.le _)
      _ = (n : ℝ) ^ (-δ) := by rw [← Real.rpow_add hnPos]; congr 1; ring
  have hLossTo128 : (C_wt_l * C_lo_loss) * ε_win * V_ref ≤ (1 / 128 : ℝ) * G := by
    have hB := hNmm n hnMm
    have hLLog : egloL n ≤ (Real.log (n : ℝ)) ^ 2 := by have hSq := egloL_sq_eq_log (by omega : 1 ≤ n); nlinarith only [hSq, hLGe1, hLogGe1]
    have hCLe : 128 * C_wt_l * C_lo_loss / c_step_g ≤ C_mm := by
      dsimp only [C_mm]; linarith only [hCmmT1_0, hCmmT3_0]
    have h1 : 128 * C_wt_l * C_lo_loss / c_step_g * egloL n ≤ (n : ℝ) ^ δ :=
      le_trans (mul_le_mul hCLe hLLog hLPos.le hCmmPos) hB
    have hFrac : (C_wt_l * C_lo_loss) * ε_win * (egloL n / c_step_g) ≤ 1 / 128 := by
      have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
      rw [hEq, show (C_wt_l * C_lo_loss) * (1 / (n : ℝ) ^ δ) * (egloL n / c_step_g) = (C_wt_l * C_lo_loss / c_step_g * egloL n) / (n : ℝ) ^ δ by ring, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
      linarith only [h1, show 128 * (C_wt_l * C_lo_loss / c_step_g * egloL n) = 128 * C_wt_l * C_lo_loss / c_step_g * egloL n by ring]
    calc (C_wt_l * C_lo_loss) * ε_win * V_ref ≤ (C_wt_l * C_lo_loss) * ε_win * ((egloL n / c_step_g) * G) :=
          mul_le_mul_of_nonneg_left hVrefToG (by dsimp [ε_win]; have : 0 ≤ C_wt_l := hCwtl0_lo; positivity)
      _ = ((C_wt_l * C_lo_loss) * ε_win * (egloL n / c_step_g)) * G := by ring
      _ ≤ (1 / 128 : ℝ) * G := mul_le_mul_of_nonneg_right hFrac hGPos
  have hKvLo : ∀ (E E' : ℝ), 0 ≤ E → 0 ≤ E' → E ≤ (C_wt_l * C_lo_E) * V_ref →
      E' ≤ (C_wt_l * C_lo_Ep) * (egloL n) ^ (7 * q.Mfac) * ε_win * V_ref →
      kvConst d * Real.sqrt (E * E') * lam ^ d ≤ (1 / 72 : ℝ) * G := fun E E' hE0 hE'0 hEB hE'B => by
    set C_M := C_wt_l * max C_lo_E C_lo_Ep
    have hCM0 : 0 ≤ C_M := mul_nonneg hCwtl0_lo (le_trans hClo0 (le_max_right _ _))
    have hE_G : E ≤ (C_M / c_step_g) * egloL n * G := by
      have h1 := le_trans hEB (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left C_lo_E C_lo_Ep) hCwtl0_lo) hVref0)
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left hVrefToG hCM0); exact h2.trans_eq (by ring)
    have hE'_G : E' ≤ (C_M / c_step_g) * (egloL n) ^ (7 * q.Mfac + 1) * (n : ℝ) ^ (-δ) * G := by
      have h1 := le_trans hE'B (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right C_lo_E C_lo_Ep) hCwtl0_lo) (by positivity)) (by dsimp [ε_win]; positivity)) hVref0)
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left hVrefToG (by dsimp [ε_win]; positivity))
      have hPow : (egloL n) ^ (7 * q.Mfac) * egloL n = (egloL n) ^ (7 * q.Mfac + 1) := (pow_succ _ _).symm
      dsimp only [ε_win] at h2
      calc E' ≤ (C_M / c_step_g) * ((egloL n) ^ (7 * q.Mfac) * egloL n) * (n : ℝ) ^ (-δ) * G := h2.trans_eq (by ring)
        _ = _ := by rw [hPow]
    have hL2 : (egloL n) ^ (7 * q.Mfac + 2) ≤ (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) := by
      calc (egloL n) ^ (7 * q.Mfac + 2) ≤ (egloL n) ^ (2 * (8 * q.Mfac + 2)) := pow_le_pow_right₀ hLGe1 (by omega)
        _ = ((egloL n) ^ 2) ^ (8 * q.Mfac + 2) := by rw [pow_mul]
        _ = (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) := by rw [egloL_sq_eq_log (by omega)]
    have hProd : E * E' ≤ ((C_M / c_step_g) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (-(δ / 2)) * G) ^ 2 := by
      have hRpowSq : ((n : ℝ) ^ (-(δ / 2))) ^ 2 = (n : ℝ) ^ (-δ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(δ / 2))) 2, ← Real.rpow_mul hnPos.le]; congr 1; push_cast; ring
      have hLogSq : ((Real.log (n : ℝ)) ^ (4 * q.Mfac + 1)) ^ 2 = (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) := by rw [← pow_mul]; congr 1; ring
      have hLPow : egloL n * (egloL n) ^ (7 * q.Mfac + 1) = (egloL n) ^ (7 * q.Mfac + 2) := by rw [← pow_succ']
      calc E * E' ≤ ((C_M / c_step_g) * egloL n * G) * ((C_M / c_step_g) * (egloL n) ^ (7 * q.Mfac + 1) * (n : ℝ) ^ (-δ) * G) :=
            mul_le_mul hE_G hE'_G hE'0 (by positivity)
        _ = (C_M / c_step_g) ^ 2 * (egloL n * (egloL n) ^ (7 * q.Mfac + 1)) * (n : ℝ) ^ (-δ) * G ^ 2 := by ring
        _ ≤ (C_M / c_step_g) ^ 2 * (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) * (n : ℝ) ^ (-δ) * G ^ 2 := by
            rw [hLPow]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (by positivity)) (Real.rpow_nonneg hnPos.le _)) (sq_nonneg _)
        _ = ((C_M / c_step_g) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (-(δ / 2)) * G) ^ 2 := by rw [mul_pow, mul_pow, mul_pow, hLogSq, hRpowSq]
    have hSqrt := le_trans (Real.sqrt_le_sqrt hProd) (by rw [Real.sqrt_sq (by positivity)])
    have hLamEq : lam ^ d = ((2 * (d : ℝ) + 20) ^ d) * (Real.log (n : ℝ)) ^ d := by dsimp only [lam]; rw [mul_pow]
    have hKVPos : 0 ≤ kvConst d := kvConst_nonneg d
    calc kvConst d * Real.sqrt (E * E') * lam ^ d
        ≤ kvConst d * ((C_M / c_step_g) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (-(δ / 2)) * G) * (((2 * (d : ℝ) + 20) ^ d) * (Real.log (n : ℝ)) ^ d) := by
          rw [hLamEq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrt hKVPos) (by positivity)
      _ = (1 / 72 : ℝ) * ((72 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_M / c_step_g)) * (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1)) * (n : ℝ) ^ (-(δ / 2)) * G := by
          rw [show d + 4 * q.Mfac + 1 = (4 * q.Mfac + 1) + d by omega, pow_add]; ring
      _ ≤ (1 / 72 : ℝ) * (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-(δ / 2)) * G := by
          have h1 : (72 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_M / c_step_g)) * (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) ≤ C_kv_lo * (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) := by
            dsimp only [C_kv_lo, C_M]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (mul_nonneg (mul_nonneg (by norm_num) hKVPos) (pow_nonneg (by positivity) d))) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans h1 (hNkv n hnKv)) (by norm_num)) (Real.rpow_nonneg hnPos.le _)) hGPos
      _ = (1 / 72 : ℝ) * G := by rw [mul_assoc ((1 / 72 : ℝ)), ← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hEpToELo : (C_wt_l * C_lo_Ep) * (egloL n) ^ (7 * q.Mfac) * ε_win ≤ C_wt_l * C_lo_E := by
    have hKv := hNkv n hnKv
    have hL7 : (egloL n) ^ (7 * q.Mfac) ≤ (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) := by
      calc (egloL n) ^ (7 * q.Mfac) ≤ (egloL n) ^ (2 * (d + 4 * q.Mfac + 1)) := pow_le_pow_right₀ hLGe1 (by omega)
        _ = ((egloL n) ^ 2) ^ (d + 4 * q.Mfac + 1) := by rw [pow_mul]
        _ = (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) := by rw [egloL_sq_eq_log (by omega)]
    have hC1 : C_wt_l * C_lo_Ep ≤ C_kv_lo := by
      dsimp only [C_kv_lo]
      have h1 : (1 : ℝ) ≤ kvConst d := one_le_kvConst_of_pos (by dsimp only [d]; omega)
      have h2 : (1 : ℝ) ≤ (2 * (d : ℝ) + 20) ^ d := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) d])
      have hCs1 : c_step_g ≤ 1 := by
        dsimp only [c_step_g]; rw [zpow_neg, zpow_natCast, inv_le_one₀ (by positivity)]; exact one_le_pow₀ (by linarith only [Real.one_le_exp q.K1_pos.le])
      have hM : C_wt_l * C_lo_Ep ≤ C_wt_l * max C_lo_E C_lo_Ep / c_step_g + 1 := by
        have hNN : 0 ≤ C_wt_l * max C_lo_E C_lo_Ep := mul_nonneg hCwtl0_lo (le_trans hClo0 (le_max_right _ _))
        have hDiv := (le_div_iff₀ hcStepPos).mpr (mul_le_of_le_one_right hNN hCs1)
        have hLe := mul_le_mul_of_nonneg_left (le_max_right C_lo_E C_lo_Ep) hCwtl0_lo
        linarith only [hDiv, hLe]
      have h3 : (1 : ℝ) ≤ 72 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) := by have := one_le_mul_of_one_le_of_one_le h1 h2; linarith only [this]
      exact le_trans hM (le_mul_of_one_le_left (by positivity) h3)
    have hProd1 : (C_wt_l * C_lo_Ep) * (egloL n) ^ (7 * q.Mfac) * ε_win ≤ 1 := by
      have h1 : (C_wt_l * C_lo_Ep) * (egloL n) ^ (7 * q.Mfac) ≤ (n : ℝ) ^ (δ / 2) :=
        le_trans (mul_le_mul hC1 hL7 (by positivity) (le_trans (by positivity) hC1)) hKv
      have h2 : (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-δ) ≤ 1 := by
        rw [← Real.rpow_add hnPos]; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by dsimp only [δ, γ]; have hγ : 0 < p.eta1 / (16 * (q.Mfac : ℝ)) := (by have := p.eta1_pos; have := q.Mfac_pos; positivity); linarith only [hγ])
      exact le_trans (mul_le_mul_of_nonneg_right h1 (by dsimp only [ε_win]; positivity)) h2
    have h1Le : (1 : ℝ) ≤ C_wt_l * C_lo_E := one_le_mul_of_one_le_of_one_le hCwtl
      (hClo1.trans hCloLeE_top)
    exact le_trans hProd1 h1Le
  -- Shared target `P_old`, `P_new`, `hLive`, `hPtFacLo`, `hPtSumMax`, `hGBSum`:
  let P_old : Finset (Fin r_tgt.pathLen) := stkResPOld r_tgt k₀
  let P_new : Finset (Fin r_tgt.pathLen) := stkResPNew r_tgt k₀
  have hPartP : P_old ∪ P_new = Finset.univ.filter (fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h); exact (Finset.mem_filter.mp h).2.1; exact (Finset.mem_filter.mp h).2.1
    · intro h; by_cases hO : j ∈ P_old
      · exact Or.inl hO
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hO⟩)
  have hDisjP : Disjoint P_old P_new := Finset.disjoint_left.mpr fun j h1 h2 => (Finset.mem_filter.mp h2).2.2 h1
  have hNotRetTgt0 : ¬ stkResRetired r_tgt k st₀ := hRel.not_retired hNotRet0
  have hRoot0 : r_tgt.root ∉ st₀.placed := fun hR => hNotRetTgt0 (Or.inl hR)
  have hGoodTgt : IsGoodStkIdx r_tgt := hRel.isGood hElig.1
  have hTgtPlGood : ∀ i ∈ r_tgt.template.nonRootPlacedSlots,
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r_tgt.template.region i)) ∧
      (∀ j₁ : Fin 10000, (band3RegionResCell (r_tgt.template.region i)).phase1Slice = some j₁ →
        (band3RegionResCell (r_tgt.template.region i)).coarseCell.2.1 < 150) ∧
      paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r_tgt.template.region i)) ≤ k₀ := fun i hi => by
    have hiRef := hRel.placed_mem_ref hi
    rw [hRel.hRegEq i]
    exact ⟨(hElig.2.2 _ hiRef).1, (hElig.2.2 _ hiRef).2,
      Finset.le_sup (f := fun i' => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r_ref.template.region i'))) hiRef⟩
  have hMidInj : Function.Injective (midSlot (m := r_tgt.pathLen)) := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hPlEq : r_tgt.template.nonRootPlacedSlots = (P_old ∪ P_new).image (midSlot (m := r_tgt.pathLen)) :=
    stkDev_placed_slots r_tgt k₀
  have hDisjO : Disjoint r_tgt.template.nonRootOpenSlots (P_new.image (midSlot (m := r_tgt.pathLen))) :=
    stkDev_open_disjoint r_tgt k₀

  have hLive : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r_tgt.pathLen)), ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r_tgt.template.region i)) ∧
      k₀ ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r_tgt.template.region i)) := fun i hi hNotO => by
    have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2.1
    by_cases hPl : r_tgt.template.isPlaced i = true
    · have hiMem : i ∈ r_tgt.template.nonRootPlacedSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩, hi0⟩
      have hG := hTgtPlGood i hiMem
      have hNotLt : ¬ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r_tgt.template.region i)) < k₀ := fun hLt => by
        unfold Band3PathTemplateRes.isPlaced at hPl; split_ifs at hPl with hOdd
        · exact hNotO ⟨⟨i.1 / 2, by have : i.1 < 2 * r_tgt.pathLen + 1 := i.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl, by
              have hEq : midSlot (⟨i.1 / 2, by have : i.1 < 2 * r_tgt.pathLen + 1 := i.2; omega⟩ : Fin r_tgt.pathLen) = i := Fin.ext (by dsimp [midSlot]; omega)
              rwa [hEq]⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
      have hGapI := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) (band3RegionResCell (r_tgt.template.region i)) hG.1
      have hEntI : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r_tgt.template.region i)) = k₀ := by omega
      exact ⟨hG.1, hEntI ▸ le_trans (Nat.le_add_right _ _) hGapI⟩
    · have hiOp : i ∈ r_tgt.template.nonRootOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hPl⟩, hi0⟩
      by_contra hNot; push Not at hNot
      by_cases hL : paperRefinedCellIsLive p.R0 (band3RegionResCell (r_tgt.template.region i))
      · exact hNotRetTgt0 (Or.inr ⟨i, hiOp, Or.inr (lt_trans (hNot hL) hk0Lt)⟩)
      · exact hNotRetTgt0 (Or.inr ⟨i, hiOp, Or.inl hL⟩)
  have hCardPlS1 : r_tgt.template.nonRootPlacedSlots.card + S1_tgt.card ≤ q.Mfac := by
    have hPlLe : r_tgt.template.nonRootPlacedSlots.card ≤ p.Mstk := by
      rw [r_tgt.template.nonRootPlacedSlots_eq_placedSlots]; exact le_trans r_tgt.template.placedSlots_card_le r_tgt.len.2
    have hOpLe : r_tgt.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r_tgt.len.2) 1)
    have hS1B : S1_tgt.card ≤ r_tgt.template.nonRootOpenSlots.card * q.D := by
      dsimp only [S1_tgt]; rw [Finset.card_sigma]
      calc _ ≤ ∑ _i ∈ r_tgt.template.nonRootOpenSlots, q.D := Finset.sum_le_sum fun _ _ => le_trans (Finset.card_le_univ _) hQD
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    exact stkDev_card_factors hPlLe hOpLe hS1B
  have hPNewLePl : P_new.card ≤ r_tgt.template.nonRootPlacedSlots.card := by
    rw [hPlEq, Finset.card_image_of_injective _ hMidInj, Finset.card_union_of_disjoint hDisjP]; omega
  have hPathLe : r_tgt.pathLen ≤ p.Mstk := r_tgt.len.2
  have hPtFacLo : ∀ (j : Fin r_tgt.pathLen), j ∈ P_new → ∀ (x : Fin n × Fin n)
      (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
      x ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r_tgt.template.region (midSlot j))) →
      pLo (loWitCoord spec st₀ m₁ A_win false (Sum.inl x) hxA) ≤
        K_fac * (concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r_tgt.template.region (midSlot j))) := fun j hj x hxA hxCell => by
    rcases hPtApprox j hj with ⟨hcA, _, hUpJ⟩
    set c := band3RegionResCell (r_tgt.template.region (midSlot j))
    have hxF : x ∈ st₀.openSet ∩ spec.cellPts c := Finset.mem_inter.mpr
      ⟨(mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hxA |>.elim fun _ h => (Finset.mem_inter.mp h).1, hxCell⟩
    have hEqP := pLo_loPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi false ⟨c, hcA⟩ x hxF hxA
    rw [show loWitCoord spec st₀ m₁ A_win false (Sum.inl x) hxA = loPtCoord spec st₀ m₁ A_win false x hxA from rfl]; dsimp only [pLo]; rw [hEqP]
    have hBetaProd : (0.225 * certEpsDir) ^ D ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d) := by
      rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
      exact Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; positivity) fun d _ =>
        betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) (hBetaCap k₀ hk0LtN.le d (c.band1Band d))
    have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c := Real.exp_pos _
    have hBtPos : 0 < (0.225 * certEpsDir) ^ D := by unfold certEpsDir; positivity
    have hIdealLe : stkResIdealFac hn M_dir RB2 r_tgt k₀ k j ≤
        (1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by
      unfold stkResIdealFac
      calc _ ≤ (concreteRhoCell n k c / (n : ℝ)) / ((0.225 * certEpsDir) ^ D * concreteQSlCell hn M_dir RB2 k₀ c) :=
            div_le_div_of_nonneg_left (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (by positivity) (mul_le_mul_of_nonneg_right hBetaProd hQPos.le)
        _ = _ := by field_simp [hBtPos.ne', hQPos.ne', hnPos.ne']
    calc seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl (Sum.inl ⟨⟨c, hcA⟩, ⟨x, hxF⟩⟩))
        ≤ (1 + 10 * ε_win) * stkResIdealFac hn M_dir RB2 r_tgt k₀ k j := hUpJ
      _ ≤ 2 * ((1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c) :=
          mul_le_mul (by linarith only [hEpsSmall]) hIdealLe (by unfold stkResIdealFac; exact div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) hQPos.le)) (by norm_num)
      _ = (2 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by ring
      _ ≤ K_fac * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) hQPos.le
  have hPtSumMax : ∀ (u : Fin n × Fin n) (hu : u ∈ seqGridActiveOpen spec st₀ A_win),
      (∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b u hu)) ≤ (2 * C_pt) * ε_win := fun u hu => by
    rcases (mem_seqGridActiveOpen_iff spec st₀ A_win u).mp hu with ⟨⟨c, hcA⟩, huC⟩
    have hW := hPtWtSum c hcA u huC
    have hcP := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk0LtN (hASub hcA)
    have hQLo : (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k₀ c :=
      hQSlLo c hcP.2.2.1 k₀ hcP.2.2.2
    have hDen : (n : ℝ) ≤ ((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c := by
      have h1 : (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) = ((n : ℝ) ^ 2) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
        rw [← Real.rpow_two (n : ℝ), ← Real.rpow_add hnPos]; congr 1; ring
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := by
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
      exact le_trans (h1 ▸ h2) (mul_le_mul_of_nonneg_left hQLo (sq_nonneg _))
    calc (∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b u hu))
        ≤ (2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c) := hW
      _ ≤ (2 * C_pt * (m₁ : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_left (by positivity) hnPos hDen
      _ = (2 * C_pt) * ((m₁ : ℝ) / (n : ℝ)) := by ring
      _ ≤ (2 * C_pt) * ε_win := mul_le_mul_of_nonneg_left hm₁DivEps (by positivity)
  have hGBSum : ∀ x : Fin n × Fin n, x ∉ st₀.placed →
      (∑ w₁ ∈ ((seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x).attach,
        ∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b w₁.1 (Finset.mem_filter.mp w₁.2).1)) ≤
      ((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win := fun x hxNP => by
    let fW : Fin n × Fin n → ℝ := fun w₁ =>
      if h : w₁ ∈ seqGridActiveOpen spec st₀ A_win then ∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b w₁ h) else 0
    have hEqS : (∑ w₁ ∈ ((seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x).attach,
        ∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b w₁.1 (Finset.mem_filter.mp w₁.2).1)) =
        ∑ w₁ ∈ (seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x, fW w₁ := by
      rw [← Finset.sum_attach ((seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x)]
      exact Finset.sum_congr rfl fun w₁ _ => by dsimp [fW]; rw [dif_pos (Finset.mem_filter.mp w₁.2).1]
    rw [hEqS]
    have hSub : ((seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x) ⊆
        A_win.biUnion fun c => (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st₀.placed x := fun w₁ hw₁ => by
      rcases Finset.mem_filter.mp hw₁ with ⟨hA, hGB⟩
      rcases (mem_seqGridActiveOpen_iff spec st₀ A_win w₁).mp hA with ⟨⟨c, hcA⟩, hwC⟩
      exact Finset.mem_biUnion.mpr ⟨c, hcA, Finset.mem_inter.mpr ⟨hwC, hGB⟩⟩
    have hfW0 : ∀ w₁, 0 ≤ fW w₁ := fun w₁ => by dsimp [fW]; split_ifs; exact Finset.sum_nonneg fun _ _ => hpLo0 _; exact le_rfl
    have hPerC : ∀ c ∈ A_win, (∑ w₁ ∈ (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st₀.placed x, fW w₁) ≤
        (C_gb * (2 * C_pt)) * ε_win := fun c hcA => by
      have hCardGB := card_activeCell_geomBlocked_le hn3 hR0RB2 hRB2Pos (le_trans hRB2LeRbdy hRbdyLeN) hm hRB2Graz
        (fun d b => hBetaCap k₀ hk0LtN.le d b) hCstk10_lo hk0LtN hDisj0 hInv1_0
        hNotB1_0 hNotHaz0 hNotSubst0 hNotGraz0 hStk1_0 (fun c' hL hEx => hQSlLo c' hL k₀ hEx) hMomRB2 c (hASub hcA) x hxNP
      have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c := Real.exp_pos _
      calc ∑ w₁ ∈ (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st₀.placed x, fW w₁
          ≤ ∑ _w₁ ∈ (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st₀.placed x,
              (2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c) := Finset.sum_le_sum fun w₁ hw₁ => by
            have hwC := (Finset.mem_inter.mp hw₁).1
            have hwA : w₁ ∈ seqGridActiveOpen spec st₀ A_win := Finset.mem_biUnion.mpr ⟨c, hcA, hwC⟩
            dsimp only [fW]; rw [dif_pos hwA]; exact hPtWtSum c hcA w₁ hwC
        _ = ((((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st₀.placed x).card : ℝ)) *
              ((2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_gb * (n : ℝ) * Real.log (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c) *
              ((2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c)) :=
            mul_le_mul_of_nonneg_right hCardGB (by positivity)
        _ = (C_gb * (2 * C_pt)) * (((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := by field_simp [hnPos.ne', hQPos.ne'] <;> ring
        _ ≤ (C_gb * (2 * C_pt)) * ε_win := mul_le_mul_of_nonneg_left hm₁LogDivN (by positivity)
    have hACard : (A_win.card : ℝ) ≤ (K_ref : ℝ) := by
      exact_mod_cast Finset.card_le_card fun c hc => (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk0LtN (hASub hc)).1
    calc ∑ w₁ ∈ (seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x, fW w₁
        ≤ ∑ c ∈ A_win, ∑ w₁ ∈ (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st₀.placed x, fW w₁ :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => hfW0 _) (Finset.sum_biUnion_le fun _ _ => hfW0 _)
      _ ≤ ∑ _c ∈ A_win, (C_gb * (2 * C_pt)) * ε_win := Finset.sum_le_sum hPerC
      _ = (A_win.card : ℝ) * ((C_gb * (2 * C_pt)) * ε_win) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win := by
          have := mul_le_mul_of_nonneg_right hACard (show 0 ≤ (C_gb * (2 * C_pt)) * ε_win by positivity)
          exact this.trans_eq (by ring)
  -- Shared polymorphic weighted 9-polynomial compiler + bounder parameterized by `(m_l1, s1Slot, s1Dir, Base_good)`!
  have hBuild9 : ∀ {m_l1 : ℕ} (s1Slot : Fin m_l1 → Fin (2 * r_tgt.pathLen + 1)) (s1Dir : Fin m_l1 → PaperBand1DirIdx p.R0)
      (hS1Mem : ∀ e : Fin m_l1, s1Slot e ∈ r_tgt.template.nonRootOpenSlots ∧ r_tgt.template.sig (s1Slot e) (s1Dir e) = true)
      (hS1Inj : Function.Injective (fun e => (s1Slot e, s1Dir e)))
      (hS1Zero : k₀ = 0 → ∀ i ∈ r_tgt.template.nonRootOpenSlots, ∀ d_i : PaperBand1DirIdx p.R0, r_tgt.template.sig i d_i = true → ∃ e : Fin m_l1, s1Slot e = i ∧ s1Dir e = d_i)
      (hS1Pos : k₀ ≠ 0 → m_l1 = 0)
      (Base_good : Finset (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n))
      (hBgSub : Base_good ⊆ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r_tgt.pathLen)), IsSlotActiveAt st₀ P_old i (f i)) ∧ ¬ IsStkBaseBad st₀ P_new f)
      (hBgK0 : k₀ ≠ 0 → ∀ f ∈ Base_good, ∀ i ∈ r_tgt.template.nonRootOpenSlots, siteStateSig st₀ (f i) = r_tgt.template.sig i)
      (hWitSumLo : ∀ (e : Fin m_l1) f, f ∈ Base_good →
        (∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter (seqGridWitActive spec st₀ A_win)).attach,
          pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) ≤
        K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region (s1Slot e))) (s1Dir e))
      (hBase0 :
        let candWit := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
          seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
        let I_base := (Base_good.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
          (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
        (∑ fw ∈ I_base, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤ C_e0 * V_tgt)
      (hMean0 :
        let candWit := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
          seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
        let I_base := (Base_good.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
          (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
        |(∑ fw ∈ I_base, wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) - v_center| ≤ (1 / 16 : ℝ) * G)
      (hColl0 :
        let candWit := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
          seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
        let I_base := (Base_good.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
          (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
        ∀ (e₀ : Fin m_l1) (I_sub : Finset _), I_sub ⊆ I_base →
          (∀ fw ∈ I_sub, ∃ x : Fin n × Fin n, fw.2 e₀ = Sum.inl x) →
          (∀ fw₁ ∈ I_sub, ∀ fw₂ ∈ I_sub, fw₁.1 = fw₂.1 → (∀ e, e ≠ e₀ → fw₁.2 e = fw₂.2 e) → fw₁.2 e₀ = fw₂.2 e₀) →
          (∑ fw ∈ I_sub, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
            (C_pin_pref * B_pt) * ((1 / (n : ℝ)) * B_inv) * V_tgt),
      ∃ (H_lo : Fin (8 + 1) → Finset (Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))))
        (w_lo : Fin (8 + 1) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) → ℝ)
        (E_lo E'_lo : Fin (8 + 1) → ℝ),
        (∀ j, ∀ e ∈ H_lo j, 0 ≤ w_lo j e) ∧ (∀ j, ∀ e ∈ H_lo j, e.card ≤ d) ∧
        (∀ j, 0 ≤ E'_lo j) ∧ (∀ j, E'_lo j ≤ E_lo j) ∧
        (∀ j, partialExpect pLo (H_lo j) (w_lo j) ∅ ≤ E_lo j) ∧
        (∀ j, ∀ A, A.Nonempty → partialExpect pLo (H_lo j) (w_lo j) A ≤ E'_lo j) ∧
        (∀ j, kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam ^ d ≤ (1 / 72 : ℝ) * G) ∧
        (|partialExpect pLo (H_lo 0) (w_lo 0) ∅ - v_center| ≤ (1 / 16 : ℝ) * G) ∧
        ((∑ j : Fin 8, partialExpect pLo (H_lo j.succ) (w_lo j.succ) ∅) ≤ (1 / 16 : ℝ) * G) ∧
        (∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
          0 < μ_grid.prob s →
          k ≤ prefixStop rStop (gluePrefixSuffix (stkResDevWinK0 rk) pref₀ (fun i => (s.ω_seq i).st)) →
          ¬ stkResRetired r_ref k (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
          ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
          hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) -
            (∑ j : Fin 8, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) ≤
            ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st, wt f) := by
    intro m_l1 s1Slot s1Dir hS1Mem hS1Inj hS1Zero hS1Pos Base_good hBgSub hBgK0 hWitSumLo hBase0 hMean0 hColl0
    let m_l0 : ℕ := S0_tgt.card
    let eS0 : Fin m_l0 ≃ {x // x ∈ S0_tgt} := S0_tgt.equivFin.symm
    let s0Slot : Fin m_l0 → Fin (2 * r_tgt.pathLen + 1) := fun e => (eS0 e).1.1
    let s0Dir : Fin m_l0 → PaperBand1DirIdx p.R0 := fun e => (eS0 e).1.2
    have hS0Mem : ∀ e : Fin m_l0, s0Slot e ∈ r_tgt.template.nonRootOpenSlots ∧ r_tgt.template.sig (s0Slot e) (s0Dir e) = false := fun e =>
      ⟨(Finset.mem_sigma.mp (eS0 e).2).1, (Finset.mem_filter.mp (Finset.mem_sigma.mp (eS0 e).2).2).2⟩
    have hCardMl1 : m_l1 ≤ S1_tgt.card := by
      have hInj' : Function.Injective (fun e : Fin m_l1 => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r_tgt.pathLen + 1), PaperBand1DirIdx p.R0)) := fun a b h =>
        hS1Inj (Prod.ext (congrArg Sigma.fst h) (congrArg (fun z : Σ _ : Fin (2 * r_tgt.pathLen + 1), PaperBand1DirIdx p.R0 => z.2) h))
      calc m_l1 = ((Finset.univ : Finset (Fin m_l1)).image (fun e => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r_tgt.pathLen + 1), PaperBand1DirIdx p.R0))).card := by
            rw [Finset.card_image_of_injective _ hInj', Finset.card_univ, Fintype.card_fin]
        _ ≤ S1_tgt.card := Finset.card_le_card fun _ hx => by
            rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
            exact Finset.mem_sigma.mpr ⟨(hS1Mem e).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS1Mem e).2⟩⟩
    have hDegBase : P_new.card + m_l1 + 2 ≤ d :=
      Nat.add_le_add_right (le_trans (Nat.add_le_add hPNewLePl hCardMl1) hCardPlS1) 2
    have hDegBase1 : P_new.card + m_l1 + 1 ≤ d :=
      le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) hDegBase
    have hCardMl0 : (m_l0 : ℝ) ≤ (2 * (p.Mstk : ℝ) + 1) * (D : ℝ) := by
      have hOpLe : r_tgt.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
        le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hPathLe) 1)
      have hS0Le : m_l0 ≤ (2 * p.Mstk + 1) * D := by
        dsimp only [m_l0, S0_tgt]; rw [Finset.card_sigma]
        calc _ ≤ ∑ _i ∈ r_tgt.template.nonRootOpenSlots, D := Finset.sum_le_sum fun _ _ => Finset.card_le_univ _
          _ = r_tgt.template.nonRootOpenSlots.card * D := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (2 * p.Mstk + 1) * D := Nat.mul_le_mul_right D hOpLe
      exact_mod_cast hS0Le
    let placedNewPts : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Finset (Fin n × Fin n) := fun f => P_new.image fun j => f (midSlot j)
    let openPts : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Finset (Fin n × Fin n) := fun f => r_tgt.template.nonRootOpenSlots.image f
    let reqLine1 : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Fin m_l1 → PaperBand1LineIdx n p.R0 := fun f e => band1LineOfPtDir (s1Dir e) (f (s1Slot e))
    let excl1 : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Fin m_l1 → Finset (Fin n × Fin n) := fun f e => {f (s1Slot e)}
    let reqLine0 : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Fin m_l0 → PaperBand1LineIdx n p.R0 := fun f e₀ => band1LineOfPtDir (s0Dir e₀) (f (s0Slot e₀))
    let excl0 : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Fin m_l0 → Finset (Fin n × Fin n) := fun f e₀ => {f (s0Slot e₀)}
    let candWit1 := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (excl1 f e)
    let candWit0 := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (e₀ : Fin m_l0) => seqGridCandWit spec st₀ m₁ (reqLine0 f e₀) (excl0 f e₀)
    let mustPts := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      placedNewPts f ∪ realWitPts seqGridWitRealPt w
    let I_base := (Base_good.sigma fun f => distinctWitTuples (candWit1 f)).filter fun fw =>
      (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    have hBgSubAct : Base_good ⊆ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).filter fun f =>
        ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r_tgt.pathLen)), IsSlotActiveAt st₀ P_old i (f i) := fun f hf => by
      rcases Finset.mem_filter.mp (hBgSub hf) with ⟨hG, hA, _⟩; exact Finset.mem_filter.mpr ⟨hG, hA⟩
    have hBgWt : ∀ f ∈ Base_good, 0 ≤ wt f ∧ wt f ≤ W_max := fun f hf => hWtB f (Finset.mem_filter.mp (hBgSub hf)).1
    have hBgGeo : ∀ f ∈ Base_good, Function.Injective f ∧
        (∀ i ∈ r_tgt.template.nonRootOpenSlots, f i ∈ st₀.openSet) ∧
        (∀ i ∈ r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen)),
         ∀ j ∈ r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen)), i ≠ j → p.R0 < bdyLineHeight (f i, f j)) := fun f hf => by
      rcases Finset.mem_filter.mp (hBgSub hf) with ⟨hG, hA, _⟩
      refine ⟨(Finset.mem_filter.mp hG).2.1, fun i hi => ?_, fun i _ j _ hne => (Finset.mem_filter.mp hG).2.2.2.2.1 i j hne⟩
      have hAi := hA i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, fun j hj => absurd hj (Finset.notMem_empty j)⟩)
      dsimp only [IsSlotActiveAt] at hAi
      rw [if_neg (fun ⟨j, hjO, hEq⟩ => by
        have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2; rw [hEq, Band3PathTemplateRes.isPlaced_midSlot] at hF
        have : j ∈ P_old ∪ P_new := Finset.mem_union_left _ hjO; rw [hPartP] at this; rw [(Finset.mem_filter.mp this).2] at hF; cases hF)] at hAi
      exact hAi
    set E'_base : ℝ := C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * V_tgt
    have hE'base0 : 0 ≤ E'_base := mul_nonneg (mul_nonneg (mul_nonneg hCepBase0_lo
      (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hVtgt0
    have hBaseNE : ∀ A' : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))), A'.Nonempty → A'.card ≤ d →
        (∑ fw ∈ I_base.filter (fun fw => A' ⊆ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2),
          ∏ i ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2 \ A', pLo i) ≤ E'_base := fun A' hA' hCard => by
      have hB := stk_base_partialExpect_nonempty_le (k₀ := k₀) (k_eval := k) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
        hm hmRB2LeN hRB2955 hCstk10_lo q hQD hInv0 hDisj0 hHS0 hStk1_0 hPre0
        (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWinK r_tgt hRoot0 P_old P_new hPartP hDisjP hLive A_win
        (loWitCoord spec st₀ m₁ A_win false) (fun h1 h2 hEq => (loWitCoord_injective h1 h2 hEq).2)
        s1Slot s1Dir hS1Mem hS1Inj Base_good hBgSubAct pLo hpLo0 (le_trans (by norm_num) (le_max_left 2 _))
        hPtFacLo hWitSumLo hBinv1 hInvTgt A' hA'
      have hIeq : I_base = (Base_good.sigma fun f => distinctWitTuples (candWit1 f)).filter fun fw =>
          (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e)) := by
        ext fw
        simp only [I_base, Finset.mem_filter, placedNewPts, Finset.forall_mem_image]

      let edgeR : (Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) →
          Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) := fun fw =>
        ((P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
            (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then loWitCoord spec st₀ m₁ A_win false (Sum.inl (fw.1 (midSlot j.1))) h else hA'.choose) ∪
          ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
            (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then loWitCoord spec st₀ m₁ A_win false (fw.2 e) h else hA'.choose))
      have hEdEq : ∀ fw, seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2 = edgeR fw := fun fw => by
        ext a; dsimp only [edgeR]; unfold seqGridLoBaseEdge; simp only [placedNewPts, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
        constructor
        · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
          · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
            refine ⟨⟨j, hj⟩, hjEq.symm ▸ huA, ?_⟩; rw [dif_pos huA, dif_pos (hjEq.symm ▸ huA)]; simp_rw [← hjEq]; rfl
          · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
        · rintro (⟨j, hjA, rfl⟩ | ⟨e, heA, rfl⟩)
          · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hjA, ?_⟩; rw [dif_pos hjA, dif_pos hjA]; rfl
          · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
      have hSumEq : (∑ fw ∈ I_base.filter (fun fw => A' ⊆ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2),
            ∏ i ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2 \ A', pLo i) =
          ∑ fw ∈ ((Base_good.sigma fun f => distinctWitTuples (candWit1 f)).filter fun fw =>
              (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))).filter
            (fun fw => A' ⊆ edgeR fw), ∏ i ∈ edgeR fw \ A', pLo i := by
        rw [hIeq]
        refine Finset.sum_congr ?_ fun fw _ => by rw [hEdEq fw]
        ext fw
        constructor
        · intro h; rcases Finset.mem_filter.mp h with ⟨h1, h2⟩
          rw [hEdEq fw] at h2; exact Finset.mem_filter.mpr ⟨h1, h2⟩
        · intro h; rcases Finset.mem_filter.mp h with ⟨h1, h2⟩
          rw [← hEdEq fw] at h2; exact Finset.mem_filter.mpr ⟨h1, h2⟩

      rw [hSumEq]
      have hAC : (A'.card : ℝ) ^ q.Mfac ≤ (d : ℝ) ^ q.Mfac := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hCard) _
      have hCwP : C_w ^ r_tgt.pathLen ≤ C_w ^ p.Mstk := pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left 64 C_stk1)) hPathLe
      refine le_trans hB ?_
      have hKfac0' : 0 ≤ K_fac := le_trans (by norm_num) (le_max_left 2 _)
      have hk2 : 0 ≤ ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) :=
        mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hKfac0 _)
      have hr0 := mul_nonneg hk2 (pow_nonneg (Nat.cast_nonneg (α := ℝ) d) q.Mfac)
      have hM1 := mul_le_mul (mul_le_mul_of_nonneg_left hAC hk2) hCwP (pow_nonneg hCw0 _) hr0
      have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul hM1 hMicroBinv
        (mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (zero_le_one.trans hBinv1))
        (mul_nonneg hr0 (pow_nonneg hCw0 _))) hVtgt0
      dsimp only [E'_base, C_ep_base, V_tgt, P_fac_tgt, S1_tgt, C_w, RB2, p] at hM2 ⊢; exact (le_of_eq (by ring)).trans (hM2.trans_eq (by ring))
    -- All 6 pinning bounds from public `stkRes_lo_pin_bundle`:
    rcases stkRes_lo_pin_bundle hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN hm hmRB2LeN hRB219 (by positivity)
        q hQD hk0LtN.le hInv0 hDisj0 hHS0 hStk1_0 hPre0 hNotHaz0 (fun c hL hEx => hQSlLo c hL k₀ hEx)
        hMomMicro hMomBdy hQSlWinK r_tgt hRoot0 P_old P_new hPartP hDisjP hLive A_win s1Slot s1Dir hS1Mem hS1Inj
        Base_good hBgSubAct pLo hpLo0 (le_trans (by norm_num) (le_max_left 2 _)) hBinv1 hPtFacLo hWitSumLo hInvTgt with
      ⟨hPinB1Raw, hPinPtRaw, hPinLowRaw, hPinAnyRaw, hPinColRaw, hPinGBRaw, _⟩
    set S_sav : ℝ := C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * V_tgt
    have hSsav0 : 0 ≤ S_sav := mul_nonneg (mul_nonneg (mul_nonneg hCsav0_lo
      (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hVtgt0
    have hE'bLeS : E'_base ≤ S_sav :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCsav_geEp (by positivity)) (Real.rpow_nonneg hnPos.le _)) hVtgt0
    have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2Pos
    have hPinLowSav : C_pin_pref * (3 * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * B_inv * V_tgt ≤ S_sav / (RB2 : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hRB2Pos)]
      have hCLe : C_pin_pref * (3 * C_w ^ p.Mstk) * (8 * (2 * C_rat) ^ q.Mfac) ≤ C_sav0 := by
        refine le_trans ?_ hCsav_gePin; dsimp only [C_pin_sav]
        have h1 : 3 * C_w ^ p.Mstk ≤ C_bad_raw + 8192 * C_w ^ p.Mstk + C_gbAll * C_w ^ p.Mstk + 4096 * C_w ^ p.Mstk + 3 * C_w ^ p.Mstk + B_pt := by
          linarith only [hCbadRaw0, hBpt0, show 0 ≤ (8192 + C_gbAll + 4096) * C_w ^ p.Mstk by positivity]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCpinPref0) (by linarith only [show 0 ≤ (2 * C_rat) ^ q.Mfac from pow_nonneg (mul_nonneg (by norm_num) hCrat0) _]) (by positivity) hCpinSum0
      have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLowBinv (by positivity : 0 ≤ C_pin_pref * (3 * C_w ^ p.Mstk))) hVtgt0
      have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (pow_nonneg hLPos.le (7 * q.Mfac))) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hVtgt0
      dsimp only [S_sav]; exact (le_of_eq (by ring)).trans (hM.trans ((le_of_eq (by ring)).trans hM2))
    have hPinB1Sav : C_pin_pref * (C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * B_inv * V_tgt ≤ S_sav / (RB2 : ℝ) := by
      have h1 : C_w ^ p.Mstk ≤ 3 * C_w ^ p.Mstk := by linarith only [show 0 ≤ C_w ^ p.Mstk by positivity]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCpinPref0)
        (by positivity : 0 ≤ (m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0))) (zero_le_one.trans hBinv1)) hVtgt0
      exact le_trans h2 hPinLowSav
    have hCollSav : (C_pin_pref * B_pt) * ((1 / (n : ℝ)) * B_inv) * V_tgt ≤ S_sav / (RB2 : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hRB2Pos)]
      have hCLe : C_pin_pref * B_pt * ((2 * C_rat) ^ q.Mfac) ≤ C_sav0 := by
        refine le_trans ?_ hCsav_gePin; dsimp only [C_pin_sav]
        have h1 : B_pt ≤ C_bad_raw + 8192 * C_w ^ p.Mstk + C_gbAll * C_w ^ p.Mstk + 4096 * C_w ^ p.Mstk + 3 * C_w ^ p.Mstk + B_pt := by
          linarith only [hCbadRaw0, show 0 ≤ (8192 + C_gbAll + 4096 + 3) * C_w ^ p.Mstk by positivity]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCpinPref0) (by linarith only [show 0 ≤ (2 * C_rat) ^ q.Mfac from pow_nonneg (mul_nonneg (by norm_num) hCrat0) _]) (by positivity) hCpinSum0
      have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCollBinv (by positivity : 0 ≤ C_pin_pref * B_pt)) hVtgt0
      have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (pow_nonneg hLPos.le (7 * q.Mfac))) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hVtgt0
      dsimp only [S_sav]; exact (le_of_eq (by ring)).trans (hM.trans ((le_of_eq (by ring)).trans hM2))
    have hPinAnySav : C_pin_pref * (4096 * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V_tgt ≤ S_sav := by
      have hCLe : C_pin_pref * (4096 * C_w ^ p.Mstk) * (8 * (2 * C_rat) ^ q.Mfac) ≤ C_sav0 := by
        refine le_trans ?_ hCsav_gePin; dsimp only [C_pin_sav]
        have h1 : 4096 * C_w ^ p.Mstk ≤ C_bad_raw + 8192 * C_w ^ p.Mstk + C_gbAll * C_w ^ p.Mstk + 4096 * C_w ^ p.Mstk + 3 * C_w ^ p.Mstk + B_pt := by
          linarith only [hCbadRaw0, hBpt0, show 0 ≤ (8192 + C_gbAll + 3) * C_w ^ p.Mstk by positivity]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCpinPref0) (by linarith only [show 0 ≤ (2 * C_rat) ^ q.Mfac from pow_nonneg (mul_nonneg (by norm_num) hCrat0) _]) (by positivity) hCpinSum0
      have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMicroBinv (by positivity : 0 ≤ C_pin_pref * (4096 * C_w ^ p.Mstk))) hVtgt0
      have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (pow_nonneg hLPos.le (7 * q.Mfac))) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hVtgt0
      dsimp only [S_sav]; exact (le_of_eq (by ring)).trans (hM.trans ((le_of_eq (by ring)).trans hM2))
    have hPinColSav : C_pin_pref * (8192 * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V_tgt ≤ S_sav := by
      have hCLe : C_pin_pref * (8192 * C_w ^ p.Mstk) * (8 * (2 * C_rat) ^ q.Mfac) ≤ C_sav0 := by
        refine le_trans ?_ hCsav_gePin; dsimp only [C_pin_sav]
        have h1 : 8192 * C_w ^ p.Mstk ≤ C_bad_raw + 8192 * C_w ^ p.Mstk + C_gbAll * C_w ^ p.Mstk + 4096 * C_w ^ p.Mstk + 3 * C_w ^ p.Mstk + B_pt := by
          linarith only [hCbadRaw0, hBpt0, show 0 ≤ (C_gbAll + 4096 + 3) * C_w ^ p.Mstk by positivity]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCpinPref0) (by linarith only [show 0 ≤ (2 * C_rat) ^ q.Mfac from pow_nonneg (mul_nonneg (by norm_num) hCrat0) _]) (by positivity) hCpinSum0
      have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMicroBinv (by positivity : 0 ≤ C_pin_pref * (8192 * C_w ^ p.Mstk))) hVtgt0
      have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (pow_nonneg hLPos.le (7 * q.Mfac))) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hVtgt0
      dsimp only [S_sav]; exact (le_of_eq (by ring)).trans (hM.trans ((le_of_eq (by ring)).trans hM2))
    have hPinGBSav : C_pin_pref * (C_gbAll * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V_tgt ≤ S_sav := by
      have hCLe : C_pin_pref * (C_gbAll * C_w ^ p.Mstk) * (8 * (2 * C_rat) ^ q.Mfac) ≤ C_sav0 := by
        refine le_trans ?_ hCsav_gePin; dsimp only [C_pin_sav]
        have h1 : C_gbAll * C_w ^ p.Mstk ≤ C_bad_raw + 8192 * C_w ^ p.Mstk + C_gbAll * C_w ^ p.Mstk + 4096 * C_w ^ p.Mstk + 3 * C_w ^ p.Mstk + B_pt := by
          linarith only [hCbadRaw0, hBpt0, show 0 ≤ (8192 + 4096 + 3) * C_w ^ p.Mstk by positivity]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCpinPref0) (by linarith only [show 0 ≤ (2 * C_rat) ^ q.Mfac from pow_nonneg (mul_nonneg (by norm_num) hCrat0) _]) (by positivity) hCpinSum0
      have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMicroBinv (by positivity : 0 ≤ C_pin_pref * (C_gbAll * C_w ^ p.Mstk))) hVtgt0
      have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (pow_nonneg hLPos.le (7 * q.Mfac))) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hVtgt0
      dsimp only [S_sav]; exact (le_of_eq (by ring)).trans (hM.trans ((le_of_eq (by ring)).trans hM2))
    have hSavLeEps : S_sav ≤ C_sav0 * ε_win * V_tgt := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEta12ToDelta (show 0 ≤ C_sav0 by positivity)) hVtgt0
      dsimp only [S_sav, ε_win]; exact (le_of_eq (by ring)).trans (h1.trans_eq (by ring))
    have hSavDivRB2 : S_sav / (RB2 : ℝ) ≤ S_sav := div_le_self hSsav0 hRB2Ge1
    have hCe0_0 : 0 ≤ C_e0 := hCe00_lo
    have hCb10_pre : 0 ≤ C_b1_late := hCb10_lo
    -- Instantiate ALL 8 unweighted loss masters on `r_tgt` (`hL0..hL7`), then lift to weighted `wt_loss` via `wt ≤ W_max`!
    have hL0 := seqGrid_lossD1_partialExpect_le (m := r_tgt.pathLen) (d_max := d) hn st₀ A_win r_tgt.template.nonRootOpenSlots P_new Base_good s1Slot s1Dir
      pLo hpLo0 (B_thin := C_th * ε_win) (E_base := C_e0 * V_tgt) (E'_base := S_sav) (B_pinPt := S_sav) (B_collWit := S_sav)
      (mul_nonneg hCth0_lo hEps0_lo)
      (mul_nonneg hCe0_0 hVtgt0) hSsav0 hSsav0 hSsav0
      (fun v => le_trans (hThinMax v) (by
        have hEq : (m₁ : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * Real.log (n : ℝ) / (n : ℝ)) = C_th * (((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := by dsimp [C_th]; ring
        rw [hEq]; exact mul_le_mul_of_nonneg_left hm₁LogDivN hCth0_lo))
      hDegBase1 hBase0 (fun A' hA' hC => le_trans (hBaseNE A' hA' hC) hE'bLeS)
      (fun i hi u => le_trans (hPinPtRaw i hi u) (le_trans hPinB1Sav hSavDivRB2))
      (fun e₀ I_sub hS hR hU => le_trans (hColl0 e₀ I_sub hS hR hU) (le_trans hCollSav hSavDivRB2))
    let I_0 := I_base.sigma fun fw => openPts fw.1 ∪ mustPts fw.1 fw.2
    let ed_0 : (Σ _ : (Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁), Fin n × Fin n) →
        Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) :=
      fun x => insert (loThinCoord spec st₀ m₁ A_win x.2) (seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts x.1.1) x.1.2)
    let L_fam1 : Finset (Fin (2 * r_tgt.pathLen + 1) × PaperBand1DirIdx p.R0) := Finset.univ.image fun e : Fin m_l1 => (s1Slot e, s1Dir e)
    let extraWits_1 := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      (Finset.univ : Finset (Fin m_l1)).biUnion fun e => (candWit1 f e).erase (w e)
    have hL1 := seqGrid_lossSingleBand1_partialExpect_le (d_max := d) hn st₀ A_win r_tgt.template.nonRootOpenSlots P_new Base_good
      (fun f hf => ⟨(hBgGeo f hf).1, (hBgGeo f hf).2.2⟩) s1Slot s1Dir (fun e => (hS1Mem e).1) L_fam1
      (fun sd hsd => by rcases Finset.mem_image.mp hsd with ⟨e, _, rfl⟩; exact Finset.mem_union_left _ (hS1Mem e).1)
      extraWits_1 (fun f _ w u hu => by
        rcases Finset.mem_biUnion.mp hu with ⟨e, _, huE⟩; rcases Finset.mem_erase.mp huE with ⟨hNe, hIn⟩
        refine ⟨(s1Slot e, s1Dir e), Finset.mem_image_of_mem _ (Finset.mem_univ _), hIn, fun e' h1 h2 => ?_⟩
        have hEqE : e = e' := hS1Inj (Prod.ext h1 h2); exact hEqE ▸ hNe)
      (wtC := (m_l1 : ℝ)) (Nat.cast_nonneg _) pLo hpLo0 (B_b1 := C_b1_late * ε_win) (E_base := C_e0 * V_tgt) (E'_base := S_sav) (B_pinB1 := S_sav) (B_collWit := S_sav)
      (mul_nonneg hCb10_pre hEps0_lo) (mul_nonneg hCe0_0 hVtgt0) hSsav0 hSsav0 hSsav0
      (fun f _ sd _ => le_trans (hWitSumAll _ _) (mul_le_mul_of_nonneg_left hm₁DivEps hCb10_pre))
      hDegBase1 hBase0 (fun A' hA' hC => le_trans (hBaseNE A' hA' hC) hE'bLeS)
      (fun i hi l => le_trans (hPinB1Raw i hi l) (le_trans hPinB1Sav hSavDivRB2))
      (fun e₀ I_sub hS hR hU => le_trans (hColl0 e₀ I_sub hS hR hU) (le_trans hCollSav hSavDivRB2))
    let I_1 := I_base.sigma fun fw => ((extraWits_1 fw.1 fw.2).filter (seqGridWitActive spec st₀ A_win)) ×ˢ (Finset.univ : Finset Bool)
    let L_fam2 : Finset (Fin (2 * r_tgt.pathLen + 1) × PaperBand1DirIdx p.R0) := Finset.univ.image fun e₀ : Fin m_l0 => (s0Slot e₀, s0Dir e₀)
    let extraWits_2 := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (_ : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      (Finset.univ : Finset (Fin m_l0)).biUnion fun e₀ => candWit0 f e₀
    have hL2 := seqGrid_lossSingleBand1_partialExpect_le (d_max := d) hn st₀ A_win r_tgt.template.nonRootOpenSlots P_new Base_good
      (fun f hf => ⟨(hBgGeo f hf).1, (hBgGeo f hf).2.2⟩) s1Slot s1Dir (fun e => (hS1Mem e).1) L_fam2
      (fun sd hsd => by rcases Finset.mem_image.mp hsd with ⟨e₀, _, rfl⟩; exact Finset.mem_union_left _ (hS0Mem e₀).1)
      extraWits_2 (fun f _ w u hu => by
        rcases Finset.mem_biUnion.mp hu with ⟨e₀, _, hIn⟩
        refine ⟨(s0Slot e₀, s0Dir e₀), Finset.mem_image_of_mem _ (Finset.mem_univ _), hIn, fun e h1 h2 => by
          have hT := (hS1Mem e).2; have hF := (hS0Mem e₀).2; rw [← h1, ← h2, hF] at hT; cases hT⟩)
      (wtC := (m_l0 : ℝ)) (Nat.cast_nonneg _) pLo hpLo0 (B_b1 := C_b1_late * ε_win) (E_base := C_e0 * V_tgt) (E'_base := S_sav) (B_pinB1 := S_sav) (B_collWit := S_sav)
      (mul_nonneg hCb10_pre hEps0_lo) (mul_nonneg hCe0_0 hVtgt0) hSsav0 hSsav0 hSsav0
      (fun f _ sd _ => le_trans (hWitSumAll _ _) (mul_le_mul_of_nonneg_left hm₁DivEps hCb10_pre))
      hDegBase1 hBase0 (fun A' hA' hC => le_trans (hBaseNE A' hA' hC) hE'bLeS)
      (fun i hi l => le_trans (hPinB1Raw i hi l) (le_trans hPinB1Sav hSavDivRB2))
      (fun e₀ I_sub hS hR hU => le_trans (hColl0 e₀ I_sub hS hR hU) (le_trans hCollSav hSavDivRB2))
    let I_2 := I_base.sigma fun fw => ((extraWits_2 fw.1 fw.2).filter (seqGridWitActive spec st₀ A_win)) ×ˢ (Finset.univ : Finset Bool)
    let otherLines := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (pt : Fin n × Fin n) =>
      ((Finset.univ : Finset (PaperBand1DirIdx p.R0)).image fun d_i => band1LineOfPtDir d_i pt).filter fun l =>
        st₀.lineState l = 0 ∧ (∀ e : Fin m_l1, reqLine1 f e ≠ l) ∧ (∀ e₀ : Fin m_l0, reqLine0 f e₀ ≠ l)
    let extraPairs_3 := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      (mustPts f w).biUnion fun pt => (otherLines f pt).biUnion fun l =>
        let Ω := seqGridCandWit spec st₀ m₁ l {pt}
        Ω.biUnion fun w₁ => (Ω.erase w₁).image fun w₂ => (w₁, w₂)
    have hL3 := seqGrid_lossD2Rej_partialExpect_le hn st₀ A_win r_tgt.template.nonRootOpenSlots P_new Base_good
      (fun f hf => ⟨(hBgGeo f hf).1, (hBgGeo f hf).2.2⟩) s1Slot s1Dir (fun e => (hS1Mem e).1) otherLines
      (fun f _ pt l hl => by
        rcases Finset.mem_filter.mp hl with ⟨hlImg, _, hNe1, _⟩
        rcases Finset.mem_image.mp hlImg with ⟨d_i, _, rfl⟩
        exact ⟨mem_latticeLinePts_band1LineOfPtDir d_i pt, fun e => (hNe1 e).symm⟩)
      scaleRej (by dsimp [scaleRej, K_sl]; positivity) pLo hpLo0 (B_b1 := C_b1_late * ε_win) (E_base := C_e0 * V_tgt) (E'_base := S_sav) (B_pinB1 := S_sav) (B_collWit := S_sav)
      (mul_nonneg hCb10_pre hEps0_lo) (mul_nonneg hCe0_0 hVtgt0) hSsav0 hSsav0 hSsav0
      (fun l => le_trans (hWitSumAll l ∅) (mul_le_mul_of_nonneg_left hm₁DivEps hCb10_pre))
      hDegBase hBase0 (fun A' hA' hC => le_trans (hBaseNE A' hA' hC) hE'bLeS)
      (fun i hi l => le_trans (hPinB1Raw i (Finset.mem_union_right _ hi) l) (le_trans hPinB1Sav hSavDivRB2))
      (fun e₀ I_sub hS hR hU => le_trans (hColl0 e₀ I_sub hS hR hU) (le_trans hCollSav hSavDivRB2))
    let I_3 := I_base.sigma fun fw => ((extraPairs_3 fw.1 fw.2).filter fun pr => seqGridWitActive spec st₀ A_win pr.1 ∧ seqGridWitActive spec st₀ A_win pr.2) ×ˢ ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))
    have hL4 := seqGrid_lossD34Self_partialExpect_le (m := r_tgt.pathLen) (d_max := d) hn st₀ A_win r_tgt.template.nonRootOpenSlots P_new hDisjO Base_good
      (fun f hf => ⟨(hBgGeo f hf).1, fun i hi j hj hne => (hBgGeo f hf).2.2 i (Finset.mem_union_left _ hi) j (Finset.mem_union_left _ hj) hne⟩)
      s1Slot s1Dir (fun e => (hS1Mem e).1) pLo hpLo0 (B_ptMax := (2 * C_pt) * ε_win) (E_base := C_e0 * V_tgt) (E'_base := S_sav) (B_pinPt := S_sav)
      (mul_nonneg (mul_nonneg (by norm_num) hCpt0_lo) hEps0_lo) (mul_nonneg hCe0_0 hVtgt0) hSsav0 hSsav0 hPtSumMax
      hDegBase1 hBase0 (fun A' hA' hC => le_trans (hBaseNE A' hA' hC) hE'bLeS)
      (fun i hi u => le_trans (hPinPtRaw i (Finset.mem_union_left _ hi) u) (le_trans hPinB1Sav hSavDivRB2))
    let I_4 := I_base.sigma fun fw => (((openPts fw.1).image (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)).filter (seqGridWitActive spec st₀ A_win)) ×ˢ (Finset.univ : Finset Bool)
    let extraPred_5 := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (w₁ : Fin n × Fin n) =>
      k₀ ≠ 0 ∧ w₁ ∈ seqGridActiveOpen spec st₀ A_win ∧ w₁ ∉ openPts f ∧ w₁ ≠ r_tgt.root ∧
      ∃ i ∈ r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen)),
        w₁ ≠ f i ∧ ∃ u ∈ st₀.placed, u ≠ f i ∧ u ≠ w₁ ∧ Collinear (Process.toZ u) (Process.toZ w₁) (Process.toZ (f i))
    let extraWits_5 := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) =>
      ((seqGridActiveOpen spec st₀ A_win).filter (extraPred_5 f)).image (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)
    let I_5 := I_base.sigma fun fw => ((extraWits_5 fw.1).filter (seqGridWitActive spec st₀ A_win)) ×ˢ (Finset.univ : Finset Bool)
    let ed_single : (Σ _ : (Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁),
        SeqGridWit n (PaperBand1LineIdx n p.R0) m₁ × Bool) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) :=
      fun x => (if h : seqGridWitActive spec st₀ A_win x.2.1 then {loWitCoord spec st₀ m₁ A_win x.2.2 x.2.1 h} else ∅) ∪
        seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts x.1.1) x.1.2
    have hL5 : (∑ x ∈ I_5, (1 : ℝ) * ∏ i ∈ ed_single x, pLo i) ≤ ((2 * (r_tgt.pathLen : ℝ) + 1) * (((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win)) * (C_e0 * V_tgt) ∧
        ∀ (A : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))), A.Nonempty →
          (∑ x ∈ I_5.filter (fun x => A ⊆ ed_single x), (1 : ℝ) * ∏ i ∈ ed_single x \ A, pLo i) ≤
          (d : ℝ) * max ((2 * (r_tgt.pathLen : ℝ) + 1) * S_sav) S_sav + ((2 * (r_tgt.pathLen : ℝ) + 1) * (((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win)) * S_sav := by
      by_cases hk0Z' : k₀ = 0
      · have hEmp5 : I_5 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx).2).1).1 with ⟨w₁, hw₁, _⟩
          exact (Finset.mem_filter.mp hw₁).2.1 hk0Z'
        rw [hEmp5]; simp only [Finset.sum_empty, Finset.filter_empty]
        have hF5_0 : 0 ≤ (2 * (r_tgt.pathLen : ℝ) + 1) * (((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win) :=
          mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) zero_le_one)
            (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCgb0_lo) (mul_nonneg (by norm_num) hCpt0_lo)) hEps0_lo)
        refine ⟨mul_nonneg hF5_0 (mul_nonneg hCe00_lo hVtgt0),
          fun _ _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_trans hSsav0 (le_max_right _ _))) (mul_nonneg hF5_0 hSsav0)⟩
      · have hm0 : m_l1 = 0 := hS1Pos hk0Z'
        clear I_4 hL4 I_3 hL3 extraPairs_3 otherLines I_2 hL2 extraWits_2 L_fam2 I_1 hL1 extraWits_1 L_fam1 I_0 ed_0 hL0 hColl0 hMean0 hPinB1Raw hPinPtRaw hPinLowRaw hPinAnyRaw hPinColRaw hWitSumLo hDegBase hS1Mem hS1Inj hS1Zero hS1Pos mustPts
        subst hm0
        have hNotBad5 : ∀ f ∈ Base_good, Function.Injective f ∧
            (∀ i ∈ r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen)), f i ∉ st₀.placed) ∧
            ∀ j ∈ P_new, ∀ i ∈ r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen)), i ≠ midSlot j →
              ∀ u ∈ st₀.placed, u ≠ f i → u ≠ f (midSlot j) → ¬ Collinear (Process.toZ u) (Process.toZ (f (midSlot j))) (Process.toZ (f i)) := fun f hf => by
          rcases Finset.mem_filter.mp (hBgSub hf) with ⟨hG, hA, hNB⟩
          refine ⟨(Finset.mem_filter.mp hG).2.1, fun i hi => ?_, fun j hj i _ hne u hu hui huj hCol => hNB (Or.inl ⟨j, hj, i, hne, u, hu, hui, huj, hCol⟩)⟩
          have hOpen : f i ∈ st₀.openSet := by
            have hAi := hA i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by rcases Finset.mem_union.mp hi with h1 | h2; exact (Finset.mem_filter.mp h1).2; rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩; simp [midSlot]), fun j hj => absurd hj (Finset.notMem_empty j)⟩)
            dsimp only [IsSlotActiveAt] at hAi
            rw [if_neg (fun ⟨j, hjO, hEq⟩ => by
              rcases Finset.mem_union.mp hi with hiOp | hiNew
              · have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2; rw [hEq, Band3PathTemplateRes.isPlaced_midSlot] at hF
                have : j ∈ P_old ∪ P_new := Finset.mem_union_left _ hjO; rw [hPartP] at this; rw [(Finset.mem_filter.mp this).2] at hF; cases hF
              · rcases Finset.mem_image.mp hiNew with ⟨j', hjN, hEq'⟩
                exact Finset.disjoint_left.mp hDisjP hjO (hMidInj (hEq.symm.trans hEq'.symm) ▸ hjN))] at hAi
            exact hAi
          exact Finset.disjoint_left.mp hDisj0 hOpen
        exact stkDev_lossD34Old_partialExpect_le_gen (d_max := d) hn st₀ A_win r_tgt.template.nonRootOpenSlots P_new Base_good hNotBad5 extraPred_5
          (fun f _ w₁ hw₁ => by rcases hw₁ with ⟨_, hAct, hNO, _, i, hi, hne, u, hu, hui, huw, hCol⟩; exact ⟨hAct, hNO, i, hi, hne, u, hu, hui, huw, hCol⟩)
          pLo hpLo0 (B_gbSum := ((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win) (E_base := C_e0 * V_tgt) (E'_base := S_sav) (B_pinGB := S_sav)
          (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCgb0_lo) (mul_nonneg (by norm_num) hCpt0_lo)) hEps0_lo)
          (mul_nonneg hCe0_0 hVtgt0) hSsav0 hSsav0 hGBSum hDegBase1
          I_base (fun fw => by
            simp only [I_base, placedNewPts, Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset]
            exact ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ⟨⟨h.1, fun e => Fin.elim0 e, fun a => Fin.elim0 a⟩, h.2, fun e => Fin.elim0 e⟩⟩)
          hBase0
          (fun A' hA' hC => le_trans (hBaseNE A' hA' hC) hE'bLeS)
          (fun i hi w₁ ⟨f, _, _, hwAct, _, hw1NR, _⟩ => by
            have hw1Open : w₁ ∈ st₀.openSet := by rcases (mem_seqGridActiveOpen_iff spec st₀ A_win w₁).mp hwAct with ⟨_, hwC⟩; exact (Finset.mem_inter.mp hwC).1
            exact le_trans (hPinGBRaw i hi w₁ (Finset.disjoint_left.mp hDisj0 hw1Open) hw1NR) hPinGBSav)
          I_5 ed_single
          (fun x => by
            dsimp only [I_5, extraWits_5]
            simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, and_true]
            exact ⟨fun ⟨h1, ⟨⟨w₁, hw1, hEq⟩, hAct⟩⟩ => ⟨h1, ⟨w₁, hw1, hEq⟩, hAct⟩,
                   fun ⟨h1, ⟨w₁, hw1, hEq⟩, hAct⟩ => ⟨h1, ⟨⟨w₁, hw1, hEq⟩, hAct⟩⟩⟩)
          (fun _ => rfl)
    let U_ext := seqGridActiveOpen spec st₀ A_win \ {r_tgt.root}
    let ptSet := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      openPts f ∪ mustPts f w
    let extraPairs_6 := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      (ptSet f w).biUnion fun pt => U_ext.biUnion fun w₁ =>
        (U_ext.filter fun w₂ => w₁ ≠ w₂ ∧ w₁ ≠ pt ∧ w₂ ≠ pt ∧ Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ pt) ∧ True).image fun w₂ =>
          ((Sum.inl w₁, Sum.inl w₂) : SeqGridWit n (PaperBand1LineIdx n p.R0) m₁ × SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)
    have hL6 := seqGrid_lossD34New_partialExpect_le (m := r_tgt.pathLen) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN hm hmRB2LeN hRB2Graz
      (fun d b => hBetaCap k₀ hk0LtN.le d b) hCstk10_lo hk0LtN hDisj0 hInv1_0
      hNotB1_0 hNotSubst0 hNotGraz0 hHS0 hStk1_0 (fun c hL hEx => hQSlLo c hL k₀ hEx) hMomMicro hMomBdy
      A_win hASub {r_tgt.root} (fun _ _ => True) (fun _ _ h => h) r_tgt.template.nonRootOpenSlots P_new hDisjO Base_good hBgGeo
      (fun f hf j₁ hj1 j₂ hj2 hne i _ h1 h2 hCol => (Finset.mem_filter.mp (hBgSub hf)).2.2 (Or.inr ⟨j₁, hj1, j₂, hj2, hne, i, h1, h2, hCol⟩))
      s1Slot s1Dir (fun e => (hS1Mem e).1)
      (fun f hf e₁ e₂ hne => stkGeo_band1Line_ne_of_ne hn hm (Finset.mem_filter.mp (hBgSub hf)).1 (fun h => hne (hS1Inj h)))
      pLo hpLo0 (B_w := 2 * C_pt * (m₁ : ℝ)) (E_base := C_e0 * V_tgt) (E'_base := S_sav)
      (B_pinAny := S_sav) (B_pinLow := S_sav / (RB2 : ℝ)) (B_pinB1 := S_sav / (RB2 : ℝ)) (B_pinColPair := S_sav) (B_collWit := S_sav / (RB2 : ℝ))
      (mul_nonneg (mul_nonneg (by norm_num) hCpt0_lo) (Nat.cast_nonneg _)) (mul_nonneg hCe0_0 hVtgt0) hSsav0 hSsav0
      (div_nonneg hSsav0 (Nat.cast_nonneg _)) (div_nonneg hSsav0 (Nat.cast_nonneg _)) hSsav0 (div_nonneg hSsav0 (Nat.cast_nonneg _))
      hPtWtSum hDegBase hBase0 (fun A' hA' hC => le_trans (hBaseNE A' hA' hC) hE'bLeS)
      (fun i hi w₁ w₂ hne _ => le_trans (hPinAnyRaw i hi w₁ w₂ hne) hPinAnySav)
      (fun i hi w₁ w₂ hne hLow => le_trans (hPinLowRaw i hi w₁ w₂ hne hLow) hPinLowSav)
      (fun i hi l => le_trans (hPinB1Raw i (Finset.mem_union_left _ hi) l) hPinB1Sav)
      (fun j₁ hj1 i₂ hi2 hne w₂ hw2 => le_trans (hPinColRaw j₁ hj1 i₂ hi2 hne w₂ (Finset.notMem_singleton.mp hw2)) hPinColSav)
      (fun e₀ I_sub hS hR hU => le_trans (hColl0 e₀ I_sub hS hR hU) hCollSav)
    let I_6 := I_base.sigma fun fw => ((extraPairs_6 fw.1 fw.2).filter fun pr => seqGridWitActive spec st₀ A_win pr.1 ∧ seqGridWitActive spec st₀ A_win pr.2) ×ˢ ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))
    let L_fam7 : Finset (Fin (2 * r_tgt.pathLen + 1) × PaperBand1DirIdx p.R0) :=
      (r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))) ×ˢ (Finset.univ : Finset (PaperBand1DirIdx p.R0))
    let extraWits_7 := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (_ : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      if k₀ = 0 then ∅ else
        (r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).biUnion fun i =>
          ((Finset.univ : Finset (PaperBand1DirIdx p.R0)).filter fun d_i => st₀.lineState (band1LineOfPtDir d_i (f i)) = 1).biUnion fun d_i =>
            seqGridCandWit spec st₀ m₁ (band1LineOfPtDir d_i (f i)) {f i}
    have hL7 := seqGrid_lossSingleBand1_partialExpect_le (d_max := d) hn st₀ A_win r_tgt.template.nonRootOpenSlots P_new Base_good
      (fun f hf => ⟨(hBgGeo f hf).1, (hBgGeo f hf).2.2⟩) s1Slot s1Dir (fun e => (hS1Mem e).1) L_fam7
      (fun sd hsd => (Finset.mem_product.mp hsd).1) extraWits_7
      (fun f _ w u hu => by
        dsimp only [extraWits_7] at hu; split_ifs at hu with hkZ
        · exact absurd hu (Finset.notMem_empty _)
        · rcases Finset.mem_biUnion.mp hu with ⟨i, hi, h1⟩; rcases Finset.mem_biUnion.mp h1 with ⟨d_i, _, hIn⟩
          refine ⟨(i, d_i), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, hIn, fun e => Fin.elim0 (hS1Pos hkZ ▸ e)⟩)
      (wtC := 1) zero_le_one pLo hpLo0 (B_b1 := C_b1_late * ε_win) (E_base := C_e0 * V_tgt) (E'_base := S_sav) (B_pinB1 := S_sav) (B_collWit := S_sav)
      (mul_nonneg hCb10_pre hEps0_lo) (mul_nonneg hCe0_0 hVtgt0) hSsav0 hSsav0 hSsav0
      (fun f _ sd _ => le_trans (hWitSumAll _ _) (mul_le_mul_of_nonneg_left hm₁DivEps hCb10_pre))
      hDegBase1 hBase0 (fun A' hA' hC => le_trans (hBaseNE A' hA' hC) hE'bLeS)
      (fun i hi l => le_trans (hPinB1Raw i hi l) (le_trans hPinB1Sav hSavDivRB2))
      (fun e₀ I_sub hS hR hU => le_trans (hColl0 e₀ I_sub hS hR hU) (le_trans hCollSav hSavDivRB2))
    let I_7 := I_base.sigma fun fw => ((extraWits_7 fw.1 fw.2).filter (seqGridWitActive spec st₀ A_win)) ×ˢ (Finset.univ : Finset Bool)
    let ed_dbl : (Σ _ : (Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁),
        (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁ × SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) × (Bool × Bool)) →
        Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) :=
      fun x => (if h1 : seqGridWitActive spec st₀ A_win x.2.1.1 then {loWitCoord spec st₀ m₁ A_win x.2.2.1 x.2.1.1 h1} else ∅) ∪
        ((if h2 : seqGridWitActive spec st₀ A_win x.2.1.2 then {loWitCoord spec st₀ m₁ A_win x.2.2.2 x.2.1.2 h2} else ∅) ∪
          seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts x.1.1) x.1.2)
    let baseF : StkLoLossIdx n p.R0 r_tgt.pathLen m₁ m_l1 → (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) := fun x =>
      match x with
      | Sum.inl y => y.1.1
      | Sum.inr (Sum.inl y) => y.1.1
      | Sum.inr (Sum.inr y) => y.1.1
    let I_loss : Fin 8 → Finset (StkLoLossIdx n p.R0 r_tgt.pathLen m₁ m_l1) :=
      ![I_0.image Sum.inl, I_1.image (Sum.inr ∘ Sum.inl), I_2.image (Sum.inr ∘ Sum.inl), I_3.image (Sum.inr ∘ Sum.inr),
        I_4.image (Sum.inr ∘ Sum.inl), I_5.image (Sum.inr ∘ Sum.inl), I_6.image (Sum.inr ∘ Sum.inr), I_7.image (Sum.inr ∘ Sum.inl)]
    let wt_loss : Fin 8 → StkLoLossIdx n p.R0 r_tgt.pathLen m₁ m_l1 → ℝ :=
      ![fun x => wt (baseF x), fun x => (m_l1 : ℝ) * wt (baseF x), fun x => (m_l0 : ℝ) * wt (baseF x), fun x => scaleRej * wt (baseF x),
        fun x => wt (baseF x), fun x => wt (baseF x), fun x => wt (baseF x), fun x => wt (baseF x)]
    let edge_loss : Fin 8 → StkLoLossIdx n p.R0 r_tgt.pathLen m₁ m_l1 → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) :=
      fun _ x => match x with
        | Sum.inl y => ed_0 y
        | Sum.inr (Sum.inl y) => ed_single y
        | Sum.inr (Sum.inr y) => ed_dbl y
    have hBaseFMem : ∀ (j : Fin 8) a, a ∈ I_loss j → baseF a ∈ Base_good := fun j a ha => by
      fin_cases j <;> rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩ <;>
        exact (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1).1
    let edgeBase := fun fw : (Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2
    rcases stkDev_compile_seqGrid_lower_base_and_losses_ex spec st₀ n k₀ m₁ (N - k₀) A_win hDisjCells L_lo L_mid
      (m_l1 := m_l1) (K_loss := 8) (d_max := d) Base_good wt (fun f hf => (hBgWt f hf).1)
      placedNewPts (fun _ _ => le_trans (Nat.add_le_add_right Finset.card_image_le m_l1)
        (le_trans (Nat.le_add_right _ 2) hDegBase))
      reqLine1 excl1 I_loss wt_loss (fun j a ha => by
        have hW0a := (hBgWt (baseF a) (hBaseFMem j a ha)).1
        have hScale0 : 0 ≤ scaleRej := mul_nonneg (mul_nonneg (by norm_num) (by dsimp only [K_sl]; exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) zero_le_one) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
        fin_cases j
        · exact hW0a
        · exact mul_nonneg (Nat.cast_nonneg _) hW0a
        · exact mul_nonneg (Nat.cast_nonneg _) hW0a
        · exact mul_nonneg hScale0 hW0a
        · exact hW0a
        · exact hW0a
        · exact hW0a
        · exact hW0a)
      edge_loss (fun j a ha => by
        have hCardB : ∀ f ∈ Base_good, ∀ w, (seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts f) w).card ≤ P_new.card + m_l1 := fun _ _ _ =>
          le_trans (seqGridLoBaseEdge_card_le spec st₀ m₁ A_win _ _) (Nat.add_le_add_right Finset.card_image_le _)
        have hCardDite : ∀ {P : Prop} [Decidable P] {f : P → Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))},
            (if h : P then ({f h} : Finset _) else ∅).card ≤ 1 := fun {P} _ _ => by
          by_cases h : P
          · rw [dif_pos h, Finset.card_singleton]
          · rw [dif_neg h, Finset.card_empty]; exact Nat.zero_le 1
        fin_cases j
        · rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
          have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1).1
          exact le_trans (Finset.card_insert_le _ _) (le_trans (Nat.add_le_add_right (hCardB _ hfB y.1.2) 1) hDegBase1)
        · rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
          have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1).1
          exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add hCardDite (hCardB _ hfB y.1.2)) (by rw [Nat.add_comm 1]; exact hDegBase1))
        · rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
          have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1).1
          exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add hCardDite (hCardB _ hfB y.1.2)) (by rw [Nat.add_comm 1]; exact hDegBase1))
        · rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
          have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1).1
          exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add hCardDite
            (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hCardDite (hCardB _ hfB y.1.2)))) (by rw [← Nat.add_assoc, Nat.add_comm (1 + 1)]; exact hDegBase))
        · rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
          have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1).1
          exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add hCardDite (hCardB _ hfB y.1.2)) (by rw [Nat.add_comm 1]; exact hDegBase1))
        · rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
          have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1).1
          exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add hCardDite (hCardB _ hfB y.1.2)) (by rw [Nat.add_comm 1]; exact hDegBase1))
        · rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
          have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1).1
          exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add hCardDite
            (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hCardDite (hCardB _ hfB y.1.2)))) (by rw [← Nat.add_assoc, Nat.add_comm (1 + 1)]; exact hDegBase))
        · rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
          have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1).1
          exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add hCardDite (hCardB _ hfB y.1.2)) (by rw [Nat.add_comm 1]; exact hDegBase1))) with
      ⟨H_lo, w_lo, hCompW0, hCompDeg, hCompPE0_raw, hCompPELoss_raw, hCompEval⟩
    have hCompPE0 : ∀ (pLo : Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)) → ℝ)
        (A : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))),
        partialExpect pLo (H_lo 0) (w_lo 0) A =
          ∑ fw ∈ I_base.filter (fun fw => A ⊆ edgeBase fw), wt fw.1 * ∏ i ∈ edgeBase fw \ A, pLo i := fun pLo A =>
      (hCompPE0_raw I_base edgeBase (fun _ => rfl) (fun fw => by
        simp only [I_base, Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, candWit1, placedNewPts, and_assoc]) pLo A).trans
        (Finset.sum_congr (by ext fw; simp only [Finset.mem_filter]) fun _ _ => rfl)
    have hCompPELoss : ∀ (j : Fin 8) (pLo : Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)) → ℝ)
        (A : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))),
        partialExpect pLo (H_lo j.succ) (w_lo j.succ) A =
          ∑ a ∈ (I_loss j).filter (fun a => A ⊆ edge_loss j a), wt_loss j a * ∏ i ∈ edge_loss j a \ A, pLo i := fun j pLo A =>
      (hCompPELoss_raw j pLo A).trans (Finset.sum_congr (by ext a; simp only [Finset.mem_filter]) fun _ _ => rfl)
    let E_lo : Fin (8 + 1) → ℝ := fun _ => (C_wt_l * C_lo_E) * V_ref
    let E'_lo : Fin (8 + 1) → ℝ := fun _ => (C_wt_l * C_lo_Ep) * (egloL n) ^ (7 * q.Mfac) * ε_win * V_ref
    have hE'0 : ∀ j : Fin (8 + 1), 0 ≤ E'_lo j := fun _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCwtl0_lo hClo0) (pow_nonneg hLPos.le _)) hEps0_lo) hVref0
    -- Pull weighted loss sum back to `W_max * (unweighted loss sum on I_j)`!
    have hPullSumLe : ∀ {β : Type} [DecidableEq β] (emb : β → StkLoLossIdx n p.R0 r_tgt.pathLen m₁ m_l1)
        (hInj : Function.Injective emb) (I : Finset β) (c : ℝ)
        (ed : β → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
        (edL : StkLoLossIdx n p.R0 r_tgt.pathLen m₁ m_l1 → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
        (wL : StkLoLossIdx n p.R0 r_tgt.pathLen m₁ m_l1 → ℝ)
        (hEd : ∀ y, edL (emb y) = ed y) (hWtLe : ∀ y ∈ I, wL (emb y) ≤ W_max * c)
        (A : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
        [DecidablePred (fun a => A ⊆ edL a)] [DecidablePred (fun y => A ⊆ ed y)] {B : ℝ},
        (∑ y ∈ I.filter (fun y => A ⊆ ed y), c * ∏ i ∈ ed y \ A, pLo i) ≤ B →
        (∑ a ∈ (I.image emb).filter (fun a => A ⊆ edL a), wL a * ∏ i ∈ edL a \ A, pLo i) ≤ W_max * B :=
      fun emb hInj I c ed edL wL hEd hWtLe A _ _ _ hB => by
        have hF : (I.image emb).filter (fun a => A ⊆ edL a) = (I.filter (fun y => A ⊆ ed y)).image emb := by
          ext a; simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨y, hy, rfl⟩, hA⟩; exact ⟨y, ⟨hy, hEd y ▸ hA⟩, rfl⟩
          · rintro ⟨y, ⟨hy, hA⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, (hEd y).symm ▸ hA⟩
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hB hW0)
        rw [hF, Finset.sum_image (fun a _ b _ h => hInj h), Finset.mul_sum]
        exact Finset.sum_le_sum fun y hy => by
          rw [hEd y, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hWtLe y (Finset.mem_filter.mp hy).1) (Finset.prod_nonneg fun _ _ => hpLo0 _)
    have hPullSumEmptyLe : ∀ {β : Type} [DecidableEq β] (emb : β → StkLoLossIdx n p.R0 r_tgt.pathLen m₁ m_l1)
        (hInj : Function.Injective emb) (I : Finset β) (c : ℝ)
        (ed : β → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
        (edL : StkLoLossIdx n p.R0 r_tgt.pathLen m₁ m_l1 → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
        (wL : StkLoLossIdx n p.R0 r_tgt.pathLen m₁ m_l1 → ℝ)
        (hEd : ∀ y, edL (emb y) = ed y) (hWtLe : ∀ y ∈ I, wL (emb y) ≤ W_max * c)
        {_ : DecidablePred (fun a => (∅ : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))) ⊆ edL a)} {B : ℝ},
        (∑ y ∈ I, c * ∏ i ∈ ed y, pLo i) ≤ B →
        (∑ a ∈ (I.image emb).filter (fun a => (∅ : Finset _) ⊆ edL a), wL a * ∏ i ∈ edL a \ ∅, pLo i) ≤ W_max * B :=
      fun emb hInj I c ed edL wL hEd hWtLe _ _ hB => by
        rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]
        simp only [Finset.sdiff_empty]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hB hW0)
        rw [Finset.sum_image (fun a _ b _ h => hInj h), Finset.mul_sum]
        exact Finset.sum_le_sum fun y hy => by
          rw [hEd y, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hWtLe y hy) (Finset.prod_nonneg fun _ _ => hpLo0 _)
    have hLiftEmpty : W_max * (C_lo_loss * ε_win * V_tgt) ≤ (C_wt_l * C_lo_loss) * ε_win * V_ref := by
      calc W_max * (C_lo_loss * ε_win * V_tgt) = (C_lo_loss * ε_win) * (W_max * V_tgt) := by ring
        _ ≤ (C_lo_loss * ε_win) * (C_wt_l * V_ref) := mul_le_mul_of_nonneg_left hWtVtgtToRef (mul_nonneg hClo0 hEps0_lo)
        _ = (C_wt_l * C_lo_loss) * ε_win * V_ref := by ring
    have hLiftNE : W_max * (C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V_tgt) ≤ E'_lo 0 := by
      dsimp only [E'_lo]
      calc W_max * (C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V_tgt) = (C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win) * (W_max * V_tgt) := by ring
        _ ≤ (C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win) * (C_wt_l * V_ref) := mul_le_mul_of_nonneg_left hWtVtgtToRef (mul_nonneg (mul_nonneg hClo0 (pow_nonneg hLPos.le _)) hEps0_lo)
        _ = (C_wt_l * C_lo_Ep) * (egloL n) ^ (7 * q.Mfac) * ε_win * V_ref := by ring
    have hAllSlotsLe : ((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) ≤ 2 * (p.Mstk : ℝ) + 1 := by
      exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hPathLe) 1)
    have hMl1Le : (m_l1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (le_trans hCardMl1 (le_trans (Nat.le_add_left _ _) hCardPlS1) : m_l1 ≤ q.Mfac)
    have hPNewLe : (P_new.card : ℝ) ≤ 2 * (p.Mstk : ℝ) + 1 := by exact_mod_cast le_trans hPNewLePl (le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hPathLe) 1))
    have hPathLeR : 2 * (r_tgt.pathLen : ℝ) + 1 ≤ K_sl := by
      have hPathCast : (r_tgt.pathLen : ℝ) ≤ (p.Mstk : ℝ) := by exact_mod_cast hPathLe
      exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hPathCast zero_le_two) le_rfl) (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hKptsLe : (2 * (r_tgt.pathLen : ℝ) + 1) + (m_l1 : ℝ) ≤ K_sl := by
      have hPathCast : (r_tgt.pathLen : ℝ) ≤ (p.Mstk : ℝ) := by exact_mod_cast hPathLe
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hPathCast zero_le_two) le_rfl) hMl1Le
    have hKmpLe : (P_new.card : ℝ) + (m_l1 : ℝ) ≤ K_sl := add_le_add hPNewLe hMl1Le
    have hKptLe : ((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + (m_l1 : ℝ) ≤ K_sl := add_le_add hAllSlotsLe hMl1Le
    have hMl1LeKsl : (m_l1 : ℝ) ≤ K_sl := hMl1Le.trans (le_add_of_nonneg_left (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_one))
    have hAllLeKsl : ((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) ≤ K_sl := hAllSlotsLe.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hPNewLeKsl : (P_new.card : ℝ) ≤ K_sl := hPNewLe.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hMl1LeWt : (m_l1 : ℝ) ≤ wtMax := by
      have hS1Le : m_l1 ≤ (2 * p.Mstk + 1) * D := by
        have hOpLe : r_tgt.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hPathLe) 1)
        have : S1_tgt.card ≤ (2 * p.Mstk + 1) * D := by
          dsimp only [S1_tgt]; rw [Finset.card_sigma]
          calc _ ≤ ∑ _i ∈ r_tgt.template.nonRootOpenSlots, D := Finset.sum_le_sum fun _ _ => Finset.card_le_univ _
            _ = r_tgt.template.nonRootOpenSlots.card * D := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (2 * p.Mstk + 1) * D := Nat.mul_le_mul_right D hOpLe
        exact le_trans hCardMl1 this
      exact le_trans (by exact_mod_cast hS1Le) hMlLeWt_top
    have hMl0LeWt : (m_l0 : ℝ) ≤ wtMax := le_trans hCardMl0 hMlLeWt_top
    have hScaleLeWt : scaleRej ≤ wtMax := hScaleLeWt_top
    have hOneLeWt : (1 : ℝ) ≤ wtMax := hOneLeWt_top
    have hD_pos : (1 : ℝ) ≤ (D : ℝ) := by
      have h1 : 1 ≤ D := by dsimp only [D]; rw [Fintype.card_coe]; exact (paperBand1DirFinset_nonempty_of_one_le p.R0_pos).card_pos
      exact_mod_cast h1
    have hKsl1 : (1 : ℝ) ≤ K_sl := by dsimp only [K_sl]; linarith only [Nat.cast_nonneg (α := ℝ) p.Mstk, Nat.cast_nonneg (α := ℝ) q.Mfac]
    have hDmax1 : (1 : ℝ) ≤ (d : ℝ) := by dsimp [d]; exact_mod_cast (le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 q.Mfac) : 1 ≤ q.Mfac + 2)
    have hLFam1Card : (L_fam1.card : ℝ) ≤ K_sl * (D : ℝ) :=
      le_trans (Nat.cast_le.mpr (le_trans Finset.card_image_le (by rw [Finset.card_univ, Fintype.card_fin]))) (le_trans hMl1LeKsl (le_mul_of_one_le_right (zero_le_one.trans hKsl1) hD_pos))
    have hLFam2Card : (L_fam2.card : ℝ) ≤ K_sl * (D : ℝ) :=
      le_trans (Nat.cast_le.mpr (le_trans Finset.card_image_le (by rw [Finset.card_univ, Fintype.card_fin])))
        (le_trans hCardMl0 (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
    have hLFam7Card : (L_fam7.card : ℝ) ≤ K_sl * (D : ℝ) := by
      have h1 : (L_fam7.card : ℝ) = ((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) * (D : ℝ) := by
        dsimp only [L_fam7, D]; rw [Finset.card_product, Finset.card_univ]; push_cast; rfl
      rw [h1]; exact mul_le_mul_of_nonneg_right hAllLeKsl (Nat.cast_nonneg _)
    have hCth0 : 0 ≤ C_th := hCth0_lo
    have hCb10 : 0 ≤ C_b1_late := hCb10_lo
    have hCpt0 : 0 ≤ C_pt := hCpt0_lo
    have hCgb0 : 0 ≤ C_gb := hCgb0_lo
    have hCline0 : 0 ≤ C_line := hCline0_lo
    have hCd40 : 0 ≤ C_d4 := hCd40_lo
    have hEps0 : 0 ≤ ε_win := hEps0_lo
    have hKsl0 : 0 ≤ K_sl := le_trans zero_le_one hKsl1
    have hWt0 : 0 ≤ wtMax := le_trans zero_le_one hOneLeWt
    have hKD_ge1 : (1 : ℝ) ≤ K_sl * (D : ℝ) := one_le_mul_of_one_le_of_one_le hKsl1 hD_pos
    have hDK_ge1 : (1 : ℝ) ≤ (D : ℝ) * K_sl := one_le_mul_of_one_le_of_one_le hD_pos hKsl1
    have hTermGb0 : 0 ≤ (K_ref : ℝ) * C_gb * (2 * C_pt) := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCgb0) (mul_nonneg zero_le_two hCpt0)
    have hTermD40 : 0 ≤ C_d4 * (2 * C_pt) ^ 2 := mul_nonneg hCd40 (sq_nonneg _)
    have hTermLn0 : 0 ≤ (K_ref : ℝ) * C_line * (2 * C_pt) := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCline0) (mul_nonneg zero_le_two hCpt0)
    have hCS1 : (1 : ℝ) ≤ C_S := by
      have hSum1 : (1 : ℝ) ≤ C_th + C_b1_late + 2 * C_pt + (K_ref : ℝ) * C_gb * (2 * C_pt) + C_d4 * (2 * C_pt) ^ 2 + (K_ref : ℝ) * C_line * (2 * C_pt) + 1 := by
        linarith only [hCth0, hCb10, hCpt0, hTermGb0, hTermD40, hTermLn0]
      have hKD1 : (1 : ℝ) ≤ K_sl * ((D : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hKsl1 (by linarith only [hD_pos])
      rw [hCS_def]; exact one_le_mul_of_one_le_of_one_le hKD1 hSum1
    have hCS0 : 0 ≤ C_S := le_trans zero_le_one hCS1
    have hCe0_0 : 0 ≤ C_e0 := hCe00_lo
    have hCsav0 : 0 ≤ C_sav0 := hCsav0_lo
    have hSumNN : ∀ (t : ℝ), t ≤ C_th + C_b1_late + 2 * C_pt + (K_ref : ℝ) * C_gb * (2 * C_pt) + C_d4 * (2 * C_pt) ^ 2 + (K_ref : ℝ) * C_line * (2 * C_pt) + 1 →
        0 ≤ t → K_sl * (D : ℝ) * t ≤ C_S := fun t ht ht0 => by
      rw [hCS_def]
      have hKD : K_sl * (D : ℝ) ≤ K_sl * ((D : ℝ) + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hKsl0
      exact mul_le_mul hKD ht ht0 (mul_nonneg hKsl0 (by linarith only [hD_pos]))
    clear hCS_def
    have hSumOne : ∀ (t : ℝ), t ≤ C_th + C_b1_late + 2 * C_pt + (K_ref : ℝ) * C_gb * (2 * C_pt) + C_d4 * (2 * C_pt) ^ 2 + (K_ref : ℝ) * C_line * (2 * C_pt) + 1 →
        0 ≤ t → K_sl * t ≤ C_S := fun t ht ht0 =>
      le_trans ((le_mul_of_one_le_right (mul_nonneg hKsl0 ht0) hD_pos).trans_eq (by ring)) (hSumNN t ht ht0)
    have hCS_th : K_sl * C_th ≤ C_S := hSumOne C_th (by linarith only [hCb10, hCpt0, hTermGb0, hTermD40, hTermLn0]) hCth0
    have hCS_b1 : K_sl * (D : ℝ) * C_b1_late ≤ C_S := hSumNN C_b1_late (by linarith only [hCth0, hCpt0, hTermGb0, hTermD40, hTermLn0]) hCb10
    have hCS_b1_alone : C_b1_late ≤ C_S := le_trans (le_mul_of_one_le_left hCb10 hKD_ge1) hCS_b1
    have hCS_pt : K_sl * (2 * C_pt) ≤ C_S := hSumOne (2 * C_pt) (by linarith only [hCth0, hCb10, hTermGb0, hTermD40, hTermLn0]) (mul_nonneg zero_le_two hCpt0)
    have hCS_gb : K_sl * ((K_ref : ℝ) * C_gb * (2 * C_pt)) ≤ C_S := hSumOne _ (by linarith only [hCth0, hCb10, hCpt0, hTermD40, hTermLn0]) hTermGb0
    have hCS_d4 : K_sl * (C_d4 * (2 * C_pt) ^ 2) ≤ C_S := hSumOne _ (by linarith only [hCth0, hCb10, hCpt0, hTermGb0, hTermLn0]) hTermD40
    have hCS_line : K_sl * ((K_ref : ℝ) * C_line * (2 * C_pt)) ≤ C_S := hSumOne _ (by linarith only [hCth0, hCb10, hCpt0, hTermGb0, hTermD40]) hTermLn0
    have hCS_line_alone : (K_ref : ℝ) * C_line * (2 * C_pt) ≤ C_S := le_trans (le_mul_of_one_le_left hTermLn0 hKsl1) hCS_line
    obtain ⟨P_lo, hPlo_def⟩ : ∃ x : ℝ, x = wtMax * ((d : ℝ) ^ 2 + 1) * (K_sl ^ 3 + 1) * ((D : ℝ) ^ 2 + 1) := ⟨_, rfl⟩
    have hD_sq1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 + 1 := by linarith only [sq_nonneg (d : ℝ)]
    have hK_cu1 : (1 : ℝ) ≤ K_sl ^ 3 + 1 := by linarith only [pow_nonneg hKsl0 3]
    have hDir_sq1 : (1 : ℝ) ≤ (D : ℝ) ^ 2 + 1 := by linarith only [sq_nonneg (D : ℝ)]
    have hPlo1 : (1 : ℝ) ≤ P_lo := by
      rw [hPlo_def]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeWt hD_sq1) hK_cu1) hDir_sq1
    have hPlo0 : 0 ≤ P_lo := le_trans zero_le_one hPlo1
    have hMonLePlo : ∀ (w' a' k' d' : ℝ), 0 ≤ w' → w' ≤ wtMax → 0 ≤ a' → a' ≤ (d : ℝ) ^ 2 + 1 →
        0 ≤ k' → k' ≤ K_sl ^ 3 + 1 → 0 ≤ d' → d' ≤ (D : ℝ) ^ 2 + 1 → w' * a' * k' * d' ≤ P_lo := fun _ _ _ _ _ hw ha0 ha hk0 hk hd0 hd => by
      rw [hPlo_def]
      exact mul_le_mul (mul_le_mul (mul_le_mul hw ha ha0 hWt0) hk hk0 (mul_nonneg hWt0 (le_trans zero_le_one hD_sq1))) hd hd0
        (mul_nonneg (mul_nonneg hWt0 (le_trans zero_le_one hD_sq1)) (le_trans zero_le_one hK_cu1))
    have hSsavLeEpsL : S_sav ≤ C_sav0 * (egloL n) ^ (7 * q.Mfac) * ε_win * V_tgt := by
      have hExp : (n : ℝ) ^ (-(p.eta1 / 12)) ≤ ε_win := Real.rpow_le_rpow_of_exponent_le hn1 (by
        have hMf1 : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 66) q.Mfac_ge_66)
        have hEta32 : p.eta1 / (16 * (q.Mfac : ℝ)) / 2 ≤ p.eta1 / 32 := by rw [div_div]; exact div_le_div_of_nonneg_left p.eta1_pos.le (by norm_num) (by linarith only [hMf1])
        dsimp only [δ, γ]; linarith only [p.eta1_pos, hEta32])
      dsimp only [S_sav]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (mul_nonneg hCsav0 (pow_nonneg hLPos.le _))) hVtgt0
    have h50PloEq : 50 * P_lo * ((C_S + 1) ^ 2 * C_e0 + (C_S + 1) ^ 2 * C_sav0 + 1) =
        50 * wtMax * ((d : ℝ) ^ 2 + 1) * (K_sl ^ 3 + 1) * ((D : ℝ) ^ 2 + 1) *
          ((C_S + 1) ^ 2 * C_e0 + (C_S + 1) ^ 2 * C_sav0 + 1) := by
      rw [hPlo_def]; simp only [mul_assoc]
    clear hPlo_def
    have hPToLoss : 50 * P_lo * ((C_S + 1) ^ 2 * C_e0 + (C_S + 1) ^ 2 * C_sav0) ≤ C_lo_loss := by
      have h1 : (C_S + 1) ^ 2 * C_e0 + (C_S + 1) ^ 2 * C_sav0 ≤ (C_S + 1) ^ 2 * C_e0 + (C_S + 1) ^ 2 * C_sav0 + 1 := le_add_of_nonneg_right zero_le_one
      exact le_trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 50) hPlo0))
        (h50PloEq.le.trans hClo50_top)
    have hFinEmpty : ∀ (val cA cB : ℝ), val ≤ cA * (ε_win * V_tgt) + cB * S_sav → 0 ≤ cB →
        cA ≤ 50 * P_lo * (C_S + 1) ^ 2 * C_e0 → cB ≤ 50 * P_lo * (C_S + 1) ^ 2 →
        val ≤ C_lo_loss * ε_win * V_tgt := fun val cA cB hV hB0 hA hB => by
      have hSum : cA + cB * C_sav0 ≤ C_lo_loss := le_trans (add_le_add hA (mul_le_mul_of_nonneg_right hB hCsav0))
        ((le_of_eq (by rw [mul_assoc (50 * P_lo), mul_assoc (50 * P_lo), ← mul_add])).trans hPToLoss)
      calc val ≤ cA * (ε_win * V_tgt) + cB * (C_sav0 * ε_win * V_tgt) :=
            le_trans hV (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hSavLeEps hB0))
        _ = (cA + cB * C_sav0) * (ε_win * V_tgt) := by ring
        _ ≤ C_lo_loss * ε_win * V_tgt :=
            (mul_le_mul_of_nonneg_right hSum (mul_nonneg hEps0 hVtgt0)).trans_eq (by ring)
    have hFinNE : ∀ (val cA cB : ℝ), val ≤ cA * (ε_win * V_tgt) + cB * S_sav → 0 ≤ cA → 0 ≤ cB →
        cA ≤ 50 * P_lo * (C_S + 1) ^ 2 * C_e0 → cB ≤ 50 * P_lo * (C_S + 1) ^ 2 →
        val ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V_tgt := fun val cA cB hV hA0 hB0 hA hB => by
      have hSum : cA + cB * C_sav0 ≤ C_lo_Ep := le_trans (add_le_add hA (mul_le_mul_of_nonneg_right hB hCsav0))
        ((le_of_eq (by rw [mul_assoc (50 * P_lo), mul_assoc (50 * P_lo), ← mul_add])).trans hPToLoss)
      have hE1 : ε_win * V_tgt ≤ (egloL n) ^ (7 * q.Mfac) * ε_win * V_tgt :=
        (le_mul_of_one_le_left (mul_nonneg hEps0 hVtgt0) (one_le_pow₀ hLGe1 : (1 : ℝ) ≤ (egloL n) ^ (7 * q.Mfac))).trans_eq (mul_assoc _ _ _).symm
      calc val ≤ cA * ((egloL n) ^ (7 * q.Mfac) * ε_win * V_tgt) + cB * (C_sav0 * (egloL n) ^ (7 * q.Mfac) * ε_win * V_tgt) :=
            le_trans hV (add_le_add (mul_le_mul_of_nonneg_left hE1 hA0) (mul_le_mul_of_nonneg_left hSsavLeEpsL hB0))
        _ = (cA + cB * C_sav0) * ((egloL n) ^ (7 * q.Mfac) * ε_win * V_tgt) := by ring
        _ ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V_tgt :=
            (mul_le_mul_of_nonneg_right hSum (mul_nonneg (mul_nonneg (pow_nonneg hLPos.le _) hEps0) hVtgt0)).trans_eq (by ring)
    have hD_le : (d : ℝ) ≤ (d : ℝ) ^ 2 + 1 := by have h1 := sq_nonneg ((d : ℝ) - 1); linarith only [h1]
    have hD_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) hDmax1
    have hK_le_sq : K_sl ≤ K_sl ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hKsl0 hKsl1
    have hK1_le : K_sl ≤ K_sl ^ 3 + 1 := by
      have h1 : K_sl ≤ K_sl ^ 3 := le_trans hK_le_sq (by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hKsl1)
      linarith only [h1]
    have hK2_le : K_sl ^ 2 ≤ K_sl ^ 3 + 1 := by
      have h1 : K_sl ^ 2 ≤ K_sl ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hKsl1
      linarith only [h1]
    have hK3_le : K_sl ^ 3 ≤ K_sl ^ 3 + 1 := le_add_of_nonneg_right zero_le_one
    have hD1_le : (D : ℝ) ≤ (D : ℝ) ^ 2 + 1 := by have h1 := sq_nonneg ((D : ℝ) - 1); linarith only [h1]
    have hD2_le : (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 + 1 := le_add_of_nonneg_right zero_le_one
    have hCS_sq : C_S ≤ (C_S + 1) ^ 2 :=
      le_trans (le_add_of_nonneg_right zero_le_one) (by rw [sq]; exact le_mul_of_one_le_right (add_nonneg hCS0 zero_le_one) (le_add_of_nonneg_left hCS0))
    have hCS2_sq : C_S ^ 2 ≤ (C_S + 1) ^ 2 := pow_le_pow_left₀ hCS0 (le_add_of_nonneg_right zero_le_one) 2
    have h1_sq : (1 : ℝ) ≤ (C_S + 1) ^ 2 := one_le_pow₀ (le_add_of_nonneg_left hCS0)
    have hPloCS_ge : ∀ (c : ℝ), 0 ≤ c → c ≤ 50 → c * P_lo * (C_S + 1) ^ 2 ≤ 50 * P_lo * (C_S + 1) ^ 2 := fun _ _ hc =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hPlo0) (sq_nonneg _)
    have hCS_le_P50 : C_S * C_e0 ≤ 50 * P_lo * (C_S + 1) ^ 2 * C_e0 := by
      have h1 : C_S ≤ P_lo * (C_S + 1) ^ 2 := le_trans hCS_sq (le_mul_of_one_le_left (sq_nonneg _) hPlo1)
      have h2 : C_S ≤ 50 * P_lo * (C_S + 1) ^ 2 := le_trans h1 ((le_mul_of_one_le_left (mul_nonneg hPlo0 (sq_nonneg (C_S + 1))) (by norm_num : (1 : ℝ) ≤ 50)).trans_eq (mul_assoc 50 P_lo ((C_S + 1) ^ 2)).symm)
      exact mul_le_mul_of_nonneg_right h2 hCe0_0
    have hWtLePlo : wtMax ≤ P_lo := (hMonLePlo wtMax 1 1 1 hWt0 le_rfl zero_le_one hD_sq1 zero_le_one hK_cu1 zero_le_one hDir_sq1).trans_eq' (by ring)
    have hDLePlo : (d : ℝ) ≤ P_lo := (hMonLePlo 1 (d : ℝ) 1 1 zero_le_one hOneLeWt (Nat.cast_nonneg _) hD_le zero_le_one hK_cu1 zero_le_one hDir_sq1).trans_eq' (by ring)
    have hD34_Sdbl : (((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + (m_l1 : ℝ)) *
        C_d4 * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) ^ 2 * Real.log (n : ℝ) ≤ C_S * ε_win := by
      have hEq : (((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + (m_l1 : ℝ)) *
          C_d4 * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) ^ 2 * Real.log (n : ℝ) =
          ((((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (C_d4 * (2 * C_pt) ^ 2)) *
          (((m₁ : ℝ) / (n : ℝ)) * (((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ))) := by ring
      have hProd : ((m₁ : ℝ) / (n : ℝ)) * (((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) ≤ ε_win :=
        le_trans (mul_le_mul hm₁DivEps hm₁LogDivN (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hnPos.le) hLogPos.le) hEps0) (mul_le_of_le_one_left hEps0 hEpsLe1)
      rw [hEq]
      exact mul_le_mul (le_trans (mul_le_mul_of_nonneg_right hKptLe hTermD40) hCS_d4) hProd (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hnPos.le) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hnPos.le) hLogPos.le)) hCS0
    have hD34_Sone : (((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + (m_l1 : ℝ)) *
        (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) ≤ C_S * ε_win := by
      rw [show (((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) =
        ((((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + (m_l1 : ℝ)) * ((K_ref : ℝ) * C_line * (2 * C_pt))) * ((m₁ : ℝ) / (n : ℝ)) by ring]
      exact mul_le_mul (le_trans (mul_le_mul_of_nonneg_right hKptLe hTermLn0) hCS_line) hm₁DivEps (div_nonneg (Nat.cast_nonneg _) hnPos.le) hCS0
    have hScale0 : 0 ≤ scaleRej := mul_nonneg (mul_nonneg (by norm_num) hKsl0) (Nat.cast_nonneg _)
    have h50PloCS0 : 0 ≤ 50 * P_lo * (C_S + 1) ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hPlo0) (sq_nonneg _)
    have h50PloCSCe0 : 0 ≤ 50 * P_lo * (C_S + 1) ^ 2 * C_e0 := mul_nonneg h50PloCS0 hCe0_0
    have hDKS0 : 0 ≤ (d : ℝ) * K_sl + C_S := add_nonneg (mul_nonneg (Nat.cast_nonneg _) hKsl0) hCS0
    have hWtDKD0 : 0 ≤ wtMax * ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) :=
      mul_nonneg hWt0 (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKsl0) (Nat.cast_nonneg _)) hCS0) (Nat.cast_nonneg _))
    have hSavDiv0 : 0 ≤ S_sav / (RB2 : ℝ) := div_nonneg hSsav0 (Nat.cast_nonneg _)
    have hLossEmpty : ∀ j : Fin 8, partialExpect pLo (H_lo j.succ) (w_lo j.succ) ∅ ≤ (C_wt_l * C_lo_loss) * ε_win * V_ref := fun j => by
      rw [hCompPELoss j pLo ∅]
      have hLift : ∀ (val : ℝ), val ≤ C_lo_loss * ε_win * V_tgt → W_max * val ≤ (C_wt_l * C_lo_loss) * ε_win * V_ref := fun val hVal => by
        calc W_max * val ≤ W_max * (C_lo_loss * ε_win * V_tgt) := mul_le_mul_of_nonneg_left hVal hW0
          _ = C_lo_loss * ε_win * (W_max * V_tgt) := by ring
          _ ≤ C_lo_loss * ε_win * (C_wt_l * V_ref) := mul_le_mul_of_nonneg_left hWtVtgtToRef (mul_nonneg hClo0 hEps0)
          _ = (C_wt_l * C_lo_loss) * ε_win * V_ref := by ring
      fin_cases j
      · change (∑ a ∈ (I_0.image Sum.inl).filter (fun a => ∅ ⊆ edge_loss 0 a), wt_loss 0 a * ∏ i ∈ edge_loss 0 a \ ∅, pLo i) ≤ (C_wt_l * C_lo_loss) * ε_win * V_ref
        refine le_trans (hPullSumEmptyLe Sum.inl Sum.inl_injective I_0 1 ed_0 (edge_loss 0) (wt_loss 0) (fun _ => rfl) (fun y hy => by dsimp [wt_loss, baseF]; rw [mul_one]; exact (hBgWt (baseF (Sum.inl y)) (hBaseFMem 0 _ (Finset.mem_image_of_mem _ hy))).2) ?_) (hLift _ le_rfl)
        refine hFinEmpty _ (C_S * C_e0) 0 (le_trans hL0.1 (by
          have h1 := le_trans (mul_le_mul_of_nonneg_right hKptsLe hCth0) hCS_th
          exact (le_of_eq (lo_l0_a _ _ _ _ _)).trans ((mul_le_mul_of_nonneg_right h1 (mul_nonneg hEps0 (mul_nonneg hCe0_0 hVtgt0))).trans_eq (lo_l0_b _ _ _ _ _)))) le_rfl hCS_le_P50 h50PloCS0
      · change (∑ a ∈ (I_1.image (Sum.inr ∘ Sum.inl)).filter (fun a => ∅ ⊆ edge_loss 1 a), wt_loss 1 a * ∏ i ∈ edge_loss 1 a \ ∅, pLo i) ≤ (C_wt_l * C_lo_loss) * ε_win * V_ref
        refine le_trans (hPullSumEmptyLe (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_1 (m_l1 : ℝ) ed_single (edge_loss 1) (wt_loss 1) (fun _ => rfl) (fun y hy => by dsimp [wt_loss, baseF]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hBgWt _ (hBaseFMem 1 _ (Finset.mem_image_of_mem _ hy))).2 (Nat.cast_nonneg m_l1)) ?_) (hLift _ le_rfl)
        refine hFinEmpty _ (wtMax * C_S * C_e0) (wtMax * K_sl ^ 2 * (D : ℝ)) (le_trans hL1.1 (by
          have hT1 : (L_fam1.card : ℝ) * (C_b1_late * ε_win) * (C_e0 * V_tgt) ≤ C_S * C_e0 * (ε_win * V_tgt) :=
            (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hLFam1Card hCb10) hCS_b1)
              (mul_nonneg hEps0 (mul_nonneg hCe0_0 hVtgt0))).trans_eq (by ring))
          have hT2 : (L_fam1.card : ℝ) * (m_l1 : ℝ) * S_sav ≤ (K_sl ^ 2 * (D : ℝ)) * S_sav :=
            (mul_le_mul_of_nonneg_right (mul_le_mul hLFam1Card hMl1LeKsl (Nat.cast_nonneg _) (mul_nonneg hKsl0 (Nat.cast_nonneg _))) hSsav0).trans_eq (by ring)
          exact (mul_le_mul hMl1LeWt (add_le_add hT1 hT2) (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCb10 hEps0)) (mul_nonneg hCe0_0 hVtgt0)) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hSsav0)) hWt0).trans_eq (by ring))) (mul_nonneg (mul_nonneg hWt0 (sq_nonneg _)) (Nat.cast_nonneg _))
          (by have h1 : wtMax * C_S ≤ P_lo * (C_S + 1) ^ 2 := mul_le_mul hWtLePlo hCS_sq hCS0 hPlo0
              exact mul_le_mul_of_nonneg_right (le_trans h1 (by linarith only [mul_nonneg hPlo0 (sq_nonneg (C_S + 1))])) hCe0_0)
          (by have hP : wtMax * K_sl ^ 2 * (D : ℝ) ≤ P_lo :=
                (hMonLePlo wtMax 1 (K_sl ^ 2) (D : ℝ) hWt0 le_rfl zero_le_one hD_sq1 (sq_nonneg _) hK2_le (Nat.cast_nonneg _) hD1_le).trans_eq' (by ring)
              exact le_trans ((le_of_eq (by ring)).trans (mul_le_mul hP h1_sq zero_le_one hPlo0)) (by linarith only [mul_nonneg hPlo0 (sq_nonneg (C_S + 1))]))
      · change (∑ a ∈ (I_2.image (Sum.inr ∘ Sum.inl)).filter (fun a => ∅ ⊆ edge_loss 2 a), wt_loss 2 a * ∏ i ∈ edge_loss 2 a \ ∅, pLo i) ≤ (C_wt_l * C_lo_loss) * ε_win * V_ref
        refine le_trans (hPullSumEmptyLe (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_2 (m_l0 : ℝ) ed_single (edge_loss 2) (wt_loss 2) (fun _ => rfl) (fun y hy => by dsimp [wt_loss, baseF]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hBgWt _ (hBaseFMem 2 _ (Finset.mem_image_of_mem _ hy))).2 (Nat.cast_nonneg m_l0)) ?_) (hLift _ le_rfl)
        refine hFinEmpty _ (wtMax * C_S * C_e0) (wtMax * K_sl ^ 2 * (D : ℝ)) (le_trans hL2.1 (by
          have hT1 : (L_fam2.card : ℝ) * (C_b1_late * ε_win) * (C_e0 * V_tgt) ≤ C_S * C_e0 * (ε_win * V_tgt) :=
            (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hLFam2Card hCb10) hCS_b1)
              (mul_nonneg hEps0 (mul_nonneg hCe0_0 hVtgt0))).trans_eq (by ring))
          have hT2 : (L_fam2.card : ℝ) * (m_l1 : ℝ) * S_sav ≤ (K_sl ^ 2 * (D : ℝ)) * S_sav :=
            (mul_le_mul_of_nonneg_right (mul_le_mul hLFam2Card hMl1LeKsl (Nat.cast_nonneg _) (mul_nonneg hKsl0 (Nat.cast_nonneg _))) hSsav0).trans_eq (by ring)
          exact (mul_le_mul hMl0LeWt (add_le_add hT1 hT2) (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCb10 hEps0)) (mul_nonneg hCe0_0 hVtgt0)) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hSsav0)) hWt0).trans_eq (by ring))) (mul_nonneg (mul_nonneg hWt0 (sq_nonneg _)) (Nat.cast_nonneg _))
          (by have h1 : wtMax * C_S ≤ P_lo * (C_S + 1) ^ 2 := mul_le_mul hWtLePlo hCS_sq hCS0 hPlo0
              exact mul_le_mul_of_nonneg_right (le_trans h1 (by linarith only [mul_nonneg hPlo0 (sq_nonneg (C_S + 1))])) hCe0_0)
          (by have hP : wtMax * K_sl ^ 2 * (D : ℝ) ≤ P_lo :=
                (hMonLePlo wtMax 1 (K_sl ^ 2) (D : ℝ) hWt0 le_rfl zero_le_one hD_sq1 (sq_nonneg _) hK2_le (Nat.cast_nonneg _) hD1_le).trans_eq' (by ring)
              exact le_trans ((le_of_eq (by ring)).trans (mul_le_mul hP h1_sq zero_le_one hPlo0)) (by linarith only [mul_nonneg hPlo0 (sq_nonneg (C_S + 1))]))
      · change (∑ a ∈ (I_3.image (Sum.inr ∘ Sum.inr)).filter (fun a => ∅ ⊆ edge_loss 3 a), wt_loss 3 a * ∏ i ∈ edge_loss 3 a \ ∅, pLo i) ≤ (C_wt_l * C_lo_loss) * ε_win * V_ref
        refine le_trans (hPullSumEmptyLe (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) I_3 scaleRej ed_dbl (edge_loss 3) (wt_loss 3) (fun _ => rfl) (fun y hy => by dsimp [wt_loss, baseF]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hBgWt _ (hBaseFMem 3 _ (Finset.mem_image_of_mem _ hy))).2 hScale0) ?_) (hLift _ le_rfl)
        refine hFinEmpty _ (wtMax * C_S ^ 2 * C_e0) (9 * wtMax * (d : ℝ) ^ 2 * K_sl ^ 2 * (D : ℝ) ^ 2 * C_S) (by
          have hL3' := hL3.1; simp only [mul_one] at hL3'; refine le_trans hL3' ?_
          have hT1 : ((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * (C_b1_late * ε_win) ^ 2 * (C_e0 * V_tgt) ≤ C_S ^ 2 * C_e0 * (ε_win * V_tgt) := by
            have h1 : ((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * C_b1_late ≤ C_S :=
              le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKmpLe (Nat.cast_nonneg _)) hCb10) hCS_b1
            have h2 : (((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * C_b1_late) * C_b1_late ≤ C_S ^ 2 := by rw [sq]; exact mul_le_mul h1 hCS_b1_alone hCb10 hCS0
            have hEpsSq : ε_win ^ 2 ≤ ε_win := by rw [sq]; exact mul_le_of_le_one_left hEps0 hEpsLe1
            exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (mul_le_mul h2 hEpsSq (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hCe0_0 hVtgt0)).trans_eq (by ring))
          have hT2 : (2 * (D : ℝ) * (d : ℝ) * (C_b1_late * ε_win) + (d : ℝ) ^ 2) * ((D : ℝ) * (2 * (P_new.card : ℝ) * (m_l1 : ℝ) + (m_l1 : ℝ) ^ 2) * S_sav) ≤ (9 * (d : ℝ) ^ 2 * K_sl ^ 2 * (D : ℝ) ^ 2 * C_S) * S_sav := by
            have hA : 2 * (D : ℝ) * (d : ℝ) * (C_b1_late * ε_win) + (d : ℝ) ^ 2 ≤ 3 * (d : ℝ) ^ 2 * (D : ℝ) * C_S := by
              have h1 : C_b1_late * ε_win ≤ C_S := le_trans (mul_le_of_le_one_right hCb10 hEpsLe1) hCS_b1_alone
              have hTerm1 : 2 * (D : ℝ) * (d : ℝ) * (C_b1_late * ε_win) ≤ 2 * (d : ℝ) ^ 2 * (D : ℝ) * C_S :=
                (mul_le_mul (mul_le_mul_of_nonneg_left hD_le_sq (mul_nonneg zero_le_two (Nat.cast_nonneg _))) h1 (mul_nonneg hCb10 hEps0) (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (sq_nonneg _))).trans_eq (by ring)
              have hTerm2 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 * (D : ℝ) * C_S :=
                (le_mul_of_one_le_right (sq_nonneg (d : ℝ)) (one_le_mul_of_one_le_of_one_le hD_pos hCS1)).trans_eq (by ring)
              linarith only [hTerm1, hTerm2]
            have hB : (D : ℝ) * (2 * (P_new.card : ℝ) * (m_l1 : ℝ) + (m_l1 : ℝ) ^ 2) ≤ 3 * (D : ℝ) * K_sl ^ 2 := by
              have h1 : (P_new.card : ℝ) * (m_l1 : ℝ) ≤ K_sl ^ 2 := by rw [sq]; exact mul_le_mul hPNewLeKsl hMl1LeKsl (Nat.cast_nonneg _) hKsl0
              have h2 : (m_l1 : ℝ) ^ 2 ≤ K_sl ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hMl1LeKsl 2
              exact (mul_le_mul_of_nonneg_left (show 2 * (P_new.card : ℝ) * (m_l1 : ℝ) + (m_l1 : ℝ) ^ 2 ≤ 3 * K_sl ^ 2 by linarith only [h1, h2]) (Nat.cast_nonneg D)).trans_eq (by ring)
            exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (mul_le_mul hA hB (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _))) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg _)) hCS0)) hSsav0).trans_eq (by ring))
          exact (mul_le_mul hScaleLeWt (add_le_add hT1 hT2) (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)) (mul_nonneg hCe0_0 hVtgt0)) (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (mul_nonneg hCb10 hEps0)) (sq_nonneg _)) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _))) hSsav0))) hWt0).trans_eq (by ring)) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hWt0) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) hCS0)
          (by have h1 : wtMax * C_S ^ 2 ≤ P_lo * (C_S + 1) ^ 2 := mul_le_mul hWtLePlo hCS2_sq (sq_nonneg _) hPlo0
              exact mul_le_mul_of_nonneg_right (le_trans h1 (by linarith only [mul_nonneg hPlo0 (sq_nonneg (C_S + 1))])) hCe0_0)
          (by have hP := hMonLePlo wtMax ((d : ℝ) ^ 2) (K_sl ^ 2) ((D : ℝ) ^ 2) hWt0 le_rfl (sq_nonneg _) (le_add_of_nonneg_right zero_le_one) (sq_nonneg _) hK2_le (sq_nonneg _) hD2_le
              have h1 := mul_le_mul hP hCS_sq hCS0 hPlo0
              exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 9)).trans (by linarith only [mul_nonneg hPlo0 (sq_nonneg (C_S + 1))])))
      · change (∑ a ∈ (I_4.image (Sum.inr ∘ Sum.inl)).filter (fun a => ∅ ⊆ edge_loss 4 a), wt_loss 4 a * ∏ i ∈ edge_loss 4 a \ ∅, pLo i) ≤ (C_wt_l * C_lo_loss) * ε_win * V_ref
        refine le_trans (hPullSumEmptyLe (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_4 1 ed_single (edge_loss 4) (wt_loss 4) (fun _ => rfl) (fun y hy => by dsimp [wt_loss, baseF]; rw [mul_one]; exact (hBgWt _ (hBaseFMem 4 _ (Finset.mem_image_of_mem _ hy))).2) ?_) (hLift _ le_rfl)
        refine hFinEmpty _ (C_S * C_e0) 0 (le_trans hL4.1 (by
          have h1 := le_trans (mul_le_mul_of_nonneg_right hPathLeR (mul_nonneg zero_le_two hCpt0)) hCS_pt
          exact (le_of_eq (lo_l0_a _ _ _ _ _)).trans ((mul_le_mul_of_nonneg_right h1 (mul_nonneg hEps0 (mul_nonneg hCe0_0 hVtgt0))).trans_eq (lo_l0_b _ _ _ _ _)))) le_rfl hCS_le_P50 h50PloCS0
      · change (∑ a ∈ (I_5.image (Sum.inr ∘ Sum.inl)).filter (fun a => ∅ ⊆ edge_loss 5 a), wt_loss 5 a * ∏ i ∈ edge_loss 5 a \ ∅, pLo i) ≤ (C_wt_l * C_lo_loss) * ε_win * V_ref
        refine le_trans (hPullSumEmptyLe (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_5 1 ed_single (edge_loss 5) (wt_loss 5) (fun _ => rfl) (fun y hy => by dsimp [wt_loss, baseF]; rw [mul_one]; exact (hBgWt _ (hBaseFMem 5 _ (Finset.mem_image_of_mem _ hy))).2) ?_) (hLift _ le_rfl)
        refine hFinEmpty _ (C_S * C_e0) 0 (le_trans hL5.1 (by
          have h1 := le_trans (mul_le_mul_of_nonneg_right hPathLeR hTermGb0) hCS_gb
          exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right h1 (mul_nonneg hEps0 (mul_nonneg hCe0_0 hVtgt0))).trans_eq (by ring)))) le_rfl hCS_le_P50 h50PloCS0
      · change (∑ a ∈ (I_6.image (Sum.inr ∘ Sum.inr)).filter (fun a => ∅ ⊆ edge_loss 6 a), wt_loss 6 a * ∏ i ∈ edge_loss 6 a \ ∅, pLo i) ≤ (C_wt_l * C_lo_loss) * ε_win * V_ref
        refine le_trans (hPullSumEmptyLe (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) I_6 1 ed_dbl (edge_loss 6) (wt_loss 6) (fun _ => rfl) (fun y hy => by dsimp [wt_loss, baseF]; rw [mul_one]; exact (hBgWt _ (hBaseFMem 6 _ (Finset.mem_image_of_mem _ hy))).2) ?_) (hLift _ le_rfl)
        refine hFinEmpty _ (3 * (d : ℝ) * C_S * C_e0) (2 * (d : ℝ) ^ 2 * K_sl ^ 3) (le_trans hL6.1 (by
          have hT1 : _ ≤ C_S * C_e0 * (ε_win * V_tgt) := (mul_le_mul_of_nonneg_right hD34_Sdbl (mul_nonneg hCe0_0 hVtgt0)).trans_eq (mul_mul_mul_comm C_S ε_win C_e0 V_tgt)
          have hT2 : _ ≤ (2 * (d : ℝ) * C_S * C_e0) * (ε_win * V_tgt) :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD34_Sone (mul_nonneg zero_le_two (Nat.cast_nonneg _))) (mul_nonneg hCe0_0 hVtgt0)).trans_eq (lo_m2 _ _ _ _ _)
          have hT3 : (d : ℝ) ^ 2 * ((m_l1 : ℝ) * ((((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + (m_l1 : ℝ)) ^ 2 + (m_l1 : ℝ))) * (S_sav / (RB2 : ℝ)) ≤ (2 * (d : ℝ) ^ 2 * K_sl ^ 3) * S_sav := by
            have hK2 : ((((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + (m_l1 : ℝ)) ^ 2 + (m_l1 : ℝ)) ≤ 2 * K_sl ^ 2 := by
              have ha := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hKptLe 2
              have hb : (m_l1 : ℝ) ≤ K_sl ^ 2 := le_trans hMl1LeKsl hK_le_sq
              linarith only [ha, hb]
            exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hMl1LeKsl hK2 (add_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hKsl0) (sq_nonneg (d : ℝ))) hSavDivRB2 hSavDiv0 (mul_nonneg (sq_nonneg _) (mul_nonneg hKsl0 (mul_nonneg zero_le_two (sq_nonneg _))))).trans_eq (by
              have hF : ∀ x y : ℝ, x ^ 2 * (y * (2 * y ^ 2)) = 2 * x ^ 2 * y ^ 3 := fun x y => by ring
              rw [hF])
          have h1d : C_S * C_e0 * (ε_win * V_tgt) ≤ ((d : ℝ) * C_S * C_e0) * (ε_win * V_tgt) :=
            (le_mul_of_one_le_left (mul_nonneg (mul_nonneg hCS0 hCe0_0) (mul_nonneg hEps0 hVtgt0)) hDmax1).trans_eq (lo_m3 _ _ _ _)
          refine (add_le_add (add_le_add (hT1.trans h1d) hT2) hT3).trans_eq ?_
          rw [← add_mul, show (d : ℝ) * C_S * C_e0 + 2 * (d : ℝ) * C_S * C_e0 = 3 * (d : ℝ) * C_S * C_e0 by
            have hF : ∀ x y z : ℝ, x * y * z + 2 * x * y * z = 3 * x * y * z := fun x y z => by ring
            exact hF _ _ _])) (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (pow_nonneg hKsl0 3))
          (by have h1 : (d : ℝ) * C_S ≤ P_lo * (C_S + 1) ^ 2 := mul_le_mul hDLePlo hCS_sq hCS0 hPlo0
              have h2 : 3 * (d : ℝ) * C_S ≤ 50 * P_lo * (C_S + 1) ^ 2 := by linarith only [h1, mul_nonneg hPlo0 (sq_nonneg (C_S + 1))]
              exact mul_le_mul_of_nonneg_right h2 hCe0_0)
          (by have hP : (d : ℝ) ^ 2 * K_sl ^ 3 ≤ P_lo :=
                (hMonLePlo 1 ((d : ℝ) ^ 2) (K_sl ^ 3) 1 zero_le_one hOneLeWt (sq_nonneg _) (le_add_of_nonneg_right zero_le_one) (pow_nonneg hKsl0 3) hK3_le zero_le_one hDir_sq1).trans_eq' (by ring)
              have h1 : (d : ℝ) ^ 2 * K_sl ^ 3 ≤ P_lo * (C_S + 1) ^ 2 := (le_of_eq (by ring)).trans (mul_le_mul hP h1_sq zero_le_one hPlo0)
              linarith only [h1, mul_nonneg hPlo0 (sq_nonneg (C_S + 1))])
      · change (∑ a ∈ (I_7.image (Sum.inr ∘ Sum.inl)).filter (fun a => ∅ ⊆ edge_loss 7 a), wt_loss 7 a * ∏ i ∈ edge_loss 7 a \ ∅, pLo i) ≤ (C_wt_l * C_lo_loss) * ε_win * V_ref
        refine le_trans (hPullSumEmptyLe (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_7 1 ed_single (edge_loss 7) (wt_loss 7) (fun _ => rfl) (fun y hy => by dsimp [wt_loss, baseF]; rw [mul_one]; exact (hBgWt _ (hBaseFMem 7 _ (Finset.mem_image_of_mem _ hy))).2) ?_) (hLift _ le_rfl)
        refine hFinEmpty _ (C_S * C_e0) (K_sl ^ 2 * (D : ℝ)) (le_trans hL7.1 (by
          rw [one_mul]
          have hT1 : (L_fam7.card : ℝ) * (C_b1_late * ε_win) * (C_e0 * V_tgt) ≤ C_S * C_e0 * (ε_win * V_tgt) :=
            (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hLFam7Card hCb10) hCS_b1)
              (mul_nonneg hEps0 (mul_nonneg hCe0_0 hVtgt0))).trans_eq (by ring))
          have hT2 : (L_fam7.card : ℝ) * (m_l1 : ℝ) * S_sav ≤ (K_sl ^ 2 * (D : ℝ)) * S_sav :=
            (mul_le_mul_of_nonneg_right (mul_le_mul hLFam7Card hMl1LeKsl (Nat.cast_nonneg _) (mul_nonneg hKsl0 (Nat.cast_nonneg _))) hSsav0).trans_eq (by ring)
          linarith only [hT1, hT2])) (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hCS_le_P50
          (by have hP : K_sl ^ 2 * (D : ℝ) ≤ P_lo :=
                (hMonLePlo 1 1 (K_sl ^ 2) (D : ℝ) zero_le_one hOneLeWt zero_le_one hD_sq1 (sq_nonneg _) hK2_le (Nat.cast_nonneg _) hD1_le).trans_eq' (by ring)
              have h1 : K_sl ^ 2 * (D : ℝ) ≤ P_lo * (C_S + 1) ^ 2 := (le_of_eq (by ring)).trans (mul_le_mul hP h1_sq zero_le_one hPlo0)
              linarith only [h1, mul_nonneg hPlo0 (sq_nonneg (C_S + 1))])
    have hLossNE : ∀ j : Fin 8, ∀ A : Finset _, A.Nonempty → partialExpect pLo (H_lo j.succ) (w_lo j.succ) A ≤ E'_lo j.succ := fun j A hANE => by
      rw [hCompPELoss j pLo A]
      have hLift : ∀ (val : ℝ), val ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V_tgt → W_max * val ≤ E'_lo j.succ := fun val hVal => by
        dsimp only [E'_lo]
        calc W_max * val ≤ W_max * (C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V_tgt) := mul_le_mul_of_nonneg_left hVal hW0
          _ = C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * (W_max * V_tgt) := by ring
          _ ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * (C_wt_l * V_ref) :=
              mul_le_mul_of_nonneg_left hWtVtgtToRef (mul_nonneg (mul_nonneg hClo0 (pow_nonneg hLPos.le (7 * q.Mfac))) hEps0)
          _ = (C_wt_l * C_lo_Ep) * (egloL n) ^ (7 * q.Mfac) * ε_win * V_ref := by ring
      have hDKS_le : (d : ℝ) * K_sl + C_S ≤ 50 * P_lo * (C_S + 1) ^ 2 := by
        have hP1 : (d : ℝ) * K_sl ≤ P_lo :=
          (hMonLePlo 1 (d : ℝ) K_sl 1 zero_le_one hOneLeWt (Nat.cast_nonneg _) hD_le hKsl0 hK1_le zero_le_one hDir_sq1).trans_eq' (by ring)
        have h1 : (d : ℝ) * K_sl ≤ P_lo * (C_S + 1) ^ 2 := (le_of_eq (by ring)).trans (mul_le_mul hP1 h1_sq zero_le_one hPlo0)
        have h2 : C_S ≤ P_lo * (C_S + 1) ^ 2 := le_trans hCS_sq (le_mul_of_one_le_left (sq_nonneg _) hPlo1)
        linarith only [h1, h2, mul_nonneg hPlo0 (sq_nonneg (C_S + 1))]
      have hWtDKD_le : wtMax * ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) ≤ 50 * P_lo * (C_S + 1) ^ 2 := by
        have hP1 := hMonLePlo wtMax (d : ℝ) K_sl (D : ℝ) hWt0 le_rfl (Nat.cast_nonneg _) hD_le hKsl0 hK1_le (Nat.cast_nonneg _) hD1_le
        have hP2 : wtMax * (d : ℝ) ≤ P_lo :=
          (hMonLePlo wtMax (d : ℝ) 1 1 hWt0 le_rfl (Nat.cast_nonneg _) hD_le zero_le_one hK_cu1 zero_le_one hDir_sq1).trans_eq' (by ring)
        have h1 : wtMax * ((d : ℝ) * K_sl * (D : ℝ)) ≤ P_lo * (C_S + 1) ^ 2 := (le_of_eq (by ring)).trans (mul_le_mul hP1 h1_sq zero_le_one hPlo0)
        have h2 : wtMax * C_S ≤ P_lo * (C_S + 1) ^ 2 := mul_le_mul hWtLePlo hCS_sq hCS0 hPlo0
        have h3 : wtMax * (d : ℝ) ≤ P_lo * (C_S + 1) ^ 2 := (le_of_eq (by ring)).trans (mul_le_mul hP2 h1_sq zero_le_one hPlo0)
        have hEq : wtMax * ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) = wtMax * ((d : ℝ) * K_sl * (D : ℝ)) + wtMax * C_S + wtMax * (d : ℝ) := by ring
        linarith only [hEq, h1, h2, h3, mul_nonneg hPlo0 (sq_nonneg (C_S + 1))]
      fin_cases j
      · change (∑ a ∈ (I_0.image Sum.inl).filter (fun a => A ⊆ edge_loss 0 a), wt_loss 0 a * ∏ i ∈ edge_loss 0 a \ A, pLo i) ≤ E'_lo (0 : Fin 8).succ
        refine le_trans (hPullSumLe Sum.inl Sum.inl_injective I_0 1 ed_0 (edge_loss 0) (wt_loss 0) (fun _ => rfl) (fun y hy => by dsimp [wt_loss, baseF]; rw [mul_one]; exact (hBgWt (baseF (Sum.inl y)) (hBaseFMem 0 _ (Finset.mem_image_of_mem _ hy))).2) A ?_) (hLift _ le_rfl)
        refine hFinNE _ 0 ((d : ℝ) * K_sl + C_S) (le_trans (hL0.2 A hANE) (by
          rw [zero_mul, zero_add]
          have hB1 : max ((2 * (r_tgt.pathLen : ℝ) + 1) * S_sav + (m_l1 : ℝ) * S_sav) S_sav ≤ K_sl * S_sav := max_le
            ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hKptsLe hSsav0)) (le_mul_of_one_le_left hSsav0 hKsl1)
          have hB2 : ((2 * (r_tgt.pathLen : ℝ) + 1) + (m_l1 : ℝ)) * (C_th * ε_win) ≤ C_S :=
            (le_of_eq (by ring)).trans (le_trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hKptsLe hCth0) hCS_th) hEps0) (mul_le_of_le_one_right hCS0 hEpsLe1))
          have hM1 := mul_le_mul_of_nonneg_left hB1 (Nat.cast_nonneg d); simp only [← mul_assoc] at hM1
          have hM2 := mul_le_mul_of_nonneg_right hB2 hSsav0
          exact lo_add_dist hM1 hM2)) le_rfl hDKS0 h50PloCSCe0 hDKS_le
      · change (∑ a ∈ (I_1.image (Sum.inr ∘ Sum.inl)).filter (fun a => A ⊆ edge_loss 1 a), wt_loss 1 a * ∏ i ∈ edge_loss 1 a \ A, pLo i) ≤ E'_lo (1 : Fin 8).succ
        refine le_trans (hPullSumLe (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_1 (m_l1 : ℝ) ed_single (edge_loss 1) (wt_loss 1) (fun _ => rfl) (fun y hy => by dsimp [wt_loss, baseF]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hBgWt _ (hBaseFMem 1 _ (Finset.mem_image_of_mem _ hy))).2 (Nat.cast_nonneg m_l1)) A ?_) (hLift _ le_rfl)
        refine hFinNE _ 0 (wtMax * ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ))) (le_trans (hL1.2 A hANE) (by
          rw [zero_mul, zero_add]
          have hB1 : max ((L_fam1.card : ℝ) * S_sav) S_sav ≤ (K_sl * (D : ℝ)) * S_sav := max_le (mul_le_mul_of_nonneg_right hLFam1Card hSsav0) (le_mul_of_one_le_left hSsav0 hKD_ge1)
          have hB2 : (L_fam1.card : ℝ) * (C_b1_late * ε_win) ≤ C_S :=
            (le_of_eq (by ring)).trans (le_trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hLFam1Card hCb10) hCS_b1) hEps0) (mul_le_of_le_one_right hCS0 hEpsLe1))
          have hIn : (d : ℝ) * max ((L_fam1.card : ℝ) * S_sav) S_sav + ((L_fam1.card : ℝ) * (C_b1_late * ε_win) + (d : ℝ)) * S_sav ≤ ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) * S_sav := by
            have hM1 := mul_le_mul_of_nonneg_left hB1 (Nat.cast_nonneg d); simp only [← mul_assoc] at hM1
            have hM2 := mul_le_mul_of_nonneg_right (add_le_add hB2 (le_refl (d : ℝ))) hSsav0
            linarith only [hM1, hM2, show ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) * S_sav = (d : ℝ) * K_sl * (D : ℝ) * S_sav + (C_S + (d : ℝ)) * S_sav by ring]
          exact (mul_le_mul hMl1LeWt hIn (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_trans hSsav0 (le_max_right _ _))) (mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCb10 hEps0)) (Nat.cast_nonneg _)) hSsav0)) hWt0).trans_eq (by ring))) le_rfl hWtDKD0 h50PloCSCe0 hWtDKD_le
      · change (∑ a ∈ (I_2.image (Sum.inr ∘ Sum.inl)).filter (fun a => A ⊆ edge_loss 2 a), wt_loss 2 a * ∏ i ∈ edge_loss 2 a \ A, pLo i) ≤ E'_lo (2 : Fin 8).succ
        refine le_trans (hPullSumLe (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_2 (m_l0 : ℝ) ed_single (edge_loss 2) (wt_loss 2) (fun _ => rfl) (fun y hy => by dsimp [wt_loss, baseF]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hBgWt _ (hBaseFMem 2 _ (Finset.mem_image_of_mem _ hy))).2 (Nat.cast_nonneg m_l0)) A ?_) (hLift _ le_rfl)
        refine hFinNE _ 0 (wtMax * ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ))) (le_trans (hL2.2 A hANE) (by
          rw [zero_mul, zero_add]
          have hB1 : max ((L_fam2.card : ℝ) * S_sav) S_sav ≤ (K_sl * (D : ℝ)) * S_sav := max_le (mul_le_mul_of_nonneg_right hLFam2Card hSsav0) (le_mul_of_one_le_left hSsav0 hKD_ge1)
          have hB2 : (L_fam2.card : ℝ) * (C_b1_late * ε_win) ≤ C_S :=
            (le_of_eq (by ring)).trans (le_trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hLFam2Card hCb10) hCS_b1) hEps0) (mul_le_of_le_one_right hCS0 hEpsLe1))
          have hIn : (d : ℝ) * max ((L_fam2.card : ℝ) * S_sav) S_sav + ((L_fam2.card : ℝ) * (C_b1_late * ε_win) + (d : ℝ)) * S_sav ≤ ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) * S_sav := by
            have hM1 := mul_le_mul_of_nonneg_left hB1 (Nat.cast_nonneg d); simp only [← mul_assoc] at hM1
            have hM2 := mul_le_mul_of_nonneg_right (add_le_add hB2 (le_refl (d : ℝ))) hSsav0
            linarith only [hM1, hM2, show ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) * S_sav = (d : ℝ) * K_sl * (D : ℝ) * S_sav + (C_S + (d : ℝ)) * S_sav by ring]
          exact (mul_le_mul hMl0LeWt hIn (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_trans hSsav0 (le_max_right _ _))) (mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCb10 hEps0)) (Nat.cast_nonneg _)) hSsav0)) hWt0).trans_eq (by ring))) le_rfl hWtDKD0 h50PloCSCe0 hWtDKD_le
      · change (∑ a ∈ (I_3.image (Sum.inr ∘ Sum.inr)).filter (fun a => A ⊆ edge_loss 3 a), wt_loss 3 a * ∏ i ∈ edge_loss 3 a \ A, pLo i) ≤ E'_lo (3 : Fin 8).succ
        refine le_trans (hPullSumLe (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) I_3 scaleRej ed_dbl (edge_loss 3) (wt_loss 3) (fun _ => rfl) (fun y hy => by dsimp [wt_loss, baseF]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hBgWt _ (hBaseFMem 3 _ (Finset.mem_image_of_mem _ hy))).2 hScale0) A ?_) (hLift _ le_rfl)
        refine hFinNE _ 0 (10 * P_lo * (C_S + 1) ^ 2) (by
          refine (le_of_eq (Finset.sum_congr rfl fun _ _ => congrArg (· * _) (mul_one scaleRej).symm)).trans ((hL3.2 A hANE).trans ?_); rw [zero_mul, zero_add]
          have hFixL : (D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav) ≤ (D : ℝ) * K_sl * S_sav :=
            (le_of_eq (by rw [← add_mul])).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKmpLe hSsav0) (Nat.cast_nonneg D)).trans_eq (mul_assoc (D : ℝ) K_sl S_sav).symm)
          have hFixL0 : 0 ≤ (D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav) :=
            mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hSsav0) (mul_nonneg (Nat.cast_nonneg _) hSsav0))
          have hBb1LeCS : C_b1_late * ε_win ≤ C_S := le_trans (mul_le_of_le_one_right hCb10 hEpsLe1) hCS_b1_alone
          have hDBb1 : (D : ℝ) * (C_b1_late * ε_win) ≤ C_S :=
            (le_of_eq (mul_assoc (D : ℝ) C_b1_late ε_win).symm).trans (le_trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg D) hKsl1) hCb10) hCS_b1) hEps0) (mul_le_of_le_one_right hCS0 hEpsLe1))
          have hDBb10 : 0 ≤ (D : ℝ) * (C_b1_late * ε_win) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCb10 hEps0)
          have hT1 : (d : ℝ) ^ 2 * max (scaleRej * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * S_sav) ≤ P_lo * (C_S + 1) ^ 2 * S_sav := by
            have hM : max (scaleRej * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * S_sav) ≤ wtMax * K_sl * (D : ℝ) * S_sav := max_le
              ((mul_le_mul hScaleLeWt hFixL hFixL0 hWt0).trans_eq (lo_m4 _ _ _ _))
              ((mul_le_mul hScaleLeWt (le_mul_of_one_le_left hSsav0 hKD_ge1) hSsav0 hWt0).trans_eq (lo_m5 _ _ _ _))
            have hP := hMonLePlo wtMax ((d : ℝ) ^ 2) K_sl (D : ℝ) hWt0 le_rfl (sq_nonneg _) (le_add_of_nonneg_right zero_le_one) hKsl0 hK1_le (Nat.cast_nonneg _) hD1_le
            exact (mul_le_mul_of_nonneg_left hM (sq_nonneg (d : ℝ))).trans ((le_of_eq (lo_m6 _ _ _ _ _)).trans (mul_le_mul_of_nonneg_right (mul_le_mul hP h1_sq zero_le_one hPlo0) hSsav0))
          have hT2 : 2 * (d : ℝ) * max (scaleRej * (D : ℝ) * (C_b1_late * ε_win) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * (D : ℝ) * (C_b1_late * ε_win) * S_sav) ≤ 2 * P_lo * (C_S + 1) ^ 2 * S_sav := by
            have hScDB : scaleRej * (D : ℝ) * (C_b1_late * ε_win) ≤ wtMax * C_S :=
              (le_of_eq (mul_assoc scaleRej (D : ℝ) (C_b1_late * ε_win))).trans (mul_le_mul hScaleLeWt hDBb1 hDBb10 hWt0)
            have hM : max (scaleRej * (D : ℝ) * (C_b1_late * ε_win) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * (D : ℝ) * (C_b1_late * ε_win) * S_sav) ≤ wtMax * C_S * ((D : ℝ) * K_sl * S_sav) := max_le
              (mul_le_mul hScDB hFixL hFixL0 (mul_nonneg hWt0 hCS0))
              (mul_le_mul hScDB (le_mul_of_one_le_left hSsav0 hDK_ge1) hSsav0 (mul_nonneg hWt0 hCS0))
            have hP := hMonLePlo wtMax (d : ℝ) K_sl (D : ℝ) hWt0 le_rfl (Nat.cast_nonneg _) hD_le hKsl0 hK1_le (Nat.cast_nonneg _) hD1_le
            exact (mul_le_mul_of_nonneg_left hM (mul_nonneg zero_le_two (Nat.cast_nonneg _))).trans
              ((le_of_eq (lo_m7 _ _ _ _ _ _)).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hP hCS_sq hCS0 hPlo0) zero_le_two) hSsav0).trans_eq (lo_m8 _ _ _)))
          have hT3 : scaleRej * ((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * (C_b1_late * ε_win) ^ 2 * S_sav ≤ P_lo * (C_S + 1) ^ 2 * S_sav := by
            have h1 : ((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * (C_b1_late * ε_win) ^ 2 ≤ C_S ^ 2 := by
              have ha : ((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * (C_b1_late * ε_win) ≤ C_S :=
                (le_of_eq (mul_assoc _ C_b1_late ε_win).symm).trans (le_trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKmpLe (Nat.cast_nonneg _)) hCb10) hCS_b1) hEps0) (mul_le_of_le_one_right hCS0 hEpsLe1))
              exact (le_of_eq (lo_m9 _ _)).trans ((mul_le_mul ha hBb1LeCS (mul_nonneg hCb10 hEps0) hCS0).trans_eq (sq C_S).symm)
            have hA1 := (le_of_eq (lo_m10 _ _ _ _ _)).trans (mul_le_mul_of_nonneg_right (mul_le_mul hScaleLeWt h1 (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)) hWt0) hSsav0)
            exact le_trans hA1 (mul_le_mul_of_nonneg_right (mul_le_mul hWtLePlo hCS2_sq (sq_nonneg _) hPlo0) hSsav0)
          have hT4 : 2 * ((d : ℝ) * max (scaleRej * (d : ℝ) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * (d : ℝ) * S_sav) +
              scaleRej * (d : ℝ) * (D : ℝ) * (C_b1_late * ε_win) * S_sav) ≤ 4 * P_lo * (C_S + 1) ^ 2 * S_sav := by
            have hM1 : (d : ℝ) * max (scaleRej * (d : ℝ) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * (d : ℝ) * S_sav) ≤ P_lo * (C_S + 1) ^ 2 * S_sav := by
              have hMm : max (scaleRej * (d : ℝ) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * (d : ℝ) * S_sav) ≤ wtMax * (d : ℝ) * ((D : ℝ) * K_sl * S_sav) := max_le
                (mul_le_mul (mul_le_mul_of_nonneg_right hScaleLeWt (Nat.cast_nonneg d)) hFixL hFixL0 (mul_nonneg hWt0 (Nat.cast_nonneg _)))
                (mul_le_mul (mul_le_mul_of_nonneg_right hScaleLeWt (Nat.cast_nonneg d)) (le_mul_of_one_le_left hSsav0 hDK_ge1) hSsav0 (mul_nonneg hWt0 (Nat.cast_nonneg _)))
              have hP := hMonLePlo wtMax ((d : ℝ) ^ 2) K_sl (D : ℝ) hWt0 le_rfl (sq_nonneg _) (le_add_of_nonneg_right zero_le_one) hKsl0 hK1_le (Nat.cast_nonneg _) hD1_le
              exact (mul_le_mul_of_nonneg_left hMm (Nat.cast_nonneg d)).trans ((le_of_eq (lo_m11 _ _ _ _ _)).trans (mul_le_mul_of_nonneg_right (mul_le_mul hP h1_sq zero_le_one hPlo0) hSsav0))
            have hM2 : scaleRej * (d : ℝ) * (D : ℝ) * (C_b1_late * ε_win) * S_sav ≤ P_lo * (C_S + 1) ^ 2 * S_sav := by
              have hP2 : wtMax * (d : ℝ) ≤ P_lo :=
                (hMonLePlo wtMax (d : ℝ) 1 1 hWt0 le_rfl (Nat.cast_nonneg _) hD_le zero_le_one hK_cu1 zero_le_one hDir_sq1).trans_eq' (by simp only [mul_one])
              have hA1 := (le_of_eq (lo_m12 _ _ _ _ _)).trans (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hScaleLeWt (Nat.cast_nonneg d)) hDBb1 hDBb10 (mul_nonneg hWt0 (Nat.cast_nonneg _))) hSsav0)
              exact le_trans hA1 (mul_le_mul_of_nonneg_right (mul_le_mul hP2 hCS_sq hCS0 hPlo0) hSsav0)
            exact (mul_le_mul_of_nonneg_left (add_le_add hM1 hM2) zero_le_two).trans_eq (by
              have hF : ∀ x : ℝ, 2 * (x + x) = 4 * x := fun x => by ring
              exact (hF (P_lo * (C_S + 1) ^ 2 * S_sav)).trans (by simp only [mul_assoc]))
          have hT5 : scaleRej * (d : ℝ) ^ 2 * S_sav ≤ P_lo * (C_S + 1) ^ 2 * S_sav := by
            have hP2 : wtMax * (d : ℝ) ^ 2 ≤ P_lo :=
              (hMonLePlo wtMax ((d : ℝ) ^ 2) 1 1 hWt0 le_rfl (sq_nonneg _) (le_add_of_nonneg_right zero_le_one) zero_le_one hK_cu1 zero_le_one hDir_sq1).trans_eq' (by simp only [mul_one])
            exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScaleLeWt (sq_nonneg (d : ℝ))) hSsav0)
              ((le_of_eq (by rw [mul_one])).trans (mul_le_mul_of_nonneg_right (mul_le_mul hP2 h1_sq zero_le_one hPlo0) hSsav0))
          refine (add_le_add (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4) hT5).trans ?_
          exact lo_eq9_le10 P_lo ((C_S + 1) ^ 2) S_sav (mul_nonneg (mul_nonneg hPlo0 (sq_nonneg (C_S + 1))) hSsav0)) le_rfl (mul_nonneg (mul_nonneg (by norm_num) hPlo0) (sq_nonneg _)) h50PloCSCe0 (hPloCS_ge 10 (by norm_num) (by norm_num))
      · change (∑ a ∈ (I_4.image (Sum.inr ∘ Sum.inl)).filter (fun a => A ⊆ edge_loss 4 a), wt_loss 4 a * ∏ i ∈ edge_loss 4 a \ A, pLo i) ≤ E'_lo (4 : Fin 8).succ
        refine le_trans (hPullSumLe (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_4 1 ed_single (edge_loss 4) (wt_loss 4) (fun _ => rfl) (fun y hy => by dsimp [wt_loss, baseF]; rw [mul_one]; exact (hBgWt _ (hBaseFMem 4 _ (Finset.mem_image_of_mem _ hy))).2) A ?_) (hLift _ le_rfl)
        refine hFinNE _ 0 ((d : ℝ) * K_sl + C_S) (le_trans (hL4.2 A hANE) (by
          rw [zero_mul, zero_add]
          have hB1 : max ((2 * (r_tgt.pathLen : ℝ) + 1) * S_sav) S_sav ≤ K_sl * S_sav := max_le (mul_le_mul_of_nonneg_right hPathLeR hSsav0) (le_mul_of_one_le_left hSsav0 hKsl1)
          have hB2 : (2 * (r_tgt.pathLen : ℝ) + 1) * (2 * C_pt * ε_win) ≤ C_S :=
            (le_of_eq (by ring)).trans (le_trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hPathLeR (mul_nonneg zero_le_two hCpt0)) hCS_pt) hEps0) (mul_le_of_le_one_right hCS0 hEpsLe1))
          have hM1 := mul_le_mul_of_nonneg_left hB1 (Nat.cast_nonneg d); simp only [← mul_assoc] at hM1
          have hM2 := mul_le_mul_of_nonneg_right hB2 hSsav0
          exact lo_add_dist hM1 hM2)) le_rfl hDKS0 h50PloCSCe0 hDKS_le
      · change (∑ a ∈ (I_5.image (Sum.inr ∘ Sum.inl)).filter (fun a => A ⊆ edge_loss 5 a), wt_loss 5 a * ∏ i ∈ edge_loss 5 a \ A, pLo i) ≤ E'_lo (5 : Fin 8).succ
        refine le_trans (hPullSumLe (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_5 1 ed_single (edge_loss 5) (wt_loss 5) (fun _ => rfl) (fun y hy => by dsimp [wt_loss, baseF]; rw [mul_one]; exact (hBgWt _ (hBaseFMem 5 _ (Finset.mem_image_of_mem _ hy))).2) A ?_) (hLift _ le_rfl)
        refine hFinNE _ 0 ((d : ℝ) * K_sl + C_S) (le_trans (hL5.2 A hANE) (by
          rw [zero_mul, zero_add]
          have hB1 : max ((2 * (r_tgt.pathLen : ℝ) + 1) * S_sav) S_sav ≤ K_sl * S_sav := max_le (mul_le_mul_of_nonneg_right hPathLeR hSsav0) (le_mul_of_one_le_left hSsav0 hKsl1)
          have hB2 : (2 * (r_tgt.pathLen : ℝ) + 1) * ((K_ref : ℝ) * C_gb * (2 * C_pt) * ε_win) ≤ C_S :=
            (le_of_eq (by ring)).trans (le_trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hPathLeR hTermGb0) hCS_gb) hEps0) (mul_le_of_le_one_right hCS0 hEpsLe1))
          have hM1 := mul_le_mul_of_nonneg_left hB1 (Nat.cast_nonneg d); simp only [← mul_assoc] at hM1
          have hM2 := mul_le_mul_of_nonneg_right hB2 hSsav0
          exact lo_add_dist hM1 hM2)) le_rfl hDKS0 h50PloCSCe0 hDKS_le
      · change (∑ a ∈ (I_6.image (Sum.inr ∘ Sum.inr)).filter (fun a => A ⊆ edge_loss 6 a), wt_loss 6 a * ∏ i ∈ edge_loss 6 a \ A, pLo i) ≤ E'_lo (6 : Fin 8).succ
        refine le_trans (hPullSumLe (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) I_6 1 ed_dbl (edge_loss 6) (wt_loss 6) (fun _ => rfl) (fun y hy => by dsimp [wt_loss, baseF]; rw [mul_one]; exact (hBgWt _ (hBaseFMem 6 _ (Finset.mem_image_of_mem _ hy))).2) A ?_) (hLift _ le_rfl)
        refine hFinNE _ (2 * (d : ℝ) * C_S * C_e0) (35 * P_lo * (C_S + 1) ^ 2) (le_trans (hL6.2 A hANE) (by
          have hRB2PosR : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2Pos
          have hBp : max (((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) * S_sav + (m_l1 : ℝ) * (S_sav / (RB2 : ℝ) + S_sav / (RB2 : ℝ))) S_sav ≤ 2 * K_sl * S_sav := max_le
            (by have h1 := mul_le_mul_of_nonneg_left (add_le_add hSavDivRB2 hSavDivRB2) (Nat.cast_nonneg m_l1)
                have h2 := mul_le_mul_of_nonneg_right (show ((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + 2 * (m_l1 : ℝ) ≤ 2 * K_sl by linarith only [hKptLe, hMl1LeKsl]) hSsav0
                linarith only [h1, h2, show ((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) * S_sav + (m_l1 : ℝ) * (S_sav + S_sav) = (((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + 2 * (m_l1 : ℝ)) * S_sav by ring])
            (le_mul_of_one_le_left hSsav0 (by linarith only [hKsl1]))
          have hB1s : max ((((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line *
                (2 * C_pt * (m₁ : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * (C_e0 * V_tgt) +
                4 * (RB2 : ℝ) * (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) *
                  (((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) * (S_sav / (RB2 : ℝ)) +
                    (m_l1 : ℝ) * (S_sav / (RB2 : ℝ) + S_sav / (RB2 : ℝ))))
              (((((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line *
                (2 * C_pt * (m₁ : ℝ) / (n : ℝ))) * S_sav) ≤ C_S * C_e0 * (ε_win * V_tgt) + 8 * K_sl * C_S * S_sav := max_le (by
            have hA1 : 2 * C_pt * (m₁ : ℝ) / ((n : ℝ) * (RB2 : ℝ)) ≤ 2 * C_pt * (m₁ : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two hCpt0) (Nat.cast_nonneg _)) hnPos (le_mul_of_one_le_right hnPos.le hRB2Ge1)
            have hP1 : _ ≤ C_S * C_e0 * (ε_win * V_tgt) :=
              (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left hA1 (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hCline0)) hD34_Sone) (mul_nonneg hCe0_0 hVtgt0)).trans_eq (mul_mul_mul_comm C_S ε_win C_e0 V_tgt)
            have hP2 : 4 * (RB2 : ℝ) * (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) *
                (((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) * (S_sav / (RB2 : ℝ)) +
                  (m_l1 : ℝ) * (S_sav / (RB2 : ℝ) + S_sav / (RB2 : ℝ))) ≤ 8 * K_sl * C_S * S_sav := by
              have hCanc : 4 * (RB2 : ℝ) * (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) *
                  (((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) * (S_sav / (RB2 : ℝ)) + (m_l1 : ℝ) * (S_sav / (RB2 : ℝ) + S_sav / (RB2 : ℝ))) =
                  4 * ((K_ref : ℝ) * C_line * (2 * C_pt)) * ((m₁ : ℝ) / (n : ℝ)) * (((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + 2 * (m_l1 : ℝ)) * S_sav := by
                have hIn : ∀ a b x : ℝ, a * x + b * (x + x) = (a + 2 * b) * x := fun a b x => by ring
                rw [hIn, mul_div_assoc (2 * C_pt) (m₁ : ℝ) (n : ℝ)]
                calc 4 * (RB2 : ℝ) * (K_ref : ℝ) * C_line * (2 * C_pt * ((m₁ : ℝ) / (n : ℝ))) *
                      ((((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + 2 * (m_l1 : ℝ)) * (S_sav / (RB2 : ℝ)))
                    = 4 * ((K_ref : ℝ) * C_line * (2 * C_pt)) * ((m₁ : ℝ) / (n : ℝ)) *
                      (((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + 2 * (m_l1 : ℝ)) *
                      ((RB2 : ℝ) * (S_sav / (RB2 : ℝ))) := lo_m13 _ _ _ _ _ _ _ _
                  _ = _ := by rw [mul_div_cancel₀ S_sav hRB2PosR.ne']
              rw [hCanc]
              have h1 : 4 * ((K_ref : ℝ) * C_line * (2 * C_pt)) * ((m₁ : ℝ) / (n : ℝ)) ≤ 4 * C_S := by
                have h40 : (0 : ℝ) ≤ 4 * ((K_ref : ℝ) * C_line * (2 * C_pt)) := mul_nonneg (by norm_num) hTermLn0
                exact le_trans (mul_le_of_le_one_right h40 (le_trans hm₁DivEps hEpsLe1)) (by linarith only [hCS_line_alone])
              exact (mul_le_mul_of_nonneg_right (mul_le_mul h1 (show ((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + 2 * (m_l1 : ℝ) ≤ 2 * K_sl by linarith only [hKptLe, hMl1LeKsl]) (add_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two (Nat.cast_nonneg _))) (mul_nonneg (by norm_num) hCS0)) hSsav0).trans_eq (by
                have hF : ∀ c k s : ℝ, 4 * c * (2 * k) * s = 8 * k * c * s := fun c k s => by ring
                exact hF _ _ _)
            exact add_le_add hP1 hP2)
            (by have h1 := mul_le_mul_of_nonneg_right (le_trans hD34_Sone (mul_le_of_le_one_right hCS0 hEpsLe1)) hSsav0
                have h2 := (le_mul_of_one_le_left (mul_nonneg hCS0 hSsav0) (by linarith only [hKsl1] : (1 : ℝ) ≤ 8 * K_sl)).trans_eq (lo_m15 _ _ _)
                have h3 : 0 ≤ C_S * C_e0 * (ε_win * V_tgt) := mul_nonneg (mul_nonneg hCS0 hCe0_0) (mul_nonneg hEps0 hVtgt0)
                exact le_add_of_nonneg_of_le h3 (h1.trans h2))
          have hBcs : max ((d : ℝ) * ((P_new.card : ℝ) * ((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) * S_sav +
              2 * (m_l1 : ℝ) * ((((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (S_sav / (RB2 : ℝ)) + S_sav / (RB2 : ℝ)))) ((d : ℝ) * S_sav) ≤ 5 * (d : ℝ) * K_sl ^ 2 * S_sav := max_le (by
            have h1 : (P_new.card : ℝ) * ((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) ≤ K_sl ^ 2 := by rw [sq]; exact mul_le_mul hPNewLeKsl hAllLeKsl (Nat.cast_nonneg _) hKsl0
            have h2 : 2 * (m_l1 : ℝ) * ((((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (S_sav / (RB2 : ℝ)) + S_sav / (RB2 : ℝ)) ≤ 4 * K_sl ^ 2 * S_sav := by
              have ha : (((r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (S_sav / (RB2 : ℝ)) + S_sav / (RB2 : ℝ) ≤ 2 * K_sl * S_sav := by
                have hA1 := mul_le_mul hKptLe hSavDivRB2 hSavDiv0 hKsl0
                have hA2 := le_trans hSavDivRB2 (le_mul_of_one_le_left hSsav0 hKsl1)
                exact lo_bcs_a hA1 hA2
              exact (mul_le_mul (mul_le_mul_of_nonneg_left hMl1LeKsl zero_le_two) ha (add_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hSavDiv0) hSavDiv0) (mul_nonneg zero_le_two hKsl0)).trans_eq (lo_bcs1 _ _)
            exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h1 hSsav0) h2) (Nat.cast_nonneg d)).trans_eq (lo_bcs2 _ _ _))
            (by have h5K : (1 : ℝ) ≤ 5 * K_sl ^ 2 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hKsl1)
                exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hSsav0 h5K) (Nat.cast_nonneg d)).trans_eq (lo_bcs3 _ _ _))
          have hSd1 := mul_le_mul_of_nonneg_right (le_trans hD34_Sdbl (mul_le_of_le_one_right hCS0 hEpsLe1)) hSsav0
          have hSo1 := mul_le_mul_of_nonneg_right (le_trans hD34_Sone (mul_le_of_le_one_right hCS0 hEpsLe1)) hSsav0
          have hDK2 : (d : ℝ) ^ 2 * K_sl ^ 2 ≤ P_lo :=
            (hMonLePlo 1 ((d : ℝ) ^ 2) (K_sl ^ 2) 1 zero_le_one hOneLeWt (sq_nonneg _) (le_add_of_nonneg_right zero_le_one) (sq_nonneg _) hK2_le zero_le_one hDir_sq1).trans_eq' (by simp only [one_mul, mul_one])
          have hTermSum : 2 * (d : ℝ) ^ 2 * K_sl + 16 * (d : ℝ) * K_sl * C_S + C_S + 10 * (d : ℝ) ^ 2 * K_sl ^ 2 + 2 * (d : ℝ) * C_S + (d : ℝ) ^ 2 ≤ 35 * P_lo * (C_S + 1) ^ 2 := by
            have ha : (d : ℝ) ^ 2 * K_sl ≤ P_lo * (C_S + 1) ^ 2 :=
              (le_of_eq (mul_one _).symm).trans (mul_le_mul (le_trans (mul_le_mul_of_nonneg_left hK_le_sq (sq_nonneg _)) hDK2) h1_sq zero_le_one hPlo0)
            have hb : (d : ℝ) * K_sl * C_S ≤ P_lo * (C_S + 1) ^ 2 :=
              mul_le_mul (le_trans (mul_le_mul hD_le_sq hK_le_sq hKsl0 (sq_nonneg _)) hDK2) hCS_sq hCS0 hPlo0
            have hc : C_S ≤ P_lo * (C_S + 1) ^ 2 := le_trans hCS_sq (le_mul_of_one_le_left (sq_nonneg _) hPlo1)
            have hd : (d : ℝ) ^ 2 * K_sl ^ 2 ≤ P_lo * (C_S + 1) ^ 2 := (le_of_eq (mul_one _).symm).trans (mul_le_mul hDK2 h1_sq zero_le_one hPlo0)
            have he : (d : ℝ) * C_S ≤ P_lo * (C_S + 1) ^ 2 := mul_le_mul hDLePlo hCS_sq hCS0 hPlo0
            have hf : (d : ℝ) ^ 2 ≤ P_lo * (C_S + 1) ^ 2 :=
              (le_of_eq (mul_one _).symm).trans (mul_le_mul (le_trans (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hKsl1)) hDK2) h1_sq zero_le_one hPlo0)
            exact lo_termsum_35 ha hb hc hd he hf (mul_nonneg hPlo0 (sq_nonneg (C_S + 1)))
          have hM1 : _ ≤ 2 * (d : ℝ) ^ 2 * K_sl * S_sav := (mul_le_mul_of_nonneg_left hBp (sq_nonneg (d : ℝ))).trans_eq (lo_m14 _ _ _)
          have hM2 : _ ≤ (2 * (d : ℝ) * C_S * C_e0) * (ε_win * V_tgt) + 16 * (d : ℝ) * K_sl * C_S * S_sav :=
            (mul_le_mul_of_nonneg_left hB1s (mul_nonneg zero_le_two (Nat.cast_nonneg d))).trans_eq (lo_f2 _ _ _ _ _ _)
          have hA := mul_le_mul_of_nonneg_left hBcs (Nat.cast_nonneg d)
          have hB := lo_mul_assoc_le hSo1 (Nat.cast_nonneg d)
          have hM34 := (mul_le_mul_of_nonneg_left (add_le_add hA hB) zero_le_two).trans_eq (lo_f3 _ _ _ _)
          have hSum5 := add_le_add (add_le_add (add_le_add (add_le_add hM1 hM2) hSd1) hM34) (le_refl ((d : ℝ) ^ 2 * S_sav))
          exact hSum5.trans ((le_of_eq (lo_re6 _ _ _ _ _ _ _ _)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hTermSum hSsav0))))) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hCS0) hCe0_0) (mul_nonneg (mul_nonneg (by norm_num) hPlo0) (sq_nonneg _))
          (by have h1 : (d : ℝ) * C_S ≤ P_lo * (C_S + 1) ^ 2 := mul_le_mul hDLePlo hCS_sq hCS0 hPlo0
              exact mul_le_mul_of_nonneg_right (lo_2_le_50 h1 (mul_nonneg hPlo0 (sq_nonneg (C_S + 1)))) hCe0_0)
          (hPloCS_ge 35 (by norm_num) (by norm_num))
      · change (∑ a ∈ (I_7.image (Sum.inr ∘ Sum.inl)).filter (fun a => A ⊆ edge_loss 7 a), wt_loss 7 a * ∏ i ∈ edge_loss 7 a \ A, pLo i) ≤ E'_lo (7 : Fin 8).succ
        refine le_trans (hPullSumLe (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_7 1 ed_single (edge_loss 7) (wt_loss 7) (fun _ => rfl) (fun y hy => by dsimp [wt_loss, baseF]; rw [mul_one]; exact (hBgWt _ (hBaseFMem 7 _ (Finset.mem_image_of_mem _ hy))).2) A ?_) (hLift _ le_rfl)
        refine hFinNE _ 0 ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) (le_trans (hL7.2 A hANE) (by
          rw [one_mul, zero_mul, zero_add]
          have hB1 : max ((L_fam7.card : ℝ) * S_sav) S_sav ≤ (K_sl * (D : ℝ)) * S_sav := max_le (mul_le_mul_of_nonneg_right hLFam7Card hSsav0) (le_mul_of_one_le_left hSsav0 hKD_ge1)
          have hB2 : (L_fam7.card : ℝ) * (C_b1_late * ε_win) ≤ C_S :=
            (le_of_eq (mul_assoc _ _ _).symm).trans (le_trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hLFam7Card hCb10) hCS_b1) hEps0) (mul_le_of_le_one_right hCS0 hEpsLe1))
          have hM1 := mul_le_mul_of_nonneg_left hB1 (Nat.cast_nonneg d); simp only [← mul_assoc] at hM1
          have hM2 := mul_le_mul_of_nonneg_right (add_le_add hB2 (le_refl (d : ℝ))) hSsav0
          exact lo_j7_add hM1 hM2)) le_rfl (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKsl0) (Nat.cast_nonneg _)) hCS0) (Nat.cast_nonneg _)) h50PloCSCe0
          (by have hP1 : (d : ℝ) * K_sl * (D : ℝ) ≤ P_lo :=
                (hMonLePlo 1 (d : ℝ) K_sl (D : ℝ) zero_le_one hOneLeWt (Nat.cast_nonneg _) hD_le hKsl0 hK1_le (Nat.cast_nonneg _) hD1_le).trans_eq' (by simp only [one_mul])
              have h1 : (d : ℝ) * K_sl * (D : ℝ) ≤ P_lo * (C_S + 1) ^ 2 := (le_of_eq (mul_one _).symm).trans (mul_le_mul hP1 h1_sq zero_le_one hPlo0)
              have h2 : C_S ≤ P_lo * (C_S + 1) ^ 2 := le_trans hCS_sq (le_mul_of_one_le_left (sq_nonneg _) hPlo1)
              have h3 : (d : ℝ) ≤ P_lo * (C_S + 1) ^ 2 := (le_of_eq (mul_one _).symm).trans (mul_le_mul hDLePlo h1_sq zero_le_one hPlo0)
              exact lo_sum3_50 h1 h2 h3 (mul_nonneg hPlo0 (sq_nonneg (C_S + 1))))
    -- **EXACT DETERMINISTIC WEIGHTED LOWER SANDWICH (`hSandLo`)** via `seqGridSample_lower_microscopic_sandwich` + `hComp.2.2.2.2`!
    have hSandLo : ∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
        0 < μ_grid.prob s →
        k ≤ prefixStop rStop (gluePrefixSuffix (stkResDevWinK0 rk) pref₀ (fun i => (s.ω_seq i).st)) →
        ¬ stkResRetired r_ref k (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
        ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
        hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) -
          (∑ j : Fin 8, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) ≤
          ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st, wt f := by
      intro s hPosS hStop hNotRetEnd hNotFailS
      rcases hEnvS s hPosS hStop with ⟨hGoodS, hVE_s, hTE_s⟩
      have hInvEnd := seqGridSample_disjoint_and_fullBand1Invariant hmLe hn hPosS hGoodS hNotFailS hDisj0 hInv1_0 m₁ le_rfl
      let stEnd := (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st
      have hNotRetTgtEnd : ¬ stkResRetired r_tgt k stEnd := hRel.not_retired hNotRetEnd
      have hRootNotEnd : r_tgt.root ∉ stEnd.placed := fun hR => hNotRetTgtEnd (Or.inl hR)
      let otherBand1Lines := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (pt : Fin n × Fin n) =>
        (otherLines f pt).image fun l => seqGridCandWit spec st₀ m₁ l {pt}
      let colOld := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (_ : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
        ∃ w₁ ∈ seqGridActiveOpen spec st₀ A_win, extraPred_5 f w₁ ∧ seqGridWitHi s (Sum.inl w₁) = true
      let colNew := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
        ∃ pr ∈ extraPairs_6 f w, seqGridWitHi s pr.1 = true ∧ seqGridWitHi s pr.2 = true
      let colEvent := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
        colOld f w ∨ colNew f w
      let preClosedEvent := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
        ∃ u ∈ extraWits_7 f w, seqGridWitHi s u = true
      let colInd : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → (Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → ℝ :=
        fun f w => @ite ℝ (colEvent f w) (Classical.propDecidable _) 1 0
      let preInd : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → (Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → ℝ :=
        fun f w => @ite ℝ (preClosedEvent f w) (Classical.propDecidable _) 1 0
      have hMicro := seqGridSample_lower_microscopic_sandwich hmLe hn hPosS hGoodS hNotFailS hVE_s hTE_s
        hDisj0 Base_good wt (fun f hf => (hBgWt f hf).1) openPts placedNewPts
        (fun f hf z hz => by rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩; exact (hBgGeo f hf).2.1 i hi)
        reqLine1 excl1 reqLine0 excl0
        (fun f _ e => by
          by_cases hkZ : k₀ = 0
          · have h0 : st₀ = initFullState n (PaperBand1LineIdx n p.R0) := hInit0 hkZ; rw [h0]; rfl
          · exact Fin.elim0 (hS1Pos hkZ ▸ e))
        (fun f hf e₀ => by
          by_cases hkZ : k₀ = 0
          · have h0 : st₀ = initFullState n (PaperBand1LineIdx n p.R0) := hInit0 hkZ; rw [h0]; rfl
          · have hSig := hBgK0 hkZ f hf (s0Slot e₀) (hS0Mem e₀).1
            have hF : siteStateSig st₀ (f (s0Slot e₀)) (s0Dir e₀) = false := by rw [hSig]; exact (hS0Mem e₀).2
            have hNot2 : st₀.lineState (reqLine0 f e₀) ≠ 2 := fun h2 =>
              Finset.disjoint_left.mp (hInv1_0.1 _ h2) ((hBgGeo f hf).2.1 _ (hS0Mem e₀).1) (mem_latticeLinePts_band1LineOfPtDir _ _)
            have hNe1 : (st₀.lineState (reqLine0 f e₀)).1 ≠ 1 := by unfold siteStateSig at hF; simp only [decide_eq_false_iff_not] at hF; exact fun h => hF (Fin.ext h)
            have hLt3 := (st₀.lineState (reqLine0 f e₀)).2
            have hNe2 : (st₀.lineState (reqLine0 f e₀)).1 ≠ 2 := fun h => hNot2 (Fin.ext h)
            exact Fin.ext (by omega))
        (fun f _ e u hu => by rw [Finset.mem_singleton.mp hu]; exact Finset.mem_image_of_mem _ (hS1Mem e).1)
        (fun f _ e₀ u hu => by rw [Finset.mem_singleton.mp hu]; exact Finset.mem_image_of_mem _ (hS0Mem e₀).1)
        (fun f hf z hz l hzl => by
          rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
          have hlEq : l = band1LineOfPtDir l.dirIdx (f i) := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l (f i)).mp hzl
          cases hSig : r_tgt.template.sig i l.dirIdx
          · right; left
            have hMem0 : (⟨i, l.dirIdx⟩ : Σ _ : Fin (2 * r_tgt.pathLen + 1), PaperBand1DirIdx p.R0) ∈ S0_tgt :=
              Finset.mem_sigma.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSig⟩⟩
            refine ⟨eS0.symm ⟨⟨i, l.dirIdx⟩, hMem0⟩, ?_⟩
            dsimp only [reqLine0, s0Slot, s0Dir]; rw [Equiv.apply_symm_apply]; exact hlEq.symm
          · by_cases hkZ : k₀ = 0
            · left; rcases hS1Zero hkZ i hi l.dirIdx hSig with ⟨e, h1, h2⟩
              exact ⟨e, by dsimp only [reqLine1]; rw [h1, h2, ← hlEq]⟩
            · right; right
              have hS := hBgK0 hkZ f hf i hi
              have hT : siteStateSig st₀ (f i) l.dirIdx = true := by rw [hS]; exact hSig
              unfold siteStateSig at hT; simp only [decide_eq_true_eq] at hT
              rw [hlEq]; exact hT)
        otherBand1Lines
        (fun f _ pt l hptL hL0 hNe1 hNe0 => Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨l.dirIdx, Finset.mem_univ _, ((mem_latticeLinePts_iff_eq_band1LineOfPtDir l pt).mp hptL).symm⟩, hL0, hNe1, hNe0⟩, rfl⟩)
        colEvent
        (fun f _ w _ x hx hC => by
          rcases hC with ⟨u, huPl, w₁, hw1Hi, hw1End, hw1NO, huNeX, hw1NeX, hCol⟩ | ⟨w₁, hw1Hi, w₂, hw2Hi, hw1End, hw2End, _, _, hw12Ne, hw1NeX, hw2NeX, hCol⟩
          · left
            have hkNZ : k₀ ≠ 0 := fun hkZ => by have h0 : st₀ = initFullState n (PaperBand1LineIdx n p.R0) := hInit0 hkZ; rw [h0] at huPl; exact Finset.notMem_empty u huPl
            have hm0 : m_l1 = 0 := hS1Pos hkNZ
            have hw1PtHi : seqGridPtHi s w₁ = true := (mem_seqGridPlacedHi_iff_ptHi s w₁).mp hw1Hi
            have hw1AO : w₁ ∈ seqGridActiveOpen spec st₀ A_win := by
              by_contra hNA; rw [seqGridPtHi_eq_false_of_notMem_activeOpen s hNA] at hw1PtHi; cases hw1PtHi
            have hw1Open : w₁ ∈ st₀.openSet := by
              rcases (mem_seqGridActiveOpen_iff spec st₀ A_win w₁).mp hw1AO with ⟨_, hC⟩; exact (Finset.mem_inter.mp hC).1
            have huNeW1 : u ≠ w₁ := fun h => Finset.disjoint_left.mp hDisj0 hw1Open (h ▸ huPl)
            have hw1NeRoot : w₁ ≠ r_tgt.root := fun h => hRootNotEnd (h ▸ hw1End)
            have hxSlot : ∃ i ∈ r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen)), f i = x := by
              rcases Finset.mem_union.mp hx with hOp | hMu
              · rcases Finset.mem_image.mp hOp with ⟨i, hi, rfl⟩; exact ⟨i, Finset.mem_union_left _ hi, rfl⟩
              · rcases Finset.mem_union.mp hMu with hPl | hRw
                · rcases Finset.mem_image.mp hPl with ⟨j, hj, rfl⟩; exact ⟨midSlot j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj), rfl⟩
                · unfold realWitPts at hRw; rcases Finset.mem_biUnion.mp hRw with ⟨e, _, _⟩; exact Fin.elim0 (hm0 ▸ e)
            rcases hxSlot with ⟨i, hi, rfl⟩
            exact ⟨w₁, hw1AO, ⟨hkNZ, hw1AO, hw1NO, hw1NeRoot, i, hi, hw1NeX, u, huPl, huNeX, huNeW1, hCol⟩, hw1PtHi⟩
          · right
            have hw1PtHi : seqGridPtHi s w₁ = true := (mem_seqGridPlacedHi_iff_ptHi s w₁).mp hw1Hi
            have hw2PtHi : seqGridPtHi s w₂ = true := (mem_seqGridPlacedHi_iff_ptHi s w₂).mp hw2Hi
            have hw1AO : w₁ ∈ seqGridActiveOpen spec st₀ A_win := by
              by_contra hNA; rw [seqGridPtHi_eq_false_of_notMem_activeOpen s hNA] at hw1PtHi; cases hw1PtHi
            have hw2AO : w₂ ∈ seqGridActiveOpen spec st₀ A_win := by
              by_contra hNA; rw [seqGridPtHi_eq_false_of_notMem_activeOpen s hNA] at hw2PtHi; cases hw2PtHi
            have hw1U : w₁ ∈ U_ext := Finset.mem_sdiff.mpr ⟨hw1AO, Finset.notMem_singleton.mpr fun h => hRootNotEnd (h ▸ hw1End)⟩
            have hw2U : w₂ ∈ U_ext := Finset.mem_sdiff.mpr ⟨hw2AO, Finset.notMem_singleton.mpr fun h => hRootNotEnd (h ▸ hw2End)⟩
            refine ⟨(Sum.inl w₁, Sum.inl w₂), Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr ⟨w₁, hw1U,
              Finset.mem_image.mpr ⟨w₂, Finset.mem_filter.mpr ⟨hw2U, hw12Ne, hw1NeX, hw2NeX, hCol, trivial⟩, rfl⟩⟩⟩, hw1PtHi, hw2PtHi⟩)
        preClosedEvent
        (fun f _ w _ ⟨x, hx, l, hxl, hl1, a, haNe, hWa⟩ => by
          have hkNZ : k₀ ≠ 0 := fun hkZ => by have h0 : st₀ = initFullState n (PaperBand1LineIdx n p.R0) := hInit0 hkZ; rw [h0] at hl1; cases hl1
          have hm0 : m_l1 = 0 := hS1Pos hkNZ
          have hxSlot : ∃ i ∈ r_tgt.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r_tgt.pathLen)), f i = x := by
            rcases Finset.mem_union.mp hx with hOp | hMu
            · rcases Finset.mem_image.mp hOp with ⟨i, hi, rfl⟩; exact ⟨i, Finset.mem_union_left _ hi, rfl⟩
            · rcases Finset.mem_union.mp hMu with hPl | hRw
              · rcases Finset.mem_image.mp hPl with ⟨j, hj, rfl⟩; exact ⟨midSlot j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj), rfl⟩
              · unfold realWitPts at hRw; rcases Finset.mem_biUnion.mp hRw with ⟨e, _, _⟩; exact Fin.elim0 (hm0 ▸ e)
          rcases hxSlot with ⟨i, hi, rfl⟩
          have hlEq : l = band1LineOfPtDir l.dirIdx (f i) := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l (f i)).mp hxl
          rcases mem_seqGridCandWit_of_lineWitnessHi hWa (fun z hz hMem => haNe (hz.trans (congrArg Sum.inl (Finset.mem_singleton.mp hMem)))) with ⟨hMemC, hHi⟩
          refine ⟨seqGridToWit l a, ?_, hHi⟩
          dsimp only [extraWits_7]; rw [if_neg hkNZ]
          exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨l.dirIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlEq ▸ hl1⟩, hlEq ▸ hMemC⟩⟩)
        (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt stEnd, wt f)
        (by
          unfold stkResValidSet; rw [Finset.sum_filter]
          calc ∑ f ∈ Base_good.filter _, wt f
              ≤ ∑ f ∈ Base_good.filter _, if IsStkStateValidRes r_tgt.template stEnd f then wt f else 0 := Finset.sum_le_sum fun f hf => by
                rcases Finset.mem_filter.mp hf with ⟨hfB, hOpEnd, hPlEnd, hL1End, hL0End⟩
                have hVal : IsStkStateValidRes r_tgt.template stEnd f :=
                  (isStkStateValidRes_iff_microscopic hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 r_tgt.template stEnd hInvEnd.2.1 f).mpr
                    ⟨hOpEnd, fun u hu => by
                      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
                      rw [hPlEq] at hi; rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
                      rcases Finset.mem_union.mp hj with hjO | hjN
                      · have hA0 := (Finset.mem_filter.mp (hBgSub hfB)).2.1 (midSlot j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], fun _ h => absurd h (Finset.notMem_empty _)⟩)
                        dsimp only [IsSlotActiveAt] at hA0; rw [if_pos ⟨j, hjO, rfl⟩] at hA0
                        exact hInvEnd.2.2.1 hA0
                      · exact hPlEnd _ (Finset.mem_image_of_mem _ hjN),
                    fun i hi d_i hSigT => by
                      by_cases hkZ : k₀ = 0
                      · rcases hS1Zero hkZ i hi d_i hSigT with ⟨e, h1, h2⟩
                        have := hL1End e; dsimp only [reqLine1] at this; rwa [h1, h2] at this
                      · have hS0 := hBgK0 hkZ f hfB i hi
                        have hT : siteStateSig st₀ (f i) d_i = true := by rw [hS0]; exact hSigT
                        unfold siteStateSig at hT; simp only [decide_eq_true_eq] at hT
                        have hMono := hInvEnd.2.2.2 (band1LineOfPtDir d_i (f i))
                        have hNot2 : stEnd.lineState (band1LineOfPtDir d_i (f i)) ≠ 2 := fun h2 =>
                          Finset.disjoint_left.mp (hInvEnd.2.1.1 _ h2) (hOpEnd _ (Finset.mem_image_of_mem _ hi)) (mem_latticeLinePts_band1LineOfPtDir _ _)
                        have hLt3 := (stEnd.lineState (band1LineOfPtDir d_i (f i))).2
                        have hNe2 : (stEnd.lineState (band1LineOfPtDir d_i (f i))).1 ≠ 2 := fun h => hNot2 (Fin.ext h)
                        rw [hT] at hMono; exact le_antisymm (Nat.lt_succ_iff.mp (lt_of_le_of_ne (Nat.lt_succ_iff.mp hLt3) hNe2)) hMono,
                    fun i hi d_i hSigF => by
                      have hMem0 : (⟨i, d_i⟩ : Σ _ : Fin (2 * r_tgt.pathLen + 1), PaperBand1DirIdx p.R0) ∈ S0_tgt :=
                        Finset.mem_sigma.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSigF⟩⟩
                      have := hL0End (eS0.symm ⟨⟨i, d_i⟩, hMem0⟩)
                      dsimp only [reqLine0, s0Slot, s0Dir] at this; rwa [Equiv.apply_symm_apply] at this⟩
                rw [if_pos hVal]
            _ ≤ ∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt, if IsStkStateValidRes r_tgt.template stEnd f then wt f else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun f hf => (Finset.mem_filter.mp (hBgSub (Finset.mem_filter.mp hf).1)).1)
                  fun f hf _ => by split_ifs; exact (hWtB f hf).1; exact le_rfl)
      rcases hCompEval s with ⟨hBaseEq, hLossEq⟩
      have hPullEval : ∀ {β : Type} [DecidableEq β] (emb : β → StkLoLossIdx n p.R0 r_tgt.pathLen m₁ m_l1)
          (hInj : Function.Injective emb) (I : Finset β) (wY : β → ℝ)
          (ed : β → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))) (j : Fin 8),
          I_loss j = I.image emb → (∀ y ∈ I, wt_loss j (emb y) = wY y) → (∀ y, edge_loss j (emb y) = ed y) →
          (∑ y ∈ I, wY y * ∏ i ∈ ed y, bitReal (seqGridPiLoFin s i)) = hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s) :=
        fun emb hInj I wY ed j hI hW hE => by
          rw [← hLossEq j]
          refine ((Finset.sum_congr rfl fun y hy => by rw [hW y hy, hE y]).trans
            (Finset.sum_image (g := emb) (fun _ _ _ _ h => hInj h)).symm).trans (Finset.sum_congr hI.symm fun _ _ => rfl)
      have hB0Eq : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), wt f *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e))))) =
          hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) := hBaseEq
      have hB_D1 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), wt f *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ pt ∈ openPts f ∪ mustPts f w, bitReal (seqGridThinHi s pt))) ≤
          hypergraphPoly (H_lo (0 : Fin 8).succ) (w_lo (0 : Fin 8).succ) (seqGridPiLoFin s) := by
        rw [lossD1_eq_compiled_sum hDisjCells s Base_good wt placedNewPts openPts reqLine1 excl1]
        exact le_of_eq (hPullEval Sum.inl Sum.inl_injective I_0 (fun y => wt y.1.1) ed_0 0 rfl (fun _ _ => rfl) (fun _ => rfl))
      have hB_D21 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), wt f *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ e : Fin m_l1, ∑ w' ∈ (candWit1 f e).erase (w e), bitReal (seqGridWitHi s w'))) ≤
          hypergraphPoly (H_lo (1 : Fin 8).succ) (w_lo (1 : Fin 8).succ) (seqGridPiLoFin s) := by
        have hStep1 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), wt f *
            ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
            (∑ e : Fin m_l1, ∑ w' ∈ (candWit1 f e).erase (w e), bitReal (seqGridWitHi s w'))) ≤ ∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), ((m_l1 : ℝ) * wt f) *
            ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
            (∑ u ∈ extraWits_1 f w, bitReal (seqGridWitHi s u)) := Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun w _ => by
          have hIn : (∑ e : Fin m_l1, ∑ w' ∈ (candWit1 f e).erase (w e), bitReal (seqGridWitHi s w')) ≤
              (m_l1 : ℝ) * ∑ u ∈ extraWits_1 f w, bitReal (seqGridWitHi s u) := by
            calc _ ≤ ∑ _e : Fin m_l1, ∑ u ∈ extraWits_1 f w, bitReal (seqGridWitHi s u) := Finset.sum_le_sum fun e _ =>
                  Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hu⟩) fun _ _ _ => bitReal_nonneg _
              _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hP0 : 0 ≤ wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) :=
            mul_nonneg (hBgWt f hf).1 (mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _) (Finset.prod_nonneg fun _ _ => bitReal_nonneg _))
          have hM := mul_le_mul_of_nonneg_left hIn hP0; linarith only [hM]
        refine le_trans hStep1 (le_trans (loss_singleWit_le_compiled_sum hDisjCells s Base_good (fun f => (m_l1 : ℝ) * wt f)
          (fun f hf => mul_nonneg (Nat.cast_nonneg _) (hBgWt f hf).1) placedNewPts reqLine1 excl1 extraWits_1) ?_)
        exact le_of_eq (hPullEval (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_1 (fun y => (m_l1 : ℝ) * wt y.1.1) ed_single 1 rfl (fun _ _ => rfl) (fun _ => rfl))
      have hB_D20 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), wt f *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ e₀ : Fin m_l0, ∑ w' ∈ candWit0 f e₀, bitReal (seqGridWitHi s w'))) ≤
          hypergraphPoly (H_lo (2 : Fin 8).succ) (w_lo (2 : Fin 8).succ) (seqGridPiLoFin s) := by
        have hStep1 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), wt f *
            ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
            (∑ e₀ : Fin m_l0, ∑ w' ∈ candWit0 f e₀, bitReal (seqGridWitHi s w'))) ≤ ∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), ((m_l0 : ℝ) * wt f) *
            ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
            (∑ u ∈ extraWits_2 f w, bitReal (seqGridWitHi s u)) := Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun w _ => by
          have hIn : (∑ e₀ : Fin m_l0, ∑ w' ∈ candWit0 f e₀, bitReal (seqGridWitHi s w')) ≤
              (m_l0 : ℝ) * ∑ u ∈ extraWits_2 f w, bitReal (seqGridWitHi s u) := by
            calc _ ≤ ∑ _e₀ : Fin m_l0, ∑ u ∈ extraWits_2 f w, bitReal (seqGridWitHi s u) := Finset.sum_le_sum fun e₀ _ =>
                  Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => Finset.mem_biUnion.mpr ⟨e₀, Finset.mem_univ _, hu⟩) fun _ _ _ => bitReal_nonneg _
              _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hP0 : 0 ≤ wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) :=
            mul_nonneg (hBgWt f hf).1 (mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _) (Finset.prod_nonneg fun _ _ => bitReal_nonneg _))
          have hM := mul_le_mul_of_nonneg_left hIn hP0; linarith only [hM]
        refine le_trans hStep1 (le_trans (loss_singleWit_le_compiled_sum hDisjCells s Base_good (fun f => (m_l0 : ℝ) * wt f)
          (fun f hf => mul_nonneg (Nat.cast_nonneg _) (hBgWt f hf).1) placedNewPts reqLine1 excl1 extraWits_2) ?_)
        exact le_of_eq (hPullEval (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_2 (fun y => (m_l0 : ℝ) * wt y.1.1) ed_single 2 rfl (fun _ _ => rfl) (fun _ => rfl))
      have hB_D2r : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), wt f *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          ((1 / 2 : ℝ) * ∑ pt ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f pt,
            ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂))) ≤
          hypergraphPoly (H_lo (3 : Fin 8).succ) (w_lo (3 : Fin 8).succ) (seqGridPiLoFin s) := by
        have hStep1 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), wt f *
            ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
            ((1 / 2 : ℝ) * ∑ pt ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f pt,
              ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂))) ≤ ∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), wt f *
            ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
            (scaleRej * ∑ pr ∈ extraPairs_3 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) :=
          Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun w _ => by
            have hP0 : 0 ≤ wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) :=
              mul_nonneg (hBgWt f hf).1 (mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _) (Finset.prod_nonneg fun _ _ => bitReal_nonneg _))
            refine mul_le_mul_of_nonneg_left ?_ hP0
            have hMustC : ((mustPts f w).card : ℝ) ≤ K_sl := by
              have hReal : (realWitPts seqGridWitRealPt w).card ≤ m_l1 := by
                unfold realWitPts
                calc _ ≤ ∑ _e : Fin m_l1, 1 := le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun e _ => by cases seqGridWitRealPt (w e) <;> simp)
                  _ = m_l1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
              exact le_trans (Nat.cast_le.mpr (le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_image_le hReal))) (by push_cast; exact hKmpLe)
            have hPerPt : ∀ pt ∈ mustPts f w, (∑ Ω' ∈ otherBand1Lines f pt, ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂)) ≤
                (D : ℝ) * ∑ pr ∈ extraPairs_3 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) := fun pt hpt => by
              refine le_trans (Finset.sum_image_le_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _)) ?_
              have hOthC : ((otherLines f pt).card : ℝ) ≤ (D : ℝ) := by
                exact_mod_cast le_trans (Finset.card_filter_le _ _) (le_trans Finset.card_image_le (by rw [Finset.card_univ]))
              calc _ ≤ ∑ _l ∈ otherLines f pt, ∑ pr ∈ extraPairs_3 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) := Finset.sum_le_sum fun l hl => by
                    set Ω := seqGridCandWit spec st₀ m₁ l {pt}
                    have hDisjPair : Set.PairwiseDisjoint (Ω : Set _) (fun w₁ => (Ω.erase w₁).image fun w₂ => (w₁, w₂)) := fun a _ b _ hne =>
                      Finset.disjoint_left.mpr fun pr h1 h2 => by
                        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
                        exact hne (congrArg Prod.fst hEq).symm
                    have hEqBi : (∑ w₁ ∈ Ω, ∑ w₂ ∈ Ω.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂)) =
                        ∑ pr ∈ Ω.biUnion (fun w₁ => (Ω.erase w₁).image fun w₂ => (w₁, w₂)), bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) := by
                      rw [Finset.sum_biUnion hDisjPair]
                      exact Finset.sum_congr rfl fun w₁ _ =>
                        (Finset.sum_image (f := fun pr : SeqGridWit n (PaperBand1LineIdx n p.R0) m₁ × SeqGridWit n (PaperBand1LineIdx n p.R0) m₁ => bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) (g := fun w₂ => (w₁, w₂)) (fun _ _ _ _ h => congrArg Prod.snd h)).symm
                    rw [hEqBi]
                    exact Finset.sum_le_sum_of_subset_of_nonneg (fun pr hpr => Finset.mem_biUnion.mpr ⟨pt, hpt, Finset.mem_biUnion.mpr ⟨l, hl, hpr⟩⟩)
                      fun _ _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _)
                _ = ((otherLines f pt).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (D : ℝ) * _ := mul_le_mul_of_nonneg_right hOthC (Finset.sum_nonneg fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _))
            have hS : (∑ pt ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f pt, ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂)) ≤ K_sl * ((D : ℝ) * ∑ pr ∈ extraPairs_3 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) :=
              le_trans (Finset.sum_le_sum hPerPt) (by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right hMustC (mul_nonneg (Nat.cast_nonneg D) (Finset.sum_nonneg fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _))))
            exact (mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by dsimp only [scaleRej]; ring)
        refine le_trans hStep1 (le_trans (loss_doubleWit_le_compiled_sum hDisjCells s Base_good wt (fun f hf => (hBgWt f hf).1) placedNewPts reqLine1 excl1 extraPairs_3 scaleRej hScale0) ?_)
        exact le_of_eq (hPullEval (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) I_3 (fun y => scaleRej * wt y.1.1) ed_dbl 3 rfl (fun _ _ => rfl) (fun _ => rfl))
      have hB_D34 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), wt f *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          ((∑ z ∈ openPts f, bitReal (seqGridPtHi s z)) + colInd f w)) ≤
          hypergraphPoly (H_lo (4 : Fin 8).succ) (w_lo (4 : Fin 8).succ) (seqGridPiLoFin s) +
          hypergraphPoly (H_lo (5 : Fin 8).succ) (w_lo (5 : Fin 8).succ) (seqGridPiLoFin s) +
          hypergraphPoly (H_lo (6 : Fin 8).succ) (w_lo (6 : Fin 8).succ) (seqGridPiLoFin s) := by
        have hSplit : ∀ f w, (∑ z ∈ openPts f, bitReal (seqGridPtHi s z)) + colInd f w ≤
            (∑ u ∈ (openPts f).image (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁), bitReal (seqGridWitHi s u)) +
            (∑ u ∈ extraWits_5 f, bitReal (seqGridWitHi s u)) +
            (1 * ∑ pr ∈ extraPairs_6 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) := fun f w => by
          have h4 : (∑ z ∈ openPts f, bitReal (seqGridPtHi s z)) =
              ∑ u ∈ (openPts f).image (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁), bitReal (seqGridWitHi s u) := by
            rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]; rfl
          have h56 : colInd f w ≤ (∑ u ∈ extraWits_5 f, bitReal (seqGridWitHi s u)) +
              (1 * ∑ pr ∈ extraPairs_6 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) :=
            lo_ite_le_of_pos
              (add_nonneg (Finset.sum_nonneg fun _ _ => bitReal_nonneg _)
                (mul_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _))))
              fun hCE => by
                rcases hCE with ⟨w₁, hw1AO, hw1P, hw1Hi⟩ | ⟨pr, hpr6, h1, h2⟩
                · have h1Le : (1 : ℝ) ≤ ∑ u ∈ extraWits_5 f, bitReal (seqGridWitHi s u) := by
                    have hMem5 : (Sum.inl w₁ : SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) ∈ extraWits_5 f := by
                      dsimp only [extraWits_5]; rw [Finset.mem_image]
                      refine ⟨w₁, ?_, rfl⟩; rw [Finset.mem_filter]; exact ⟨hw1AO, hw1P⟩
                    calc (1 : ℝ) = bitReal (seqGridWitHi s (Sum.inl w₁)) := by rw [hw1Hi]; rfl
                      _ ≤ ∑ u ∈ extraWits_5 f, bitReal (seqGridWitHi s u) := Finset.single_le_sum (f := fun u => bitReal (seqGridWitHi s u)) (fun _ _ => bitReal_nonneg _) hMem5
                  exact le_add_of_le_of_nonneg h1Le (mul_nonneg zero_le_one (Finset.sum_nonneg fun _ (_ : _ ∈ extraPairs_6 f w) => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _)))
                · have h2Le : (1 : ℝ) ≤ 1 * ∑ pr ∈ extraPairs_6 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) := by
                    rw [one_mul]
                    calc (1 : ℝ) = bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) := by rw [h1, h2]; unfold bitReal; rw [if_pos rfl, mul_one]
                      _ ≤ ∑ pr ∈ extraPairs_6 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) := Finset.single_le_sum (f := fun pr => bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) (fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _)) hpr6
                  exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ (_ : _ ∈ extraWits_5 f) => bitReal_nonneg _) h2Le
          rw [h4, add_assoc]; exact add_le_add le_rfl h56
        have hSum3 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), wt f *
            ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
            ((∑ z ∈ openPts f, bitReal (seqGridPtHi s z)) + colInd f w)) ≤
            (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), wt f *
              ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
              (∑ u ∈ (openPts f).image (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁), bitReal (seqGridWitHi s u))) +
            (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), wt f *
              ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
              (∑ u ∈ extraWits_5 f, bitReal (seqGridWitHi s u))) +
            (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), wt f *
              ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
              (1 * ∑ pr ∈ extraPairs_6 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2))) := by
          simp_rw [← Finset.sum_add_distrib, ← mul_add]
          refine Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hSplit f w) (mul_nonneg (hBgWt f hf).1 (mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _) (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)))
        have hC4 := le_trans (loss_singleWit_le_compiled_sum hDisjCells s Base_good wt (fun f hf => (hBgWt f hf).1) placedNewPts reqLine1 excl1 (fun f _ => (openPts f).image Sum.inl))
          (le_of_eq (hPullEval (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_4 (fun y => wt y.1.1) ed_single 4 rfl (fun _ _ => rfl) (fun _ => rfl)))
        have hC5 := le_trans (loss_singleWit_le_compiled_sum hDisjCells s Base_good wt (fun f hf => (hBgWt f hf).1) placedNewPts reqLine1 excl1 (fun f _ => extraWits_5 f))
          (le_of_eq (hPullEval (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_5 (fun y => wt y.1.1) ed_single 5 rfl (fun _ _ => rfl) (fun _ => rfl)))
        have hC6 := le_trans (loss_doubleWit_le_compiled_sum hDisjCells s Base_good wt (fun f hf => (hBgWt f hf).1) placedNewPts reqLine1 excl1 extraPairs_6 1 zero_le_one)
          (le_of_eq (hPullEval (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) I_6 (fun y => 1 * wt y.1.1) ed_dbl 6 rfl (fun y _ => (one_mul (wt y.1.1)).symm) (fun _ => rfl)))
        exact hSum3.trans (add_le_add (add_le_add hC4 hC5) hC6)
      have hB_D5 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), wt f *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          preInd f w) ≤
          hypergraphPoly (H_lo (7 : Fin 8).succ) (w_lo (7 : Fin 8).succ) (seqGridPiLoFin s) := by
        have hStep1 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), wt f *
            ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
            preInd f w) ≤ ∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), wt f *
            ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
            (∑ u ∈ extraWits_7 f w, bitReal (seqGridWitHi s u)) := Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left
            (lo_ite_le_of_pos (Finset.sum_nonneg fun _ _ => bitReal_nonneg _) fun ⟨u, hu7, huHi⟩ =>
              calc (1 : ℝ) = bitReal (seqGridWitHi s u) := by rw [huHi]; rfl
                _ ≤ ∑ u ∈ extraWits_7 f w, bitReal (seqGridWitHi s u) := Finset.single_le_sum (f := fun u => bitReal (seqGridWitHi s u)) (fun _ _ => bitReal_nonneg _) hu7)
            (mul_nonneg (hBgWt f hf).1 (mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _) (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)))
        refine le_trans hStep1 (le_trans (loss_singleWit_le_compiled_sum hDisjCells s Base_good wt (fun f hf => (hBgWt f hf).1) placedNewPts reqLine1 excl1 extraWits_7) ?_)
        exact le_of_eq (hPullEval (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_7 (fun y => wt y.1.1) ed_single 7 rfl (fun _ _ => rfl) (fun _ => rfl))
      have hSum8 : (∑ j : Fin 8, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) =
          hypergraphPoly (H_lo (0 : Fin 8).succ) (w_lo (0 : Fin 8).succ) (seqGridPiLoFin s) +
          hypergraphPoly (H_lo (1 : Fin 8).succ) (w_lo (1 : Fin 8).succ) (seqGridPiLoFin s) +
          hypergraphPoly (H_lo (2 : Fin 8).succ) (w_lo (2 : Fin 8).succ) (seqGridPiLoFin s) +
          hypergraphPoly (H_lo (3 : Fin 8).succ) (w_lo (3 : Fin 8).succ) (seqGridPiLoFin s) +
          hypergraphPoly (H_lo (4 : Fin 8).succ) (w_lo (4 : Fin 8).succ) (seqGridPiLoFin s) +
          hypergraphPoly (H_lo (5 : Fin 8).succ) (w_lo (5 : Fin 8).succ) (seqGridPiLoFin s) +
          hypergraphPoly (H_lo (6 : Fin 8).succ) (w_lo (6 : Fin 8).succ) (seqGridPiLoFin s) +
          hypergraphPoly (H_lo (7 : Fin 8).succ) (w_lo (7 : Fin 8).succ) (seqGridPiLoFin s) := by
        rw [Fin.sum_univ_eight]
      rw [hSum8]
      exact lo_micro_sandwich_combine s Base_good wt openPts placedNewPts reqLine1 excl1 reqLine0 excl0
        otherBand1Lines colEvent preClosedEvent hMicro hB0Eq hB_D1 hB_D21 hB_D20 hB_D2r hB_D34 hB_D5
    have hE0_0 : partialExpect pLo (H_lo 0) (w_lo 0) ∅ =
        ∑ fw ∈ I_base, wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2, pLo a := by
      rw [hCompPE0 pLo ∅]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]; rfl
    have hCsavLeEp : C_sav0 ≤ C_lo_Ep := by
      dsimp only [C_lo_Ep]
      have h1 : C_sav0 ≤ (C_S + 1) ^ 2 * C_sav0 := le_mul_of_one_le_left hCsav0 h1_sq
      have h2 : (C_S + 1) ^ 2 * C_sav0 ≤ (C_S + 1) ^ 2 * C_e0 + (C_S + 1) ^ 2 * C_sav0 + 1 :=
        le_trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg (C_S + 1)) hCe0_0)) (le_add_of_nonneg_right zero_le_one)
      have h50P : (1 : ℝ) ≤ 50 * P_lo := one_le_mul_of_one_le_of_one_le (by norm_num) hPlo1
      have h3 := le_mul_of_one_le_left
        (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg (C_S + 1)) hCe0_0) (mul_nonneg (sq_nonneg (C_S + 1)) hCsav0)) zero_le_one) h50P
      have h4 : 50 * P_lo * ((C_S + 1) ^ 2 * C_e0 + (C_S + 1) ^ 2 * C_sav0 + 1) ≤ C_lo_loss := h50PloEq.le.trans hClo50_top
      exact le_trans h1 (le_trans h2 (le_trans h3 h4))
    refine ⟨H_lo, w_lo, E_lo, E'_lo, hCompW0, hCompDeg, hE'0,
      fun _ => mul_le_mul_of_nonneg_right hEpToELo hVref0,
      fun j => Fin.cases (by
        rw [hE0_0]
        have hStrip : (∑ fw ∈ I_base, wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2, pLo a) ≤
            W_max * (∑ fw ∈ I_base, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2, pLo a) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
            (hBgWt fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1).2 (Finset.prod_nonneg fun _ _ => hpLo0 _)
        calc _ ≤ W_max * (C_e0 * V_tgt) := le_trans hStrip (mul_le_mul_of_nonneg_left hBase0 hW0)
          _ = C_e0 * (W_max * V_tgt) := mul_left_comm W_max C_e0 V_tgt
          _ ≤ C_e0 * (C_wt_l * V_ref) := mul_le_mul_of_nonneg_left hWtVtgtToRef hCe0_0
          _ ≤ (C_wt_l * C_lo_E) * V_ref := by
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCe0LeE_top hCwtl0_lo) hVref0; exact (le_of_eq (lo_ce0_ref _ _ _)).trans this)
        (fun j' => le_trans (hLossEmpty j') (mul_le_mul_of_nonneg_right
          (le_trans (mul_le_of_le_one_right (mul_nonneg hCwtl0_lo hClo0) hEpsLe1)
            (mul_le_mul_of_nonneg_left hCloLeE_top hCwtl0_lo)) hVref0)) j,
      fun j A hANE => Fin.cases (by
        rw [hCompPE0 pLo A]
        by_cases hAd : d < A.card
        · have hEmp : I_base.filter (fun fw => A ⊆ edgeBase fw) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw => by
            have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
            have h2 : (edgeBase fw).card ≤ d := le_trans (seqGridLoBaseEdge_card_le spec st₀ m₁ A_win _ _) (le_trans (Nat.add_le_add_right Finset.card_image_le _) (by omega)); omega
          rw [hEmp, Finset.sum_empty]; exact hE'0 0
        · have hStrip : (∑ fw ∈ I_base.filter (fun fw => A ⊆ edgeBase fw), wt fw.1 * ∏ i ∈ edgeBase fw \ A, pLo i) ≤
              W_max * (∑ fw ∈ I_base.filter (fun fw => A ⊆ edgeBase fw), ∏ i ∈ edgeBase fw \ A, pLo i) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
              (hBgWt fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1).2 (Finset.prod_nonneg fun _ _ => hpLo0 _)
          have hUnwt := le_trans (hBaseNE A hANE (not_lt.mp hAd)) (le_trans hE'bLeS (le_trans hSsavLeEpsL
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCsavLeEp (pow_nonneg hLPos.le (7 * q.Mfac))) hEps0_lo) hVtgt0)))
          exact le_trans (le_trans hStrip (mul_le_mul_of_nonneg_left hUnwt hW0)) hLiftNE)
        (fun j' => hLossNE j' A hANE) j,
      fun j => hKvLo (E_lo j) (E'_lo j) (mul_nonneg (mul_nonneg hCwtl0_lo hCloE0) hVref0) (hE'0 j) le_rfl le_rfl,
      by rw [hE0_0]; exact hMean0,
      by calc ∑ j : Fin 8, partialExpect pLo (H_lo j.succ) (w_lo j.succ) ∅
            ≤ ∑ _j : Fin 8, (C_wt_l * C_lo_loss) * ε_win * V_ref := Finset.sum_le_sum fun j _ => hLossEmpty j
          _ = 8 * ((C_wt_l * C_lo_loss) * ε_win * V_ref) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
          _ ≤ 8 * ((1 / 128 : ℝ) * G) := mul_le_mul_of_nonneg_left hLossTo128 (by norm_num)
          _ = (1 / 16 : ℝ) * G := by ring,
      hSandLo⟩
  -- Invoke `hBuild9` in BOTH branches (`k₀ = 0` vs `k₀ > 0`)!
  set S_sav_g : ℝ := C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * V_tgt
  have hSavG0 : 0 ≤ S_sav_g := mul_nonneg (mul_nonneg (mul_nonneg hCsav0_lo (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hVtgt0
  have hWtSavTo64 : ((q.Mfac : ℝ) ^ q.Mfac + 1) * (W_max * S_sav_g) ≤ (1 / 64 : ℝ) * G := by
    have hSav := hNsav n hnSav
    have hL71 : (egloL n) ^ (7 * q.Mfac) * egloL n ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by
      calc (egloL n) ^ (7 * q.Mfac) * egloL n = (egloL n) ^ (7 * q.Mfac + 1) := (pow_succ _ _).symm
        _ ≤ (egloL n) ^ (2 * (4 * q.Mfac + 1)) := pow_le_pow_right₀ hLGe1 (by omega)
        _ = ((egloL n) ^ 2) ^ (4 * q.Mfac + 1) := by rw [pow_mul]
        _ = (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by rw [egloL_sq_eq_log hn]
    have hCs0 : 0 ≤ C_sav0 := hCsav0_lo
    have hC1 : 64 * C_wt_l * ((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 / c_step_g * ((egloL n) ^ (7 * q.Mfac) * egloL n) ≤ (n : ℝ) ^ (p.eta1 / 12 - δ) :=
      le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hL71
        (mul_nonneg (pow_nonneg hLPos.le _) hLPos.le)
        (add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (by norm_num : (0 : ℝ) ≤ 64) hCwtl0_lo)
          (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) zero_le_one)) hCs0) hcStepPos.le) zero_le_one)) hSav
    have hExp : (n : ℝ) ^ (p.eta1 / 12 - δ) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ 1 := by
      rw [← Real.rpow_add hnPos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by dsimp [δ, γ]; have hγ : 0 < p.eta1 / (16 * (q.Mfac : ℝ)) := div_pos p.eta1_pos (mul_pos (by norm_num) q.Mfac_pos); linarith only [hγ])
    have hFrac : ((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_wt_l * egloL n / c_step_g) ≤ 1 / 64 := by
      have h1 : 64 * (((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_wt_l * egloL n / c_step_g)) ≤ 1 := by
        calc _ = (64 * C_wt_l * ((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 / c_step_g * ((egloL n) ^ (7 * q.Mfac) * egloL n)) * (n : ℝ) ^ (-(p.eta1 / 12)) := lo_sav_frac_eq _ _ _ _ _ _ _
          _ ≤ (n : ℝ) ^ (p.eta1 / 12 - δ) * (n : ℝ) ^ (-(p.eta1 / 12)) := mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hnPos.le _)
          _ ≤ 1 := hExp
      linarith only [h1]
    calc ((q.Mfac : ℝ) ^ q.Mfac + 1) * (W_max * S_sav_g)
        = (((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))) * (W_max * V_tgt) := by dsimp only [S_sav_g]; exact lo_sav_assoc _ _ _ _ _ _
      _ ≤ (((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))) * ((C_wt_l * egloL n / c_step_g) * G) :=
          mul_le_mul_of_nonneg_left hWtVtgtToG (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) zero_le_one) hCsav0_lo) (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _))
      _ = (((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_wt_l * egloL n / c_step_g)) * G := (mul_assoc _ _ G).symm
      _ ≤ (1 / 64 : ℝ) * G := mul_le_mul_of_nonneg_right hFrac hGPos
  have hBadSav : C_pin_pref * C_bad_raw * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V_tgt ≤ S_sav_g := by
    have hCLe : C_pin_pref * C_bad_raw * (8 * (2 * C_rat) ^ q.Mfac) ≤ C_sav0 := by
      refine le_trans ?_ hCsav_gePin; dsimp only [C_pin_sav]
      have h1 : C_bad_raw ≤ C_bad_raw + 8192 * C_w ^ p.Mstk + C_gbAll * C_w ^ p.Mstk + 4096 * C_w ^ p.Mstk + 3 * C_w ^ p.Mstk + B_pt := by
        linarith only [hBpt0, pow_nonneg hCw0 p.Mstk, mul_nonneg hCgbAll0 (pow_nonneg hCw0 p.Mstk)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCpinPref0) (by linarith only [show 0 ≤ (2 * C_rat) ^ q.Mfac from pow_nonneg (mul_nonneg (by norm_num) hCrat0) _]) (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg zero_le_two hCrat0) _)) hCpinSum0
    have hM1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMicroBinv (mul_nonneg hCpinPref0 hCbadRaw0)) hVtgt0
    have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (pow_nonneg hLPos.le (7 * q.Mfac))) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hVtgt0
    dsimp only [S_sav_g]; exact (le_of_eq (lo_bsav1 _ _ _ _ _)).trans (hM1.trans ((le_of_eq (lo_bsav2 _ _ _ _ _ _)).trans hM2))
  have hWtSavG64 : W_max * S_sav_g ≤ (1 / 64 : ℝ) * G :=
    le_trans (le_mul_of_one_le_left (mul_nonneg hW0 hSavG0) (by linarith only [pow_nonneg (Nat.cast_nonneg (α := ℝ) q.Mfac) q.Mfac])) hWtSavTo64
  by_cases hk0Z : k₀ = 0
  · -- **BRANCH 1: `k₀ = 0` (`m_l1 = S1_tgt.card`, `st₀ = initFullState`)**
    have hSt0Eq : st₀ = initFullState n (PaperBand1LineIdx n p.R0) := hInit0 hk0Z
    have hPoldEmp : P_old = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by have := (Finset.mem_filter.mp hj).2.2; omega
    have hPnewEq : P_new = Finset.univ.filter fun j => r_tgt.template.midPlaced j = true := by ext j; simp [P_new, stkResPNew, P_old, hPoldEmp]
    let m_l1 : ℕ := S1_tgt.card
    let eS1 : Fin m_l1 ≃ {x // x ∈ S1_tgt} := S1_tgt.equivFin.symm
    let s1Slot : Fin m_l1 → Fin (2 * r_tgt.pathLen + 1) := fun e => (eS1 e).1.1
    let s1Dir : Fin m_l1 → PaperBand1DirIdx p.R0 := fun e => (eS1 e).1.2
    have hS1Mem : ∀ e : Fin m_l1, s1Slot e ∈ r_tgt.template.nonRootOpenSlots ∧ r_tgt.template.sig (s1Slot e) (s1Dir e) = true := fun e =>
      ⟨(Finset.mem_sigma.mp (eS1 e).2).1, (Finset.mem_filter.mp (Finset.mem_sigma.mp (eS1 e).2).2).2⟩
    have hS1Inj : Function.Injective (fun e : Fin m_l1 => (s1Slot e, s1Dir e)) := fun a b h =>
      eS1.injective (Subtype.ext (Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)))
    have hS1Zero : k₀ = 0 → ∀ i ∈ r_tgt.template.nonRootOpenSlots, ∀ d_i : PaperBand1DirIdx p.R0, r_tgt.template.sig i d_i = true →
        ∃ e : Fin m_l1, s1Slot e = i ∧ s1Dir e = d_i := fun _ i hi d_i hT => by
      have hM : (⟨i, d_i⟩ : Σ _ : Fin (2 * r_tgt.pathLen + 1), PaperBand1DirIdx p.R0) ∈ S1_tgt :=
        Finset.mem_sigma.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩⟩
      exact ⟨eS1.symm ⟨⟨i, d_i⟩, hM⟩, by dsimp [s1Slot, s1Dir]; rw [Equiv.apply_symm_apply], by dsimp [s1Slot, s1Dir]; rw [Equiv.apply_symm_apply]⟩
    let Base_all := stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt
    let Base_good := Base_all.filter fun f => ¬ IsStkBaseBad st₀ P_new f
    have hBallSub : Base_all ⊆ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).filter fun f =>
        ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r_tgt.pathLen)), IsSlotActiveAt st₀ P_old i (f i) := fun f hf =>
      Finset.mem_filter.mpr ⟨hf, fun i _ => by
        dsimp only [IsSlotActiveAt]; split_ifs with hO
        · rcases hO with ⟨j, hj, _⟩; exact absurd hj (hPoldEmp ▸ Finset.notMem_empty j)
        · rw [hSt0Eq]; exact Finset.mem_univ _⟩
    have hBgSub : Base_good ⊆ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r_tgt.pathLen)), IsSlotActiveAt st₀ P_old i (f i)) ∧ ¬ IsStkBaseBad st₀ P_new f := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hG, hNB⟩; exact Finset.mem_filter.mpr ⟨hG, (Finset.mem_filter.mp (hBallSub hG)).2, hNB⟩
    have hWitSumLoAll : ∀ (e : Fin m_l1) f, f ∈ Base_all →
        (∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter (seqGridWitActive spec st₀ A_win)).attach,
          pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) ≤
        K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region (s1Slot e))) (s1Dir e) := fun e f hf =>
      le_trans (hWitApprox0 hk0Z (s1Slot e) (hS1Mem e).1 (s1Dir e) (hS1Mem e).2 f hf).2
        (mul_le_mul_of_nonneg_right (le_trans (by linarith only [hEpsSmall]) (le_max_left 2 _)) (hInvTgt.2.1 ⟨s1Slot e, s1Dir e⟩ (eS1 e).2).le)
    have hPin7All := (stkRes_lo_pin_bundle hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN hm hmRB2LeN hRB219 hCstk10_lo
      q hQD hk0LtN.le hInv0 hDisj0 hHS0 hStk1_0 hPre0 hNotHaz0 (fun c hL hEx => hQSlLo c hL k₀ hEx)
      hMomMicro hMomBdy hQSlWinK r_tgt hRoot0 P_old P_new hPartP hDisjP hLive A_win s1Slot s1Dir hS1Mem hS1Inj
      Base_all hBallSub pLo hpLo0 (le_trans (by norm_num) (le_max_left 2 _)) hBinv1 hPtFacLo hWitSumLoAll hInvTgt).2.2.2.2.2.2
    have hPtMax0 : ∀ (x : Fin n × Fin n) (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
        pLo (loWitCoord spec st₀ m₁ A_win false (Sum.inl x) hxA) ≤ B_pt / (n : ℝ) := fun x hxA => by
      rcases (mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hxA with ⟨⟨c, hcA⟩, hxC⟩
      have hSum := hPtWtSum c hcA x hxC; rw [show concreteQSlCell hn M_dir RB2 k₀ c = 1 by rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2], mul_one] at hSum
      have hLeSum : pLo (loWitCoord spec st₀ m₁ A_win false (Sum.inl x) hxA) ≤ ∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b (Sum.inl x) hxA) :=
        Finset.single_le_sum (fun _ _ => hpLo0 _) (Finset.mem_univ false)
      have hm1LeN : (m₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_trans hm₁LeMhi (le_trans (Nat.le_add_right m_hi 2) hmGap)) (Nat.div_le_self n certMassDen)
      calc pLo (loWitCoord spec st₀ m₁ A_win false (Sum.inl x) hxA)
          ≤ (2 * C_pt * (m₁ : ℝ)) / ((n : ℝ) ^ 2) := le_trans hLeSum hSum
        _ ≤ (2 * C_pt * (n : ℝ)) / ((n : ℝ) ^ 2) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm1LeN (mul_nonneg zero_le_two hCpt0_lo)) (sq_nonneg _)
        _ = (2 * C_pt) / (n : ℝ) := by rw [sq, mul_div_mul_right _ _ hnPos.ne']
        _ ≤ B_pt / (n : ℝ) := div_le_div_of_nonneg_right (le_max_right 1 _) hnPos.le
    have hZeroBundle :
        let candWit := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
          seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
        let I_all := (Base_all.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
          (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
        let I_diag := (Base_all.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
          (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
        (∑ fw ∈ I_diag, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤ ((q.Mfac : ℝ) ^ q.Mfac) * S_sav_g ∧
        (∀ (e₀ : Fin m_l1) (I_sub : Finset _), I_sub ⊆ I_all →
          (∀ fw ∈ I_sub, ∃ x : Fin n × Fin n, fw.2 e₀ = Sum.inl x) →
          (∀ fw₁ ∈ I_sub, ∀ fw₂ ∈ I_sub, fw₁.1 = fw₂.1 → (∀ e, e ≠ e₀ → fw₁.2 e = fw₂.2 e) → fw₁.2 e₀ = fw₂.2 e₀) →
          (∑ fw ∈ I_sub, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
            (C_pin_pref * B_pt) * ((1 / (n : ℝ)) * B_inv) * V_tgt) := by
      have hGen : ∀ (stZ : FullProcessState n (PaperBand1LineIdx n p.R0))
          (hZ : stZ = initFullState n (PaperBand1LineIdx n p.R0))
          (pLoZ : Fin (Fintype.card (SeqGridLoIdx spec stZ m₁ A_win)) → ℝ) (hpLoZ0 : ∀ a, 0 ≤ pLoZ a)
          (hPtMaxZ : ∀ (x : Fin n × Fin n) (hxA : x ∈ seqGridActiveOpen spec stZ A_win),
            pLoZ (loWitCoord spec stZ m₁ A_win false (Sum.inl x) hxA) ≤ B_pt / (n : ℝ))
          (hPtFacZ : ∀ (j : Fin r_tgt.pathLen), r_tgt.template.midPlaced j = true → ∀ (x : Fin n × Fin n)
            (hxA : x ∈ seqGridActiveOpen spec stZ A_win),
            x ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r_tgt.template.region (midSlot j))) →
            pLoZ (loWitCoord spec stZ m₁ A_win false (Sum.inl x) hxA) ≤
              K_fac * (concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j))) / (n : ℝ)))
          (hWitSumZ : ∀ (e : Fin m_l1) f, f ∈ Base_all →
            (∑ w ∈ ((seqGridCandWit spec stZ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter (seqGridWitActive spec stZ A_win)).attach,
              pLoZ (loWitCoord spec stZ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) ≤
            K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region (s1Slot e))) (s1Dir e)),
          let candWit := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
            seqGridCandWit spec stZ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
          let I_all := (Base_all.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
            (∀ u ∈ (Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec stZ A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec stZ A_win (fw.2 e))
          let I_diag := (Base_all.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
            (∀ u ∈ (Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec stZ A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec stZ A_win (fw.2 e))
          (∑ fw ∈ I_diag, ∏ a ∈ seqGridLoBaseEdge spec stZ m₁ A_win ((Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2, pLoZ a) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * S_sav_g ∧
          (∀ (e₀ : Fin m_l1) (I_sub : Finset _), I_sub ⊆ I_all →
            (∀ fw ∈ I_sub, ∃ x : Fin n × Fin n, fw.2 e₀ = Sum.inl x) →
            (∀ fw₁ ∈ I_sub, ∀ fw₂ ∈ I_sub, fw₁.1 = fw₂.1 → (∀ e, e ≠ e₀ → fw₁.2 e = fw₂.2 e) → fw₁.2 e₀ = fw₂.2 e₀) →
            (∑ fw ∈ I_sub, ∏ a ∈ seqGridLoBaseEdge spec stZ m₁ A_win ((Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2, pLoZ a) ≤
              (C_pin_pref * B_pt) * ((1 / (n : ℝ)) * B_inv) * V_tgt) := by
        intro stZ hZ; rcases hZ with rfl
        intro pLoZ hpLoZ0 hPtMaxZ hPtFacZ hWitSumZ candWit I_all I_diag
        have hU_NE : (Finset.univ : Finset (Fin (Fintype.card (SeqGridLoIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)))).Nonempty :=
          ⟨loThinCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
        have hEdgeEq : ∀ (fw : Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)
            (S : Finset (Fin n × Fin n)) (hS : ∀ u, u ∈ S ↔ ∃ j ∈ Finset.univ.filter (fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true), fw.1 (midSlot j) = u),
            seqGridLoBaseEdge spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win S fw.2 =
            if h : (Finset.univ : Finset _).Nonempty then
              (((Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).attach.filter
                (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win)).image
                  (fun (j : {x // x ∈ Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true}) => if h' : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win then
                    loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false (Sum.inl (fw.1 (midSlot j.1))) h' else h.choose)) ∪
              ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))).image
                (fun e => if h' : seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e) then
                  loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false (fw.2 e) h' else h.choose) else ∅ := fun fw S hS => by
          rw [dif_pos hU_NE]; ext a; unfold seqGridLoBaseEdge
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
          constructor
          · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
            · left; rcases (hS u.1).mp u.2 with ⟨j, hj, hjEq⟩
              refine ⟨⟨j, hj⟩, hjEq.symm ▸ huA, ?_⟩; rw [dif_pos huA, dif_pos (hjEq.symm ▸ huA)]; simp_rw [← hjEq]; rfl
            · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
          · rintro (⟨j, hjA, rfl⟩ | ⟨e, heA, rfl⟩)
            · left; refine ⟨⟨fw.1 (midSlot j.1), (hS _).mpr ⟨j.1, j.2, rfl⟩⟩, hjA, ?_⟩; rw [dif_pos hjA, dif_pos hjA]; rfl
            · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
        have hIallEq : I_all = (Base_all.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
            (∀ j ∈ Finset.univ.filter (fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true), fw.1 (midSlot j) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e)) := by
          ext fw; dsimp only [I_all]; rw [Finset.mem_filter]; conv_rhs => rw [Finset.mem_filter]
          exact and_congr_right fun _ => and_congr_left fun _ => by simp only [Finset.mem_image]; exact ⟨fun h j hj => h (fw.1 (midSlot j)) ⟨j, hj, rfl⟩, fun h u hu => by rcases hu with ⟨j, hj, rfl⟩; exact h j hj⟩
        have hIdiagEq : I_diag = (Base_all.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
            (∀ j ∈ Finset.univ.filter (fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true), fw.1 (midSlot j) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e)) := by
          ext fw; dsimp only [I_diag]; rw [Finset.mem_filter]; conv_rhs => rw [Finset.mem_filter]
          exact and_congr_right fun _ => and_congr_left fun _ => by simp only [Finset.mem_image]; exact ⟨fun h j hj => h (fw.1 (midSlot j)) ⟨j, hj, rfl⟩, fun h u hu => by rcases hu with ⟨j, hj, rfl⟩; exact h j hj⟩
        constructor
        · have hDiag := (stk_diag_partialExpect_le (k_eval := k) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
            hm hmRB2LeN hRB2955 hCstk10_lo q hQD
            (fun c hL hEx => by have := hQSlLo c hL k₀ (by rw [hk0Z]; exact hEx); rwa [hk0Z] at this)
            hMomMicro hMomBdy (fun c => by have := hQSlWinK c; rwa [hk0Z] at this)
            (by have := hHS0; rwa [hk0Z, hSt0Eq] at this)
            (by have := hStk1_0; rwa [hk0Z, hSt0Eq] at this)
            (by have := hPre0; rwa [hk0Z, hSt0Eq] at this)
            r_tgt (fun i hi => by have := hLive i hi (fun ⟨j, hj, _⟩ => absurd hj (by rw [hPoldEmp]; exact Finset.notMem_empty j)); exact ⟨this.1, by have h2 := this.2; rwa [hk0Z] at h2⟩)
            A_win (loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false)
            (fun h1 h2 hEq => (loWitCoord_injective h1 h2 hEq).2)
            s1Slot s1Dir hS1Mem hS1Inj pLoZ hpLoZ0 (le_trans (by norm_num) (le_max_left 2 _)) (le_max_left 1 _)
            hPtMaxZ hPtFacZ hWitSumZ hBinv1 hInvTgt ∅).1 rfl
          let S_diagR := (Base_all.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
            (∀ j ∈ Finset.univ.filter (fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true), fw.1 (midSlot j) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))
          let eDiagR : (Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Finset (Fin (Fintype.card (SeqGridLoIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win))) :=
            fun fw => if h : (Finset.univ : Finset _).Nonempty then
              (((Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).attach.filter
                (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win)).image
                  (fun (j : {x // x ∈ Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true}) => if h' : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win then
                    loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false (Sum.inl (fw.1 (midSlot j.1))) h' else h.choose)) ∪
              ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))).image
                (fun e => if h' : seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e) then
                  loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false (fw.2 e) h' else h.choose) else ∅
          have hSumEq : (∑ fw ∈ I_diag, ∏ a ∈ seqGridLoBaseEdge spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win ((Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2, pLoZ a) =
              ∑ fw ∈ S_diagR, ∏ a ∈ eDiagR fw, pLoZ a :=
            Finset.sum_congr hIdiagEq fun fw _ => Finset.prod_congr (hEdgeEq fw ((Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) (fun _ => Finset.mem_image)) fun _ _ => rfl
          rw [hSumEq]; refine le_trans hDiag ?_
          have hCollSavG : (C_pin_pref * B_pt) * ((1 / (n : ℝ)) * B_inv) * V_tgt ≤ S_sav_g := by
            have hRB1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2Pos
            have hCLe : C_pin_pref * B_pt * ((2 * C_rat) ^ q.Mfac) ≤ C_sav0 := by
              refine le_trans ?_ hCsav_gePin; dsimp only [C_pin_sav]
              have h1 : B_pt ≤ C_bad_raw + 8192 * C_w ^ p.Mstk + C_gbAll * C_w ^ p.Mstk + 4096 * C_w ^ p.Mstk + 3 * C_w ^ p.Mstk + B_pt :=
                le_add_of_nonneg_left (add_nonneg (add_nonneg (add_nonneg (add_nonneg hCbadRaw0 (mul_nonneg (by norm_num) (pow_nonneg hCw0 p.Mstk)))
                  (mul_nonneg hCgbAll0 (pow_nonneg hCw0 p.Mstk))) (mul_nonneg (by norm_num) (pow_nonneg hCw0 p.Mstk))) (mul_nonneg (by norm_num) (pow_nonneg hCw0 p.Mstk)))
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCpinPref0)
                (le_mul_of_one_le_left (pow_nonneg (mul_nonneg zero_le_two hCrat0) _) (by norm_num : (1 : ℝ) ≤ 16))
                (pow_nonneg (mul_nonneg zero_le_two hCrat0) _) hCpinSum0
            have hCB := le_trans (le_mul_of_one_le_left (mul_nonneg (div_nonneg zero_le_one hnPos.le) (zero_le_one.trans hBinv1)) hRB1) hCollBinv
            have hM1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCB (mul_nonneg hCpinPref0 hBpt0)) hVtgt0
            have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (pow_nonneg hLPos.le (7 * q.Mfac))) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hVtgt0
            dsimp only [S_sav_g]; exact hM1.trans ((le_of_eq (lo_bsav2 _ _ _ _ _ _)).trans hM2)
          have hM := mul_le_mul_of_nonneg_left hCollSavG (pow_nonneg (Nat.cast_nonneg q.Mfac) q.Mfac)
          exact (le_of_eq (by dsimp only [C_pin_pref]; exact lo_diag_pref _ _ _ _ _ _ _)).trans hM
        · intro e₀ I_sub hSub hR hU
          have hColl := stk_base_singleWit_collapse_le (k_eval := k) (m₁ := m₁) hn3 hm q hQD (fun c => by have := hQSlWinK c; rwa [hk0Z] at this)
            r_tgt A_win (loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false)
            (fun h1 h2 hEq => (loWitCoord_injective h1 h2 hEq).2)
            s1Slot s1Dir hS1Mem hS1Inj Base_all Finset.Subset.rfl pLoZ hpLoZ0 (le_trans (by norm_num) (le_max_left 2 _))
            hBpt0 hPtMaxZ hPtFacZ hWitSumZ hBinv1 hInvTgt e₀ I_sub (hIallEq ▸ hSub) hR hU
          let eCollR : (Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Finset (Fin (Fintype.card (SeqGridLoIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win))) :=
            fun fw => if h : (Finset.univ : Finset _).Nonempty then
              (((Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).attach.filter
                (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win)).image
                  (fun (j : {x // x ∈ Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true}) => if h' : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win then
                    loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false (Sum.inl (fw.1 (midSlot j.1))) h' else h.choose)) ∪
              ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))).image
                (fun e => if h' : seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e) then
                  loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false (fw.2 e) h' else h.choose) else ∅
          have hSumEq : (∑ fw ∈ I_sub, ∏ a ∈ seqGridLoBaseEdge spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win ((Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2, pLoZ a) =
              ∑ fw ∈ I_sub, ∏ a ∈ eCollR fw, pLoZ a :=
            Finset.sum_congr rfl fun fw _ => Finset.prod_congr (hEdgeEq fw ((Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) (fun _ => Finset.mem_image)) fun _ _ => rfl
          rw [hSumEq]; refine le_trans hColl ?_
          exact le_of_eq (by dsimp only [C_pin_pref]; exact lo_coll_pref _ _ _ _ _ _)
      have hG := hGen st₀ hSt0Eq pLo hpLo0 hPtMax0 (fun j hj x hxA hxC => by
        have h1 := hPtFacLo j (hPnewEq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) x hxA hxC
        rwa [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at h1) hWitSumLoAll
      rw [hPnewEq]; exact hG
    let candWit := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
      seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
    let I_all := (Base_all.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_diag := (Base_all.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_good := (Base_good.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    have hNewInAO : ∀ f ∈ Base_all, ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win := fun f hf j hj => by
      rcases hPtApprox j hj with ⟨hcA, _, _⟩
      exact (mem_seqGridActiveOpen_iff spec st₀ A_win _).mpr ⟨⟨_, hcA⟩, Finset.mem_inter.mpr
        ⟨by rw [hSt0Eq]; exact Finset.mem_univ _, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j) (by simp [midSlot]))⟩⟩
    -- Unweighted base bound `hBase0All` on `I_all`:
    have hBase0All : (∑ fw ∈ I_all, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) ≤ C_e0 * V_tgt := by
      have hPerFW : ∀ fw ∈ I_all, (∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) =
          (∏ j ∈ P_new.attach, if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then pLo (loPtCoord spec st₀ m₁ A_win false (fw.1 (midSlot j.1)) h) else 0) *
          (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) h) else 0) := fun fw hfw => by
        have hfG := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
        have hfInj : Function.Injective fw.1 := (Finset.mem_filter.mp hfG).2.1
        have hwD := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).2
        have hwInj : Function.Injective fw.2 := (mem_distinctWitTuples_parts hwD).2
        have hwC : ∀ e, fw.2 e ∈ candWit fw.1 e := Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts hwD).1
        rcases (Finset.mem_filter.mp hfw).2 with ⟨hPA, hWA⟩
        have hDisjPW : Disjoint
            (P_new.attach.image fun j => loPtCoord spec st₀ m₁ A_win false (fw.1 (midSlot j.1)) (hPA _ (Finset.mem_image_of_mem _ j.2)))
            (Finset.univ.image fun e : Fin m_l1 => loWitCoord spec st₀ m₁ A_win false (fw.2 e) (hWA e)) :=
          Finset.disjoint_left.mpr fun a h1 h2 => by
            rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨e, _, hEq⟩
            refine loPtCoord_ne_loWitCoord (hPA _ (Finset.mem_image_of_mem _ j.2)) (hWA e) (fun hW => ?_) hEq.symm
            have hMem : Sum.inl (fw.1 (midSlot j.1)) ∈ candWit fw.1 e :=
              (congrArg (fun w => w ∈ candWit fw.1 e) hW).mpr (hwC e)
            rcases Finset.mem_union.mp hMem with hR | hV
            · rcases Finset.mem_image.mp hR with ⟨u, hu, huEq⟩; have huEq' := Sum.inl.inj huEq; subst huEq'
              have hSlotNe : midSlot j.1 ≠ s1Slot e := fun h => by
                have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e).1).1).2
                rw [← h, Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp j.2).2.1] at hF; cases hF
              exact notMem_band1LineOfPtDir_of_height_gt (s1Dir e) (fw.1 (s1Slot e)) (fw.1 (midSlot j.1))
                ((Finset.mem_filter.mp hfG).2.2.2.2.1 _ _ hSlotNe.symm) (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).1
            · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
        have hEdEq : seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2 =
            (P_new.attach.image fun j => loPtCoord spec st₀ m₁ A_win false (fw.1 (midSlot j.1)) (hPA _ (Finset.mem_image_of_mem _ j.2))) ∪
            (Finset.univ.image fun e : Fin m_l1 => loWitCoord spec st₀ m₁ A_win false (fw.2 e) (hWA e)) := by
          ext a; unfold seqGridLoBaseEdge; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
          constructor
          · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
            · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
              refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]
            · right; refine ⟨e, ?_⟩; rw [dif_pos heA]
          · rintro (⟨j, rfl⟩ | ⟨e, rfl⟩)
            · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hPA _ (Finset.mem_image_of_mem _ j.2), ?_⟩
              rw [dif_pos (hPA _ (Finset.mem_image_of_mem _ j.2))]
            · right; refine ⟨e, hWA e, ?_⟩; rw [dif_pos (hWA e)]
        rw [hEdEq, Finset.prod_union hDisjPW]
        rw [Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (loPtCoord_injective _ _ h).2)))]
        rw [Finset.prod_image (fun e₁ _ e₂ _ h => hwInj (loWitCoord_injective _ _ h).2)]
        congr 1
        · exact Finset.prod_congr rfl fun j _ => by rw [dif_pos (hPA _ (Finset.mem_image_of_mem _ j.2))]
        · exact Finset.prod_congr rfl fun e _ => by rw [dif_pos (hWA e)]
      rw [Finset.sum_congr rfl hPerFW]
      have hSubS : I_all ⊆ Base_all.sigma (fun f => Fintype.piFinset fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win)) := fun fw hfw => by
        rcases Finset.mem_filter.mp hfw with ⟨hSig, _, hWA⟩; rcases Finset.mem_sigma.mp hSig with ⟨hfB, hwD⟩
        exact Finset.mem_sigma.mpr ⟨hfB, Fintype.mem_piFinset.mpr fun e => Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts hwD).1 e, hWA e⟩⟩
      have hPerF : ∀ f ∈ Base_all,
          (∏ j ∈ P_new.attach, if h : f (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then pLo (loPtCoord spec st₀ m₁ A_win false (f (midSlot j.1)) h) else 0) *
          (∑ w ∈ Fintype.piFinset (fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win)),
            ∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (w e) then pLo (loWitCoord spec st₀ m₁ A_win false (w e) h) else 0) ≤
          (K_fac ^ q.Mfac) * (P_fac_tgt * (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) := fun f hf => by
        have hP : (∏ j ∈ P_new.attach, if h : f (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then pLo (loPtCoord spec st₀ m₁ A_win false (f (midSlot j.1)) h) else 0) ≤
            (K_fac ^ P_new.card) * (∏ i ∈ r_tgt.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_tgt.template.region i)) / (n : ℝ)) := by
          rw [hPlEq, hPoldEmp, Finset.empty_union]
          erw [Finset.prod_image (fun a _ b _ h => hMidInj h)]
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_attach P_new]
          refine Finset.prod_le_prod₀ (fun _ _ => lo_dite_nonneg fun _ => hpLo0 _) fun j _ => ?_
          by_cases hA : f (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win
          · rw [dif_pos hA]
            have h1 := hPtFacLo j.1 j.2 (f (midSlot j.1)) hA (band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j.1) (by simp [midSlot])))
            rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at h1; exact h1
          · rw [dif_neg hA]
            exact mul_nonneg hKfac0 (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
        have hW : (∑ w ∈ Fintype.piFinset (fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win)),
              ∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (w e) then pLo (loWitCoord spec st₀ m₁ A_win false (w e) h) else 0) ≤
            (K_fac ^ S1_tgt.card) * (∏ e ∈ S1_tgt, concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region e.1)) e.2) := by
          rw [(Finset.prod_univ_sum (fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win))
            (fun _ w => if h : seqGridWitActive spec st₀ A_win w then pLo (loWitCoord spec st₀ m₁ A_win false w h) else 0)).symm]
          have hRe : (∏ e ∈ S1_tgt, concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region e.1)) e.2) =
              ∏ e : Fin m_l1, concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region (s1Slot e))) (s1Dir e) := by
            rw [← Finset.prod_attach S1_tgt]; exact (Fintype.prod_equiv eS1 _ _ (fun _ => rfl)).symm
          have hCard : S1_tgt.card = (Finset.univ : Finset (Fin m_l1)).card := by simp [m_l1]
          rw [hRe, hCard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => lo_dite_nonneg fun _ => hpLo0 _) fun e _ => ?_
          rw [← Finset.sum_attach ((candWit f e).filter (seqGridWitActive spec st₀ A_win))]
          refine le_trans ?_ (hWitSumLoAll e f hf)
          exact le_of_eq (Finset.sum_congr rfl fun w _ => dif_pos (Finset.mem_filter.mp w.2).2)
        have hKPow : K_fac ^ P_new.card * K_fac ^ S1_tgt.card ≤ K_fac ^ q.Mfac := by
          rw [← pow_add]; refine pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left 2 _)) ?_
          rw [show P_new.card = r_tgt.template.nonRootPlacedSlots.card by rw [hPlEq, hPoldEmp, Finset.empty_union, Finset.card_image_of_injective _ hMidInj]]; exact hCardPlS1
        have hPlSplit : (∏ i ∈ r_tgt.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_tgt.template.region i)) / (n : ℝ)) =
            (∏ i ∈ r_tgt.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_tgt.template.region i))) * (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) := by
          rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => div_eq_mul_one_div _ _
        calc _ ≤ ((K_fac ^ P_new.card) * (∏ i ∈ r_tgt.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_tgt.template.region i)) / (n : ℝ))) *
              ((K_fac ^ S1_tgt.card) * (∏ e ∈ S1_tgt, concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region e.1)) e.2)) :=
            mul_le_mul hP hW (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => lo_dite_nonneg fun _ => hpLo0 _) (mul_nonneg (pow_nonneg hKfac0 _)
              (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le))
          _ = (K_fac ^ P_new.card * K_fac ^ S1_tgt.card) * (P_fac_tgt * (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) := by rw [hPlSplit]; dsimp only [P_fac_tgt]; exact lo_perf_eq _ _ _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right hKPow (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i hi => (hInvTgt.1 i hi).le) (Finset.prod_nonneg fun e he => (hInvTgt.2.1 e he).le)) (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le))
      have hQ1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) * ∏ i ∈ r_tgt.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_tgt.template.region i)) := by
        have hOpLe : r_tgt.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
          le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hPathLe) 1)
        have hHalf : (1 / 2 : ℝ) ^ r_tgt.template.nonRootOpenSlots.card ≤
            ∏ i ∈ r_tgt.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_tgt.template.region i)) := by
          rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => by
            have := hQSlWinK (band3RegionResCell (r_tgt.template.region i)); rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, mul_one] at this; exact this
        have hM := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hOpLe) hHalf (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)
        have hEq : (2 : ℝ) ^ r_tgt.template.nonRootOpenSlots.card * (1 / 2 : ℝ) ^ r_tgt.template.nonRootOpenSlots.card = 1 := by rw [← mul_pow]; norm_num
        linarith only [hM, hEq]
      calc (∑ fw ∈ I_all, _) ≤ ∑ fw ∈ Base_all.sigma (fun f => Fintype.piFinset fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win)), _ :=
            Finset.sum_le_sum_of_subset_of_nonneg hSubS fun _ _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => lo_dite_nonneg fun _ => hpLo0 _) (Finset.prod_nonneg fun _ _ => lo_dite_nonneg fun _ => hpLo0 _)
        _ = ∑ f ∈ Base_all, (∏ j ∈ P_new.attach, if h : f (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then pLo (loPtCoord spec st₀ m₁ A_win false (f (midSlot j.1)) h) else 0) *
              (∑ w ∈ Fintype.piFinset (fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win)),
                ∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (w e) then pLo (loWitCoord spec st₀ m₁ A_win false (w e) h) else 0) := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl (fun f _ => ?_)
            rw [Finset.mul_sum]
        _ ≤ ∑ _f ∈ Base_all, (K_fac ^ q.Mfac) * (P_fac_tgt * (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) := Finset.sum_le_sum hPerF
        _ = (Base_all.card : ℝ) * (K_fac ^ q.Mfac) * (P_fac_tgt * (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        _ ≤ ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac) * V_tgt := by
            have hM := mul_le_mul_of_nonneg_left hQ1 (show 0 ≤ (Base_all.card : ℝ) * (K_fac ^ q.Mfac) * (P_fac_tgt * (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) by
              have hP0 : 0 ≤ P_fac_tgt := mul_nonneg (Finset.prod_nonneg fun i hi => (hInvTgt.1 i hi).le) (Finset.prod_nonneg fun e he => (hInvTgt.2.1 e he).le)
              exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hKfac0 _)) (mul_nonneg hP0 (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le)))
            have hEnv0 : 0 ≤ stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt := stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt
            have hRest0 : 0 ≤ ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac) * P_fac_tgt *
                ((∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
                  ∏ i ∈ r_tgt.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_tgt.template.region i))) :=
              mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hKfac0 _)) (mul_nonneg (Finset.prod_nonneg fun i hi => (hInvTgt.1 i hi).le) (Finset.prod_nonneg fun e he => (hInvTgt.2.1 e he).le)))
                (mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
            have hAdd := mul_le_mul_of_nonneg_right (show ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).card : ℝ) ≤
              ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).card : ℝ) + stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt from le_add_of_nonneg_right hEnv0) hRest0
            dsimp only [V_tgt, Base_all] at hM ⊢; unfold stkResVScale; exact lo_b0_step hM hAdd
        _ ≤ C_e0 * V_tgt := mul_le_mul_of_nonneg_right hCe0_geL hVtgt0
    -- Weighted `k₀ = 0` mean-match via `stkRes_weighted_k0_zero_mean_match` + `hPin7All` + `hZeroBundle.1`!
    have hMeanGood0 : |(∑ fw ∈ I_good, wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) - v_center| ≤ (1 / 16 : ℝ) * G := by
      let pF : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Fin (2 * r_tgt.pathLen + 1) → ℝ := fun f i =>
        if h : f i ∈ seqGridActiveOpen spec st₀ A_win then pLo (loPtCoord spec st₀ m₁ A_win false (f i) h) else 0
      let wF : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → (Σ _ : Fin (2 * r_tgt.pathLen + 1), PaperBand1DirIdx p.R0) → ℝ := fun f e =>
        ∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir e.2 (f e.1)) {f e.1}).filter (seqGridWitActive spec st₀ A_win)).attach,
          pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)
      have hPfB : ∀ f ∈ Base_all, ∀ i ∈ r_tgt.template.nonRootPlacedSlots,
          (1 - 10 * ε_win) * (concreteRhoCell n k (band3RegionResCell (r_tgt.template.region i)) / (n : ℝ)) ≤ pF f i ∧
          pF f i ≤ (1 + 10 * ε_win) * (concreteRhoCell n k (band3RegionResCell (r_tgt.template.region i)) / (n : ℝ)) := fun f hf i hi => by
        have hiN : i ∈ P_new.image (midSlot (m := r_tgt.pathLen)) := by rwa [hPlEq, hPoldEmp, Finset.empty_union] at hi
        rcases Finset.mem_image.mp hiN with ⟨j, hj, rfl⟩
        rcases hPtApprox j hj with ⟨hcA, hLoJ, hUpJ⟩
        have hAO := hNewInAO f hf j hj
        have hxF : f (midSlot j) ∈ st₀.openSet ∩ spec.cellPts (band3RegionResCell (r_tgt.template.region (midSlot j))) :=
          Finset.mem_inter.mpr ⟨by rw [hSt0Eq]; exact Finset.mem_univ _, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j) (by simp [midSlot]))⟩
        have hEqP : pF f (midSlot j) = seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl (Sum.inl ⟨⟨_, hcA⟩, ⟨f (midSlot j), hxF⟩⟩)) := by
          dsimp only [pF, pLo]; rw [dif_pos hAO]; exact pLo_loPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi false ⟨_, hcA⟩ _ hxF hAO
        have hIdeal0 : stkResIdealFac hn M_dir RB2 r_tgt k₀ k j = concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j))) / (n : ℝ) := by
          dsimp only [stkResIdealFac]
          have hB0 : ∀ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 ((band3RegionResCell (r_tgt.template.region (midSlot j))).band1Band d) = 1 := fun d => by
            rw [hk0Z]; unfold band1BetaTotStep; exact band1BetaTotStepGen_zero _ _ _ _ _ _ _
          rw [Finset.prod_eq_one (fun d _ => hB0 d), one_mul, hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one]
        rw [hEqP, ← hIdeal0]; exact ⟨hLoJ, hUpJ⟩
      have hWfB : ∀ f ∈ Base_all, ∀ e ∈ S1_tgt,
          (1 - 10 * ε_win) * concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region e.1)) e.2 ≤ wF f e ∧
          wF f e ≤ (1 + 10 * ε_win) * concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region e.1)) e.2 := fun f hf e he =>
        hWitApprox0 hk0Z e.1 (Finset.mem_sigma.mp he).1 e.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp he).2).2 f hf
      set E_diag' : ℝ := ∑ fw ∈ I_diag, wt fw.1 * (∏ j ∈ P_new, pF fw.1 (midSlot j)) *
        (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) h) else 0)
      have hEdiag'Le : E_diag' ≤ W_max * (((q.Mfac : ℝ) ^ q.Mfac) * S_sav_g) := by
        have h1 : E_diag' ≤ ∑ fw ∈ I_diag, wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a := by
          refine Finset.sum_le_sum fun fw hfw => ?_
          have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
          have hfInj : Function.Injective fw.1 := (Finset.mem_filter.mp hfB).2.1
          have hwC : ∀ e, fw.2 e ∈ candWit fw.1 e := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).2).1
          rcases (Finset.mem_filter.mp hfw).2 with ⟨_, hWA⟩
          rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (hWtB fw.1 hfB).1
          have hPtNeW : ∀ j ∈ P_new, ∀ e : Fin m_l1, Sum.inl (fw.1 (midSlot j)) ≠ fw.2 e := fun j hj e hEq => by
            have hMem := hwC e; rw [← hEq] at hMem
            rcases Finset.mem_union.mp hMem with hR | hV
            · rcases Finset.mem_image.mp hR with ⟨u, hu, huEq⟩; have huEq' := Sum.inl.inj huEq; subst huEq'
              have hSlotNe : midSlot j ≠ s1Slot e := fun h => by
                have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e).1).1).2
                rw [← h, Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp hj).2.1] at hF; cases hF
              exact notMem_band1LineOfPtDir_of_height_gt (s1Dir e) (fw.1 (s1Slot e)) (fw.1 (midSlot j))
                ((Finset.mem_filter.mp hfB).2.2.2.2.1 _ _ hSlotNe.symm) (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).1
            · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
          let S_p := P_new.attach.image fun j => loPtCoord spec st₀ m₁ A_win false (fw.1 (midSlot j.1)) (hNewInAO fw.1 hfB j.1 j.2)
          let S_w := (Finset.univ : Finset (Fin m_l1)).image fun e => loWitCoord spec st₀ m₁ A_win false (fw.2 e) (hWA e)
          have hEqEd : seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2 = S_p ∪ S_w := by
            ext a; unfold seqGridLoBaseEdge; dsimp only [S_p, S_w]
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
            constructor
            · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
              · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
                refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]
              · right; refine ⟨e, ?_⟩; rw [dif_pos heA]
            · rintro (⟨j, rfl⟩ | ⟨e, rfl⟩)
              · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hNewInAO fw.1 hfB j.1 j.2, ?_⟩; rw [dif_pos (hNewInAO fw.1 hfB j.1 j.2)]
              · right; refine ⟨e, hWA e, ?_⟩; rw [dif_pos (hWA e)]
          have hDisjSW : Disjoint S_p S_w := Finset.disjoint_left.mpr fun a ha1 ha2 => by
            dsimp only [S_p] at ha1; dsimp only [S_w] at ha2; rcases Finset.mem_image.mp ha1 with ⟨j, _, rfl⟩; rcases Finset.mem_image.mp ha2 with ⟨e, _, hEq⟩
            exact loPtCoord_ne_loWitCoord _ _ (hPtNeW j.1 j.2 e) hEq.symm
          rw [hEqEd, Finset.prod_union hDisjSW]
          have hPEq : (∏ j ∈ P_new, pF fw.1 (midSlot j)) = ∏ a ∈ S_p, pLo a := by
            dsimp only [S_p]
            rw [Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (loPtCoord_injective _ _ h).2)))]
            rw [← Finset.prod_attach P_new]
            exact Finset.prod_congr rfl fun j _ => by dsimp [pF]; rw [dif_pos (hNewInAO fw.1 hfB j.1 j.2)]
          have hWLe : (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) h) else 0) ≤ ∏ a ∈ S_w, pLo a := by
            have hEqW : (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) h) else 0) =
                ∏ e : Fin m_l1, pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) (hWA e)) := Finset.prod_congr rfl fun e _ => dif_pos (hWA e)
            rw [hEqW]
            exact stkDev_prod_le_image Finset.univ (fun e : Fin m_l1 => loWitCoord spec st₀ m₁ A_win false (fw.2 e) (hWA e)) pLo hpLo0 hpLo1

          rw [hPEq]; exact mul_le_mul_of_nonneg_left hWLe (Finset.prod_nonneg fun _ _ => hpLo0 _)
        have hStrip : (∑ fw ∈ I_diag, wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) ≤
            W_max * (∑ fw ∈ I_diag, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
            (hWtB fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1).2 (Finset.prod_nonneg fun _ _ => hpLo0 _)
        exact le_trans (le_trans h1 hStrip) (mul_le_mul_of_nonneg_left hZeroBundle.1 hW0)
      have hValSplit : (∑ fw ∈ I_all, wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) + E_diag' =
          ∑ f ∈ Base_all, wt f * ((∏ i ∈ r_tgt.template.nonRootPlacedSlots, pF f i) * (∏ e ∈ S1_tgt, wF f e)) := by
        have hDistEq : (∑ fw ∈ I_all, wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) =
            ∑ fw ∈ I_all, wt fw.1 * (∏ j ∈ P_new, pF fw.1 (midSlot j)) *
              (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) h) else 0) := by
          refine Finset.sum_congr rfl fun fw hfw => ?_
          have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
          have hfInj : Function.Injective fw.1 := (Finset.mem_filter.mp hfB).2.1
          have hwD := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).2
          have hwInj : Function.Injective fw.2 := (mem_distinctWitTuples_parts hwD).2
          have hwC : ∀ e, fw.2 e ∈ candWit fw.1 e := Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts hwD).1
          rcases (Finset.mem_filter.mp hfw).2 with ⟨_, hWA⟩
          rw [mul_assoc]; congr 1
          have hPtNeW : ∀ j ∈ P_new, ∀ e : Fin m_l1, Sum.inl (fw.1 (midSlot j)) ≠ fw.2 e := fun j hj e hEq => by
            have hMem := hwC e; rw [← hEq] at hMem
            rcases Finset.mem_union.mp hMem with hR | hV
            · rcases Finset.mem_image.mp hR with ⟨u, hu, huEq⟩; have huEq' := Sum.inl.inj huEq; subst huEq'
              have hSlotNe : midSlot j ≠ s1Slot e := fun h => by
                have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e).1).1).2
                rw [← h, Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp hj).2.1] at hF; cases hF
              exact notMem_band1LineOfPtDir_of_height_gt (s1Dir e) (fw.1 (s1Slot e)) (fw.1 (midSlot j))
                ((Finset.mem_filter.mp hfB).2.2.2.2.1 _ _ hSlotNe.symm) (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).1
            · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
          let S_p := P_new.attach.image fun j => loPtCoord spec st₀ m₁ A_win false (fw.1 (midSlot j.1)) (hNewInAO fw.1 hfB j.1 j.2)
          let S_w := (Finset.univ : Finset (Fin m_l1)).image fun e => loWitCoord spec st₀ m₁ A_win false (fw.2 e) (hWA e)
          have hEqEd : seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2 = S_p ∪ S_w := by
            ext a; unfold seqGridLoBaseEdge; dsimp only [S_p, S_w]
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
            constructor
            · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
              · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
                refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]
              · right; refine ⟨e, ?_⟩; rw [dif_pos heA]
            · rintro (⟨j, rfl⟩ | ⟨e, rfl⟩)
              · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hNewInAO fw.1 hfB j.1 j.2, ?_⟩; rw [dif_pos (hNewInAO fw.1 hfB j.1 j.2)]
              · right; refine ⟨e, hWA e, ?_⟩; rw [dif_pos (hWA e)]
          have hDisjSW : Disjoint S_p S_w := Finset.disjoint_left.mpr fun a ha1 ha2 => by
            dsimp only [S_p] at ha1; dsimp only [S_w] at ha2; rcases Finset.mem_image.mp ha1 with ⟨j, _, rfl⟩; rcases Finset.mem_image.mp ha2 with ⟨e, _, hEq⟩
            exact loPtCoord_ne_loWitCoord _ _ (hPtNeW j.1 j.2 e) hEq.symm
          rw [hEqEd, Finset.prod_union hDisjSW]
          congr 1
          · dsimp only [S_p]
            rw [Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (loPtCoord_injective _ _ h).2)))]
            rw [← Finset.prod_attach P_new]
            exact Finset.prod_congr rfl fun j _ => by dsimp [pF]; rw [dif_pos (hNewInAO fw.1 hfB j.1 j.2)]
          · rw [Finset.prod_image (fun e₁ _ e₂ _ h => hwInj (loWitCoord_injective _ _ h).2)]
            exact Finset.prod_congr rfl fun e _ => by rw [dif_pos (hWA e)]
        rw [hDistEq]
        have hDisjDD : Disjoint I_all I_diag := Finset.disjoint_left.mpr fun fw h1 h2 =>
          (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h2).1).2).2
            (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp h1).1).2).2
        have hUnionDD : I_all ∪ I_diag = Base_all.sigma fun f => Fintype.piFinset fun e : Fin m_l1 => (candWit f e).filter (seqGridWitActive spec st₀ A_win) := by
          ext fw; simp only [Finset.mem_union, I_all, I_diag, Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, Finset.mem_image]
          constructor
          · rintro (⟨⟨hfB, hw, _⟩, _, hWA⟩ | ⟨⟨hfB, hw, _⟩, _, hWA⟩) <;> exact ⟨hfB, fun e => ⟨hw e, hWA e⟩⟩
          · rintro ⟨hfB, hw⟩
            have hPA : ∀ u, (∃ j ∈ P_new, fw.1 (midSlot j) = u) → u ∈ seqGridActiveOpen spec st₀ A_win := by rintro _ ⟨j, hj, rfl⟩; exact hNewInAO fw.1 hfB j hj
            by_cases hInj : Function.Injective fw.2
            · exact Or.inl ⟨⟨hfB, fun e => (hw e).1, hInj⟩, hPA, fun e => (hw e).2⟩
            · exact Or.inr ⟨⟨hfB, fun e => (hw e).1, hInj⟩, hPA, fun e => (hw e).2⟩
        rw [← Finset.sum_union hDisjDD, hUnionDD, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun f _ => ?_
        dsimp only
        refine (Finset.mul_sum
          (Fintype.piFinset fun e : Fin m_l1 => (candWit f e).filter (seqGridWitActive spec st₀ A_win))
          (fun s => ∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (s e) then pLo (loWitCoord spec st₀ m₁ A_win false (s e) h) else 0)
          (wt f * (∏ j ∈ P_new, pF f (midSlot j)))).symm.trans ?_
        rw [mul_assoc (wt f)]
        refine congrArg (fun x : ℝ => wt f * x) (congrArg₂ (fun x y : ℝ => x * y) ?_ ?_)
        · rw [hPlEq, hPoldEmp, Finset.empty_union]; symm
          exact (Finset.prod_congr (by ext i; simp only [Finset.mem_image]) fun _ _ => rfl).trans
            (Finset.prod_image (s := P_new) (f := pF f) (g := midSlot (m := r_tgt.pathLen)) (fun _ _ _ _ h => hMidInj h))
        · rw [(Finset.prod_univ_sum (fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win))
            (fun _ w => if h : seqGridWitActive spec st₀ A_win w then pLo (loWitCoord spec st₀ m₁ A_win false w h) else 0)).symm]
          rw [← Finset.prod_attach S1_tgt]
          refine Fintype.prod_equiv eS1 _ _ fun e => ?_
          dsimp only [wF, candWit, s1Slot, s1Dir]
          rw [← Finset.sum_attach ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (eS1 e).1.2 (f (eS1 e).1.1)) {f (eS1 e).1.1}).filter (seqGridWitActive spec st₀ A_win))]
          exact Finset.sum_congr rfl fun w _ => dif_pos (Finset.mem_filter.mp w.2).2
      have hkDiv : (k : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
        have hkLeMhi : k ≤ m_hi := by dsimp [m₁] at hm₁LeMhi; omega
        have h1 : (k : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr hkLeMhi) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
        rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne']; simpa [sub_eq_add_neg, add_comm] using h1
      have hB0Close : ∀ i ∈ r_tgt.template.nonRootOpenSlots, ∀ d_i : PaperBand1DirIdx p.R0, r_tgt.template.sig i d_i = false →
          1 - ε_win ≤ band1Beta0Step M_dir n k d_i.1 ((band3RegionResCell (r_tgt.template.region i)).band1Band d_i) := fun i _ d_i _ => by
        set Λ := band1CumLoadStep M_dir n k d_i.1 ((band3RegionResCell (r_tgt.template.region i)).band1Band d_i)
        have hΛ0 : 0 ≤ Λ := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
        have hΛCap : Λ ≤ 2 - 0.45 * certEpsDir := hBetaCap k hkLeN d_i _
        have hCapEq : band1Cap (band1ParamOfLoad Λ) = 2 - Λ := band1Cap_band1ParamOfLoad hΛ0 (by unfold certEpsDir at hΛCap; linarith only [hΛCap])
        have hSum : beta0Of (band1ParamOfLoad Λ) + betaTotOf (band1ParamOfLoad Λ) = 2 - Λ := by unfold band1Cap at hCapEq; unfold beta0Of betaTotOf; linarith only [hCapEq]
        have hTot1 : betaTotOf (band1ParamOfLoad Λ) ≤ 1 := betaTotOf_band1ParamOfLoad_le_one Λ
        have hΛLe : Λ ≤ certMaxStageRate * ((k : ℝ) / (n : ℝ)) := by
          dsimp only [Λ]; unfold band1CumLoadStep band1CumLoadStepGen
          calc _ ≤ (1 / (n : ℝ)) * ∑ _j ∈ Finset.range k, certMaxStageRate := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => band1TildeLambda_le_certMaxStageRate M_dir _ _ _) (div_nonneg zero_le_one hnPos.le)
            _ = certMaxStageRate * ((k : ℝ) / (n : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        have hΛEps : Λ ≤ ε_win := by
          have hQ := hNqsl n hnQsl
          have h1 : certMaxStageRate ≤ (n : ℝ) ^ δ := by
            have hC : certMaxStageRate ≤ C_qsl_b + 1 := by
              dsimp only [C_qsl_b]
              unfold certAlphaDiscDerivMax certAlphaDiscStepLip
              have h20 : 0 ≤ 20 * p.C0 * p.uMax * p.eta1 :=
                mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) (zero_le_one.trans p.huMax_ge1)) p.eta1_pos.le
              linarith only [h20]
            exact le_trans (le_mul_of_one_le_right certMaxStageRate_pos.le (one_le_pow₀ hLogGe1)) (le_trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) hQ)
          have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
          exact le_trans hΛLe (le_trans (mul_le_mul_of_nonneg_left hkDiv certMaxStageRate_pos.le) (le_trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPos.le _)) h2.le))
        change 1 - ε_win ≤ beta0Of (band1ParamOfLoad Λ); linarith only [hSum, hTot1, hΛEps]
      have hQSlClose : ∀ i ∈ r_tgt.template.nonRootOpenSlots, 1 - ε_win ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_tgt.template.region i)) := fun i _ => by
        have hW := concreteQSlHat_window_lower hn3 p.R0 M_dir RB2 p.C0 p.uMax p.eta1 0 k (by simpa using hkLeN) (band3RegionResCell (r_tgt.template.region i))
        change Real.exp (-((k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))))) *
            concreteQSlCell hn M_dir RB2 0 (band3RegionResCell (r_tgt.template.region i)) ≤
            concreteQSlCell hn M_dir RB2 (0 + k) (band3RegionResCell (r_tgt.template.region i)) at hW
        rw [zero_add, concreteQSlCell_zero_eq_one hn M_dir RB2, mul_one] at hW
        have hExp : 1 - (k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤
            Real.exp (-((k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))))) := by
          linarith only [Real.add_one_le_exp (-((k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)))))]
        have hSmall : (k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤ ε_win := by
          have hQ := hNqsl n hnQsl
          have hBLe : 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ C_qsl_b := by
            dsimp [C_qsl_b]
            linarith only [div_le_self hStepLip0 (by linarith only [hn1] : (1 : ℝ) ≤ 2 * (n : ℝ)), certMaxStageRate_pos]
          have hCLe : C_qsl_b * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
            exact le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) (by nlinarith only [hLogGe1] : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2) hLogPos.le (add_nonneg hCqslB0 zero_le_one)) hQ
          have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
          calc _ = (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * Real.log (n : ℝ) * ((k : ℝ) / (n : ℝ)) := by ring
            _ ≤ (C_qsl_b * Real.log (n : ℝ)) * (n : ℝ) ^ (-γ) := mul_le_mul (mul_le_mul_of_nonneg_right hBLe hLogPos.le) hkDiv (div_nonneg (Nat.cast_nonneg _) hnPos.le) (mul_nonneg hCqslB0 hLogPos.le)
            _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_right hCLe (Real.rpow_nonneg hnPos.le _)
            _ = ε_win := h2
        exact le_trans (by linarith only [hSmall]) (le_trans hExp hW)
      have hBndMM := hNmm n hnMm
      have hQ0_mm : (0 : ℝ) ≤ ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) :=
        add_nonneg (add_nonneg (mul_nonneg (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_one) (Nat.cast_nonneg _)) (mul_nonneg zero_le_two (Nat.cast_nonneg _))) zero_le_one
      have hM1 : (q.Mfac : ℝ) * (10 * ε_win) ≤ 1 / 4 := by
        have hC : 40 * (q.Mfac : ℝ) ≤ C_mm := by
          dsimp only [C_mm]
          linarith only [hCmmT1_0, hCmmT2_0, hQ0_mm]
        have h1 : 40 * (q.Mfac : ℝ) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (one_le_pow₀ hLogGe1)) (le_trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) hBndMM)
        have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
        rw [hEq, show (q.Mfac : ℝ) * (10 * (1 / (n : ℝ) ^ δ)) = (10 * (q.Mfac : ℝ)) / (n : ℝ) ^ δ by ring, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h1]
      have hM2 : ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win ≤ 1 / 4 := by
        have hC : 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) ≤ C_mm := by
          dsimp only [C_mm]; have hM0 : (0 : ℝ) ≤ (q.Mfac : ℝ) := Nat.cast_nonneg _
          linarith only [hCmmT1_0, hCmmT2_0, hM0, hQ0_mm]
        have h1 : 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) hQ0_mm) (one_le_pow₀ hLogGe1)) (le_trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) hBndMM)
        have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
        rw [hEq, mul_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h1]
      have hMM := stkRes_weighted_k0_zero_mean_match hn3 hm q hQD r_tgt Base_all Finset.Subset.rfl wt hW0 hWtB
        (ε_m := 10 * ε_win) (δ_b0 := ε_win) (mul_nonneg (by norm_num) hEps0_lo) hM1 hEps0_lo hM2
        hB0Close hQSlClose
        (∑ fw ∈ I_all, wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a)
        E_diag' 0 v_center (C_bj * (1 / (RB2 : ℝ)) * V_ref)
        (Finset.sum_nonneg fun fw hfw => mul_nonneg (mul_nonneg (hWtB fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1).1 (Finset.prod_nonneg fun j _ => lo_dite_nonneg fun _ => hpLo0 _)) (Finset.prod_nonneg fun _ _ => lo_dite_nonneg fun _ => hpLo0 _))
        le_rfl (mul_nonneg (mul_nonneg hCbj (one_div_nonneg.mpr (Nat.cast_nonneg _))) hVref0) ⟨pF, wF, hValSplit, hPfB, hWfB⟩ (by
          have hEmp : stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt \ Base_all = ∅ := Finset.sdiff_self _
          erw [hEmp, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul, mul_zero]) (hJoinZero hk0Z)
      have hLin64 : (4 * (q.Mfac : ℝ) * (10 * ε_win) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win)) * (W_max * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_tgt k) ≤ (1 / 64 : ℝ) * G := by
        have hLLog : egloL n ≤ (Real.log (n : ℝ)) ^ 2 := by have hSq := egloL_sq_eq_log hn; nlinarith only [hSq, hLGe1, hLogGe1]
        have hC : 64 * C_wt_l * (40 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ))) / c_step_g ≤ C_mm := by
          dsimp [C_mm]
          have hA : 40 * (q.Mfac : ℝ) ≤ 40 * (q.Mfac : ℝ) * (C_e0 + 1) :=
            le_mul_of_one_le_right (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (le_add_of_nonneg_left hCe00_lo)
          have hB' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans (add_le_add hA (le_refl (4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)))) (le_add_of_nonneg_right zero_le_one)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) hCwtl0_lo)) hcStepPos.le
          linarith only [hB', hCmmT2_0, hCmmT3_0]
        have h1 : 64 * C_wt_l * (40 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ))) / c_step_g * egloL n ≤ (n : ℝ) ^ δ :=
          le_trans (mul_le_mul hC hLLog hLPos.le hCmmPos) hBndMM
        have hFrac : (40 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ))) * ε_win * (C_wt_l * egloL n / c_step_g) ≤ 1 / 64 := by
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, lo_lin64_frac1, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
          exact lo_div64_of_64 ((lo_lin64_frac2 _ _ _ _).trans_le h1)
        rw [hVtgtEq]
        calc _ = ((40 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ))) * ε_win) * (W_max * V_tgt) := lo_lin64_eq _ _ _ _ _
          _ ≤ ((40 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ))) * ε_win) * ((C_wt_l * egloL n / c_step_g) * G) := mul_le_mul_of_nonneg_left hWtVtgtToG (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (mul_nonneg (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_one) (Nat.cast_nonneg _)) (mul_nonneg zero_le_two (Nat.cast_nonneg _))) zero_le_one))) hEps0_lo)
          _ = ((40 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ))) * ε_win * (C_wt_l * egloL n / c_step_g)) * G := (mul_assoc _ _ G).symm
          _ ≤ (1 / 64 : ℝ) * G := mul_le_mul_of_nonneg_right hFrac hGPos
      have hJoin64 : C_bj * (1 / (RB2 : ℝ)) * V_ref ≤ (1 / 64 : ℝ) * G := by
        have hBj := hNbj n hnBj; rw [pow_one] at hBj
        have hBj0 : 0 ≤ 128 * C_bj / c_step_g := div_nonneg (mul_nonneg (by norm_num) hCbj) hcStepPos.le
        have hRB2Ge : (1 / 2 : ℝ) * (n : ℝ) ^ p.eta1 ≤ (RB2 : ℝ) := by
          have h2 : (2 : ℝ) ≤ (n : ℝ) ^ p.eta1 := le_trans (by linarith only [hBj0]) (le_trans (le_mul_of_one_le_right (add_nonneg hBj0 (by norm_num)) hLogGe1) hBj)
          have hF := (Nat.lt_floor_add_one ((n : ℝ) ^ p.eta1)).le; dsimp [RB2]; linarith only [h2, hF]
        have hL1 : egloL n ≤ Real.log (n : ℝ) := by have hSq := egloL_sq_eq_log hn; nlinarith only [hSq, hLGe1, hLogGe1]
        have h1 : 128 * C_bj / c_step_g * egloL n ≤ (n : ℝ) ^ p.eta1 :=
          le_trans (mul_le_mul (le_add_of_nonneg_right (by norm_num) : 128 * C_bj / c_step_g ≤ 128 * C_bj / c_step_g + 4) hL1 hLPos.le (add_nonneg hBj0 (by norm_num))) hBj
        have hFrac : C_bj * (1 / (RB2 : ℝ)) * (egloL n / c_step_g) ≤ 1 / 64 := by
          have hInv : 1 / (RB2 : ℝ) ≤ 2 / (n : ℝ) ^ p.eta1 := by
            rw [show 2 / (n : ℝ) ^ p.eta1 = 1 / ((1 / 2 : ℝ) * (n : ℝ) ^ p.eta1) by
              rw [div_eq_div_iff (Real.rpow_pos_of_pos hnPos _).ne' (mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos hnPos _).ne')]; ring]
            exact one_div_le_one_div_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos hnPos _)) hRB2Ge
          calc C_bj * (1 / (RB2 : ℝ)) * (egloL n / c_step_g)
              ≤ C_bj * (2 / (n : ℝ) ^ p.eta1) * (egloL n / c_step_g) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInv hCbj) (div_nonneg hLPos.le hcStepPos.le)
            _ = (2 * C_bj / c_step_g * egloL n) / (n : ℝ) ^ p.eta1 := by ring
            _ ≤ 1 / 64 := stkDev_join_rescale (Real.rpow_pos_of_pos hnPos _) h1
        calc C_bj * (1 / (RB2 : ℝ)) * V_ref ≤ C_bj * (1 / (RB2 : ℝ)) * ((egloL n / c_step_g) * G) := mul_le_mul_of_nonneg_left hVrefToG (mul_nonneg hCbj (div_nonneg zero_le_one (Nat.cast_nonneg _)))
          _ = (C_bj * (1 / (RB2 : ℝ)) * (egloL n / c_step_g)) * G := (mul_assoc _ _ G).symm
          _ ≤ (1 / 64 : ℝ) * G := mul_le_mul_of_nonneg_right hFrac hGPos
      have hSplitGoodBad : (∑ fw ∈ I_all, wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) =
          (∑ fw ∈ I_good, wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) +
          (∑ fw ∈ I_all.filter (fun fw => IsStkBaseBad st₀ P_new fw.1), wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) := by
        have hEqG : I_good = I_all.filter fun fw => ¬ IsStkBaseBad st₀ P_new fw.1 := by
          ext fw; simp only [I_good, I_all, Base_good, Finset.mem_filter, Finset.mem_sigma]
          exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩, fun ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
        exact (Finset.sum_filter_add_sum_filter_not I_all (fun fw => IsStkBaseBad st₀ P_new fw.1) _).symm.trans (by rw [add_comm]; exact congrArg (· + _) (Finset.sum_congr hEqG.symm fun _ _ => rfl))
      have hBadLe : (∑ fw ∈ I_all.filter (fun fw => IsStkBaseBad st₀ P_new fw.1), wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) ≤ (1 / 64 : ℝ) * G := by
        have hStrip : (∑ fw ∈ I_all.filter (fun fw => IsStkBaseBad st₀ P_new fw.1), wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) ≤ W_max * (∑ fw ∈ I_all.filter (fun fw => IsStkBaseBad st₀ P_new fw.1), ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
            (hWtB fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1).2 (Finset.prod_nonneg fun _ _ => hpLo0 _)
        exact le_trans hStrip (le_trans (mul_le_mul_of_nonneg_left (le_trans hPin7All hBadSav) hW0) hWtSavG64)
      have hBad0 : 0 ≤ ∑ fw ∈ I_all.filter (fun fw => IsStkBaseBad st₀ P_new fw.1), wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a :=
        Finset.sum_nonneg fun fw hfw => mul_nonneg (hWtB fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1).1 (Finset.prod_nonneg fun _ _ => hpLo0 _)
      have hEdiag64 : E_diag' ≤ (1 / 64 : ℝ) * G := le_trans hEdiag'Le (le_trans ((mul_left_comm W_max ((q.Mfac : ℝ) ^ q.Mfac) S_sav_g).le.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mul_nonneg hW0 hSavG0))) hWtSavTo64)
      exact lo_mean0_abs hMM hLin64 hBadLe hBad0 hEdiag64 hJoin64 hSplitGoodBad hGPos
    have hIgoodSub : I_good ⊆ I_all := fun fw hfw => by
      rcases Finset.mem_filter.mp hfw with ⟨hSig, hA⟩; rcases Finset.mem_sigma.mp hSig with ⟨hfG, hw⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨(Finset.mem_filter.mp hfG).1, hw⟩, hA⟩
    exact hBuild9 s1Slot s1Dir hS1Mem hS1Inj hS1Zero (fun h => absurd hk0Z h) Base_good hBgSub
      (fun h => absurd hk0Z h) (fun e f hf => hWitSumLoAll e f (Finset.mem_filter.mp hf).1)
      (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hIgoodSub fun _ _ _ => Finset.prod_nonneg fun _ _ => hpLo0 _) hBase0All)
      hMeanGood0
      (fun e₀ I_sub hS hR hU => hZeroBundle.2 e₀ I_sub (Finset.Subset.trans hS hIgoodSub) hR hU)
  · -- **BRANCH 2: `k₀ > 0` (`m_l1 = 0`, `Base_k0` filtered by `¬ IsStkBaseBad`, ZERO `hTrack0` needed!)**
    have hk0Pos : 0 < k₀ := Nat.pos_of_ne_zero hk0Z
    have hPlRefNE : r_ref.template.nonRootPlacedSlots.Nonempty := by
      by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have : k₀ = 0 := by dsimp [k₀]; unfold stkResK0; rw [hEmp]; simp
      omega
    obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup r_ref.template.nonRootPlacedSlots hPlRefNE
      (fun i => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r_ref.template.region i)))
    have hk0GeDiv : n / certMassDen ≤ k₀ := by
      have hPos : 0 < paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r_ref.template.region iStar)) := by rw [← hSup]; exact hk0Pos
      exact (stage_entryTick_ge_div_of_pos (n := n) _ (hElig.2.2 iStar hiStar).1 hPos).trans_eq hSup.symm
    have hOldFrozen : ∀ j ∈ P_old,
        paperRefinedCellExitTick n p.R0 (band3RegionResCell (r_tgt.template.region (midSlot j))) ≤ k₀ ∧
        1 / (20000 * (certMassDen : ℝ)) ≤ concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j))) := fun j hj => by
      have hjT := (Finset.mem_filter.mp hj).2.1
      have hjLt := (Finset.mem_filter.mp hj).2.2
      have hjPl : midSlot j ∈ r_tgt.template.nonRootPlacedSlots :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT⟩, by simp [midSlot]⟩
      have hG := hTgtPlGood (midSlot j) hjPl
      have hFr := concreteRhoCell_frozen_of_lt_entryTick hnDen hG.1 (hElig.2.2 iStar hiStar).1 hG.2.1 (by rw [← hSup]; exact hjLt)
      exact ⟨(by have h := hFr.1; rwa [← hSup] at h), hFr.2 k (by rw [← hSup]; exact hk0Lt.le) hkLeN⟩
    have hOldGe : ∀ j ∈ P_old, c_old ≤ concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j))) := fun j hj =>
      le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (hOldFrozen j hj).2
    have hS1Ge : ∀ e ∈ S1_tgt, c_old ≤ concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region e.1)) e.2 := fun e _ => by
      have hB1 := (concreteBeta1Cell_bounds hn hM hDiv80k hMSize hSn hkLeN (band3RegionResCell (r_tgt.template.region e.1)) e.2).1
      have hDivLo : (n : ℝ) / (2 * (certMassDen : ℝ)) ≤ ((n / certMassDen : ℕ) : ℝ) := by
        have h1 : n - certMassDen ≤ (n / certMassDen) * certMassDen := by
          have hDM := Nat.div_add_mod n certMassDen; rw [mul_comm] at hDM; have hML := Nat.mod_lt n (by unfold certMassDen; omega : 0 < certMassDen); omega
        have h2 : (n : ℝ) - (certMassDen : ℝ) ≤ ((n / certMassDen : ℕ) : ℝ) * (certMassDen : ℝ) := by
          have hSub : ((n - certMassDen : ℕ) : ℝ) = (n : ℝ) - (certMassDen : ℝ) := Nat.cast_sub (by omega)
          rw [← hSub]; exact_mod_cast h1
        have hnGe2 : 2 * (certMassDen : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnDen
        rw [div_le_iff₀ (mul_pos zero_lt_two hCertMassDenPos)]; linarith only [h2,hnGe2]
      have hkFrac : 1 / (2 * (certMassDen : ℝ)) ≤ (k : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos zero_lt_two hCertMassDenPos) hnPos]
        have hLe : ((n / certMassDen : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
        have hM := mul_le_mul_of_nonneg_right hDivLo (mul_nonneg zero_le_two hCertMassDenPos.le)
        have hEq : (n : ℝ) / (2 * (certMassDen : ℝ)) * (2 * (certMassDen : ℝ)) = (n : ℝ) := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hCertMassDenPos.ne')
        rw [one_mul]
        exact hEq.symm.trans_le (hM.trans (mul_le_mul_of_nonneg_right hLe (mul_nonneg zero_le_two hCertMassDenPos.le)))
      exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (le_trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hkFrac certBeta1LoConst_pos.le) hB1)
    let Base_all := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).filter fun f =>
      ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r_tgt.pathLen)), IsSlotActiveAt st₀ P_old i (f i)
    let Base_k0 := Base_all.filter fun f => ∀ i ∈ r_tgt.template.nonRootOpenSlots, siteStateSig st₀ (f i) = r_tgt.template.sig i
    let Base_good := Base_k0.filter fun f => ¬ IsStkBaseBad st₀ P_new f
    have hBk0Sub : Base_k0 ⊆ Base_all := Finset.filter_subset _ _
    have hBgSub : Base_good ⊆ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r_tgt.pathLen)), IsSlotActiveAt st₀ P_old i (f i)) ∧ ¬ IsStkBaseBad st₀ P_new f := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfK, hNB⟩; rcases Finset.mem_filter.mp (hBk0Sub hfK) with ⟨hG, hA⟩
      exact Finset.mem_filter.mpr ⟨hG, hA, hNB⟩
    have hPin7K0 := (stkRes_lo_pin_bundle hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN hm hmRB2LeN hRB219 hCstk10_lo
      q hQD hk0LtN.le hInv0 hDisj0 hHS0 hStk1_0 hPre0 hNotHaz0 (fun c hL hEx => hQSlLo c hL k₀ hEx)
      hMomMicro hMomBdy hQSlWinK r_tgt hRoot0 P_old P_new hPartP hDisjP hLive A_win
      (m_l1 := 0) Fin.elim0 Fin.elim0 (fun e => Fin.elim0 e) (fun a => Fin.elim0 a)
      Base_k0 hBk0Sub pLo hpLo0 (le_trans (by norm_num) (le_max_left 2 _)) hBinv1 hPtFacLo (fun e => Fin.elim0 e) hInvTgt).2.2.2.2.2.2
    let pFac : Fin r_tgt.pathLen → ℝ := fun j =>
      if hj : j ∈ P_new then 1 - (1 - p_c ⟨band3RegionResCell (r_tgt.template.region (midSlot j)), (hPtApprox j hj).choose⟩) ^
        (L_lo ⟨band3RegionResCell (r_tgt.template.region (midSlot j)), (hPtApprox j hj).choose⟩) else 1
    let candWit0 := fun (_ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (e : Fin 0) =>
      seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (Fin.elim0 e) (Fin.elim0 e)) {Fin.elim0 e}
    let I_k0 := (Base_k0.sigma fun f => distinctWitTuples (candWit0 f)).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_good := (Base_good.sigma fun f => distinctWitTuples (candWit0 f)).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e))
    have hNewAO : ∀ f ∈ Base_k0, ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win := fun f hf j hj => by
      have hfAll := hBk0Sub hf
      have hAct := (Finset.mem_filter.mp hfAll).2 (midSlot j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], fun _ h => absurd h (Finset.notMem_empty _)⟩)
      dsimp only [IsSlotActiveAt] at hAct
      rw [if_neg (fun ⟨j', hj', hEq⟩ => Finset.disjoint_left.mp hDisjP hj' (hMidInj hEq ▸ hj))] at hAct
      exact Finset.mem_biUnion.mpr ⟨_, (hPtApprox j hj).choose,
        Finset.mem_inter.mpr ⟨hAct, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp (Finset.mem_filter.mp hfAll).1).2.2.2.1 (midSlot j) (by simp [midSlot]))⟩⟩
    have hPerK0 : ∀ f ∈ Base_k0, (∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => f (midSlot j)) Fin.elim0, pLo a) = ∏ j ∈ P_new, pFac j := fun f hf => by
      have hfG := (Finset.mem_filter.mp (hBk0Sub hf)).1
      have hfInj : Function.Injective f := (Finset.mem_filter.mp hfG).2.1
      have hEdEq : seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => f (midSlot j)) Fin.elim0 =
          P_new.attach.image (fun j => loPtCoord spec st₀ m₁ A_win false (f (midSlot j.1)) (hNewAO f hf j.1 j.2)) := by
        ext a; unfold seqGridLoBaseEdge
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ, IsEmpty.exists_iff, or_false]
        constructor
        · rintro ⟨u, huA, rfl⟩; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
          refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]
        · rintro ⟨j, rfl⟩; refine ⟨⟨f (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hNewAO f hf j.1 j.2, ?_⟩
          rw [dif_pos (hNewAO f hf j.1 j.2)]
      rw [hEdEq, Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (loPtCoord_injective _ _ h).2)))]
      rw [← Finset.prod_attach P_new]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hAct := (Finset.mem_filter.mp (hBk0Sub hf)).2 (midSlot j.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], fun _ h => absurd h (Finset.notMem_empty _)⟩)
      dsimp only [IsSlotActiveAt] at hAct
      rw [if_neg (fun ⟨j', hj', hEq⟩ => Finset.disjoint_left.mp hDisjP hj' (hMidInj hEq ▸ j.2))] at hAct
      have hxF := Finset.mem_inter.mpr ⟨hAct, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j.1) (by simp [midSlot]))⟩
      dsimp only [pLo]; rw [pLo_loPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi false ⟨_, (hPtApprox j.1 j.2).choose⟩ _ hxF (hNewAO f hf j.1 j.2)]
      dsimp only [pFac]; rw [dif_pos j.2]; rfl
    have hBijK0 : I_k0 = Base_k0.image (fun f => (⟨f, Fin.elim0⟩ : Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin 0 → _)) := by
      ext fw; simp only [I_k0, distinctWitTuples, Finset.mem_filter, Finset.mem_sigma, Finset.mem_image, Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨hf, _⟩, _⟩; exact ⟨fw.1, hf, Sigma.ext rfl (heq_of_eq (funext fun e => Fin.elim0 e))⟩
      · rintro ⟨f, hf, rfl⟩
        exact ⟨⟨hf, fun e => Fin.elim0 e, fun a => Fin.elim0 a⟩,
          fun u ⟨j, hj, hEq⟩ => by rw [← hEq]; exact hNewAO f hf j hj, fun e => Fin.elim0 e⟩
    have hVk0EqUnwt : (∑ fw ∈ I_k0, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) =
        (Base_k0.card : ℝ) * ∏ j ∈ P_new, pFac j := by
      refine ((Finset.sum_congr hBijK0 fun _ _ => rfl).trans (Finset.sum_image (g := fun f => (⟨f, Fin.elim0⟩ : Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)) (fun _ _ _ _ h => congrArg Sigma.fst h))).trans ?_
      exact (Finset.sum_congr rfl fun f hf => hPerK0 f hf).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    have hVk0EqWt : (∑ fw ∈ I_k0, wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) =
        ∑ f ∈ Base_k0, wt f * (∏ j ∈ P_new, pFac j) := by
      refine ((Finset.sum_congr hBijK0 fun _ _ => rfl).trans (Finset.sum_image (g := fun f => (⟨f, Fin.elim0⟩ : Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)) (fun _ _ _ _ h => congrArg Sigma.fst h))).trans ?_
      exact Finset.sum_congr rfl fun f hf => by rw [hPerK0 f hf]
    have hUnpBase := stk_base_unpinned_expect_le (k₀ := k₀) (k_eval := k) hn3 hm hCstkAll0_lo q hQD
      hStk0 hQSlWinK r_tgt hGoodTgt.2 hRoot0 P_old P_new hPartP hDisjP
      (fun i hi hNO => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, fun j hj => absurd hj (Finset.notMem_empty j)⟩) hNO)
      Base_k0 (fun f hf => by rcases Finset.mem_filter.mp (hBk0Sub hf) with ⟨hG, hA⟩; exact Finset.mem_filter.mpr ⟨hG, fun i hi => hA i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, fun j hj => absurd hj (Finset.notMem_empty j)⟩)⟩)
      (K_fac := K_fac) (le_trans (by norm_num) (le_max_left 2 _)) hcOldPos (min_le_left _ _) hOldGe (fun i hi d hd => hS1Ge ⟨i, d⟩ (Finset.mem_sigma.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩))
    have hIdealLeKFac : ∀ j ∈ P_new, stkResIdealFac hn M_dir RB2 r_tgt k₀ k j ≤
        K_fac * (concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r_tgt.template.region (midSlot j))) := fun j _ => by
      set c := band3RegionResCell (r_tgt.template.region (midSlot j))
      have hBetaProd : (0.225 * certEpsDir) ^ D ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d) := by
        rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
        exact Finset.prod_le_prod₀ (fun _ _ => hCertEpsDirPos.le) fun d _ =>
          betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) (hBetaCap k₀ hk0LtN.le d (c.band1Band d))
      have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c := Real.exp_pos _
      have hBtPos : 0 < (0.225 * certEpsDir) ^ D := pow_pos hCertEpsDirPos _
      have hKGe : 1 / ((0.225 * certEpsDir) ^ D) ≤ K_fac := le_trans (div_le_div_of_nonneg_right (by norm_num) hBtPos.le) (le_max_right _ _)
      unfold stkResIdealFac
      calc (concreteRhoCell n k c / (n : ℝ)) / ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c)
          ≤ (concreteRhoCell n k c / (n : ℝ)) / ((0.225 * certEpsDir) ^ D * concreteQSlCell hn M_dir RB2 k₀ c) :=
            div_le_div_of_nonneg_left (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (mul_pos hBtPos hQPos) (mul_le_mul_of_nonneg_right hBetaProd hQPos.le)
        _ = (1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := lo_ideal_div _ _ _ _
        _ ≤ K_fac * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKGe (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) hQPos.le
    have hBase0K0 : (∑ fw ∈ I_k0, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) ≤ C_e0 * V_tgt := by
      rw [hVk0EqUnwt]
      have hProdLe : (∏ j ∈ P_new, pFac j) ≤ ∏ j ∈ P_new, K_fac * (concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r_tgt.template.region (midSlot j))) :=
        Finset.prod_le_prod₀ (fun j hj => by dsimp [pFac]; rw [dif_pos hj]; exact sub_nonneg.mpr (pow_le_one₀ (by linarith only [hpc1 ⟨_, (hPtApprox j hj).choose⟩]) (by linarith only [hpc0 ⟨_, (hPtApprox j hj).choose⟩]))) fun j hj => by
          dsimp only [pFac]; rw [dif_pos hj]
          have hU := (hPtApprox j hj).choose_spec.2
          set c := band3RegionResCell (r_tgt.template.region (midSlot j))
          have hBetaProd : (0.225 * certEpsDir) ^ D ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d) := by
            rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
            exact Finset.prod_le_prod₀ (fun _ _ => hCertEpsDirPos.le) fun d _ =>
              betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) (hBetaCap k₀ hk0LtN.le d (c.band1Band d))
          have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c := Real.exp_pos _
          have hBtPos : 0 < (0.225 * certEpsDir) ^ D := pow_pos hCertEpsDirPos _
          have hIdealLe : stkResIdealFac hn M_dir RB2 r_tgt k₀ k j ≤
              (1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by
            unfold stkResIdealFac
            calc _ ≤ (concreteRhoCell n k c / (n : ℝ)) / ((0.225 * certEpsDir) ^ D * concreteQSlCell hn M_dir RB2 k₀ c) :=
                  div_le_div_of_nonneg_left (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (mul_pos hBtPos hQPos) (mul_le_mul_of_nonneg_right hBetaProd hQPos.le)
              _ = _ := lo_ideal_div _ _ _ _
          calc _ ≤ (1 + 10 * ε_win) * stkResIdealFac hn M_dir RB2 r_tgt k₀ k j := hU
            _ ≤ 2 * ((1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c) :=
                mul_le_mul (by linarith only [hEpsSmall]) hIdealLe (by unfold stkResIdealFac; exact div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) hQPos.le)) (by norm_num)
            _ = (2 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by ring
            _ ≤ K_fac * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) hQPos.le
      exact le_trans (mul_le_mul_of_nonneg_left hProdLe (Nat.cast_nonneg _)) (le_trans hUnpBase (mul_le_mul_of_nonneg_right hCe0_geR hVtgt0))
    have hBaseK0IdealLe : (Base_k0.card : ℝ) * (∏ j ∈ P_new, stkResIdealFac hn M_dir RB2 r_tgt k₀ k j) ≤ C_e0 * V_tgt := by
      have hPLe : (∏ j ∈ P_new, stkResIdealFac hn M_dir RB2 r_tgt k₀ k j) ≤
          ∏ j ∈ P_new, K_fac * (concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j))) / (n : ℝ)) /
            concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r_tgt.template.region (midSlot j))) :=
        Finset.prod_le_prod₀ (fun j _ => by unfold stkResIdealFac; exact div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) (Real.exp_pos _).le)) hIdealLeKFac
      exact le_trans (mul_le_mul_of_nonneg_left hPLe (Nat.cast_nonneg _)) (le_trans hUnpBase (mul_le_mul_of_nonneg_right hCe0_geR hVtgt0))
    -- EXACT weighted `k₀ > 0` mean-match via `stkRes_weighted_k0_pos_mean_match` + `hPin7K0` (ZERO `hTrack0`!)
    have hMeanGoodPos : |(∑ fw ∈ I_good, wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) - v_center| ≤ (1 / 16 : ℝ) * G := by
      have hBndMM := hNmm n hnMm
      have hQ0_mm : (0 : ℝ) ≤ ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) :=
        add_nonneg (add_nonneg (mul_nonneg (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_one) (Nat.cast_nonneg _)) (mul_nonneg zero_le_two (Nat.cast_nonneg _))) zero_le_one
      have hM1 : (q.Mfac : ℝ) * (10 * ε_win) ≤ 1 / 4 := by
        have hC : 40 * (q.Mfac : ℝ) ≤ C_mm := by
          dsimp only [C_mm]
          linarith only [hCmmT1_0, hCmmT2_0, hQ0_mm]
        have h1 : 40 * (q.Mfac : ℝ) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (one_le_pow₀ hLogGe1)) (le_trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) hBndMM)
        have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
        rw [hEq, show (q.Mfac : ℝ) * (10 * (1 / (n : ℝ) ^ δ)) = (10 * (q.Mfac : ℝ)) / (n : ℝ) ^ δ by ring, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h1]
      have hCtrEq' : v_center = (∑ f ∈ Base_k0, wt f) * (∏ j ∈ P_new, stkResIdealFac hn M_dir RB2 r_tgt k₀ k j) := by
        have hC := hCenterPos hk0Z
        have hEqB : Base_k0 = (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).filter (fun f =>
            (∀ i : Fin (2 * r_tgt.pathLen + 1), i.1 ≠ 0 → IsSlotActiveAt st₀ (stkResPOld r_tgt k₀) i (f i)) ∧
            (∀ i ∈ r_tgt.template.nonRootOpenSlots, siteStateSig st₀ (f i) = r_tgt.template.sig i)) := by
          ext f; simp only [Base_k0, Base_all, Finset.mem_filter, walkFreeSlots, Finset.mem_univ, true_and, Finset.notMem_empty, false_implies, implies_true, and_true, P_old]; exact and_assoc
        rw [hEqB]; exact hC
      have hMM := stkRes_weighted_k0_pos_mean_match hn q r_tgt P_new Base_k0 Base_k0 Finset.Subset.rfl wt hW0
        (fun f hf => hWtB f (Finset.mem_filter.mp (hBk0Sub hf)).1)
        hEps0_lo hM1
        (∑ fw ∈ I_k0, wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a)
        0 v_center le_rfl hCtrEq' ⟨fun _ => pFac, hVk0EqWt, fun _ _ j hj => by dsimp only [pFac]; rw [dif_pos hj]; have hS := (hPtApprox j hj).choose_spec; dsimp only at hS; exact hS⟩ (by rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero])
      have hLLog : egloL n ≤ (Real.log (n : ℝ)) ^ 2 := by have hSq := egloL_sq_eq_log hn; nlinarith only [hSq, hLGe1, hLogGe1]
      have hC : 64 * C_wt_l * (20 * (q.Mfac : ℝ) * C_e0) / c_step_g ≤ C_mm := by
        dsimp [C_mm]
        have hA : 20 * (q.Mfac : ℝ) * C_e0 ≤ 40 * (q.Mfac : ℝ) * (C_e0 + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) (le_add_of_nonneg_right zero_le_one) hCe00_lo (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        have hB' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans hA (le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hQ0_mm)) (le_add_of_nonneg_right zero_le_one))) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) hCwtl0_lo)) hcStepPos.le
        linarith only [hB', hCmmT2_0, hCmmT3_0]
      have h1 : 64 * C_wt_l * (20 * (q.Mfac : ℝ) * C_e0) / c_step_g * egloL n ≤ (n : ℝ) ^ δ :=
        le_trans (mul_le_mul hC hLLog hLPos.le hCmmPos) hBndMM
      have hFrac : 20 * (q.Mfac : ℝ) * ε_win * C_e0 * (C_wt_l * egloL n / c_step_g) ≤ 1 / 64 := by
        have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
        rw [hEq, lo_vk0_frac1, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
        exact lo_div64_of_64 ((lo_lin64_frac2 _ _ _ _).trans_le h1)
      have hVk0Err : |(∑ fw ∈ I_k0, wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) - v_center| ≤ (1 / 64 : ℝ) * G := by
        calc _ ≤ 20 * (q.Mfac : ℝ) * ε_win * (W_max * ((Base_k0.card : ℝ) * (∏ j ∈ P_new, stkResIdealFac hn M_dir RB2 r_tgt k₀ k j))) := hMM.trans_eq (add_zero _)
          _ ≤ 20 * (q.Mfac : ℝ) * ε_win * (C_e0 * (W_max * V_tgt)) := by
              have hA := mul_le_mul_of_nonneg_left hBaseK0IdealLe hW0; exact mul_le_mul_of_nonneg_left (hA.trans_eq (mul_left_comm W_max C_e0 V_tgt)) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hEps0_lo)
          _ ≤ 20 * (q.Mfac : ℝ) * ε_win * (C_e0 * ((C_wt_l * egloL n / c_step_g) * G)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWtVtgtToG hCe00_lo) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hEps0_lo)
          _ = (20 * (q.Mfac : ℝ) * ε_win * C_e0 * (C_wt_l * egloL n / c_step_g)) * G := lo_vk0_eq _ _ _ _
          _ ≤ (1 / 64 : ℝ) * G := mul_le_mul_of_nonneg_right hFrac hGPos
      have hSplitGoodBad : (∑ fw ∈ I_k0, wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) =
          (∑ fw ∈ I_good, wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) +
          (∑ fw ∈ I_k0.filter (fun fw => IsStkBaseBad st₀ P_new fw.1), wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) := by
        have hEqG : I_good = I_k0.filter fun fw => ¬ IsStkBaseBad st₀ P_new fw.1 := by
          ext fw; simp only [I_good, I_k0, Base_good, Finset.mem_filter, Finset.mem_sigma]
          exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩, fun ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
        exact (Finset.sum_filter_add_sum_filter_not I_k0 (fun fw => IsStkBaseBad st₀ P_new fw.1) _).symm.trans (by rw [add_comm]; exact congrArg (· + _) (Finset.sum_congr hEqG.symm fun _ _ => rfl))
      have hBadLe : (∑ fw ∈ I_k0.filter (fun fw => IsStkBaseBad st₀ P_new fw.1), wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) ≤ (1 / 64 : ℝ) * G := by
        have hStrip : (∑ fw ∈ I_k0.filter (fun fw => IsStkBaseBad st₀ P_new fw.1), wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) ≤ W_max * (∑ fw ∈ I_k0.filter (fun fw => IsStkBaseBad st₀ P_new fw.1), ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
            (hWtB fw.1 (Finset.mem_filter.mp (hBk0Sub (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1)).1).2 (Finset.prod_nonneg fun _ _ => hpLo0 _)
        exact le_trans hStrip (le_trans (mul_le_mul_of_nonneg_left (le_trans hPin7K0 hBadSav) hW0) hWtSavG64)
      have hBad0 : 0 ≤ ∑ fw ∈ I_k0.filter (fun fw => IsStkBaseBad st₀ P_new fw.1), wt fw.1 * ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a :=
        Finset.sum_nonneg fun fw hfw => mul_nonneg (hWtB fw.1 (Finset.mem_filter.mp (hBk0Sub (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1)).1).1 (Finset.prod_nonneg fun _ _ => hpLo0 _)
      exact lo_meanPos_abs hVk0Err hBadLe hBad0 hSplitGoodBad hGPos
    have hIgoodSub : I_good ⊆ I_k0 := fun fw hfw => by
      rcases Finset.mem_filter.mp hfw with ⟨hSig, hA⟩; rcases Finset.mem_sigma.mp hSig with ⟨hfG, hw⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨(Finset.mem_filter.mp hfG).1, hw⟩, hA⟩
    exact hBuild9 (m_l1 := 0) Fin.elim0 Fin.elim0 (fun e => Fin.elim0 e) (fun a => Fin.elim0 a)
      (fun h => absurd h hk0Z) (fun _ => rfl) Base_good hBgSub
      (fun _ f hf => (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2) (fun e => Fin.elim0 e)
      (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hIgoodSub fun _ _ _ => Finset.prod_nonneg fun _ _ => hpLo0 _) hBase0K0)
      hMeanGoodPos (fun e₀ => Fin.elim0 e₀)

/-! ### 3d. Unified Weighted Late-Window (`k₁ < k ≤ k_act`) Full `SeqGrid` Discharge Wrapper -/

end NoThreeInLine.Closure
