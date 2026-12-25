/-
  NoThreeInLineCert/Soundness.lean
  Machine-checked Lean 4 soundness proofs (ZERO `sorry`, ZERO custom axioms!)
  for the Zero-Float Rational Interval-Arithmetic Certificate.
-/
import NoThreeInLine.Cert.Basic

namespace NoThreeInLineCert

/-! ### 1. Soundness of Exact Integer Ceiling Division -/

theorem ceilDiv_sound (n d : Nat) (hd : d > 0) : n ≤ ceilDiv n d * d := by
  unfold ceilDiv
  have h1 : d * ((n + d - 1) / d) + (n + d - 1) % d = n + d - 1 := Nat.div_add_mod (n + d - 1) d
  have h2 : (n + d - 1) / d * d = d * ((n + d - 1) / d) := Nat.mul_comm _ _
  have hmod : (n + d - 1) % d < d := Nat.mod_lt _ hd
  omega

/-! ### 2. Inductive Soundness of Dyadic Quadtree Covering (`QuadCert`) -/

/-- Exact rational point `(xNum / den, yNum / den)` belongs to the closed dyadic subcell
    `[a / (q * M), (a + 1) / (q * M)] × [b / (q * M), (b + 1) / (q * M)]`,
    expressed purely via cross-multiplication in `Nat` (zero division, zero floats!). -/
def InDyadicBox (M q a b xNum yNum den : Nat) : Prop :=
  a * den ≤ xNum * (q * M) ∧ xNum * (q * M) ≤ (a + 1) * den ∧
  b * den ≤ yNum * (q * M) ∧ yNum * (q * M) ≤ (b + 1) * den

/-- Every point in dyadic box `(q, a, b)` lies in at least one of its 4 dyadic children at `2 * q`. -/
theorem inDyadicBox_split {M q a b xNum yNum den : Nat}
    (h : InDyadicBox M q a b xNum yNum den) :
    InDyadicBox M (2 * q) (2 * a)     (2 * b)     xNum yNum den ∨
    InDyadicBox M (2 * q) (2 * a)     (2 * b + 1) xNum yNum den ∨
    InDyadicBox M (2 * q) (2 * a + 1) (2 * b)     xNum yNum den ∨
    InDyadicBox M (2 * q) (2 * a + 1) (2 * b + 1) xNum yNum den := by
  rcases h with ⟨hx1, hx2, hy1, hy2⟩
  have hq : xNum * (2 * q * M) = 2 * (xNum * (q * M)) := by
    have : 2 * q * M = 2 * (q * M) := Nat.mul_assoc 2 q M
    rw [this, Nat.mul_left_comm]
  have hqy : yNum * (2 * q * M) = 2 * (yNum * (q * M)) := by
    have : 2 * q * M = 2 * (q * M) := Nat.mul_assoc 2 q M
    rw [this, Nat.mul_left_comm]
  by_cases hxmid : xNum * (2 * q * M) ≤ (2 * a + 1) * den
  · by_cases hymid : yNum * (2 * q * M) ≤ (2 * b + 1) * den
    · left
      refine ⟨?_, hxmid, ?_, hymid⟩
      · rw [hq, Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hx1
      · rw [hqy, Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hy1
    · right; left
      refine ⟨?_, hxmid, ?_, ?_⟩
      · rw [hq, Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hx1
      · exact Nat.le_of_not_ge hymid
      · rw [hqy]
        have hstep : (2 * b + 1 + 1) * den = 2 * ((b + 1) * den) := by
          have : 2 * b + 1 + 1 = 2 * (b + 1) := by omega
          rw [this, Nat.mul_assoc]
        rw [hstep]; exact Nat.mul_le_mul_left 2 hy2
  · by_cases hymid : yNum * (2 * q * M) ≤ (2 * b + 1) * den
    · right; right; left
      refine ⟨Nat.le_of_not_ge hxmid, ?_, ?_, hymid⟩
      · rw [hq]
        have hstep : (2 * a + 1 + 1) * den = 2 * ((a + 1) * den) := by
          have : 2 * a + 1 + 1 = 2 * (a + 1) := by omega
          rw [this, Nat.mul_assoc]
        rw [hstep]; exact Nat.mul_le_mul_left 2 hx2
      · rw [hqy, Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hy1
    · right; right; right
      refine ⟨Nat.le_of_not_ge hxmid, ?_, Nat.le_of_not_ge hymid, ?_⟩
      · rw [hq]
        have hstep : (2 * a + 1 + 1) * den = 2 * ((a + 1) * den) := by
          have : 2 * a + 1 + 1 = 2 * (a + 1) := by omega
          rw [this, Nat.mul_assoc]
        rw [hstep]; exact Nat.mul_le_mul_left 2 hx2
      · rw [hqy]
        have hstep : (2 * b + 1 + 1) * den = 2 * ((b + 1) * den) := by
          have : 2 * b + 1 + 1 = 2 * (b + 1) := by omega
          rw [this, Nat.mul_assoc]
        rw [hstep]; exact Nat.mul_le_mul_left 2 hy2

/-- **QuadCert Inductive Covering Soundness Theorem**:
    If `checkQuadCert grid gridT M B q a b cert = true`, then EVERY rational point
    in the closed dyadic box `(M, q, a, b)` belongs to some certified leaf subcell `(q', a', b', nS)`
    satisfying the strict `< 1` integer inequality `checkAlphaStrictLT1 ... = true`. -/
theorem quadCert_sound (grid gridT : Array Nat) (M B : Nat) :
    ∀ (cert : QuadCert) (q a b xNum yNum den : Nat),
      checkQuadCert grid gridT M B q a b cert = true →
      InDyadicBox M q a b xNum yNum den →
      ∃ q' a' b' nS,
        InDyadicBox M q' a' b' xNum yNum den ∧
        checkAlphaStrictLT1 (exactSubcellSupAlphaInt grid gridT M B q' nS a' b') nS = true
  | .leaf nS, q, a, b, xNum, yNum, den, hOk, hIn =>
    ⟨q, a, b, nS, hIn, hOk⟩
  | .split c00 c01 c10 c11, q, a, b, xNum, yNum, den, hOk, hIn => by
    simp only [checkQuadCert, Bool.and_eq_true] at hOk
    rcases hOk with ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩
    rcases inDyadicBox_split hIn with h | h | h | h
    · exact quadCert_sound grid gridT M B c00 (2 * q) (2 * a) (2 * b) xNum yNum den h00 h
    · exact quadCert_sound grid gridT M B c01 (2 * q) (2 * a) (2 * b + 1) xNum yNum den h01 h
    · exact quadCert_sound grid gridT M B c10 (2 * q) (2 * a + 1) (2 * b) xNum yNum den h10 h
    · exact quadCert_sound grid gridT M B c11 (2 * q) (2 * a + 1) (2 * b + 1) xNum yNum den h11 h

/-! ### 3. Pure-Integer Homogeneous Margin Amplification Theorem -/

/-- Exact rational scaling theorem: multiplying any unscaled certificate passing
    `I > 3/2`, `rc < 2`, `sup alpha < 1` by the exact rational `c = 1999 / 2000`
    yields an explicit macroscopic margin `eps_0 = 3999 / 4000000 = 0.00099975` on `sup alpha`,
    while strictly preserving `I_scaled > 3/2` and `rc_scaled < 2`. -/
theorem homogeneous_scaling_margin_M400 :
    let M : Nat := 400
    let B : Nat := 10000
    let totalSum : Nat := 2401248911
    let maxRC : Nat := 7984011
    let cNum : Nat := 1999
    let cDen : Nat := 2000
    -- Unscaled checks
    (2 * totalSum > 3 * M * M * B) ∧
    (maxRC < 2 * M * B) ∧
    -- Scaled mass strictly > 3/2: I_sc = 4800096573089 / 3200000000000 = 1.500030179...
    (2 * (cNum * totalSum) > 3 * (cDen * M * M * B)) ∧
    -- Scaled row/col strictly < 2 - 499/100000: rc_sc = 1.995004749...
    (cNum * maxRC * 100000 < (2 * 100000 - 499) * (cDen * M * B)) ∧
    -- Explicit macroscopic blocking margin: (1999/2000)^2 = 3996001 / 4000000 < 1 - 999/1000000
    (cNum * cNum * 1000000 < (1000000 - 999) * (cDen * cDen)) := by
  decide

/-! ### 4. Kernel-Verified Exact Global, Phase-1 & Tightest-Leaf Checks for `cert_jensen_M400_g2.5_full_c992` -/

/-- Phase-1 Thin-Slice Analytic Bound (`K1 = 10000` slices on `[0, 150/400]` at `d1 = 19960/10000`):
    Verified directly in the Lean 4 kernel (`sup alpha <= 0.909427 < 1`). -/
theorem phase1_M400_kernel_verified :
    checkPhase1ThinSlice 400 10000 150 19960 = true := by
  decide

/-- Elementary logarithm justification for Phase-1 (`e^10 > 7^5 = 16807 > 10000 = K1`,
    using `e > 27/10 => e^2 > 729/100 > 7`): verified in the Lean 4 kernel. -/
theorem phase1_log_bound_elementary :
    (27 * 27 > 7 * 10 * 10) ∧ (7 ^ 5 > 10000) := by
  decide

/-- Globally tightest quadtree leaf across all 283,803 leaves of `cert_jensen_M400_g2.5_full_c992`
    (0-based Phase-2 stage index `370`, i.e. after adding the 371st of 594 Phase-2 batches;
    `q = 2`, `N_s = 1024`, subcell `(742, 729)`):
    verifies in the Lean kernel (`decide`) that `A_sub = 1684412402000684` satisfies the strict `< 1`
    threshold `6 * pi2LoDen * A_sub < pi2LoNum * 1024 * qScale^2`.
    (Recomputation of `pureSubcellSupAlpha = 1684412402000684` directly from the embedded stage-370
    grid is verified via `native_decide` in `Continuum.certM400_tightest_leaf_subcritical`.) -/
theorem tightest_leaf_M400_kernel_verified :
    checkAlphaStrictLT1 1684412402000684 1024 = true := by
  decide

/-- Exact directional capacity inequalities for `cert_M400_g2.5.txt` scaled by `c = 1999 / 2000`:
    - `r_inf = 1` (H/V): `maxRC = 7984011` => scaled load `< 2 - 499 / 100000`
    - `r_inf = 1` (diagonals ±1): `maxDiag = 5548019` => scaled load `< 2 - 613 / 1000`
    - `r_inf = 2` (slopes ±1/2, ±2): `maxHalfH = 7797896`, `maxHalfV = 6436942` => scaled load `< 1`
    - `r_inf = 3` (uniform peak bound): `maxCell = 42731` => scaled load `< 2 - 576 / 1000`
    - `r_inf = 18` (Band-2 Riccati threshold): `maxCell = 42731` => scaled load `< 1 / 4`! -/
theorem directional_capacity_M400_kernel_verified :
    let M : Nat := 400
    let B : Nat := 10000
    let cNum : Nat := 1999
    let cDen : Nat := 2000
    let maxDiag : Nat := 5548019
    let maxHalfH : Nat := 7797896
    let maxHalfV : Nat := 6436942
    let maxCell : Nat := 42731
    (cNum * maxDiag * 1000 < (2 * 1000 - 613) * (cDen * M * B)) ∧
    (cNum * maxHalfH < cDen * (2 * M * B)) ∧
    (cNum * maxHalfV < cDen * (2 * M * B)) ∧
    (cNum * maxCell * 1000 < (2 * 1000 - 576) * (cDen * 3 * B)) ∧
    (4 * cNum * maxCell < cDen * 18 * B) := by
  decide

/-! ### 5. Monotonicity of Exact Ceiling Division & Strict `< 1` Predicate (Exit-Stage Reduction) -/

theorem ceilDiv_mono {n1 n2 d : Nat} (h : n1 ≤ n2) : ceilDiv n1 d ≤ ceilDiv n2 d := by
  unfold ceilDiv
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h d) 1)

theorem checkAlphaStrictLT1_mono {a1 a2 nS : Nat} (hle : a1 ≤ a2)
    (hok : checkAlphaStrictLT1 a2 nS = true) :
    checkAlphaStrictLT1 a1 nS = true := by
  unfold checkAlphaStrictLT1 at *
  simp only [decide_eq_true_eq] at *
  have hmul : 6 * pi2LoDen * a1 ≤ 6 * pi2LoDen * a2 := Nat.mul_le_mul_left _ hle
  exact Nat.lt_of_le_of_lt hmul hok

/-- Abstract Monotonicity Exit-Stage Reduction Theorem:
    For any monotone blocking functional `alpha : Grid → Cell → Nat`, if a schedule
    `R_0 ≤ R_1 ≤ ... ≤ R_K` satisfies `checkAlphaStrictLT1 (alpha (R sLast) j) nS = true`
    at the exit stage `sLast` of cell `j`, then `checkAlphaStrictLT1 (alpha (R s) j) nS = true`
    holds for EVERY earlier stage `s ≤ sLast`. -/
theorem exit_stage_monotonicity_sound
    {Grid : Type} (leG : Grid → Grid → Prop)
    (alpha : Grid → Nat) (hMono : ∀ g1 g2, leG g1 g2 → alpha g1 ≤ alpha g2)
    (R : Nat → Grid) (hSched : ∀ s1 s2, s1 ≤ s2 → leG (R s1) (R s2))
    (s sLast nS : Nat) (hs : s ≤ sLast)
    (hExit : checkAlphaStrictLT1 (alpha (R sLast)) nS = true) :
    checkAlphaStrictLT1 (alpha (R s)) nS = true :=
  checkAlphaStrictLT1_mono (hMono _ _ (hSched s sLast hs)) hExit

end NoThreeInLineCert
