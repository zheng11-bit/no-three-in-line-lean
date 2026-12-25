import NoThreeInLine.Continuum.QuadtreeBridge
import NoThreeInLine.Continuum.PureDirCapCore

/-!
# Soundness Bridge for Zero-`Int` Direct-Tree `Vec8` Pure-Kernel Leaf Verifier (`TightestLeafCore`)

Proves purely in the Lean 4 kernel (ZERO `native_decide`, ZERO `sorry`) that our fast zero-`Int`,
direct-`Vec8`, cached-row-slice evaluator `slopeBinSumFast` bounds `pureSubcellSupAlpha`
(`pureSubcellSupAlpha ≤ slopeBinSumFast H + slopeBinSumFast V`), enabling 100% pure-kernel
real-analytic verification of the globally tightest quadtree leaf
`(stage 370, q = 2, nS = 1024, (742, 729))` across parallel slope-chunk modules!
-/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLine NoThreeInLineCert

/-! ### 1. Zero-`Int` Cached-Slice Direct-Tree Evaluator -/

/-- Single-pass row slice extraction: reads each pixel in `[vMin, vMin + len)` ONCE and caches `(p0, p1, val)`. -/
def extractIntervalsK (row : Vec8 ℕ) (off wPix delta vMin : ℕ) :
    ℕ → List (ℕ × ℕ × ℕ) → Bool → Bool → ℕ → (List (ℕ × ℕ × ℕ) × Bool × Bool)
  | 0, acc, allZ, allE, _ => (acc, allZ, allE)
  | k + 1, acc, allZ, allE, rFirst =>
    let vi := vMin + k
    let rv := row.get512 vi
    let p0 := off + vi * wPix - delta
    let p1 := off + (vi + 1) * wPix + delta
    extractIntervalsK row off wPix delta vMin k ((p0, p1, rv) :: acc)
      (allZ && decide (rv = 0)) (allE && decide (rv = rFirst)) rFirst

def insertNatF (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertNatF x ys

def buildBpFromList (tLo tHi : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → List ℕ
  | [], acc => acc
  | (p0, p1, _) :: rest, acc =>
    let acc1 := if tLo < p0 ∧ p0 < tHi then insertNatF p0 acc else acc
    let acc2 := if tLo < p1 ∧ p1 < tHi then insertNatF p1 acc1 else acc1
    buildBpFromList tLo tHi rest acc2

def coverMaxList (e0 e1 : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], mx => mx
  | (p0, p1, rv) :: rest, mx =>
    let mx' := if p0 ≤ e0 ∧ e1 ≤ p1 ∧ rv > mx then rv else mx
    coverMaxList e0 e1 rest mx'

def bpSumList (ivs : List (ℕ × ℕ × ℕ)) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | [_], acc => acc
  | e0 :: e1 :: rest, acc =>
    let seg := if e1 > e0 then (e1 - e0) * coverMaxList e0 e1 ivs 0 else 0
    bpSumList ivs (e1 :: rest) (acc + seg)

/-- Closed-form constant-`19960` Phase-1 row dilated integral (exact for all `u < 150` on H-orientation). -/
def dilatedColConst19960 (M wPix off tLo tHi delta : ℕ) : ℕ :=
  if tLo ≥ tHi then 0
  else
    let loSh := tLo - delta
    let hiSh := tHi + delta
    if hiSh ≤ off ∨ loSh ≥ off + M * wPix then 0
    else
      let a := off - delta
      let b := off + M * wPix + delta
      let cLo := if tLo > a then tLo else a
      let cHi := if tHi < b then tHi else b
      if cHi > cLo then (cHi - cLo) * 19960 else 0

/-- Pure-`Nat` cached-slice dilated column integral (zero `Int`, single row lookup per pixel). -/
def dilatedColFast (row : Vec8 ℕ) (M wPix off tLo tHi delta : ℕ) : ℕ :=
  if tLo ≥ tHi then 0
  else
    let loSh := tLo - delta
    let hiSh := tHi + delta
    if hiSh ≤ off ∨ loSh ≥ off + M * wPix then 0
    else
      let vMin := if loSh < off then 0 else (loSh - off) / wPix
      let vMax := Nat.min (M - 1) ((hiSh - off) / wPix)
      if vMin > vMax then 0
      else
        let rFirst := row.get512 vMin
        let (ivs, allZ, allE) :=
          extractIntervalsK row off wPix delta vMin (vMax - vMin + 1) [] true true rFirst
        if allZ then 0
        else if allE then
          let a := off + vMin * wPix - delta
          let b := off + (vMax + 1) * wPix + delta
          let cLo := if tLo > a then tLo else a
          let cHi := if tHi < b then tHi else b
          if cHi > cLo then (cHi - cLo) * rFirst else 0
        else
          let pts := buildBpFromList tLo tHi ivs [tLo, tHi]
          bpSumList ivs pts 0

def colContribRowFast (usePhase1Fast : Bool) (M q nS a b : ℕ) (smPos : Bool) (absSm u : ℕ) (row : Vec8 ℕ) : ℕ :=
  let wPix := 2 * q * nS
  let off := 4 * M * wPix
  let y0 := off + (2 * b + 1) * nS
  let xL := 2 * q * u
  let xR := xL + 2 * q
  let xC := 2 * a + 1
  let (dLAbs, dLNeg) := if xL ≥ xC then (xL - xC, false) else (xC - xL, true)
  let (dRAbs, dRNeg) := if xR ≥ xC then (xR - xC, false) else (xC - xR, true)
  let yL := if smPos != dLNeg then y0 + absSm * dLAbs else y0 - absSm * dLAbs
  let yR := if smPos != dRNeg then y0 + absSm * dRAbs else y0 - absSm * dRAbs
  let tLo := if yL < yR then yL else yR
  let tHi := if yL < yR then yR else yL
  let delta := nS + absSm + Nat.max dLAbs dRAbs + 1
  if usePhase1Fast && decide (u < 150) then
    dilatedColConst19960 M wPix off tLo tHi delta
  else
    dilatedColFast row M wPix off tLo tHi delta

def fastLineSumH (usePhase1Fast : Bool) (g : Vec8 (Vec8 ℕ)) (q nS a b m : ℕ) : ℕ :=
  let smPos := decide (2 * m + 1 ≥ nS)
  let absSm := if 2 * m + 1 ≥ nS then 2 * m + 1 - nS else nS - (2 * m + 1)
  g.sumIdx400 (colContribRowFast usePhase1Fast 400 q nS a b smPos absSm)

def slopeValFast (usePhase1Fast : Bool) (g : Vec8 (Vec8 ℕ)) (B q nS a b m : ℕ) : ℕ :=
  let absSm := if 2 * m + 1 ≥ nS then 2 * m + 1 - nS else nS - (2 * m + 1)
  let den := 400 * B * (2 * q * absSm)
  let ls := fastLineSumH usePhase1Fast g q nS a b m
  let pInt := ceilDiv (ls * qScale) den
  pInt * pInt

def slopeBinSumFast (usePhase1Fast : Bool) (g : Vec8 (Vec8 ℕ)) (B q nS a b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => slopeValFast usePhase1Fast g B q nS a b m
  | d + 1, lo =>
    let half := 2 ^ d
    slopeBinSumFast usePhase1Fast g B q nS a b d lo +
      slopeBinSumFast usePhase1Fast g B q nS a b d (lo + half)

lemma slopeBinSumFast_eq_finset_sum (usePhase1Fast : Bool) (g : Vec8 (Vec8 ℕ)) (B q nS a b : ℕ) :
    ∀ (d lo : ℕ),
      slopeBinSumFast usePhase1Fast g B q nS a b d lo =
        ∑ i ∈ Finset.range (2 ^ d), slopeValFast usePhase1Fast g B q nS a b (lo + i)
  | 0, lo => by simp [slopeBinSumFast]
  | d + 1, lo => by
    unfold slopeBinSumFast
    dsimp only
    rw [slopeBinSumFast_eq_finset_sum usePhase1Fast g B q nS a b d lo,
        slopeBinSumFast_eq_finset_sum usePhase1Fast g B q nS a b d (lo + 2 ^ d)]
    have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    rw [hPow, Finset.sum_range_add]
    refine congrArg (_ + ·) ?_
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc]

/-! ### 2. Exact Shift-Isomorphism & Soundness Proof (`pureDilatedColIntegral ≤ dilatedColFast`) -/

private lemma extractIntervalsK_spec (row : Vec8 ℕ) (off wPix delta vMin rFirst : ℕ) :
    ∀ (k : ℕ) (acc : List (ℕ × ℕ × ℕ)) (allZ allE : Bool),
      let res := extractIntervalsK row off wPix delta vMin k acc allZ allE rFirst
      res.1 = ((List.range k).map fun j =>
        let vi := vMin + j
        (off + vi * wPix - delta, off + (vi + 1) * wPix + delta, row.get512 vi)) ++ acc ∧
      res.2.1 = (allZ && (List.range k).all fun j => decide (row.get512 (vMin + j) = 0)) ∧
      res.2.2 = (allE && (List.range k).all fun j => decide (row.get512 (vMin + j) = rFirst))
  | 0, acc, allZ, allE => by simp [extractIntervalsK]
  | k + 1, acc, allZ, allE => by
    unfold extractIntervalsK
    dsimp only
    have ih := extractIntervalsK_spec row off wPix delta vMin rFirst k
      ((off + (vMin + k) * wPix - delta, off + (vMin + k + 1) * wPix + delta, row.get512 (vMin + k)) :: acc)
      (allZ && decide (row.get512 (vMin + k) = 0))
      (allE && decide (row.get512 (vMin + k) = rFirst))
    refine ⟨?_, ?_, ?_⟩
    · rw [ih.1, List.range_succ, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
    · rw [ih.2.1, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
      cases allZ <;> cases decide (row.get512 (vMin + k) = 0) <;>
        cases (List.range k).all (fun j => decide (row.get512 (vMin + j) = 0)) <;> rfl
    · rw [ih.2.2, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
      cases allE <;> cases decide (row.get512 (vMin + k) = rFirst) <;>
        cases (List.range k).all (fun j => decide (row.get512 (vMin + j) = rFirst)) <;> rfl

private lemma eq_of_pairwise_lt_mem_iff : ∀ l₁ l₂ : List ℕ,
    l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ z, z ∈ l₁ ↔ z ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hMem => absurd ((hMem b).mpr List.mem_cons_self) List.not_mem_nil
  | a :: _, [], _, _, hMem => absurd ((hMem a).mp List.mem_cons_self) List.not_mem_nil
  | a :: as, b :: bs, hP1, hP2, hMem => by
    rw [List.pairwise_cons] at hP1 hP2
    have hab : a = b := by
      rcases List.mem_cons.mp ((hMem a).mp List.mem_cons_self) with h | h
      · exact h
      · rcases List.mem_cons.mp ((hMem b).mpr List.mem_cons_self) with h' | h'
        · exact h'.symm
        · have h1 := hP2.1 a h; have h2 := hP1.1 b h'; omega
    subst hab
    congr 1
    apply eq_of_pairwise_lt_mem_iff as bs hP1.2 hP2.2
    intro z
    constructor
    · intro hz
      have hza : a < z := hP1.1 z hz
      rcases List.mem_cons.mp ((hMem z).mp (List.mem_cons_of_mem a hz)) with rfl | h'
      · omega
      · exact h'
    · intro hz
      have hza : a < z := hP2.1 z hz
      rcases List.mem_cons.mp ((hMem z).mpr (List.mem_cons_of_mem a hz)) with rfl | h'
      · omega
      · exact h'

private lemma insertNatF_mem (x z : ℕ) : ∀ xs : List ℕ, z ∈ insertNatF x xs ↔ z = x ∨ z ∈ xs
  | [] => by simp [insertNatF]
  | y :: ys => by
    unfold insertNatF
    split_ifs with hlt heq
    · simp [or_left_comm]
    · subst heq; simp only [List.mem_cons]; tauto
    · simp only [List.mem_cons, insertNatF_mem x z ys]; tauto

private lemma insertNatF_pairwise (x : ℕ) : ∀ xs : List ℕ,
    xs.Pairwise (· < ·) → (insertNatF x xs).Pairwise (· < ·)
  | [], _ => by simp [insertNatF]
  | y :: ys, hP => by
    rw [List.pairwise_cons] at hP
    unfold insertNatF
    split_ifs with hlt heq
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hP⟩
      rcases List.mem_cons.mp hz with rfl | hys
      · exact hlt
      · exact lt_trans hlt (hP.1 z hys)
    · exact List.pairwise_cons.mpr hP
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, insertNatF_pairwise x ys hP.2⟩
      rcases (insertNatF_mem x z ys).mp hz with rfl | hys
      · omega
      · exact hP.1 z hys

private lemma buildBpFromList_spec (tLo tHi : ℕ) :
    ∀ (ivs : List (ℕ × ℕ × ℕ)) (init : List ℕ),
      init.Pairwise (· < ·) →
      (buildBpFromList tLo tHi ivs init).Pairwise (· < ·) ∧
      ∀ z, z ∈ buildBpFromList tLo tHi ivs init ↔
        z ∈ init ∨ ∃ iv ∈ ivs, (tLo < iv.1 ∧ iv.1 < tHi ∧ z = iv.1) ∨ (tLo < iv.2.1 ∧ iv.2.1 < tHi ∧ z = iv.2.1)
  | [], init, hP => ⟨hP, fun z => by simp [buildBpFromList]⟩
  | (p0, p1, rv) :: rest, init, hP => by
    unfold buildBpFromList
    set acc1 := if tLo < p0 ∧ p0 < tHi then insertNatF p0 init else init
    set acc2 := if tLo < p1 ∧ p1 < tHi then insertNatF p1 acc1 else acc1
    have hP1 : acc1.Pairwise (· < ·) := by
      dsimp only [acc1]; split_ifs
      · exact insertNatF_pairwise p0 init hP
      · exact hP
    have hP2 : acc2.Pairwise (· < ·) := by
      dsimp only [acc2]; split_ifs
      · exact insertNatF_pairwise p1 acc1 hP1
      · exact hP1
    have ⟨hPR, hMemR⟩ := buildBpFromList_spec tLo tHi rest acc2 hP2
    refine ⟨hPR, fun z => ?_⟩
    rw [hMemR z]
    have hM1 : z ∈ acc1 ↔ z ∈ init ∨ (tLo < p0 ∧ p0 < tHi ∧ z = p0) := by
      dsimp only [acc1]; split_ifs with h0
      · rw [insertNatF_mem]; constructor
        · rintro (rfl | hi)
          · exact Or.inr ⟨h0.1, h0.2, rfl⟩
          · exact Or.inl hi
        · rintro (hi | ⟨_, _, rfl⟩)
          · exact Or.inr hi
          · exact Or.inl rfl
      · constructor
        · intro hi; exact Or.inl hi
        · rintro (hi | ⟨ha, hb, _⟩)
          · exact hi
          · exact absurd ⟨ha, hb⟩ h0
    have hM2 : z ∈ acc2 ↔ z ∈ acc1 ∨ (tLo < p1 ∧ p1 < tHi ∧ z = p1) := by
      dsimp only [acc2]; split_ifs with h1
      · rw [insertNatF_mem]; constructor
        · rintro (rfl | hi)
          · exact Or.inr ⟨h1.1, h1.2, rfl⟩
          · exact Or.inl hi
        · rintro (hi | ⟨_, _, rfl⟩)
          · exact Or.inr hi
          · exact Or.inl rfl
      · constructor
        · intro hi; exact Or.inl hi
        · rintro (hi | ⟨ha, hb, _⟩)
          · exact hi
          · exact absurd ⟨ha, hb⟩ h1
    rw [hM2, hM1]
    constructor
    · rintro (((hz0 | h0) | h1) | ⟨iv, hiv, hPiv⟩)
      · exact Or.inl hz0
      · exact Or.inr ⟨(p0, p1, rv), List.mem_cons_self, Or.inl h0⟩
      · exact Or.inr ⟨(p0, p1, rv), List.mem_cons_self, Or.inr h1⟩
      · exact Or.inr ⟨iv, List.mem_cons_of_mem _ hiv, hPiv⟩
    · rintro (hz0 | ⟨iv, hiv, hPiv⟩)
      · exact Or.inl (Or.inl (Or.inl hz0))
      · rcases List.mem_cons.mp hiv with rfl | hrest
        · rcases hPiv with h0 | h1
          · exact Or.inl (Or.inl (Or.inr h0))
          · exact Or.inl (Or.inr h1)
        · exact Or.inr ⟨iv, hrest, hPiv⟩

private lemma buildBreakpointsAux_mem_iff (wPix : ℕ) (tLoZ tHiZ delta : ℤ) (vMin : ℕ) :
    ∀ (m : ℕ) (a0 : List ℤ) (z : ℤ),
      z ∈ buildBreakpointsAux wPix tLoZ tHiZ delta vMin m a0 ↔
        z ∈ a0 ∨ ∃ j < m,
          let vi := vMin + j
          let p0 : ℤ := (vi : ℤ) * (wPix : ℤ) - delta
          let p1 : ℤ := ((vi : ℤ) + 1) * (wPix : ℤ) + delta
          (tLoZ < p0 ∧ p0 < tHiZ ∧ z = p0) ∨ (tLoZ < p1 ∧ p1 < tHiZ ∧ z = p1)
  | 0, a0, z => by simp [buildBreakpointsAux]
  | m + 1, a0, z => by
    unfold buildBreakpointsAux
    set vi := vMin + m
    set p0 : ℤ := (vi : ℤ) * (wPix : ℤ) - delta
    set p1 : ℤ := ((vi : ℤ) + 1) * (wPix : ℤ) + delta
    set a1 := if tLoZ < p0 ∧ p0 < tHiZ then insertInt p0 a0 else a0
    set a2 := if tLoZ < p1 ∧ p1 < tHiZ then insertInt p1 a1 else a1
    rw [buildBreakpointsAux_mem_iff wPix tLoZ tHiZ delta vMin m a2 z]
    have hM1 : z ∈ a1 ↔ z ∈ a0 ∨ (tLoZ < p0 ∧ p0 < tHiZ ∧ z = p0) := by
      dsimp only [a1]; split_ifs with h0
      · rw [insertInt_mem]; constructor
        · rintro (rfl | hi)
          · exact Or.inr ⟨h0.1, h0.2, rfl⟩
          · exact Or.inl hi
        · rintro (hi | ⟨_, _, rfl⟩)
          · exact Or.inr hi
          · exact Or.inl rfl
      · constructor
        · intro hi; exact Or.inl hi
        · rintro (hi | ⟨ha, hb, _⟩)
          · exact hi
          · exact absurd ⟨ha, hb⟩ h0
    have hM2 : z ∈ a2 ↔ z ∈ a1 ∨ (tLoZ < p1 ∧ p1 < tHiZ ∧ z = p1) := by
      dsimp only [a2]; split_ifs with h1
      · rw [insertInt_mem]; constructor
        · rintro (rfl | hi)
          · exact Or.inr ⟨h1.1, h1.2, rfl⟩
          · exact Or.inl hi
        · rintro (hi | ⟨_, _, rfl⟩)
          · exact Or.inr hi
          · exact Or.inl rfl
      · constructor
        · intro hi; exact Or.inl hi
        · rintro (hi | ⟨ha, hb, _⟩)
          · exact hi
          · exact absurd ⟨ha, hb⟩ h1
    rw [hM2, hM1]
    constructor
    · rintro (((hz0 | h0) | h1) | ⟨j, hj, hjP⟩)
      · exact Or.inl hz0
      · exact Or.inr ⟨m, Nat.lt_succ_self m, Or.inl h0⟩
      · exact Or.inr ⟨m, Nat.lt_succ_self m, Or.inr h1⟩
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hjP⟩
    · rintro (hz0 | ⟨j, hj, hjP⟩)
      · exact Or.inl (Or.inl (Or.inl hz0))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact Or.inr ⟨j, hlt, hjP⟩
        · rcases hjP with h0 | h1
          · exact Or.inl (Or.inl (Or.inr h0))
          · exact Or.inl (Or.inr h1)

private lemma buildBpFromList_eq_map_shift (row : Vec8 ℕ) (off wPix delta vMin len : ℕ)
    (tLoZ tHiZ : ℤ) (htLt : tLoZ < tHiZ) (hOffD : delta ≤ off) (hOffLo : 0 ≤ tLoZ + (off : ℤ)) :
    let tLo := (tLoZ + (off : ℤ)).toNat
    let tHi := (tHiZ + (off : ℤ)).toNat
    let ivs := (List.range len).map fun j =>
      let vi := vMin + j
      (off + vi * wPix - delta, off + (vi + 1) * wPix + delta, row.get512 vi)
    buildBpFromList tLo tHi ivs [tLo, tHi] =
      (buildBreakpointsAux wPix tLoZ tHiZ (delta : ℤ) vMin len [tLoZ, tHiZ]).map fun x => (x + (off : ℤ)).toNat := by
  dsimp only
  set tLo := (tLoZ + (off : ℤ)).toNat
  set tHi := (tHiZ + (off : ℤ)).toNat
  set ivs := (List.range len).map fun j =>
    let vi := vMin + j
    (off + vi * wPix - delta, off + (vi + 1) * wPix + delta, row.get512 vi)
  have hInitN : ([tLo, tHi] : List ℕ).Pairwise (· < ·) :=
    List.pairwise_cons.mpr ⟨fun x hx => by simp at hx; subst hx; omega, List.pairwise_singleton _ _⟩
  have hInitZ : ([tLoZ, tHiZ] : List ℤ).Pairwise (· < ·) :=
    List.pairwise_cons.mpr ⟨fun x hx => by simp at hx; subst hx; exact htLt, List.pairwise_singleton _ _⟩
  have hInitBd : ∀ z ∈ ([tLoZ, tHiZ] : List ℤ), tLoZ ≤ z ∧ z ≤ tHiZ := by
    intro z hz; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> omega
  have hInvZ := buildBreakpointsAux_inv wPix tLoZ tHiZ (delta : ℤ) vMin len [tLoZ, tHiZ] hInitZ hInitBd
  have ⟨hPN, hMemN⟩ := buildBpFromList_spec tLo tHi ivs [tLo, tHi] hInitN
  have hPZ_map : ((buildBreakpointsAux wPix tLoZ tHiZ (delta : ℤ) vMin len [tLoZ, tHiZ]).map
      fun x => (x + (off : ℤ)).toNat).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hInvZ.2.1
    intro a b ha hb hab
    have haLo := (hInvZ.2.2.1 a ha).1
    have hbLo := (hInvZ.2.2.1 b hb).1
    omega
  apply eq_of_pairwise_lt_mem_iff _ _ hPN hPZ_map
  intro z
  rw [hMemN z, List.mem_map]
  constructor
  · rintro (hInit | ⟨iv, hiv, hCase⟩)
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hInit
      rcases hInit with rfl | rfl
      · exact ⟨tLoZ, hInvZ.1 tLoZ List.mem_cons_self, rfl⟩
      · exact ⟨tHiZ, hInvZ.1 tHiZ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
    · rw [List.mem_map] at hiv
      rcases hiv with ⟨j, hj, rfl⟩
      have hjLt : j < len := List.mem_range.mp hj
      dsimp only at hCase
      have hMul0 : ((vMin + j : ℕ) : ℤ) * (wPix : ℤ) = (((vMin + j) * wPix : ℕ) : ℤ) := by push_cast; ring
      have hMul1 : (((vMin + j : ℕ) : ℤ) + 1) * (wPix : ℤ) = (((vMin + j + 1) * wPix : ℕ) : ℤ) := by push_cast; ring
      rcases hCase with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
      · refine ⟨((vMin + j : ℕ) : ℤ) * (wPix : ℤ) - (delta : ℤ), ?_, by omega⟩
        rw [buildBreakpointsAux_mem_iff]
        right; exact ⟨j, hjLt, Or.inl ⟨by omega, by omega, rfl⟩⟩
      · refine ⟨(((vMin + j : ℕ) : ℤ) + 1) * (wPix : ℤ) + (delta : ℤ), ?_, by omega⟩
        rw [buildBreakpointsAux_mem_iff]
        right; exact ⟨j, hjLt, Or.inr ⟨by omega, by omega, rfl⟩⟩
  · rintro ⟨x, hx, rfl⟩
    have hxBd := hInvZ.2.2.1 x hx
    rw [buildBreakpointsAux_mem_iff] at hx
    rcases hx with hx0 | ⟨j, hjLt, hCase⟩
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx0
      rcases hx0 with rfl | rfl
      · exact Or.inl List.mem_cons_self
      · exact Or.inl (List.mem_cons_of_mem _ List.mem_cons_self)
    · right
      refine ⟨(off + (vMin + j) * wPix - delta, off + (vMin + j + 1) * wPix + delta, row.get512 (vMin + j)),
        List.mem_map.mpr ⟨j, List.mem_range.mpr hjLt, rfl⟩, ?_⟩
      dsimp only at hCase ⊢
      have hMul0 : ((vMin + j : ℕ) : ℤ) * (wPix : ℤ) = (((vMin + j) * wPix : ℕ) : ℤ) := by push_cast; ring
      have hMul1 : (((vMin + j : ℕ) : ℤ) + 1) * (wPix : ℤ) = (((vMin + j + 1) * wPix : ℕ) : ℤ) := by push_cast; ring
      rcases hCase with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
      · left; exact ⟨by omega, by omega, by omega⟩
      · right; exact ⟨by omega, by omega, by omega⟩

private lemma coverMaxList_inv (e0 e1 : ℕ) :
    ∀ (ivs : List (ℕ × ℕ × ℕ)) (mx : ℕ),
      mx ≤ coverMaxList e0 e1 ivs mx ∧
      (∀ iv ∈ ivs, iv.1 ≤ e0 ∧ e1 ≤ iv.2.1 → iv.2.2 ≤ coverMaxList e0 e1 ivs mx)
  | [], mx => ⟨le_rfl, fun _ h => by cases h⟩
  | (p0, p1, rv) :: rest, mx => by
    unfold coverMaxList
    set mx' := if p0 ≤ e0 ∧ e1 ≤ p1 ∧ rv > mx then rv else mx
    have hmxLe : mx ≤ mx' := by dsimp only [mx']; split_ifs <;> omega
    have ⟨hR1, hR2⟩ := coverMaxList_inv e0 e1 rest mx'
    refine ⟨le_trans hmxLe hR1, fun iv hiv hCov => ?_⟩
    rcases List.mem_cons.mp hiv with rfl | hrest
    · have hCov' : p0 ≤ e0 ∧ e1 ≤ p1 := hCov
      have hRvLe : rv ≤ mx' := by dsimp only [mx']; split_ifs <;> omega
      exact le_trans hRvLe hR1
    · exact hR2 iv hrest hCov

private lemma intervalCoverMax_le_coverMaxList {M wPix off delta vMin vMax u : ℕ}
    (hwPos : 0 < wPix) (hOffD : delta ≤ off)
    {grid : Array ℕ} {row : Vec8 ℕ} (hRow : ∀ v < M, grid[u * M + v]! = row.get512 v)
    {tLoZ tHiZ e0Z e1Z : ℤ}
    (hOffLo : 0 ≤ tLoZ + (off : ℤ))
    (he0Lo : tLoZ ≤ e0Z) (heLt : e0Z < e1Z) (he1Hi : e1Z ≤ tHiZ)
    (hvMin : vMin = if tLoZ - (delta : ℤ) < 0 then 0 else ((tLoZ - (delta : ℤ)) / (wPix : ℤ)).toNat)
    (hvMax : vMax = Nat.min (M - 1) (((tHiZ + (delta : ℤ)) / (wPix : ℤ)).toNat))
    (hHiPos : 0 < tHiZ + (delta : ℤ)) (hvLe : vMin ≤ vMax) :
    let e0 := (e0Z + (off : ℤ)).toNat
    let e1 := (e1Z + (off : ℤ)).toNat
    let ivs := (List.range (vMax - vMin + 1)).map fun j =>
      let vi := vMin + j
      (off + vi * wPix - delta, off + (vi + 1) * wPix + delta, row.get512 vi)
    intervalCoverMax grid (u * M) wPix (delta : ℤ) e0Z e1Z M ≤ coverMaxList e0 e1 ivs 0 := by
  dsimp only
  set e0 := (e0Z + (off : ℤ)).toNat
  set e1 := (e1Z + (off : ℤ)).toNat
  set ivs := (List.range (vMax - vMin + 1)).map fun j =>
    let vi := vMin + j
    (off + vi * wPix - delta, off + (vi + 1) * wPix + delta, row.get512 vi)
  have hGen : ∀ k ≤ M, intervalCoverMax grid (u * M) wPix (delta : ℤ) e0Z e1Z k ≤ coverMaxList e0 e1 ivs 0 := by
    intro k
    induction k with
    | zero => intro _; unfold intervalCoverMax; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      unfold intervalCoverMax
      dsimp only
      split_ifs with hCov
      · apply Nat.max_le.mpr
        refine ⟨ih (by omega), ?_⟩
        rw [hRow k (by omega)]
        -- Show vMin ≤ k ∧ k ≤ vMax!
        have hwZ : (0 : ℤ) < (wPix : ℤ) := Int.natCast_pos.mpr hwPos
        have hKW : (k : ℤ) * (wPix : ℤ) = ((k * wPix : ℕ) : ℤ) := by push_cast; ring
        have hKP1 : ((k : ℤ) + 1) * (wPix : ℤ) = (((k + 1) * wPix : ℕ) : ℤ) := by push_cast; ring
        have hCov' : ((k * wPix : ℕ) : ℤ) - (delta : ℤ) ≤ e0Z ∧
            e1Z ≤ (((k + 1) * wPix : ℕ) : ℤ) + (delta : ℤ) := by
          rw [← hKW, ← hKP1]; exact hCov
        have hkHi : (k : ℤ) * (wPix : ℤ) < tHiZ + (delta : ℤ) := by rw [hKW]; omega
        have hkDivHi : (k : ℤ) ≤ (tHiZ + (delta : ℤ)) / (wPix : ℤ) := by
          rw [Int.le_ediv_iff_mul_le hwZ]; omega
        have hkLeMax : k ≤ vMax := by
          rw [hvMax]; apply Nat.le_min.mpr; constructor <;> omega
        have hkGeMin : vMin ≤ k := by
          rw [hvMin]
          split_ifs with hNeg
          · exact Nat.zero_le k
          · have hLoPos : 0 ≤ tLoZ - (delta : ℤ) := by omega
            have hkLo : tLoZ - (delta : ℤ) < ((k : ℤ) + 1) * (wPix : ℤ) := by rw [hKP1]; omega
            have hDivLt : (tLoZ - (delta : ℤ)) / (wPix : ℤ) < (k : ℤ) + 1 := by
              rw [Int.ediv_lt_iff_lt_mul hwZ]; omega
            omega
        have hjLt : k - vMin < vMax - vMin + 1 := by omega
        have hMem : (off + k * wPix - delta, off + (k + 1) * wPix + delta, row.get512 k) ∈ ivs := by
          refine List.mem_map.mpr ⟨k - vMin, List.mem_range.mpr hjLt, ?_⟩
          have hEq : vMin + (k - vMin) = k := by omega
          rw [hEq]
        exact (coverMaxList_inv e0 e1 ivs 0).2 _ hMem ⟨by dsimp only [e0]; omega, by dsimp only [e1]; omega⟩
      · exact ih (by omega)
  exact hGen M le_rfl

private lemma bpSumList_acc_add (ivs : List (ℕ × ℕ × ℕ)) :
    ∀ (pts : List ℕ) (acc : ℕ), bpSumList ivs pts acc = acc + bpSumList ivs pts 0
  | [], acc => by simp [bpSumList]
  | [_], acc => by simp [bpSumList]
  | e0 :: e1 :: rest, acc => by
    unfold bpSumList
    rw [bpSumList_acc_add ivs (e1 :: rest) (acc + _), bpSumList_acc_add ivs (e1 :: rest) (0 + _)]
    omega

private lemma breakpointSum_le_bpSumList {M wPix off delta vMin vMax u : ℕ}
    (hwPos : 0 < wPix) (hOffD : delta ≤ off)
    {grid : Array ℕ} {row : Vec8 ℕ} (hRow : ∀ v < M, grid[u * M + v]! = row.get512 v)
    {tLoZ tHiZ : ℤ} (hOffLo : 0 ≤ tLoZ + (off : ℤ))
    (hvMin : vMin = if tLoZ - (delta : ℤ) < 0 then 0 else ((tLoZ - (delta : ℤ)) / (wPix : ℤ)).toNat)
    (hvMax : vMax = Nat.min (M - 1) (((tHiZ + (delta : ℤ)) / (wPix : ℤ)).toNat))
    (hHiPos : 0 < tHiZ + (delta : ℤ)) (hvLe : vMin ≤ vMax) :
    ∀ (ptsZ : List ℤ),
      (∀ z ∈ ptsZ, tLoZ ≤ z ∧ z ≤ tHiZ) →
      let ivs := (List.range (vMax - vMin + 1)).map fun j =>
        let vi := vMin + j
        (off + vi * wPix - delta, off + (vi + 1) * wPix + delta, row.get512 vi)
      breakpointSum grid (u * M) M wPix (delta : ℤ) ptsZ ≤
        bpSumList ivs (ptsZ.map fun x => (x + (off : ℤ)).toNat) 0
  | [], _ => by simp [breakpointSum, bpSumList]
  | [_], _ => by simp [breakpointSum, bpSumList]
  | e0Z :: e1Z :: rest, hBd => by
    have he0 := hBd e0Z List.mem_cons_self
    have he1 := hBd e1Z (List.mem_cons_of_mem _ List.mem_cons_self)
    have hRest := fun z hz => hBd z (List.mem_cons_of_mem _ hz)
    simp only [List.map_cons, breakpointSum, bpSumList]
    rw [bpSumList_acc_add, zero_add]
    have hTail := breakpointSum_le_bpSumList hwPos hOffD hRow hOffLo hvMin hvMax hHiPos hvLe (e1Z :: rest) hRest
    have hHead : (if e1Z > e0Z then Int.toNat (e1Z - e0Z) * intervalCoverMax grid (u * M) wPix (delta : ℤ) e0Z e1Z M else 0) ≤
        (if (e1Z + (off : ℤ)).toNat > (e0Z + (off : ℤ)).toNat then
          ((e1Z + (off : ℤ)).toNat - (e0Z + (off : ℤ)).toNat) *
            coverMaxList (e0Z + (off : ℤ)).toNat (e1Z + (off : ℤ)).toNat
              ((List.range (vMax - vMin + 1)).map fun j =>
                let vi := vMin + j
                (off + vi * wPix - delta, off + (vi + 1) * wPix + delta, row.get512 vi)) 0
        else 0) := by
      by_cases hgt : e1Z > e0Z
      · have hgtN : (e1Z + (off : ℤ)).toNat > (e0Z + (off : ℤ)).toNat := by omega
        have hLenEq : (e1Z - e0Z).toNat = (e1Z + (off : ℤ)).toNat - (e0Z + (off : ℤ)).toNat := by omega
        simp only [hgt, hgtN, ↓reduceIte, hLenEq]
        exact Nat.mul_le_mul_left _
          (intervalCoverMax_le_coverMaxList hwPos hOffD hRow hOffLo he0.1 hgt he1.2 hvMin hvMax hHiPos hvLe)
      · have hgtN : ¬ ((e1Z + (off : ℤ)).toNat > (e0Z + (off : ℤ)).toNat) := by omega
        simp only [hgt, hgtN, ↓reduceIte, le_refl]
    exact Nat.add_le_add hHead hTail

/-- **Core Column Soundness (`pureDilatedColIntegral_le_dilatedColFast`)**:
    Zero-`Int` cached-slice `dilatedColFast` unconditionally dominates `pureDilatedColIntegral`! -/
theorem pureDilatedColIntegral_le_dilatedColFast
    {M wPix off delta u : ℕ} (hM : 0 < M) (hwPos : 0 < wPix)
    {grid : Array ℕ} {row : Vec8 ℕ} (hRow : ∀ v < M, grid[u * M + v]! = row.get512 v)
    {tLoZ tHiZ : ℤ} (hOffD : delta ≤ off) (hOffSh : 0 ≤ tLoZ - (delta : ℤ) + (off : ℤ)) :
    pureDilatedColIntegral grid (u * M) M wPix tLoZ tHiZ (delta : ℤ) ≤
      dilatedColFast row M wPix off (tLoZ + (off : ℤ)).toNat (tHiZ + (off : ℤ)).toNat delta := by
  have hOffLo : 0 ≤ tLoZ + (off : ℤ) := by omega
  unfold pureDilatedColIntegral dilatedColFast
  by_cases htGe : tLoZ ≥ tHiZ
  · simp [htGe]
  · have htLt : tLoZ < tHiZ := by omega
    have htGeN : ¬ ((tLoZ + (off : ℤ)).toNat ≥ (tHiZ + (off : ℤ)).toNat) := by omega
    simp only [htGe, htGeN, ↓reduceIte]
    have hLoShN : (tLoZ + (off : ℤ)).toNat - delta = ((tLoZ - (delta : ℤ)) + (off : ℤ)).toNat := by omega
    have hHiShN : (tHiZ + (off : ℤ)).toNat + delta = ((tHiZ + (delta : ℤ)) + (off : ℤ)).toNat := by omega
    by_cases hOut : tHiZ + (delta : ℤ) ≤ 0 ∨ tLoZ - (delta : ℤ) ≥ (M : ℤ) * (wPix : ℤ)
    · simp [hOut]
    · have hHiPos : 0 < tHiZ + (delta : ℤ) := by omega
      have hOutN : ¬ ((tHiZ + (off : ℤ)).toNat + delta ≤ off ∨ (tLoZ + (off : ℤ)).toNat - delta ≥ off + M * wPix) := by omega
      simp only [hOut, hOutN, ↓reduceIte]
      have hwZ : (0 : ℤ) < (wPix : ℤ) := Int.natCast_pos.mpr hwPos
      have hvMaxRawNN : ¬ ((tHiZ + (delta : ℤ)) / (wPix : ℤ) < 0) := by
        have := Int.ediv_nonneg hHiPos.le hwZ.le; omega
      simp only [hvMaxRawNN, ↓reduceIte]
      -- Show vMin and vMax match identically!
      have hvMinEq : (if (tLoZ + (off : ℤ)).toNat - delta < off then 0 else ((tLoZ + (off : ℤ)).toNat - delta - off) / wPix) =
          if tLoZ - (delta : ℤ) < 0 then 0 else ((tLoZ - (delta : ℤ)) / (wPix : ℤ)).toNat := by
        by_cases hNeg : tLoZ - (delta : ℤ) < 0
        · have hNegN : (tLoZ + (off : ℤ)).toNat - delta < off := by omega
          simp [hNeg, hNegN]
        · have hNegN : ¬ ((tLoZ + (off : ℤ)).toNat - delta < off) := by omega
          simp only [hNeg, hNegN, ↓reduceIte]
          have hSub : (tLoZ + (off : ℤ)).toNat - delta - off = (tLoZ - (delta : ℤ)).toNat := by omega
          rw [hSub]
          have hNN : 0 ≤ tLoZ - (delta : ℤ) := by omega
          have hCast : ((tLoZ - (delta : ℤ)).toNat : ℤ) = tLoZ - (delta : ℤ) := Int.toNat_of_nonneg hNN
          have hDivNN : 0 ≤ (tLoZ - (delta : ℤ)) / (wPix : ℤ) := Int.ediv_nonneg hNN hwZ.le
          have h1 : (((tLoZ - (delta : ℤ)).toNat / wPix : ℕ) : ℤ) = (tLoZ - (delta : ℤ)) / (wPix : ℤ) := by
            rw [Int.natCast_ediv, hCast]
          have h2 : ((((tLoZ - (delta : ℤ)) / (wPix : ℤ)).toNat : ℕ) : ℤ) = (tLoZ - (delta : ℤ)) / (wPix : ℤ) :=
            Int.toNat_of_nonneg hDivNN
          exact Int.ofNat.inj (h1.trans h2.symm)
      have hvMaxEq : Nat.min (M - 1) (((tHiZ + (off : ℤ)).toNat + delta - off) / wPix) =
          Nat.min (M - 1) (((tHiZ + (delta : ℤ)) / (wPix : ℤ)).toNat) := by
        congr 1
        have hSub : (tHiZ + (off : ℤ)).toNat + delta - off = (tHiZ + (delta : ℤ)).toNat := by omega
        rw [hSub]
        have hCast : ((tHiZ + (delta : ℤ)).toNat : ℤ) = tHiZ + (delta : ℤ) := Int.toNat_of_nonneg hHiPos.le
        have hDivNN : 0 ≤ (tHiZ + (delta : ℤ)) / (wPix : ℤ) := Int.ediv_nonneg hHiPos.le hwZ.le
        have h1 : (((tHiZ + (delta : ℤ)).toNat / wPix : ℕ) : ℤ) = (tHiZ + (delta : ℤ)) / (wPix : ℤ) := by
          rw [Int.natCast_ediv, hCast]
        have h2 : ((((tHiZ + (delta : ℤ)) / (wPix : ℤ)).toNat : ℕ) : ℤ) = (tHiZ + (delta : ℤ)) / (wPix : ℤ) :=
          Int.toNat_of_nonneg hDivNN
        exact Int.ofNat.inj (h1.trans h2.symm)
      rw [hvMinEq, hvMaxEq]
      set vMin := if tLoZ - (delta : ℤ) < 0 then 0 else ((tLoZ - (delta : ℤ)) / (wPix : ℤ)).toNat
      set vMax := Nat.min (M - 1) (((tHiZ + (delta : ℤ)) / (wPix : ℤ)).toNat)
      by_cases hvGt : vMin > vMax
      · simp [hvGt]
      · simp only [hvGt, ↓reduceIte]
        have hvLe : vMin ≤ vMax := by omega
        have hvMaxLe : vMax ≤ M - 1 := Nat.min_le_left _ _
        have hvMaxLt : vMax < M := by omega
        have hFirstEq : grid[u * M + vMin]! = row.get512 vMin := hRow vMin (by omega)
        have hExt := extractIntervalsK_spec row off wPix delta vMin (row.get512 vMin) (vMax - vMin + 1) [] true true
        dsimp only at hExt
        rw [List.append_nil, Bool.true_and, Bool.true_and] at hExt
        have hAllZEq : ((List.range (vMax - vMin + 1)).all fun k => decide (grid[u * M + (vMin + k)]! = 0)) =
            (extractIntervalsK row off wPix delta vMin (vMax - vMin + 1) [] true true (row.get512 vMin)).2.1 := by
          rw [hExt.2.1]
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
          constructor
          · intro h k hk; rw [← hRow (vMin + k) (by omega)]; exact h k hk
          · intro h k hk; rw [hRow (vMin + k) (by omega)]; exact h k hk
        have hAllEEq : ((List.range (vMax - vMin + 1)).all fun k => decide (grid[u * M + (vMin + k)]! = grid[u * M + vMin]!)) =
            (extractIntervalsK row off wPix delta vMin (vMax - vMin + 1) [] true true (row.get512 vMin)).2.2 := by
          rw [hExt.2.2, hFirstEq]
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
          constructor
          · intro h k hk; rw [← hRow (vMin + k) (by omega)]; exact h k hk
          · intro h k hk; rw [hRow (vMin + k) (by omega)]; exact h k hk
        rw [hAllZEq, hAllEEq, hFirstEq]
        by_cases hZ : (extractIntervalsK row off wPix delta vMin (vMax - vMin + 1) [] true true (row.get512 vMin)).2.1 = true
        · simp [hZ]
        · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
          by_cases hE : (extractIntervalsK row off wPix delta vMin (vMax - vMin + 1) [] true true (row.get512 vMin)).2.2 = true
          · simp only [hE, ↓reduceIte]
            -- Constant segment matches identically!
            set aZ : ℤ := (vMin : ℤ) * (wPix : ℤ) - (delta : ℤ)
            set bZ : ℤ := ((vMax + 1 : ℕ) : ℤ) * (wPix : ℤ) + (delta : ℤ)
            have haEq : off + vMin * wPix - delta = (aZ + (off : ℤ)).toNat := by
              dsimp only [aZ]; omega
            have hbEq : off + (vMax + 1) * wPix + delta = (bZ + (off : ℤ)).toNat := by
              dsimp only [bZ]; omega
            have haPos : 0 ≤ aZ + (off : ℤ) := by dsimp only [aZ]; omega
            have hbPos : 0 ≤ bZ + (off : ℤ) := by dsimp only [bZ]; omega
            rw [haEq, hbEq]
            have hTLoPos : 0 ≤ tLoZ + (off : ℤ) := by omega
            have hTHiPos : 0 ≤ tHiZ + (off : ℤ) := by omega
            split_ifs <;> try omega
            all_goals exact Nat.mul_le_mul_right _ (by omega)
          · simp only [hE, Bool.false_eq_true, ↓reduceIte]
            rw [hExt.1, buildBpFromList_eq_map_shift row off wPix delta vMin (vMax - vMin + 1) tLoZ tHiZ htLt hOffD hOffLo]
            have hInitZ : ([tLoZ, tHiZ] : List ℤ).Pairwise (· < ·) :=
              List.pairwise_cons.mpr ⟨fun x hx => by simp at hx; subst hx; exact htLt, List.pairwise_singleton _ _⟩
            have hInitBd : ∀ z ∈ ([tLoZ, tHiZ] : List ℤ), tLoZ ≤ z ∧ z ≤ tHiZ := by
              intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl <;> omega
            have hPtsBd := (buildBreakpointsAux_inv wPix tLoZ tHiZ (delta : ℤ) vMin (vMax - vMin + 1) [tLoZ, tHiZ] hInitZ hInitBd).2.2.1
            exact breakpointSum_le_bpSumList hwPos hOffD hRow hOffLo rfl rfl hHiPos hvLe _ hPtsBd

/-- **Closed-Form Phase-1 Constant-`19960` Column Soundness (`pureDilatedColIntegral_le_const19960`)**:
    Whenever every pixel in column `u` equals `19960`, `pureDilatedColIntegral ≤ dilatedColConst19960`! -/
theorem pureDilatedColIntegral_le_const19960
    {M wPix off delta u : ℕ} (hM : 0 < M) (hwPos : 0 < wPix)
    {grid : Array ℕ} (hConst : ∀ v < M, grid[u * M + v]! = 19960)
    {tLoZ tHiZ : ℤ} (hOffD : delta ≤ off) (hOffSh : 0 ≤ tLoZ - (delta : ℤ) + (off : ℤ)) :
    pureDilatedColIntegral grid (u * M) M wPix tLoZ tHiZ (delta : ℤ) ≤
      dilatedColConst19960 M wPix off (tLoZ + (off : ℤ)).toNat (tHiZ + (off : ℤ)).toNat delta := by
  unfold pureDilatedColIntegral dilatedColConst19960
  by_cases htGe : tLoZ ≥ tHiZ
  · simp [htGe]
  · have htGeN : ¬ ((tLoZ + (off : ℤ)).toNat ≥ (tHiZ + (off : ℤ)).toNat) := by omega
    simp only [htGe, htGeN, ↓reduceIte]
    by_cases hOut : tHiZ + (delta : ℤ) ≤ 0 ∨ tLoZ - (delta : ℤ) ≥ (M : ℤ) * (wPix : ℤ)
    · simp [hOut]
    · have hHiPos : 0 < tHiZ + (delta : ℤ) := by omega
      have hOutN : ¬ ((tHiZ + (off : ℤ)).toNat + delta ≤ off ∨ (tLoZ + (off : ℤ)).toNat - delta ≥ off + M * wPix) := by omega
      simp only [hOut, hOutN, ↓reduceIte]
      have hwZ : (0 : ℤ) < (wPix : ℤ) := Int.natCast_pos.mpr hwPos
      have hvMaxRawNN : ¬ ((tHiZ + (delta : ℤ)) / (wPix : ℤ) < 0) := by
        have := Int.ediv_nonneg hHiPos.le hwZ.le; omega
      simp only [hvMaxRawNN, ↓reduceIte]
      set vMin := if tLoZ - (delta : ℤ) < 0 then 0 else ((tLoZ - (delta : ℤ)) / (wPix : ℤ)).toNat
      set vMax := Nat.min (M - 1) (((tHiZ + (delta : ℤ)) / (wPix : ℤ)).toNat)
      by_cases hvGt : vMin > vMax
      · simp [hvGt]
      · simp only [hvGt, ↓reduceIte]
        have hvMaxLe : vMax ≤ M - 1 := Nat.min_le_left _ _
        have hvMaxLt : vMax < M := by omega
        have hFirst : grid[u * M + vMin]! = 19960 := hConst vMin (by omega)
        have hAllE : ((List.range (vMax - vMin + 1)).all fun k => decide (grid[u * M + (vMin + k)]! = grid[u * M + vMin]!)) = true := by
          rw [List.all_eq_true]; intro k hk
          have hkLt : k < vMax - vMin + 1 := List.mem_range.mp hk
          rw [hConst (vMin + k) (by omega), hFirst]; decide
        have hNotZ : ((List.range (vMax - vMin + 1)).all fun k => decide (grid[u * M + (vMin + k)]! = 0)) = false := by
          by_contra hT
          have hT' : ((List.range (vMax - vMin + 1)).all fun k => decide (grid[u * M + (vMin + k)]! = 0)) = true := by
            cases h : ((List.range (vMax - vMin + 1)).all fun k => decide (grid[u * M + (vMin + k)]! = 0)) <;> simp_all
          have h0 := decide_eq_true_eq.mp ((List.all_eq_true.mp hT') 0 (List.mem_range.mpr (by omega)))
          rw [Nat.add_zero, hFirst] at h0; omega
        rw [hAllE]
        simp only [hNotZ, Bool.false_eq_true, ↓reduceIte, hFirst]
        set aZ : ℤ := (vMin : ℤ) * (wPix : ℤ) - (delta : ℤ)
        set bZ : ℤ := ((vMax + 1 : ℕ) : ℤ) * (wPix : ℤ) + (delta : ℤ)
        have hMinLe : (-(delta : ℤ)) ≤ aZ := by
          dsimp only [aZ]
          have : (0 : ℤ) ≤ (vMin : ℤ) * (wPix : ℤ) := by positivity
          omega
        have hMaxLe : bZ ≤ (M : ℤ) * (wPix : ℤ) + (delta : ℤ) := by
          dsimp only [bZ]
          have h1 : ((vMax + 1 : ℕ) : ℤ) ≤ (M : ℤ) := by omega
          have := mul_le_mul_of_nonneg_right h1 hwZ.le
          omega
        have hTLoPos : 0 ≤ tLoZ + (off : ℤ) := by omega
        have hTHiPos : 0 ≤ tHiZ + (off : ℤ) := by omega
        split_ifs <;> try omega
        all_goals exact Nat.mul_le_mul_right 19960 (by omega)

private lemma absDiffNat_eq_natAbs (x y : ℕ) :
    (if x ≥ y then x - y else y - x) = ((x : ℤ) - (y : ℤ)).natAbs := by
  by_cases h : x ≥ y
  · rw [if_pos h]
    have hZ : (x : ℤ) - (y : ℤ) = ((x - y : ℕ) : ℤ) := by omega
    rw [hZ, Int.natAbs_natCast]
  · rw [if_neg h]
    have hZ : (x : ℤ) - (y : ℤ) = -((y - x : ℕ) : ℤ) := by omega
    rw [hZ, Int.natAbs_neg, Int.natAbs_natCast]

private lemma shiftSignedMul_eq (off y0Base sL sR x c : ℕ)
    (hBound : -(off + y0Base : ℤ) ≤ ((sL : ℤ) - (sR : ℤ)) * ((x : ℤ) - (c : ℤ))) :
    let smPos := decide (sL ≥ sR)
    let absSm := if sL ≥ sR then sL - sR else sR - sL
    let p := if x ≥ c then (x - c, false) else (c - x, true)
    (if (smPos != p.2) then off + y0Base + absSm * p.1 else off + y0Base - absSm * p.1) =
      ((y0Base : ℤ) + ((sL : ℤ) - (sR : ℤ)) * ((x : ℤ) - (c : ℤ)) + (off : ℤ)).toNat := by
  dsimp only
  by_cases hS : sL ≥ sR <;> by_cases hD : x ≥ c
  · simp only [hS, hD, decide_true, ↓reduceIte]
    have hBne : ((true : Bool) != false) = true := rfl
    rw [if_pos hBne]
    have hMul : ((sL : ℤ) - (sR : ℤ)) * ((x : ℤ) - (c : ℤ)) = (((sL - sR) * (x - c) : ℕ) : ℤ) := by
      push_cast [hS, hD]; ring
    have hEq : (y0Base : ℤ) + ((sL : ℤ) - (sR : ℤ)) * ((x : ℤ) - (c : ℤ)) + (off : ℤ) =
        ((off + y0Base + (sL - sR) * (x - c) : ℕ) : ℤ) := by
      rw [hMul]; push_cast; ring
    rw [hEq, Int.toNat_natCast]
  · simp only [hS, hD, decide_true, ↓reduceIte]
    have hBne : ((true : Bool) != true) = false := rfl
    rw [if_neg (by simp [hBne])]
    have hLt : x ≤ c := by omega
    have hMul : ((sL : ℤ) - (sR : ℤ)) * ((x : ℤ) - (c : ℤ)) = -(((sL - sR) * (c - x) : ℕ) : ℤ) := by
      push_cast [hS, hLt]; ring
    have hEq : (y0Base : ℤ) + ((sL : ℤ) - (sR : ℤ)) * ((x : ℤ) - (c : ℤ)) + (off : ℤ) =
        ((off + y0Base - (sL - sR) * (c - x) : ℕ) : ℤ) := by
      rw [hMul] at hBound ⊢; omega
    rw [hEq, Int.toNat_natCast]
  · simp only [hS, hD, decide_false, ↓reduceIte]
    have hBne : ((false : Bool) != false) = false := rfl
    rw [if_neg (by simp [hBne])]
    have hLt : sL ≤ sR := by omega
    have hMul : ((sL : ℤ) - (sR : ℤ)) * ((x : ℤ) - (c : ℤ)) = -(((sR - sL) * (x - c) : ℕ) : ℤ) := by
      push_cast [hLt, hD]; ring
    have hEq : (y0Base : ℤ) + ((sL : ℤ) - (sR : ℤ)) * ((x : ℤ) - (c : ℤ)) + (off : ℤ) =
        ((off + y0Base - (sR - sL) * (x - c) : ℕ) : ℤ) := by
      rw [hMul] at hBound ⊢; omega
    rw [hEq, Int.toNat_natCast]
  · simp only [hS, hD, decide_false, ↓reduceIte]
    have hBne : ((false : Bool) != true) = true := rfl
    rw [if_pos hBne]
    have hLt1 : sL ≤ sR := by omega
    have hLt2 : x ≤ c := by omega
    have hMul : ((sL : ℤ) - (sR : ℤ)) * ((x : ℤ) - (c : ℤ)) = (((sR - sL) * (c - x) : ℕ) : ℤ) := by
      push_cast [hLt1, hLt2]; ring
    have hEq : (y0Base : ℤ) + ((sL : ℤ) - (sR : ℤ)) * ((x : ℤ) - (c : ℤ)) + (off : ℤ) =
        ((off + y0Base + (sR - sL) * (c - x) : ℕ) : ℤ) := by
      rw [hMul]; push_cast; ring
    rw [hEq, Int.toNat_natCast]

/-- **Full Line-Sum Soundness (`pureLineSumH_le_fastLineSumH_M400`)**:
    For `M = 400`, `q = 2`, `nS = 1024`, `a < 800`, `b < 800`, `m < 1024`, `fastLineSumH`
    dominates `pureLineSumH (gridTreeToArray 400 g)`! -/
theorem pureLineSumH_le_fastLineSumH_M400
    (usePhase1Fast : Bool) (g : Vec8 (Vec8 ℕ)) (hg : g.HasDepth 2)
    (hPhase1 : usePhase1Fast = true → ∀ u < 150, ∀ v < 400, gridTreeGet g u v = 19960)
    {a b m : ℕ} (ha : a < 800) (hb : b < 800) (hm : m < 1024) :
    pureLineSumH (gridTreeToArray 400 g) 400 2 1024 a b m ≤
      fastLineSumH usePhase1Fast g 2 1024 a b m := by
  unfold pureLineSumH fastLineSumH
  rw [Vec8.sumIdx400_eq _ hg]
  apply Finset.sum_le_sum; intro u hu
  have huLt : u < 400 := Finset.mem_range.mp hu
  unfold colContribRowFast
  dsimp only
  set smInt : ℤ := (2 * (m : ℤ) + 1) - (1024 : ℤ)
  set dL : ℤ := (2 * 2 * (u : ℤ)) - (2 * (a : ℤ) + 1)
  set dR : ℤ := dL + 4
  set y0H : ℤ := ((2 * b + 1) * 1024 : ℤ)
  set tLoZ : ℤ := min (y0H + smInt * dL) (y0H + smInt * dR)
  set tHiZ : ℤ := max (y0H + smInt * dL) (y0H + smInt * dR)
  set deltaN : ℕ := 1024 + smInt.natAbs + max dL.natAbs dR.natAbs + 1
  set off : ℕ := 4 * 400 * (2 * 2 * 1024)
  have hSmBd : -1024 ≤ smInt ∧ smInt ≤ 1024 := by dsimp only [smInt]; omega
  have hDLBd : -1600 ≤ dL ∧ dL ≤ 1600 := by dsimp only [dL]; omega
  have hDRBd : -1600 ≤ dR ∧ dR ≤ 1604 := by dsimp only [dR, dL]; omega
  have hP1 : -1650000 ≤ smInt * dL := by nlinarith
  have hP2 : -1650000 ≤ smInt * dR := by nlinarith
  have hOffD : deltaN ≤ off := by dsimp only [deltaN, off, smInt, dL, dR]; omega
  have hOffSh : 0 ≤ tLoZ - (deltaN : ℤ) + (off : ℤ) := by
    have hY0 : 0 ≤ y0H := by dsimp only [y0H]; omega
    have hLoBd : -1650000 ≤ tLoZ := le_min (by linarith) (by linarith)
    dsimp only [deltaN, off, smInt, dL, dR] at hLoBd ⊢
    omega
  have hYL : (if (decide (2 * m + 1 ≥ 1024) != (if 2 * 2 * u ≥ 2 * a + 1 then (2 * 2 * u - (2 * a + 1), false) else (2 * a + 1 - 2 * 2 * u, true)).2) then
        off + (2 * b + 1) * 1024 + (if 2 * m + 1 ≥ 1024 then 2 * m + 1 - 1024 else 1024 - (2 * m + 1)) * (if 2 * 2 * u ≥ 2 * a + 1 then (2 * 2 * u - (2 * a + 1), false) else (2 * a + 1 - 2 * 2 * u, true)).1
      else
        off + (2 * b + 1) * 1024 - (if 2 * m + 1 ≥ 1024 then 2 * m + 1 - 1024 else 1024 - (2 * m + 1)) * (if 2 * 2 * u ≥ 2 * a + 1 then (2 * 2 * u - (2 * a + 1), false) else (2 * a + 1 - 2 * 2 * u, true)).1) =
      (y0H + smInt * dL + (off : ℤ)).toNat := by
    have hB : -(off + (2 * b + 1) * 1024 : ℤ) ≤ ((2 * m + 1 : ℕ) - (1024 : ℕ) : ℤ) * ((2 * 2 * u : ℕ) - (2 * a + 1 : ℕ) : ℤ) := by
      have hEq1 : ((2 * m + 1 : ℕ) : ℤ) - ((1024 : ℕ) : ℤ) = smInt := by dsimp only [smInt]; push_cast; ring
      have hEq2 : ((2 * 2 * u : ℕ) : ℤ) - ((2 * a + 1 : ℕ) : ℤ) = dL := by dsimp only [dL]; push_cast; ring
      rw [hEq1, hEq2]; dsimp only [off]; omega
    have hRes := shiftSignedMul_eq off ((2 * b + 1) * 1024) (2 * m + 1) 1024 (2 * 2 * u) (2 * a + 1) hB
    dsimp only at hRes
    rw [hRes]
    congr 1
    try (dsimp only [y0H, smInt, dL]; push_cast; ring)
  have hYR : (if (decide (2 * m + 1 ≥ 1024) != (if 2 * 2 * u + 2 * 2 ≥ 2 * a + 1 then (2 * 2 * u + 2 * 2 - (2 * a + 1), false) else (2 * a + 1 - (2 * 2 * u + 2 * 2), true)).2) then
        off + (2 * b + 1) * 1024 + (if 2 * m + 1 ≥ 1024 then 2 * m + 1 - 1024 else 1024 - (2 * m + 1)) * (if 2 * 2 * u + 2 * 2 ≥ 2 * a + 1 then (2 * 2 * u + 2 * 2 - (2 * a + 1), false) else (2 * a + 1 - (2 * 2 * u + 2 * 2), true)).1
      else
        off + (2 * b + 1) * 1024 - (if 2 * m + 1 ≥ 1024 then 2 * m + 1 - 1024 else 1024 - (2 * m + 1)) * (if 2 * 2 * u + 2 * 2 ≥ 2 * a + 1 then (2 * 2 * u + 2 * 2 - (2 * a + 1), false) else (2 * a + 1 - (2 * 2 * u + 2 * 2), true)).1) =
      (y0H + smInt * dR + (off : ℤ)).toNat := by
    have hB : -(off + (2 * b + 1) * 1024 : ℤ) ≤ ((2 * m + 1 : ℕ) - (1024 : ℕ) : ℤ) * ((2 * 2 * u + 2 * 2 : ℕ) - (2 * a + 1 : ℕ) : ℤ) := by
      have hEq1 : ((2 * m + 1 : ℕ) : ℤ) - ((1024 : ℕ) : ℤ) = smInt := by dsimp only [smInt]; push_cast; ring
      have hEq2 : ((2 * 2 * u + 2 * 2 : ℕ) : ℤ) - ((2 * a + 1 : ℕ) : ℤ) = dR := by dsimp only [dR, dL]; push_cast; ring
      rw [hEq1, hEq2]; dsimp only [off]; omega
    have hRes := shiftSignedMul_eq off ((2 * b + 1) * 1024) (2 * m + 1) 1024 (2 * 2 * u + 2 * 2) (2 * a + 1) hB
    dsimp only at hRes
    rw [hRes]
    congr 1
    try (dsimp only [y0H, smInt, dR, dL]; push_cast; ring)
  have hDeltaEq : 1024 + (if 2 * m + 1 ≥ 1024 then 2 * m + 1 - 1024 else 1024 - (2 * m + 1)) +
      Nat.max (if 2 * 2 * u ≥ 2 * a + 1 then (2 * 2 * u - (2 * a + 1), false) else (2 * a + 1 - 2 * 2 * u, true)).1
              (if 2 * 2 * u + 2 * 2 ≥ 2 * a + 1 then (2 * 2 * u + 2 * 2 - (2 * a + 1), false) else (2 * a + 1 - (2 * 2 * u + 2 * 2), true)).1 + 1 = deltaN := by
    have h1 : (if 2 * m + 1 ≥ 1024 then 2 * m + 1 - 1024 else 1024 - (2 * m + 1)) = smInt.natAbs := by
      rw [absDiffNat_eq_natAbs]; congr 1; try (dsimp only [smInt]; push_cast; ring)
    have h2 : (if 2 * 2 * u ≥ 2 * a + 1 then (2 * 2 * u - (2 * a + 1), false) else (2 * a + 1 - 2 * 2 * u, true)).1 = dL.natAbs := by
      have : (if 2 * 2 * u ≥ 2 * a + 1 then (2 * 2 * u - (2 * a + 1), false) else (2 * a + 1 - 2 * 2 * u, true)).1 =
          if 2 * 2 * u ≥ 2 * a + 1 then 2 * 2 * u - (2 * a + 1) else 2 * a + 1 - 2 * 2 * u := by split_ifs <;> rfl
      rw [this, absDiffNat_eq_natAbs]; congr 1; try (dsimp only [dL]; push_cast; ring)
    have h3 : (if 2 * 2 * u + 2 * 2 ≥ 2 * a + 1 then (2 * 2 * u + 2 * 2 - (2 * a + 1), false) else (2 * a + 1 - (2 * 2 * u + 2 * 2), true)).1 = dR.natAbs := by
      have : (if 2 * 2 * u + 2 * 2 ≥ 2 * a + 1 then (2 * 2 * u + 2 * 2 - (2 * a + 1), false) else (2 * a + 1 - (2 * 2 * u + 2 * 2), true)).1 =
          if 2 * 2 * u + 2 * 2 ≥ 2 * a + 1 then 2 * 2 * u + 2 * 2 - (2 * a + 1) else 2 * a + 1 - (2 * 2 * u + 2 * 2) := by split_ifs <;> rfl
      rw [this, absDiffNat_eq_natAbs]; congr 1; try (dsimp only [dR, dL]; push_cast; ring)
    rw [h1, h2, h3]
  have hYLP : 0 ≤ y0H + smInt * dL + (off : ℤ) := by dsimp only [y0H, off]; omega
  have hYRP : 0 ≤ y0H + smInt * dR + (off : ℤ) := by dsimp only [y0H, off]; omega
  have hTLoEq : (if (y0H + smInt * dL + (off : ℤ)).toNat < (y0H + smInt * dR + (off : ℤ)).toNat
      then (y0H + smInt * dL + (off : ℤ)).toNat else (y0H + smInt * dR + (off : ℤ)).toNat) = (tLoZ + (off : ℤ)).toNat := by
    dsimp only [tLoZ]
    rcases lt_or_ge (y0H + smInt * dL) (y0H + smInt * dR) with hlt | hge
    · have hN : (y0H + smInt * dL + (off : ℤ)).toNat < (y0H + smInt * dR + (off : ℤ)).toNat := by omega
      rw [if_pos hN, min_eq_left hlt.le]
    · have hN : ¬ ((y0H + smInt * dL + (off : ℤ)).toNat < (y0H + smInt * dR + (off : ℤ)).toNat) := by omega
      rw [if_neg hN, min_eq_right hge]
  have hTHiEq : (if (y0H + smInt * dL + (off : ℤ)).toNat < (y0H + smInt * dR + (off : ℤ)).toNat
      then (y0H + smInt * dR + (off : ℤ)).toNat else (y0H + smInt * dL + (off : ℤ)).toNat) = (tHiZ + (off : ℤ)).toNat := by
    dsimp only [tHiZ]
    rcases lt_or_ge (y0H + smInt * dL) (y0H + smInt * dR) with hlt | hge
    · have hN : (y0H + smInt * dL + (off : ℤ)).toNat < (y0H + smInt * dR + (off : ℤ)).toNat := by omega
      rw [if_pos hN, max_eq_right hlt.le]
    · have hN : ¬ ((y0H + smInt * dL + (off : ℤ)).toNat < (y0H + smInt * dR + (off : ℤ)).toNat) := by omega
      rw [if_neg hN, max_eq_left hge]
  have hRowEq : ∀ v < 400, (gridTreeToArray 400 g)[u * 400 + v]! = (g.get512 u).get512 v :=
    fun v hv => gridTreeToArray_get g huLt hv
  rw [hYL, hYR, hTLoEq, hTHiEq, hDeltaEq]
  by_cases hFast : (usePhase1Fast && decide (u < 150)) = true
  · rw [if_pos hFast]
    rw [Bool.and_eq_true, decide_eq_true_eq] at hFast
    have hConst : ∀ v < 400, (gridTreeToArray 400 g)[u * 400 + v]! = 19960 := fun v hv => by
      rw [hRowEq v hv]; exact hPhase1 hFast.1 u hFast.2 v hv
    exact pureDilatedColIntegral_le_const19960 (by omega) (by omega) hConst hOffD hOffSh
  · rw [if_neg hFast]
    exact pureDilatedColIntegral_le_dilatedColFast (by omega) (by omega) hRowEq hOffD hOffSh

/-- **End-to-End Fast-to-`pureSubcellSupAlpha` Bridge (`pureSubcellSupAlpha_le_fast_M400_q2_1024`)**:
    Bounds `pureSubcellSupAlpha` directly by the sum of `slopeBinSumFast` over `H` and `V`! -/
theorem pureSubcellSupAlpha_le_fast_M400_q2_1024
    (g gT : Vec8 (Vec8 ℕ)) (hg : g.HasDepth 2) (hgT : gT.HasDepth 2)
    (hPhase1 : ∀ u < 150, ∀ v < 400, gridTreeGet g u v = 19960)
    {a b : ℕ} (ha : a < 800) (hb : b < 800) :
    pureSubcellSupAlpha (gridTreeToArray 400 g) (gridTreeToArray 400 gT) 400 10000 2 1024 a b ≤
      slopeBinSumFast true g 10000 2 1024 a b 10 0 +
      slopeBinSumFast false gT 10000 2 1024 b a 10 0 := by
  rw [slopeBinSumFast_eq_finset_sum, slopeBinSumFast_eq_finset_sum]
  have h1024 : (2 : ℕ) ^ 10 = 1024 := rfl
  rw [h1024]
  unfold pureSubcellSupAlpha
  have hCeilMono : ∀ x y d : ℕ, x ≤ y → ceilDiv (x * qScale) d ≤ ceilDiv (y * qScale) d := by
    intro x y d hxy
    unfold ceilDiv
    apply Nat.div_le_div_right
    have := Nat.mul_le_mul_right qScale hxy
    omega
  refine Nat.add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun m hm => ?_
    have hmLt : m < 1024 := Finset.mem_range.mp hm
    rw [Nat.zero_add]
    unfold slopeValFast
    dsimp only
    have hAbsEq : (if 2 * m + 1 ≥ 1024 then 2 * m + 1 - 1024 else 1024 - (2 * m + 1)) =
        ((2 * (m : ℤ) + 1) - (1024 : ℤ)).natAbs := by
      rw [absDiffNat_eq_natAbs]; congr 1; try (push_cast; ring)
    rw [hAbsEq]
    have hH := pureLineSumH_le_fastLineSumH_M400 true g hg (fun _ => hPhase1) ha hb hmLt
    have hpH := hCeilMono _ _ (400 * 10000 * (2 * 2 * ((2 * (m : ℤ) + 1) - 1024).natAbs)) hH
    exact Nat.mul_le_mul hpH hpH
  · refine Finset.sum_le_sum fun m hm => ?_
    have hmLt : m < 1024 := Finset.mem_range.mp hm
    rw [Nat.zero_add]
    unfold slopeValFast
    dsimp only
    have hAbsEq : (if 2 * m + 1 ≥ 1024 then 2 * m + 1 - 1024 else 1024 - (2 * m + 1)) =
        ((2 * (m : ℤ) + 1) - (1024 : ℤ)).natAbs := by
      rw [absDiffNat_eq_natAbs]; congr 1; try (push_cast; ring)
    rw [hAbsEq]
    have hV := pureLineSumH_le_fastLineSumH_M400 false gT hgT (fun h => by cases h) hb ha hmLt
    have hpV := hCeilMono _ _ (400 * 10000 * (2 * 2 * ((2 * (m : ℤ) + 1) - 1024).natAbs)) hV
    exact Nat.mul_le_mul hpV hpV

/-- **Master Pure-Kernel Real-Analytic Subcriticality Theorem for Any `(q = 2, nS = 1024)` Leaf**:
    If `slopeBinSumFast H + slopeBinSumFast V ≤ val` and `checkAlphaStrictLT1 val 1024 = true`,
    then EVERY real point `(x, y)` in `[a/800, (a+1)/800] × [b/800, (b+1)/800]` satisfies
    `alphaRho (scaled gridDensity) x y < 1 - certEps0`! -/
theorem alphaRho_scaled_lt_one_sub_certEps0_of_fastLeaf
    (g gT : Vec8 (Vec8 ℕ)) (hg : g.HasDepth 2) (hgT : gT.HasDepth 2)
    (hT : IsTranspose 400 (gridTreeToArray 400 g) (gridTreeToArray 400 gT))
    (hPhase1 : ∀ u < 150, ∀ v < 400, gridTreeGet g u v = 19960)
    {a b val : ℕ} (ha : a < 800) (hb : b < 800)
    (hSum : slopeBinSumFast true g 10000 2 1024 a b 10 0 +
            slopeBinSumFast false gT 10000 2 1024 b a 10 0 ≤ val)
    (hCheck : checkAlphaStrictLT1 val 1024 = true)
    {x y : ℝ} (hBox : InRealDyadicBox 400 2 a b x y) :
    alphaRho (fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      gridDensity 400 10000 (gridTreeToArray 400 g) p) x y < 1 - certEps0 := by
  have hLe : pureSubcellSupAlpha (gridTreeToArray 400 g) (gridTreeToArray 400 gT) 400 10000 2 1024 a b ≤ val :=
    le_trans (pureSubcellSupAlpha_le_fast_M400_q2_1024 g gT hg hgT hPhase1 ha hb) hSum
  have hCheckPure : checkAlphaStrictLT1
      (pureSubcellSupAlpha (gridTreeToArray 400 g) (gridTreeToArray 400 gT) 400 10000 2 1024 a b) 1024 = true := by
    unfold checkAlphaStrictLT1 at hCheck ⊢
    rw [decide_eq_true_eq] at hCheck ⊢
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (6 * pi2LoDen) hLe) hCheck
  have hCert : pureCheckQuadCert (gridTreeToArray 400 g) (gridTreeToArray 400 gT) 400 10000 2 a b (.leaf 1024) = true := by
    unfold pureCheckQuadCert
    simp [hCheckPure]
  exact alphaRho_scaled_gridDensity_lt_one_sub_certEps0 (by norm_num) (by norm_num) (by norm_num)
    (gridTreeToArray 400 g) (gridTreeToArray 400 gT) hT (.leaf 1024) hCert hBox

end NoThreeInLine.Continuum
